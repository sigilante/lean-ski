import Ski.SimGroup
open Term Front

set_option linter.unusedSectionVars false

/-!
# Mutual recursion: the hypotheses, for a source file

`Ski/SimGroup.lean` proves the simulation of a program with groups under
two hypotheses: `Desugars P P' Gs`, that `P'` is `P` with each group
replaced by its equations, and `Fixed P' genv`, that `genv` is what the
compiler gives for `P'`.  This file establishes both for a source file by
evaluation:

- `groupsOf` finds the file's groups as the front end's `passesG` finds
  them, and `progG` builds from them the program as written (`P`: each
  member an equation in the normal form of `FEqn.member`), the program
  compiled (`P'`: each group replaced by `groupEqns`), and the groups;
- `desugarsCheck` decides the correspondence, and `desugars_of_check`
  proves that what it accepts satisfies `Desugars`;
- `fixedCheck` (`Ski/Simulation.lean`) decides `Fixed P' genv` against the
  environment the front end's own `compileFile` computed;
- `file_hypotheses` puts the two together for a source text.  For the small
  file below both checks are evaluated in the kernel.  For the self-hosted
  front end's source (`Ski/Front0Text.lean`) the kernel is too slow, and
  `bench/SimFront.lean` runs them as compiled code.

`groupsOf` repeats `passesG`'s search rather than being proved equal to
it.  Nothing rests on that: if it found other groups than the compiler
did, `fixedCheck` would fail, since `genv` is the compiler's.

`datum_run` is the consequence for data: `R` is the identity on terms with
no closure that name no member of a group, so a run to a datum is matched by a reduction of
the compiled term to a compiled form of that same datum.
-/

namespace SimGroup

-- ---------------------------------------------------------------------------
-- The groups of a file, and its two programs
-- ---------------------------------------------------------------------------

/-- The groups `passesG` compiles, in the order it finds them: each the
    members it hands to `groupEqns`. -/
def groupsFound (defs : List Nm) :
    Nat → List (Nm × Term) → List (Nm × FEqn) → List (List (Nm × FEqn))
  | 0, _, _ => []
  | k + 1, done, es =>
    let r := passes (es.length + 1) done es
    if r.1.isEmpty then []
    else
      match findGroup defs r.2 r.1 with
      | none => []
      | some scc =>
        let ms := scc.filterMap fun v => r.1[v]?
        let rest := (List.zip (List.range r.1.length) r.1).filterMap fun p =>
          if scc.contains p.1 then none else some p.2
        ms :: groupsFound defs k r.2 (groupEqns ms ++ rest)

/-- A group's names, as `groupEqns` gives them. -/
def grpOf (ms : List (Nm × FEqn)) : Grp :=
  let key := (ms.head?.map (·.1)).getD []
  { sels := List.zipWith (fun j p => (p.1, gName (nm! "sel") j key)) (List.range ms.length) ms
    n := ms.length
    pick := fun j => gName (nm! "pick") j key
    code := fun j => gName (nm! "code") j key
    tuple := gName (nm! "tuple") 0 key
    gen := gName (nm! "gen") 0 key
    grp := gName (nm! "grp") 0 key }

/-- A file's constructors, as globals. -/
def ctorDefs (tys : List TypeDecl) : List (Nm × GDef) :=
  tys.flatMap fun d =>
    List.zipWith (fun j p => (p.1, GDef.ctor p.2 j d.ctors.length)) (List.range d.ctors.length)
      d.ctors

/-- **A file's two programs and its groups**: the program as written, with
    each member of a group an equation in normal form; the program the
    front end compiles, with each group replaced by its equations; and the
    groups.  A file the front end cannot read has none. -/
def progG (src : List Nat) : List (Nm × GDef) × List (Nm × GDef) × List Grp :=
  match readFile src with
  | none => ([], [], [])
  | some ds =>
    let tys := types ds
    let fes := (fileFEqns ds).getD []
    let gss := groupsFound (defNames ds) (fes.length + 1) (allCtorTerms tys) fes
    let members := gss.flatten
    let plain := fes.filter fun p => !(members.map (·.1)).contains p.1
    let written := members.map fun p =>
      let m := p.2.member p.1
      (p.1, (⟨m.1, none, m.2⟩ : FEqn))
    let keep := fun (l : List (Nm × FEqn)) =>
      (ctorDefs tys ++ l.map fun p => (p.1, GDef.eqn p.2)).filter fun p => !isISA p.1
    (keep (plain ++ written), keep (plain ++ gss.flatMap groupEqns), gss.map grpOf)

-- ---------------------------------------------------------------------------
-- Deciding the correspondence
-- ---------------------------------------------------------------------------

/-- One member: its equation in `P`, and its definition, selector, pick and
    code in `P'`. -/
def memCheck (dP dP' : List (Nm × GDef)) (G : Grp) (m s : Nm) : Bool :=
  match dP.lookup m with
  | some (.eqn e) =>
    e.self == none && no0 e.body && !e.params.contains 0 &&
    dP'.lookup m == some (.eqn ⟨[], none, .app (.glob s) (.glob G.grp)⟩) &&
    (List.range G.n).any fun j =>
      dP'.lookup s == some (.eqn ⟨[0], none, .app (.var 0) (.glob (G.pick j))⟩) &&
      dP'.lookup (G.pick j) == some (.eqn ⟨List.range G.n, none, .var j⟩) &&
      dP'.lookup (G.code j) == some (.eqn ⟨0 :: e.params, none, e.body.gsub G.sels⟩)
  | _ => false

def grpCheck (dP dP' : List (Nm × GDef)) (G : Grp) : Bool :=
  dP'.lookup G.tuple == some (.eqn ⟨List.range (G.n + 1), none, appVars (.var G.n) G.n⟩) &&
  dP'.lookup G.gen == some (.eqn ⟨[0], none, G.genBody⟩) &&
  dP'.lookup G.grp == some (.eqn ⟨[], some 0, .app (.glob G.gen) (.var 0)⟩) &&
  G.sels.all fun p =>
    match G.sels.lookup p.1 with
    | some s => memCheck dP dP' G p.1 s
    | none => true

/-- **The correspondence, decided.** -/
def desugarsCheck (dP dP' : List (Nm × GDef)) (gs : List Grp) : Bool :=
  gs.all (grpCheck dP dP') &&
  dP.all fun p =>
    match dP.lookup p.1 with
    | some d => dP'.lookup p.1 == some d || gs.any fun G => (G.sels.lookup p.1).isSome
    | none => true

theorem lookup_mem {β : Type} : ∀ {l : List (Nm × β)} {n : Nm} {d : β},
    l.lookup n = some d → ∃ p ∈ l, p.1 = n
  | [], _, _, h => by cases h
  | (k, b) :: l, n, d, h => by
    by_cases e : n = k
    · exact ⟨(k, b), List.mem_cons_self, e.symm⟩
    · have h' : l.lookup n = some d := by
        rw [List.lookup_cons] at h
        have hb : (n == k) = false := by simpa using e
        rw [hb] at h
        exact h
      match lookup_mem h' with
      | ⟨p, hp, hp1⟩ => exact ⟨p, List.mem_cons_of_mem _ hp, hp1⟩

theorem mem_of_check {dP dP' : List (Nm × GDef)} {G : Grp} {m s : Nm}
    (h : memCheck dP dP' G m s = true) :
    ∃ j ps b, j < G.n ∧
      dP.lookup m = some (.eqn ⟨ps, none, b⟩) ∧ no0 b = true ∧ ¬ 0 ∈ ps ∧
      dP'.lookup m = some (.eqn ⟨[], none, .app (.glob s) (.glob G.grp)⟩) ∧
      dP'.lookup s = some (.eqn ⟨[0], none, .app (.var 0) (.glob (G.pick j))⟩) ∧
      dP'.lookup (G.pick j) = some (.eqn ⟨List.range G.n, none, .var j⟩) ∧
      dP'.lookup (G.code j) = some (.eqn ⟨0 :: ps, none, b.gsub G.sels⟩) := by
  unfold memCheck at h
  cases hm : dP.lookup m with
  | none => rw [hm] at h; cases h
  | some d =>
    rw [hm] at h
    cases d with
    | ctor _ _ _ => cases h
    | eqn e =>
      cases e with
      | mk ps self b =>
        simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq,
          Bool.not_eq_true'] at h
        cases h with | intro h hj =>
        cases hj with | intro j hj =>
        have hs : self = none := h.1.1.1
        subst hs
        refine ⟨j, ps, b, hj.1, rfl, h.1.1.2, ?_, h.2, hj.2.1.1, hj.2.1.2, hj.2.2⟩
        intro h0
        have hc := h.1.2
        have ht : ps.contains 0 = true := by simpa using h0
        rw [ht] at hc
        cases hc

theorem grp_of_check {dP dP' : List (Nm × GDef)} {G : Grp} (h : grpCheck dP dP' G = true) :
    GrpOK (fun n => dP.lookup n) (fun n => dP'.lookup n) G := by
  unfold grpCheck at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1.1.1, h.1.1.2, h.1.2, ?_⟩
  intro m s hm
  cases lookup_mem hm with
  | intro p hp =>
    have hc := h.2 p hp.1
    rw [hp.2, hm] at hc
    exact mem_of_check hc

/-- **What `desugarsCheck` accepts satisfies `Desugars`.** -/
theorem desugars_of_check {dP dP' : List (Nm × GDef)} {gs : List Grp}
    (h : desugarsCheck dP dP' gs = true) :
    Desugars (fun n => dP.lookup n) (fun n => dP'.lookup n) (fun G => G ∈ gs) := by
  unfold desugarsCheck at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  refine ⟨fun G hG => grp_of_check (h.1 G hG), ?_⟩
  intro n d hn
  have hn : dP.lookup n = some d := hn
  cases lookup_mem hn with
  | intro p hp =>
    have hc := h.2 p hp.1
    rw [hp.2, hn] at hc
    rw [Bool.or_eq_true] at hc
    cases hc with
    | inl e => exact .inl (beq_iff_eq.mp e)
    | inr e =>
      rw [List.any_eq_true] at e
      cases e with
      | intro G hG =>
        cases hs : G.sels.lookup n with
        | none => rw [hs] at hG; exact absurd hG.2 (by decide)
        | some s => exact .inr ⟨G, s, hG.1, hs⟩

-- ---------------------------------------------------------------------------
-- Data
-- ---------------------------------------------------------------------------

/-- A term with no closure in it that names no member of a group: data
    built from constructors and from the prelude's equations, among others. -/
inductive Plain (Gs : Grp → Prop) : Cl → Prop
  | const (t : Term) : Plain Gs (.const t)
  | gref {n : Nm} : (∀ G s, Gs G → G.sels.lookup n = some s → False) → Plain Gs (.gref n)
  | app {f a : Cl} : Plain Gs f → Plain Gs a → Plain Gs (.app f a)

section
variable {P P' : Nm → Option GDef} {Gs : Grp → Prop}

/-- **`R` is the identity on plain terms.** -/
theorem R_datum {c : Cl} (hc : Plain Gs c) : ∀ {c' : Cl}, R Gs c c' → c' = c := by
  induction hc with
  | const t => intro c' h; cases h; rfl
  | gref hn =>
    intro c' h
    cases h with
    | gref _ => rfl
    | sel hG hm => exact absurd (hn _ _ hG hm) id
  | app _ _ ihf iha =>
    intro c' h
    cases h with
    | app hf ha => rw [ihf hf, iha ha]

/-- **A run to a datum, compiled.**  If `c` runs in `P` to a plain term
    `c1`, its compiled term weakly reduces to a compiled form of `c1` itself. -/
theorem datum_run {genv : Nm → Term} (hD : Desugars P P' Gs) (hF : Fixed P' genv)
    {c c1 : Cl} (hs : SSteps P c c1) (hd : Plain Gs c1) {t : Term} (ht : Tr genv P' c t) :
    ∃ t', WSteps t t' ∧ Tr genv P' c1 t' := by
  cases simulation_groups hD hF hs (R.refl c) ht with
  | intro c1' h =>
    cases h with
    | intro t' h =>
      have e := R_datum hd h.2.1
      rw [e] at h
      exact ⟨t', h.1, h.2.2⟩

end

-- ---------------------------------------------------------------------------
-- A file with a group
-- ---------------------------------------------------------------------------

/-- `even` and `odd`, and a use of them:

```
nat === Zero | Suc nat
bool === Yes | No
even n = n |> { Zero Yes ; Suc k (odd k) }
odd n = n |> { Zero No ; Suc k (even k) }
two := Suc (Suc Zero)
```
-/
def evenOddText : List Nat :=
  [110, 97, 116, 32, 61, 61, 61, 32, 90, 101, 114, 111, 32, 124, 32, 83, 117, 99, 32, 110, 97, 116, 10,
   98, 111, 111, 108, 32, 61, 61, 61, 32, 89, 101, 115, 32, 124, 32, 78, 111, 10,
   101, 118, 101, 110, 32, 110, 32, 61, 32, 110, 32, 124, 62, 32, 123, 32, 90, 101, 114, 111, 32, 89,
   101, 115, 32, 59, 32, 83, 117, 99, 32, 107, 32, 40, 111, 100, 100, 32, 107, 41, 32, 125, 10,
   111, 100, 100, 32, 110, 32, 61, 32, 110, 32, 124, 62, 32, 123, 32, 90, 101, 114, 111, 32, 78, 111,
   32, 59, 32, 83, 117, 99, 32, 107, 32, 40, 101, 118, 101, 110, 32, 107, 41, 32, 125, 10,
   116, 119, 111, 32, 58, 61, 32, 83, 117, 99, 32, 40, 83, 117, 99, 32, 90, 101, 114, 111, 41, 10]

/-- The program as written, the program compiled, and the groups. -/
def PW (src : List Nat) : Nm → Option GDef := fun n => (progG src).1.lookup n
def PC (src : List Nat) : Nm → Option GDef := fun n => (progG src).2.1.lookup n
def GsOf (src : List Nat) : Grp → Prop := fun G => G ∈ (progG src).2.2

/-- `fixedCheck` for a file's program as compiled, against the front end's
    own environment for the file, computed once. -/
def fixedFile (src : List Nat) : Bool :=
  let env := compiledEnv false src
  fixedCheck (progG src).2.1 (fun n => (resolveIn env n).getD K)

/-- `desugarsCheck` for a file's two programs and groups.  A file the front
    end refuses, or one in which two equations share a name, fails. -/
def desugarsFile (src : List Nat) : Bool :=
  let p := progG src
  (compileFile src).isSome &&
  (match readFile src with
    | some ds => nodup (((fileFEqns ds).getD []).map (·.1))
    | none => false) &&
  desugarsCheck p.1 p.2.1 p.2.2

/-- **A file both checks accept satisfies the hypotheses of
    `simulation_groups`.**  For a large file the checks are run as compiled
    code (`bench/SimFront.lean`), which is then evidence that they return
    `true`, not a kernel proof of it. -/
theorem file_hypotheses {src : List Nat} (hd : desugarsFile src = true)
    (hf : fixedFile src = true) :
    Desugars (PW src) (PC src) (GsOf src) ∧ Fixed (PC src) (genvOf src) :=
  ⟨desugars_of_check (by
      unfold desugarsFile at hd
      rw [Bool.and_eq_true] at hd
      exact hd.2), fixed_of_check hf⟩

set_option maxRecDepth 100000 in
theorem evenOdd_groups : ((progG evenOddText).2.2.map fun G => G.n) = [2] := by decide +kernel

set_option maxRecDepth 100000 in
/-- The file's two programs correspond. -/
theorem evenOdd_desugars : Desugars (PW evenOddText) (PC evenOddText) (GsOf evenOddText) :=
  desugars_of_check (by decide +kernel)

set_option maxRecDepth 100000 in
/-- The front end's compiled environment is what the compiler gives for the
    program compiled. -/
theorem evenOdd_fixed : Fixed (PC evenOddText) (genvOf evenOddText) :=
  fixed_of_check (by decide +kernel)

end SimGroup
