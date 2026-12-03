import Ski.SourceEval
open Term Front

set_option linter.unusedSectionVars false

/-!
# Mutual recursion: the simulation, through the group's equations

`Ski/Front.lean` compiles a group of mutually recursive equations by
replacing it with equations that are not mutually recursive (`groupEqns`):
selectors, a tuple, each member's code taking the group as a parameter, a
generator, and the one recursion `grp = gen grp`.  So a program with groups
compiles as another program, without them, and `Ski/Simulation.lean`
already covers that one.

This file proves the step in between, in the source semantics alone.  Let
`P` be the program as written: each member an ordinary equation whose body
names the members, itself included, as globals; `SStep P` is then mutual
recursion by name, with nothing said about tuples.  Let `P'` be the program
with each group replaced by its equations.  `R` relates a source term of
`P` to one of `P'`: a member's name to itself or to its projection from the
group, and a closure made inside a member's body to the closure over the
rewritten body.  **Every step of `P` is matched by a run of `P'`**
(`sim_group`), and composed with `simulation_steps` for `P'`, by weak
reduction of the compiled term (`simulation_groups`).

The hypothesis `Desugars P P' Gs` says how the two programs correspond.  It
is stated, not derived from `groupEqns`: tying it to the front end's output
for a given source file is a check by evaluation, as `fixedCheck` is for
`Fixed`, and is not done here.  Three things are therefore open:

- `Desugars` and `Fixed P'` are not established for any source file;
- `P` holds each member in the normal form of `FEqn.member`, with a
  self-recursive member's own name a global.  That this agrees with the
  equation as `dEqn` lowers it (its self-reference a variable, stepped by
  `SStep.fix`) is not proved;
- `R` is the identity on first-order data, so a run of `P` to a datum gives
  a reduction of the compiled term to that datum's Scott term; the lemma
  is not stated.
-/

namespace SimGroup

/-- The variable `0` occurs nowhere, free or bound. -/
def no0 : CSrc → Bool
  | .glob _ => true
  | .var x => x != 0
  | .app f a => no0 f && no0 a
  | .lam x b => x != 0 && no0 b

/-- A group, as `groupEqns` names its equations: each member's selector
    (`sels`), the number of members, and the names of the picks, the codes,
    the tuple, the generator and the group. -/
structure Grp where
  sels : List (Nm × Nm)
  n : Nat
  pick : Nat → Nm
  code : Nat → Nm
  tuple : Nm
  gen : Nm
  grp : Nm

/-- The generator's body: `tuple (code_0 t) … (code_(n-1) t)`, `t` the
    variable `0`. -/
def Grp.genBody (G : Grp) : CSrc :=
  (List.range G.n).foldl (fun acc j => .app acc (.app (.glob (G.code j)) (.var 0))) (.glob G.tuple)

/-- **A group's equations in `P'`, and its members in `P`.** -/
structure GrpOK (P P' : Nm → Option GDef) (G : Grp) : Prop where
  tuple : P' G.tuple = some (.eqn ⟨List.range (G.n + 1), none, appVars (.var G.n) G.n⟩)
  gen : P' G.gen = some (.eqn ⟨[0], none, G.genBody⟩)
  grp : P' G.grp = some (.eqn ⟨[], some 0, .app (.glob G.gen) (.var 0)⟩)
  mem : ∀ m s, G.sels.lookup m = some s → ∃ j ps b, j < G.n ∧
    P m = some (.eqn ⟨ps, none, b⟩) ∧ no0 b = true ∧ ¬ 0 ∈ ps ∧
    P' m = some (.eqn ⟨[], none, .app (.glob s) (.glob G.grp)⟩) ∧
    P' s = some (.eqn ⟨[0], none, .app (.var 0) (.glob (G.pick j))⟩) ∧
    P' (G.pick j) = some (.eqn ⟨List.range G.n, none, .var j⟩) ∧
    P' (G.code j) = some (.eqn ⟨0 :: ps, none, b.gsub G.sels⟩)

/-- **`P'` is `P` with each group of `Gs` replaced by its equations**: every
    name `P` defines is defined alike in `P'`, or is a member of a group.
    `P` need not define the groups' own equations. -/
structure Desugars (P P' : Nm → Option GDef) (Gs : Grp → Prop) : Prop where
  ok : ∀ G, Gs G → GrpOK P P' G
  cls : ∀ n d, P n = some d → P' n = some d ∨ ∃ G s, Gs G ∧ G.sels.lookup n = some s

/-- **The relation**: a term of `P` and a term of `P'` that stands for it. -/
inductive R (Gs : Grp → Prop) : Cl → Cl → Prop
  | const (t : Term) : R Gs (.const t) (.const t)
  | gref (n : Nm) : R Gs (.gref n) (.gref n)
  | sel {G : Grp} {m s : Nm} : Gs G → G.sels.lookup m = some s →
      R Gs (.gref m) (.app (.gref s) (.gref G.grp))
  | app {f f' a a' : Cl} : R Gs f f' → R Gs a a' → R Gs (.app f a) (.app f' a')
  | clo {caps caps' ps : List Nat} {b : CSrc} {ρ ρ' : Nat → Cl} :
      (∀ i, R Gs (ρ i) (ρ' i)) → R Gs (.clo caps ps b ρ) (.clo caps' ps b ρ')
  | gclo {G : Grp} {caps caps' ps : List Nat} {b : CSrc} {ρ ρ' : Nat → Cl} :
      Gs G → (∀ i, i ≠ 0 → R Gs (ρ i) (ρ' i)) → ρ' 0 = .gref G.grp → no0 b = true → ¬ 0 ∈ ps →
      R Gs (.clo caps ps b ρ) (.clo caps' ps (b.gsub G.sels) ρ')

section
variable {Gs : Grp → Prop}

theorem R.refl : ∀ c : Cl, R Gs c c
  | .const t => .const t
  | .gref n => .gref n
  | .app f a => .app (R.refl f) (R.refl a)
  | .clo _ _ _ ρ => .clo fun i => R.refl (ρ i)

theorem R.apps {f f' : Cl} (hf : R Gs f f') :
    ∀ {as as' : List Cl}, All2 (R Gs) as as' → R Gs (f.apps as) (f'.apps as')
  | _, _, .nil => hf
  | _, _, .cons r h => R.apps (.app hf r) h

theorem R.apps_inv : ∀ {as : List Cl} {f c' : Cl}, R Gs (f.apps as) c' →
    ∃ f' as', c' = f'.apps as' ∧ R Gs f f' ∧ All2 (R Gs) as as'
  | [], _, _, h => ⟨_, [], rfl, h, .nil⟩
  | a :: as, f, c', h =>
    match R.apps_inv (as := as) h with
    | ⟨fa', as', e, hfa, hs⟩ => by
      cases hfa with
      | app hf ha => exact ⟨_, _ :: as', e, hf, .cons ha hs⟩

theorem R.junk : ∀ i, R Gs (junk i) (junk i) := fun _ => .const K

-- ---------------------------------------------------------------------------
-- Environments
-- ---------------------------------------------------------------------------

theorem R.override {ρ ρ' : Nat → Cl} (h : ∀ i, R Gs (ρ i) (ρ' i)) :
    ∀ {xs : List Nat} {as as' : List Cl}, All2 (R Gs) as as' →
      ∀ i, R Gs (overrideCl ρ xs as i) (overrideCl ρ' xs as' i)
  | [], _, _, .nil, i => h i
  | [], _, _, .cons _ _, i => h i
  | _ :: _, _, _, .nil, i => h i
  | x :: xs, _, _, .cons r hs, i =>
    R.override (ρ := updCl ρ x _) (ρ' := updCl ρ' x _)
      (fun y => by
        unfold updCl
        by_cases e : y = x
        · rw [if_pos e, if_pos e]; exact r
        · rw [if_neg e, if_neg e]; exact h y) hs i

/-- Overriding formals that do not include `0` leaves `0` alone. -/
theorem override_zero {ρ : Nat → Cl} : ∀ {xs : List Nat} {as : List Cl}, ¬ 0 ∈ xs →
    overrideCl ρ xs as 0 = ρ 0
  | [], _, _ => by cases ‹List Cl› <;> rfl
  | _ :: _, [], _ => rfl
  | x :: xs, a :: as, h => by
    show overrideCl (updCl ρ x a) xs as 0 = ρ 0
    rw [override_zero (ρ := updCl ρ x a) (fun h' => h (List.mem_cons_of_mem _ h'))]
    unfold updCl
    exact if_neg fun (e : 0 = x) => h (by subst e; exact List.mem_cons_self)

/-- `R.override`, off the variable `0`. -/
theorem R.override' {ρ ρ' : Nat → Cl} (h : ∀ i, i ≠ 0 → R Gs (ρ i) (ρ' i)) :
    ∀ {xs : List Nat} {as as' : List Cl}, All2 (R Gs) as as' →
      ∀ i, i ≠ 0 → R Gs (overrideCl ρ xs as i) (overrideCl ρ' xs as' i)
  | [], _, _, .nil, i, hi => h i hi
  | [], _, _, .cons _ _, i, hi => h i hi
  | _ :: _, _, _, .nil, i, hi => h i hi
  | x :: xs, _, _, .cons r hs, i, hi =>
    R.override' (ρ := updCl ρ x _) (ρ' := updCl ρ' x _)
      (fun y hy => by
        unfold updCl
        by_cases e : y = x
        · rw [if_pos e, if_pos e]; exact r
        · rw [if_neg e, if_neg e]; exact h y hy) hs i hi

-- ---------------------------------------------------------------------------
-- Instantiation
-- ---------------------------------------------------------------------------

theorem peel_gsub (sels : List (Nm × Nm)) :
    ∀ e : CSrc, (e.gsub sels).peel = (e.peel.1, e.peel.2.gsub sels)
  | .glob m => by
    show (CSrc.gsub sels (.glob m)).peel = ([], CSrc.gsub sels (.glob m))
    unfold CSrc.gsub
    cases sels.lookup m <;> rfl
  | .var _ => rfl
  | .app _ _ => rfl
  | .lam x b => by
    show (x :: (b.gsub sels).peel.1, (b.gsub sels).peel.2) = (x :: b.peel.1, b.peel.2.gsub sels)
    rw [peel_gsub sels b]

theorem no0_peel : ∀ e : CSrc, no0 e = true → no0 e.peel.2 = true ∧ ¬ 0 ∈ e.peel.1
  | .glob _, h => ⟨h, List.not_mem_nil⟩
  | .var _, h => ⟨h, List.not_mem_nil⟩
  | .app _ _, h => ⟨h, List.not_mem_nil⟩
  | .lam x b, h => by
    have h' : (x != 0 && no0 b) = true := h
    rw [Bool.and_eq_true] at h'
    have ih := no0_peel b h'.2
    refine ⟨ih.1, fun hm => ?_⟩
    cases List.mem_cons.mp hm with
    | inl e => rw [← e] at h'; exact absurd h'.1 (by decide)
    | inr hm' => exact ih.2 hm'

/-- Instantiating one body in related environments. -/
theorem inst_R {ρ ρ' : Nat → Cl} (h : ∀ i, R Gs (ρ i) (ρ' i)) :
    ∀ (sc sc' : List Nat) (e : CSrc), R Gs (inst sc ρ e) (inst sc' ρ' e)
  | _, _, .glob n => .gref n
  | _, _, .var x => h x
  | sc, sc', .app f a => .app (inst_R h sc sc' f) (inst_R h sc sc' a)
  | _, _, .lam _ _ => .clo h

/-- **Instantiating a member's body and its rewriting**: where the first
    names a member, the second projects it from the group. -/
theorem inst_gR {G : Grp} (hG : Gs G) {ρ ρ' : Nat → Cl} (h : ∀ i, i ≠ 0 → R Gs (ρ i) (ρ' i))
    (h0 : ρ' 0 = .gref G.grp) :
    ∀ (sc sc' : List Nat) (e : CSrc), no0 e = true →
      R Gs (inst sc ρ e) (inst sc' ρ' (e.gsub G.sels))
  | _, sc', .glob m, _ => by
    show R Gs (.gref m) (inst sc' ρ' (CSrc.gsub G.sels (.glob m)))
    unfold CSrc.gsub
    cases hm : G.sels.lookup m with
    | none => exact .gref m
    | some s =>
      show R Gs (.gref m) (.app (.gref s) (ρ' 0))
      rw [h0]
      exact .sel hG hm
  | _, _, .var x, hx => by
    have hx' : (x != 0) = true := hx
    exact h x (by simpa using hx')
  | sc, sc', .app f a, he => by
    have he' : (no0 f && no0 a) = true := he
    rw [Bool.and_eq_true] at he'
    exact .app (inst_gR hG h h0 sc sc' f he'.1) (inst_gR hG h h0 sc sc' a he'.2)
  | sc, sc', .lam x b, he => by
    have hp := no0_peel (.lam x b) he
    show R Gs (.clo _ (x :: b.peel.1) b.peel.2 ρ)
      (.clo _ (x :: (b.gsub G.sels).peel.1) (b.gsub G.sels).peel.2 ρ')
    rw [peel_gsub]
    exact .gclo hG h h0 hp.1 hp.2

end

-- ---------------------------------------------------------------------------
-- Applications of lists, in the source
-- ---------------------------------------------------------------------------

theorem inst_foldl_app (sc : List Nat) (ρ : Nat → Cl) (g : Nat → CSrc) : ∀ (l : List Nat) (h : CSrc),
    inst sc ρ (l.foldl (fun acc i => .app acc (g i)) h) =
      (inst sc ρ h).apps (l.map fun i => inst sc ρ (g i))
  | [], _ => rfl
  | i :: l, h => inst_foldl_app sc ρ g l (.app h (g i))

theorem overrideCl_append (ρ : Nat → Cl) : ∀ (xs ys : List Nat) (as bs : List Cl),
    as.length = xs.length →
    overrideCl ρ (xs ++ ys) (as ++ bs) = overrideCl (overrideCl ρ xs as) ys bs
  | [], _, [], _, _ => by
    show overrideCl ρ _ _ = overrideCl ρ _ _
    rfl
  | x :: xs, ys, a :: as, bs, h =>
    overrideCl_append (updCl ρ x a) xs ys as bs (Nat.succ.inj h)
  | [], _, _ :: _, _, h => by cases h
  | _ :: _, _, [], _, h => by cases h

theorem overrideCl_range (ρ : Nat → Cl) (F : Nat → Cl) : ∀ L,
    overrideCl ρ (List.range L) ((List.range L).map F) = fun y => if y < L then F y else ρ y
  | 0 => funext fun y => (if_neg (Nat.not_lt_zero y)).symm
  | L + 1 => by
    have e : List.range (L + 1) = List.range L ++ [L] := List.range_succ
    rw [e, List.map_append, overrideCl_append ρ _ _ _ _ (by rw [List.length_map]),
      overrideCl_range ρ F L]
    funext y
    show (if y = L then F L else if y < L then F y else ρ y) = if y < L + 1 then F y else ρ y
    by_cases h1 : y = L
    · rw [if_pos h1, if_pos (by omega), h1]
    · by_cases h2 : y < L
      · rw [if_neg h1, if_pos h2, if_pos (by omega)]
      · rw [if_neg h1, if_neg h2, if_neg (by omega)]

theorem map_range_congr {α : Type} {f g : Nat → α} : ∀ L, (∀ i, i < L → f i = g i) →
    (List.range L).map f = (List.range L).map g
  | 0, _ => rfl
  | L + 1, h => by
    rw [List.range_succ, List.map_append, List.map_append,
      map_range_congr L (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    show _ ++ [f L] = _ ++ [g L]
    rw [h L (Nat.lt_succ_self L)]

-- ---------------------------------------------------------------------------
-- A member's projection runs to its code
-- ---------------------------------------------------------------------------

section
variable {P P' : Nm → Option GDef} {G : Grp}

/-- **A member's projection from the group, applied, runs to its code's
    body**: `sel_j grp args` unrolls the group once, builds the tuple of
    codes, picks the `j`-th and applies it to the group and the arguments. -/
theorem member_run (hG : GrpOK P P' G) {s : Nm} {j : Nat} {ps : List Nat} {b : CSrc}
    (hj : j < G.n)
    (hs : P' s = some (.eqn ⟨[0], none, .app (.var 0) (.glob (G.pick j))⟩))
    (hp : P' (G.pick j) = some (.eqn ⟨List.range G.n, none, .var j⟩))
    (hc : P' (G.code j) = some (.eqn ⟨0 :: ps, none, b.gsub G.sels⟩))
    (args : List Cl) (hl : args.length = ps.length) :
    SSteps P' ((Cl.app (.gref s) (.gref G.grp)).apps args)
      (inst (0 :: ps) (overrideCl junk (0 :: ps) (.gref G.grp :: args)) (b.gsub G.sels)) := by
  -- the codes, each applied to the group
  let C : Nat → Cl := fun i => .app (.gref (G.code i)) (.gref G.grp)
  let codes : List Cl := (List.range G.n).map C
  -- sel_j grp  →  grp pick_j
  have s1 : SStep P' (Cl.app (.gref s) (.gref G.grp)) (.app (.gref G.grp) (.gref (G.pick j))) :=
    SStep.delta (args := [.gref G.grp]) hs rfl
  -- grp  →  gen grp
  have s2 : SStep P' (.gref G.grp) (.app (.gref G.gen) (.gref G.grp)) :=
    SStep.fix (args := []) hG.grp rfl
  -- gen grp  →  tuple (code_0 grp) … (code_(n-1) grp)
  have s3 : SStep P' (Cl.app (.gref G.gen) (.gref G.grp)) ((Cl.gref G.tuple).apps codes) := by
    have h := SStep.delta (P := P') (args := [.gref G.grp]) hG.gen rfl
    have e : inst [0] (overrideCl junk [0] [.gref G.grp]) G.genBody = (Cl.gref G.tuple).apps codes := by
      unfold Grp.genBody
      rw [inst_foldl_app]
      rfl
    rw [e] at h
    exact h
  -- tuple codes pick_j  →  pick_j codes
  have s4 : SStep P' (((Cl.gref G.tuple).apps codes).app (.gref (G.pick j)))
      ((Cl.gref (G.pick j)).apps codes) := by
    let F : Nat → Cl := fun i => if i < G.n then C i else .gref (G.pick j)
    have eF : codes ++ [.gref (G.pick j)] = (List.range (G.n + 1)).map F := by
      rw [List.range_succ, List.map_append]
      show codes ++ _ = (List.range G.n).map F ++ [F G.n]
      rw [map_range_congr G.n (f := F) (g := C) (fun i hi => if_pos hi)]
      show _ = _ ++ [if G.n < G.n then C G.n else .gref (G.pick j)]
      rw [if_neg (Nat.lt_irrefl _)]
    have h := SStep.delta (P := P') (args := codes ++ [.gref (G.pick j)]) hG.tuple
      (by rw [eF, List.length_map])
    rw [Cl.apps_append] at h
    have e : inst (List.range (G.n + 1)) (overrideCl junk (List.range (G.n + 1)) (codes ++ [.gref (G.pick j)]))
        (appVars (.var G.n) G.n) = (Cl.gref (G.pick j)).apps codes := by
      rw [eF, overrideCl_range]
      unfold appVars
      rw [inst_foldl_app]
      show (if G.n < G.n + 1 then F G.n else junk G.n).apps
          ((List.range G.n).map fun i => if i < G.n + 1 then F i else junk i) = _
      rw [if_pos (Nat.lt_succ_self _)]
      show (if G.n < G.n then C G.n else Cl.gref (G.pick j)).apps _ = _
      rw [if_neg (Nat.lt_irrefl _),
        map_range_congr G.n (g := C) (fun i hi => by
          show (if i < G.n + 1 then F i else junk i) = C i
          rw [if_pos (Nat.lt_succ_of_lt hi)]
          exact if_pos hi)]
    rw [e] at h
    exact h
  -- pick_j codes  →  code_j grp
  have s5 : SStep P' ((Cl.gref (G.pick j)).apps codes) (C j) := by
    have h := SStep.delta (P := P') (args := codes) hp (by rw [List.length_map])
    have e : inst (List.range G.n) (overrideCl junk (List.range G.n) codes) (.var j) = C j := by
      show overrideCl junk (List.range G.n) ((List.range G.n).map C) j = C j
      rw [overrideCl_range]
      exact if_pos hj
    rw [e] at h
    exact h
  -- code_j grp args  →  its body
  have s6 : SStep P' ((C j).apps args)
      (inst (0 :: ps) (overrideCl junk (0 :: ps) (.gref G.grp :: args)) (b.gsub G.sels)) :=
    SStep.delta (args := .gref G.grp :: args) hc (congrArg Nat.succ hl)
  exact (SSteps.single (s1.apps_left args)).trans <|
    (SSteps.single ((SStep.left (.gref (G.pick j)) s2).apps_left args)).trans <|
    (SSteps.single ((SStep.left (.gref (G.pick j)) s3).apps_left args)).trans <|
    (SSteps.single (s4.apps_left args)).trans <|
    (SSteps.single (s5.apps_left args)).trans (SSteps.single s6)

end

-- ---------------------------------------------------------------------------
-- The simulation
-- ---------------------------------------------------------------------------

section
variable {P P' : Nm → Option GDef} {Gs : Grp → Prop}

/-- A member's body, run from its projection: the target of `member_run` is
    related to the member's own step. -/
theorem member_body {G : Grp} (hG : Gs G) {ps : List Nat} {b : CSrc} (hb : no0 b = true)
    (hps : ¬ 0 ∈ ps) {args args' : List Cl} (ha : All2 (R Gs) args args') :
    R Gs (inst ps (overrideCl junk ps args) b)
      (inst (0 :: ps) (overrideCl junk (0 :: ps) (.gref G.grp :: args')) (b.gsub G.sels)) := by
  refine inst_gR hG (ρ' := overrideCl junk (0 :: ps) (.gref G.grp :: args')) ?_ ?_ _ _ b hb
  · intro i hi
    show R Gs (overrideCl junk ps args i) (overrideCl (updCl junk 0 (.gref G.grp)) ps args' i)
    refine R.override' (fun y hy => ?_) ha i hi
    unfold updCl
    rw [if_neg hy]
    exact R.junk y
  · show overrideCl (updCl junk 0 (.gref G.grp)) ps args' 0 = _
    rw [override_zero hps]
    unfold updCl
    exact if_pos rfl

/-- **The simulation of a program with groups by the program without.**  If
    `c` steps to `c1` in `P` and `c'` stands for `c`, then `c'` runs in `P'`
    to a term that stands for `c1`. -/
theorem sim_group (hD : Desugars P P' Gs) {c c1 : Cl} (hs : SStep P c c1) :
    ∀ {c' : Cl}, R Gs c c' → ∃ c1', SSteps P' c' c1' ∧ R Gs c1 c1' := by
  induction hs with
  | @beta caps ps b ρ args hl =>
    intro c' hR
    cases R.apps_inv hR with | intro f' h => cases h with | intro args' h =>
    have hl' : args'.length = ps.length := h.2.2.length.symm.trans hl
    cases h.2.1 with
    | clo hρ =>
      rw [h.1]
      exact ⟨_, .single (.beta hl'), inst_R (R.override hρ h.2.2) _ _ _⟩
    | gclo hG hρ h0 hb hps =>
      rw [h.1]
      refine ⟨_, .single (.beta hl'), inst_gR hG (R.override' hρ h.2.2) ?_ _ _ _ hb⟩
      rw [override_zero hps]
      exact h0
  | @delta n ps b args hP hl =>
    intro c' hR
    cases R.apps_inv hR with | intro f' h => cases h with | intro args' h =>
    have hl' : args'.length = ps.length := h.2.2.length.symm.trans hl
    -- a member, reached by its projection
    have viaSel : ∀ {G : Grp} {s : Nm}, Gs G → G.sels.lookup n = some s →
        ∃ c1', SSteps P' ((Cl.app (.gref s) (.gref G.grp)).apps args') c1' ∧
          R Gs (inst ps (overrideCl junk ps args) b) c1' := by
      intro G s hG hm
      cases (hD.ok G hG).mem n s hm with | intro j hmem =>
      cases hmem with | intro ps' hmem => cases hmem with | intro b' hmem =>
      have e := hmem.2.1.symm.trans hP
      cases e
      exact ⟨_, member_run (hD.ok G hG) hmem.1 hmem.2.2.2.2.2.1 hmem.2.2.2.2.2.2.1
          hmem.2.2.2.2.2.2.2 args' hl',
        member_body hG hmem.2.2.1 hmem.2.2.2.1 h.2.2⟩
    cases h.2.1 with
    | gref _ =>
      rw [h.1]
      cases hD.cls n _ hP with
      | inl e =>
        exact ⟨_, .single (.delta e hl'), inst_R (R.override R.junk h.2.2) _ _ _⟩
      | inr hm =>
        cases hm with | intro G hm => cases hm with | intro s hm =>
        cases (hD.ok G hm.1).mem n s hm.2 with | intro j hmem =>
        cases hmem with | intro ps' hmem => cases hmem with | intro b' hmem =>
        cases viaSel hm.1 hm.2 with
        | intro c1' hc =>
          have d : SStep P' (.gref n) (.app (.gref s) (.gref G.grp)) :=
            SStep.delta (args := []) hmem.2.2.2.2.1 rfl
          exact ⟨c1', (SSteps.single (d.apps_left args')).trans hc.1, hc.2⟩
    | sel hG hm =>
      rw [h.1]
      exact viaSel hG hm
  | @fix n s ps b args hP hl =>
    intro c' hR
    cases R.apps_inv hR with | intro f' h => cases h with | intro args' h =>
    have hl' : args'.length = ps.length := h.2.2.length.symm.trans hl
    have notMem : ∀ {G : Grp} {s' : Nm}, Gs G → G.sels.lookup n = some s' → False := by
      intro G s' hG hm
      cases (hD.ok G hG).mem n s' hm with | intro j hmem =>
      cases hmem with | intro ps' hmem => cases hmem with | intro b' hmem =>
      have e := hmem.2.1.symm.trans hP
      cases e
    cases h.2.1 with
    | gref _ =>
      rw [h.1]
      cases hD.cls n _ hP with
      | inl e =>
        exact ⟨_, .single (.fix e hl'),
          inst_R (R.override R.junk (.cons (.gref n) h.2.2)) _ _ _⟩
      | inr hm =>
        cases hm with | intro G hm => cases hm with | intro s' hm =>
        exact absurd (notMem hm.1 hm.2) id
    | sel hG hm => exact absurd (notMem hG hm) id
  | @ctor n a j m fs ks hP hj hf hk =>
    intro c' hR
    cases R.apps_inv hR with | intro f' h => cases h with | intro args' h =>
    cases All2.split h.2.2 with | intro fs' h' => cases h' with | intro ks' h' =>
    have notMem : ∀ {G : Grp} {s' : Nm}, Gs G → G.sels.lookup n = some s' → False := by
      intro G s' hG hm
      cases (hD.ok G hG).mem n s' hm with | intro j' hmem =>
      cases hmem with | intro ps' hmem => cases hmem with | intro b' hmem =>
      have e := hmem.2.1.symm.trans hP
      cases e
    cases h.2.1 with
    | gref _ =>
      rw [h.1, h'.1]
      cases hD.cls n _ hP with
      | inl e =>
        exact ⟨_, .single (.ctor e hj (h'.2.1.length.symm.trans hf)
            (h'.2.2.length.symm.trans hk)),
          R.apps (All2.getD (.const K) h'.2.2 j) h'.2.1⟩
      | inr hm =>
        cases hm with | intro G hm => cases hm with | intro s' hm =>
        exact absurd (notMem hm.1 hm.2) id
    | sel hG hm => exact absurd (notMem hG hm) id
  | left a _ ih =>
    intro c' hR
    cases hR with
    | app hf ha =>
      cases ih hf with
      | intro f1 h => exact ⟨_, SSteps.left _ h.1, .app h.2 ha⟩
  | right f _ ih =>
    intro c' hR
    cases hR with
    | app hf ha =>
      cases ih ha with
      | intro a1 h => exact ⟨_, SSteps.right _ h.1, .app hf h.2⟩

/-- **The simulation, for runs.** -/
theorem sim_group_steps (hD : Desugars P P' Gs) {c c1 : Cl} (hs : SSteps P c c1) :
    ∀ {c' : Cl}, R Gs c c' → ∃ c1', SSteps P' c' c1' ∧ R Gs c1 c1' := by
  induction hs with
  | refl c => exact fun hR => ⟨_, .refl _, hR⟩
  | step s _ ih =>
    intro c' hR
    cases sim_group hD s hR with
    | intro c2 h2 =>
      cases ih h2.2 with
      | intro c3 h3 => exact ⟨c3, h2.1.trans h3.1, h3.2⟩

/-- **Mutual recursion, compiled.**  Let `P` be a program with groups of
    mutually recursive equations, `P'` the program with each group replaced
    by its equations, and `genv` what the compiler gives for `P'`.  If `c`
    runs to `c1` in `P`, `c'` stands for `c`, and `t` is a compiled form of
    `c'`, then `t` weakly reduces to a compiled form of a term that stands
    for `c1`. -/
theorem simulation_groups {genv : Nm → Term} (hD : Desugars P P' Gs) (hF : Fixed P' genv)
    {c c1 c' : Cl} (hs : SSteps P c c1) (hR : R Gs c c') {t : Term} (ht : Tr genv P' c' t) :
    ∃ c1' t', WSteps t t' ∧ R Gs c1 c1' ∧ Tr genv P' c1' t' := by
  cases sim_group_steps hD hs hR with
  | intro c1' h =>
    cases simulation_steps hF h.1 ht with
    | intro t' h' => exact ⟨c1', t', h'.1, h.2, h'.2⟩

end

end SimGroup
