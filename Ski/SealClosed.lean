import Ski.Seal
open Term HnfS
open SteeredLoop (on)

/-!
# SealClosed: no pure unit seals a rest with a live entry across one entry; no pure term performs the zip round
# uniformly

Head reduction only (`ParityStack.Hd`).  Two inert marks: `K` stands for a rest, `I` for a live entry.

THE QUESTION (from `Seal`).  Let `F` (a unit) and `σ` (an entry between) be BOTH FREE OF `K` AND `I`, `F` not the
atom `S`.  Can the head run from `F K σ I` form the node `K ⬝ I` (the rest sealed with the live entry across the one
entry `σ`)?

THE ANSWER: no (`copies_no`; over pure S-terms `copies_no_pure`, with `pure_iff`: free of `K` and `I` is exactly
pure).  No term of the head run, the final term included, contains the node `K ⬝ I` anywhere.  The atom `S` is
excluded because there the answer is yes: `S K S I ⇒¹ K I (S I)` (`hF_needed`).

THE ARGUMENT.  On the list of top-spine arguments (the entries), a head step is
`[e₁, e₂, e₃] ++ R ↦ args e₁ ++ [e₃, e₂ e₃] ++ R`.  Count the entries that contain `K` and the entries headed by `K`:
while the head is `S` neither count falls (an `S`-headed called entry containing `K` has an argument containing `K`).
The last entry is never the atom `K` (it changes only at a three-entry step, and then becomes an application).  A
dangerous end is excluded by the forward invariant `Q` (`q_step`, `q_hd`, `q_end`, `q_start`).  The start
`a K (b K) σ` has two `K`-containing entries, one of them `K`-headed; from there the counts stay frozen only while
every called entry is free of `K`, and the first three-entry step breaks the freeze, so every reachable two-entry
`S x y` has both entries `K`-headed and neither is dangerous.  Hence `¬ Danger (S a b K σ)` (`no_danger_open`), and,
lifting along `F`'s own run (`lift_or_short`, `never_S`), `¬ Danger (F K σ)` (`no_danger_unit`).  With
`Seal.clear_of_not_danger` the answer follows.  Danger has a finite witness, so only finitely many steps of `F` are
examined and a divergent unit needs no separate case; no hand step is used.

CONSEQUENCE.  With `Seal.zip_round_gives_seal`: no pure fixed term `x` performs the zip round
`x h J v ⇒ⁿ Y (v (h v)) …` uniformly in `h`, `J` and `v`, even with the step count depending on the instance
(`no_zip_round`; the single instance `h := K`, `J := σ`, `v := I` in `no_zip_inst`, and at the atom `S` in
`atomS_no_zip_inst`).

WHAT THIS DOES NOT COVER.  Rounds that use the structure of `h`, `J` or `v`; fixed terms containing a mark; units
containing the token; two or more entries between the rest and the live entry; entries behind the live entry; the
rest not directly behind the unit; acting through the parts of a fired token; targets other than `Y (v (h v))`; the
first-call law's separate open case for compound units (`FirstCall`, a different statement).  Seal's "`¬ Danger` is
sufficient for no, not known to be necessary" is not decided here.  No claim about universality.  Two or more entries
between, entries behind the live entry, and pure entries between the unit and the rest are answered no in
`SealLayouts` (`layout_between`, `layout_behind`, `layout_prefix`, `layout_ext`).

AFTER REVIEW (statement fidelity; mechanical check; hand re-derivation).  Every result elaborates with no `sorry`, no
`native_decide`, no axiom declaration and no `set_option`; `#print axioms` on every declaration gives `propext` and
`Quot.sound` only (several use none).  `copies_no` is exactly the open question of the `Routes` and `Seal` headers.
Its hypotheses are `F`, `σ` free of `K` and of `I` (equivalently pure S-terms: `pure_iff`), and `F ≠ S` is syntactic,
so only the atom is excluded.  Its conclusion covers every term of every head run (`Hd`, S-headed steps; the final
term included) and any subterm (`Occ`).  The hypothesis `F ≠ S` is necessary (`hF_needed`: `S K S I ⇒¹ K I (S I)`).
The invariant `Q` was re-derived by hand on the step `[e₁, e₂, e₃] ++ R ↦ args e₁ ++ [e₃, e₂ e₃] ++ R`:
- the count of `K`-carrying entries does not decrease (an S-headed called entry carrying `K` has an argument carrying
  `K`);
- the count of `K`-headed entries does not decrease;
- the last entry, and the first entry of a two-entry state, are never the atom `K`;
- from `a K (b K) σ` (counts 2 and 1) the counts can only stay frozen while every called entry is `K`-free, and the
  first three-entry step breaks the freeze.
So every reachable two-entry `S x y` has both entries `K`-headed, and neither is dangerous.  `Q` excludes the near
miss (`near_not_Q`), consistent with `Seal.near_miss_danger`.  Seal's hand steps (3) and (4) are not used: the lift
`lift_or_short` works on the finite witness run of `Danger (F K σ)`, so divergent units need no separate case.
Consequence: no pure fixed term performs the zip round uniformly in `h`, `J`, `v` (`no_zip_round`, also when the step
count depends on the instance).  Scope: one entry between, the rest directly behind the unit, the live entry last; a
round that uses the structure of `h`, `J` or `v`, units holding a mark, two entries between, or entries behind the
live entry are not covered.  No claim about universality.  The results `pure_iff`, `copies_no_pure`, `hF_needed`,
`near_not_Q`, `atomS_no_zip_inst`, `no_zip_inst` and `no_zip_round` were contributed by the review itself: they are
kernel-checked and gated, but have had no second reading.
-/

namespace SealClosed
open ParityReader (hdS hdK)
open ParityStack (Hd)
open WriteCompare (Occ)
open FreeRound (hasK)
open Seal (Danger DangerA)

/-! ## 1. Counting -/

def bn : Bool → Nat
  | true => 1
  | false => 0

/-- entries containing `K` -/
def cK : List Term → Nat
  | [] => 0
  | x :: l => bn (hasK x) + cK l

/-- entries whose head is `K` -/
def cH : List Term → Nat
  | [] => 0
  | x :: l => bn (hdK x) + cH l

theorem cK_append : ∀ (l m : List Term), cK (l ++ m) = cK l + cK m
  | [], m => by simp [cK]
  | x :: l, m => by
    show bn (hasK x) + cK (l ++ m) = bn (hasK x) + cK l + cK m
    rw [cK_append l m]; omega

theorem cH_append : ∀ (l m : List Term), cH (l ++ m) = cH l + cH m
  | [], m => by simp [cH]
  | x :: l, m => by
    show bn (hdK x) + cH (l ++ m) = bn (hdK x) + cH l + cH m
    rw [cH_append l m]; omega

theorem cK_pos {l : List Term} {x : Term} (hx : x ∈ l) (h : hasK x = true) : 1 ≤ cK l := by
  induction l with
  | nil => cases hx
  | cons y l ih =>
    show 1 ≤ bn (hasK y) + cK l
    rcases List.mem_cons.1 hx with e | hm
    · subst e; rw [h]; show 1 ≤ 1 + cK l; omega
    · have := ih hm; omega

theorem cH_pos {l : List Term} {x : Term} (hx : x ∈ l) (h : hdK x = true) : 1 ≤ cH l := by
  induction l with
  | nil => cases hx
  | cons y l ih =>
    show 1 ≤ bn (hdK y) + cH l
    rcases List.mem_cons.1 hx with e | hm
    · subst e; rw [h]; show 1 ≤ 1 + cH l; omega
    · have := ih hm; omega

theorem hasK_of_hdK : ∀ {x : Term}, hdK x = true → hasK x = true
  | K, _ => rfl
  | S, h => by cases h
  | I, h => by cases h
  | f ⬝ y, h => by
    have : hasK f = true := hasK_of_hdK (x := f) h
    exact (FreeRound.hasK_app f y).2 (.inl this)

theorem hdS_false_of_hdK {x : Term} (h : hdK x = true) : hdS x = false := by
  cases e : hdS x with
  | false => rfl
  | true => rw [ParityReader.hdK_of_hdS e] at h; cases h

theorem hdK_false_of_noK {x : Term} (h : hasK x = false) : hdK x = false := by
  cases e : hdK x with
  | false => rfl
  | true => rw [hasK_of_hdK e] at h; cases h

theorem cK_zero : ∀ {l : List Term}, (∀ x ∈ l, hasK x = false) → cK l = 0
  | [], _ => rfl
  | x :: l, h => by
    show bn (hasK x) + cK l = 0
    rw [h x (List.mem_cons_self ..), cK_zero (fun y hy => h y (List.mem_cons_of_mem _ hy))]; rfl

theorem cH_zero : ∀ {l : List Term}, (∀ x ∈ l, hasK x = false) → cH l = 0
  | [], _ => rfl
  | x :: l, h => by
    show bn (hdK x) + cH l = 0
    rw [hdK_false_of_noK (h x (List.mem_cons_self ..)), cH_zero (fun y hy => h y (List.mem_cons_of_mem _ hy))]; rfl

theorem hasK_on_iff : ∀ (l : List Term) (h : Term), hasK (on h l) = true ↔ hasK h = true ∨ ∃ x ∈ l, hasK x = true
  | [], h => by simp
  | y :: l, h => by
    show hasK (on (h ⬝ y) l) = true ↔ _
    rw [hasK_on_iff l (h ⬝ y), FreeRound.hasK_app]
    constructor
    · rintro ((h1 | h1) | ⟨x, hx, h2⟩)
      · exact .inl h1
      · exact .inr ⟨y, List.mem_cons_self .., h1⟩
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx, h2⟩
    · rintro (h1 | ⟨x, hx, h2⟩)
      · exact .inl (.inl h1)
      · rcases List.mem_cons.1 hx with e | hm
        · subst e; exact .inl (.inr h2)
        · exact .inr ⟨x, hm, h2⟩

theorem hdS_on : ∀ (l : List Term) (h : Term), hdS (on h l) = hdS h
  | [], _ => rfl
  | y :: l, h => by show hdS (on (h ⬝ y) l) = hdS h; rw [hdS_on l]; rfl

/-- an `S`-headed term containing `K` has an argument containing `K` -/
theorem argK_of_hdS {a : Term} (hs : hdS a = true) (hk : hasK a = true) : ∃ x ∈ GrowthWall.args a, hasK x = true := by
  have e : a = on S (GrowthWall.args a) := by rw [← GrowthWall.hdS_hd hs, GrowthWall.on_hd_args]
  rw [e, hasK_on_iff] at hk
  rcases hk with h | h
  · cases h
  · exact h

/-- a `K`-free term has `K`-free arguments -/
theorem args_noK {a : Term} (hk : hasK a = false) : ∀ x ∈ GrowthWall.args a, hasK x = false := by
  intro x hx
  cases e : hasK x with
  | false => rfl
  | true =>
    have : hasK (on (GrowthWall.hd a) (GrowthWall.args a)) = true := (hasK_on_iff _ _).2 (.inr ⟨x, hx, e⟩)
    rw [GrowthWall.on_hd_args] at this
    rw [this] at hk; cases hk

theorem last_append {pre r : List Term} (hr : r ≠ []) : (pre ++ r).getLast? = r.getLast? := by
  rw [List.getLast?_append]
  cases e : r.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 e) hr
  | some z => rfl

theorem last_snoc (pre : List Term) (z : Term) : (pre ++ [z]).getLast? = some z :=
  (last_append (pre := pre) (r := [z]) (by simp)).trans rfl

/-! ## 2. The invariant -/

/-- doomed: too many `K`-entries for a dangerous end -/
def Doom (l : List Term) : Prop := 3 ≤ cK l ∨ 2 ≤ cH l

/-- the frozen configuration: two `K`-entries, one of them `K`-headed, every other `K`-entry has a `K`-headed
argument, the last entry is `K`-free -/
def Norm (l : List Term) : Prop :=
  cK l = 2 ∧ cH l = 1 ∧ (∀ x ∈ l, hasK x = true → hdK x = false → ∃ y ∈ GrowthWall.args x, hdK y = true) ∧
    (∀ z, l.getLast? = some z → hasK z = false)

def R (l : List Term) : Prop :=
  (∀ z, l.getLast? = some z → z ≠ K) ∧ (∀ x y, l = [x, y] → x ≠ K) ∧ (Doom l ∨ Norm l)

/-- **The forward invariant.** -/
def Q (t : Term) : Prop := (hdS t = false ∧ t ≠ K) ∨ (hdS t = true ∧ R (GrowthWall.args t))

theorem on_ne_K (a c : Term) (r : List Term) : on a (c :: r) ≠ K := by
  obtain ⟨p, q, e⟩ := Routes.on_app_is_app r a c
  rw [show on a (c :: r) = on (a ⬝ c) r from rfl, e]; intro h; cases h

/-- **One step keeps `Q`.** -/
theorem q_step {t u : Term} (hs : hdS t = true) (h : step? t = some u) (g : Q t) : Q u := by
  obtain ⟨a, b, c, r, ht, hu, -, hargs⟩ := Adjacency.step_entries hs h
  have gR : R (a :: b :: c :: r) := by
    rcases g with ⟨h0, -⟩ | ⟨-, g⟩
    · rw [hs] at h0; cases h0
    · rw [ht, Adjacency.args_onS] at g; exact g
  obtain ⟨gL, -, gD⟩ := gR
  have hdu : hdS u = hdS a := by rw [hu, hdS_on]
  cases ha : hdS a with
  | false => exact .inl ⟨hdu.trans ha, hu ▸ on_ne_K a c _⟩
  | true =>
  refine .inr ⟨hdu.trans ha, ?_⟩
  rw [hargs]
  have haK : hdK a = false := ParityReader.hdK_of_hdS ha
  -- the counts, before and after
  have eKo : cK (a :: b :: c :: r) = bn (hasK a) + bn (hasK b) + bn (hasK c) + cK r := by
    show bn (hasK a) + (bn (hasK b) + (bn (hasK c) + cK r)) = _; omega
  have eHo : cH (a :: b :: c :: r) = bn (hdK a) + bn (hdK b) + bn (hdK c) + cH r := by
    show bn (hdK a) + (bn (hdK b) + (bn (hdK c) + cH r)) = _; omega
  have eKn : cK (GrowthWall.args a ++ c :: (b ⬝ c) :: r) =
      cK (GrowthWall.args a) + bn (hasK c) + bn (hasK b || hasK c) + cK r := by
    rw [cK_append]; show _ + (bn (hasK c) + (bn (hasK b || hasK c) + cK r)) = _; omega
  have eHn : cH (GrowthWall.args a ++ c :: (b ⬝ c) :: r) =
      cH (GrowthWall.args a) + bn (hdK c) + bn (hdK b) + cH r := by
    rw [cH_append]; show _ + (bn (hdK c) + (bn (hdK b) + cH r)) = _; omega
  have monoK : cK (a :: b :: c :: r) ≤ cK (GrowthWall.args a ++ c :: (b ⬝ c) :: r) := by
    rw [eKo, eKn]
    have h1 : bn (hasK a) ≤ cK (GrowthWall.args a) := by
      cases hk : hasK a with
      | false => exact Nat.zero_le _
      | true => obtain ⟨x, hx, hxk⟩ := argK_of_hdS ha hk; exact cK_pos hx hxk
    have h2 : bn (hasK b) ≤ bn (hasK b || hasK c) := by
      cases hasK b <;> cases hasK c <;> decide
    omega
  have monoH : cH (a :: b :: c :: r) ≤ cH (GrowthWall.args a ++ c :: (b ⬝ c) :: r) := by
    rw [eHo, eHn, haK]; show 0 + _ + _ + _ ≤ _; omega
  -- the last entry and the two-entry case
  have hL : ∀ z, (GrowthWall.args a ++ c :: (b ⬝ c) :: r).getLast? = some z → z ≠ K := by
    intro z hz
    rcases List.eq_nil_or_concat r with e | ⟨r', w, e⟩
    · subst e
      rw [show GrowthWall.args a ++ [c, b ⬝ c] = (GrowthWall.args a ++ [c]) ++ [b ⬝ c] by simp,
        last_snoc] at hz
      injection hz with hz; subst hz; intro h; cases h
    · have e1 : (GrowthWall.args a ++ c :: (b ⬝ c) :: r).getLast? = r.getLast? := by
        have := last_append (pre := GrowthWall.args a ++ [c, b ⬝ c]) (r := r) (by simp [e]); simpa using this
      have e2 : (a :: b :: c :: r).getLast? = r.getLast? := by
        have := last_append (pre := [a, b, c]) (r := r) (by simp [e]); simpa using this
      rw [e1] at hz; exact gL z (e2 ▸ hz)
  have h2 : ∀ x y, GrowthWall.args a ++ c :: (b ⬝ c) :: r = [x, y] → x ≠ K := by
    intro x y e
    cases e1 : GrowthWall.args a with
    | cons p ps =>
      rw [e1] at e; have := congrArg List.length e; simp at this; omega
    | nil =>
      rw [e1] at e
      cases r with
      | cons p ps => have := congrArg List.length e; simp at this
      | nil =>
        simp at e; obtain ⟨e3, -⟩ := e; subst e3
        exact gL c (by simp)
  refine ⟨hL, h2, ?_⟩
  -- the counts
  by_cases hD : 3 ≤ cK (GrowthWall.args a ++ c :: (b ⬝ c) :: r) ∨ 2 ≤ cH (GrowthWall.args a ++ c :: (b ⬝ c) :: r)
  · exact .inl hD
  refine .inr ?_
  have hD' : ¬ (3 ≤ cK (GrowthWall.args a ++ c :: (b ⬝ c) :: r)) ∧
      ¬ (2 ≤ cH (GrowthWall.args a ++ c :: (b ⬝ c) :: r)) := ⟨fun h => hD (.inl h), fun h => hD (.inr h)⟩
  have gN : Norm (a :: b :: c :: r) := by
    rcases gD with gD | gD
    · exfalso; rcases gD with gD | gD
      · exact hD'.1 (Nat.le_trans gD monoK)
      · exact hD'.2 (Nat.le_trans gD monoH)
    · exact gD
  obtain ⟨nK, nH, nA, nL⟩ := gN
  -- `a` is `K`-free: else its `K`-headed argument would make two `K`-headed entries
  have haK' : hasK a = false := by
    cases hk : hasK a with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨y, hy, hyk⟩ := nA a (List.mem_cons_self ..) hk haK
      have p1 := cH_pos hy hyk
      rw [eHo, haK] at nH
      have := hD'.2
      rw [eHn] at this
      exact this (by show 2 ≤ _; simp only [bn] at nH ⊢; omega)
  have argsK : ∀ x ∈ GrowthWall.args a, hasK x = false := args_noK haK'
  have cKa : cK (GrowthWall.args a) = 0 := cK_zero argsK
  have cHa : cH (GrowthWall.args a) = 0 := cH_zero argsK
  -- the last entry is unchanged: `r` is not empty
  have hr : r ≠ [] := by
    intro e; subst e
    have hc : hasK c = false := nL c (by simp)
    rw [eKo, haK', hc] at nK
    have hb : hasK b = true := by
      cases hkb : hasK b with
      | true => rfl
      | false => rw [hkb] at nK; simp [bn, cK] at nK
    -- `b` is the `K`-headed one; `a` called: but `a` is `K`-free and `c` too: three entries hold one `K`-entry
    rw [hb] at nK; simp [bn, cK] at nK
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := monoK; have := hD'.1; omega
  · have := monoH; have := hD'.2; omega
  · intro x hx hxk hxh
    rcases List.mem_append.1 hx with hx | hx
    · rw [argsK x hx] at hxk; cases hxk
    rcases List.mem_cons.1 hx with e | hx
    · subst e; exact nA x (by simp) hxk hxh
    rcases List.mem_cons.1 hx with e | hx
    · subst e
      cases hkb : hasK b with
      | true =>
        obtain ⟨y, hy, hyh⟩ := nA b (by simp) hkb hxh
        exact ⟨y, by rw [GrowthWall.args_app]; exact List.mem_append_left _ hy, hyh⟩
      | false =>
        exfalso
        have hkc : hasK c = true := by
          have := (FreeRound.hasK_app b c).1 hxk; rw [hkb] at this; simpa using this
        have := hD'.1
        rw [eKn, cKa, hkb, hkc] at this
        rw [eKo, haK', hkb, hkc] at nK
        simp only [bn, Bool.false_or] at this nK
        omega
    · exact nA x (by simp [hx]) hxk hxh
  · intro z hz
    have e1 : (GrowthWall.args a ++ c :: (b ⬝ c) :: r).getLast? = r.getLast? := by
      have := last_append (pre := GrowthWall.args a ++ [c, b ⬝ c]) (r := r) hr; simpa using this
    have e2 : (a :: b :: c :: r).getLast? = r.getLast? := by
      have := last_append (pre := [a, b, c]) (r := r) (by simp [hr]); simpa using this
    rw [e1] at hz; exact nL z (e2 ▸ hz)

/-- **Along a run.** -/
theorem q_hd {n : Nat} {t v : Term} (h : Hd n t v) : Q t → Q v := by
  induction h with
  | refl _ => exact id
  | step h1 h2 _ ih => exact fun g => ih (q_step h2 h1 g)

/-- **The end.**  A term with `Q` is not `K` and is no two-argument `S u w` with a dangerous argument. -/
theorem q_end {v : Term} (g : Q v) : ¬ (v = K ∨ ∃ x y, v = S ⬝ x ⬝ y ∧ (Danger x ∨ Danger y)) := by
  rintro (e | ⟨x, y, e, hxy⟩)
  · subst e; rcases g with ⟨-, h⟩ | ⟨h, -⟩
    · exact h rfl
    · cases h
  · subst e
    rcases g with ⟨h, -⟩ | ⟨-, gL, g2, gD⟩
    · cases h
    have ex : GrowthWall.args (S ⬝ x ⬝ y) = [x, y] := rfl
    rw [ex] at gL g2 gD
    have xK : x ≠ K := g2 x y rfl
    have yK : y ≠ K := gL y rfl
    have notD : ∀ z, z ≠ K → hdK z = true → ¬ Danger z := by
      intro z hz hk dz
      rcases Seal.danger_hdS dz with e | e
      · exact hz e
      · rw [hdS_false_of_hdK hk] at e; cases e
    rcases gD with (gD | gD) | ⟨nK, -, -, nL⟩
    · have : cK [x, y] ≤ 2 := by
        show bn (hasK x) + (bn (hasK y) + 0) ≤ 2
        cases hasK x <;> cases hasK y <;> decide
      omega
    · have hx : hdK x = true := by
        cases e : hdK x with
        | true => rfl
        | false =>
          have : cH [x, y] ≤ 1 := by
            show bn (hdK x) + (bn (hdK y) + 0) ≤ 1
            rw [e]; cases hdK y <;> decide
          omega
      have hy : hdK y = true := by
        cases e : hdK y with
        | true => rfl
        | false =>
          have : cH [x, y] ≤ 1 := by
            show bn (hdK x) + (bn (hdK y) + 0) ≤ 1
            rw [e]; cases hdK x <;> decide
          omega
      rcases hxy with d | d
      · exact notD x xK hx d
      · exact notD y yK hy d
    · have hy := nL y rfl
      have : cK [x, y] ≤ 1 := by
        show bn (hasK x) + (bn (hasK y) + 0) ≤ 1
        rw [hy]; cases hasK x <;> decide
      omega

/-! ## 3. The open shape -/

/-- the start: `a K (b K) σ` satisfies `Q` -/
theorem q_start {a b σ : Term} (ha : hasK a = false) (hb : hasK b = false) (hσ : hasK σ = false) :
    Q (on a [K, b ⬝ K, σ]) := by
  cases hsa : hdS a with
  | false => exact .inl ⟨by rw [hdS_on, hsa], on_ne_K a K _⟩
  | true =>
  refine .inr ⟨by rw [hdS_on, hsa], ?_⟩
  rw [GrowthWall.args_on]
  have argsK := args_noK ha
  have hbK : hasK (b ⬝ K) = true := (FreeRound.hasK_app b K).2 (.inr rfl)
  have hbH : hdK (b ⬝ K) = false := (hdK_false_of_noK hb : hdK b = false)
  have hσH : hdK σ = false := hdK_false_of_noK hσ
  have eL : (GrowthWall.args a ++ [K, b ⬝ K, σ]).getLast? = some σ := by
    rw [show GrowthWall.args a ++ [K, b ⬝ K, σ] = (GrowthWall.args a ++ [K, b ⬝ K]) ++ [σ] by simp, last_snoc]
  refine ⟨?_, ?_, .inr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro z hz; rw [eL] at hz; cases hz; intro e; subst e; cases hσ
  · intro x y e; have := congrArg List.length e; simp at this
  · rw [cK_append, cK_zero argsK]; show 0 + (bn true + (bn (hasK (b ⬝ K)) + (bn (hasK σ) + 0))) = 2
    rw [hbK, hσ]; rfl
  · rw [cH_append, cH_zero argsK]; show 0 + (bn true + (bn (hdK (b ⬝ K)) + (bn (hdK σ) + 0))) = 1
    rw [hbH, hσH]; rfl
  · intro x hx hxk hxh
    rcases List.mem_append.1 hx with hx | hx
    · rw [argsK x hx] at hxk; cases hxk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e
    · subst e; cases hxh
    · subst e; exact ⟨K, by rw [GrowthWall.args_app]; simp, rfl⟩
    · subst e; rw [hσ] at hxk; cases hxk
  · intro z hz; rw [eL] at hz; cases hz; exact hσ

/-- **THE OPEN SHAPE HAS NO DANGER.**  For `a`, `b`, `σ` free of `K`: `S a b K σ` is not dangerous. -/
theorem no_danger_open {a b σ : Term} (ha : hasK a = false) (hb : hasK b = false) (hσ : hasK σ = false) :
    ¬ Danger (S ⬝ a ⬝ b ⬝ K ⬝ σ) := by
  intro hD
  obtain ⟨n, v, hv, hend⟩ := (Seal.danger_iff _).1 hD
  cases hv with
  | refl =>
    rcases hend with e | ⟨x, y, e, -⟩
    · cases e
    · injection e with e1 _; injection e1 with e2 _; cases e2
  | step h1 _ hrest =>
    have e : step? (S ⬝ a ⬝ b ⬝ K ⬝ σ) = some (on a [K, b ⬝ K, σ]) := Adjacency.step_of a b K [σ]
    rw [e] at h1; injection h1 with h1; subst h1
    exact q_end (q_hd hrest (q_start ha hb hσ)) hend

/-- in particular the first-argument class is empty on the open shape: `Seal.refute_of_dangerA` never applies there -/
theorem no_dangerA_open {a b σ : Term} (ha : hasK a = false) (hb : hasK b = false) (hσ : hasK σ = false) :
    ¬ DangerA (S ⬝ a ⬝ b ⬝ K ⬝ σ) := fun h => no_danger_open ha hb hσ (Seal.dangerA_danger h)

/-- **THE ANSWER AT THE OPEN SHAPE IS NO.**  For `a`, `b`, `σ` free of `K` and `I`: no term of the head run from
`S a b K σ I` contains the node `K ⬝ I`. -/
theorem open_shape_no {a b σ : Term} (ha : hasK a = false) (hb : hasK b = false) (hσ : hasK σ = false)
    (haI : ¬ Routes.tI a) (hbI : ¬ Routes.tI b) (hσI : ¬ Routes.tI σ) {n : Nat} {v : Term}
    (h : Hd n (S ⬝ a ⬝ b ⬝ K ⬝ σ ⬝ I) v) : ¬ Occ (K ⬝ I) v := by
  have hI : ¬ Routes.tI (S ⬝ a ⬝ b ⬝ K ⬝ σ) := by
    intro t
    rcases (Routes.tI_app _ _).1 t with t | t
    · rcases (Routes.tI_app _ _).1 t with t | t
      · rcases (Routes.tI_app _ _).1 t with t | t
        · rcases (Routes.tI_app _ _).1 t with t | t
          · exact absurd t (by decide : ¬ (Routes.hasI _ = true))
          · exact haI t
        · exact hbI t
      · exact absurd t (by decide : ¬ (Routes.hasI _ = true))
    · exact hσI t
  exact Seal.clear_of_not_danger hI (no_danger_open ha hb hσ) h

/-- **Every unit whose head run reaches a two-argument `S x y`**: no `K ⬝ I` from `F K σ I` (`x`, `y`, `σ` free of
`K`; `F`, `σ` free of `I`).  With `Seal.family_reach` (one-argument ends) this covers every `F` whose head run ends. -/
theorem family_reach2 {F x y σ : Term} {k : Nat} (hF : Hd k F (S ⬝ x ⬝ y)) (hx : hasK x = false)
    (hy : hasK y = false) (hσ : hasK σ = false) (hFI : ¬ Routes.tI F) (hσI : ¬ Routes.tI σ) {n : Nat} {v : Term}
    (h : Hd n (F ⬝ K ⬝ σ ⬝ I) v) : ¬ Occ (K ⬝ I) v := by
  refine Seal.clear_of_not_danger (Seal.no_I_three hFI hσI) ?_ h
  intro tF
  exact no_danger_open hx hy hσ (Seal.danger_hd (hF.apps [K, σ]) tF)

/-! ## 4. Every unit: the copies question answered no -/

theorem tI_on_iff : ∀ (l : List Term) (h : Term), Routes.tI (on h l) ↔ Routes.tI h ∨ ∃ x ∈ l, Routes.tI x
  | [], h => by simp
  | y :: l, h => by
    show Routes.tI (on (h ⬝ y) l) ↔ _
    rw [tI_on_iff l (h ⬝ y), Routes.tI_app]
    constructor
    · rintro ((h1 | h1) | ⟨x, hx, h2⟩)
      · exact .inl h1
      · exact .inr ⟨y, List.mem_cons_self .., h1⟩
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx, h2⟩
    · rintro (h1 | ⟨x, hx, h2⟩)
      · exact .inl (.inl h1)
      · rcases List.mem_cons.1 hx with e | hm
        · subst e; exact .inl (.inr h2)
        · exact .inr ⟨x, hm, h2⟩

/-- a term free of `K` and `I` has head `S` -/
theorem pure_hdS : ∀ {t : Term}, hasK t = false → ¬ Routes.tI t → hdS t = true
  | S, _, _ => rfl
  | K, h, _ => by cases h
  | I, _, h => absurd rfl h
  | f ⬝ x, h, hI => by
    have hf : hasK f = false := by
      cases e : hasK f with
      | false => rfl
      | true => rw [(FreeRound.hasK_app f x).2 (.inl e)] at h; cases h
    exact pure_hdS (t := f) hf (fun t => hI ((Routes.tI_app f x).2 (.inl t)))

/-- a head step keeps a term free of `K` and of `I` -/
theorem pure_step {t u : Term} (hs : hdS t = true) (h : step? t = some u) (hk : hasK t = false)
    (hI : ¬ Routes.tI t) : hasK u = false ∧ ¬ Routes.tI u := by
  obtain ⟨a, b, c, r, ht, hu, -, -⟩ := Adjacency.step_entries hs h
  subst ht hu
  have memK : ∀ x ∈ a :: b :: c :: r, hasK x = false := by
    intro x hx
    cases e : hasK x with
    | false => rfl
    | true => rw [(hasK_on_iff _ _).2 (.inr ⟨x, hx, e⟩)] at hk; cases hk
  have memI : ∀ x ∈ a :: b :: c :: r, ¬ Routes.tI x := fun x hx t => hI ((tI_on_iff _ _).2 (.inr ⟨x, hx, t⟩))
  constructor
  · cases e : hasK (on a (c :: (b ⬝ c) :: r)) with
    | false => rfl
    | true =>
      exfalso
      rcases (hasK_on_iff _ _).1 e with h1 | ⟨x, hx, h2⟩
      · rw [memK a (by simp)] at h1; cases h1
      rcases List.mem_cons.1 hx with e1 | hx
      · subst e1; rw [memK x (by simp)] at h2; cases h2
      rcases List.mem_cons.1 hx with e1 | hx
      · subst e1
        rcases (FreeRound.hasK_app b c).1 h2 with h3 | h3
        · rw [memK b (by simp)] at h3; cases h3
        · rw [memK c (by simp)] at h3; cases h3
      · rw [memK x (by simp [hx])] at h2; cases h2
  · intro t
    rcases (tI_on_iff _ _).1 t with h1 | ⟨x, hx, h2⟩
    · exact memI a (by simp) h1
    rcases List.mem_cons.1 hx with e1 | hx
    · subst e1; exact memI x (by simp) h2
    rcases List.mem_cons.1 hx with e1 | hx
    · subst e1
      rcases (Routes.tI_app b c).1 h2 with h3 | h3
      · exact memI b (by simp) h3
      · exact memI c (by simp) h3
    · exact memI x (by simp [hx]) h2

theorem pure_hd {n : Nat} {t w : Term} (h : Hd n t w) : hasK t = false → ¬ Routes.tI t →
    hasK w = false ∧ ¬ Routes.tI w := by
  induction h with
  | refl _ => exact fun a b => ⟨a, b⟩
  | step h1 h2 _ ih => exact fun a b => let p := pure_step h2 h1 a b; ih p.1 p.2

/-- after at least one step there are at least two entries -/
theorem len_after : ∀ {j : Nat} {p q : Term}, Hd (j + 1) p q → 2 ≤ (GrowthWall.args q).length := by
  intro j
  induction j with
  | zero =>
    intro p q hpq
    cases hpq with
    | step g1 g2 g3 =>
      cases g3
      obtain ⟨a, b, c, r, -, -, -, hargs⟩ := Adjacency.step_entries g2 g1
      rw [hargs]; simp; omega
  | succ j ih =>
    intro p q hpq
    cases hpq with
    | step _ _ g3 => exact ih g3

/-- the run of a unit other than `S` never reaches the atom `S` -/
theorem never_S {k : Nat} {F w : Term} (hw : Hd k F w) (hF : F ≠ S) : w ≠ S := by
  intro e; subst e
  cases k with
  | zero => cases hw; exact hF rfl
  | succ k => have := len_after hw; simp [GrowthWall.args] at this

/-- **The lift.**  A head run from `t` with entries `l` behind either passes a term of the run of `t` that is not
`S`-headed or has at most two entries, or is the run of `t` with `l` behind. -/
theorem lift_or_short : ∀ (n : Nat) (t v : Term) (l : List Term), Hd n (on t l) v →
    (∃ m w, Hd m t w ∧ (hdS w = false ∨ (GrowthWall.args w).length ≤ 2)) ∨ (∃ w, Hd n t w ∧ v = on w l)
  | 0, t, v, l, h => by cases h; exact .inr ⟨t, .refl _, rfl⟩
  | n + 1, t, v, l, h => by
    cases hs1 : hdS t with
    | false => exact .inl ⟨0, t, .refl _, .inl hs1⟩
    | true =>
    by_cases hl : (GrowthWall.args t).length ≤ 2
    · exact .inl ⟨0, t, .refl _, .inr hl⟩
    have et : t = on S (GrowthWall.args t) := by rw [← GrowthWall.hdS_hd hs1, GrowthWall.on_hd_args]
    obtain ⟨a, b, c, r, er⟩ : ∃ a b c r, GrowthWall.args t = a :: b :: c :: r := by
      rcases e : GrowthWall.args t with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> rw [e] at hl <;> simp at hl
      exact ⟨a, b, c, r, rfl⟩
    rw [er] at et
    have st : step? t = some (on a (c :: (b ⬝ c) :: r)) := by rw [et]; exact Adjacency.step_of a b c r
    have stl : step? (on t l) = some (on (on a (c :: (b ⬝ c) :: r)) l) := GrowthWall.step_on st l
    cases h with
    | step h1 _ hr =>
      rw [stl] at h1; injection h1 with h1; subst h1
      have hst : Hd 1 t (on a (c :: (b ⬝ c) :: r)) := .step st hs1 (.refl _)
      rcases lift_or_short n _ v l hr with ⟨m, w, hw, hx⟩ | ⟨w, hw, e⟩
      · exact .inl ⟨1 + m, w, hst.trans hw, hx⟩
      · exact .inr ⟨w, (hst.trans hw).cast (by omega), e⟩

/-- **No unit is dangerous.**  For `F` free of `K` and `I`, `F` not the atom `S`, and `σ` free of `K` (`σ` may
contain `I`): `F K σ` is not dangerous. -/
theorem no_danger_unit {F σ : Term} (hFK : hasK F = false) (hFI : ¬ Routes.tI F) (hF : F ≠ S)
    (hσK : hasK σ = false) : ¬ Danger (F ⬝ K ⬝ σ) := by
  intro tF
  obtain ⟨m, u, hu, hend⟩ := (Seal.danger_iff _).1 tF
  rcases lift_or_short m F u [K, σ] hu with ⟨k, w, hw, hx⟩ | ⟨w, hw, e⟩
  · -- the run of `F` reaches a short term `w`: pure, so `S`-headed with at most two entries
    obtain ⟨wK, wI⟩ := pure_hd hw hFK hFI
    have ws := pure_hdS wK wI
    have hx' : (GrowthWall.args w).length ≤ 2 := by
      rcases hx with hx | hx
      · rw [ws] at hx; cases hx
      · exact hx
    have ew : w = on S (GrowthWall.args w) := by rw [← GrowthWall.hdS_hd ws, GrowthWall.on_hd_args]
    have argsK := args_noK wK
    have tw : Danger (on w [K, σ]) := Seal.danger_hd (hw.apps [K, σ]) tF
    rcases e : GrowthWall.args w with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
    · rw [e] at ew; exact never_S hw hF ew
    · rw [e] at ew argsK; rw [ew] at tw
      exact Seal.not_danger_one (argsK x (by simp)) hσK tw
    · rw [e] at ew argsK; rw [ew] at tw
      exact no_danger_open (argsK x (by simp)) (argsK y (by simp)) hσK tw
    · rw [e] at hx'; simp at hx'
  · -- the run of `F K σ` is the run of `F` with `K`, `σ` behind: it never ends at `K` or at a two-argument term
    subst e
    rcases hend with e | ⟨x, y, e, -⟩
    · exact on_ne_K w K _ e
    · have hl := congrArg GrowthWall.args e
      rw [GrowthWall.args_on] at hl
      have h0 : GrowthWall.args w = [] := by
        rcases e2 : GrowthWall.args w with _ | ⟨p, ps⟩
        · rfl
        · rw [e2] at hl; have := congrArg List.length hl; simp [GrowthWall.args] at this
      have hh := congrArg GrowthWall.hd e
      rw [GrowthWall.hd_on] at hh
      have ew : w = S := by
        rw [← GrowthWall.on_hd_args w, h0, hh]; rfl
      exact never_S hw hF ew

/-- **THE COPIES QUESTION, ANSWERED NO.**  For `F` and `σ` free of `K` and `I`, `F` not the atom `S`: no term of the
head run from `F K σ I` contains the node `K ⬝ I` (the rest is never sealed with the live entry across one entry). -/
theorem copies_no {F σ : Term} (hFK : hasK F = false) (hFI : ¬ Routes.tI F) (hF : F ≠ S)
    (hσK : hasK σ = false) (hσI : ¬ Routes.tI σ) {n : Nat} {v : Term} (h : Hd n (F ⬝ K ⬝ σ ⬝ I) v) :
    ¬ Occ (K ⬝ I) v :=
  Seal.clear_of_not_danger (Seal.no_I_three hFI hσI) (no_danger_unit hFK hFI hF hσK) h


/-! ## 5. Pure form, the excluded atom, and the zip round -/

/-- free of `K` and `I` is exactly pure-S -/
theorem pure_iff : ∀ t : Term, (hasK t = false ∧ ¬ Routes.tI t) ↔ HnfS.PureS t
  | S => by
    refine ⟨fun _ => .S, fun _ => ⟨rfl, ?_⟩⟩
    intro h; exact absurd h (by decide : ¬ (Routes.hasI S = true))
  | K => ⟨fun h => (by cases h.1), fun h => absurd h HnfS.PureS.not_K⟩
  | I => ⟨fun h => absurd rfl h.2, fun h => absurd h HnfS.PureS.not_I⟩
  | f ⬝ x => by
    constructor
    · rintro ⟨hk, hi⟩
      have hk' : (hasK f || hasK x) = false := hk
      have hf : hasK f = false := by cases e : hasK f <;> simp_all
      have hx : hasK x = false := by cases e : hasK x <;> simp_all
      exact .app ((pure_iff f).1 ⟨hf, fun t => hi ((Routes.tI_app f x).2 (.inl t))⟩)
        ((pure_iff x).1 ⟨hx, fun t => hi ((Routes.tI_app f x).2 (.inr t))⟩)
    · intro h
      obtain ⟨pf, px⟩ := h.app_inv
      obtain ⟨kf, iff⟩ := (pure_iff f).2 pf
      obtain ⟨kx, ix⟩ := (pure_iff x).2 px
      refine ⟨by show (hasK f || hasK x) = false; rw [kf, kx]; rfl, ?_⟩
      intro t; rcases (Routes.tI_app f x).1 t with t | t
      · exact iff t
      · exact ix t

/-- THE QUESTION, restated over pure S-terms -/
theorem copies_no_pure {F σ : Term} (hF : HnfS.PureS F) (hFS : F ≠ S) (hσ : HnfS.PureS σ) {n : Nat} {v : Term}
    (h : Hd n (F ⬝ K ⬝ σ ⬝ I) v) : ¬ Occ (K ⬝ I) v :=
  have a := (pure_iff F).2 hF
  have b := (pure_iff σ).2 hσ
  copies_no a.1 a.2 hFS b.1 b.2 h

/-- the hypothesis `F ≠ S` is necessary: at `F = S` the run of `S K S I` forms `K ⬝ I` in one step -/
theorem hF_needed : ∃ n v, Hd n (S ⬝ K ⬝ S ⬝ I) v ∧ Occ (K ⬝ I) v :=
  ⟨1, K ⬝ I ⬝ (S ⬝ I), Adjacency.hd1 K S I [], .left _ .refl⟩

/-- `Q` excludes the near miss: consistent with `Seal.near_miss_danger` -/
theorem near_not_Q : ¬ Q (S ⬝ (S ⬝ S ⬝ K) ⬝ (S ⬝ K) ⬝ S) := by
  intro g
  obtain ⟨n, v, hv, hend⟩ := (Seal.danger_iff _).1 Seal.near_miss_danger
  exact q_end (q_hd hv g) hend

/-- the run of `S K S I`: only two terms, neither the zip state -/
theorem atomS_no_zip_inst {n : Nat} {l : List Term} :
    ¬ Hd n (S ⬝ K ⬝ S ⬝ I) (SteeredLoop.on (BorrowCounter.Y ⬝ (I ⬝ (K ⬝ I))) l) := by
  intro h
  generalize hw : SteeredLoop.on (BorrowCounter.Y ⬝ (I ⬝ (K ⬝ I))) l = w at h
  cases h with
  | refl =>
    have e2 : GrowthWall.args (SteeredLoop.on (BorrowCounter.Y ⬝ (I ⬝ (K ⬝ I))) l) = [K, S, I] := by
      rw [hw]; rfl
    rw [GrowthWall.args_on] at e2
    have : BorrowCounter.A = K := by
      have := congrArg List.head? e2; simpa [GrowthWall.args, BorrowCounter.Y] using this
    exact absurd this (by decide)
  | step h1 _ h3 =>
    have e : step? (S ⬝ K ⬝ S ⬝ I) = some (K ⬝ I ⬝ (S ⬝ I)) := rfl
    rw [e] at h1; injection h1 with h1; subst h1
    cases h3 with
    | refl =>
      have := congrArg GrowthWall.hd hw
      rw [GrowthWall.hd_on] at this
      cases this
    | step _ h2 _ => cases h2

/-- **No pure term performs the zip round uniformly** (even with the step count depending on the instance). -/
theorem no_zip_round {x : Term} (hx : HnfS.PureS x) :
    ¬ ∀ h J v : Term, ∃ n l, Hd n (x ⬝ h ⬝ J ⬝ v) (SteeredLoop.on (BorrowCounter.Y ⬝ (v ⬝ (h ⬝ v))) l) := by
  intro H
  obtain ⟨n, l, hl⟩ := H K S I
  by_cases e : x = S
  · subst e; exact atomS_no_zip_inst hl
  · exact copies_no_pure hx e .S hl (Seal.occ_on_head l _ (.right _ (.right _ .refl)))

/-- the single instance, for every pure `σ` -/
theorem no_zip_inst {x σ : Term} (hx : HnfS.PureS x) (hxS : x ≠ S) (hσ : HnfS.PureS σ) {n : Nat} {l : List Term} :
    ¬ Hd n (x ⬝ K ⬝ σ ⬝ I) (SteeredLoop.on (BorrowCounter.Y ⬝ (I ⬝ (K ⬝ I))) l) :=
  fun hl => copies_no_pure hx hxS hσ hl (Seal.occ_on_head l _ (.right _ (.right _ .refl)))

end SealClosed
