import Ski.SFAtlas7

/-!
# Exact `{S, F}` Subcalculus Phase Table, Minimal `F`-Essential Divergence (`8` Atoms), & Exact Tree Calculus Uniqueness Sharpenings

Building on Barry Jay's `{S, F}` Calculus and Tree Calculus (`Ski/SFReify.lean`,
`Ski/SFConfluence.lean`, `Ski/SFBasis.lean`, `Ski/TreeCalc.lean`, `Ski/TreeAtlas.lean`,
`Ski/TreeAtlas2.lean`, `Ski/SFTreeThresholds.lean`, and `Ski/SFAtlas7.lean`; see Barry Jay's Coq
formalizations at `https://github.com/barry-jay-personal/tree-calculus` for B. Jay,
*Reflective Programs in Tree Calculus* (2020–2021), as well as
`https://github.com/Barry-Jay/Tree-calculus` (2019) and `https://github.com/Barry-Jay/SF` (2015)),
this module establishes four exact phase and uniqueness sharpenings, all strictly constructive
(`{propext, Quot.sound}` only, zero `Classical.choice`, zero `native_decide`). In Parts 1–2,
`sfSize` counts **atoms** (`S` and `F`); in Parts 3–4, `treeSize` counts **nodes** of a
`TreeTerm`.

## Part 1 — Complete `{S, F}` Subcalculus Phase Table (`sf_subcalculus_phase_table`)
- **`StepFOnly`** (`{F}`-only reduction, keeping `F_atom` and `F_comp` while dropping `S`):
  every `StepFOnly` step strictly decreases `sfSize` (`stepFOnly_sfSize_lt`), so EVERY closed
  `SFTerm` is unconditionally strongly normalizing under `{F}` alone (**`stepFOnly_SN`**).
- **`StepSOnly`** (`{S}`-only reduction): every `SFTerm` of `sfSize ≤ 6` is `SOnlySN`
  (`stepSOnly_le_6_SN`), while the classical 7-atom pure-`S` term `SFTreeThresholds.sf7` fails
  `SOnlySN` (`sf7_not_SOnlySN`).
- **`sf_subcalculus_phase_table`**: exact minimal divergence thresholds across all subcalculi
  of `{S, F}`:
  - `{F}` (`StepFOnly`): **∞** (unconditionally SN),
  - `{S}` (`StepSOnly`): **7 atoms**,
  - `{S, F}` (`SFStep`): **7 atoms**.

## Part 2 — Exact Minimal `F`-Essential Divergence Threshold of `{S, F}` (`8` Atoms)
- **`fDiv8 := .S ⋆ (.S ⋆ .S ⋆ .F) ⋆ .F ⋆ (.S ⋆ .S ⋆ .S)`** (8 atoms, containing `F`):
  - Reduces in 9 `SFStep` steps to the 9-atom pure-`S` term
    `fDiv8_pureS9 := .S ⋆ .S ⋆ (.S ⋆ .S) ⋆ .S ⋆ (.S ⋆ .S) ⋆ .S ⋆ .S` (`fDiv8_to_pureS9`),
    whose `HnfS.fold` is `36` (`fDiv8_pureS9_fold_36`), proving **`fDiv8_not_SFWN`** and
    **`fDiv8_not_SFSN`**.
  - Strongly normalizing under `S`-only reduction in `≤ 5` steps (`fDiv8_SOnly_SN`).
- Combined with `SFAtlas7.sf_le_7_div_pureS` (every diverging `{S, F}` term of `sfSize ≤ 7` is
  purely `S`), this tightens `SFAtlas7.omegaSF22` (22 atoms) to the **exact minimum `8` atoms**:
  - **`min_F_using_div_8`**: 8 atoms is the exact minimal size of an `F`-using diverging `{S, F}` term.
  - **`min_f_essential_div_8`**: 8 atoms is the exact minimal size of an `F`-essential diverging
    `{S, F}` term (`¬ SFWN t ∧ SOnlySN t`).

## Part 3 — Exact 3-Node Non-Atomic Basis Classification in Tree Calculus (`tree_sz3_all_basis`)
- **`delta3_r := Δ ▲ (Δ ▲ Δ)`** (3 nodes, the unique 3-node tree other than `TreeAtlas.delta3 = Δ ▲ Δ ▲ Δ`):
  the `TreeGen delta3_r` expression `(((X ▲ X) ▲ X) ▲ (X ▲ (X ▲ ((X ▲ X) ▲ X))))` normalizes
  to `Δ` in 56 leftmost-outermost steps (`delta3_r_generates_delta`), proving
  **`delta3_r_is_basis : IsTreeBasis delta3_r`**.
- **`tree_sz3_all_basis`**: EVERY closed 3-node `TreeTerm` (`treeSize X = 3`) is a complete
  single-combinator basis for Tree Calculus (sharpening `TreeAtlas.min_nonatom_gen_size_3` to an
  exact dichotomy: 0/1 non-atomic bases at size 2 vs. 2/2 bases at size 3).

## Part 4 — Exact Uniqueness of Barry Jay's 5-Node Identity Combinator (`tree_sz5_identity_unique`)
- Across all closed 5-node `TreeTerm`s (evaluated Catalan count: 14 trees), all 13 trees other than
  Barry Jay's 5-node `I_t = Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ Δ)` (book pp. 29, 42) fail the closed-term
  identity law on either `Δ` or `Δ ▲ Δ` (`sz5_non_It_failsId`), proving
  **`tree_sz5_identity_unique`**:
  `∀ t, treeSize t = 5 → ((∀ x, TreeConv (t ▲ x) x) ↔ t = I_t)`.
-/

set_option autoImplicit false

namespace SFExactPhase

open SFReify SFConfluence SFBasis TreeCalc TreeIntensional TreeDynamics TreeAtlas TreeAtlas2
open SFTreeThresholds SFAtlas7

/-! ## Part 1: Complete `{S, F}` Subcalculus Phase Table (`sf_subcalculus_phase_table`) -/

section SFSubcalculusPhaseTable

/-- `{F}`-only reduction on `SFTerm` (keeping `F_atom` and `F_comp`, dropping `S`). -/
inductive StepFOnly : SFTerm → SFTerm → Prop
  | F_atom {a : SFTerm} (y z : SFTerm) : SFAtom a → StepFOnly (.F ⋆ a ⋆ y ⋆ z) y
  | F_comp {u v : SFTerm} (y z : SFTerm) : SFCompound u v → StepFOnly (.F ⋆ (u ⋆ v) ⋆ y ⋆ z) (z ⋆ u ⋆ v)
  | appL {f f' : SFTerm} (a : SFTerm) : StepFOnly f f' → StepFOnly (f ⋆ a) (f' ⋆ a)
  | appR (f : SFTerm) {a a' : SFTerm} : StepFOnly a a' → StepFOnly (f ⋆ a) (f ⋆ a')

/-- Strong normalization under `{F}`-only reduction (`StepFOnly`). -/
def FOnlySN (t : SFTerm) : Prop := Acc (fun u t => StepFOnly t u) t

/-- Every `StepFOnly` step strictly decreases `sfSize`. -/
theorem stepFOnly_sfSize_lt {t u : SFTerm} (h : StepFOnly t u) : sfSize u < sfSize t := by
  induction h with
  | @F_atom a y z _ =>
    have ha1 := SFBasis.sfSize_pos a
    have hz1 := SFBasis.sfSize_pos z
    simp only [sfSize]
    omega
  | @F_comp u v y z _ =>
    have hy1 := SFBasis.sfSize_pos y
    simp only [sfSize]
    omega
  | appL a _ ih =>
    simp only [sfSize]
    omega
  | appR f _ ih =>
    simp only [sfSize]
    omega

/-- **`stepFOnly_SN`**: `{F}` alone (dropping `S`) is unconditionally Strongly Normalizing. -/
theorem stepFOnly_SN (t : SFTerm) : FOnlySN t := by
  have haux : ∀ (n : Nat) (x : SFTerm), sfSize x = n → FOnlySN x := by
    intro n
    refine Nat.strongRecOn n fun n ih => ?_
    intro x hx
    refine Acc.intro x fun y hy => ?_
    have hlt := stepFOnly_sfSize_lt hy
    exact ih (sfSize y) (hx ▸ hlt) y rfl
  exact haux (sfSize t) t rfl

theorem stepSOnly_to_sfStep {t u : SFTerm} (h : StepSOnly t u) : SFStep t u := by
  induction h with
  | S x y z => exact .S x y z
  | appL a _ ih => exact .appL a ih
  | appR f _ ih => exact .appR f ih

theorem sfSN_to_sOnlySN {t : SFTerm} (h : SFSN t) : SOnlySN t := by
  induction h with
  | intro t _ ih => exact Acc.intro t fun u hu => ih u (stepSOnly_to_sfStep hu)

/-- Every `SFTerm` of `sfSize t ≤ 6` is strongly normalizing under `S`-only reduction. -/
theorem stepSOnly_le_6_SN {t : SFTerm} (hsz : sfSize t ≤ 6) : SOnlySN t :=
  sfSN_to_sOnlySN (sf_le_6_SN hsz)

theorem sfStep_pureS_to_stepSOnly {t u : SFTerm} (ht : PureS_SF t) (hs : SFStep t u) :
    StepSOnly t u := by
  induction hs with
  | S x y z => exact .S x y z
  | F_atom _ _ _ => exact False.elim ht.1.1.1
  | F_comp _ _ _ => exact False.elim ht.1.1.1
  | appL a _ ih => exact .appL a (ih ht.1)
  | appR f _ ih => exact .appR f (ih ht.2)

theorem sOnlySN_pureS_to_sfSN {t : SFTerm} (hp : PureS_SF t) (h : SOnlySN t) : SFSN t := by
  induction h with
  | intro t _ ih =>
    refine Acc.intro t fun u hu => ?_
    exact ih u (sfStep_pureS_to_stepSOnly hp hu) (sfStep_preserves_pureS hp hu)

/-- The classical 7-atom pure-`S` term `sf7` is NOT strongly normalizing under `S`-only reduction. -/
theorem sf7_not_SOnlySN : ¬ SOnlySN sf7 :=
  fun h => sf7_not_SFSN (sOnlySN_pureS_to_sfSN sf7_pureS h)

/-- **Exact `{S, F}` Subcalculus Phase Table (`sf_subcalculus_phase_table`)**:
1. `{F}` (`StepFOnly`): unconditionally SN (`∞`),
2. `{S}` (`StepSOnly`): exact minimal divergence threshold `7` atoms (`sf7`),
3. `{S, F}` (`SFStep`): exact minimal divergence threshold `7` atoms (`sf7`). -/
theorem sf_subcalculus_phase_table :
    (∀ t : SFTerm, FOnlySN t) ∧
    ((∀ t : SFTerm, sfSize t ≤ 6 → SOnlySN t) ∧ (∃ t : SFTerm, sfSize t = 7 ∧ ¬ SOnlySN t)) ∧
    ((∀ t : SFTerm, sfSize t ≤ 6 → SFSN t) ∧ (∃ t : SFTerm, sfSize t = 7 ∧ ¬ SFWN t)) :=
  ⟨stepFOnly_SN, ⟨fun _ h => stepSOnly_le_6_SN h, ⟨sf7, sf7_size, sf7_not_SOnlySN⟩⟩,
   sf_divergence_threshold_7⟩

end SFSubcalculusPhaseTable

/-! ## Part 2: Exact Minimal `F`-Essential Divergence Threshold of `{S, F}` (`8` Atoms) -/

section MinimalFEssentialDiv

/-- `n`-step leftmost-outermost `{S, F}` evaluator. -/
def loStepSFCalcN : Nat → SFTerm → Option SFTerm
  | 0, t => some t
  | n + 1, t =>
    match loStepSFCalc? t with
    | none => none
    | some u => loStepSFCalcN n u

theorem loStepSFCalcN_sound : ∀ (n : Nat) {t u : SFTerm},
    loStepSFCalcN n t = some u → SFSteps t u := by
  intro n
  induction n with
  | zero =>
    intro t u h
    simp only [loStepSFCalcN, Option.some.injEq] at h
    subst h; exact .refl t
  | succ n ih =>
    intro t u h
    simp only [loStepSFCalcN] at h
    cases hs : loStepSFCalc? t with
    | none => rw [hs] at h; cases h
    | some v =>
      rw [hs] at h
      exact .step (loStepSFCalc?_sound hs) (ih h)

/-- Minimal 8-atom `F`-essential diverging `{S, F}` term:
`fDiv8 := .S ⋆ (.S ⋆ .S ⋆ .F) ⋆ .F ⋆ (.S ⋆ .S ⋆ .S)`. -/
def fDiv8 : SFTerm := .S ⋆ (.S ⋆ .S ⋆ .F) ⋆ .F ⋆ (.S ⋆ .S ⋆ .S)

/-- 9-atom pure-`S` reduct reached from `fDiv8` in 9 `SFStep` steps:
`fDiv8_pureS9 := .S ⋆ .S ⋆ (.S ⋆ .S) ⋆ .S ⋆ (.S ⋆ .S) ⋆ .S ⋆ .S`. -/
def fDiv8_pureS9 : SFTerm := .S ⋆ .S ⋆ (.S ⋆ .S) ⋆ .S ⋆ (.S ⋆ .S) ⋆ .S ⋆ .S

theorem fDiv8_size : sfSize fDiv8 = 8 := rfl

theorem fDiv8_not_pureS : ¬ PureS_SF fDiv8 := by
  intro h
  exact h.1.2

theorem fDiv8_lo9 : loStepSFCalcN 9 fDiv8 = some fDiv8_pureS9 := by decide +kernel

/-- `fDiv8` reduces in 9 `SFStep` steps to the 9-atom pure-`S` term `fDiv8_pureS9`. -/
theorem fDiv8_to_pureS9 : SFSteps fDiv8 fDiv8_pureS9 :=
  loStepSFCalcN_sound 9 fDiv8_lo9

theorem fDiv8_pureS9_pureS : PureS_SF fDiv8_pureS9 := by
  repeat constructor

theorem fDiv8_pureS9_fold_36 : HnfS.fold (sfToSki fDiv8_pureS9) = 36 := by decide +kernel

/-- **`fDiv8_not_SFWN`**: `fDiv8` (8 atoms) has NO `{S, F}` normal form. -/
theorem fDiv8_not_SFWN : ¬ SFWN fDiv8 := by
  rintro ⟨M, hM, hMn⟩
  have hconv : SFConv fDiv8_pureS9 M :=
    .trans (.symm (sfconv_of_sfsteps fDiv8_to_pureS9)) (sfconv_of_sfsteps hM)
  exact pureS_bot_not_SFWN fDiv8_pureS9_pureS fDiv8_pureS9_fold_36
    ⟨M, sfconv_to_normal hMn hconv, hMn⟩

theorem fDiv8_not_SFSN : ¬ SFSN fDiv8 :=
  fun h => fDiv8_not_SFWN (sfSN_imp_SFWN h)

theorem fDiv8_SOnly_SN_check : snFuelSOnly 5 fDiv8 = true := by decide +kernel

/-- **`fDiv8_SOnly_SN`**: `fDiv8` is strongly normalizing under `S`-only reduction (`≤ 5` steps). -/
theorem fDiv8_SOnly_SN : SOnlySN fDiv8 :=
  snFuelSOnly_sound fDiv8_SOnly_SN_check

/-- **Exact Minimal `F`-Using Divergence Threshold (`min_F_using_div_8`)**:
every `F`-using closed `{S, F}` term of `sfSize ≤ 7` is strongly normalizing, while `fDiv8` of
size `8` uses `F` and has no normal form. -/
theorem min_F_using_div_8 :
    (∀ t : SFTerm, sfSize t ≤ 7 → ¬ PureS_SF t → SFSN t) ∧
    (∃ t : SFTerm, sfSize t = 8 ∧ ¬ PureS_SF t ∧ ¬ SFWN t) := by
  refine ⟨fun t hsz hnp => ?_, ⟨fDiv8, fDiv8_size, fDiv8_not_pureS, fDiv8_not_SFWN⟩⟩
  if h7 : sfSize t = 7 then
    if h1 : t = sf7 then exact False.elim (hnp (h1 ▸ sf7_pureS))
    else if h2 : t = sf7_b then exact False.elim (hnp (h2 ▸ sf7_b_pureS))
    else exact sf_sz7_other_SN h7 ⟨h1, h2⟩
  else
    exact sf_le_6_SN (by omega)

/-- **Exact Minimal `F`-Essential Divergence Threshold (`min_f_essential_div_8`)**:
no closed `{S, F}` term of `sfSize ≤ 7` can satisfy `¬ SFWN t ∧ SOnlySN t`, while `fDiv8` of
size `8` does — tightening `SFAtlas7.omegaSF22` (22 atoms) to the exact minimum `8` atoms. -/
theorem min_f_essential_div_8 :
    (∀ t : SFTerm, sfSize t ≤ 7 → SOnlySN t → SFWN t) ∧
    (∃ t : SFTerm, sfSize t = 8 ∧ ¬ SFWN t ∧ SOnlySN t) := by
  refine ⟨fun t hsz hsonly => ?_, ⟨fDiv8, fDiv8_size, fDiv8_not_SFWN, fDiv8_SOnly_SN⟩⟩
  if h7 : sfSize t = 7 then
    if h1 : t = sf7 then
      exact False.elim (sf7_not_SOnlySN (h1 ▸ hsonly))
    else if h2 : t = sf7_b then
      have hsf : SFSN sf7_b := sOnlySN_pureS_to_sfSN sf7_b_pureS (h2 ▸ hsonly)
      exact False.elim (sf7_b_not_SFSN hsf)
    else
      exact sfSN_imp_SFWN (sf_sz7_other_SN h7 ⟨h1, h2⟩)
  else
    exact sfSN_imp_SFWN (sf_le_6_SN (by omega))

end MinimalFEssentialDiv

/-! ## Part 3: Exact 3-Node Non-Atomic Basis Classification in Tree Calculus (`tree_sz3_all_basis`) -/

section TreeSize3Basis

/-- The second 3-node `TreeTerm`: `delta3_r := Δ ▲ (Δ ▲ Δ)`. -/
def delta3_r : TreeTerm := Δ ▲ (Δ ▲ Δ)

theorem delta3_r_size : treeSize delta3_r = 3 := rfl

/-- Explicit `TreeGen delta3_r` expression `(((X ▲ X) ▲ X) ▲ (X ▲ (X ▲ ((X ▲ X) ▲ X))))`
that normalizes to `Δ` in 56 leftmost-outermost steps. -/
def delta3_r_expr : TreeTerm :=
  let x := delta3_r
  let xxx := (x ▲ x) ▲ x
  xxx ▲ (x ▲ (x ▲ xxx))

theorem delta3_r_expr_gen : TreeGen delta3_r delta3_r_expr := by
  unfold delta3_r_expr
  exact .app (.app (.app .gen .gen) .gen)
    (.app .gen (.app .gen (.app (.app .gen .gen) .gen)))

theorem delta3_r_expr_eval : evalLo? 60 delta3_r_expr = some Δ := by decide +kernel

theorem delta3_r_generates_delta : ∃ e, TreeGen delta3_r e ∧ TreeConv e Δ :=
  ⟨delta3_r_expr, delta3_r_expr_gen, treeConv_of_steps (evalLo?_sound 60 delta3_r_expr_eval).1⟩

/-- **`delta3_r_is_basis`**: `Δ ▲ (Δ ▲ Δ)` (3 nodes) is ALSO a complete single-combinator basis
for all of Tree Calculus. -/
theorem delta3_r_is_basis : IsTreeBasis delta3_r := by
  intro t
  induction t with
  | node => exact delta3_r_generates_delta
  | app f a ihf iha =>
    obtain ⟨ef, hgf, hcf⟩ := ihf
    obtain ⟨ea, hga, hca⟩ := iha
    exact ⟨ef ▲ ea, .app hgf hga, TreeConv.app hcf hca⟩

/-- Every closed 3-node `TreeTerm` is either `delta3 = Δ ▲ Δ ▲ Δ` or `delta3_r = Δ ▲ (Δ ▲ Δ)`. -/
theorem tree_sz3_cases {X : TreeTerm} (hsz : treeSize X = 3) : X = delta3 ∨ X = delta3_r := by
  cases X with
  | node => simp [treeSize] at hsz
  | app f a =>
    have hf1 := treeSize_pos f
    have ha1 := treeSize_pos a
    simp only [treeSize] at hsz
    cases f with
    | node =>
      cases a with
      | node => simp [treeSize] at hsz
      | app a1 a2 =>
        have ha1' := treeSize_pos a1
        have ha2' := treeSize_pos a2
        simp only [treeSize] at hsz
        cases a1 with
        | app b1 b2 =>
          have := treeSize_pos b1; have := treeSize_pos b2
          simp only [treeSize] at hsz; exact False.elim (by omega)
        | node =>
          cases a2 with
          | app b1 b2 =>
            have := treeSize_pos b1; have := treeSize_pos b2
            simp only [treeSize] at hsz; exact False.elim (by omega)
          | node => exact Or.inr rfl
    | app f1 f2 =>
      have hf1' := treeSize_pos f1
      have hf2' := treeSize_pos f2
      simp only [treeSize] at hsz
      cases f1 with
      | app b1 b2 =>
        have := treeSize_pos b1; have := treeSize_pos b2
        simp only [treeSize] at hsz; exact False.elim (by omega)
      | node =>
        cases f2 with
        | app b1 b2 =>
          have := treeSize_pos b1; have := treeSize_pos b2
          simp only [treeSize] at hsz; exact False.elim (by omega)
        | node =>
          cases a with
          | app b1 b2 =>
            have := treeSize_pos b1; have := treeSize_pos b2
            simp only [treeSize] at hsz; exact False.elim (by omega)
          | node => exact Or.inl rfl

/-- **`tree_sz3_all_basis`**: EVERY closed 3-node `TreeTerm` is a complete single-combinator
basis for Tree Calculus (both `Δ ▲ Δ ▲ Δ` and `Δ ▲ (Δ ▲ Δ)` generate `Δ`). -/
theorem tree_sz3_all_basis {X : TreeTerm} (hsz : treeSize X = 3) : IsTreeBasis X := by
  rcases tree_sz3_cases hsz with rfl | rfl
  · exact delta3_is_basis
  · exact delta3_r_is_basis

end TreeSize3Basis

/-! ## Part 4: Exact Uniqueness of Barry Jay's 5-Node Identity Combinator (`tree_sz5_identity_unique`) -/

section TreeSize5IdentityUnique

/-- Checker: either `t = I_t` or `t` fails the identity law on `Δ` or `Δ ▲ Δ`. -/
def isItOrFailsIdB (t : TreeTerm) : Bool :=
  (t == I_t) || failsIdB t

theorem sz5_non_It_failsId : (enumTrees 5).all isItOrFailsIdB = true := by decide +kernel

/-- **`tree_sz5_identity_unique`**: out of all closed 5-node `TreeTerm`s (evaluated count: 14),
Barry Jay's `I_t = Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ Δ)` (book pp. 29, 42) is the UNIQUE closed-term identity
combinator. -/
theorem tree_sz5_identity_unique {t : TreeTerm} (hsz : treeSize t = 5) :
    (∀ x : TreeTerm, TreeConv (t ▲ x) x) ↔ t = I_t := by
  constructor
  · intro hid
    have hmem := mem_enumTrees 5 t hsz
    have hchk := List.all_eq_true.mp sz5_non_It_failsId t hmem
    unfold isItOrFailsIdB at hchk
    simp only [Bool.or_eq_true, beq_iff_eq] at hchk
    rcases hchk with rfl | hfail
    · rfl
    · exact False.elim (failsIdB_sound hfail hid)
  · rintro rfl x
    exact treeConv_of_steps (I_t_steps x)

/-- **Combined Headline Summary (`sfExactPhase_summary`)**:
1. Complete `{S, F}` subcalculus phase table (`{F}: ∞`, `{S}: 7`, `{S, F}: 7`),
2. Exact minimal `F`-essential divergence threshold `8` atoms (`fDiv8`),
3. Every closed 3-node `TreeTerm` is a complete single-combinator basis for Tree Calculus,
4. Barry Jay's 5-node `I_t` is the unique closed-term identity combinator of size `5`. -/
theorem sfExactPhase_summary :
    ((∀ t : SFTerm, FOnlySN t) ∧
     ((∀ t : SFTerm, sfSize t ≤ 6 → SOnlySN t) ∧ (∃ t : SFTerm, sfSize t = 7 ∧ ¬ SOnlySN t)) ∧
     ((∀ t : SFTerm, sfSize t ≤ 6 → SFSN t) ∧ (∃ t : SFTerm, sfSize t = 7 ∧ ¬ SFWN t))) ∧
    ((∀ t : SFTerm, sfSize t ≤ 7 → SOnlySN t → SFWN t) ∧
     (∃ t : SFTerm, sfSize t = 8 ∧ ¬ SFWN t ∧ SOnlySN t)) ∧
    (∀ X : TreeTerm, treeSize X = 3 → IsTreeBasis X) ∧
    (∀ t : TreeTerm, treeSize t = 5 → ((∀ x : TreeTerm, TreeConv (t ▲ x) x) ↔ t = I_t)) :=
  ⟨sf_subcalculus_phase_table, min_f_essential_div_8,
   fun _ h => tree_sz3_all_basis h, fun _ h => tree_sz5_identity_unique h⟩

end TreeSize5IdentityUnique

end SFExactPhase
