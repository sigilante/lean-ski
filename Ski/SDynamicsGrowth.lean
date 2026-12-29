import Ski.SDynamicsMin
open Term

/-!
# Pure-`S` Combinatory Dynamics: Exponential Active-Head Doubling (`e11`) & Universal Mod-`m` Spine-Residue Avoidance (`W m`, ∀ `m ≥ 3`)

This module advances pure-`S` combinatory dynamics beyond `Ski.SDynamics` (#210, 12-leaf `w12`)
and `Ski.SDynamicsMin` (#216, 8-leaf `w8` and 11-leaf `w11`) on two fronts:

## Part 1 — Exponential (`Θ(2^m)`) Active-Head Doubling in 11-Leaf Closed Pure `S` (`e11`)
Every previously formalized non-periodic closed pure-`S` head-reduction orbit (`w8`, `w12`, `t13`,
`w11`) had **linear stage gaps** `Δ_m = Θ(m)` (quadratic step times `Θ(m²)`). Here we shatter the
quadratic barrier at **11 leaves**:
- `e11 := S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ S` (`leaves e11 = 11`, `fold e11 = 36`).
- Self-similar doubling family `aE 0 := S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ S)`,
  `aE (m + 1) := S ⬝ (S ⬝ aE m ⬝ bE m)`, `bE m := aE m ⬝ (S ⬝ aE m)`.
- **`e11_a_step`** & **`e11_u_step`**: for all `m : Nat` and arbitrary `X, Y, L` (`spineLen Y ≤ 3`):
  - `apps (aE m ⬝ X ⬝ Y) L` reaches `apps Y (pArg Y :: qArg Y :: R ++ L)` in `8 * 2^m - 2` steps;
  - `apps (S ⬝ aE m ⬝ bE m ⬝ X) L` reaches `apps X (pArg X :: qArg X :: R ++ L)` in `16 * 2^m - 3` steps.
- **`e11_stage_step`**: starting from `orb 49 e11 = apps (S ⬝ aE 0 ⬝ bE 0 ⬝ aE 1) L₀`, stage `m`
  runs in **exact** `expGap m = 96 * 2^m - 4` head steps (`expGap (m + 1) = 2 * expGap m + 4`),
  increases the frozen log by `48 * 2^m - 7` arguments, has `Δ ≤ 2` at all `expGap m - 1` interior
  steps, and exhibits a **unique `Δ = +3` spike** (`IsSpike3`) at the stage boundary `expStageStep (m + 1)`.
- **`e11_exponential_stage_gaps`** & **`e11_not_eventually_periodic`**: consecutive `Δ = +3` spike
  gaps double exponentially (`92, 188, 380, 764, ...`, `≥ 2^(m + 6)`), and `spineLen (orb n e11)`
  (and its delta sequence) is not eventually periodic.

## Part 2 — Universal Parametric Spine-Mod-`m` Avoidance for ALL `m ≥ 3` (`W m`)
Completes the sharp dichotomy for `spineLen (orb n t) % m` on closed pure-`S` `fold = 36` orbits
(`m = 2` universal by `FireUnbounded.spine_len_parity_both`, vs. `m ≥ 3` maximally avoiding):
- For every `m ≥ 3`, `W m := S ⬝ A ⬝ iterS (2 * m - 3) S ⬝ A` (`A = S (S S) (S S)`,
  `leaves (W m) = 2 * m + 9`, `fold (W m) = 36`).
- **`W_only_two_residues_mod_m`**: for every `m ≥ 3` and every `n : Nat`,
  `spineLen (orb n (W m)) % m = 3 % m ∨ spineLen (orb n (W m)) % m = 4 % m` — visiting **only 2
  out of `m` residues** forever (avoiding `m - 2` residues, the exact theoretical minimum).
- **`spineModAut_has_non_collapsing_eternal_all`**: for every `m ≥ 3` and every target `r : Fin m`,
  the `m`-state cyclic left-only `TreeAut` `spineModAut m` admits a **non-collapsing eternal
  `fold = 36` witness**.
-/

namespace SDynamicsGrowth
open HnfS HnfSound Univwild FireSemidec FireDecidable FireUnbounded FireTwoState FireTwoStateComplete FireNonCollapsing
open HeadRec (apps)
open SDynamics (A B A_pure orb_app_frozen)
open SDynamicsMin (orb_S_apps spineLen_apps_add headArgs apps_headArgs)

/-! ## Shared Helpers -/

theorem apps_append (t : Term) (L₁ L₂ : List Term) :
    apps t (L₁ ++ L₂) = apps (apps t L₁) L₂ := by
  induction L₁ generalizing t with
  | nil => rfl
  | cons a rest ih => exact ih (t ⬝ a)

/-- Spine-length delta `≤ 2` over a window `[0, k)`. -/
def DeltaLe2 (t : Term) (k : Nat) : Prop :=
  ∀ i, i < k → spineLen (orb (i + 1) t) ≤ spineLen (orb i t) + 2

theorem deltaLe2_zero (t : Term) : DeltaLe2 t 0 := fun _ h => absurd h (Nat.not_lt_zero _)

theorem deltaLe2_step {t : Term} {k : Nat}
    (h0 : spineLen (orb 1 t) ≤ spineLen t + 2)
    (hrest : DeltaLe2 (orb 1 t) k) : DeltaLe2 t (k + 1) := by
  intro i hi
  cases i with
  | zero => exact h0
  | succ i' =>
    have h1 : orb (i' + 1 + 1) t = orb (i' + 1) (orb 1 t) := by
      rw [show i' + 1 + 1 = 1 + (i' + 1) by omega, orb_add]
    have h2 : orb (i' + 1) t = orb i' (orb 1 t) := by
      rw [show i' + 1 = 1 + i' by omega, orb_add]
    rw [h1, h2]
    exact hrest i' (by omega)

theorem deltaLe2_add {t : Term} {k₁ k₂ : Nat}
    (h1 : DeltaLe2 t k₁) (h2 : DeltaLe2 (orb k₁ t) k₂) : DeltaLe2 t (k₁ + k₂) := by
  intro i hi
  rcases Nat.lt_or_ge i k₁ with hlt | hge
  · exact h1 i hlt
  · have heq1 : orb (i + 1) t = orb ((i - k₁) + 1) (orb k₁ t) := by
      rw [← orb_add]; congr 1; omega
    have heq2 : orb i t = orb (i - k₁) (orb k₁ t) := by
      rw [← orb_add]; congr 1; omega
    rw [heq1, heq2]
    exact h2 (i - k₁) (by omega)

/-! ## Part 1: Exponential Active-Head Doubling (`e11`, 11 Leaves) -/

/-- The 11-leaf exponential-doubling closed pure-`S` term
`e11 = S S S (S (S S (S (S (S S))))) S`. -/
def e11 : Term := S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ S

theorem e11_pure : PureS e11 :=
  .app (.app (.app (.app .S .S) .S)
    (.app .S (.app (.app .S .S) (.app .S (.app .S (.app .S .S)))))) .S

theorem e11_leaves : leaves e11 = 11 := rfl

theorem e11_fold : fold e11 = 36 := by decide +kernel

/-- Recursive doubling spine-head family `aE m` (`aE (m + 1) = S (S (aE m) (bE m))`). -/
def aE : Nat → Term
  | 0 => S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ S)
  | m + 1 => S ⬝ (S ⬝ aE m ⬝ (aE m ⬝ (S ⬝ aE m)))

/-- Companion term `bE m = aE m ⬝ (S ⬝ aE m)`. -/
def bE (m : Nat) : Term := aE m ⬝ (S ⬝ aE m)

/-- Universal first argument emitted by `aE m`, `bE m`, and `S ⬝ aE m ⬝ bE m`. -/
def pArg (X : Term) : Term := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ X) ⬝ (X ⬝ (S ⬝ X))

/-- Universal second argument emitted by `aE m`, `bE m`, and `S ⬝ aE m ⬝ bE m`. -/
def qArg (X : Term) : Term := X ⬝ (S ⬝ X) ⬝ pArg X

theorem spineLen_aE : ∀ m : Nat, spineLen (aE m) = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem spineLen_bE (m : Nat) : spineLen (bE m) = 2 := by
  show spineLen (aE m) + 1 = 2
  rw [spineLen_aE]

theorem spineLen_pArg (X : Term) : spineLen (pArg X) = 3 := rfl

theorem spineLen_qArg (X : Term) : spineLen (qArg X) = spineLen X + 2 := rfl

/-- Base case `m = 0`: `apps (aE 0 ⬝ X ⬝ Y) L` reaches `apps Y (pArg Y :: qArg Y :: (X ⬝ Y) :: L)`
in **6** head steps, with `DeltaLe2` whenever `spineLen Y ≤ 3`. -/
theorem e11_a0_step (X Y : Term) (L : List Term) (hY : spineLen Y ≤ 3) :
    let t := apps (aE 0 ⬝ X ⬝ Y) L
    orb 6 t = apps Y (pArg Y :: qArg Y :: (X ⬝ Y) :: L) ∧ DeltaLe2 t 6 := by
  intro t
  let g4 : Term := S ⬝ (S ⬝ (S ⬝ S))
  let g5 : Term := S ⬝ S ⬝ g4
  have h1 : orb 1 t = apps (S ⬝ (S ⬝ g5) ⬝ S ⬝ Y ⬝ (X ⬝ Y)) L :=
    orb_S_apps (S ⬝ (S ⬝ g5) ⬝ S) X Y L
  have d0 : spineLen (orb 1 t) ≤ spineLen t + 2 := by
    rw [h1, spineLen_apps_add, spineLen_apps_add]
    show (4 : Nat) + L.length ≤ (3 : Nat) + L.length + 2; omega
  have h2 : orb 1 (orb 1 t) = apps (S ⬝ g5 ⬝ Y ⬝ (S ⬝ Y) ⬝ (X ⬝ Y)) L := by
    rw [h1]; exact orb_S_apps (S ⬝ g5) S Y ((X ⬝ Y) :: L)
  have d1 : spineLen (orb 1 (orb 1 t)) ≤ spineLen (orb 1 t) + 2 := by
    rw [h2, h1, spineLen_apps_add, spineLen_apps_add]
    show (4 : Nat) + L.length ≤ (4 : Nat) + L.length + 2; omega
  have h3 : orb 1 (orb 1 (orb 1 t)) =
      apps (S ⬝ S ⬝ g4 ⬝ (S ⬝ Y) ⬝ (Y ⬝ (S ⬝ Y)) ⬝ (X ⬝ Y)) L := by
    rw [h2]; exact orb_S_apps g5 Y (S ⬝ Y) ((X ⬝ Y) :: L)
  have d2 : spineLen (orb 1 (orb 1 (orb 1 t))) ≤ spineLen (orb 1 (orb 1 t)) + 2 := by
    rw [h3, h2, spineLen_apps_add, spineLen_apps_add]
    show (5 : Nat) + L.length ≤ (4 : Nat) + L.length + 2; omega
  have h4 : orb 1 (orb 1 (orb 1 (orb 1 t))) =
      apps (S ⬝ (S ⬝ Y) ⬝ (g4 ⬝ (S ⬝ Y)) ⬝ (Y ⬝ (S ⬝ Y)) ⬝ (X ⬝ Y)) L := by
    rw [h3]; exact orb_S_apps S g4 (S ⬝ Y) ((Y ⬝ (S ⬝ Y)) :: (X ⬝ Y) :: L)
  have d3 : spineLen (orb 1 (orb 1 (orb 1 (orb 1 t)))) ≤ spineLen (orb 1 (orb 1 (orb 1 t))) + 2 := by
    rw [h4, h3, spineLen_apps_add, spineLen_apps_add]
    show (4 : Nat) + L.length ≤ (5 : Nat) + L.length + 2; omega
  have h5 : orb 1 (orb 1 (orb 1 (orb 1 (orb 1 t)))) =
      apps (S ⬝ Y ⬝ (Y ⬝ (S ⬝ Y)) ⬝ pArg Y ⬝ (X ⬝ Y)) L := by
    rw [h4]; exact orb_S_apps (S ⬝ Y) (g4 ⬝ (S ⬝ Y)) (Y ⬝ (S ⬝ Y)) ((X ⬝ Y) :: L)
  have d4 : spineLen (orb 1 (orb 1 (orb 1 (orb 1 (orb 1 t))))) ≤
      spineLen (orb 1 (orb 1 (orb 1 (orb 1 t)))) + 2 := by
    rw [h5, h4, spineLen_apps_add, spineLen_apps_add]
    show (4 : Nat) + L.length ≤ (4 : Nat) + L.length + 2; omega
  have h6 : orb 1 (orb 1 (orb 1 (orb 1 (orb 1 (orb 1 t))))) =
      apps Y (pArg Y :: qArg Y :: (X ⬝ Y) :: L) := by
    rw [h5]; exact orb_S_apps Y (Y ⬝ (S ⬝ Y)) (pArg Y) ((X ⬝ Y) :: L)
  have d5 : spineLen (orb 1 (orb 1 (orb 1 (orb 1 (orb 1 (orb 1 t)))))) ≤
      spineLen (orb 1 (orb 1 (orb 1 (orb 1 (orb 1 t))))) + 2 := by
    rw [h6, h5, spineLen_apps_add, spineLen_apps_add]
    simp only [List.length_cons]
    have hsp5 : spineLen (S ⬝ Y ⬝ (Y ⬝ (S ⬝ Y)) ⬝ pArg Y ⬝ (X ⬝ Y)) = 4 := rfl
    rw [hsp5]; omega
  refine ⟨?_, ?_⟩
  · have h6' : orb 6 t = orb 1 (orb 1 (orb 1 (orb 1 (orb 1 (orb 1 t))))) := by
      rw [show (6 : Nat) = 5 + 1 from rfl, orb_add,
          show (5 : Nat) = 4 + 1 from rfl, orb_add,
          show (4 : Nat) = 3 + 1 from rfl, orb_add,
          show (3 : Nat) = 2 + 1 from rfl, orb_add,
          show (2 : Nat) = 1 + 1 from rfl, orb_add]
    rw [h6']; exact h6
  · exact deltaLe2_step d0 (deltaLe2_step d1 (deltaLe2_step d2 (deltaLe2_step d3
      (deltaLe2_step d4 (deltaLe2_step d5 (deltaLe2_zero _))))))

/-- Step count for `aE m ⬝ X ⬝ Y` and `bE m ⬝ X`: `8 * 2^m - 2`. -/
def aSteps (m : Nat) : Nat := 8 * 2 ^ m - 2

/-- Extra frozen tail length (beyond `pArg Y :: qArg Y`) emitted by `aE m ⬝ X ⬝ Y`: `4 * 2^m - 3`. -/
def aTail (m : Nat) : Nat := 4 * 2 ^ m - 3

/-- Step count for `S ⬝ aE m ⬝ bE m ⬝ X`: `16 * 2^m - 3`. -/
def uSteps (m : Nat) : Nat := 16 * 2 ^ m - 3

/-- Extra frozen tail length (beyond `pArg X :: qArg X`) emitted by `S ⬝ aE m ⬝ bE m ⬝ X`: `8 * 2^m - 4`. -/
def uTail (m : Nat) : Nat := 8 * 2 ^ m - 4

theorem two_pow_pos (m : Nat) : 1 ≤ 2 ^ m := by
  induction m with
  | zero => exact Nat.le_refl 1
  | succ m ih => rw [Nat.pow_succ]; omega

/-- **Exponential Doubling Engine (`e11_a_step`)**: for every `m : Nat` and arbitrary `X, Y, L`
with `spineLen Y ≤ 3`, `apps (aE m ⬝ X ⬝ Y) L` reaches `apps Y (pArg Y :: qArg Y :: R ++ L)` in
exact `8 * 2^m - 2` head steps with `R.length = 4 * 2^m - 3` and `DeltaLe2` throughout. -/
theorem e11_a_step : ∀ (m : Nat) (X Y : Term) (L : List Term), spineLen Y ≤ 3 →
    ∃ R : List Term, R.length = aTail m ∧
      orb (aSteps m) (apps (aE m ⬝ X ⬝ Y) L) = apps Y (pArg Y :: qArg Y :: (R ++ L)) ∧
      DeltaLe2 (apps (aE m ⬝ X ⬝ Y) L) (aSteps m)
  | 0, X, Y, L, hY => by
    obtain ⟨h6, hd⟩ := e11_a0_step X Y L hY
    exact ⟨[X ⬝ Y], rfl, h6, hd⟩
  | m + 1, X, Y, L, hY => by
    let t := apps (aE (m + 1) ⬝ X ⬝ Y) L
    have h1 : orb 1 t = apps (S ⬝ aE m ⬝ bE m ⬝ Y) ((X ⬝ Y) :: L) :=
      orb_S_apps (S ⬝ aE m ⬝ bE m) X Y L
    have d0 : spineLen (orb 1 t) ≤ spineLen t + 2 := by
      rw [h1, spineLen_apps_add, spineLen_apps_add]
      simp only [List.length_cons]
      have hsp1 : spineLen (S ⬝ aE m ⬝ bE m ⬝ Y) = 3 := rfl
      have hsp0 : spineLen (aE (m + 1) ⬝ X ⬝ Y) = 3 := rfl
      rw [hsp1, hsp0]; omega
    have h2 : orb 1 (orb 1 t) = apps (aE m ⬝ Y ⬝ (bE m ⬝ Y)) ((X ⬝ Y) :: L) := by
      rw [h1]; exact orb_S_apps (aE m) (bE m) Y ((X ⬝ Y) :: L)
    have d1 : spineLen (orb 1 (orb 1 t)) ≤ spineLen (orb 1 t) + 2 := by
      rw [h2, h1, spineLen_apps_add, spineLen_apps_add]
      simp only [List.length_cons]
      have hsp2 : spineLen (aE m ⬝ Y ⬝ (bE m ⬝ Y)) = spineLen (aE m) + 2 := rfl
      have hsp1 : spineLen (S ⬝ aE m ⬝ bE m ⬝ Y) = 3 := rfl
      rw [hsp2, spineLen_aE, hsp1]; omega
    have hbY : spineLen (bE m ⬝ Y) ≤ 3 := by
      show spineLen (bE m) + 1 ≤ 3; rw [spineLen_bE]; omega
    obtain ⟨R₁, hR₁len, hA, hdA⟩ := e11_a_step m Y (bE m ⬝ Y) ((X ⬝ Y) :: L) hbY
    let L₁ : List Term := pArg (bE m ⬝ Y) :: qArg (bE m ⬝ Y) :: (R₁ ++ (X ⬝ Y) :: L)
    obtain ⟨R₂, hR₂len, hB, hdB⟩ := e11_a_step m (S ⬝ aE m) Y L₁ hY
    have hsteps_eq : aSteps (m + 1) = 1 + (1 + (aSteps m + aSteps m)) := by
      have hp := two_pow_pos m
      simp only [aSteps, Nat.pow_succ]; omega
    have htail_eq : (R₂ ++ (pArg (bE m ⬝ Y) :: qArg (bE m ⬝ Y) :: (R₁ ++ [X ⬝ Y]))).length =
        aTail (m + 1) := by
      have hp := two_pow_pos m
      simp only [List.length_append, List.length_cons, List.length_nil, hR₁len, hR₂len, aTail,
        Nat.pow_succ]
      omega
    refine ⟨R₂ ++ (pArg (bE m ⬝ Y) :: qArg (bE m ⬝ Y) :: (R₁ ++ [X ⬝ Y])), htail_eq, ?_, ?_⟩
    · rw [hsteps_eq, orb_add 1, orb_add 1, h2, orb_add (aSteps m) (aSteps m), hA]
      have heq : apps (bE m ⬝ Y) L₁ = apps (aE m ⬝ (S ⬝ aE m) ⬝ Y) L₁ := rfl
      rw [heq, hB]
      simp only [L₁, List.append_assoc, List.cons_append, List.nil_append]
    · rw [hsteps_eq]
      have hcomm : 1 + (1 + (aSteps m + aSteps m)) = (aSteps m + aSteps m) + 1 + 1 := by omega
      rw [hcomm]
      apply deltaLe2_step d0
      apply deltaLe2_step d1
      rw [h2]
      apply deltaLe2_add hdA
      rw [hA]
      exact hdB

/-- Companion corollary: `apps (bE m ⬝ X) L` reaches `apps X (pArg X :: qArg X :: R ++ L)` in
exact `8 * 2^m - 2` steps (`bE m ⬝ X = aE m ⬝ (S ⬝ aE m) ⬝ X`). -/
theorem e11_b_step (m : Nat) (X : Term) (L : List Term) (hX : spineLen X ≤ 3) :
    ∃ R : List Term, R.length = aTail m ∧
      orb (aSteps m) (apps (bE m ⬝ X) L) = apps X (pArg X :: qArg X :: (R ++ L)) ∧
      DeltaLe2 (apps (bE m ⬝ X) L) (aSteps m) :=
  e11_a_step m (S ⬝ aE m) X L hX

/-- **Doubled `S ⬝ aE m ⬝ bE m ⬝ X` Unwinding (`e11_u_step`)**: reaches
`apps X (pArg X :: qArg X :: R ++ L)` in exact `16 * 2^m - 3` steps with `R.length = 8 * 2^m - 4`
and `DeltaLe2` throughout. -/
theorem e11_u_step (m : Nat) (X : Term) (L : List Term) (hX : spineLen X ≤ 3) :
    ∃ R : List Term, R.length = uTail m ∧
      orb (uSteps m) (apps (S ⬝ aE m ⬝ bE m ⬝ X) L) = apps X (pArg X :: qArg X :: (R ++ L)) ∧
      DeltaLe2 (apps (S ⬝ aE m ⬝ bE m ⬝ X) L) (uSteps m) := by
  let t := apps (S ⬝ aE m ⬝ bE m ⬝ X) L
  have h1 : orb 1 t = apps (aE m ⬝ X ⬝ (bE m ⬝ X)) L := orb_S_apps (aE m) (bE m) X L
  have d0 : spineLen (orb 1 t) ≤ spineLen t + 2 := by
    rw [h1, spineLen_apps_add, spineLen_apps_add]
    have hsp1 : spineLen (aE m ⬝ X ⬝ (bE m ⬝ X)) = spineLen (aE m) + 2 := rfl
    have hsp0 : spineLen (S ⬝ aE m ⬝ bE m ⬝ X) = 3 := rfl
    rw [hsp1, spineLen_aE, hsp0]; omega
  have hbX : spineLen (bE m ⬝ X) ≤ 3 := by
    show spineLen (bE m) + 1 ≤ 3; rw [spineLen_bE]; omega
  obtain ⟨R₁, hR₁len, hA, hdA⟩ := e11_a_step m X (bE m ⬝ X) L hbX
  let L₁ : List Term := pArg (bE m ⬝ X) :: qArg (bE m ⬝ X) :: (R₁ ++ L)
  obtain ⟨R₂, hR₂len, hB, hdB⟩ := e11_b_step m X L₁ hX
  have hsteps_eq : uSteps m = 1 + (aSteps m + aSteps m) := by
    have hp := two_pow_pos m
    simp only [uSteps, aSteps]; omega
  have htail_eq : (R₂ ++ (pArg (bE m ⬝ X) :: qArg (bE m ⬝ X) :: R₁)).length = uTail m := by
    have hp := two_pow_pos m
    simp only [List.length_append, List.length_cons, hR₁len, hR₂len, uTail, aTail]; omega
  refine ⟨R₂ ++ (pArg (bE m ⬝ X) :: qArg (bE m ⬝ X) :: R₁), htail_eq, ?_, ?_⟩
  · rw [hsteps_eq, orb_add 1, h1, orb_add (aSteps m) (aSteps m), hA, hB]
    simp only [L₁, List.append_assoc, List.cons_append]
  · rw [hsteps_eq, Nat.add_comm 1 _]
    apply deltaLe2_step d0
    rw [h1]
    apply deltaLe2_add hdA
    rw [hA]
    exact hdB

/-- Phase 4 (4 steps): `apps (pArg (aE k)) (P :: L)` reduces in 4 head steps to
`apps (bE k ⬝ (S ⬝ aE k ⬝ bE k)) (P :: ((S ⬝ aE k ⬝ bE k ⬝ (bE k ⬝ (S ⬝ aE k ⬝ bE k))) ⬝ P) :: L)`
with `DeltaLe2` throughout. -/
theorem e11_pA_step (k : Nat) (P : Term) (L : List Term) :
    let u := S ⬝ aE k ⬝ bE k
    let t := apps (pArg (aE k)) (P :: L)
    orb 4 t = apps (bE k ⬝ u) (P :: ((u ⬝ (bE k ⬝ u)) ⬝ P) :: L) ∧ DeltaLe2 t 4 := by
  intro u t
  have h1 : orb 1 t = apps (S ⬝ (S ⬝ S) ⬝ bE k ⬝ u) (P :: L) :=
    orb_S_apps (S ⬝ (S ⬝ S)) (S ⬝ aE k) (bE k) (P :: L)
  have d0 : spineLen (orb 1 t) ≤ spineLen t + 2 := by
    rw [h1, spineLen_apps_add, spineLen_apps_add]; simp only [List.length_cons]
    have hsp1 : spineLen (S ⬝ (S ⬝ S) ⬝ bE k ⬝ u) = 3 := rfl
    have hsp0 : spineLen (pArg (aE k)) = 3 := rfl
    rw [hsp1, hsp0]; omega
  have h2 : orb 1 (orb 1 t) = apps (S ⬝ S ⬝ u ⬝ (bE k ⬝ u)) (P :: L) := by
    rw [h1]; exact orb_S_apps (S ⬝ S) (bE k) u (P :: L)
  have d1 : spineLen (orb 1 (orb 1 t)) ≤ spineLen (orb 1 t) + 2 := by
    rw [h2, h1, spineLen_apps_add, spineLen_apps_add]; simp only [List.length_cons]
    have hsp2 : spineLen (S ⬝ S ⬝ u ⬝ (bE k ⬝ u)) = 3 := rfl
    have hsp1 : spineLen (S ⬝ (S ⬝ S) ⬝ bE k ⬝ u) = 3 := rfl
    rw [hsp2, hsp1]; omega
  have h3 : orb 1 (orb 1 (orb 1 t)) = apps (S ⬝ (bE k ⬝ u) ⬝ (u ⬝ (bE k ⬝ u)) ⬝ P) L := by
    rw [h2]; exact orb_S_apps S u (bE k ⬝ u) (P :: L)
  have d2 : spineLen (orb 1 (orb 1 (orb 1 t))) ≤ spineLen (orb 1 (orb 1 t)) + 2 := by
    rw [h3, h2, spineLen_apps_add, spineLen_apps_add]; simp only [List.length_cons]
    have hsp3 : spineLen (S ⬝ (bE k ⬝ u) ⬝ (u ⬝ (bE k ⬝ u)) ⬝ P) = 3 := rfl
    have hsp2 : spineLen (S ⬝ S ⬝ u ⬝ (bE k ⬝ u)) = 3 := rfl
    rw [hsp3, hsp2]; omega
  have h4 : orb 1 (orb 1 (orb 1 (orb 1 t))) =
      apps (bE k ⬝ u) (P :: ((u ⬝ (bE k ⬝ u)) ⬝ P) :: L) := by
    rw [h3]; exact orb_S_apps (bE k ⬝ u) (u ⬝ (bE k ⬝ u)) P L
  have d3 : spineLen (orb 1 (orb 1 (orb 1 (orb 1 t)))) ≤
      spineLen (orb 1 (orb 1 (orb 1 t))) + 2 := by
    rw [h4, h3, spineLen_apps_add, spineLen_apps_add]; simp only [List.length_cons]
    have hsp4 : spineLen (bE k ⬝ u) = spineLen (bE k) + 1 := rfl
    have hsp3 : spineLen (S ⬝ (bE k ⬝ u) ⬝ (u ⬝ (bE k ⬝ u)) ⬝ P) = 3 := rfl
    rw [hsp4, spineLen_bE, hsp3]; omega
  refine ⟨?_, ?_⟩
  · have h4' : orb 4 t = orb 1 (orb 1 (orb 1 (orb 1 t))) := by
      rw [show (4 : Nat) = 3 + 1 from rfl, orb_add,
          show (3 : Nat) = 2 + 1 from rfl, orb_add,
          show (2 : Nat) = 1 + 1 from rfl, orb_add]
    rw [h4']; exact h4
  · exact deltaLe2_step d0 (deltaLe2_step d1 (deltaLe2_step d2 (deltaLe2_step d3 (deltaLe2_zero _))))

/-- Phase 7 (4 steps): `apps (pArg (S ⬝ aE k ⬝ bE k)) (P :: L)` reaches
`apps (S ⬝ aE k ⬝ bE k ⬝ aE (k + 1)) (R ++ L)` in 4 head steps (`|R| = 3`), with `DeltaLe2` on the
first 3 steps and an exact **`Δ = +3` spike** on the 4th step! -/
theorem e11_pU_step (k : Nat) (P : Term) (L : List Term) :
    let u := S ⬝ aE k ⬝ bE k
    let a' := aE (k + 1)
    let t := apps (pArg u) (P :: L)
    ∃ R : List Term, R.length = 3 ∧
      orb 4 t = apps (S ⬝ aE k ⬝ bE k ⬝ a') (R ++ L) ∧
      DeltaLe2 t 3 ∧
      spineLen (orb 4 t) = spineLen (orb 3 t) + 3 := by
  intro u a' t
  let v := u ⬝ a'
  have h1 : orb 1 t = apps (S ⬝ (S ⬝ S) ⬝ v ⬝ (a' ⬝ v)) (P :: L) :=
    orb_S_apps (S ⬝ (S ⬝ S)) a' v (P :: L)
  have d0 : spineLen (orb 1 t) ≤ spineLen t + 2 := by
    rw [h1, spineLen_apps_add, spineLen_apps_add]; simp only [List.length_cons]
    have hsp1 : spineLen (S ⬝ (S ⬝ S) ⬝ v ⬝ (a' ⬝ v)) = 3 := rfl
    have hsp0 : spineLen (pArg u) = 3 := rfl
    rw [hsp1, hsp0]; omega
  have h2 : orb 1 (orb 1 t) = apps (S ⬝ S ⬝ (a' ⬝ v) ⬝ (v ⬝ (a' ⬝ v))) (P :: L) := by
    rw [h1]; exact orb_S_apps (S ⬝ S) v (a' ⬝ v) (P :: L)
  have d1 : spineLen (orb 1 (orb 1 t)) ≤ spineLen (orb 1 t) + 2 := by
    rw [h2, h1, spineLen_apps_add, spineLen_apps_add]; simp only [List.length_cons]
    have hsp2 : spineLen (S ⬝ S ⬝ (a' ⬝ v) ⬝ (v ⬝ (a' ⬝ v))) = 3 := rfl
    have hsp1 : spineLen (S ⬝ (S ⬝ S) ⬝ v ⬝ (a' ⬝ v)) = 3 := rfl
    rw [hsp2, hsp1]; omega
  have h3 : orb 1 (orb 1 (orb 1 t)) =
      apps (S ⬝ (v ⬝ (a' ⬝ v)) ⬝ ((a' ⬝ v) ⬝ (v ⬝ (a' ⬝ v))) ⬝ P) L := by
    rw [h2]; exact orb_S_apps S (a' ⬝ v) (v ⬝ (a' ⬝ v)) (P :: L)
  have d2 : spineLen (orb 1 (orb 1 (orb 1 t))) ≤ spineLen (orb 1 (orb 1 t)) + 2 := by
    rw [h3, h2, spineLen_apps_add, spineLen_apps_add]; simp only [List.length_cons]
    have hsp3 : spineLen (S ⬝ (v ⬝ (a' ⬝ v)) ⬝ ((a' ⬝ v) ⬝ (v ⬝ (a' ⬝ v))) ⬝ P) = 3 := rfl
    have hsp2 : spineLen (S ⬝ S ⬝ (a' ⬝ v) ⬝ (v ⬝ (a' ⬝ v))) = 3 := rfl
    rw [hsp3, hsp2]; omega
  let R : List Term := [a' ⬝ v, P, ((a' ⬝ v) ⬝ (v ⬝ (a' ⬝ v))) ⬝ P]
  have h4 : orb 1 (orb 1 (orb 1 (orb 1 t))) = apps (S ⬝ aE k ⬝ bE k ⬝ a') (R ++ L) := by
    rw [h3]
    exact orb_S_apps (v ⬝ (a' ⬝ v)) ((a' ⬝ v) ⬝ (v ⬝ (a' ⬝ v))) P L
  have h3eq : orb 3 t = apps (S ⬝ (v ⬝ (a' ⬝ v)) ⬝ ((a' ⬝ v) ⬝ (v ⬝ (a' ⬝ v))) ⬝ P) L := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add, show (2 : Nat) = 1 + 1 from rfl, orb_add]
    exact h3
  have h4eq : orb 4 t = apps (S ⬝ aE k ⬝ bE k ⬝ a') (R ++ L) := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add,
        show (3 : Nat) = 2 + 1 from rfl, orb_add,
        show (2 : Nat) = 1 + 1 from rfl, orb_add]
    exact h4
  have hsp : spineLen (orb 4 t) = spineLen (orb 3 t) + 3 := by
    rw [h4eq, h3eq, spineLen_apps_add, spineLen_apps_add]
    simp only [R, List.cons_append, List.nil_append, List.length_cons]
    have hsp4 : spineLen (S ⬝ aE k ⬝ bE k ⬝ a') = 3 := rfl
    have hsp3 : spineLen (S ⬝ (v ⬝ (a' ⬝ v)) ⬝ ((a' ⬝ v) ⬝ (v ⬝ (a' ⬝ v))) ⬝ P) = 3 := rfl
    rw [hsp4, hsp3]; omega
  exact ⟨R, rfl, h4eq, deltaLe2_step d0 (deltaLe2_step d1 (deltaLe2_step d2 (deltaLe2_zero _))), hsp⟩

/-- Exact stage gap of `e11` at stage `m`: `expGap m = 96 * 2^m - 4` (`92, 188, 380, 764, ...`). -/
def expGap (m : Nat) : Nat := 96 * 2 ^ m - 4

/-- Exact cumulative step index of stage `m` of `e11` (`49, 141, 329, 709, ...`). -/
def expStageStep : Nat → Nat
  | 0 => 49
  | m + 1 => expStageStep m + expGap m

theorem expGap_succ (m : Nat) : expGap (m + 1) = 2 * expGap m + 4 := by
  have hp := two_pow_pos m
  simp only [expGap, Nat.pow_succ]; omega

theorem expGap_ge_two_pow (m : Nat) : 2 ^ (m + 6) ≤ expGap m := by
  have hp := two_pow_pos m
  have hpow : 2 ^ (m + 6) = 64 * 2 ^ m := by
    rw [Nat.pow_add]; omega
  rw [hpow]; simp only [expGap]; omega

/-- **Exact Exponential Stage-Doubling Recurrence (`e11_stage_step`)**:
starting from `apps (S ⬝ aE m ⬝ bE m ⬝ aE (m + 1)) L`, after exact `expGap m = 96 * 2^m - 4` steps,
the orbit lands at `apps (S ⬝ aE (m + 1) ⬝ bE (m + 1) ⬝ aE (m + 2)) (R ++ L)` with
`R.length = 48 * 2^m - 7`, `DeltaLe2` on all `expGap m - 1` interior steps, and an exact
`Δ = +3` spike on the final boundary step! -/
theorem e11_stage_step (m : Nat) (L : List Term) :
    let t := apps (S ⬝ aE m ⬝ bE m ⬝ aE (m + 1)) L
    ∃ R : List Term, R.length = 48 * 2 ^ m - 7 ∧
      orb (expGap m) t = apps (S ⬝ aE (m + 1) ⬝ bE (m + 1) ⬝ aE (m + 2)) (R ++ L) ∧
      DeltaLe2 t (expGap m - 1) ∧
      spineLen (orb (expGap m) t) = spineLen (orb (expGap m - 1) t) + 3 := by
  intro t
  let a1 := aE (m + 1)
  let b1 := bE (m + 1)
  let u1 := S ⬝ a1 ⬝ b1
  have ha1 : spineLen a1 ≤ 3 := by rw [spineLen_aE]; omega
  obtain ⟨R1, hR1, hP1, hd1⟩ := e11_u_step m a1 L ha1
  have hqa1 : spineLen (qArg a1) ≤ 3 := by
    rw [spineLen_qArg, spineLen_aE]; omega
  obtain ⟨R2, hR2, hP2, hd2⟩ := e11_a_step (m + 1) (pArg a1) (qArg a1) (R1 ++ L) hqa1
  let L2 : List Term := pArg (qArg a1) :: qArg (qArg a1) :: (R2 ++ (R1 ++ L))
  have hpa1 : spineLen (pArg a1) ≤ 3 := by rw [spineLen_pArg]; exact Nat.le_refl 3
  obtain ⟨R3, hR3, hP3, hd3⟩ := e11_b_step (m + 1) (pArg a1) L2 hpa1
  let L3 : List Term := qArg (pArg a1) :: (R3 ++ L2)
  obtain ⟨hP4, hd4⟩ := e11_pA_step (m + 1) (pArg (pArg a1)) L3
  let L4 : List Term := pArg (pArg a1) :: ((u1 ⬝ (b1 ⬝ u1)) ⬝ pArg (pArg a1)) :: L3
  have hu1 : spineLen u1 ≤ 3 := by show 2 ≤ 3; omega
  obtain ⟨R5, hR5, hP5, hd5⟩ := e11_b_step (m + 1) u1 L4 hu1
  let L5 : List Term := qArg u1 :: (R5 ++ L4)
  have hpu1 : spineLen (pArg u1) ≤ 3 := by rw [spineLen_pArg]; exact Nat.le_refl 3
  obtain ⟨R6, hR6, hP6, hd6⟩ := e11_u_step (m + 1) (pArg u1) L5 hpu1
  let L6 : List Term := qArg (pArg u1) :: (R6 ++ L5)
  obtain ⟨R7, hR7, hP7, hd7, hsp7⟩ := e11_pU_step (m + 1) (pArg (pArg u1)) L6
  let s1 := uSteps m
  let s2 := aSteps (m + 1)
  let s3 := aSteps (m + 1)
  let s4 := 4
  let s5 := aSteps (m + 1)
  let s6 := uSteps (m + 1)
  have hhp := two_pow_pos m
  have hsum_pre : s1 + s2 + s3 + s4 + s5 + s6 = expGap m - 4 := by
    simp only [s1, s2, s3, s4, s5, s6, uSteps, aSteps, expGap, Nat.pow_succ]; omega
  have hsum_full : (s1 + s2 + s3 + s4 + s5 + s6) + 4 = expGap m := by
    rw [hsum_pre]; simp only [expGap]; omega
  have hsum_int : (s1 + s2 + s3 + s4 + s5 + s6) + 3 = expGap m - 1 := by
    rw [hsum_pre]; simp only [expGap]; omega
  have hc2 : orb (s1 + s2) t = apps (qArg a1) L2 := by
    rw [orb_add s1 s2, hP1]; exact hP2
  have hc3 : orb (s1 + s2 + s3) t = apps (pArg a1) (pArg (pArg a1) :: L3) := by
    rw [orb_add (s1 + s2) s3, hc2]; exact hP3
  have hc4 : orb (s1 + s2 + s3 + s4) t = apps (b1 ⬝ u1) L4 := by
    rw [orb_add _ s4, hc3]; exact hP4
  have hc5 : orb (s1 + s2 + s3 + s4 + s5) t = apps (S ⬝ a1 ⬝ b1 ⬝ pArg u1) L5 := by
    rw [orb_add _ s5, hc4]; exact hP5
  have hc6 : orb (s1 + s2 + s3 + s4 + s5 + s6) t = apps (pArg u1) (pArg (pArg u1) :: L6) := by
    rw [orb_add _ s6, hc5]; exact hP6
  let Rall : List Term :=
    R7 ++ (qArg (pArg u1) :: (R6 ++ (qArg u1 :: (R5 ++
      (pArg (pArg a1) :: ((u1 ⬝ (b1 ⬝ u1)) ⬝ pArg (pArg a1)) ::
        (qArg (pArg a1) :: (R3 ++ (pArg (qArg a1) :: qArg (qArg a1) :: (R2 ++ R1)))))))))
  have hRall_len : Rall.length = 48 * 2 ^ m - 7 := by
    simp only [Rall, List.length_append, List.length_cons, hR1, hR2, hR3, hR5, hR6, hR7,
      uTail, aTail, Nat.pow_succ]
    omega
  have hc7 : orb (expGap m) t = apps (S ⬝ a1 ⬝ b1 ⬝ aE (m + 2)) (Rall ++ L) := by
    rw [← hsum_full, orb_add _ 4, hc6, hP7]
    simp only [Rall, L6, L5, L4, L3, L2, u1, b1, a1, List.append_assoc, List.cons_append]
  have hd_all : DeltaLe2 t (expGap m - 1) := by
    rw [← hsum_int]
    apply deltaLe2_add
    · apply deltaLe2_add
      · apply deltaLe2_add
        · apply deltaLe2_add
          · apply deltaLe2_add
            · apply deltaLe2_add hd1
              rw [hP1]; exact hd2
            · rw [hc2]; exact hd3
          · rw [hc3]; exact hd4
        · rw [hc4]; exact hd5
      · rw [hc5]; exact hd6
    · rw [hc6]; exact hd7
  have hsp_end : spineLen (orb (expGap m) t) = spineLen (orb (expGap m - 1) t) + 3 := by
    have h4' : orb (expGap m) t = orb 4 (orb (s1 + s2 + s3 + s4 + s5 + s6) t) := by
      rw [← hsum_full, orb_add]
    have h3' : orb (expGap m - 1) t = orb 3 (orb (s1 + s2 + s3 + s4 + s5 + s6) t) := by
      rw [← hsum_int, orb_add]
    rw [h4', h3', hc6]
    exact hsp7
  exact ⟨Rall, hRall_len, hc7, hd_all, hsp_end⟩

/-- Initial 10-step entry into `aE 0` (126 leaves — instant kernel `decide`):
`orb 10 e11 = apps (aE 0 ⬝ pArg (aE 0) ⬝ qArg (aE 0)) L₁₀`. -/
theorem e11_entry10 :
    ∃ L₁₀ : List Term, orb 10 e11 = apps (aE 0 ⬝ pArg (aE 0) ⬝ qArg (aE 0)) L₁₀ := by
  have hchk : ((headArgs (orb 10 e11)).1 == S &&
      (headArgs (orb 10 e11)).2.take 3 ==
        [S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ S, pArg (aE 0), qArg (aE 0)]) = true := by
    decide
  have happ : apps (headArgs (orb 10 e11)).1 (headArgs (orb 10 e11)).2 = orb 10 e11 :=
    apps_headArgs (orb 10 e11)
  generalize headArgs (orb 10 e11) = p at hchk happ
  have hp1 : p.1 = S := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.1
  have hp2 : p.2.take 3 =
      [S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ S, pArg (aE 0), qArg (aE 0)] := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.2
  refine ⟨p.2.drop 3, ?_⟩
  have hsplit : p.2 =
      [S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ S, pArg (aE 0), qArg (aE 0)] ++ p.2.drop 3 := by
    rw [← hp2, List.take_append_drop]
  rw [← happ, hp1, hsplit]
  rfl

/-- Initial 49-step entry into `e11`'s doubling engine:
`orb 49 e11 = apps (S ⬝ aE 0 ⬝ bE 0 ⬝ aE 1) L₀` (derived symbolically from `e11_entry10`). -/
theorem e11_entry49 :
    ∃ L₀ : List Term, orb 49 e11 = apps (S ⬝ aE 0 ⬝ bE 0 ⬝ aE 1) L₀ := by
  obtain ⟨L₁₀, h10⟩ := e11_entry10
  let a0 := aE 0
  let b0 := bE 0
  let u0 := S ⬝ a0 ⬝ b0
  have hqa0 : spineLen (qArg a0) ≤ 3 := by rw [spineLen_qArg, spineLen_aE]; omega
  obtain ⟨h16', _⟩ := e11_a0_step (pArg a0) (qArg a0) L₁₀ hqa0
  let L16 : List Term := pArg (qArg a0) :: qArg (qArg a0) :: (pArg a0 ⬝ qArg a0) :: L₁₀
  have h16 : orb 16 e11 = apps (b0 ⬝ pArg a0) L16 := by
    rw [show (16 : Nat) = 10 + 6 from rfl, orb_add 10 6, h10]; exact h16'
  have hpa0 : spineLen (pArg a0) ≤ 3 := by rw [spineLen_pArg]; exact Nat.le_refl 3
  obtain ⟨R22, _, h22', _⟩ := e11_b_step 0 (pArg a0) L16 hpa0
  let L22 : List Term := qArg (pArg a0) :: (R22 ++ L16)
  have h22 : orb 22 e11 = apps (pArg a0) (pArg (pArg a0) :: L22) := by
    rw [show (22 : Nat) = 16 + 6 from rfl, orb_add 16 6, h16]; exact h22'
  obtain ⟨h26', _⟩ := e11_pA_step 0 (pArg (pArg a0)) L22
  let L26 : List Term := pArg (pArg a0) :: ((u0 ⬝ (b0 ⬝ u0)) ⬝ pArg (pArg a0)) :: L22
  have h26 : orb 26 e11 = apps (b0 ⬝ u0) L26 := by
    rw [show (26 : Nat) = 22 + 4 from rfl, orb_add 22 4, h22]; exact h26'
  have hu0 : spineLen u0 ≤ 3 := by show 2 ≤ 3; omega
  obtain ⟨R32, _, h32', _⟩ := e11_b_step 0 u0 L26 hu0
  let L32 : List Term := qArg u0 :: (R32 ++ L26)
  have h32 : orb 32 e11 = apps (S ⬝ a0 ⬝ b0 ⬝ pArg u0) L32 := by
    rw [show (32 : Nat) = 26 + 6 from rfl, orb_add 26 6, h26]; exact h32'
  have hpu0 : spineLen (pArg u0) ≤ 3 := by rw [spineLen_pArg]; exact Nat.le_refl 3
  obtain ⟨R45, _, h45', _⟩ := e11_u_step 0 (pArg u0) L32 hpu0
  let L45 : List Term := qArg (pArg u0) :: (R45 ++ L32)
  have h45 : orb 45 e11 = apps (pArg u0) (pArg (pArg u0) :: L45) := by
    rw [show (45 : Nat) = 32 + 13 from rfl, orb_add 32 13, h32]; exact h45'
  obtain ⟨R49, _, h49', _, _⟩ := e11_pU_step 0 (pArg (pArg u0)) L45
  refine ⟨R49 ++ L45, ?_⟩
  rw [show (49 : Nat) = 45 + 4 from rfl, orb_add 45 4, h45]
  exact h49'

/-- All-stage exponential orbit theorem for `e11`. -/
theorem e11_orb_stage (m : Nat) :
    ∃ L : List Term,
      orb (expStageStep m) e11 = apps (S ⬝ aE m ⬝ bE m ⬝ aE (m + 1)) L := by
  induction m with
  | zero => exact e11_entry49
  | succ m ih =>
    obtain ⟨L, hL⟩ := ih
    obtain ⟨R, _, hst, _, _⟩ := e11_stage_step m L
    refine ⟨R ++ L, ?_⟩
    show orb (expStageStep m + expGap m) e11 = _
    rw [orb_add (expStageStep m) (expGap m), hL]
    exact hst

/-- Stage-boundary `Δ = +3` spike predicate for `e11`. -/
def IsSpike3 (t : Term) (n : Nat) : Prop :=
  spineLen (orb n t) = spineLen (orb (n - 1) t) + 3

theorem expStageStep_mono : ∀ m : Nat, expStageStep m < expStageStep (m + 1) := by
  intro m
  have hp := two_pow_pos m
  show expStageStep m < expStageStep m + (96 * 2 ^ m - 4)
  omega

theorem expStageStep_strictMono {m₁ m₂ : Nat} (h : m₁ < m₂) :
    expStageStep m₁ < expStageStep m₂ := by
  induction h with
  | refl => exact expStageStep_mono m₁
  | step _ ih => exact Nat.lt_trans ih (expStageStep_mono _)

theorem expStageStep_unbounded : ∀ N : Nat, ∃ m, N < expStageStep m := by
  intro N
  induction N with
  | zero => exact ⟨0, by decide⟩
  | succ N ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + 1, Nat.lt_of_le_of_lt hm (expStageStep_mono m)⟩

/-- Every stage boundary `expStageStep (m + 1)` is a `Δ = +3` spike of `e11`. -/
theorem e11_stage_is_spike3 (m : Nat) : IsSpike3 e11 (expStageStep (m + 1)) := by
  obtain ⟨L, hL⟩ := e11_orb_stage m
  obtain ⟨_, _, _, _, hsp⟩ := e11_stage_step m L
  have hhp := two_pow_pos m
  have h1 : expStageStep (m + 1) = expStageStep m + expGap m := rfl
  have h2 : expStageStep (m + 1) - 1 = expStageStep m + (expGap m - 1) := by
    show expStageStep m + expGap m - 1 = expStageStep m + (expGap m - 1)
    simp only [expGap]; omega
  unfold IsSpike3
  rw [h2, h1, orb_add, orb_add, hL]
  exact hsp

/-- No interior step strictly between `expStageStep m` and `expStageStep (m + 1)` is a `Δ = +3` spike. -/
theorem e11_no_interior_spike3 (m : Nat) {n : Nat}
    (hlo : expStageStep m < n) (hhi : n < expStageStep (m + 1)) : ¬ IsSpike3 e11 n := by
  obtain ⟨L, hL⟩ := e11_orb_stage m
  obtain ⟨_, _, _, hd, _⟩ := e11_stage_step m L
  let i := n - 1 - expStageStep m
  have hi : i < expGap m - 1 := by
    have : expStageStep (m + 1) = expStageStep m + expGap m := rfl
    omega
  have hn1 : n = expStageStep m + (i + 1) := by omega
  have hn0 : n - 1 = expStageStep m + i := by omega
  have h1 : orb n e11 = orb (i + 1) (orb (expStageStep m) e11) := by rw [hn1, orb_add]
  have h0 : orb (n - 1) e11 = orb i (orb (expStageStep m) e11) := by rw [hn0, orb_add]
  have hle := hd i hi
  intro hsp
  unfold IsSpike3 at hsp
  rw [h1, h0, hL] at hsp
  omega

/-- **Exact Exponential Spike-Gap Theorem (`e11_exponential_stage_gaps`)**:
for every `m : Nat`, `expStageStep (m + 1)` and `expStageStep (m + 2)` are consecutive `Δ = +3`
spikes of `e11` with exact gap `96 * 2^(m + 1) - 4` (`≥ 2^(m + 7)`), doubling at every stage
(`expGap (m + 1) = 2 * expGap m + 4`). -/
theorem e11_exponential_stage_gaps (m : Nat) :
    IsSpike3 e11 (expStageStep (m + 1)) ∧
    IsSpike3 e11 (expStageStep (m + 2)) ∧
    (∀ n, expStageStep (m + 1) < n → n < expStageStep (m + 2) → ¬ IsSpike3 e11 n) ∧
    expStageStep (m + 2) - expStageStep (m + 1) = 96 * 2 ^ (m + 1) - 4 ∧
    2 ^ (m + 7) ≤ expStageStep (m + 2) - expStageStep (m + 1) := by
  refine ⟨e11_stage_is_spike3 m, e11_stage_is_spike3 (m + 1),
    fun n hlo hhi => e11_no_interior_spike3 (m + 1) hlo hhi, ?_, ?_⟩
  · show (expStageStep (m + 1) + expGap (m + 1)) - expStageStep (m + 1) = expGap (m + 1)
    omega
  · have hge := expGap_ge_two_pow (m + 1)
    have hpow : m + 1 + 6 = m + 7 := by omega
    rw [hpow] at hge
    show 2 ^ (m + 7) ≤ (expStageStep (m + 1) + expGap (m + 1)) - expStageStep (m + 1)
    omega

/-- **Non-periodicity of `e11` (`e11_not_eventually_periodic`)**: the spine-length delta sequence
of `e11` is not eventually periodic. -/
theorem e11_not_eventually_periodic :
    ¬ ∃ N P : Nat, 0 < P ∧ ∀ n, N ≤ n →
      spineLen (orb (n + P) e11) - spineLen (orb (n + P - 1) e11) =
      spineLen (orb n e11) - spineLen (orb (n - 1) e11) := by
  rintro ⟨N, P, hP, hper⟩
  obtain ⟨m₀, hm₀⟩ := expStageStep_unbounded N
  let m := max m₀ P
  have hmN : N ≤ expStageStep (m + 1) :=
    Nat.le_trans (Nat.le_of_lt hm₀)
      (Nat.le_of_lt (expStageStep_strictMono (Nat.lt_succ_of_le (Nat.le_max_left m₀ P))))
  have hP_lt_gap : P < expGap (m + 1) := by
    have h1 : 2 ^ (m + 7) ≤ expGap (m + 1) := expGap_ge_two_pow (m + 1)
    have h2 : m + 7 < 2 ^ (m + 7) := Nat.lt_two_pow_self
    have h3 : P ≤ m := Nat.le_max_right m₀ P
    omega
  have hsp1 : IsSpike3 e11 (expStageStep (m + 1)) := e11_stage_is_spike3 m
  have hlo : expStageStep (m + 1) < expStageStep (m + 1) + P := by omega
  have hhi : expStageStep (m + 1) + P < expStageStep (m + 2) := by
    show expStageStep (m + 1) + P < expStageStep (m + 1) + expGap (m + 1); omega
  have hno : ¬ IsSpike3 e11 (expStageStep (m + 1) + P) :=
    e11_no_interior_spike3 (m + 1) hlo hhi
  have heq := hper (expStageStep (m + 1)) hmN
  unfold IsSpike3 at hsp1 hno
  have hdiff : spineLen (orb (expStageStep (m + 1)) e11) -
      spineLen (orb (expStageStep (m + 1) - 1) e11) = 3 := by omega
  rw [hdiff] at heq
  exact hno (by omega)

/-! ## Part 2: Universal Parametric Spine-Mod-`m` Avoidance (`W m`, ∀ `m ≥ 3`) -/

/-- Right-nested `S`-tower `iterS k S`. -/
def iterS : Nat → Term → Term
  | 0, x => x
  | k + 1, x => S ⬝ iterS k x

theorem iterS_pure : ∀ k : Nat, PureS (iterS k S)
  | 0 => .S
  | k + 1 => .app .S (iterS_pure k)

theorem leaves_iterS : ∀ k : Nat, leaves (iterS k S) = k + 1
  | 0 => rfl
  | k + 1 => by
    show 1 + leaves (iterS k S) = k + 2
    rw [leaves_iterS k]; omega

/-- Parametric `fold = 36` witness `Wm r := S ⬝ A ⬝ iterS (2 * r + 1) S ⬝ A` for modulus `m = r + 2`
(`r ≥ 1`, i.e., `m ≥ 3`). -/
def Wm (r : Nat) : Term := S ⬝ A ⬝ iterS (2 * r + 1) S ⬝ A

/-- Modulus-indexed witness `W m := Wm (m - 2)` for `m ≥ 3` (`leaves (W m) = 2 * m + 9`). -/
def W (m : Nat) : Term := Wm (m - 2)

theorem Wm_pure (r : Nat) : PureS (Wm r) :=
  .app (.app (.app .S A_pure) (iterS_pure (2 * r + 1))) A_pure

theorem W_pure (m : Nat) : PureS (W m) := Wm_pure (m - 2)

theorem Wm_leaves (r : Nat) : leaves (Wm r) = 2 * r + 13 := by
  show ((1 + 5) + leaves (iterS (2 * r + 1) S)) + 5 = 2 * r + 13
  rw [leaves_iterS]; omega

theorem W_leaves {m : Nat} (hm : 3 ≤ m) : leaves (W m) = 2 * m + 9 := by
  unfold W; rw [Wm_leaves]; omega

theorem fold_iterS_ge1 : ∀ k : Nat,
    fold (iterS (k + 1) S) = 1 ∨ fold (iterS (k + 1) S) = 2 ∨
    fold (iterS (k + 1) S) = 4 ∨ fold (iterS (k + 1) S) = 8 ∨
    fold (iterS (k + 1) S) = 17
  | 0 => .inl rfl
  | 1 => .inr (.inl rfl)
  | 2 => .inr (.inr (.inl rfl))
  | 3 => .inr (.inr (.inr (.inl rfl)))
  | k + 4 => by
    have ih := fold_iterS_ge1 (k + 3)
    change β 0 (fold (iterS (k + 4) S)) = 1 ∨ β 0 (fold (iterS (k + 4) S)) = 2 ∨
      β 0 (fold (iterS (k + 4) S)) = 4 ∨ β 0 (fold (iterS (k + 4) S)) = 8 ∨
      β 0 (fold (iterS (k + 4) S)) = 17
    rcases ih with h | h | h | h | h <;> rw [h] <;> decide

theorem Wm_fold (r : Nat) : fold (Wm r) = 36 := by
  have h := fold_iterS_ge1 (2 * r)
  show β (β (β 0 (fold A)) (fold (iterS (2 * r + 1) S))) (fold A) = 36
  have hA : fold A = 13 := rfl
  rw [hA]
  rcases h with h | h | h | h | h <;> rw [h] <;> decide

theorem W_fold (m : Nat) : fold (W m) = 36 := Wm_fold (m - 2)

/-- Fibonacci-application sequence built while unwinding `iterS k S`. -/
def fibT : Nat → Term → Term → Term
  | 0, x, _ => x
  | 1, _, y => y
  | j + 2, x, y => fibT j x y ⬝ fibT (j + 1) x y

/-- Even Fibonacci-application terms `fibT (2 * r) x y` equal `apps x [fibT 1, fibT 3, ..., fibT (2r - 1)]`. -/
def fibOddArgs : Nat → Term → Term → List Term
  | 0, _, _ => []
  | r + 1, x, y => fibOddArgs r x y ++ [fibT (2 * r + 1) x y]

theorem fibOddArgs_length (r : Nat) (x y : Term) : (fibOddArgs r x y).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [fibOddArgs, ih]

theorem fibT_even_apps (r : Nat) (x y : Term) :
    fibT (2 * r) x y = apps x (fibOddArgs r x y) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    show fibT (2 * r) x y ⬝ fibT (2 * r + 1) x y = apps x (fibOddArgs r x y ++ [fibT (2 * r + 1) x y])
    rw [apps_append, ← ih]; rfl

theorem fibT_shift (x y : Term) : ∀ j : Nat,
    fibT j y (x ⬝ y) = fibT (j + 1) x y ∧ fibT (j + 1) y (x ⬝ y) = fibT (j + 2) x y
  | 0 => ⟨rfl, rfl⟩
  | j + 1 =>
    let ih := fibT_shift x y j
    ⟨ih.2, by
      show fibT j y (x ⬝ y) ⬝ fibT (j + 1) y (x ⬝ y) = fibT (j + 1) x y ⬝ fibT (j + 2) x y
      rw [ih.1, ih.2]⟩

/-- Generic `k`-step `iterS` unwinding:
`apps (S ⬝ iterS k S ⬝ x ⬝ y) L` reduces in `k` steps to `apps (S ⬝ S ⬝ fibT k x y ⬝ fibT (k + 1) x y) L`,
keeping `spineLen = 3 + L.length` at every step `i ≤ k`. -/
theorem iterS_unwind : ∀ (k : Nat) (x y : Term) (L : List Term),
    orb k (apps (S ⬝ iterS k S ⬝ x ⬝ y) L) = apps (S ⬝ S ⬝ fibT k x y ⬝ fibT (k + 1) x y) L ∧
    ∀ i, i ≤ k → spineLen (orb i (apps (S ⬝ iterS k S ⬝ x ⬝ y) L)) = 3 + L.length
  | 0, x, y, L => by
    refine ⟨rfl, fun i hi => ?_⟩
    have hi0 : i = 0 := by omega
    rw [hi0]; show spineLen (apps (S ⬝ iterS 0 S ⬝ x ⬝ y) L) = 3 + L.length
    rw [spineLen_apps_add]; rfl
  | k + 1, x, y, L => by
    let t := apps (S ⬝ iterS (k + 1) S ⬝ x ⬝ y) L
    have h1 : orb 1 t = apps (S ⬝ iterS k S ⬝ y ⬝ (x ⬝ y)) L :=
      orb_S_apps (iterS (k + 1) S) x y L
    obtain ⟨hrest, hsp⟩ := iterS_unwind k y (x ⬝ y) L
    refine ⟨?_, ?_⟩
    · have horb : orb (k + 1) t = orb k (orb 1 t) := by rw [Nat.add_comm k 1, orb_add]
      rw [horb, h1, hrest, (fibT_shift x y k).1, (fibT_shift x y k).2]
    · intro i hi
      cases i with
      | zero => show spineLen t = 3 + L.length; rw [spineLen_apps_add]; rfl
      | succ i' =>
        have horb : orb (i' + 1) t = orb i' (orb 1 t) := by rw [Nat.add_comm i' 1, orb_add]
        rw [horb, h1]
        exact hsp i' (by omega)

/-- **Universal `T_r` Call-to-`V` Macro (`macroT`)**:
for every `r : Nat`, `U, V : Term`, `L : List Term`,
`apps (S ⬝ (iterS (2 * r + 1) S ⬝ A) ⬝ U ⬝ V) L` reduces in `2 * r + 3` head steps to
`apps V (R ++ L)` with `R.length = r + 2` (`= m`!), and every intermediate step `i < 2 * r + 3`
has `spineLen ∈ {3 + L.length, 4 + L.length}`! -/
theorem macroT (r : Nat) (U V : Term) (L : List Term) :
    let t := apps (S ⬝ (iterS (2 * r + 1) S ⬝ A) ⬝ U ⬝ V) L
    ∃ R : List Term, R.length = r + 2 ∧
      orb (2 * r + 3) t = apps V (R ++ L) ∧
      ∀ i, i < 2 * r + 3 →
        spineLen (orb i t) = 3 + L.length ∨ spineLen (orb i t) = 4 + L.length := by
  intro t
  have h1 : orb 1 t = apps (S ⬝ iterS (2 * r) S ⬝ A ⬝ V) ((U ⬝ V) :: L) :=
    orb_S_apps (iterS (2 * r + 1) S ⬝ A) U V L
  obtain ⟨hunw, hsp_unw⟩ := iterS_unwind (2 * r) A V ((U ⬝ V) :: L)
  have h2r1 : orb (2 * r + 1) t =
      apps (S ⬝ S ⬝ fibT (2 * r) A V ⬝ fibT (2 * r + 1) A V) ((U ⬝ V) :: L) := by
    have horb : orb (2 * r + 1) t = orb (2 * r) (orb 1 t) := by
      rw [Nat.add_comm (2 * r) 1, orb_add]
    rw [horb, h1]; exact hunw
  have h2r2 : orb (2 * r + 2) t =
      apps (S ⬝ fibT (2 * r + 1) A V ⬝ (fibT (2 * r) A V ⬝ fibT (2 * r + 1) A V) ⬝ (U ⬝ V)) L := by
    have horb : orb (2 * r + 2) t = orb 1 (orb (2 * r + 1) t) := orb_add (2 * r + 1) 1 t
    rw [horb, h2r1]
    exact orb_S_apps S (fibT (2 * r) A V) (fibT (2 * r + 1) A V) ((U ⬝ V) :: L)
  let R : List Term :=
    fibOddArgs r V (A ⬝ V) ++ [U ⬝ V, (fibT (2 * r) A V ⬝ fibT (2 * r + 1) A V) ⬝ (U ⬝ V)]
  have hRlen : R.length = r + 2 := by
    simp [R, fibOddArgs_length]
  have h2r3 : orb (2 * r + 3) t = apps V (R ++ L) := by
    have horb : orb (2 * r + 3) t = orb 1 (orb (2 * r + 2) t) := orb_add (2 * r + 2) 1 t
    rw [horb, h2r2, orb_S_apps]
    have hhead : fibT (2 * r + 1) A V = apps V (fibOddArgs r V (A ⬝ V)) :=
      ((fibT_shift A V (2 * r)).1.symm).trans (fibT_even_apps r V (A ⬝ V))
    simp only [R, apps_append, apps]
    rw [hhead]
  refine ⟨R, hRlen, h2r3, ?_⟩
  intro i hi
  cases i with
  | zero =>
    left; show spineLen t = 3 + L.length; rw [spineLen_apps_add]; rfl
  | succ i' =>
    rcases Nat.lt_or_ge i' (2 * r + 1) with hlt | hge
    · right
      have horb : orb (i' + 1) t = orb i' (orb 1 t) := by rw [Nat.add_comm i' 1, orb_add]
      rw [horb, h1]
      have hs := hsp_unw i' (by omega)
      simp only [List.length_cons] at hs
      omega
    · have hi_eq : i' + 1 = 2 * r + 2 := by omega
      left
      rw [hi_eq, h2r2, spineLen_apps_add]; rfl

/-- One `B`-peel step (`2 * r + 6` steps):
`apps (B (j + 1) ⬝ B (k + 1) ⬝ (iterS (2 * r + 1) S ⬝ A)) L` reduces in `2 * r + 6` steps to
`apps (B j ⬝ B (k + 1) ⬝ (iterS (2 * r + 1) S ⬝ A)) (R ++ L)` with `R.length = r + 2`,
keeping `spineLen ∈ {3 + L.length, 4 + L.length}` at every step `i < 2 * r + 6`. -/
theorem W_peel_one (r j k : Nat) (L : List Term) :
    let T := iterS (2 * r + 1) S
    let t := apps (B (j + 1) ⬝ B (k + 1) ⬝ (T ⬝ A)) L
    ∃ R : List Term, R.length = r + 2 ∧
      orb (2 * r + 6) t = apps (B j ⬝ B (k + 1) ⬝ (T ⬝ A)) (R ++ L) ∧
      ∀ i, i < 2 * r + 6 →
        spineLen (orb i t) = 3 + L.length ∨ spineLen (orb i t) = 4 + L.length := by
  intro T t
  have h1 : orb 1 t = apps (S ⬝ B (k + 1) ⬝ (B j ⬝ B (k + 1)) ⬝ (T ⬝ A)) L :=
    orb_S_apps S (B j) (B (k + 1)) ((T ⬝ A) :: L)
  have h2 : orb 2 t = apps (S ⬝ S ⬝ B k ⬝ (T ⬝ A) ⬝ (B j ⬝ B (k + 1) ⬝ (T ⬝ A))) L := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add 1 1, h1]
    exact orb_S_apps (B (k + 1)) (B j ⬝ B (k + 1)) (T ⬝ A) L
  have h3 : orb 3 t = apps (S ⬝ (T ⬝ A) ⬝ (B k ⬝ (T ⬝ A)) ⬝ (B j ⬝ B (k + 1) ⬝ (T ⬝ A))) L := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add 2 1, h2]
    exact orb_S_apps S (B k) (T ⬝ A) ((B j ⬝ B (k + 1) ⬝ (T ⬝ A)) :: L)
  obtain ⟨R, hRlen, hM, hspM⟩ := macroT r (B k ⬝ (T ⬝ A)) (B j ⬝ B (k + 1) ⬝ (T ⬝ A)) L
  refine ⟨R, hRlen, ?_, ?_⟩
  · rw [show 2 * r + 6 = 3 + (2 * r + 3) by omega, orb_add 3 (2 * r + 3), h3]; exact hM
  · intro i hi
    match i with
    | 0 => right; show spineLen t = 4 + L.length; rw [spineLen_apps_add]; rfl
    | 1 => left; rw [h1, spineLen_apps_add]; rfl
    | 2 => right; rw [h2, spineLen_apps_add]; rfl
    | i' + 3 =>
      rw [show i' + 3 = 3 + i' by omega, orb_add 3 i', h3]
      exact hspM i' (by omega)

theorem add_mod_of_dvd {a b m : Nat} (hb : b % m = 0) : (a + b) % m = a % m := by
  rw [Nat.add_mod, hb, Nat.add_zero, Nat.mod_mod]

theorem mul_add_mod_zero {m k b : Nat} (hb : b % m = 0) : (m * k + b) % m = 0 := by
  rw [Nat.mul_add_mod, hb]

/-- Multi-step `B`-peel (`(2 * r + 6) * j` steps):
peels all `j` layers of `B j`, landing at `apps (A ⬝ B (k + 1) ⬝ (T ⬝ A)) (R ++ L)` with
`R.length = (r + 2) * j`, keeping `spineLen % (r + 2) ∈ {3 % (r + 2), 4 % (r + 2)}` whenever
`L.length % (r + 2) = 0`. -/
theorem W_peel (r k : Nat) : ∀ (j : Nat) (L : List Term), L.length % (r + 2) = 0 →
    let T := iterS (2 * r + 1) S
    let t := apps (B j ⬝ B (k + 1) ⬝ (T ⬝ A)) L
    ∃ R : List Term, R.length = (r + 2) * j ∧
      orb ((2 * r + 6) * j) t = apps (A ⬝ B (k + 1) ⬝ (T ⬝ A)) (R ++ L) ∧
      ∀ i, i < (2 * r + 6) * j →
        spineLen (orb i t) % (r + 2) = 3 % (r + 2) ∨
        spineLen (orb i t) % (r + 2) = 4 % (r + 2)
  | 0, L, _ => ⟨[], by simp, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | j + 1, L, hLmod => by
    let T := iterS (2 * r + 1) S
    let t := apps (B (j + 1) ⬝ B (k + 1) ⬝ (T ⬝ A)) L
    obtain ⟨R₁, hR₁, h1, hsp1⟩ := W_peel_one r j k L
    have hL₁mod : (R₁ ++ L).length % (r + 2) = 0 := by
      simp only [List.length_append, hR₁]
      rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
      exact hLmod
    obtain ⟨R₂, hR₂, h2, hsp2⟩ := W_peel r k j (R₁ ++ L) hL₁mod
    refine ⟨R₂ ++ R₁, ?_, ?_, ?_⟩
    · simp only [List.length_append, hR₁, hR₂]; rw [Nat.mul_succ]
    · have hmul : (2 * r + 6) * (j + 1) = (2 * r + 6) + (2 * r + 6) * j := by
        rw [Nat.mul_succ, Nat.add_comm]
      rw [hmul, orb_add (2 * r + 6) ((2 * r + 6) * j), h1, h2, List.append_assoc]
    · intro i hi
      rcases Nat.lt_or_ge i (2 * r + 6) with hlt | hge
      · rcases hsp1 i hlt with hs | hs <;> rw [hs]
        · left; exact add_mod_of_dvd hLmod
        · right; exact add_mod_of_dvd hLmod
      · have heq : orb i t = orb (i - (2 * r + 6)) (orb (2 * r + 6) t) := by
          rw [← orb_add]; congr 1; omega
        rw [heq, h1]
        have hlt2 : i - (2 * r + 6) < (2 * r + 6) * j := by
          rw [Nat.mul_succ] at hi; omega
        exact hsp2 (i - (2 * r + 6)) hlt2

/-- Stage `j` step count for `Wm r`: `(2 * r + 7) + (2 * r + 6) * j`. -/
def wStageGap (r j : Nat) : Nat := (2 * r + 7) + (2 * r + 6) * j

/-- Cumulative step index of stage `j` of `Wm r` (`1, ...`). -/
def wStageStep (r : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => wStageStep r j + wStageGap r j

/-- **Exact Stage Transition of `Wm r`**:
`apps (A ⬝ B j ⬝ (T ⬝ A)) L` transitions to `apps (A ⬝ B (j + 1) ⬝ (T ⬝ A)) (R ++ L)` in
`wStageGap r j` steps with `R.length = (r + 2) * (j + 1)`, keeping
`spineLen % (r + 2) ∈ {3 % (r + 2), 4 % (r + 2)}` at every step! -/
theorem W_stage_step (r j : Nat) (L : List Term) (hLmod : L.length % (r + 2) = 0) :
    let T := iterS (2 * r + 1) S
    let t := apps (A ⬝ B j ⬝ (T ⬝ A)) L
    ∃ R : List Term, R.length = (r + 2) * (j + 1) ∧
      orb (wStageGap r j) t = apps (A ⬝ B (j + 1) ⬝ (T ⬝ A)) (R ++ L) ∧
      ∀ i, i < wStageGap r j →
        spineLen (orb i t) % (r + 2) = 3 % (r + 2) ∨
        spineLen (orb i t) % (r + 2) = 4 % (r + 2) := by
  intro T t
  have h1 : orb 1 t = apps (S ⬝ S ⬝ B j ⬝ B (j + 1) ⬝ (T ⬝ A)) L :=
    orb_S_apps (S ⬝ S) (S ⬝ S) (B j) ((T ⬝ A) :: L)
  have h2 : orb 2 t = apps (S ⬝ B (j + 1) ⬝ (B j ⬝ B (j + 1)) ⬝ (T ⬝ A)) L := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add 1 1, h1]
    exact orb_S_apps S (B j) (B (j + 1)) ((T ⬝ A) :: L)
  have h3 : orb 3 t = apps (S ⬝ S ⬝ B j ⬝ (T ⬝ A) ⬝ (B j ⬝ B (j + 1) ⬝ (T ⬝ A))) L := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add 2 1, h2]
    exact orb_S_apps (B (j + 1)) (B j ⬝ B (j + 1)) (T ⬝ A) L
  have h4 : orb 4 t = apps (S ⬝ (T ⬝ A) ⬝ (B j ⬝ (T ⬝ A)) ⬝ (B j ⬝ B (j + 1) ⬝ (T ⬝ A))) L := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add 3 1, h3]
    exact orb_S_apps S (B j) (T ⬝ A) ((B j ⬝ B (j + 1) ⬝ (T ⬝ A)) :: L)
  obtain ⟨R₁, hR₁, hM, hspM⟩ := macroT r (B j ⬝ (T ⬝ A)) (B j ⬝ B (j + 1) ⬝ (T ⬝ A)) L
  have h2r7 : orb (2 * r + 7) t = apps (B j ⬝ B (j + 1) ⬝ (T ⬝ A)) (R₁ ++ L) := by
    rw [show 2 * r + 7 = 4 + (2 * r + 3) by omega, orb_add 4 (2 * r + 3), h4]; exact hM
  have hL₁mod : (R₁ ++ L).length % (r + 2) = 0 := by
    simp only [List.length_append, hR₁]
    rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, hLmod]
  obtain ⟨R₂, hR₂, hP, hspP⟩ := W_peel r j j (R₁ ++ L) hL₁mod
  refine ⟨R₂ ++ R₁, ?_, ?_, ?_⟩
  · simp only [List.length_append, hR₁, hR₂]; rw [Nat.mul_succ]
  · show orb ((2 * r + 7) + (2 * r + 6) * j) t = _
    rw [orb_add (2 * r + 7) ((2 * r + 6) * j), h2r7, hP, List.append_assoc]
  · intro i hi
    rcases Nat.lt_or_ge i (2 * r + 7) with hlt | hge
    · match i with
      | 0 => right; show spineLen t % (r + 2) = 4 % (r + 2); rw [spineLen_apps_add]; exact add_mod_of_dvd hLmod
      | 1 => right; rw [h1, spineLen_apps_add]; exact add_mod_of_dvd hLmod
      | 2 => left; rw [h2, spineLen_apps_add]; exact add_mod_of_dvd hLmod
      | 3 => right; rw [h3, spineLen_apps_add]; exact add_mod_of_dvd hLmod
      | i' + 4 =>
        rw [show i' + 4 = 4 + i' by omega, orb_add 4 i', h4]
        rcases hspM i' (by omega) with hs | hs <;> rw [hs]
        · left; exact add_mod_of_dvd hLmod
        · right; exact add_mod_of_dvd hLmod
    · have heq : orb i t = orb (i - (2 * r + 7)) (orb (2 * r + 7) t) := by
        rw [← orb_add]; congr 1; omega
      rw [heq, h2r7]
      exact hspP (i - (2 * r + 7)) (by unfold wStageGap at hi; omega)

theorem Wm_orb_stage (r : Nat) : ∀ j : Nat,
    ∃ L : List Term, L.length % (r + 2) = 0 ∧
      orb (wStageStep r j) (Wm r) = apps (A ⬝ B j ⬝ (iterS (2 * r + 1) S ⬝ A)) L
  | 0 => ⟨[], by simp, orb_S_apps A (iterS (2 * r + 1) S) A []⟩
  | j + 1 => by
    obtain ⟨L, hLmod, hL⟩ := Wm_orb_stage r j
    obtain ⟨R, hRlen, hst, _⟩ := W_stage_step r j L hLmod
    refine ⟨R ++ L, ?_, ?_⟩
    · simp only [List.length_append, hRlen]
      exact mul_add_mod_zero hLmod
    · show orb (wStageStep r j + wStageGap r j) (Wm r) = _
      rw [orb_add (wStageStep r j) (wStageGap r j), hL]
      exact hst

theorem wStageStep_unbounded (r : Nat) : ∀ N : Nat, ∃ j, N < wStageStep r j := by
  intro N
  induction N with
  | zero => exact ⟨0, Nat.zero_lt_one⟩
  | succ N ih =>
    obtain ⟨j, hj⟩ := ih
    refine ⟨j + 1, ?_⟩
    show N + 1 < wStageStep r j + ((2 * r + 7) + (2 * r + 6) * j)
    omega

/-- **Universal 2-Residue Theorem for `Wm r`**: for EVERY `r : Nat` (`m = r + 2 ≥ 2`, nontrivial
for `r ≥ 1` i.e. `m ≥ 3`) and EVERY `n : Nat`,
`spineLen (orb n (Wm r)) % (r + 2) = 3 % (r + 2) ∨ spineLen (orb n (Wm r)) % (r + 2) = 4 % (r + 2)`. -/
theorem Wm_only_two_residues (r n : Nat) :
    spineLen (orb n (Wm r)) % (r + 2) = 3 % (r + 2) ∨
    spineLen (orb n (Wm r)) % (r + 2) = 4 % (r + 2) := by
  cases n with
  | zero => left; rfl
  | succ n' =>
    suffices h : ∀ j : Nat, n' + 1 < wStageStep r j →
        spineLen (orb (n' + 1) (Wm r)) % (r + 2) = 3 % (r + 2) ∨
        spineLen (orb (n' + 1) (Wm r)) % (r + 2) = 4 % (r + 2) by
      obtain ⟨j, hj⟩ := wStageStep_unbounded r (n' + 1)
      exact h j hj
    intro j
    induction j with
    | zero =>
      intro hlt
      exfalso
      have h1 : wStageStep r 0 = 1 := rfl
      omega
    | succ j ih =>
      intro hlt
      rcases Nat.lt_or_ge (n' + 1) (wStageStep r j) with hlt' | hge
      · exact ih hlt'
      · obtain ⟨L, hLmod, hL⟩ := Wm_orb_stage r j
        obtain ⟨_, _, _, hsp⟩ := W_stage_step r j L hLmod
        have heq : orb (n' + 1) (Wm r) = orb (n' + 1 - wStageStep r j) (orb (wStageStep r j) (Wm r)) := by
          rw [← orb_add]; congr 1; omega
        rw [heq, hL]
        exact hsp (n' + 1 - wStageStep r j) (by show n' + 1 - wStageStep r j < wStageGap r j; unfold wStageStep at hlt; omega)

/-- **Universal Mod-`m` 2-Residue Theorem (`W_only_two_residues_mod_m`)**:
for EVERY `m ≥ 3` and EVERY `n : Nat`,
`spineLen (orb n (W m)) % m = 3 % m ∨ spineLen (orb n (W m)) % m = 4 % m` — visiting only **2 out
of `m` residues** forever (avoiding `m - 2` residues, the exact theoretical minimum). -/
theorem W_only_two_residues_mod_m {m : Nat} (hm : 3 ≤ m) (n : Nat) :
    spineLen (orb n (W m)) % m = 3 % m ∨ spineLen (orb n (W m)) % m = 4 % m := by
  have heq : m - 2 + 2 = m := by omega
  have h := Wm_only_two_residues (m - 2) n
  rw [heq] at h
  exact h

/-- **Universal Residue-Avoidance Corollary (`all_mod_m_avoids_m_minus_2`)**:
for EVERY `m ≥ 3`, `W m` is a closed pure-`S` `fold = 36` term of size `2 * m + 9` avoiding EVERY
residue `r < m` with `r ≠ 3 % m` and `r ≠ 4 % m` forever. -/
theorem all_mod_m_avoids_m_minus_2 {m : Nat} (hm : 3 ≤ m) :
    PureS (W m) ∧ fold (W m) = 36 ∧ leaves (W m) = 2 * m + 9 ∧
      ∀ r : Nat, r ≠ 3 % m → r ≠ 4 % m → ∀ n : Nat, spineLen (orb n (W m)) % m ≠ r := by
  refine ⟨W_pure m, W_fold m, W_leaves hm, fun r hr3 hr4 n hn => ?_⟩
  rcases W_only_two_residues_mod_m hm n with h3 | h4
  · exact hr3 (hn.symm.trans h3)
  · exact hr4 (hn.symm.trans h4)

/-- General `m`-state cyclic left-only tree automaton `spineModAut m hm` (`eval t = spineLen t % m`). -/
def spineModAut (m : Nat) (hm : 0 < m) : TreeAut (Fin m) where
  N := m
  qS := ⟨0, hm⟩
  qK := ⟨0, hm⟩
  qI := ⟨0, hm⟩
  app := fun x _ => ⟨(x.val + 1) % m, Nat.mod_lt _ hm⟩
  out := id

theorem spineModAut_left_only (m : Nat) (hm : 0 < m) (x y₁ y₂ : Fin m) :
    (spineModAut m hm).app x y₁ = (spineModAut m hm).app x y₂ := rfl

theorem spineModAut_eval (m : Nat) (hm : 0 < m) :
    ∀ {t : Term}, PureS t → ((spineModAut m hm).eval t).val = spineLen t % m
  | _, .S => by
    show 0 = 0 % m; simp
  | _, .app hf _ => by
    have ih := spineModAut_eval m hm hf
    show (((spineModAut m hm).eval _).val + 1) % m = (spineLen _ + 1) % m
    rw [ih, Nat.mod_add_mod]

theorem spineModAut_actL_val (m : Nat) (hm : 0 < m) :
    ∀ (L : List Term) (q : Fin (spineModAut m hm).N),
      (actL (spineModAut m hm) L q).val = (q.val + L.length) % m
  | [], q => by
    simp only [actL, List.foldl_nil, List.length_nil, Nat.add_zero]
    exact (Nat.mod_eq_of_lt q.isLt).symm
  | w :: L, q => by
    have ih := spineModAut_actL_val m hm L ((spineModAut m hm).app q ((spineModAut m hm).eval w))
    change (actL (spineModAut m hm) L ((spineModAut m hm).app q ((spineModAut m hm).eval w))).val =
      (q.val + (w :: L).length) % m
    rw [ih, List.length_cons]
    show ((q.val + 1) % m + L.length) % m = (q.val + (L.length + 1)) % m
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 L.length]

/-- `spineModAut m` never collapses on any frozen argument list `L` whenever `m ≥ 2`. -/
theorem spineModAut_not_outConst {m : Nat} (hm : 2 ≤ m) (L : List Term) :
    ¬ OutConst (spineModAut m (by omega)) L := by
  intro hconst
  let h0 : Fin (spineModAut m (by omega)).N := ⟨0, show 0 < m by omega⟩
  let h1 : Fin (spineModAut m (by omega)).N := ⟨1, show 1 < m by omega⟩
  have h01 := hconst h0 h1
  have heq : (actL (spineModAut m (by omega)) L h0).val =
      (actL (spineModAut m (by omega)) L h1).val :=
    congrArg Fin.val h01
  rw [spineModAut_actL_val, spineModAut_actL_val] at heq
  simp only [h0, h1, Nat.zero_add] at heq
  have hmod : (L.length % m + 1) % m = (1 + L.length) % m := by
    rw [Nat.mod_add_mod, Nat.add_comm]
  rw [← heq] at hmod
  have hlt : L.length % m < m := Nat.mod_lt _ (by omega)
  rcases Nat.lt_or_ge (L.length % m + 1) m with hlt1 | hge1
  · rw [Nat.mod_eq_of_lt hlt1] at hmod; omega
  · have heqm : L.length % m + 1 = m := by omega
    rw [heqm, Nat.mod_self] at hmod; omega

/-- Pad a term `t` with `k` frozen `S` arguments (`apps t (List.replicate k S)`). -/
def padS (k : Nat) (t : Term) : Term := apps t (List.replicate k S)

theorem padS_pure (k : Nat) {t : Term} (ht : PureS t) : PureS (padS k t) := by
  unfold padS
  induction k generalizing t with
  | zero => exact ht
  | succ k ih => exact ih (.app ht .S)

theorem padS_fold_bot (k : Nat) {t : Term} (hbot : fold t = 36) : fold (padS k t) = 36 := by
  unfold padS
  induction k generalizing t with
  | zero => exact hbot
  | succ k ih =>
    apply ih
    show β (fold t) 0 = 36; rw [hbot]; rfl

theorem orb_padS (k : Nat) {t : Term} (ht : PureS t) (hbot : fold t = 36) (n : Nat) :
    orb n (padS k t) = padS k (orb n t) := by
  unfold padS
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have htS : PureS (t ⬝ S) := .app ht .S
    have hbotS : fold (t ⬝ S) = 36 := by show β (fold t) 0 = 36; rw [hbot]; rfl
    rw [List.replicate_succ, apps, ih htS hbotS, orb_app_frozen ht hbot S .S n]
    rfl

theorem spineLen_padS (k : Nat) (t : Term) : spineLen (padS k t) = spineLen t + k := by
  unfold padS; rw [spineLen_apps_add, List.length_replicate]

/-- **Complete `m ≥ 3` Non-Collapsing Eternal Witness Theorem (`spineModAut_has_non_collapsing_eternal_all`)**:
for EVERY `m ≥ 3` and EVERY target `r : Fin m`, the `m`-state cyclic left-only tree automaton
`spineModAut m` admits a closed pure-`S` `fold = 36` term `t` that is eternal (`∀ n, obs (orb n t) ≠ r`)
and never collapses (`¬ OutConst (spineModAut m _) L` for every `L`). -/
theorem spineModAut_has_non_collapsing_eternal_all {m : Nat} (hm : 3 ≤ m) (r : Fin m) :
    ∃ t : Term, PureS t ∧ fold t = 36 ∧
      (∀ n : Nat, (spineModAut m (by omega)).obs (orb n t) ≠ r) ∧
      (∀ L : List Term, ¬ OutConst (spineModAut m (by omega)) L) := by
  let k := (r.val + m - 2) % m
  refine ⟨padS k (W m), padS_pure k (W_pure m), padS_fold_bot k (W_fold m), ?_,
    fun L => spineModAut_not_outConst (by omega) L⟩
  intro n hobs
  have hval : ((spineModAut m (by omega)).eval (orb n (padS k (W m)))).val = r.val :=
    congrArg Fin.val hobs
  rw [spineModAut_eval m (by omega) (orb_pure (padS_pure k (W_pure m)) n),
    orb_padS k (W_pure m) (W_fold m) n, spineLen_padS] at hval
  have h2 := W_only_two_residues_mod_m hm n
  have hrlt : r.val < m := r.isLt
  have hmod_eq : (spineLen (orb n (W m)) + k) % m =
      (spineLen (orb n (W m)) % m + k) % m := Nat.mod_add_mod _ _ _ |>.symm
  rw [hmod_eq] at hval
  rcases h2 with h3 | h4
  · rw [h3] at hval
    have h1 : (3 % m + k) % m = (r.val + 1) % m := by
      simp only [k]
      rw [Nat.mod_add_mod, Nat.add_mod_mod]
      have heq : 3 + (r.val + m - 2) = (r.val + 1) + m := by omega
      rw [heq, Nat.add_mod_right]
    rw [h1] at hval
    rcases Nat.lt_or_ge (r.val + 1) m with hlt1 | hge1
    · rw [Nat.mod_eq_of_lt hlt1] at hval; omega
    · have heqm : r.val + 1 = m := by omega
      rw [heqm, Nat.mod_self] at hval; omega
  · rw [h4] at hval
    have h1 : (4 % m + k) % m = (r.val + 2) % m := by
      simp only [k]
      rw [Nat.mod_add_mod, Nat.add_mod_mod]
      have heq : 4 + (r.val + m - 2) = (r.val + 2) + m := by omega
      rw [heq, Nat.add_mod_right]
    rw [h1] at hval
    rcases Nat.lt_or_ge (r.val + 2) m with hlt2 | hge2
    · rw [Nat.mod_eq_of_lt hlt2] at hval; omega
    · have hsub : r.val + 2 = m + (r.val + 2 - m) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval
      omega

end SDynamicsGrowth
