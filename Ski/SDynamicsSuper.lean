import Ski.WordProblemBot
open Term

/-!
# Pure-`S` Dynamics: 10-Leaf Exponential-Gap Witness `e10` (`Δ_m = 120 · 2^m - 12`, Beating `e11`)

This module improves the minimal-size record for exponential active-head doubling in closed pure `S`
from 11 leaves (`SDynamicsGrowth.e11`, `Δ_m = 96 · 2^m - 4`) down to **10 leaves**:

* **`e10 := S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) ⬝ S`** (`leaves e10 = 10`, `fold e10 = 36`,
  `¬ HasHnf e10`).
* **Exact 5-phase exponential stage recurrence (`e10_stage_step`, `e10_stage_orb`)**:
  starting from step `55`, `e10` enters the self-similar doubling family
  `aE10 (m + 1) = S ⬝ (S ⬝ aE10 m ⬝ (aE10 m ⬝ (S ⬝ aE10 m)))` and completes stage `m → m + 1` in
  exact `120 * 2^m - 12` head steps (`108, 228, 468, 948, 1908, ...`), with `DeltaLe2` on the first
  `120 * 2^m - 13` steps and a unique `Δ = +3` spine-length spike on the final step.
* **Complete full-run `Δ = +3` spike characterization (`e10_isSpike3_iff`)**:
  for every `n : Nat`, `isSpike3 e10 n ↔ ∃ m, n = e10SpikeTime m` (where `e10SpikeTime 0 = 54` and
  `e10SpikeTime (m + 1) = e10SpikeTime m + (120 * 2^m - 12)`), yielding exact exponential gaps
  `e10_gap_formula`, `e10_not_eventually_periodic`, and `e10_not_conv_e11` (proving `e10` is
  `=_β`-distinct from `e11`).
-/

namespace SDynamicsSuper
open HnfS HeadRec Conv FireSemidec FireDecidable FireUnbounded FireTwoStateComplete
open SDynamics SDynamicsMin SDynamicsGrowth SDynamicsSharp ClassicOpen ClassicOpen2

/-! ## Section 1: The 10-Leaf Exponential-Doubling Term `e10` -/

/-- The 10-leaf exponential-doubling closed pure-`S` term
`e10 = S S S (S (S (S (S S S)))) S`. -/
def e10 : Term := S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) ⬝ S

theorem e10_pure : PureS e10 :=
  .app (.app (.app (.app .S .S) .S)
    (.app .S (.app .S (.app .S (.app (.app .S .S) .S))))) .S

theorem e10_leaves : leaves e10 = 10 := rfl

theorem e10_fold : fold e10 = 36 := by decide +kernel

theorem e10_no_hnf : ¬ HasHnf e10 :=
  (Conv.stable_iff e10_pure).mp e10_fold

/-- Recursive doubling spine-head family `aE10 m` (`aE10 (m + 1) = S (S (aE10 m) (bE10 m))`). -/
def aE10 : Nat → Term
  | 0 => S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) ⬝ S)
  | m + 1 => S ⬝ (S ⬝ aE10 m ⬝ (aE10 m ⬝ (S ⬝ aE10 m)))

/-- Companion term `bE10 m = aE10 m ⬝ (S ⬝ aE10 m)`. -/
def bE10 (m : Nat) : Term := aE10 m ⬝ (S ⬝ aE10 m)

/-- Universal first argument emitted by `aE10 m`: `Y (S Y) (S Y (Y (S Y)))`. -/
def p10 (Y : Term) : Term := Y ⬝ (S ⬝ Y) ⬝ (S ⬝ Y ⬝ (Y ⬝ (S ⬝ Y)))

/-- Universal second argument emitted by `aE10 m`: `Y (S Y) (p10 Y)`. -/
def q10 (Y : Term) : Term := Y ⬝ (S ⬝ Y) ⬝ p10 Y

/-- Universal third argument emitted by `aE10 m`: `S (S Y (Y (S Y))) (p10 Y)`. -/
def r10 (Y : Term) : Term := S ⬝ (S ⬝ Y ⬝ (Y ⬝ (S ⬝ Y))) ⬝ p10 Y

theorem spineLen_aE10 : ∀ m : Nat, spineLen (aE10 m) = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem spineLen_bE10 (m : Nat) : spineLen (bE10 m) = 2 := by
  show spineLen (aE10 m) + 1 = 2
  rw [spineLen_aE10]

theorem spineLen_p10 (Y : Term) : spineLen (p10 Y) = spineLen Y + 2 := rfl

theorem spineLen_q10 (Y : Term) : spineLen (q10 Y) = spineLen Y + 2 := rfl

/-- Exact step count of `aE10 m ⬝ X ⬝ Y`: `10 * 2^m - 2` (`8, 18, 38, 78, ...`). -/
def aSteps10 (m : Nat) : Nat := 10 * 2 ^ m - 2

/-- Exact step count of `S ⬝ aE10 m ⬝ bE10 m ⬝ X`: `20 * 2^m - 3` (`17, 37, 77, ...`). -/
def uSteps10 (m : Nat) : Nat := 20 * 2 ^ m - 3

/-- Exact stage-`m` gap of `e10`: `120 * 2^m - 12` (`108, 228, 468, 948, ...`). -/
def e10Gap (m : Nat) : Nat := 120 * 2 ^ m - 12

/-- Exact step index of the `m`-th `Δ = +3` spike of `e10` (`54, 162, 390, 858, ...`). -/
def e10SpikeTime : Nat → Nat
  | 0 => 54
  | m + 1 => e10SpikeTime m + e10Gap m

/-- Exact step index of entry into stage `m` (`55, 163, 391, 859, ...`). -/
def e10StageTime (m : Nat) : Nat := e10SpikeTime m + 1

/-! ## Section 2: Exact `aE10` and `uE10` Unwinding Lemmas -/

/-- Base case `m = 0`: `apps (aE10 0 ⬝ X ⬝ Y) L` reaches
`apps Y (p10 Y :: q10 Y :: r10 Y :: (X ⬝ Y) :: L)` in **8** head steps, with `DeltaLe2` on the
first `7` steps, and on the 8th step `spineLen (orb 8 t) = spineLen (orb 7 t) + spineLen Y - 1`. -/
theorem e10_a0_step (X Y : Term) (L : List Term) :
    let t := apps (aE10 0 ⬝ X ⬝ Y) L
    orb 8 t = apps Y (p10 Y :: q10 Y :: r10 Y :: (X ⬝ Y) :: L) ∧
    DeltaLe2 t 7 ∧
    spineLen (orb 7 t) = 5 + L.length ∧
    spineLen (orb 8 t) = spineLen Y + 4 + L.length := by
  intro t
  let g3 : Term := S ⬝ S ⬝ S
  let g4 : Term := S ⬝ g3
  let g5 : Term := S ⬝ g4
  let g6 : Term := S ⬝ g5
  have h1 : orb 1 t = apps (S ⬝ g6 ⬝ S ⬝ Y ⬝ (X ⬝ Y)) L :=
    orb_S_apps (S ⬝ g6 ⬝ S) X Y L
  have d0 : spineLen (orb 1 t) ≤ spineLen t + 2 := by
    rw [h1, spineLen_apps_add, spineLen_apps_add]
    show (4 : Nat) + L.length ≤ (3 : Nat) + L.length + 2; omega
  have h2 : orb 1 (orb 1 t) = apps (g6 ⬝ Y ⬝ (S ⬝ Y) ⬝ (X ⬝ Y)) L := by
    rw [h1]; exact orb_S_apps g6 S Y ((X ⬝ Y) :: L)
  have d1 : spineLen (orb 1 (orb 1 t)) ≤ spineLen (orb 1 t) + 2 := by
    rw [h2, h1, spineLen_apps_add, spineLen_apps_add]
    show (4 : Nat) + L.length ≤ (4 : Nat) + L.length + 2; omega
  have h3 : orb 1 (orb 1 (orb 1 t)) = apps (g5 ⬝ (S ⬝ Y) ⬝ (Y ⬝ (S ⬝ Y)) ⬝ (X ⬝ Y)) L := by
    rw [h2]; exact orb_S_apps g5 Y (S ⬝ Y) ((X ⬝ Y) :: L)
  have d2 : spineLen (orb 1 (orb 1 (orb 1 t))) ≤ spineLen (orb 1 (orb 1 t)) + 2 := by
    rw [h3, h2, spineLen_apps_add, spineLen_apps_add]
    show (4 : Nat) + L.length ≤ (4 : Nat) + L.length + 2; omega
  have h4 : orb 1 (orb 1 (orb 1 (orb 1 t))) =
      apps (g4 ⬝ (Y ⬝ (S ⬝ Y)) ⬝ (S ⬝ Y ⬝ (Y ⬝ (S ⬝ Y))) ⬝ (X ⬝ Y)) L := by
    rw [h3]; exact orb_S_apps g4 (S ⬝ Y) (Y ⬝ (S ⬝ Y)) ((X ⬝ Y) :: L)
  have d3 : spineLen (orb 1 (orb 1 (orb 1 (orb 1 t)))) ≤
      spineLen (orb 1 (orb 1 (orb 1 t))) + 2 := by
    rw [h4, h3, spineLen_apps_add, spineLen_apps_add]
    show (4 : Nat) + L.length ≤ (4 : Nat) + L.length + 2; omega
  have h5 : orb 1 (orb 1 (orb 1 (orb 1 (orb 1 t)))) =
      apps (g3 ⬝ (S ⬝ Y ⬝ (Y ⬝ (S ⬝ Y))) ⬝ p10 Y ⬝ (X ⬝ Y)) L := by
    rw [h4]; exact orb_S_apps g3 (Y ⬝ (S ⬝ Y)) (S ⬝ Y ⬝ (Y ⬝ (S ⬝ Y))) ((X ⬝ Y) :: L)
  have d4 : spineLen (orb 1 (orb 1 (orb 1 (orb 1 (orb 1 t))))) ≤
      spineLen (orb 1 (orb 1 (orb 1 (orb 1 t)))) + 2 := by
    rw [h5, h4, spineLen_apps_add, spineLen_apps_add]
    show (5 : Nat) + L.length ≤ (4 : Nat) + L.length + 2; omega
  have h6 : orb 1 (orb 1 (orb 1 (orb 1 (orb 1 (orb 1 t))))) =
      apps (S ⬝ (S ⬝ Y ⬝ (Y ⬝ (S ⬝ Y))) ⬝ (S ⬝ (S ⬝ Y ⬝ (Y ⬝ (S ⬝ Y)))) ⬝ p10 Y ⬝ (X ⬝ Y)) L := by
    rw [h5]; exact orb_S_apps S S (S ⬝ Y ⬝ (Y ⬝ (S ⬝ Y))) (p10 Y :: (X ⬝ Y) :: L)
  have d5 : spineLen (orb 1 (orb 1 (orb 1 (orb 1 (orb 1 (orb 1 t)))))) ≤
      spineLen (orb 1 (orb 1 (orb 1 (orb 1 (orb 1 t))))) + 2 := by
    rw [h6, h5, spineLen_apps_add, spineLen_apps_add]
    show (4 : Nat) + L.length ≤ (5 : Nat) + L.length + 2; omega
  have h7 : orb 1 (orb 1 (orb 1 (orb 1 (orb 1 (orb 1 (orb 1 t)))))) =
      apps (S ⬝ Y ⬝ (Y ⬝ (S ⬝ Y)) ⬝ p10 Y ⬝ r10 Y ⬝ (X ⬝ Y)) L := by
    rw [h6]; exact orb_S_apps (S ⬝ Y ⬝ (Y ⬝ (S ⬝ Y))) (S ⬝ (S ⬝ Y ⬝ (Y ⬝ (S ⬝ Y)))) (p10 Y) ((X ⬝ Y) :: L)
  have d6 : spineLen (orb 1 (orb 1 (orb 1 (orb 1 (orb 1 (orb 1 (orb 1 t))))))) ≤
      spineLen (orb 1 (orb 1 (orb 1 (orb 1 (orb 1 (orb 1 t)))))) + 2 := by
    rw [h7, h6, spineLen_apps_add, spineLen_apps_add]
    show (5 : Nat) + L.length ≤ (4 : Nat) + L.length + 2; omega
  have h8 : orb 1 (orb 1 (orb 1 (orb 1 (orb 1 (orb 1 (orb 1 (orb 1 t))))))) =
      apps Y (p10 Y :: q10 Y :: r10 Y :: (X ⬝ Y) :: L) := by
    rw [h7]; exact orb_S_apps Y (Y ⬝ (S ⬝ Y)) (p10 Y) (r10 Y :: (X ⬝ Y) :: L)
  have horb7 : orb 7 t = orb 1 (orb 1 (orb 1 (orb 1 (orb 1 (orb 1 (orb 1 t)))))) := by
    rw [show (7 : Nat) = 6 + 1 from rfl, orb_add,
        show (6 : Nat) = 5 + 1 from rfl, orb_add,
        show (5 : Nat) = 4 + 1 from rfl, orb_add,
        show (4 : Nat) = 3 + 1 from rfl, orb_add,
        show (3 : Nat) = 2 + 1 from rfl, orb_add,
        show (2 : Nat) = 1 + 1 from rfl, orb_add]
  have horb8 : orb 8 t = orb 1 (orb 7 t) := by rw [show (8 : Nat) = 7 + 1 from rfl, orb_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [horb8, horb7]; exact h8
  · exact deltaLe2_step d0 (deltaLe2_step d1 (deltaLe2_step d2 (deltaLe2_step d3
      (deltaLe2_step d4 (deltaLe2_step d5 (deltaLe2_step d6 (deltaLe2_zero _)))))))
  · rw [horb7, h7, spineLen_apps_add]; rfl
  · rw [horb8, horb7, h8, spineLen_apps_add]; simp only [List.length_cons]; omega

/-- Recursive unwinding of `aE10 m ⬝ X ⬝ Y`: reaches
`apps Y (p10 Y :: q10 Y :: r10 Y :: (R ++ L))` in exact `aSteps10 m = 10 * 2^m - 2` steps, with
`DeltaLe2` on the first `aSteps10 m - 1` steps, and on the final step
`spineLen (orb (aSteps10 m) t) = spineLen (orb (aSteps10 m - 1) t) + spineLen Y - 1`. -/
theorem e10_a_step : ∀ (m : Nat) (X Y : Term) (L : List Term),
    let t := apps (aE10 m ⬝ X ⬝ Y) L
    ∃ R : List Term,
      orb (aSteps10 m) t = apps Y (p10 Y :: q10 Y :: r10 Y :: (R ++ L)) ∧
      DeltaLe2 t (aSteps10 m - 1) ∧
      spineLen (orb (aSteps10 m) t) + 1 = spineLen (orb (aSteps10 m - 1) t) + spineLen Y := by
  intro m
  induction m with
  | zero =>
    intro X Y L
    obtain ⟨h8, hd7, hsl7, hsl8⟩ := e10_a0_step X Y L
    refine ⟨[X ⬝ Y], h8, hd7, ?_⟩
    show spineLen (orb 8 _) + 1 = spineLen (orb 7 _) + spineLen Y
    rw [hsl7, hsl8]; omega
  | succ m ih =>
    intro X Y L
    let t := apps (aE10 (m + 1) ⬝ X ⬝ Y) L
    have h1 : orb 1 t = apps (S ⬝ aE10 m ⬝ bE10 m ⬝ Y ⬝ (X ⬝ Y)) L :=
      orb_S_apps (S ⬝ aE10 m ⬝ bE10 m) X Y L
    have d0 : spineLen (orb 1 t) ≤ spineLen t + 2 := by
      rw [h1, spineLen_apps_add, spineLen_apps_add]
      show (4 : Nat) + L.length ≤ (3 : Nat) + L.length + 2; omega
    have h2 : orb 1 (orb 1 t) = apps (aE10 m ⬝ Y ⬝ (bE10 m ⬝ Y)) ((X ⬝ Y) :: L) := by
      rw [h1]; exact orb_S_apps (aE10 m) (bE10 m) Y ((X ⬝ Y) :: L)
    have d1 : spineLen (orb 1 (orb 1 t)) ≤ spineLen (orb 1 t) + 2 := by
      rw [h2, h1, spineLen_apps_add, spineLen_apps_add]
      simp only [List.length_cons]
      have hsp2 : spineLen (aE10 m ⬝ Y ⬝ (bE10 m ⬝ Y)) = spineLen (aE10 m) + 2 := rfl
      have hsp1 : spineLen (S ⬝ aE10 m ⬝ bE10 m ⬝ Y ⬝ (X ⬝ Y)) = 4 := rfl
      rw [hsp2, spineLen_aE10, hsp1]; omega
    obtain ⟨R₁, hA, hdA_pre, hA_last⟩ := ih Y (bE10 m ⬝ Y) ((X ⬝ Y) :: L)
    have hbY : spineLen (bE10 m ⬝ Y) = 3 := by
      show spineLen (bE10 m) + 1 = 3; rw [spineLen_bE10]
    have hdA : DeltaLe2 (apps (aE10 m ⬝ Y ⬝ (bE10 m ⬝ Y)) ((X ⬝ Y) :: L)) (aSteps10 m) := by
      have hp := two_pow_pos m
      have hpos : 1 ≤ aSteps10 m := by simp only [aSteps10]; omega
      have hsplit : aSteps10 m = (aSteps10 m - 1) + 1 := by omega
      rw [hsplit]
      apply deltaLe2_add hdA_pre
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      have h1s : orb 1 (orb (aSteps10 m - 1) (apps (aE10 m ⬝ Y ⬝ (bE10 m ⬝ Y)) ((X ⬝ Y) :: L))) =
          orb (aSteps10 m) (apps (aE10 m ⬝ Y ⬝ (bE10 m ⬝ Y)) ((X ⬝ Y) :: L)) := by
        rw [← orb_add, ← hsplit]
      show spineLen (orb 1 (orb (aSteps10 m - 1) _)) ≤ spineLen (orb (aSteps10 m - 1) _) + 2
      rw [h1s]; omega
    let L₁ : List Term := p10 (bE10 m ⬝ Y) :: q10 (bE10 m ⬝ Y) :: r10 (bE10 m ⬝ Y) :: (R₁ ++ ((X ⬝ Y) :: L))
    obtain ⟨R₂, hB, hdB_pre, hB_last⟩ := ih (S ⬝ aE10 m) Y L₁
    have hsteps_eq : aSteps10 (m + 1) = 2 + (aSteps10 m + aSteps10 m) := by
      have hp := two_pow_pos m
      simp only [aSteps10, Nat.pow_succ]; omega
    have hsteps_pre : aSteps10 (m + 1) - 1 = 2 + (aSteps10 m + (aSteps10 m - 1)) := by
      have hp := two_pow_pos m
      simp only [aSteps10, Nat.pow_succ]; omega
    refine ⟨R₂ ++ (p10 (bE10 m ⬝ Y) :: q10 (bE10 m ⬝ Y) :: r10 (bE10 m ⬝ Y) :: (R₁ ++ [X ⬝ Y])), ?_, ?_, ?_⟩
    · rw [hsteps_eq, show (2 : Nat) + (aSteps10 m + aSteps10 m) = (1 + 1) + (aSteps10 m + aSteps10 m) by omega,
          orb_add (1 + 1), orb_add 1 1, h2, orb_add (aSteps10 m) (aSteps10 m), hA]
      have heq : apps (bE10 m ⬝ Y) L₁ = apps (aE10 m ⬝ (S ⬝ aE10 m) ⬝ Y) L₁ := rfl
      rw [heq, hB]
      simp only [L₁, List.append_assoc, List.cons_append, List.nil_append]
    · rw [hsteps_pre, show (2 : Nat) + (aSteps10 m + (aSteps10 m - 1)) = (aSteps10 m + (aSteps10 m - 1)) + 1 + 1 by omega]
      apply deltaLe2_step d0
      apply deltaLe2_step d1
      rw [h2]
      apply deltaLe2_add hdA
      rw [hA]
      exact hdB_pre
    · have h_end : orb (aSteps10 (m + 1)) t = orb (aSteps10 m) (apps (aE10 m ⬝ (S ⬝ aE10 m) ⬝ Y) L₁) := by
        rw [hsteps_eq, show (2 : Nat) + (aSteps10 m + aSteps10 m) = (1 + 1) + (aSteps10 m + aSteps10 m) by omega,
            orb_add (1 + 1), orb_add 1 1, h2, orb_add (aSteps10 m) (aSteps10 m), hA]; rfl
      have h_pre : orb (aSteps10 (m + 1) - 1) t = orb (aSteps10 m - 1) (apps (aE10 m ⬝ (S ⬝ aE10 m) ⬝ Y) L₁) := by
        rw [hsteps_pre, show (2 : Nat) + (aSteps10 m + (aSteps10 m - 1)) = (1 + 1) + (aSteps10 m + (aSteps10 m - 1)) by omega,
            orb_add (1 + 1), orb_add 1 1, h2, orb_add (aSteps10 m) (aSteps10 m - 1), hA]; rfl
      rw [h_end, h_pre]
      exact hB_last

/-- Corollary: `aE10 m ⬝ X ⬝ Y` has full `DeltaLe2` across all `aSteps10 m` steps whenever
`spineLen Y ≤ 3`. -/
theorem e10_a_step_le3 (m : Nat) (X Y : Term) (L : List Term) (hY : spineLen Y ≤ 3) :
    let t := apps (aE10 m ⬝ X ⬝ Y) L
    ∃ R : List Term,
      orb (aSteps10 m) t = apps Y (p10 Y :: q10 Y :: r10 Y :: (R ++ L)) ∧
      DeltaLe2 t (aSteps10 m) := by
  intro t
  obtain ⟨R, hA, hdPre, hLast⟩ := e10_a_step m X Y L
  refine ⟨R, hA, ?_⟩
  have hp := two_pow_pos m
  have hsplit : aSteps10 m = (aSteps10 m - 1) + 1 := by simp only [aSteps10]; omega
  rw [hsplit]
  apply deltaLe2_add hdPre
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  have h1s : orb 1 (orb (aSteps10 m - 1) t) = orb (aSteps10 m) t := by rw [← orb_add, ← hsplit]
  show spineLen (orb 1 (orb (aSteps10 m - 1) t)) ≤ spineLen (orb (aSteps10 m - 1) t) + 2
  rw [h1s]
  show spineLen (orb (aSteps10 m) (apps (aE10 m ⬝ X ⬝ Y) L)) ≤
      spineLen (orb (aSteps10 m - 1) (apps (aE10 m ⬝ X ⬝ Y) L)) + 2
  omega

/-- Doubled `S ⬝ aE10 m ⬝ bE10 m ⬝ X` unwinding (`uSteps10 m = 20 * 2^m - 3` steps):
gives `DeltaLe2` on the first `uSteps10 m - 1` steps, and on the final step
`spineLen (orb (uSteps10 m) t) + 1 = spineLen (orb (uSteps10 m - 1) t) + spineLen X`. -/
theorem e10_u_step (m : Nat) (X : Term) (L : List Term) :
    let t := apps (S ⬝ aE10 m ⬝ bE10 m ⬝ X) L
    ∃ R : List Term,
      orb (uSteps10 m) t = apps X (p10 X :: q10 X :: r10 X :: (R ++ L)) ∧
      DeltaLe2 t (uSteps10 m - 1) ∧
      spineLen (orb (uSteps10 m) t) + 1 = spineLen (orb (uSteps10 m - 1) t) + spineLen X := by
  intro t
  have h1 : orb 1 t = apps (aE10 m ⬝ X ⬝ (bE10 m ⬝ X)) L := orb_S_apps (aE10 m) (bE10 m) X L
  have d0 : spineLen (orb 1 t) ≤ spineLen t + 2 := by
    rw [h1, spineLen_apps_add, spineLen_apps_add]
    have hsp1 : spineLen (aE10 m ⬝ X ⬝ (bE10 m ⬝ X)) = spineLen (aE10 m) + 2 := rfl
    have hsp0 : spineLen (S ⬝ aE10 m ⬝ bE10 m ⬝ X) = 3 := rfl
    rw [hsp1, spineLen_aE10, hsp0]; omega
  have hbX : spineLen (bE10 m ⬝ X) ≤ 3 := by
    show spineLen (bE10 m) + 1 ≤ 3; rw [spineLen_bE10]; omega
  obtain ⟨R₁, hA, hdA⟩ := e10_a_step_le3 m X (bE10 m ⬝ X) L hbX
  let L₁ : List Term := p10 (bE10 m ⬝ X) :: q10 (bE10 m ⬝ X) :: r10 (bE10 m ⬝ X) :: (R₁ ++ L)
  obtain ⟨R₂, hB, hdB_pre, hB_last⟩ := e10_a_step m (S ⬝ aE10 m) X L₁
  have hsteps_eq : uSteps10 m = 1 + (aSteps10 m + aSteps10 m) := by
    have hp := two_pow_pos m
    simp only [uSteps10, aSteps10]; omega
  have hsteps_pre : uSteps10 m - 1 = 1 + (aSteps10 m + (aSteps10 m - 1)) := by
    have hp := two_pow_pos m
    simp only [uSteps10, aSteps10]; omega
  refine ⟨R₂ ++ (p10 (bE10 m ⬝ X) :: q10 (bE10 m ⬝ X) :: r10 (bE10 m ⬝ X) :: R₁), ?_, ?_, ?_⟩
  · rw [hsteps_eq, orb_add 1, h1, orb_add (aSteps10 m) (aSteps10 m), hA]
    have heq : apps (bE10 m ⬝ X) L₁ = apps (aE10 m ⬝ (S ⬝ aE10 m) ⬝ X) L₁ := rfl
    rw [heq, hB]
    simp only [L₁, List.append_assoc, List.cons_append]
  · rw [hsteps_pre, show (1 : Nat) + (aSteps10 m + (aSteps10 m - 1)) = (aSteps10 m + (aSteps10 m - 1)) + 1 by omega]
    apply deltaLe2_step d0
    rw [h1]
    apply deltaLe2_add hdA
    rw [hA]
    exact hdB_pre
  · have h_end : orb (uSteps10 m) t = orb (aSteps10 m) (apps (aE10 m ⬝ (S ⬝ aE10 m) ⬝ X) L₁) := by
      rw [hsteps_eq, orb_add 1, h1, orb_add (aSteps10 m) (aSteps10 m), hA]; rfl
    have h_pre : orb (uSteps10 m - 1) t = orb (aSteps10 m - 1) (apps (aE10 m ⬝ (S ⬝ aE10 m) ⬝ X) L₁) := by
      rw [hsteps_pre, orb_add 1, h1, orb_add (aSteps10 m) (aSteps10 m - 1), hA]; rfl
    rw [h_end, h_pre]
    exact hB_last

theorem e10_u_step_le3 (m : Nat) (X : Term) (L : List Term) (hX : spineLen X ≤ 3) :
    let t := apps (S ⬝ aE10 m ⬝ bE10 m ⬝ X) L
    ∃ R : List Term,
      orb (uSteps10 m) t = apps X (p10 X :: q10 X :: r10 X :: (R ++ L)) ∧
      DeltaLe2 t (uSteps10 m) := by
  intro t
  obtain ⟨R, hU, hdPre, hLast⟩ := e10_u_step m X L
  refine ⟨R, hU, ?_⟩
  have hp := two_pow_pos m
  have hsplit : uSteps10 m = (uSteps10 m - 1) + 1 := by simp only [uSteps10]; omega
  rw [hsplit]
  apply deltaLe2_add hdPre
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  have h1s : orb 1 (orb (uSteps10 m - 1) t) = orb (uSteps10 m) t := by rw [← orb_add, ← hsplit]
  show spineLen (orb 1 (orb (uSteps10 m - 1) t)) ≤ spineLen (orb (uSteps10 m - 1) t) + 2
  rw [h1s]
  show spineLen (orb (uSteps10 m) (apps (S ⬝ aE10 m ⬝ bE10 m ⬝ X) L)) ≤
      spineLen (orb (uSteps10 m - 1) (apps (S ⬝ aE10 m ⬝ bE10 m ⬝ X) L)) + 2
  omega

/-! ## Section 3: Exact 5-Phase Exponential Stage Recurrence (`120 * 2^m - 12` Steps) -/

/-- **Exact 5-Phase Exponential Stage Transition (`e10_stage_step`)**:
for every `m : Nat` and every suffix `L : List Term`, `apps (S ⬝ aE10 m ⬝ bE10 m) (aE10 (m + 1) :: L)`
advances in exact `e10Gap m = 120 * 2^m - 12` head steps to
`apps (S ⬝ aE10 (m + 1) ⬝ bE10 (m + 1)) (aE10 (m + 2) :: L')`, with `DeltaLe2` on the first
`e10Gap m - 1` steps and an exact `Δ = +3` spike on the final step `e10Gap m - 1`. -/
theorem e10_stage_step (m : Nat) (L : List Term) :
    let t := apps (S ⬝ aE10 m ⬝ bE10 m) (aE10 (m + 1) :: L)
    ∃ L' : List Term,
      orb (e10Gap m) t = apps (S ⬝ aE10 (m + 1) ⬝ bE10 (m + 1)) (aE10 (m + 2) :: L') ∧
      DeltaLe2 t (e10Gap m - 1) ∧
      spineLen (orb (e10Gap m) t) = spineLen (orb (e10Gap m - 1) t) + 3 := by
  intro t
  let A := aE10 (m + 1)
  let B := bE10 (m + 1)
  let U := S ⬝ A ⬝ B
  -- Phase 1: uSteps10 m
  have ht_eq : t = apps (S ⬝ aE10 m ⬝ bE10 m ⬝ A) L := rfl
  obtain ⟨R₁, h1, hd1⟩ := e10_u_step_le3 m A L (by rw [spineLen_aE10]; omega)
  let L₁ := r10 A :: (R₁ ++ L)
  -- Phase 2: aSteps10 (m + 1) on A ⬝ (p10 A) ⬝ (q10 A)
  have h1' : orb (uSteps10 m) t = apps (A ⬝ p10 A ⬝ q10 A) L₁ := by
    rw [ht_eq, h1]; rfl
  obtain ⟨R₂, h2, hd2⟩ := e10_a_step_le3 (m + 1) (p10 A) (q10 A) L₁
    (by rw [spineLen_q10, spineLen_aE10]; omega)
  let L₂ := p10 (q10 A) :: q10 (q10 A) :: r10 (q10 A) :: (R₂ ++ L₁)
  -- Phase 3: aSteps10 (m + 1) on q10 A = B ⬝ (p10 A) = A ⬝ (S ⬝ A) ⬝ (p10 A)
  have h2' : apps (q10 A) L₂ = apps (A ⬝ (S ⬝ A) ⬝ p10 A) L₂ := rfl
  obtain ⟨R₃, h3, hd3⟩ := e10_a_step_le3 (m + 1) (S ⬝ A) (p10 A) L₂
    (by rw [spineLen_p10, spineLen_aE10]; omega)
  let L₃ := p10 (p10 A) :: q10 (p10 A) :: r10 (p10 A) :: (R₃ ++ L₂)
  -- Phase 4: aSteps10 (m + 1) on p10 A = B ⬝ U = A ⬝ (S ⬝ A) ⬝ U
  have h3' : apps (p10 A) L₃ = apps (A ⬝ (S ⬝ A) ⬝ U) L₃ := rfl
  obtain ⟨R₄, h4, hd4⟩ := e10_a_step_le3 (m + 1) (S ⬝ A) U L₃ (by show (2 : Nat) ≤ 3; omega)
  let L₄ := q10 U :: r10 U :: (R₄ ++ L₃)
  -- Phase 5: uSteps10 (m + 1) on U ⬝ (p10 U) (spineLen (p10 U) = 4 → final Δ = +3 spike!)
  have h4' : apps U (p10 U :: L₄) = apps (S ⬝ A ⬝ B ⬝ p10 U) L₄ := rfl
  obtain ⟨R₅, h5, hd5_pre, h5_last⟩ := e10_u_step (m + 1) (p10 U) L₄
  have hsp_pU : spineLen (p10 U) = 4 := by rw [spineLen_p10]; rfl
  have hgap_eq : e10Gap m =
      uSteps10 m + aSteps10 (m + 1) + aSteps10 (m + 1) + aSteps10 (m + 1) + uSteps10 (m + 1) := by
    have hp := two_pow_pos m
    simp only [e10Gap, uSteps10, aSteps10, Nat.pow_succ]; omega
  have hgap_pre : e10Gap m - 1 =
      uSteps10 m + aSteps10 (m + 1) + aSteps10 (m + 1) + aSteps10 (m + 1) + (uSteps10 (m + 1) - 1) := by
    have hp := two_pow_pos m
    simp only [e10Gap, uSteps10, aSteps10, Nat.pow_succ]; omega
  have hreach4 : orb (uSteps10 m + aSteps10 (m + 1) + aSteps10 (m + 1) + aSteps10 (m + 1)) t =
      apps (S ⬝ A ⬝ B ⬝ p10 U) L₄ := by
    rw [orb_add, orb_add, orb_add, h1', h2, h2', h3, h3', h4]; rfl
  -- Unpack `apps (p10 U) (...)` as `apps U (aE10 (m + 2) :: ...)`!
  -- Notice: p10 U = U ⬝ (S ⬝ U) ⬝ (S ⬝ U ⬝ (U ⬝ (S ⬝ U))), and S ⬝ U = aE10 (m + 2)!
  let L' : List Term := (aE10 (m + 2) ⬝ (U ⬝ aE10 (m + 2))) ::
    p10 (p10 U) :: q10 (p10 U) :: r10 (p10 U) :: (R₅ ++ L₄)
  refine ⟨L', ?_, ?_, ?_⟩
  · rw [hgap_eq, orb_add, hreach4, h5]; rfl
  · rw [hgap_pre]
    have hd1' : DeltaLe2 t (uSteps10 m) := hd1
    apply deltaLe2_add (deltaLe2_add (deltaLe2_add (deltaLe2_add hd1' (by rw [h1']; exact hd2))
      (by rw [orb_add, h1', h2, h2']; exact hd3))
      (by rw [orb_add, orb_add, h1', h2, h2', h3, h3']; exact hd4))
    rw [hreach4]
    exact hd5_pre
  · rw [hgap_pre, hgap_eq, orb_add _ (uSteps10 (m + 1)), orb_add _ (uSteps10 (m + 1) - 1), hreach4]
    show spineLen (orb (uSteps10 (m + 1)) (apps (S ⬝ aE10 (m + 1) ⬝ bE10 (m + 1) ⬝ p10 U) L₄)) =
      spineLen (orb (uSteps10 (m + 1) - 1) (apps (S ⬝ aE10 (m + 1) ⬝ bE10 (m + 1) ⬝ p10 U) L₄)) + 3
    omega

/-! ## Section 4: Entry at Step 55, Full-Run `Δ = +3` Spikes, & Exponential Non-Periodicity -/

/-- Predicate that step `n → n + 1` of `orb · t` is an exact `Δ = +3` spine-length spike. -/
def isSpike3 (t : Term) (n : Nat) : Prop :=
  spineLen (orb (n + 1) t) = spineLen (orb n t) + 3

/-- Peel `k` outermost right arguments off `t`. -/
def peelSpine : Nat → Term → Term
  | 0, x => x
  | k + 1, l ⬝ _ => peelSpine k l
  | _ + 1, x => x

/-- Exact kernel check for `e10` up to step `55`:
1. `DeltaLe2` holds on steps `0..53` (no `Δ ≥ 3` spike before step 54),
2. Step `54 → 55` is an exact `Δ = +3` spike (`23 → 26`),
3. `orb 55 e10` has exact active head `S ⬝ aE10 0 ⬝ bE10 0 ⬝ aE10 1`. -/
def e10Entry55B : Bool :=
  ((List.range 54).all fun i => spineLen (orb (i + 1) e10) ≤ spineLen (orb i e10) + 2) &&
  (spineLen (orb 55 e10) == spineLen (orb 54 e10) + 3) &&
  (let t := orb 55 e10
   decide (peelSpine (spineLen t - 3) t = S ⬝ aE10 0 ⬝ bE10 0 ⬝ aE10 1))

theorem e10Entry55B_eq : e10Entry55B = true := by decide +kernel

/-- Helper: peeling `k` right arguments off `t` recovers `apps (peelSpine k t) L`. -/
theorem exists_apps_of_peel : ∀ (k : Nat) (t : Term), k ≤ spineLen t →
    ∃ L : List Term, t = apps (peelSpine k t) L
  | 0, t, _ => ⟨[], rfl⟩
  | k + 1, t, hk => by
    cases t with
    | S | K | I => simp [spineLen] at hk
    | app l r =>
      have hl : k ≤ spineLen l := by simp [spineLen] at hk; omega
      obtain ⟨L, hL⟩ := exists_apps_of_peel k l hl
      refine ⟨L ++ [r], ?_⟩
      show l ⬝ r = apps (peelSpine k l) (L ++ [r])
      rw [SDynamicsGrowth.apps_append, ← hL]; rfl

theorem e10_entry55 :
    DeltaLe2 e10 54 ∧
    isSpike3 e10 54 ∧
    ∃ L₀ : List Term, orb 55 e10 = apps (S ⬝ aE10 0 ⬝ bE10 0) (aE10 1 :: L₀) := by
  have hc := e10Entry55B_eq
  simp only [e10Entry55B, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hc
  refine ⟨hc.1.1, hc.1.2, ?_⟩
  have hpeel := hc.2
  have hle : spineLen (orb 55 e10) - 3 ≤ spineLen (orb 55 e10) := by omega
  obtain ⟨L₀, hL₀⟩ := exists_apps_of_peel (spineLen (orb 55 e10) - 3) (orb 55 e10) hle
  rw [hpeel] at hL₀
  exact ⟨L₀, hL₀⟩

/-- Stage-`m` invariant for `e10`: at step `e10StageTime m`, `orb (e10StageTime m) e10` has active
head `S ⬝ aE10 m ⬝ bE10 m ⬝ aE10 (m + 1)`. -/
theorem e10_stage_orb : ∀ m : Nat,
    ∃ L : List Term,
      orb (e10StageTime m) e10 = apps (S ⬝ aE10 m ⬝ bE10 m) (aE10 (m + 1) :: L)
  | 0 => e10_entry55.2.2
  | m + 1 => by
    obtain ⟨L, hL⟩ := e10_stage_orb m
    obtain ⟨L', hL', _, _⟩ := e10_stage_step m L
    refine ⟨L', ?_⟩
    have ht : e10StageTime (m + 1) = e10StageTime m + e10Gap m := by
      simp only [e10StageTime, e10SpikeTime]; omega
    rw [ht, orb_add, hL]
    exact hL'

/-- **Exact Full-Run `Δ = +3` Spike Characterization for `e10` (`e10_isSpike3_iff`)**:
for every `n : Nat`, `isSpike3 e10 n ↔ ∃ m, n = e10SpikeTime m`. -/
theorem e10_isSpike3_iff (n : Nat) : isSpike3 e10 n ↔ ∃ m : Nat, n = e10SpikeTime m := by
  constructor
  · intro hsp
    have hge54 : 54 ≤ n := by
      cases Nat.lt_or_ge n 54 with
      | inr h => exact h
      | inl hlt =>
        have hle := e10_entry55.1 n hlt
        simp only [isSpike3] at hsp; omega
    -- Find unique `m` with `e10SpikeTime m ≤ n < e10SpikeTime (m + 1)`
    have hfind : ∀ k, n < e10SpikeTime k → ∃ m, n = e10SpikeTime m := by
      intro k
      induction k with
      | zero => intro hlt; exfalso; simp only [e10SpikeTime] at hlt; omega
      | succ m ih =>
        intro hlt
        cases Nat.lt_or_ge n (e10SpikeTime m) with
        | inl hltm => exact ih hltm
        | inr hgem =>
          if hEq : n = e10SpikeTime m then
            exact ⟨m, hEq⟩
          else
            exfalso
            obtain ⟨L, hL⟩ := e10_stage_orb m
            obtain ⟨_, _, hdPre, _⟩ := e10_stage_step m L
            have hge1 : e10StageTime m ≤ n := by simp only [e10StageTime]; omega
            have hi : n - e10StageTime m < e10Gap m - 1 := by
              have h2 := two_pow_pos m
              simp only [e10StageTime, e10SpikeTime, e10Gap] at hlt hge1 ⊢; omega
            have hle := hdPre (n - e10StageTime m) hi
            rw [← hL, ← orb_add, ← orb_add] at hle
            have heq1 : e10StageTime m + (n - e10StageTime m + 1) = n + 1 := by omega
            have heq2 : e10StageTime m + (n - e10StageTime m) = n := by omega
            rw [heq1, heq2] at hle
            simp only [isSpike3] at hsp
            omega
    have hmono : ∀ k, k ≤ e10SpikeTime k := by
      intro k
      induction k with
      | zero => simp [e10SpikeTime]
      | succ k ih =>
        have hp := two_pow_pos k
        simp only [e10SpikeTime, e10Gap]; omega
    exact hfind (n + 1) (by have := hmono (n + 1); omega)
  · rintro ⟨m, rfl⟩
    cases m with
    | zero => exact e10_entry55.2.1
    | succ m =>
      obtain ⟨L, hL⟩ := e10_stage_orb m
      obtain ⟨_, _, _, hSpike⟩ := e10_stage_step m L
      rw [← hL, ← orb_add, ← orb_add] at hSpike
      have hp := two_pow_pos m
      have h1 : e10StageTime m + e10Gap m = e10SpikeTime (m + 1) + 1 := by
        simp only [e10StageTime, e10SpikeTime]; omega
      have h2 : e10StageTime m + (e10Gap m - 1) = e10SpikeTime (m + 1) := by
        simp only [e10StageTime, e10SpikeTime, e10Gap]; omega
      rw [h1, h2] at hSpike
      exact hSpike

/-- **Exact Exponential Gap Formula (`e10_gap_formula`)**:
consecutive `Δ = +3` spikes of `e10` are separated by exact `120 * 2^m - 12` steps. -/
theorem e10_gap_formula (m : Nat) :
    e10SpikeTime (m + 1) - e10SpikeTime m = 120 * 2 ^ m - 12 := by
  simp only [e10SpikeTime, e10Gap]; omega

/-- **Non-Periodicity of `e10` (`e10_not_eventually_periodic`)**:
the spine-length delta sequence of `e10` is not eventually periodic (its `Δ = +3` spike gaps
grow exponentially as `120 * 2^m - 12 → ∞`). -/
theorem e10_not_eventually_periodic :
    ¬ ∃ (N p : Nat), 0 < p ∧
      ∀ n, N ≤ n →
        spineLen (orb (n + p + 1) e10) - spineLen (orb (n + p) e10) =
        spineLen (orb (n + 1) e10) - spineLen (orb n e10) := by
  rintro ⟨N, p, hp, hper⟩
  have hmono : ∀ k, k ≤ e10SpikeTime k := by
    intro k
    induction k with
    | zero => simp [e10SpikeTime]
    | succ k ih =>
      have h2 := two_pow_pos k
      simp only [e10SpikeTime, e10Gap]; omega
  have hpow : ∀ k, k < 2 ^ k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => simp only [Nat.pow_succ]; omega
  let m := N + p + 1
  have hmN : N ≤ e10SpikeTime m := by have := hmono m; omega
  have hsp_m : isSpike3 e10 (e10SpikeTime m) := (e10_isSpike3_iff _).mpr ⟨m, rfl⟩
  have hper_m := hper (e10SpikeTime m) hmN
  have hdiff_m : spineLen (orb (e10SpikeTime m + 1) e10) - spineLen (orb (e10SpikeTime m) e10) = 3 := by
    simp only [isSpike3] at hsp_m; omega
  rw [hdiff_m] at hper_m
  have hsp_mp : isSpike3 e10 (e10SpikeTime m + p) := by
    simp only [isSpike3]
    omega
  obtain ⟨m', hm'⟩ := (e10_isSpike3_iff _).mp hsp_mp
  have hlt_strict : ∀ a b, a < b → e10SpikeTime a < e10SpikeTime b := by
    intro a b hab
    induction hab with
    | refl =>
      have h2 := two_pow_pos a
      simp only [e10SpikeTime, e10Gap]; omega
    | @step k _ ih =>
      have h2 := two_pow_pos k
      simp only [e10SpikeTime, e10Gap]; omega
  have hm_lt : m < m' := by
    rcases Decidable.em (m < m') with h | hge
    · exact h
    · rcases Decidable.em (m' < m) with hlt' | heq
      · have := hlt_strict m' m hlt'; omega
      · have : m' = m := by omega
        subst this; omega
  have hle_next : e10SpikeTime (m + 1) ≤ e10SpikeTime m' := by
    rcases Decidable.em (m + 1 = m') with rfl | hne
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (hlt_strict (m + 1) m' (by omega))
  have hgap_gt : p < e10Gap m := by
    have h2m := hpow m
    have hpm : p < m := by omega
    simp only [e10Gap]; omega
  simp only [e10SpikeTime] at hle_next
  omega

/-! ## Section 5: `e10` Is `=_β`-Distinct from `e11` -/

/-- `e10` (10 leaves) and `e11` (11 leaves) are not `=_β`-convertible (`toothFold? 20 1` separates
them directly). -/
theorem e10_not_conv_e11 : ¬ Convertible e10 e11 := by
  have h1 : toothFold? 20 1 e10 = some 31 := by decide +kernel
  have h2 : toothFold? 20 1 e11 = some 36 := by decide +kernel
  exact not_conv_of_toothFold?_ne e10_pure e11_pure h1 h2 (by decide)

end SDynamicsSuper
