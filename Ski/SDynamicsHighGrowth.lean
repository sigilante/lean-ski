import Ski.SDynamicsSuper
import Ski.SDynamicsAtlas8
import Ski.ClassicOpen2
open Term

/-!
# Pure-`S` Combinatory Dynamics: Minimal 9-Leaf Exponential Doubler `e9` & Global Aperiodicity of `W m` (`∀ m ≥ 3`)

This module advances pure-`S` combinatory dynamics beyond `Ski.SDynamicsGrowth` (#227, 11-leaf `e11`
and `W m`), `Ski.SDynamicsSuper` (#236, 10-leaf `e10`), and `Ski.SDynamicsAtlas8` (#242, all 15/15
minimal 8-leaf `fold = 36` terms are non-periodic with linear stage gaps):

## Part 1 — Sharp Minimal 9-Leaf Exponential Doubler `e9` (`Δ_m = 32 · 2^m - 5`)
Every closed pure-`S` term of size `≤ 7` reaches a `Whnf` (`SDynamicsSharp.le_seven_eventually_periodic`),
and all 15 minimal 8-leaf `fold = 36` terms have linear stage gaps (`SDynamicsAtlas8`). Here we
improve the exponential active-head doubling record from 11 leaves (`e11`) and 10 leaves (`e10`)
down to **9 leaves** — the sharp minimum size for exponential growth in closed pure `S`:
* **`e9 := S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S))) ⬝ S`** (`leaves e9 = 9`, `fold e9 = 36`,
  `¬ HasHnf e9`).
* **Exact 2-phase exponential stage recurrence (`e9_stage_step`, `e9_stage_orb`)**:
  starting from `orb 30 e9 = apps (S ⬝ A9 0 ⬝ B9 0 ⬝ A9 1) L₀`, stage `m` takes exact
  **`32 * 2^m - 5`** head steps (`27, 59, 123, 251, 507, 1019, ...`), has `¬ IsDelta e9 2` on all
  `32 * 2^m - 6` interior steps, and fires a **unique `Δ = +2` spike** at the exact stage boundary
  `e9SpikeTime m` (`29, 56, 115, 238, 489, 996, ...`).
* **Full-run `Δ = +2` characterization & non-convertibility (`e9_isDelta2_spike`,
  `e9_no_interior_delta2`, `e9_exponential_gaps`, `e9_not_eventually_periodic`,
  `e9_not_conv_e10`, `e9_not_conv_e11`)**.

## Part 2 — Global Aperiodicity of the Infinite Mod-`m` Avoidance Family `W m` (`∀ m ≥ 3`)
Complementing `SDynamicsAtlas8` (0/15 minimal 8-leaf `fold = 36` terms are eventually periodic) and
our exhaustive size-`≤ 11` census (0/4,092 periodic `fold = 36` spine-delta orbits), we prove a
uniform **infinite-family aperiodicity theorem**:
* **`Wm_not_eventually_periodic`** & **`W_not_eventually_periodic`**: for **every `m ≥ 3`**,
  `SDynamicsGrowth.W m` (`leaves = 2 * m + 9`, `fold = 36`, visiting only 2 residues mod `m`)
  never has an eventually periodic spine-length delta sequence (`¬ EventuallyPeriodicDelta (W m)`),
  nor eventually periodic `spineLen (orb n (W m))`, via the unique stage-boundary positive-delta
  pair `IsDelta (Wm r) (r + 3) n ∧ IsDelta (Wm r) (r + 3) (n + (2 * r + 7))`.
-/

namespace SDynamicsHighGrowth
open HnfS HeadRec Conv FireSemidec FireDecidable FireUnbounded FireTwoStateComplete
open SDynamics SDynamicsMin SDynamicsGrowth SDynamicsSharp SDynamicsSuper SDynamicsAtlas8
open ClassicOpen ClassicOpen2

/-! ## Part 1: The 9-Leaf Exponential-Doubling Term `e9` (`Δ_m = 32 · 2^m - 5`) -/

/-- The 9-leaf exponential-doubling closed pure-`S` term
`e9 = S S S (S (S (S S S))) S`. -/
def e9 : Term := S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S))) ⬝ S

theorem e9_pure : PureS e9 :=
  .app (.app (.app (.app .S .S) .S)
    (.app .S (.app .S (.app (.app .S .S) .S)))) .S

theorem e9_leaves : leaves e9 = 9 := rfl

theorem e9_fold : fold e9 = 36 := by decide +kernel

theorem e9_no_hnf : ¬ HasHnf e9 :=
  (Conv.stable_iff e9_pure).mp e9_fold

/-- Recursive doubling spine-head family `A9 m` (`A9 (m + 1) = S (S (A9 m) (B9 m))`). -/
def A9 : Nat → Term
  | 0 => S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S))) ⬝ S)
  | m + 1 => S ⬝ (S ⬝ A9 m ⬝ (A9 m ⬝ (S ⬝ A9 m)))

/-- Companion term `B9 m = A9 m ⬝ (S ⬝ A9 m)`. -/
def B9 (m : Nat) : Term := A9 m ⬝ (S ⬝ A9 m)

/-- Universal first argument emitted by `A9 m`: `S ⬝ Y`. -/
def p9 (Y : Term) : Term := S ⬝ Y

/-- Universal second argument emitted by `A9 m`: `S ⬝ Y ⬝ (Y ⬝ (S ⬝ Y))`. -/
def q9 (Y : Term) : Term := S ⬝ Y ⬝ (Y ⬝ (S ⬝ Y))

/-- Universal third argument emitted by `A9 m`: `S ⬝ (Y ⬝ (S ⬝ Y)) ⬝ q9 Y`. -/
def r9 (Y : Term) : Term := S ⬝ (Y ⬝ (S ⬝ Y)) ⬝ q9 Y

theorem spineLen_A9 : ∀ m : Nat, spineLen (A9 m) = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem spineLen_B9 (m : Nat) : spineLen (B9 m) = 2 := by
  show spineLen (A9 m) + 1 = 2
  rw [spineLen_A9]

theorem spineLen_q9 (Y : Term) : spineLen (q9 Y) = 2 := rfl

/-- Exact step count of `A9 m ⬝ X ⬝ Y`: `8 * 2^m - 2` (`6, 14, 30, 62, ...`). -/
def aSteps9 (m : Nat) : Nat := 8 * 2 ^ m - 2

/-- Exact step count of `S ⬝ A9 m ⬝ B9 m ⬝ X`: `16 * 2^m - 3` (`13, 29, 61, 125, ...`). -/
def uSteps9 (m : Nat) : Nat := 16 * 2 ^ m - 3

/-- Exact stage-`m` gap of `e9`: `32 * 2^m - 5` (`27, 59, 123, 251, ...`). -/
def e9Gap (m : Nat) : Nat := 32 * 2 ^ m - 5

/-- Exact step index of the `m`-th post-entry `Δ = +2` spike of `e9` (`29, 56, 115, 238, ...`). -/
def e9SpikeTime : Nat → Nat
  | 0 => 29
  | m + 1 => e9SpikeTime m + e9Gap m

/-- Exact step index of entry into stage `m` (`30, 57, 116, 239, ...`). -/
def e9StageTime (m : Nat) : Nat := e9SpikeTime m + 1

theorem two_pow_pos_hg (m : Nat) : 1 ≤ 2 ^ m := by
  induction m with
  | zero => exact Nat.le_refl 1
  | succ k ih => rw [Nat.pow_succ]; omega

theorem aSteps9_ge6 (m : Nat) : 6 ≤ aSteps9 m := by
  have := two_pow_pos_hg m; unfold aSteps9; omega

theorem uSteps9_ge13 (m : Nat) : 13 ≤ uSteps9 m := by
  have := two_pow_pos_hg m; unfold uSteps9; omega

theorem e9Gap_ge27 (m : Nat) : 27 ≤ e9Gap m := by
  have := two_pow_pos_hg m; unfold e9Gap; omega

theorem e9Gap_ge_two_pow (m : Nat) : 2 ^ (m + 4) ≤ e9Gap m := by
  have hp := two_pow_pos_hg m
  have h1 : 2 ^ (m + 4) = 16 * 2 ^ m := by
    rw [Nat.pow_add]; show 2 ^ m * 16 = 16 * 2 ^ m; omega
  unfold e9Gap; omega

/-- Helper: shifting `IsDelta` across `orb k`. -/
theorem isDelta_orb_add (t : Term) (d k i : Nat) :
    IsDelta t d (k + i) ↔ IsDelta (orb k t) d i := by
  unfold IsDelta
  rw [show k + i + 1 = k + (i + 1) by omega, orb_add k (i + 1), orb_add k i]

/-- Base case `m = 0`: `apps (A9 0 ⬝ X ⬝ Y) L` reaches
`apps Y (p9 Y :: q9 Y :: r9 Y :: (X ⬝ Y) :: L)` in **6** head steps, with `¬ IsDelta t 2 i` on all
first `5` steps (`[+1, 0, 0, +1, -1]`), and exact final step `spineLen = 4 + |L| → spineLen Y + 4 + |L|`. -/
theorem e9_a0_step (X Y : Term) (L : List Term) :
    let t := apps (A9 0 ⬝ X ⬝ Y) L
    orb 6 t = apps Y (p9 Y :: q9 Y :: r9 Y :: (X ⬝ Y) :: L) ∧
    (∀ i, i < 5 → ¬ IsDelta t 2 i) ∧
    (IsDelta t 2 5 ↔ spineLen Y = 2) := by
  intro t
  let g3 : Term := S ⬝ S ⬝ S
  let g4 : Term := S ⬝ g3
  let g5 : Term := S ⬝ g4
  have h0 : orb 0 t = apps (S ⬝ (S ⬝ g5 ⬝ S) ⬝ X ⬝ Y) L := rfl
  have h1 : orb 1 t = apps (S ⬝ g5 ⬝ S ⬝ Y ⬝ (X ⬝ Y)) L :=
    orb_S_apps (S ⬝ g5 ⬝ S) X Y L
  have h2 : orb 2 t = apps (S ⬝ g4 ⬝ Y ⬝ (S ⬝ Y) ⬝ (X ⬝ Y)) L := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add 1 1, h1]
    exact orb_S_apps g5 S Y ((X ⬝ Y) :: L)
  have h3 : orb 3 t = apps (S ⬝ g3 ⬝ (S ⬝ Y) ⬝ (Y ⬝ (S ⬝ Y)) ⬝ (X ⬝ Y)) L := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add 2 1, h2]
    exact orb_S_apps g4 Y (S ⬝ Y) ((X ⬝ Y) :: L)
  have h4 : orb 4 t = apps (S ⬝ S ⬝ S ⬝ (Y ⬝ (S ⬝ Y)) ⬝ q9 Y ⬝ (X ⬝ Y)) L := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add 3 1, h3]
    exact orb_S_apps g3 (S ⬝ Y) (Y ⬝ (S ⬝ Y)) ((X ⬝ Y) :: L)
  have h5 : orb 5 t = apps (S ⬝ (Y ⬝ (S ⬝ Y)) ⬝ (S ⬝ (Y ⬝ (S ⬝ Y))) ⬝ q9 Y ⬝ (X ⬝ Y)) L := by
    rw [show (5 : Nat) = 4 + 1 from rfl, orb_add 4 1, h4]
    exact orb_S_apps S S (Y ⬝ (S ⬝ Y)) (q9 Y :: (X ⬝ Y) :: L)
  have h6 : orb 6 t = apps Y (p9 Y :: q9 Y :: r9 Y :: (X ⬝ Y) :: L) := by
    rw [show (6 : Nat) = 5 + 1 from rfl, orb_add 5 1, h5]
    exact orb_S_apps (Y ⬝ (S ⬝ Y)) (S ⬝ (Y ⬝ (S ⬝ Y))) (q9 Y) ((X ⬝ Y) :: L)
  have sp0 : spineLen (orb 0 t) = 3 + L.length := by rw [h0, spineLen_apps_add]; rfl
  have sp1 : spineLen (orb 1 t) = 4 + L.length := by rw [h1, spineLen_apps_add]; rfl
  have sp2 : spineLen (orb 2 t) = 4 + L.length := by rw [h2, spineLen_apps_add]; rfl
  have sp3 : spineLen (orb 3 t) = 4 + L.length := by rw [h3, spineLen_apps_add]; rfl
  have sp4 : spineLen (orb 4 t) = 5 + L.length := by rw [h4, spineLen_apps_add]; rfl
  have sp5 : spineLen (orb 5 t) = 4 + L.length := by rw [h5, spineLen_apps_add]; rfl
  have sp6 : spineLen (orb 6 t) = spineLen Y + 4 + L.length := by
    rw [h6, spineLen_apps_add]
    simp only [List.length_cons]
    omega
  refine ⟨h6, ?_, ?_⟩
  · intro i hi
    unfold IsDelta
    match i with
    | 0 => rw [sp1, sp0]; omega
    | 1 => rw [sp2, sp1]; omega
    | 2 => rw [sp3, sp2]; omega
    | 3 => rw [sp4, sp3]; omega
    | 4 => rw [sp5, sp4]; omega
    | _ + 5 => omega
  · unfold IsDelta
    rw [sp6, sp5]
    constructor <;> intro h <;> omega

/-- **Exponential Doubling Engine (`e9_a_step`)**: for every `m : Nat` and arbitrary `X, Y, L`,
`apps (A9 m ⬝ X ⬝ Y) L` reaches `apps Y (p9 Y :: q9 Y :: R ++ L)` in exact `8 * 2^m - 2` steps,
with `¬ IsDelta t 2 i` on all `i < aSteps9 m - 1`, and `IsDelta t 2 (aSteps9 m - 1) ↔ spineLen Y = 2`. -/
theorem e9_a_step : ∀ (m : Nat) (X Y : Term) (L : List Term),
    let t := apps (A9 m ⬝ X ⬝ Y) L
    ∃ R : List Term,
      orb (aSteps9 m) t = apps Y (p9 Y :: q9 Y :: (R ++ L)) ∧
      (∀ i, i < aSteps9 m - 1 → ¬ IsDelta t 2 i) ∧
      (IsDelta t 2 (aSteps9 m - 1) ↔ spineLen Y = 2)
  | 0, X, Y, L => by
    obtain ⟨h6, hno, hlast⟩ := e9_a0_step X Y L
    exact ⟨[r9 Y, X ⬝ Y], h6, hno, hlast⟩
  | m + 1, X, Y, L => by
    let t := apps (A9 (m + 1) ⬝ X ⬝ Y) L
    have h1 : orb 1 t = apps (S ⬝ A9 m ⬝ B9 m ⬝ Y) ((X ⬝ Y) :: L) :=
      orb_S_apps (S ⬝ A9 m ⬝ B9 m) X Y L
    have h2 : orb 2 t = apps (A9 m ⬝ Y ⬝ (B9 m ⬝ Y)) ((X ⬝ Y) :: L) := by
      rw [show (2 : Nat) = 1 + 1 from rfl, orb_add 1 1, h1]
      exact orb_S_apps (A9 m) (B9 m) Y ((X ⬝ Y) :: L)
    have sp0 : spineLen (orb 0 t) = 3 + L.length := by
      show spineLen (apps (A9 (m + 1) ⬝ X ⬝ Y) L) = 3 + L.length
      rw [spineLen_apps_add]; rfl
    have sp1 : spineLen (orb 1 t) = 4 + L.length := by
      rw [h1, spineLen_apps_add]; simp only [List.length_cons]
      have : spineLen (S ⬝ A9 m ⬝ B9 m ⬝ Y) = 3 := rfl
      rw [this]; omega
    have sp2 : spineLen (orb 2 t) = 4 + L.length := by
      rw [h2, spineLen_apps_add]; simp only [List.length_cons]
      have : spineLen (A9 m ⬝ Y ⬝ (B9 m ⬝ Y)) = spineLen (A9 m) + 2 := rfl
      rw [this, spineLen_A9]; omega
    obtain ⟨R₁, hA, hnoA, hlastA⟩ := e9_a_step m Y (B9 m ⬝ Y) ((X ⬝ Y) :: L)
    let L₁ : List Term := p9 (B9 m ⬝ Y) :: q9 (B9 m ⬝ Y) :: (R₁ ++ (X ⬝ Y) :: L)
    obtain ⟨R₂, hB, hnoB, hlastB⟩ := e9_a_step m (S ⬝ A9 m) Y L₁
    have hst : aSteps9 (m + 1) = 2 + aSteps9 m + aSteps9 m := by
      have hp := two_pow_pos_hg m
      simp only [aSteps9, Nat.pow_succ]; omega
    have ha6 := aSteps9_ge6 m
    have hspBY : spineLen (B9 m ⬝ Y) = 3 := by
      show spineLen (B9 m) + 1 = 3; rw [spineLen_B9]
    have hnotLastA : ¬ IsDelta (orb 2 t) 2 (aSteps9 m - 1) := by
      rw [h2, hlastA, hspBY]; omega
    have horbA : orb (2 + aSteps9 m) t = apps (A9 m ⬝ (S ⬝ A9 m) ⬝ Y) L₁ := by
      rw [orb_add 2 (aSteps9 m), h2, hA]; rfl
    refine ⟨R₂ ++ (p9 (B9 m ⬝ Y) :: q9 (B9 m ⬝ Y) :: (R₁ ++ [X ⬝ Y])), ?_, ?_, ?_⟩
    · rw [hst, orb_add (2 + aSteps9 m) (aSteps9 m), horbA, hB]
      simp only [L₁, List.append_assoc, List.cons_append, List.nil_append]
    · intro i hi
      rcases Nat.lt_or_ge i 2 with hlt2 | hge2
      · unfold IsDelta
        match i with
        | 0 => rw [sp1, sp0]; omega
        | 1 => rw [sp2, sp1]; omega
        | _ + 2 => omega
      · rcases Nat.lt_or_ge i (2 + aSteps9 m) with hltA | hgeA
        · have hi_eq : i = 2 + (i - 2) := by omega
          rw [hi_eq, isDelta_orb_add]
          rcases Nat.lt_or_ge (i - 2) (aSteps9 m - 1) with hltA' | hgeA'
          · rw [h2]; exact hnoA (i - 2) hltA'
          · have hlast_eq : i - 2 = aSteps9 m - 1 := by omega
            rw [hlast_eq]; exact hnotLastA
        · have hi_eq : i = (2 + aSteps9 m) + (i - (2 + aSteps9 m)) := by omega
          rw [hi_eq, isDelta_orb_add, horbA]
          exact hnoB (i - (2 + aSteps9 m)) (by omega)
    · have hidx : aSteps9 (m + 1) - 1 = (2 + aSteps9 m) + (aSteps9 m - 1) := by omega
      rw [hidx, isDelta_orb_add, horbA]
      exact hlastB

/-- `S ⬝ A9 m ⬝ B9 m ⬝ X` macro (`16 * 2^m - 3` steps):
reaches `apps X (p9 X :: q9 X :: R ++ L)` with `¬ IsDelta t 2 i` for all `i < uSteps9 m - 1`,
and `IsDelta t 2 (uSteps9 m - 1) ↔ spineLen X = 2`. -/
theorem e9_u_step (m : Nat) (X : Term) (L : List Term) :
    let t := apps (S ⬝ A9 m ⬝ B9 m ⬝ X) L
    ∃ R : List Term,
      orb (uSteps9 m) t = apps X (p9 X :: q9 X :: (R ++ L)) ∧
      (∀ i, i < uSteps9 m - 1 → ¬ IsDelta t 2 i) ∧
      (IsDelta t 2 (uSteps9 m - 1) ↔ spineLen X = 2) := by
  intro t
  have h1 : orb 1 t = apps (A9 m ⬝ X ⬝ (B9 m ⬝ X)) L :=
    orb_S_apps (A9 m) (B9 m) X L
  have sp0 : spineLen (orb 0 t) = 3 + L.length := by
    show spineLen (apps (S ⬝ A9 m ⬝ B9 m ⬝ X) L) = 3 + L.length
    rw [spineLen_apps_add]; rfl
  have sp1 : spineLen (orb 1 t) = 3 + L.length := by
    rw [h1, spineLen_apps_add]
    have : spineLen (A9 m ⬝ X ⬝ (B9 m ⬝ X)) = spineLen (A9 m) + 2 := rfl
    rw [this, spineLen_A9]
  obtain ⟨R₁, hA, hnoA, hlastA⟩ := e9_a_step m X (B9 m ⬝ X) L
  let L₁ : List Term := p9 (B9 m ⬝ X) :: q9 (B9 m ⬝ X) :: (R₁ ++ L)
  obtain ⟨R₂, hB, hnoB, hlastB⟩ := e9_a_step m (S ⬝ A9 m) X L₁
  have hst : uSteps9 m = 1 + aSteps9 m + aSteps9 m := by
    have hp := two_pow_pos_hg m
    simp only [uSteps9, aSteps9]; omega
  have ha6 := aSteps9_ge6 m
  have hspBX : spineLen (B9 m ⬝ X) = 3 := by
    show spineLen (B9 m) + 1 = 3; rw [spineLen_B9]
  have hnotLastA : ¬ IsDelta (orb 1 t) 2 (aSteps9 m - 1) := by
    rw [h1, hlastA, hspBX]; omega
  have horbA : orb (1 + aSteps9 m) t = apps (A9 m ⬝ (S ⬝ A9 m) ⬝ X) L₁ := by
    rw [orb_add 1 (aSteps9 m), h1, hA]; rfl
  refine ⟨R₂ ++ (p9 (B9 m ⬝ X) :: q9 (B9 m ⬝ X) :: R₁), ?_, ?_, ?_⟩
  · rw [hst, orb_add (1 + aSteps9 m) (aSteps9 m), horbA, hB]
    simp only [L₁, List.append_assoc, List.cons_append]
  · intro i hi
    cases i with
    | zero => unfold IsDelta; rw [sp1, sp0]; omega
    | succ i' =>
      rcases Nat.lt_or_ge (i' + 1) (1 + aSteps9 m) with hltA | hgeA
      · have hi_eq : i' + 1 = 1 + i' := by omega
        rw [hi_eq, isDelta_orb_add]
        rcases Nat.lt_or_ge i' (aSteps9 m - 1) with hltA' | hgeA'
        · rw [h1]; exact hnoA i' hltA'
        · have hlast_eq : i' = aSteps9 m - 1 := by omega
          rw [hlast_eq]; exact hnotLastA
      · have hi_eq : i' + 1 = (1 + aSteps9 m) + (i' + 1 - (1 + aSteps9 m)) := by omega
        rw [hi_eq, isDelta_orb_add, horbA]
        exact hnoB (i' + 1 - (1 + aSteps9 m)) (by omega)
  · have hidx : uSteps9 m - 1 = (1 + aSteps9 m) + (aSteps9 m - 1) := by omega
    rw [hidx, isDelta_orb_add, horbA]
    exact hlastB

/-- **Exact Stage-`m` Exponential Recurrence of `e9` (`e9_stage_step`)**:
`apps (S ⬝ A9 m ⬝ B9 m ⬝ A9 (m + 1)) L` transitions to
`apps (S ⬝ A9 (m + 1) ⬝ B9 (m + 1) ⬝ A9 (m + 2)) (R ++ L)` in exact **`32 * 2^m - 5`** head steps,
with `IsDelta t 2 i ↔ i = e9Gap m - 1` for all `i < e9Gap m`! -/
theorem e9_stage_step (m : Nat) (L : List Term) :
    let t := apps (S ⬝ A9 m ⬝ B9 m ⬝ A9 (m + 1)) L
    ∃ R : List Term,
      orb (e9Gap m) t = apps (S ⬝ A9 (m + 1) ⬝ B9 (m + 1) ⬝ A9 (m + 2)) (R ++ L) ∧
      (∀ i, i < e9Gap m - 1 → ¬ IsDelta t 2 i) ∧
      IsDelta t 2 (e9Gap m - 1) := by
  intro t
  obtain ⟨R₁, hP1, hnoP1, hlastP1⟩ := e9_u_step m (A9 (m + 1)) L
  let L₁ : List Term := R₁ ++ L
  have hbridge : orb 1 (orb (uSteps9 m) t) =
      apps (S ⬝ A9 m ⬝ B9 m ⬝ q9 (A9 (m + 1)))
        ((S ⬝ A9 (m + 1) ⬝ q9 (A9 (m + 1))) :: L₁) := by
    rw [hP1]
    exact orb_S_apps (S ⬝ A9 m ⬝ B9 m) (S ⬝ A9 (m + 1)) (q9 (A9 (m + 1))) L₁
  have hnotBridge : ¬ IsDelta (orb (uSteps9 m) t) 2 0 := by
    show ¬ spineLen (orb 1 (orb (uSteps9 m) t)) = spineLen (orb (uSteps9 m) t) + 2
    rw [hbridge, hP1, spineLen_apps_add, spineLen_apps_add]
    simp only [List.length_cons]
    have hspA : spineLen (A9 (m + 1)) = 1 := spineLen_A9 (m + 1)
    have hspB : spineLen (S ⬝ A9 m ⬝ B9 m ⬝ q9 (A9 (m + 1))) = 3 := rfl
    dsimp only [L₁]; rw [hspA, hspB]; omega
  let L₂ : List Term := (S ⬝ A9 (m + 1) ⬝ q9 (A9 (m + 1))) :: L₁
  obtain ⟨R₂, hP2, hnoP2, hlastP2⟩ := e9_u_step m (q9 (A9 (m + 1))) L₂
  have hgap : e9Gap m = uSteps9 m + 1 + uSteps9 m := by
    have hp := two_pow_pos_hg m
    simp only [e9Gap, uSteps9]; omega
  have hu13 := uSteps9_ge13 m
  have horbBr : orb (uSteps9 m + 1) t = apps (S ⬝ A9 m ⬝ B9 m ⬝ q9 (A9 (m + 1))) L₂ := by
    rw [orb_add (uSteps9 m) 1, hbridge]
  have hnotLastP1 : ¬ IsDelta t 2 (uSteps9 m - 1) := by
    rw [hlastP1, spineLen_A9]; omega
  refine ⟨q9 (q9 (A9 (m + 1))) :: (R₂ ++ ((S ⬝ A9 (m + 1) ⬝ q9 (A9 (m + 1))) :: R₁)), ?_, ?_, ?_⟩
  · rw [hgap, orb_add (uSteps9 m + 1) (uSteps9 m), horbBr, hP2]
    have heq : apps (q9 (A9 (m + 1))) (p9 (q9 (A9 (m + 1))) :: q9 (q9 (A9 (m + 1))) :: (R₂ ++ L₂)) =
        apps (S ⬝ A9 (m + 1) ⬝ B9 (m + 1) ⬝ A9 (m + 2))
          ((q9 (q9 (A9 (m + 1))) :: (R₂ ++ ((S ⬝ A9 (m + 1) ⬝ q9 (A9 (m + 1))) :: R₁))) ++ L) := by
      simp only [L₂, L₁, List.append_assoc, List.cons_append]
      rfl
    exact heq
  · intro i hi
    rcases Nat.lt_or_ge i (uSteps9 m) with hlt1 | hge1
    · rcases Nat.lt_or_ge i (uSteps9 m - 1) with hlt1' | hge1'
      · exact hnoP1 i hlt1'
      · have heq : i = uSteps9 m - 1 := by omega
        rw [heq]; exact hnotLastP1
    · rcases Nat.eq_or_lt_of_le hge1 with heq | hgt1
      · rw [← heq, show uSteps9 m = uSteps9 m + 0 from rfl, isDelta_orb_add]
        exact hnotBridge
      · have hi_eq : i = (uSteps9 m + 1) + (i - (uSteps9 m + 1)) := by omega
        rw [hi_eq, isDelta_orb_add, horbBr]
        exact hnoP2 (i - (uSteps9 m + 1)) (by omega)
  · have hidx : e9Gap m - 1 = (uSteps9 m + 1) + (uSteps9 m - 1) := by omega
    rw [hidx, isDelta_orb_add, horbBr, hlastP2]
    exact spineLen_q9 (A9 (m + 1))

/-- Entry into stage 0 of `e9` at step `30`: `orb 30 e9 = apps (S ⬝ A9 0 ⬝ B9 0 ⬝ A9 1) L₀`. -/
theorem e9_init30 :
    ∃ L₀ : List Term, orb 30 e9 = apps (S ⬝ A9 0 ⬝ B9 0 ⬝ A9 1) L₀ := by
  refine ⟨(headArgs (orb 30 e9)).2.drop 3, ?_⟩
  have hcheck :
      (headArgs (orb 30 e9)).1 = S ∧
      (headArgs (orb 30 e9)).2.take 3 = [A9 0, B9 0, A9 1] := by decide +kernel
  have hre := apps_headArgs (orb 30 e9)
  rw [hcheck.1] at hre
  have hsplit : (headArgs (orb 30 e9)).2 =
      [A9 0, B9 0, A9 1] ++ (headArgs (orb 30 e9)).2.drop 3 := by
    rw [← hcheck.2, List.take_append_drop]
  conv => lhs; rw [← hre, hsplit, SDynamicsGrowth.apps_append]
  rfl

/-- `e9` has a `Δ = +2` spike at step `29` (`e9SpikeTime 0`). -/
theorem e9_spike_zero : IsDelta e9 2 29 := by
  unfold IsDelta; decide +kernel

/-- Stage-`m` state of `e9` at `e9StageTime m = e9SpikeTime m + 1`. -/
theorem e9_stage_orb : ∀ m : Nat,
    ∃ L : List Term, orb (e9StageTime m) e9 = apps (S ⬝ A9 m ⬝ B9 m ⬝ A9 (m + 1)) L
  | 0 => e9_init30
  | m + 1 => by
    obtain ⟨L, hL⟩ := e9_stage_orb m
    obtain ⟨R, hst, _, _⟩ := e9_stage_step m L
    refine ⟨R ++ L, ?_⟩
    have hidx : e9StageTime (m + 1) = e9StageTime m + e9Gap m := by
      simp only [e9StageTime, e9SpikeTime]; omega
    rw [hidx, orb_add, hL]
    exact hst

/-- Every `e9SpikeTime m` (`29, 56, 115, 238, ...`) is a `Δ = +2` spike of `e9`. -/
theorem e9_isDelta2_spike : ∀ m : Nat, IsDelta e9 2 (e9SpikeTime m)
  | 0 => e9_spike_zero
  | m + 1 => by
    obtain ⟨L, hL⟩ := e9_stage_orb m
    obtain ⟨_, _, _, hlast⟩ := e9_stage_step m L
    have hg := e9Gap_ge27 m
    have hidx : e9SpikeTime (m + 1) = e9StageTime m + (e9Gap m - 1) := by
      simp only [e9StageTime, e9SpikeTime]; omega
    rw [hidx, isDelta_orb_add, hL]
    exact hlast

/-- No interior step strictly between `e9SpikeTime m` and `e9SpikeTime (m + 1)` has `Δ = +2`. -/
theorem e9_no_interior_delta2 (m j : Nat) (hj : 1 ≤ j)
    (hlt : e9SpikeTime m + j < e9SpikeTime (m + 1)) :
    ¬ IsDelta e9 2 (e9SpikeTime m + j) := by
  obtain ⟨L, hL⟩ := e9_stage_orb m
  obtain ⟨_, _, hno, _⟩ := e9_stage_step m L
  have hidx : e9SpikeTime m + j = e9StageTime m + (j - 1) := by
    simp only [e9StageTime]; omega
  rw [hidx, isDelta_orb_add, hL]
  exact hno (j - 1) (by simp only [e9SpikeTime] at hlt; omega)

theorem e9SpikeTime_ge (m : Nat) : m ≤ e9SpikeTime m := by
  induction m with
  | zero => exact Nat.zero_le 29
  | succ k ih =>
    have hg := e9Gap_ge27 k
    unfold e9SpikeTime; omega

/-- **Exponential Stage-Gap Theorem for `e9` (`e9_exponential_gaps`)**:
for every `m : Nat`, `e9SpikeTime m` and `e9SpikeTime (m + 1)` are consecutive `Δ = +2` spikes of
`e9` separated by exact `e9Gap m = 32 * 2^m - 5 ≥ 2^(m + 4)`. -/
theorem e9_exponential_gaps (m : Nat) :
    IsDelta e9 2 (e9SpikeTime m) ∧
    IsDelta e9 2 (e9SpikeTime (m + 1)) ∧
    (∀ n, e9SpikeTime m < n → n < e9SpikeTime (m + 1) → ¬ IsDelta e9 2 n) ∧
    e9SpikeTime (m + 1) - e9SpikeTime m = e9Gap m ∧
    2 ^ (m + 4) ≤ e9SpikeTime (m + 1) - e9SpikeTime m := by
  refine ⟨e9_isDelta2_spike m, e9_isDelta2_spike (m + 1), ?_, ?_, ?_⟩
  · intro n hlo hhi
    have hn : n = e9SpikeTime m + (n - e9SpikeTime m) := by omega
    rw [hn]
    exact e9_no_interior_delta2 m (n - e9SpikeTime m) (by omega) (by omega)
  · simp only [e9SpikeTime]; omega
  · have hg := e9Gap_ge_two_pow m
    simp only [e9SpikeTime]; omega

/-- **Non-Periodicity of `e9` (`e9_not_eventually_periodic`)**:
the 9-leaf exponential doubler `e9` does not have an eventually periodic spine-length delta sequence. -/
theorem e9_not_eventually_periodic : ¬ EventuallyPeriodicDelta e9 := by
  apply not_epd_of_delta_markers e9 2 (by omega) e9SpikeTime e9SpikeTime_ge
    e9_isDelta2_spike e9_no_interior_delta2
  intro G
  refine ⟨G, Nat.le_refl G, ?_⟩
  have h1 : 2 ^ (G + 4) ≤ e9Gap G := e9Gap_ge_two_pow G
  have h2 : G + 4 < 2 ^ (G + 4) := Nat.lt_two_pow_self
  simp only [e9SpikeTime]; omega

theorem e9_spineLen_not_eventually_periodic :
    ¬ ∃ N p : Nat, 0 < p ∧ ∀ n, N ≤ n →
      spineLen (orb (n + p) e9) = spineLen (orb n e9) :=
  fun h => e9_not_eventually_periodic (eventuallyPeriodicDelta_of_spineLen h)

/-- `e9` is `≠_β` from `e10` (10-leaf exponential doubler in `SDynamicsSuper`). -/
theorem e9_not_conv_e10 : ¬ Convertible e9 e10 := by
  have h1 : toothFold? 20 0 e9 = some 36 := by decide +kernel
  have h2 : toothFold? 20 0 e10 = some 31 := by decide +kernel
  exact not_conv_of_toothFold?_ne e9_pure e10_pure h1 h2 (by decide)

/-- `e9` is `≠_β` from `e11` (11-leaf exponential doubler in `SDynamicsGrowth`). -/
theorem e9_not_conv_e11 : ¬ Convertible e9 e11 := by
  have h1 : toothFold? 20 0 e9 = some 36 := by decide +kernel
  have h2 : toothFold? 20 0 e11 = some 31 := by decide +kernel
  exact not_conv_of_toothFold?_ne e9_pure e11_pure h1 h2 (by decide)

/-! ## Part 2: Global Aperiodicity of `W m` for ALL `m ≥ 3` -/

theorem spineLen_B_all : ∀ j : Nat, spineLen (B j) = 2
  | 0 => rfl
  | _ + 1 => rfl

/-- Exact `IsDelta _ (r + 3)` characterization inside `macroT r U V L` when `spineLen V = 4`:
`Δ = r + 3` occurs **iff** `i = 2 * r + 2` (the final step of `macroT`). -/
theorem macroT_delta_iff (r : Nat) (U V : Term) (L : List Term) (hV : spineLen V = 4) :
    let t := apps (S ⬝ (SDynamicsGrowth.iterS (2 * r + 1) S ⬝ A) ⬝ U ⬝ V) L
    ∀ i, i < 2 * r + 3 → (IsDelta t (r + 3) i ↔ i = 2 * r + 2) := by
  intro t
  obtain ⟨R, hRlen, hM, hspM⟩ := macroT r U V L
  have h2r2_sp : spineLen (orb (2 * r + 2) t) = 3 + L.length := by
    have h1 : orb 1 t = apps (S ⬝ SDynamicsGrowth.iterS (2 * r) S ⬝ A ⬝ V) ((U ⬝ V) :: L) :=
      orb_S_apps (SDynamicsGrowth.iterS (2 * r + 1) S ⬝ A) U V L
    obtain ⟨hunw, _⟩ := iterS_unwind (2 * r) A V ((U ⬝ V) :: L)
    have h2r1 : orb (2 * r + 1) t =
        apps (S ⬝ S ⬝ fibT (2 * r) A V ⬝ fibT (2 * r + 1) A V) ((U ⬝ V) :: L) := by
      have horb : orb (2 * r + 1) t = orb (2 * r) (orb 1 t) := by
        rw [Nat.add_comm (2 * r) 1, orb_add]
      rw [horb, h1]; exact hunw
    have h2r2 : orb (2 * r + 2) t =
        apps (S ⬝ fibT (2 * r + 1) A V ⬝ (fibT (2 * r) A V ⬝ fibT (2 * r + 1) A V) ⬝ (U ⬝ V)) L := by
      rw [show 2 * r + 2 = (2 * r + 1) + 1 by omega, orb_add, h2r1]
      exact orb_S_apps S (fibT (2 * r) A V) (fibT (2 * r + 1) A V) ((U ⬝ V) :: L)
    rw [h2r2, spineLen_apps_add]; rfl
  intro i hi
  rcases Nat.lt_or_ge i (2 * r + 2) with hlt | hge
  · constructor
    · intro hd
      exfalso
      unfold IsDelta at hd
      have hs0 := hspM i (by omega)
      have hs1 := hspM (i + 1) (by omega)
      rcases hs0 with h0 | h0 <;> rcases hs1 with h1 | h1 <;>
        · dsimp only [t] at hd; rw [h0, h1] at hd; omega
    · intro heq; exfalso; omega
  · have hi_eq : i = 2 * r + 2 := by omega
    rw [hi_eq]
    constructor
    · intro _; rfl
    · intro _
      unfold IsDelta
      rw [show 2 * r + 2 + 1 = 2 * r + 3 by omega, hM, h2r2_sp, spineLen_apps_add,
        List.length_append, hRlen, hV]
      omega

/-- Exact `IsDelta _ (r + 3)` characterization inside `W_peel_one r j k L` (`2 * r + 6` steps):
`Δ = r + 3` occurs **iff** `i = 2 * r + 5`. -/
theorem W_peel_one_delta_iff (r j k : Nat) (L : List Term) :
    let T := SDynamicsGrowth.iterS (2 * r + 1) S
    let t := apps (B (j + 1) ⬝ B (k + 1) ⬝ (T ⬝ A)) L
    ∀ i, i < 2 * r + 6 → (IsDelta t (r + 3) i ↔ i = 2 * r + 5) := by
  intro T t
  obtain ⟨_, _, _, hsp⟩ := W_peel_one r j k L
  have h1 : orb 1 t = apps (S ⬝ B (k + 1) ⬝ (B j ⬝ B (k + 1)) ⬝ (T ⬝ A)) L :=
    orb_S_apps S (B j) (B (k + 1)) ((T ⬝ A) :: L)
  have h2 : orb 2 t = apps (S ⬝ S ⬝ B k ⬝ (T ⬝ A) ⬝ (B j ⬝ B (k + 1) ⬝ (T ⬝ A))) L := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add 1 1, h1]
    exact orb_S_apps (B (k + 1)) (B j ⬝ B (k + 1)) (T ⬝ A) L
  have h3 : orb 3 t = apps (S ⬝ (T ⬝ A) ⬝ (B k ⬝ (T ⬝ A)) ⬝ (B j ⬝ B (k + 1) ⬝ (T ⬝ A))) L := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add 2 1, h2]
    exact orb_S_apps S (B k) (T ⬝ A) ((B j ⬝ B (k + 1) ⬝ (T ⬝ A)) :: L)
  have hV : spineLen (B j ⬝ B (k + 1) ⬝ (T ⬝ A)) = 4 := by
    show spineLen (B j) + 2 = 4; rw [spineLen_B_all]
  have hM := macroT_delta_iff r (B k ⬝ (T ⬝ A)) (B j ⬝ B (k + 1) ⬝ (T ⬝ A)) L hV
  intro i hi
  rcases Nat.lt_or_ge i 3 with hlt | hge
  · constructor
    · intro hd
      exfalso
      unfold IsDelta at hd
      have hs0 := hsp i (by omega)
      have hs1 := hsp (i + 1) (by omega)
      rcases hs0 with h0 | h0 <;> rcases hs1 with h1' | h1' <;>
        · dsimp only [t, T] at hd; rw [h0, h1'] at hd; omega
    · intro heq; exfalso; omega
  · have hi_eq : i = 3 + (i - 3) := by omega
    rw [hi_eq, isDelta_orb_add, h3]
    have hm := hM (i - 3) (by omega)
    constructor
    · intro hd; have := hm.mp hd; omega
    · intro heq; exact hm.mpr (by omega)

/-- Exact `IsDelta _ (r + 3)` characterization inside `W_peel r k j L` (`(2 * r + 6) * j` steps):
`Δ = r + 3` occurs **iff** `i % (2 * r + 6) = 2 * r + 5`. -/
theorem W_peel_delta_iff (r k : Nat) : ∀ (j : Nat) (L : List Term),
    let T := SDynamicsGrowth.iterS (2 * r + 1) S
    let t := apps (B j ⬝ B (k + 1) ⬝ (T ⬝ A)) L
    ∀ i, i < (2 * r + 6) * j → (IsDelta t (r + 3) i ↔ i % (2 * r + 6) = 2 * r + 5)
  | 0, _, i, hi => absurd hi (by omega)
  | j + 1, L, i, hi => by
    let T := SDynamicsGrowth.iterS (2 * r + 1) S
    let t := apps (B (j + 1) ⬝ B (k + 1) ⬝ (T ⬝ A)) L
    obtain ⟨R₁, _, h1, _⟩ := W_peel_one r j k L
    rcases Nat.lt_or_ge i (2 * r + 6) with hlt | hge
    · have hmod : i % (2 * r + 6) = i := Nat.mod_eq_of_lt hlt
      rw [hmod]
      exact W_peel_one_delta_iff r j k L i hlt
    · have hi_eq : i = (2 * r + 6) + (i - (2 * r + 6)) := by omega
      have hmod : i % (2 * r + 6) = (i - (2 * r + 6)) % (2 * r + 6) := by
        conv => lhs; rw [hi_eq]
        rw [Nat.add_mod_left]
      have hlt2 : i - (2 * r + 6) < (2 * r + 6) * j := by
        rw [Nat.mul_succ] at hi; omega
      rw [hmod]
      conv => lhs; rw [hi_eq]
      rw [isDelta_orb_add, h1]
      exact W_peel_delta_iff r k j (R₁ ++ L) (i - (2 * r + 6)) hlt2

/-- Exact `IsDelta _ (r + 3)` characterization inside `W_stage_step r j L` (`wStageGap r j` steps):
`Δ = r + 3` occurs **iff** `2 * r + 6 ≤ i ∧ i % (2 * r + 6) = 0`! -/
theorem W_stage_delta_iff (r j : Nat) (L : List Term) :
    let T := SDynamicsGrowth.iterS (2 * r + 1) S
    let t := apps (A ⬝ B j ⬝ (T ⬝ A)) L
    ∀ i, i < wStageGap r j →
      (IsDelta t (r + 3) i ↔ 2 * r + 6 ≤ i ∧ i % (2 * r + 6) = 0) := by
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
  obtain ⟨R₁, _, hM, _⟩ := macroT r (B j ⬝ (T ⬝ A)) (B j ⬝ B (j + 1) ⬝ (T ⬝ A)) L
  have h2r7 : orb (2 * r + 7) t = apps (B j ⬝ B (j + 1) ⬝ (T ⬝ A)) (R₁ ++ L) := by
    rw [show 2 * r + 7 = 4 + (2 * r + 3) by omega, orb_add 4 (2 * r + 3), h4]; exact hM
  have sp0 : spineLen (orb 0 t) = 4 + L.length := by
    show spineLen (apps (A ⬝ B j ⬝ (T ⬝ A)) L) = 4 + L.length
    rw [spineLen_apps_add]; rfl
  have sp1 : spineLen (orb 1 t) = 4 + L.length := by rw [h1, spineLen_apps_add]; rfl
  have sp2 : spineLen (orb 2 t) = 3 + L.length := by rw [h2, spineLen_apps_add]; rfl
  have sp3 : spineLen (orb 3 t) = 4 + L.length := by rw [h3, spineLen_apps_add]; rfl
  have sp4 : spineLen (orb 4 t) = 3 + L.length := by rw [h4, spineLen_apps_add]; rfl
  have hV : spineLen (B j ⬝ B (j + 1) ⬝ (T ⬝ A)) = 4 := by
    show spineLen (B j) + 2 = 4; rw [spineLen_B_all]
  have hM_iff := macroT_delta_iff r (B j ⬝ (T ⬝ A)) (B j ⬝ B (j + 1) ⬝ (T ⬝ A)) L hV
  intro i hi
  rcases Nat.lt_or_ge i 4 with hlt4 | hge4
  · constructor
    · intro hd
      exfalso
      unfold IsDelta at hd
      match i with
      | 0 => rw [sp1, sp0] at hd; omega
      | 1 => rw [sp2, sp1] at hd; omega
      | 2 => rw [sp3, sp2] at hd; omega
      | 3 => rw [sp4, sp3] at hd; omega
      | _ + 4 => omega
    · intro ⟨hge, _⟩; exfalso; omega
  · rcases Nat.lt_or_ge i (2 * r + 7) with hlt7 | hge7
    · have hi_eq : i = 4 + (i - 4) := by omega
      have hM_i : IsDelta t (r + 3) i ↔ i - 4 = 2 * r + 2 := by
        conv => lhs; rw [hi_eq]
        rw [isDelta_orb_add, h4]
        exact hM_iff (i - 4) (by omega)
      constructor
      · intro hd
        have heq : i - 4 = 2 * r + 2 := hM_i.mp hd
        have hi26 : i = 2 * r + 6 := by omega
        rw [hi26]; exact ⟨Nat.le_refl _, Nat.mod_self _⟩
      · intro ⟨hge26, _⟩
        exact hM_i.mpr (by omega)
    · have hi_eq : i = (2 * r + 7) + (i - (2 * r + 7)) := by omega
      have hP_i : IsDelta t (r + 3) i ↔ (i - (2 * r + 7)) % (2 * r + 6) = 2 * r + 5 := by
        conv => lhs; rw [hi_eq]
        rw [isDelta_orb_add, h2r7]
        exact W_peel_delta_iff r j j (R₁ ++ L) (i - (2 * r + 7)) (by unfold wStageGap at hi; omega)
      rw [hP_i]
      have hmod_iff : (i - (2 * r + 7)) % (2 * r + 6) = 2 * r + 5 ↔ i % (2 * r + 6) = 0 := by
        have hstep : i = (2 * r + 6) + ((i - (2 * r + 7)) + 1) := by omega
        have hm1 : i % (2 * r + 6) = ((i - (2 * r + 7)) + 1) % (2 * r + 6) := by
          conv => lhs; rw [hstep]
          rw [Nat.add_mod_left]
        rw [hm1]
        have hltm : (i - (2 * r + 7)) % (2 * r + 6) < 2 * r + 6 := Nat.mod_lt _ (by omega)
        constructor
        · intro h
          rw [Nat.add_mod, h]
          exact Nat.mod_self _
        · intro h
          rw [Nat.add_mod] at h
          have h1 : 1 % (2 * r + 6) = 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1] at h
          have hle : (i - (2 * r + 7)) % (2 * r + 6) + 1 ≤ 2 * r + 6 := by omega
          rcases Nat.lt_or_eq_of_le hle with hlt' | heq'
          · rw [Nat.mod_eq_of_lt hlt'] at h; exfalso; omega
          · omega
      constructor
      · intro h; exact ⟨by omega, hmod_iff.mp h⟩
      · intro ⟨_, h⟩; exact hmod_iff.mpr h

/-- Exact `IsDelta (Wm r) (r + 3)` characterization inside stage `j` (`[wStageStep r j, wStageStep r (j + 1))`). -/
theorem Wm_delta_in_stage (r j i : Nat) (hi : i < wStageGap r j) :
    IsDelta (Wm r) (r + 3) (wStageStep r j + i) ↔
      2 * r + 6 ≤ i ∧ i % (2 * r + 6) = 0 := by
  obtain ⟨L, _, hL⟩ := Wm_orb_stage r j
  rw [isDelta_orb_add, hL]
  exact W_stage_delta_iff r j L i hi

/-- Unique stage-boundary marker time of `Wm r`:
`wMarker r j = wStageStep r (j + 1) - 1`, the last `Δ = r + 3` spike of stage `j`. -/
def wMarker (r j : Nat) : Nat := wStageStep r (j + 1) - 1

theorem wMarker_eq (r j : Nat) :
    wMarker r j = wStageStep r j + (2 * r + 6) * (j + 1) := by
  simp only [wMarker, wStageStep, wStageGap]
  rw [Nat.mul_succ]; omega

theorem wMarker_succ (r j : Nat) :
    wMarker r (j + 1) = wMarker r j + wStageGap r (j + 1) := by
  simp only [wMarker, wStageStep, wStageGap]; omega

theorem wMarker_ge (r j : Nat) : j ≤ wMarker r j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [wMarker_succ]; unfold wStageGap; omega

/-- At every `wMarker r j`, both `wMarker r j` and `wMarker r j + (2 * r + 7)` have `Δ = r + 3`. -/
theorem Wm_pair_marker_hit (r j : Nat) :
    IsDelta (Wm r) (r + 3) (wMarker r j) ∧
    IsDelta (Wm r) (r + 3) (wMarker r j + (2 * r + 7)) := by
  constructor
  · rw [wMarker_eq, Wm_delta_in_stage r j ((2 * r + 6) * (j + 1)) (by
      unfold wStageGap; rw [Nat.mul_succ]; omega)]
    exact ⟨by rw [Nat.mul_succ]; omega, Nat.mul_mod_right _ _⟩
  · have hidx : wMarker r j + (2 * r + 7) = wStageStep r (j + 1) + (2 * r + 6) := by
      unfold wMarker wStageStep wStageGap; omega
    rw [hidx, Wm_delta_in_stage r (j + 1) (2 * r + 6) (by unfold wStageGap; omega)]
    exact ⟨Nat.le_refl _, Nat.mod_self _⟩

/-- Strictly between `wMarker r j` and `wMarker r (j + 1)`, the positive-delta pair
`IsDelta (Wm r) (r + 3) n ∧ IsDelta (Wm r) (r + 3) (n + (2 * r + 7))` NEVER occurs. -/
theorem Wm_pair_marker_no_interior (r j k : Nat) (hk : 1 ≤ k)
    (hlt : wMarker r j + k < wMarker r (j + 1)) :
    ¬ (IsDelta (Wm r) (r + 3) (wMarker r j + k) ∧
       IsDelta (Wm r) (r + 3) (wMarker r j + k + (2 * r + 7))) := by
  rintro ⟨h1, h2⟩
  have h1_idx : wMarker r j + k = wStageStep r (j + 1) + (k - 1) := by
    unfold wMarker wStageStep wStageGap; omega
  have h1_lt : k - 1 < wStageGap r (j + 1) := by
    rw [wMarker_succ] at hlt; omega
  rw [h1_idx, Wm_delta_in_stage r (j + 1) (k - 1) h1_lt] at h1
  have hk_lt_last : k - 1 < (2 * r + 6) * (j + 2) := by
    rw [wMarker_succ] at hlt; unfold wStageGap at hlt; rw [Nat.mul_succ]; omega
  -- Since (2*r+6) | (k - 1) and k - 1 < (2*r+6)*(j+2), k - 1 + (2*r+7) < wStageGap r (j+1)
  have hq_le : (k - 1) / (2 * r + 6) ≤ j + 1 := by
    have hdiv : (k - 1) / (2 * r + 6) < j + 2 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [Nat.mul_comm]; exact hk_lt_last
    omega
  have hk_le : k - 1 ≤ (2 * r + 6) * (j + 1) := by
    have hmul := Nat.div_add_mod (k - 1) (2 * r + 6)
    rw [h1.2, Nat.add_zero] at hmul
    have hle := Nat.mul_le_mul_left (2 * r + 6) hq_le
    omega
  rcases Nat.lt_or_eq_of_le hk_le with hk_lt | hk_eq
  · have h2_idx : wMarker r j + k + (2 * r + 7) = wStageStep r (j + 1) + (k - 1 + (2 * r + 7)) := by
      unfold wMarker wStageStep wStageGap; omega
    have h2_lt : k - 1 + (2 * r + 7) < wStageGap r (j + 1) := by
      unfold wStageGap; omega
    rw [h2_idx, Wm_delta_in_stage r (j + 1) (k - 1 + (2 * r + 7)) h2_lt] at h2
    have hmod2 : (k - 1 + (2 * r + 7)) % (2 * r + 6) = 1 := by
      have hdiv := Nat.div_add_mod (k - 1) (2 * r + 6)
      rw [h1.2, Nat.add_zero] at hdiv
      have hrew : k - 1 + (2 * r + 7) = (2 * r + 6) * ((k - 1) / (2 * r + 6) + 1) + 1 := by
        rw [Nat.mul_succ]; omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h2_idx : wMarker r j + k + (2 * r + 7) = wStageStep r (j + 2) + 0 := by
      simp only [wMarker, wStageStep, wStageGap]; omega
    rw [h2_idx, Wm_delta_in_stage r (j + 2) 0 (by unfold wStageGap; omega)] at h2
    omega

/-- **Global Aperiodicity of `Wm r` (`Wm_not_eventually_periodic`)**:
for EVERY `r : Nat`, the parametric mod-`(r + 2)` spine-residue avoider `Wm r` does not have an
eventually periodic spine-length delta sequence. -/
theorem Wm_not_eventually_periodic (r : Nat) : ¬ EventuallyPeriodicDelta (Wm r) := by
  apply not_epd_of_pair_markers (Wm r) (r + 3) (r + 3) (2 * r + 7)
    (by omega) (by omega) (wMarker r) (wMarker_ge r)
    (Wm_pair_marker_hit r) (Wm_pair_marker_no_interior r)
  intro G
  refine ⟨G, Nat.le_refl G, ?_⟩
  rw [wMarker_succ]; unfold wStageGap
  have hmul : 6 * (G + 1) ≤ (2 * r + 6) * (G + 1) := Nat.mul_le_mul_right (G + 1) (by omega)
  omega

/-- **Global Aperiodicity of `W m` (`W_not_eventually_periodic`)**:
for EVERY `m ≥ 3`, `SDynamicsGrowth.W m` (which visits only 2 residues of `spineLen % m` forever)
never has an eventually periodic spine-length delta sequence! -/
theorem W_not_eventually_periodic {m : Nat} (_hm : 3 ≤ m) :
    ¬ EventuallyPeriodicDelta (W m) :=
  Wm_not_eventually_periodic (m - 2)

/-- For EVERY `m ≥ 3`, `spineLen (orb n (W m))` is not eventually periodic. -/
theorem W_spineLen_not_eventually_periodic {m : Nat} (hm : 3 ≤ m) :
    ¬ ∃ N p : Nat, 0 < p ∧ ∀ n, N ≤ n →
      spineLen (orb (n + p) (W m)) = spineLen (orb n (W m)) :=
  fun h => W_not_eventually_periodic hm (eventuallyPeriodicDelta_of_spineLen h)

/-! ## Summary Theorem -/

/-- **Combined High-Growth & Infinite-Family Aperiodicity Summary**:
1. The 9-leaf closed pure-`S` term `e9` (`fold = 36`, `¬ HasHnf e9`) has exact exponential
   `Δ = +2` stage-boundary gaps `32 * 2^m - 5 ≥ 2^(m + 4)`, is non-periodic, and is `≠_β` from
   both `e10` and `e11`.
2. For EVERY `m ≥ 3`, the mod-`m` spine-residue avoider `W m` is non-periodic in its spine-length
   delta sequence. -/
theorem highGrowth_summary :
    (PureS e9 ∧ leaves e9 = 9 ∧ fold e9 = 36 ∧ ¬ HasHnf e9 ∧
      (∀ m, e9SpikeTime (m + 1) - e9SpikeTime m = 32 * 2 ^ m - 5) ∧
      ¬ EventuallyPeriodicDelta e9 ∧ ¬ Convertible e9 e10 ∧ ¬ Convertible e9 e11) ∧
    (∀ m, 3 ≤ m → ¬ EventuallyPeriodicDelta (W m)) :=
  ⟨⟨e9_pure, e9_leaves, e9_fold, e9_no_hnf, fun m => (e9_exponential_gaps m).2.2.2.1,
    e9_not_eventually_periodic, e9_not_conv_e10, e9_not_conv_e11⟩,
   fun _ hm => W_not_eventually_periodic hm⟩

end SDynamicsHighGrowth
