import Ski.FireNonCollapsing
open Term

/-!
# Pure-`S` Combinatory Dynamics: 12-Leaf Non-Periodic & `spineLen % 3`-Avoiding Witness `w12`

This module resolves both combinatory-dynamics targets via a single 12-leaf closed pure-`S`
hnf-less (`fold = 36`) term:

  `w12 := S ⬝ A ⬝ S ⬝ A`,  where `A := S ⬝ (S ⬝ S) ⬝ (S ⬝ S)` (5 leaves; `leaves w12 = 12`).

1. **Refutation of Higher-Period `spineLen % m` Universality (`m = 3, 6`)**:
   * `FireUnbounded.spine_len_parity_both` proved that every closed pure-`S` `fold = 36` head run
     hits both residues of `spineLen (orb n t) % 2`.
   * Here we prove that this **fails for `m = 3`**:
     - `w12_avoids_mod3`: `∀ n, spineLen (orb n w12) % 3 ≠ 2`.
     - `w12_avoids_mod6`: `∀ n, spineLen (orb n w12) % 6 ≠ 2 ∧ spineLen (orb n w12) % 6 ≠ 5`.
     - `w12_avoids_mod3_all_residues`: for **every** residue `r : Fin 3`, padding `w12` by `0, 1, 2`
       frozen `S` arguments gives a closed pure-`S` `fold = 36` term (of size `≤ 14`) avoiding `r`
       forever.
     - `spineMod3Aut_has_non_collapsing_eternal`: the 3-state left-only cyclic automaton
       `spineMod3Aut` (`eval t = spineLen t % 3`) admits a **non-collapsing eternal `fold = 36`
       witness** for every target `r : Fin 3`.

2. **12-Leaf Non-Periodic Head-Reduction Orbit (Beating 13-Leaf `t13`)**:
   * `w12` executes an exact quadratic-period counter recurrence: starting from `State 1 L₁` at step
     `12` (`|L₁| = 3`), stage `k ≥ 1` runs in exactly `11 + 10 * k` head steps from `State k L`
     to `State (k + 1) L'` (`|L'| = |L| + 3 * (k + 1)`), where `State k L = apps (A ⬝ B k ⬝ (S ⬝ A)) L`
     and `B 0 = A`, `B (k + 1) = S ⬝ S ⬝ B k`.
   * The spike-plateau event `IsStageStart w12 n` (`spineLen (orb (n + 1) w12) = spineLen (orb n w12)`
     and `spineLen (orb n w12) = spineLen (orb (n - 1) w12) + 4`) occurs for `n ≥ 12` **if and only
     if** `n = stageStep m`, whose consecutive gaps `11 + 10 * (m + 1)` diverge to `∞`.
   * **`w12_not_eventually_periodic`**: the spine-length delta sequence of `w12` is **not eventually
     periodic** (improving the smallest proven non-periodic closed pure-`S` head-reduction orbit from
     13-leaf `t13` down to 12-leaf `w12`).
-/

namespace SDynamics

open HnfS HnfSound Univwild FireSemidec FireDecidable FireUnbounded FireTwoState FireTwoStateComplete FireNonCollapsing
open HeadRec (apps apps_snoc steps_apps)
open ParityStack (Hd)

/-! ## Section 1: The 12-Leaf Witness `w12` and Its `B k` / `State k L` Families -/

/-- The 5-leaf building block `A = S (S S) (S S)`. -/
def A : Term := S ⬝ (S ⬝ S) ⬝ (S ⬝ S)

/-- The 12-leaf witness `w12 = S (S (S S) (S S)) S (S (S S) (S S))`. -/
def w12 : Term := S ⬝ A ⬝ S ⬝ A

/-- Counter tower `B 0 = A`, `B (k + 1) = S ⬝ S ⬝ B k`. -/
def B : Nat → Term
  | 0 => A
  | k + 1 => S ⬝ S ⬝ B k

/-- Stage-`k` active head with frozen right-argument log `L`:
`State k L = apps (A ⬝ B k ⬝ (S ⬝ A)) L`. -/
def State (k : Nat) (L : List Term) : Term :=
  apps (A ⬝ B k ⬝ (S ⬝ A)) L

theorem A_pure : PureS A := .app (.app .S (.app .S .S)) (.app .S .S)

theorem w12_pure : PureS w12 := .app (.app (.app .S A_pure) .S) A_pure

theorem w12_leaves : leaves w12 = 12 := rfl

theorem w12_fold : fold w12 = 36 := by decide +kernel

theorem B_pure : ∀ k : Nat, PureS (B k)
  | 0 => A_pure
  | k + 1 => .app (.app .S .S) (B_pure k)

theorem spineLen_B : ∀ k : Nat, spineLen (B k) = 2
  | 0 => rfl
  | _ + 1 => rfl

/-! ## Section 2: Exact 6-Step Macro, 11-Step Stage Entry, and 10-Step Counter Peel -/

/-- Exact 6-step macro on `apps (S ⬝ A ⬝ y ⬝ x) L`:
- lands at `apps (y ⬝ x) (y' :: x' :: L)` where `y' = x ⬝ (S ⬝ S ⬝ x) ⬝ (y ⬝ x)` and `x' = x ⬝ (y ⬝ x) ⬝ y'`;
- visits spine lengths `L.length + [3, 4, 4, 3, 4, 3]` at steps `0..5`. -/
theorem macro6 {y x : Term} {L : List Term} (hp : PureS (apps (S ⬝ A ⬝ y ⬝ x) L)) :
    let t := apps (S ⬝ A ⬝ y ⬝ x) L
    let y' := x ⬝ (S ⬝ S ⬝ x) ⬝ (y ⬝ x)
    let x' := x ⬝ (y ⬝ x) ⬝ y'
    orb 6 t = apps (y ⬝ x) (y' :: x' :: L) ∧
    spineLen (orb 0 t) = 3 + L.length ∧
    spineLen (orb 1 t) = 4 + L.length ∧
    spineLen (orb 2 t) = 4 + L.length ∧
    spineLen (orb 3 t) = 3 + L.length ∧
    spineLen (orb 4 t) = 4 + L.length ∧
    spineLen (orb 5 t) = 3 + L.length := by
  intro t y' x'
  have h1 : orb 1 t = apps (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ x ⬝ (y ⬝ x)) L :=
    orb_one_S_apps hp
  have hp1 : PureS (orb 1 t) := orb_pure hp 1
  have h2 : orb 2 t = apps (S ⬝ S ⬝ x ⬝ (S ⬝ S ⬝ x) ⬝ (y ⬝ x)) L := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add, h1]
    exact orb_one_S_apps (h1 ▸ hp1) (L := (y ⬝ x) :: L)
  have hp2 : PureS (orb 2 t) := orb_pure hp 2
  have h3 : orb 3 t = apps (S ⬝ (S ⬝ S ⬝ x) ⬝ (x ⬝ (S ⬝ S ⬝ x)) ⬝ (y ⬝ x)) L := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add, h2]
    exact orb_one_S_apps (h2 ▸ hp2) (L := (y ⬝ x) :: L)
  have hp3 : PureS (orb 3 t) := orb_pure hp 3
  have h4 : orb 4 t = apps (S ⬝ S ⬝ x ⬝ (y ⬝ x) ⬝ y') L := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add, h3]
    exact orb_one_S_apps (h3 ▸ hp3) (L := L)
  have hp4 : PureS (orb 4 t) := orb_pure hp 4
  have h5 : orb 5 t = apps (S ⬝ (y ⬝ x) ⬝ (x ⬝ (y ⬝ x)) ⬝ y') L := by
    rw [show (5 : Nat) = 4 + 1 from rfl, orb_add, h4]
    exact orb_one_S_apps (h4 ▸ hp4) (L := y' :: L)
  have hp5 : PureS (orb 5 t) := orb_pure hp 5
  have h6 : orb 6 t = apps (y ⬝ x) (y' :: x' :: L) := by
    rw [show (6 : Nat) = 5 + 1 from rfl, orb_add, h5]
    exact orb_one_S_apps (h5 ▸ hp5) (L := L)
  refine ⟨h6, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show spineLen (apps (S ⬝ A ⬝ y ⬝ x) L) = 3 + L.length; rw [spineLen_apps]; rfl
  · rw [h1, spineLen_apps]; rfl
  · rw [h2, spineLen_apps]; rfl
  · rw [h3, spineLen_apps]; rfl
  · rw [h4, spineLen_apps]; rfl
  · rw [h5, spineLen_apps]; rfl

/-- Exact 12-step initialization of `w12`: reaches `State 1 L₁` with `L₁.length = 3`,
with `spineLen % 3 ≠ 2` at steps `0..11`, and `spineLen (orb 11 w12) = 3`. -/
theorem w12_init12 :
    ∃ L₁ : List Term, L₁.length = 3 ∧ orb 12 w12 = State 1 L₁ ∧
      (∀ j < 12, spineLen (orb j w12) % 3 ≠ 2) ∧
      spineLen (orb 11 w12) = 3 := by
  have hm1 := macro6 (y := S) (x := A) (L := []) w12_pure
  obtain ⟨h6, hs0, hs1, hs2, hs3, hs4, hs5⟩ := hm1
  have hp6 : PureS (orb 6 w12) := orb_pure w12_pure 6
  let y₁ := A ⬝ (S ⬝ S ⬝ A) ⬝ (S ⬝ A)
  let x₁ := A ⬝ (S ⬝ A) ⬝ y₁
  have h6' : orb 6 w12 = apps (S ⬝ A ⬝ y₁ ⬝ x₁) [] := h6
  have hm2 := macro6 (y := y₁) (x := x₁) (L := []) (h6' ▸ hp6)
  obtain ⟨h12_rel, hs6, hs7, hs8, hs9, hs10, hs11⟩ := hm2
  have hstep : ∀ j : Nat, orb (6 + j) w12 = orb j (apps (S ⬝ A ⬝ y₁ ⬝ x₁) []) := by
    intro j; rw [orb_add, h6']
  let y₂ := x₁ ⬝ (S ⬝ S ⬝ x₁) ⬝ (y₁ ⬝ x₁)
  let x₂ := x₁ ⬝ (y₁ ⬝ x₁) ⬝ y₂
  refine ⟨[x₁, y₂, x₂], rfl, ?_, ?_, ?_⟩
  · show orb (6 + 6) w12 = State 1 [x₁, y₂, x₂]
    rw [hstep 6, h12_rel]
    rfl
  · intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
        j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change spineLen (orb 0 (apps (S ⬝ A ⬝ S ⬝ A) [])) % 3 ≠ 2; rw [hs0]; decide
    · change spineLen (orb 1 (apps (S ⬝ A ⬝ S ⬝ A) [])) % 3 ≠ 2; rw [hs1]; decide
    · change spineLen (orb 2 (apps (S ⬝ A ⬝ S ⬝ A) [])) % 3 ≠ 2; rw [hs2]; decide
    · change spineLen (orb 3 (apps (S ⬝ A ⬝ S ⬝ A) [])) % 3 ≠ 2; rw [hs3]; decide
    · change spineLen (orb 4 (apps (S ⬝ A ⬝ S ⬝ A) [])) % 3 ≠ 2; rw [hs4]; decide
    · change spineLen (orb 5 (apps (S ⬝ A ⬝ S ⬝ A) [])) % 3 ≠ 2; rw [hs5]; decide
    · rw [show (6 : Nat) = 6 + 0 from rfl, hstep 0, hs6]; decide
    · rw [show (7 : Nat) = 6 + 1 from rfl, hstep 1, hs7]; decide
    · rw [show (8 : Nat) = 6 + 2 from rfl, hstep 2, hs8]; decide
    · rw [show (9 : Nat) = 6 + 3 from rfl, hstep 3, hs9]; decide
    · rw [show (10 : Nat) = 6 + 4 from rfl, hstep 4, hs10]; decide
    · rw [show (11 : Nat) = 6 + 5 from rfl, hstep 5, hs11]; decide
  · rw [show (11 : Nat) = 6 + 5 from rfl, hstep 5, hs11]; rfl

/-- Exact 11-step transition from `State k L` to `apps (B k ⬝ B (k + 1) ⬝ (S ⬝ A)) L'`:
- `L'.length = L.length + 3`;
- at every `j < 11`, `spineLen (orb j (State k L)) ∈ {3 + L.length, 4 + L.length}`;
- `spineLen (orb 0) = 4 + L.length`, `spineLen (orb 1) = 4 + L.length`, `spineLen (orb 10) = 3 + L.length`;
- for `1 ≤ j < 11`, `spineLen (orb j) ≤ spineLen (orb (j - 1)) + 1` (no `+4` jump inside). -/
theorem state_step11 (k : Nat) {L : List Term} (hp : PureS (State k L)) :
    ∃ L' : List Term, L'.length = L.length + 3 ∧
      orb 11 (State k L) = apps (B k ⬝ B (k + 1) ⬝ (S ⬝ A)) L' ∧
      (∀ j < 11, spineLen (orb j (State k L)) = 3 + L.length ∨
        spineLen (orb j (State k L)) = 4 + L.length) ∧
      spineLen (orb 0 (State k L)) = 4 + L.length ∧
      spineLen (orb 1 (State k L)) = 4 + L.length ∧
      spineLen (orb 10 (State k L)) = 3 + L.length ∧
      (∀ j, 1 ≤ j → j < 11 → spineLen (orb j (State k L)) ≤ spineLen (orb (j - 1) (State k L)) + 1) := by
  let t := State k L
  have h1 : orb 1 t = apps (S ⬝ S ⬝ B k ⬝ B (k + 1) ⬝ (S ⬝ A)) L :=
    orb_one_S_apps hp (L := (S ⬝ A) :: L)
  have hp1 : PureS (orb 1 t) := orb_pure hp 1
  have h2 : orb 2 t = apps (S ⬝ B (k + 1) ⬝ (B k ⬝ B (k + 1)) ⬝ (S ⬝ A)) L := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add, h1]
    exact orb_one_S_apps (h1 ▸ hp1) (L := (S ⬝ A) :: L)
  have hp2 : PureS (orb 2 t) := orb_pure hp 2
  let Y := B k ⬝ B (k + 1) ⬝ (S ⬝ A)
  have h3 : orb 3 t = apps (S ⬝ S ⬝ B k ⬝ (S ⬝ A) ⬝ Y) L := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add, h2]
    exact orb_one_S_apps (h2 ▸ hp2) (L := L)
  have hp3 : PureS (orb 3 t) := orb_pure hp 3
  have h4 : orb 4 t = apps (S ⬝ (S ⬝ A) ⬝ (B k ⬝ (S ⬝ A)) ⬝ Y) L := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add, h3]
    exact orb_one_S_apps (h3 ▸ hp3) (L := Y :: L)
  have hp4 : PureS (orb 4 t) := orb_pure hp 4
  let X := B k ⬝ (S ⬝ A) ⬝ Y
  have h5 : orb 5 t = apps (S ⬝ A ⬝ Y ⬝ X) L := by
    rw [show (5 : Nat) = 4 + 1 from rfl, orb_add, h4]
    exact orb_one_S_apps (h4 ▸ hp4) (L := L)
  have hp5 : PureS (orb 5 t) := orb_pure hp 5
  have hm := macro6 (y := Y) (x := X) (L := L) (h5 ▸ hp5)
  obtain ⟨h11_rel, hs5, hs6, hs7, hs8, hs9, hs10⟩ := hm
  have hstep : ∀ j : Nat, orb (5 + j) t = orb j (apps (S ⬝ A ⬝ Y ⬝ X) L) := by
    intro j; rw [orb_add, h5]
  have hs0 : spineLen (orb 0 t) = 4 + L.length := by
    show spineLen (apps (A ⬝ B k ⬝ (S ⬝ A)) L) = 4 + L.length; rw [spineLen_apps]; rfl
  have hs1 : spineLen (orb 1 t) = 4 + L.length := by rw [h1, spineLen_apps]; rfl
  have hs2 : spineLen (orb 2 t) = 3 + L.length := by rw [h2, spineLen_apps]; rfl
  have hs3 : spineLen (orb 3 t) = 4 + L.length := by rw [h3, spineLen_apps]; rfl
  have hs4 : spineLen (orb 4 t) = 3 + L.length := by rw [h4, spineLen_apps]; rfl
  have hs5' : spineLen (orb 5 t) = 3 + L.length := by rw [show (5 : Nat) = 5 + 0 from rfl, hstep 0, hs5]
  have hs6' : spineLen (orb 6 t) = 4 + L.length := by rw [show (6 : Nat) = 5 + 1 from rfl, hstep 1, hs6]
  have hs7' : spineLen (orb 7 t) = 4 + L.length := by rw [show (7 : Nat) = 5 + 2 from rfl, hstep 2, hs7]
  have hs8' : spineLen (orb 8 t) = 3 + L.length := by rw [show (8 : Nat) = 5 + 3 from rfl, hstep 3, hs8]
  have hs9' : spineLen (orb 9 t) = 4 + L.length := by rw [show (9 : Nat) = 5 + 4 from rfl, hstep 4, hs9]
  have hs10' : spineLen (orb 10 t) = 3 + L.length := by rw [show (10 : Nat) = 5 + 5 from rfl, hstep 5, hs10]
  let Y' := X ⬝ (S ⬝ S ⬝ X) ⬝ (Y ⬝ X)
  let X' := X ⬝ (Y ⬝ X) ⬝ Y'
  refine ⟨X :: Y' :: X' :: L, by simp, ?_, ?_, hs0, hs1, hs10', ?_⟩
  · show orb (5 + 6) t = apps (B k ⬝ B (k + 1) ⬝ (S ⬝ A)) (X :: Y' :: X' :: L)
    rw [hstep 6, h11_rel]; rfl
  · intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
        j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr hs0
    · exact .inr hs1
    · exact .inl hs2
    · exact .inr hs3
    · exact .inl hs4
    · exact .inl hs5'
    · exact .inr hs6'
    · exact .inr hs7'
    · exact .inl hs8'
    · exact .inr hs9'
    · exact .inl hs10'
  · intro j hj1 hj2
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
        j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change spineLen (orb 1 t) ≤ spineLen (orb 0 t) + 1; rw [hs1, hs0]; omega
    · change spineLen (orb 2 t) ≤ spineLen (orb 1 t) + 1; rw [hs2, hs1]; omega
    · change spineLen (orb 3 t) ≤ spineLen (orb 2 t) + 1; rw [hs3, hs2]; omega
    · change spineLen (orb 4 t) ≤ spineLen (orb 3 t) + 1; rw [hs4, hs3]; omega
    · change spineLen (orb 5 t) ≤ spineLen (orb 4 t) + 1; rw [hs5', hs4]; omega
    · change spineLen (orb 6 t) ≤ spineLen (orb 5 t) + 1; rw [hs6', hs5']; omega
    · change spineLen (orb 7 t) ≤ spineLen (orb 6 t) + 1; rw [hs7', hs6']; omega
    · change spineLen (orb 8 t) ≤ spineLen (orb 7 t) + 1; rw [hs8', hs7']; omega
    · change spineLen (orb 9 t) ≤ spineLen (orb 8 t) + 1; rw [hs9', hs8']; omega
    · change spineLen (orb 10 t) ≤ spineLen (orb 9 t) + 1; rw [hs10', hs9']; omega

/-- Exact 10-step counter peel from `apps (B (j + 1) ⬝ B (m + 1) ⬝ (S ⬝ A)) L` to
`apps (B j ⬝ B (m + 1) ⬝ (S ⬝ A)) L'`:
- `L'.length = L.length + 3`;
- at every `i < 10`, `spineLen (orb i) ∈ {3 + L.length, 4 + L.length}`;
- `spineLen (orb 0) = 4 + L.length`, `spineLen (orb 1) = 3 + L.length`, `spineLen (orb 9) = 3 + L.length`;
- for `1 ≤ i < 10`, `spineLen (orb i) ≤ spineLen (orb (i - 1)) + 1`. -/
theorem peel_step10 (j m : Nat) {L : List Term}
    (hp : PureS (apps (B (j + 1) ⬝ B (m + 1) ⬝ (S ⬝ A)) L)) :
    let t := apps (B (j + 1) ⬝ B (m + 1) ⬝ (S ⬝ A)) L
    ∃ L' : List Term, L'.length = L.length + 3 ∧
      orb 10 t = apps (B j ⬝ B (m + 1) ⬝ (S ⬝ A)) L' ∧
      (∀ i < 10, spineLen (orb i t) = 3 + L.length ∨ spineLen (orb i t) = 4 + L.length) ∧
      spineLen (orb 0 t) = 4 + L.length ∧
      spineLen (orb 1 t) = 3 + L.length ∧
      spineLen (orb 9 t) = 3 + L.length ∧
      (∀ i, 1 ≤ i → i < 10 → spineLen (orb i t) ≤ spineLen (orb (i - 1) t) + 1) := by
  intro t
  have h1 : orb 1 t = apps (S ⬝ B (m + 1) ⬝ (B j ⬝ B (m + 1)) ⬝ (S ⬝ A)) L :=
    orb_one_S_apps hp (L := (S ⬝ A) :: L)
  have hp1 : PureS (orb 1 t) := orb_pure hp 1
  let Y := B j ⬝ B (m + 1) ⬝ (S ⬝ A)
  have h2 : orb 2 t = apps (S ⬝ S ⬝ B m ⬝ (S ⬝ A) ⬝ Y) L := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add, h1]
    exact orb_one_S_apps (h1 ▸ hp1) (L := L)
  have hp2 : PureS (orb 2 t) := orb_pure hp 2
  have h3 : orb 3 t = apps (S ⬝ (S ⬝ A) ⬝ (B m ⬝ (S ⬝ A)) ⬝ Y) L := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add, h2]
    exact orb_one_S_apps (h2 ▸ hp2) (L := Y :: L)
  have hp3 : PureS (orb 3 t) := orb_pure hp 3
  let X := B m ⬝ (S ⬝ A) ⬝ Y
  have h4 : orb 4 t = apps (S ⬝ A ⬝ Y ⬝ X) L := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add, h3]
    exact orb_one_S_apps (h3 ▸ hp3) (L := L)
  have hp4 : PureS (orb 4 t) := orb_pure hp 4
  have hm := macro6 (y := Y) (x := X) (L := L) (h4 ▸ hp4)
  obtain ⟨h10_rel, hs4, hs5, hs6, hs7, hs8, hs9⟩ := hm
  have hstep : ∀ i : Nat, orb (4 + i) t = orb i (apps (S ⬝ A ⬝ Y ⬝ X) L) := by
    intro i; rw [orb_add, h4]
  have hs0 : spineLen (orb 0 t) = 4 + L.length := by
    show spineLen (apps (S ⬝ S ⬝ B j ⬝ B (m + 1) ⬝ (S ⬝ A)) L) = 4 + L.length
    rw [spineLen_apps]; rfl
  have hs1 : spineLen (orb 1 t) = 3 + L.length := by rw [h1, spineLen_apps]; rfl
  have hs2 : spineLen (orb 2 t) = 4 + L.length := by rw [h2, spineLen_apps]; rfl
  have hs3 : spineLen (orb 3 t) = 3 + L.length := by rw [h3, spineLen_apps]; rfl
  have hs4' : spineLen (orb 4 t) = 3 + L.length := by rw [show (4 : Nat) = 4 + 0 from rfl, hstep 0, hs4]
  have hs5' : spineLen (orb 5 t) = 4 + L.length := by rw [show (5 : Nat) = 4 + 1 from rfl, hstep 1, hs5]
  have hs6' : spineLen (orb 6 t) = 4 + L.length := by rw [show (6 : Nat) = 4 + 2 from rfl, hstep 2, hs6]
  have hs7' : spineLen (orb 7 t) = 3 + L.length := by rw [show (7 : Nat) = 4 + 3 from rfl, hstep 3, hs7]
  have hs8' : spineLen (orb 8 t) = 4 + L.length := by rw [show (8 : Nat) = 4 + 4 from rfl, hstep 4, hs8]
  have hs9' : spineLen (orb 9 t) = 3 + L.length := by rw [show (9 : Nat) = 4 + 5 from rfl, hstep 5, hs9]
  let Y' := X ⬝ (S ⬝ S ⬝ X) ⬝ (Y ⬝ X)
  let X' := X ⬝ (Y ⬝ X) ⬝ Y'
  refine ⟨X :: Y' :: X' :: L, by simp, ?_, ?_, hs0, hs1, hs9', ?_⟩
  · show orb (4 + 6) t = apps (B j ⬝ B (m + 1) ⬝ (S ⬝ A)) (X :: Y' :: X' :: L)
    rw [hstep 6, h10_rel]; rfl
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr hs0
    · exact .inl hs1
    · exact .inr hs2
    · exact .inl hs3
    · exact .inl hs4'
    · exact .inr hs5'
    · exact .inr hs6'
    · exact .inl hs7'
    · exact .inr hs8'
    · exact .inl hs9'
  · intro i hi1 hi2
    have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change spineLen (orb 1 t) ≤ spineLen (orb 0 t) + 1; rw [hs1, hs0]; omega
    · change spineLen (orb 2 t) ≤ spineLen (orb 1 t) + 1; rw [hs2, hs1]; omega
    · change spineLen (orb 3 t) ≤ spineLen (orb 2 t) + 1; rw [hs3, hs2]; omega
    · change spineLen (orb 4 t) ≤ spineLen (orb 3 t) + 1; rw [hs4', hs3]; omega
    · change spineLen (orb 5 t) ≤ spineLen (orb 4 t) + 1; rw [hs5', hs4']; omega
    · change spineLen (orb 6 t) ≤ spineLen (orb 5 t) + 1; rw [hs6', hs5']; omega
    · change spineLen (orb 7 t) ≤ spineLen (orb 6 t) + 1; rw [hs7', hs6']; omega
    · change spineLen (orb 8 t) ≤ spineLen (orb 7 t) + 1; rw [hs8', hs7']; omega
    · change spineLen (orb 9 t) ≤ spineLen (orb 8 t) + 1; rw [hs9', hs8']; omega

/-- Peeling `j` layers of `B` takes `10 * j` steps, increases `L.length` by `3 * j`, preserves
`spineLen % 3 ≠ 2` when `L.length % 3 = 0`, and never triggers a spike-plateau event inside. -/
theorem peel_all (j m : Nat) :
    ∀ {L : List Term}, PureS (apps (B j ⬝ B (m + 1) ⬝ (S ⬝ A)) L) → L.length % 3 = 0 →
      let t := apps (B j ⬝ B (m + 1) ⬝ (S ⬝ A)) L
      ∃ L' : List Term, L'.length = L.length + 3 * j ∧
        orb (10 * j) t = State (m + 1) L' ∧
        (∀ i < 10 * j, spineLen (orb i t) % 3 ≠ 2) ∧
        (0 < j → spineLen (orb (10 * j - 1) t) = L'.length) ∧
        (∀ i < 10 * j,
          ¬ (spineLen (orb (i + 1) t) = spineLen (orb i t) ∧
            (0 < i → spineLen (orb i t) = spineLen (orb (i - 1) t) + 4))) := by
  induction j with
  | zero =>
    intro L _ _
    exact ⟨L, by simp, rfl, fun i hi => absurd hi (by omega), fun h => absurd h (by omega),
      fun i hi => absurd hi (by omega)⟩
  | succ j ih =>
    intro L hp hL3
    let t := apps (B (j + 1) ⬝ B (m + 1) ⬝ (S ⬝ A)) L
    obtain ⟨L₁, hL₁len, h10, hsp10, hs0, hs1, hs9, hnojump⟩ := peel_step10 j m hp
    have hp10 : PureS (apps (B j ⬝ B (m + 1) ⬝ (S ⬝ A)) L₁) := h10 ▸ orb_pure hp 10
    have hL₁3 : L₁.length % 3 = 0 := by omega
    obtain ⟨L', hL'len, hrest, hsp_rest, hlast_rest, hnp_rest⟩ := ih hp10 hL₁3
    refine ⟨L', by omega, ?_, ?_, ?_, ?_⟩
    · rw [show 10 * (j + 1) = 10 + 10 * j from by omega, orb_add, h10]
      exact hrest
    · intro i hi
      rcases Nat.lt_or_ge i 10 with hlt | hge
      · rcases hsp10 i hlt with h | h <;> omega
      · have hsplit : i = 10 + (i - 10) := by omega
        rw [hsplit, orb_add, h10]
        exact hsp_rest (i - 10) (by omega)
    · intro _
      cases j with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero] at hL'len ⊢
        rw [show (10 * 1 - 1 : Nat) = 9 from rfl, hs9]
        omega
      | succ j' =>
        have hsplit : 10 * (j' + 1 + 1) - 1 = 10 + (10 * (j' + 1) - 1) := by omega
        rw [hsplit, orb_add, h10]
        exact hlast_rest (by omega)
    · intro i hi ⟨heq, hjump⟩
      rcases Nat.lt_or_ge i 10 with hlt | hge
      · cases i with
        | zero => rw [hs0, hs1] at heq; omega
        | succ i' =>
          have hj := hjump (by omega)
          have hle := hnojump (i' + 1) (by omega) hlt
          omega
      · have hsplit : i = 10 + (i - 10) := by omega
        have hsplit1 : i + 1 = 10 + (i - 10 + 1) := by omega
        have heq' : spineLen (orb (i - 10 + 1) (apps (B j ⬝ B (m + 1) ⬝ (S ⬝ A)) L₁)) =
            spineLen (orb (i - 10) (apps (B j ⬝ B (m + 1) ⬝ (S ⬝ A)) L₁)) := by
          rw [← h10, ← orb_add, ← orb_add, ← hsplit1, ← hsplit]; exact heq
        refine hnp_rest (i - 10) (by omega) ⟨heq', fun hpos => ?_⟩
        have hsplitm : i - 1 = 10 + (i - 10 - 1) := by omega
        have hj := hjump (by omega)
        rw [← h10, ← orb_add, ← orb_add, ← hsplit, ← hsplitm]; exact hj

/-- Complete stage `k ≥ 1` transition: `State k L` reaches `State (k + 1) L'` in `11 + 10 * k`
steps with `L'.length = L.length + 3 * (k + 1)`, avoiding `2 mod 3` at every step, ending with
`spineLen (orb (11 + 10 * k - 1)) = L'.length`, and triggering NO spike-plateau event at any
interior step `1 ≤ i < 11 + 10 * k`. -/
theorem w12_stage (k : Nat) (hk : 1 ≤ k) {L : List Term} (hp : PureS (State k L))
    (hL3 : L.length % 3 = 0) :
    ∃ L' : List Term, L'.length = L.length + 3 * (k + 1) ∧
      orb (11 + 10 * k) (State k L) = State (k + 1) L' ∧
      (∀ i < 11 + 10 * k, spineLen (orb i (State k L)) % 3 ≠ 2) ∧
      spineLen (orb 0 (State k L)) = 4 + L.length ∧
      spineLen (orb 1 (State k L)) = 4 + L.length ∧
      spineLen (orb (11 + 10 * k - 1) (State k L)) = L'.length ∧
      (∀ i, 1 ≤ i → i < 11 + 10 * k →
        ¬ (spineLen (orb (i + 1) (State k L)) = spineLen (orb i (State k L)) ∧
          spineLen (orb i (State k L)) = spineLen (orb (i - 1) (State k L)) + 4)) := by
  obtain ⟨L₁, hL₁len, h11, hsp11, hs0, hs1, hs10, hnojump11⟩ := state_step11 k hp
  have hp11 : PureS (apps (B k ⬝ B (k + 1) ⬝ (S ⬝ A)) L₁) := h11 ▸ orb_pure hp 11
  have hL₁3 : L₁.length % 3 = 0 := by omega
  obtain ⟨L', hL'len, hpeel, hsp_peel, hlast_peel, hnp_peel⟩ := peel_all k k hp11 hL₁3
  refine ⟨L', by omega, ?_, ?_, hs0, hs1, ?_, ?_⟩
  · rw [orb_add, h11]; exact hpeel
  · intro i hi
    rcases Nat.lt_or_ge i 11 with hlt | hge
    · rcases hsp11 i hlt with h | h <;> omega
    · have hsplit : i = 11 + (i - 11) := by omega
      rw [hsplit, orb_add, h11]
      exact hsp_peel (i - 11) (by omega)
  · have hsplit : 11 + 10 * k - 1 = 11 + (10 * k - 1) := by omega
    rw [hsplit, orb_add, h11]
    exact hlast_peel (by omega)
  · intro i hi1 hi2 ⟨heq, hjump⟩
    rcases Nat.lt_or_ge i 11 with hlt | hge
    · have hle := hnojump11 i hi1 hlt
      omega
    · have hsplit : i = 11 + (i - 11) := by omega
      have hsplit1 : i + 1 = 11 + (i - 11 + 1) := by omega
      have heq' : spineLen (orb (i - 11 + 1) (apps (B k ⬝ B (k + 1) ⬝ (S ⬝ A)) L₁)) =
          spineLen (orb (i - 11) (apps (B k ⬝ B (k + 1) ⬝ (S ⬝ A)) L₁)) := by
        rw [← h11, ← orb_add, ← orb_add, ← hsplit1, ← hsplit]; exact heq
      refine hnp_peel (i - 11) (by omega) ⟨heq', fun hpos => ?_⟩
      have hsplitm : i - 1 = 11 + (i - 11 - 1) := by omega
      rw [← h11, ← orb_add, ← orb_add, ← hsplit, ← hsplitm]; exact hjump

/-! ## Section 3: Global Stage Schedule & Target 1 (`spineLen % 3`, `spineLen % 6`, `spineMod3Aut`) -/

/-- Exact starting step of stage `m + 1` in the head-reduction orbit of `w12`:
`stageStep 0 = 12`, `stageStep (m + 1) = stageStep m + (11 + 10 * (m + 1))`. -/
def stageStep : Nat → Nat
  | 0 => 12
  | m + 1 => stageStep m + (11 + 10 * (m + 1))

theorem stageStep_ge_12 : ∀ m : Nat, 12 ≤ stageStep m
  | 0 => Nat.le_refl 12
  | m + 1 => by simp only [stageStep]; have := stageStep_ge_12 m; omega

theorem stageStep_strict_mono : ∀ {a b : Nat}, a < b → stageStep a < stageStep b := by
  intro a b h
  induction h with
  | refl => simp only [stageStep]; omega
  | step _ ih => simp only [stageStep]; omega

/-- At every `m : Nat`, `orb (stageStep m) w12 = State (m + 1) L` with `L.length % 3 = 0`,
`spineLen (orb (stageStep m - 1) w12) = L.length`, `spineLen (orb (stageStep m) w12) = 4 + L.length`,
`spineLen (orb (stageStep m + 1) w12) = 4 + L.length`, and every step `< stageStep m` avoids `2 mod 3`. -/
theorem w12_at_stage : ∀ m : Nat,
    ∃ L : List Term, L.length % 3 = 0 ∧
      orb (stageStep m) w12 = State (m + 1) L ∧
      spineLen (orb (stageStep m - 1) w12) = L.length ∧
      spineLen (orb (stageStep m) w12) = 4 + L.length ∧
      spineLen (orb (stageStep m + 1) w12) = 4 + L.length ∧
      (∀ n < stageStep m, spineLen (orb n w12) % 3 ≠ 2) := by
  intro m
  induction m with
  | zero =>
    obtain ⟨L₁, hlen, h12, havoid, hs11⟩ := w12_init12
    have hp12 : PureS (State 1 L₁) := h12 ▸ orb_pure w12_pure 12
    obtain ⟨_, _, _, _, hs0, hs1, _, _⟩ := w12_stage 1 (Nat.le_refl 1) hp12 (by omega)
    refine ⟨L₁, by omega, h12, by rw [show stageStep 0 - 1 = 11 from rfl, hs11, hlen], ?_, ?_, havoid⟩
    · show spineLen (orb 12 w12) = 4 + L₁.length
      rw [h12]; exact hs0
    · show spineLen (orb (12 + 1) w12) = 4 + L₁.length
      rw [orb_add, h12]; exact hs1
  | succ m ih =>
    obtain ⟨L, hL3, hm_eq, _, _, _, havoid⟩ := ih
    have hpm : PureS (State (m + 1) L) := hm_eq ▸ orb_pure w12_pure (stageStep m)
    obtain ⟨L', hL'len, hnext, hsp_stage, _, _, hlast, _⟩ :=
      w12_stage (m + 1) (by omega) hpm hL3
    have hL'3 : L'.length % 3 = 0 := by omega
    have hnext_eq : orb (stageStep (m + 1)) w12 = State (m + 2) L' := by
      simp only [stageStep]; rw [orb_add, hm_eq]; exact hnext
    have hp_next : PureS (State (m + 2) L') := hnext_eq ▸ orb_pure w12_pure (stageStep (m + 1))
    obtain ⟨_, _, _, _, hs0', hs1', _, _⟩ := w12_stage (m + 2) (by omega) hp_next hL'3
    refine ⟨L', hL'3, hnext_eq, ?_, ?_, ?_, ?_⟩
    · have hsplit : stageStep (m + 1) - 1 = stageStep m + (11 + 10 * (m + 1) - 1) := by
        simp only [stageStep]; omega
      rw [hsplit, orb_add, hm_eq]
      exact hlast
    · rw [hnext_eq]; exact hs0'
    · rw [orb_add, hnext_eq]; exact hs1'
    · intro n hn
      rcases Nat.lt_or_ge n (stageStep m) with hlt | hge
      · exact havoid n hlt
      · have hsplit : n = stageStep m + (n - stageStep m) := by omega
        rw [hsplit, orb_add, hm_eq]
        exact hsp_stage (n - stageStep m) (by simp only [stageStep] at hn; omega)

/-- **Target 1 Headline Theorem**: the 12-leaf closed pure-`S` `fold = 36` term `w12` NEVER hits
`spineLen (orb n w12) % 3 = 2` at any step `n : Nat`. -/
theorem w12_avoids_mod3 : ∀ n : Nat, spineLen (orb n w12) % 3 ≠ 2 := by
  intro n
  have hge : n < stageStep n := by
    induction n with
    | zero => decide
    | succ k ih => simp only [stageStep]; omega
  obtain ⟨_, _, _, _, _, _, havoid⟩ := w12_at_stage n
  exact havoid n hge

/-- Corollary: `w12` avoids BOTH `2 mod 6` and `5 mod 6` forever. -/
theorem w12_avoids_mod6 (n : Nat) :
    spineLen (orb n w12) % 6 ≠ 2 ∧ spineLen (orb n w12) % 6 ≠ 5 := by
  have h := w12_avoids_mod3 n
  have hm : spineLen (orb n w12) % 6 % 3 = spineLen (orb n w12) % 3 :=
    Nat.mod_mod_of_dvd _ (by decide)
  exact ⟨fun h2 => h (by rw [← hm, h2]), fun h5 => h (by rw [← hm, h5])⟩

/-- Every closed pure-`S` term is either in HNF or takes a head `Step`. -/
theorem pureS_hnf_or_step : ∀ {t : Term}, PureS t → IsHnf t ∨ ∃ u, Step t u
  | _, .S => .inl (.inl rfl)
  | f ⬝ x, .app hf _ =>
    match pureS_hnf_or_step hf with
    | .inr ⟨u, s⟩ => .inr ⟨u ⬝ x, .left x s⟩
    | .inl (.inl e) => .inl (.inr (.inl ⟨x, by rw [e]⟩))
    | .inl (.inr (.inl ⟨a, e⟩)) => .inl (.inr (.inr ⟨a, x, by rw [e]⟩))
    | .inl (.inr (.inr ⟨a, b, e⟩)) => .inr ⟨(a ⬝ x) ⬝ (b ⬝ x), by rw [e]; exact .S a b x⟩

/-- Adding a frozen right argument `x` to a `fold = 36` term shifts `orb n` by `(· ⬝ x)`. -/
theorem orb_app_frozen {f : Term} (hf : PureS f) (hf36 : fold f = 36) (x : Term) (hx : PureS x) :
    ∀ n : Nat, orb n (f ⬝ x) = orb n f ⬝ x
  | 0 => rfl
  | n + 1 => by
    have ih := orb_app_frozen hf hf36 x hx n
    have hfn : PureS (orb n f) := orb_pure hf n
    have hfn36 : fold (orb n f) = 36 :=
      (fold_wsteps (orb_to_steps hf n).weak hf).2.trans hf36
    have ⟨u, hstep⟩ : ∃ u, Step (orb n f) u :=
      (pureS_hnf_or_step hfn).resolve_left fun hhnf => no_hnf_of_bot hfn hfn36 ⟨_, .refl _, hhnf⟩
    have hu : orb (n + 1) f = u := by
      rw [orb_add n 1 f]
      exact orb_of_hd (.step (step?_of_step hfn hstep) (hdS_of_pureS hfn) (.refl _))
    have hhd : Hd 1 (orb n f ⬝ x) (u ⬝ x) :=
      .step (step?_of_step (.app hfn hx) (.left x hstep)) (hdS_of_pureS (.app hfn hx)) (.refl _)
    rw [orb_add n 1 (f ⬝ x), ih, hu]
    exact orb_of_hd hhd

/-- **All-residues mod-3 avoidance**: for every residue `r : Fin 3`, there exists a closed
pure-`S` `fold = 36` term `t` of size `≤ 14` such that `∀ n, spineLen (orb n t) % 3 ≠ r.val`. -/
theorem w12_avoids_mod3_all_residues (r : Fin 3) :
    ∃ t : Term, PureS t ∧ fold t = 36 ∧ leaves t ≤ 14 ∧ ∀ n : Nat, spineLen (orb n t) % 3 ≠ r.val := by
  rcases r with ⟨r, hr⟩
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases this with rfl | rfl | rfl
  · refine ⟨w12 ⬝ S, .app w12_pure .S, by show β (fold w12) 0 = 36; rw [w12_fold]; rfl,
      by decide, fun n => ?_⟩
    rw [orb_app_frozen w12_pure w12_fold S .S n]
    have h := w12_avoids_mod3 n
    show (spineLen (orb n w12) + 1) % 3 ≠ 0
    omega
  · have hw1_pure : PureS (w12 ⬝ S) := .app w12_pure .S
    have hw1_fold : fold (w12 ⬝ S) = 36 := by show β (fold w12) 0 = 36; rw [w12_fold]; rfl
    refine ⟨w12 ⬝ S ⬝ S, .app hw1_pure .S, by show β (fold (w12 ⬝ S)) 0 = 36; rw [hw1_fold]; rfl,
      by decide, fun n => ?_⟩
    rw [orb_app_frozen hw1_pure hw1_fold S .S n, orb_app_frozen w12_pure w12_fold S .S n]
    have h := w12_avoids_mod3 n
    show (spineLen (orb n w12) + 1 + 1) % 3 ≠ 1
    omega
  · exact ⟨w12, w12_pure, w12_fold, by decide, w12_avoids_mod3⟩

/-- The 3-state left-only cyclic automaton `spineMod3Aut` (`eval t = spineLen t % 3`). -/
def spineMod3Aut : TreeAut (Fin 3) where
  N := 3
  qS := ⟨0, by decide⟩
  qK := ⟨0, by decide⟩
  qI := ⟨0, by decide⟩
  app := fun x _ => ⟨(x.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  out := id

theorem spineMod3Aut_left_only (x y₁ y₂ : Fin 3) :
    spineMod3Aut.app x y₁ = spineMod3Aut.app x y₂ := rfl

theorem spineMod3Aut_eval : ∀ {t : Term}, PureS t → (spineMod3Aut.eval t).val = spineLen t % 3
  | _, .S => rfl
  | _, .app hf _ => by
    have ih := spineMod3Aut_eval hf
    show ((spineMod3Aut.eval _).val + 1) % 3 = (spineLen _ + 1) % 3
    rw [ih]; omega

theorem spineMod3Aut_actL_val : ∀ (L : List Term) (q : Fin spineMod3Aut.N),
    (actL spineMod3Aut L q).val = (q.val + L.length) % 3
  | [], q => by
    simp only [actL, List.foldl_nil, List.length_nil, Nat.add_zero]
    have hlt : q.val < 3 := q.isLt
    exact (Nat.mod_eq_of_lt hlt).symm
  | w :: L, q => by
    have ih := spineMod3Aut_actL_val L (spineMod3Aut.app q (spineMod3Aut.eval w))
    change (actL spineMod3Aut L (spineMod3Aut.app q (spineMod3Aut.eval w))).val =
      (q.val + (L.length + 1)) % 3
    rw [ih]
    show ((q.val + 1) % 3 + L.length) % 3 = (q.val + (L.length + 1)) % 3
    omega

theorem spineMod3Aut_non_collapsing (L : List Term) : ¬ OutConst spineMod3Aut L := by
  intro hc
  have h01 := hc ⟨0, by decide⟩ ⟨1, by decide⟩
  have hv : (actL spineMod3Aut L ⟨0, by decide⟩).val =
      (actL spineMod3Aut L ⟨1, by decide⟩).val := congrArg Fin.val h01
  rw [spineMod3Aut_actL_val, spineMod3Aut_actL_val] at hv
  have h0 : (⟨0, by decide⟩ : Fin spineMod3Aut.N).val = 0 := rfl
  have h1 : (⟨1, by decide⟩ : Fin spineMod3Aut.N).val = 1 := rfl
  rw [h0, h1] at hv
  omega

/-- **Refutation of Higher-Period Left-Only Collapse**: for EVERY target `r : Fin 3`, the 3-state
left-only cyclic automaton `spineMod3Aut` admits a closed pure-`S` `fold = 36` term `t` (size ≤ 14)
that is eternal for `(spineMod3Aut, r)` AND never collapses to `OutConst`. -/
theorem spineMod3Aut_has_non_collapsing_eternal (r : Fin 3) :
    ∃ t : Term, PureS t ∧ fold t = 36 ∧ leaves t ≤ 14 ∧
      Eternal spineMod3Aut.obs r t ∧
      (∀ n f L, orb n t = apps f L → fold f = 36 → ¬ OutConst spineMod3Aut L) := by
  obtain ⟨t, ht, h36, hsz, havoid⟩ := w12_avoids_mod3_all_residues r
  refine ⟨t, ht, h36, hsz, ?_, fun _ _ L _ _ => spineMod3Aut_non_collapsing L⟩
  rintro ⟨n, v, hhd, hobs⟩
  rw [← orb_of_hd hhd] at hobs
  have hv : (spineMod3Aut.eval (orb n t)).val = r.val := congrArg Fin.val hobs
  rw [spineMod3Aut_eval (orb_pure ht n)] at hv
  exact havoid n hv

/-! ## Section 4: Target 2 — Non-Periodicity of 12-Leaf `w12` (Beating 13-Leaf `t13`) -/

/-- The spike-plateau event at step `n`: `spineLen` jumped by `+4` into `n` and stays flat at `n → n + 1`. -/
def IsStageStart (t : Term) (n : Nat) : Prop :=
  spineLen (orb (n + 1) t) = spineLen (orb n t) ∧
  spineLen (orb n t) = spineLen (orb (n - 1) t) + 4

/-- `IsStageStart w12 (stageStep m)` holds at every stage start `m : Nat`. -/
theorem w12_isStageStart_at (m : Nat) : IsStageStart w12 (stageStep m) := by
  obtain ⟨L, _, _, hprev, hcur, hnext, _⟩ := w12_at_stage m
  exact ⟨by rw [hnext, hcur], by rw [hcur, hprev]; omega⟩

/-- Between consecutive stage starts `stageStep m < n < stageStep (m + 1)`, `IsStageStart w12 n`
NEVER holds. -/
theorem w12_not_isStageStart_between (m n : Nat) (h1 : stageStep m < n)
    (h2 : n < stageStep (m + 1)) : ¬ IsStageStart w12 n := by
  obtain ⟨L, hL3, hm_eq, _, _, _, _⟩ := w12_at_stage m
  have hpm : PureS (State (m + 1) L) := hm_eq ▸ orb_pure w12_pure (stageStep m)
  obtain ⟨_, _, _, _, _, _, _, hno_int⟩ := w12_stage (m + 1) (by omega) hpm hL3
  intro ⟨heq, hjump⟩
  let i := n - stageStep m
  have hi1 : 1 ≤ i := by omega
  have hi2 : i < 11 + 10 * (m + 1) := by simp only [stageStep] at h2; omega
  have hn : n = stageStep m + i := by omega
  have hn1 : n + 1 = stageStep m + (i + 1) := by omega
  have hnm : n - 1 = stageStep m + (i - 1) := by omega
  have heq' : spineLen (orb (i + 1) (State (m + 1) L)) = spineLen (orb i (State (m + 1) L)) := by
    rw [← hm_eq, ← orb_add, ← orb_add, ← hn1, ← hn]; exact heq
  have hjump' : spineLen (orb i (State (m + 1) L)) = spineLen (orb (i - 1) (State (m + 1) L)) + 4 := by
    rw [← hm_eq, ← orb_add, ← orb_add, ← hn, ← hnm]; exact hjump
  exact hno_int i hi1 hi2 ⟨heq', hjump'⟩

/-- **Target 2 Headline Theorem (12-Leaf Non-Periodic Orbit, Beating 13-Leaf `t13`)**:
the spine-length delta sequence of 12-leaf `w12` is **not eventually periodic** — for no preperiod
`N` and positive period `P > 0` does `Δ(n + P) = Δ(n)` hold for all `n ≥ N`. -/
theorem w12_not_eventually_periodic :
    ¬ ∃ (N P : Nat), 0 < P ∧ ∀ n ≥ N,
      spineLen (orb (n + P + 1) w12) + spineLen (orb n w12) =
      spineLen (orb (n + 1) w12) + spineLen (orb (n + P) w12) := by
  rintro ⟨N, P, hP, hper⟩
  let m := max N P
  have hm_ge : N < stageStep m := by
    have hsm : ∀ k : Nat, k < stageStep k := by
      intro k; induction k with
      | zero => decide
      | succ k ih => simp only [stageStep]; omega
    exact Nat.lt_of_le_of_lt (Nat.le_max_left N P) (hsm m)
  have hgap : P < stageStep (m + 1) - stageStep m := by
    simp only [stageStep]
    have : P ≤ m := Nat.le_max_right N P
    omega
  have hstart := w12_isStageStart_at m
  have h1 := hper (stageStep m) (by omega)
  have h0 := hper (stageStep m - 1) (by omega)
  have hsm_pos : 1 ≤ stageStep m := by have := stageStep_ge_12 m; omega
  have hsm_sub1 : stageStep m - 1 + 1 = stageStep m := by omega
  have hsm_subP : stageStep m - 1 + P = stageStep m + P - 1 := by omega
  have hsm_subP1 : stageStep m - 1 + P + 1 = stageStep m + P := by omega
  rw [hsm_sub1, hsm_subP1, hsm_subP] at h0
  have hshifted : IsStageStart w12 (stageStep m + P) := by
    refine ⟨?_, ?_⟩
    · have := hstart.1; omega
    · have := hstart.2; omega
  exact w12_not_isStageStart_between m (stageStep m + P) (by omega) (by omega) hshifted

end SDynamics
