import Ski.SDynamics
open Term

/-!
# Pure-`S` Combinatory Dynamics: Sharp 8-Leaf Non-Periodicity (`w8`) & 11-Leaf Mod-5 Avoidance (`w11`)

This module advances pure-`S` combinatory dynamics beyond `Ski.SDynamics` (#210, 12-leaf `w12`)
on two fronts:

## Part 1 — Sharp 8-Leaf Minimum Size for Non-Periodic Closed Pure-`S` Head Reduction
1. **Lower bound (`no_bot_le_seven`, `le_seven_has_hnf`)**:
   Every closed pure-`S` term of size `leaves t ≤ 7` has `HnfS.fold t ≠ 36`, hence reaches a
   head normal form (`HasHnf t`) in finitely many head steps (so its head-reduction orbit is
   trivially eventually constant / periodic).
2. **Upper bound (`w8 := S ⬝ S ⬝ S ⬝ (S ⬝ S) ⬝ S ⬝ S ⬝ S`, 8 leaves)**:
   - `w8_pure`, `w8_leaves : leaves w8 = 8`, `w8_fold : fold w8 = 36`.
   - Exact stage recurrence (`w8_stage_step`): starting from `orb 104 w8 = apps (stageTerm8 0) L₀`,
     each stage `m` runs in exactly `23 + 2 * m` head steps (`1 + m + 10 + (m + 2) + 10`) via
     a universal 10-step macro (`w8_block10`) and linear `U`-unwinding (`w8_unwind`), with a
     unique `Δ = +4` spine-length spike (`IsSpike4`) at the stage boundary `stageStep8 m` and
     `Δ ≤ 2` at all `22 + 2 * m` interior steps.
   - **`w8_not_eventually_periodic`**: `spineLen (orb n w8)` (and its delta sequence) is not
     eventually periodic, dropping the proven minimum size from 12 leaves (`w12`) all the way to
     the absolute `fold = 36` floor of **8 leaves** (`min_nonperiodic_size_eight`).

## Part 2 — 11-Leaf Eternal Mod-5 Spine-Residue Avoider (`w11`)
- `w11 := S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ S` (11 leaves — smaller than `w12`,
  and avoiding a residue mod 5!).
- Exact 3-lemma stage recurrence (`w11_intro` 16 steps, `w11_peel` 14 steps, `w11_base` 14 steps):
  each stage `k` runs in `30 + 14 * k` steps, increases `spineLen` by `5 * (k + 2) ≡ 0 (mod 5)`,
  and visits only residues `{0, 1, 3, 4} mod 5`.
- **`w11_avoids_mod5`**: `∀ n, spineLen (orb n w11) % 5 ≠ 2`.
- **`w11_not_eventually_periodic`**: the delta sequence of `w11` is not eventually periodic
  (unique `Δ = +2` spike at `stageStep11 k`, gaps `30 + 14 * k → ∞`).
- **`spineMod5Aut_has_non_collapsing_eternal`**: lifts `w11` (padded by `0..4` frozen `S` args)
  into `Univwild.Fire`, showing the 5-state cyclic left-only observer `spineMod5Aut` admits a
  non-collapsing eternal `fold = 36` witness for every target `r : Fin 5`.
-/

namespace SDynamicsMin
open HnfS HnfSound Univwild FireSemidec FireDecidable FireUnbounded FireTwoState FireTwoStateComplete FireNonCollapsing
open HeadRec (apps apps_snoc)
open SDynamics (orb_app_frozen)

/-! ## Shared Head-Step & Spine Helpers -/

theorem hdS_apps (t : Term) (M : List Term) (ht : ParityReader.hdS t = true) :
    ParityReader.hdS (apps t M) = true := by
  induction M generalizing t with
  | nil => exact ht
  | cons e M' ihM =>
    apply ihM
    simp [ParityReader.hdS, ht]

theorem step?_apps (t u : Term) (M : List Term) (htu : step? t = some u) :
    step? (apps t M) = some (apps u M) := by
  induction M generalizing t u with
  | nil => exact htu
  | cons e M' ihM =>
    apply ihM
    simp [step?, htu]

theorem orb_S_apps (a b c : Term) (L : List Term) :
    orb 1 (apps (S ⬝ a ⬝ b ⬝ c) L) = apps (a ⬝ c ⬝ (b ⬝ c)) L := by
  have hhd : ParityReader.hdS (apps (S ⬝ a ⬝ b ⬝ c) L) = true :=
    hdS_apps (S ⬝ a ⬝ b ⬝ c) L rfl
  have hstep : step? (apps (S ⬝ a ⬝ b ⬝ c) L) = some (apps (a ⬝ c ⬝ (b ⬝ c)) L) :=
    step?_apps (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c)) L rfl
  simp only [orb, nxt, hhd, ↓reduceIte, hstep]
  rfl

theorem spineLen_apps_add (t : Term) (L : List Term) :
    spineLen (apps t L) = spineLen t + L.length := by
  induction L generalizing t with
  | nil => simp [apps]
  | cons a rest ih =>
    simp only [apps, List.length_cons]
    rw [ih (t ⬝ a)]
    show spineLen t + 1 + rest.length = spineLen t + (rest.length + 1)
    omega

/-- Decompose a term into its leftmost atom and spine argument list. -/
def headArgs : Term → Term × List Term
  | .app f a => let p := headArgs f; (p.1, p.2 ++ [a])
  | t => (t, [])

theorem apps_headArgs : ∀ t : Term, apps (headArgs t).1 (headArgs t).2 = t
  | .S => rfl
  | .K => rfl
  | .I => rfl
  | .app f a => by
    simp only [headArgs]
    rw [apps_snoc, apps_headArgs f]

/-! ## Part 1A: Lower Bound — No Closed Pure-`S` Term of Size ≤ 7 Has `fold = 36` -/

theorem leaves_pos : ∀ t : Term, 1 ≤ leaves t
  | .S => Nat.le_refl 1
  | .K => Nat.le_refl 1
  | .I => Nat.le_refl 1
  | .app f a => by
    have hf := leaves_pos f
    have ha := leaves_pos a
    show 1 ≤ leaves f + leaves a
    omega

/-- Exact list of all closed pure-`S` terms of size `n` (structurally recursive in `fuel`,
kernel-reducible for `decide`). -/
def allPureSFuel : Nat → Nat → List Term
  | 0, _ => []
  | _ + 1, 0 => []
  | _ + 1, 1 => [S]
  | fuel + 1, n + 2 =>
    (List.range (n + 1)).flatMap fun i =>
      (allPureSFuel fuel (i + 1)).flatMap fun l =>
        (allPureSFuel fuel (n + 2 - (i + 1))).map fun r => l ⬝ r

theorem mem_allPureSFuel : ∀ fuel {n : Nat} {t : Term},
    n ≤ fuel → PureS t → leaves t = n → t ∈ allPureSFuel fuel n
  | 0, n, t, hle, _, hsz => by
    have hp := leaves_pos t; exfalso; omega
  | fuel + 1, n, t, hle, ht, hsz => by
    cases ht with
    | S =>
      subst hsz; simp [allPureSFuel, leaves]
    | @app f a hf ha =>
      have hfpos := leaves_pos f
      have hapos := leaves_pos a
      have hsum : leaves f + leaves a = n := hsz
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hmemf : f ∈ allPureSFuel fuel (leaves f) :=
        mem_allPureSFuel fuel (by omega) hf rfl
      have hmema : a ∈ allPureSFuel fuel (leaves a) :=
        mem_allPureSFuel fuel (by omega) ha rfl
      simp only [allPureSFuel, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨leaves f - 1, by omega, f, ?_, a, ?_, rfl⟩
      · have : leaves f - 1 + 1 = leaves f := by omega
        rw [this]; exact hmemf
      · have : m + 2 - (leaves f - 1 + 1) = leaves a := by omega
        rw [this]; exact hmema

theorem no_bot_of_sz_check : ∀ n, n ≤ 7 →
    (allPureSFuel 7 n).all (fun t => decide (fold t ≠ 36)) = true →
    ∀ t, PureS t → leaves t = n → fold t ≠ 36 := by
  intro n hle hall t ht hsz
  have hmem := mem_allPureSFuel 7 hle ht hsz
  have hok := List.all_eq_true.mp hall t hmem
  exact of_decide_eq_true hok

/-- **Lower Bound**: No closed pure-`S` term of size `≤ 7` has `fold t = 36`. -/
theorem no_bot_le_seven (t : Term) (ht : PureS t) (hle : leaves t ≤ 7) : fold t ≠ 36 := by
  have hpos := leaves_pos t
  have hcases : leaves t = 1 ∨ leaves t = 2 ∨ leaves t = 3 ∨ leaves t = 4 ∨
      leaves t = 5 ∨ leaves t = 6 ∨ leaves t = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h
  · exact no_bot_of_sz_check 1 (by omega) (by decide) t ht h
  · exact no_bot_of_sz_check 2 (by omega) (by decide) t ht h
  · exact no_bot_of_sz_check 3 (by omega) (by decide) t ht h
  · exact no_bot_of_sz_check 4 (by omega) (by decide) t ht h
  · exact no_bot_of_sz_check 5 (by omega) (by decide) t ht h
  · exact no_bot_of_sz_check 6 (by omega) (by decide) t ht h
  · exact no_bot_of_sz_check 7 (by omega) (by decide) t ht h

/-- Every closed pure-`S` term of size `≤ 7` has a head normal form (`HasHnf t`). -/
theorem le_seven_has_hnf (t : Term) (ht : PureS t) (hle : leaves t ≤ 7) : HasHnf t :=
  HnfSound.sound t ht (no_bot_le_seven t ht hle)

/-! ## Part 1B: 8-Leaf Minimal Non-Periodic Witness `w8` -/

/-- The 8-leaf closed pure-`S` witness `w8 := S S S (S S) S S S`. -/
def w8 : Term := S ⬝ S ⬝ S ⬝ (S ⬝ S) ⬝ S ⬝ S ⬝ S

theorem w8_pure : PureS w8 :=
  .app (.app (.app (.app (.app (.app .S .S) .S) (.app .S .S)) .S) .S) .S

theorem w8_leaves : leaves w8 = 8 := rfl

theorem w8_fold : fold w8 = 36 := by decide

/-- Core 11-leaf kernel `x0` of `w8` at step 104. -/
def x0 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ S)))

/-- Recursive pair `(U8 m, V8 m)` driving `w8`'s `23 + 2m` stage recurrence. -/
def UV8 : Nat → Term × Term
  | 0 => (x0, S ⬝ x0)
  | m + 1 =>
    let p := UV8 m
    let u1 := S ⬝ p.1 ⬝ p.2
    (u1, S ⬝ x0 ⬝ (S ⬝ u1))

def U8 (m : Nat) : Term := (UV8 m).1
def V8 (m : Nat) : Term := (UV8 m).2
def u2_8 (m : Nat) : Term := S ⬝ (S ⬝ U8 m ⬝ V8 m)
def R8 (m : Nat) : Term := S ⬝ U8 m ⬝ V8 m ⬝ u2_8 m ⬝ u2_8 m
def A8 (m : Nat) : Term := R8 m ⬝ (S ⬝ x0 ⬝ R8 m)
def B8 (m : Nat) : Term := S ⬝ A8 m
def C8 (m : Nat) : Term := A8 m ⬝ B8 m ⬝ B8 m
def stageTerm8 (m : Nat) : Term := S ⬝ A8 m ⬝ B8 m ⬝ C8 m

/-- Universal 10-step macro on `apps (S ⬝ x0 ⬝ (S ⬝ x0) ⬝ Z) L`:
- lands at `apps (S ⬝ K ⬝ (S ⬝ K) ⬝ (K ⬝ (S ⬝ K) ⬝ (S ⬝ K))) (suf2 ++ L)` where `K = Z ⬝ (S ⬝ x0 ⬝ Z)`;
- visits spine lengths `L.length + [3, 3, 3, 4, 4, 3, 5, 6, 6, 5, 5]` (every step delta `≤ 2`, never `4`!). -/
theorem w8_block10 (Z : Term) (L : List Term) :
    let t := apps (S ⬝ x0 ⬝ (S ⬝ x0) ⬝ Z) L
    let K1 := Z ⬝ (S ⬝ x0 ⬝ Z)
    (∃ e1 e2 : Term, orb 10 t = apps (S ⬝ K1 ⬝ (S ⬝ K1) ⬝ (K1 ⬝ (S ⬝ K1) ⬝ (S ⬝ K1))) (e1 :: e2 :: L)) ∧
    (∀ j < 10, spineLen (orb (j + 1) t) ≤ spineLen (orb j t) + 2) := by
  intro t K1
  let a := S ⬝ (S ⬝ S)
  let b := S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ S
  -- x0 = S ⬝ (S ⬝ (a ⬝ b))
  have h1 : orb 1 t = apps (S ⬝ (S ⬝ (a ⬝ b)) ⬝ Z ⬝ (S ⬝ x0 ⬝ Z)) L := orb_S_apps x0 (S ⬝ x0) Z L
  have h2 : orb 2 t = apps (S ⬝ (a ⬝ b) ⬝ (S ⬝ x0 ⬝ Z) ⬝ K1) L := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add, h1]; exact orb_S_apps (S ⬝ (a ⬝ b)) Z (S ⬝ x0 ⬝ Z) L
  have h3 : orb 3 t = apps (a ⬝ b ⬝ K1 ⬝ (S ⬝ x0 ⬝ Z ⬝ K1)) L := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add, h2]; exact orb_S_apps (a ⬝ b) (S ⬝ x0 ⬝ Z) K1 L
  have h4 : orb 4 t = apps (S ⬝ S ⬝ K1 ⬝ (b ⬝ K1) ⬝ (S ⬝ x0 ⬝ Z ⬝ K1)) L := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add, h3]
    exact orb_S_apps (S ⬝ S) b K1 (S ⬝ x0 ⬝ Z ⬝ K1 :: L)
  have h5 : orb 5 t = apps (S ⬝ (b ⬝ K1) ⬝ (K1 ⬝ (b ⬝ K1)) ⬝ (S ⬝ x0 ⬝ Z ⬝ K1)) L := by
    rw [show (5 : Nat) = 4 + 1 from rfl, orb_add, h4]
    exact orb_S_apps S K1 (b ⬝ K1) (S ⬝ x0 ⬝ Z ⬝ K1 :: L)
  let e2 := K1 ⬝ (b ⬝ K1) ⬝ (S ⬝ x0 ⬝ Z ⬝ K1)
  have h6 : orb 6 t = apps (S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ S ⬝ K1 ⬝ (S ⬝ x0 ⬝ Z ⬝ K1) ⬝ e2) L := by
    rw [show (6 : Nat) = 5 + 1 from rfl, orb_add, h5]
    exact orb_S_apps (b ⬝ K1) (K1 ⬝ (b ⬝ K1)) (S ⬝ x0 ⬝ Z ⬝ K1) L
  have h7 : orb 7 t = apps (S ⬝ (S ⬝ S) ⬝ S ⬝ K1 ⬝ (S ⬝ K1) ⬝ (S ⬝ x0 ⬝ Z ⬝ K1) ⬝ e2) L := by
    rw [show (7 : Nat) = 6 + 1 from rfl, orb_add, h6]
    exact orb_S_apps (S ⬝ (S ⬝ S) ⬝ S) S K1 (S ⬝ x0 ⬝ Z ⬝ K1 :: e2 :: L)
  have h8 : orb 8 t = apps (S ⬝ S ⬝ K1 ⬝ (S ⬝ K1) ⬝ (S ⬝ K1) ⬝ (S ⬝ x0 ⬝ Z ⬝ K1) ⬝ e2) L := by
    rw [show (8 : Nat) = 7 + 1 from rfl, orb_add, h7]
    exact orb_S_apps (S ⬝ S) S K1 (S ⬝ K1 :: S ⬝ x0 ⬝ Z ⬝ K1 :: e2 :: L)
  have h9 : orb 9 t = apps (S ⬝ (S ⬝ K1) ⬝ (K1 ⬝ (S ⬝ K1)) ⬝ (S ⬝ K1) ⬝ (S ⬝ x0 ⬝ Z ⬝ K1) ⬝ e2) L := by
    rw [show (9 : Nat) = 8 + 1 from rfl, orb_add, h8]
    exact orb_S_apps S K1 (S ⬝ K1) (S ⬝ K1 :: S ⬝ x0 ⬝ Z ⬝ K1 :: e2 :: L)
  have h10 : orb 10 t = apps (S ⬝ K1 ⬝ (S ⬝ K1) ⬝ (K1 ⬝ (S ⬝ K1) ⬝ (S ⬝ K1))) (S ⬝ x0 ⬝ Z ⬝ K1 :: e2 :: L) := by
    rw [show (10 : Nat) = 9 + 1 from rfl, orb_add, h9]
    exact orb_S_apps (S ⬝ K1) (K1 ⬝ (S ⬝ K1)) (S ⬝ K1) (S ⬝ x0 ⬝ Z ⬝ K1 :: e2 :: L)
  refine ⟨⟨S ⬝ x0 ⬝ Z ⬝ K1, e2, h10⟩, ?_⟩
  have hl0 : spineLen (orb 0 t) = 3 + L.length := by show spineLen t = _; rw [spineLen_apps_add]; rfl
  have hl1 : spineLen (orb 1 t) = 3 + L.length := by rw [h1, spineLen_apps_add]; rfl
  have hl2 : spineLen (orb 2 t) = 3 + L.length := by rw [h2, spineLen_apps_add]; rfl
  have hl3 : spineLen (orb 3 t) = 4 + L.length := by rw [h3, spineLen_apps_add]; rfl
  have hl4 : spineLen (orb 4 t) = 4 + L.length := by rw [h4, spineLen_apps_add]; rfl
  have hl5 : spineLen (orb 5 t) = 3 + L.length := by rw [h5, spineLen_apps_add]; rfl
  have hl6 : spineLen (orb 6 t) = 5 + L.length := by rw [h6, spineLen_apps_add]; rfl
  have hl7 : spineLen (orb 7 t) = 6 + L.length := by rw [h7, spineLen_apps_add]; rfl
  have hl8 : spineLen (orb 8 t) = 6 + L.length := by rw [h8, spineLen_apps_add]; rfl
  have hl9 : spineLen (orb 9 t) = 5 + L.length := by rw [h9, spineLen_apps_add]; rfl
  have hl10 : spineLen (orb 10 t) = 5 + L.length := by rw [h10, spineLen_apps_add]; simp [spineLen]; omega
  intro j hj
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hl1, hl0]; omega
  · rw [hl2, hl1]; omega
  · rw [hl3, hl2]; omega
  · rw [hl4, hl3]; omega
  · rw [hl5, hl4]; omega
  · rw [hl6, hl5]; omega
  · rw [hl7, hl6]; omega
  · rw [hl8, hl7]; omega
  · rw [hl9, hl8]; omega
  · rw [hl10, hl9]; omega

/-- Linear `U8`-unwinding lemma (`m` steps, every step has `Δ = +1 ≤ 2`):
`apps (S ⬝ U8 m ⬝ Y ⬝ Z) L →^m apps (S ⬝ x0 ⬝ (S ⬝ x0) ⬝ Z) L'` (for `m = 0`, `Y = S ⬝ x0`;
for `m ≥ 1`, `Y` is arbitrary!). -/
theorem w8_unwind : ∀ m (Y Z : Term) (L : List Term),
    (m = 0 → Y = S ⬝ x0) →
    (∃ L' : List Term, orb m (apps (S ⬝ U8 m ⬝ Y ⬝ Z) L) = apps (S ⬝ x0 ⬝ (S ⬝ x0) ⬝ Z) L') ∧
    (∀ j < m, spineLen (orb (j + 1) (apps (S ⬝ U8 m ⬝ Y ⬝ Z) L)) ≤
      spineLen (orb j (apps (S ⬝ U8 m ⬝ Y ⬝ Z) L)) + 2)
  | 0, Y, Z, L, h0 => by
    have hY := h0 rfl; subst hY
    exact ⟨⟨L, rfl⟩, fun j hj => by exfalso; omega⟩
  | k + 1, Y, Z, L, _ => by
    let t := apps (S ⬝ U8 (k + 1) ⬝ Y ⬝ Z) L
    have h1 : orb 1 t = apps (S ⬝ U8 k ⬝ V8 k ⬝ Z) ((Y ⬝ Z) :: L) := by
      show orb 1 (apps (S ⬝ (S ⬝ U8 k ⬝ V8 k) ⬝ Y ⬝ Z) L) = _
      exact orb_S_apps (S ⬝ U8 k ⬝ V8 k) Y Z L
    have hk := w8_unwind k (V8 k) Z ((Y ⬝ Z) :: L) (fun hk0 => by subst hk0; rfl)
    rcases hk with ⟨⟨L', hL'⟩, hdel⟩
    refine ⟨⟨L', ?_⟩, ?_⟩
    · conv => lhs; arg 1; rw [show k + 1 = 1 + k from by omega]
      rw [orb_add, h1]; exact hL'
    · intro j hj
      cases j with
      | zero =>
        change spineLen (orb 1 t) ≤ spineLen (orb 0 t) + 2
        have hl0 : spineLen (orb 0 t) = 3 + L.length := by
          show spineLen t = _; rw [spineLen_apps_add]; rfl
        have hl1 : spineLen (orb 1 t) = 4 + L.length := by
          rw [h1, spineLen_apps_add]; simp [spineLen]; omega
        omega
      | succ j' =>
        have hEq1 : orb (j' + 1) t = orb j' (apps (S ⬝ U8 k ⬝ V8 k ⬝ Z) ((Y ⬝ Z) :: L)) := by
          rw [show j' + 1 = 1 + j' from by omega, orb_add, h1]
        have hEq2 : orb (j' + 2) t = orb (j' + 1) (apps (S ⬝ U8 k ⬝ V8 k ⬝ Z) ((Y ⬝ Z) :: L)) := by
          rw [show j' + 2 = 1 + (j' + 1) from by omega, orb_add, h1]
        rw [hEq2, hEq1]
        exact hdel j' (by omega)

/-- **Exact 1-Stage Recurrence for 8-Leaf `w8`**:
From `apps (stageTerm8 m) L`, in `23 + 2 * m` head steps it reaches `apps (stageTerm8 (m + 1)) L'`,
with `Δ = +4` at step `0` and `Δ ≤ 2` at every interior step `1 ≤ j < 23 + 2 * m`. -/
theorem w8_stage_step (m : Nat) (L : List Term) :
    let t := apps (stageTerm8 m) L
    (∃ L' : List Term, orb (23 + 2 * m) t = apps (stageTerm8 (m + 1)) L') ∧
    spineLen (orb 1 t) = spineLen (orb 0 t) + 4 ∧
    (∀ j, 1 ≤ j → j < 23 + 2 * m → spineLen (orb (j + 1) t) ≤ spineLen (orb j t) + 2) := by
  intro t
  -- Phase 0 (1 step, Δ = +4): `S ⬝ A8 m ⬝ B8 m ⬝ C8 m → S ⬝ U8 m ⬝ V8 m ⬝ u2_8 m ⬝ ...`
  let L1 : List Term := u2_8 m :: (S ⬝ x0 ⬝ R8 m) :: C8 m :: (B8 m ⬝ C8 m) :: L
  have h0 : orb 1 t = apps (S ⬝ U8 m ⬝ V8 m ⬝ u2_8 m) L1 :=
    orb_S_apps (A8 m) (B8 m) (C8 m) L
  have hspike : spineLen (orb 1 t) = spineLen (orb 0 t) + 4 := by
    have hl0 : spineLen (orb 0 t) = 3 + L.length := by
      show spineLen t = _; rw [spineLen_apps_add]; rfl
    have hl1 : spineLen (orb 1 t) = 7 + L.length := by
      rw [h0, spineLen_apps_add]; simp [spineLen, L1]; omega
    omega
  -- Phase 1 (`m` steps, Δ ≤ 2): unwind `U8 m`
  have hu1 := w8_unwind m (V8 m) (u2_8 m) L1 (fun hm0 => by subst hm0; rfl)
  rcases hu1 with ⟨⟨L2, hL2⟩, hd1⟩
  have hm1 : orb (1 + m) t = apps (S ⬝ x0 ⬝ (S ⬝ x0) ⬝ u2_8 m) L2 := by
    rw [orb_add, h0]; exact hL2
  -- Phase 2 (10 steps, Δ ≤ 2): `block10` with `Z = u2_8 m`, producing `K₁ = U8 (m + 2)`!
  have hb1 := w8_block10 (u2_8 m) L2
  rcases hb1 with ⟨⟨e1, e2, hB1⟩, hd2⟩
  have hK1 : u2_8 m ⬝ (S ⬝ x0 ⬝ u2_8 m) = U8 (m + 2) := rfl
  have hS_K1 : S ⬝ U8 (m + 2) = u2_8 (m + 1) := rfl
  have hR_next : U8 (m + 2) ⬝ u2_8 (m + 1) ⬝ u2_8 (m + 1) = R8 (m + 1) := rfl
  let L3 : List Term := e1 :: e2 :: L2
  have hm2 : orb (11 + m) t = apps (S ⬝ U8 (m + 2) ⬝ u2_8 (m + 1) ⬝ R8 (m + 1)) L3 := by
    rw [show 11 + m = (1 + m) + 10 from by omega, orb_add, hm1]
    simpa only [hK1, hS_K1, hR_next] using hB1
  -- Phase 3 (`m + 2` steps, Δ ≤ 2): unwind `U8 (m + 2)`
  have hu2 := w8_unwind (m + 2) (u2_8 (m + 1)) (R8 (m + 1)) L3 (fun h => by cases h)
  rcases hu2 with ⟨⟨L4, hL4⟩, hd3⟩
  have hm3 : orb (13 + 2 * m) t = apps (S ⬝ x0 ⬝ (S ⬝ x0) ⬝ R8 (m + 1)) L4 := by
    rw [show 13 + 2 * m = (11 + m) + (m + 2) from by omega, orb_add, hm2]; exact hL4
  -- Phase 4 (10 steps, Δ ≤ 2): `block10` with `Z = R8 (m + 1)`, producing `K₂ = A8 (m + 1)`!
  have hb2 := w8_block10 (R8 (m + 1)) L4
  rcases hb2 with ⟨⟨e3, e4, hB2⟩, hd4⟩
  have hK2 : R8 (m + 1) ⬝ (S ⬝ x0 ⬝ R8 (m + 1)) = A8 (m + 1) := rfl
  have hm4 : orb (23 + 2 * m) t = apps (stageTerm8 (m + 1)) (e3 :: e4 :: L4) := by
    rw [show 23 + 2 * m = (13 + 2 * m) + 10 from by omega, orb_add, hm3]
    simpa only [hK2, stageTerm8, B8, C8] using hB2
  refine ⟨⟨e3 :: e4 :: L4, hm4⟩, hspike, ?_⟩
  intro j hj1 hjlt
  rcases Nat.lt_or_ge j (1 + m) with h1lt | h1ge
  · have hEq1 : orb j t = orb (j - 1) (apps (S ⬝ U8 m ⬝ V8 m ⬝ u2_8 m) L1) := by
      conv => lhs; rw [show j = 1 + (j - 1) from by omega]
      rw [orb_add, h0]
    have hEq2 : orb (j + 1) t = orb (j - 1 + 1) (apps (S ⬝ U8 m ⬝ V8 m ⬝ u2_8 m) L1) := by
      conv => lhs; rw [show j + 1 = 1 + (j - 1 + 1) from by omega]
      rw [orb_add, h0]
    rw [hEq2, hEq1]; exact hd1 (j - 1) (by omega)
  · rcases Nat.lt_or_ge j (11 + m) with h2lt | h2ge
    · have hEq1 : orb j t = orb (j - (1 + m)) (apps (S ⬝ x0 ⬝ (S ⬝ x0) ⬝ u2_8 m) L2) := by
        conv => lhs; rw [show j = (1 + m) + (j - (1 + m)) from by omega]
        rw [orb_add, hm1]
      have hEq2 : orb (j + 1) t = orb (j - (1 + m) + 1) (apps (S ⬝ x0 ⬝ (S ⬝ x0) ⬝ u2_8 m) L2) := by
        conv => lhs; rw [show j + 1 = (1 + m) + (j - (1 + m) + 1) from by omega]
        rw [orb_add, hm1]
      rw [hEq2, hEq1]; exact hd2 (j - (1 + m)) (by omega)
    · rcases Nat.lt_or_ge j (13 + 2 * m) with h3lt | h3ge
      · have hEq1 : orb j t = orb (j - (11 + m)) (apps (S ⬝ U8 (m + 2) ⬝ u2_8 (m + 1) ⬝ R8 (m + 1)) L3) := by
          conv => lhs; rw [show j = (11 + m) + (j - (11 + m)) from by omega]
          rw [orb_add, hm2]
        have hEq2 : orb (j + 1) t = orb (j - (11 + m) + 1) (apps (S ⬝ U8 (m + 2) ⬝ u2_8 (m + 1) ⬝ R8 (m + 1)) L3) := by
          conv => lhs; rw [show j + 1 = (11 + m) + (j - (11 + m) + 1) from by omega]
          rw [orb_add, hm2]
        rw [hEq2, hEq1]; exact hd3 (j - (11 + m)) (by omega)
      · have hEq1 : orb j t = orb (j - (13 + 2 * m)) (apps (S ⬝ x0 ⬝ (S ⬝ x0) ⬝ R8 (m + 1)) L4) := by
          conv => lhs; rw [show j = (13 + 2 * m) + (j - (13 + 2 * m)) from by omega]
          rw [orb_add, hm3]
        have hEq2 : orb (j + 1) t = orb (j - (13 + 2 * m) + 1) (apps (S ⬝ x0 ⬝ (S ⬝ x0) ⬝ R8 (m + 1)) L4) := by
          conv => lhs; rw [show j + 1 = (13 + 2 * m) + (j - (13 + 2 * m) + 1) from by omega]
          rw [orb_add, hm3]
        rw [hEq2, hEq1]; exact hd4 (j - (13 + 2 * m)) (by omega)

set_option maxRecDepth 4096 in
/-- Exact entry of `w8` at step 104 into `apps (stageTerm8 0) L₀`. -/
theorem w8_init104 : ∃ L₀ : List Term, orb 104 w8 = apps (stageTerm8 0) L₀ := by
  have hchk : ((headArgs (orb 104 w8)).1 == S &&
      (headArgs (orb 104 w8)).2.take 3 == [A8 0, B8 0, C8 0]) = true := by decide
  have happ : apps (headArgs (orb 104 w8)).1 (headArgs (orb 104 w8)).2 = orb 104 w8 :=
    apps_headArgs (orb 104 w8)
  generalize headArgs (orb 104 w8) = p at hchk happ
  have hp1 : p.1 = S := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.1
  have hp2 : p.2.take 3 = [A8 0, B8 0, C8 0] := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.2
  refine ⟨p.2.drop 3, ?_⟩
  have hsplit : p.2 = [A8 0, B8 0, C8 0] ++ p.2.drop 3 := by
    rw [← hp2, List.take_append_drop]
  rw [← happ, hp1, hsplit]
  rfl

/-- Stage-`m` start time for `w8`: `104, 127, 152, 179, ...` (gaps `23 + 2 * m`). -/
def stageStep8 : Nat → Nat
  | 0 => 104
  | m + 1 => stageStep8 m + (23 + 2 * m)

theorem w8_stage_orbit : ∀ m : Nat, ∃ L : List Term, orb (stageStep8 m) w8 = apps (stageTerm8 m) L
  | 0 => w8_init104
  | m + 1 => by
    rcases w8_stage_orbit m with ⟨L, hL⟩
    rcases (w8_stage_step m L).1 with ⟨L', hL'⟩
    exact ⟨L', by rw [stageStep8, orb_add, hL]; exact hL'⟩

/-- `Δ = +4` spike event on `w8`: occurs at `stageStep8 m` and NOWHERE inside stage `m`! -/
def IsSpike4 (t : Term) (n : Nat) : Prop :=
  spineLen (orb (n + 1) t) = spineLen (orb n t) + 4

theorem w8_spike4_at_stage (m : Nat) : IsSpike4 w8 (stageStep8 m) := by
  rcases w8_stage_orbit m with ⟨L, hL⟩
  have hs := (w8_stage_step m L).2.1
  unfold IsSpike4
  rw [orb_add, hL]
  exact hs

theorem w8_no_spike4_interior (m j : Nat) (hj1 : 1 ≤ j) (hjlt : j < 23 + 2 * m) :
    ¬ IsSpike4 w8 (stageStep8 m + j) := by
  rcases w8_stage_orbit m with ⟨L, hL⟩
  have hle := (w8_stage_step m L).2.2 j hj1 hjlt
  unfold IsSpike4
  have h1 : orb (stageStep8 m + j) w8 = orb j (apps (stageTerm8 m) L) := by
    rw [orb_add, hL]
  have h2 : orb (stageStep8 m + j + 1) w8 = orb (j + 1) (apps (stageTerm8 m) L) := by
    rw [show stageStep8 m + j + 1 = stageStep8 m + (j + 1) from by omega, orb_add, hL]
  rw [h2, h1]; omega

theorem stageStep8_ge (m : Nat) : m ≤ stageStep8 m := by
  induction m with
  | zero => simp [stageStep8]
  | succ k ih => simp only [stageStep8]; omega

/-- **8-Leaf Non-Periodicity (`w8_not_eventually_periodic`)**:
The spine-length delta sequence of 8-leaf `w8 := S S S (S S) S S S` is not eventually periodic. -/
theorem w8_not_eventually_periodic :
    ¬ ∃ N p : Nat, 0 < p ∧ ∀ n, N ≤ n →
      spineLen (orb (n + p + 1) w8) - spineLen (orb (n + p) w8) =
      spineLen (orb (n + 1) w8) - spineLen (orb n w8) := by
  rintro ⟨N, p, hp, hper⟩
  let m := N + p
  have hNm : N ≤ stageStep8 m := Nat.le_trans (by omega) (stageStep8_ge m)
  have hsp : IsSpike4 w8 (stageStep8 m) := w8_spike4_at_stage m
  have hno : ¬ IsSpike4 w8 (stageStep8 m + p) := w8_no_spike4_interior m p hp (by omega)
  have heq := hper (stageStep8 m) hNm
  unfold IsSpike4 at hsp hno
  have h1 : spineLen (orb (stageStep8 m + 1) w8) - spineLen (orb (stageStep8 m) w8) = 4 := by omega
  rw [h1] at heq
  apply hno
  omega

/-- **Exact Sharp 8-Leaf Minimum Size Theorem (`min_nonperiodic_size_eight`)**:
1. Every closed pure-`S` term of size `≤ 7` has `fold t ≠ 36` and reaches a `Whnf` (`HasHnf t`),
2. 8-leaf `w8` (`PureS w8 ∧ leaves w8 = 8 ∧ fold w8 = 36`) has a non-eventually-periodic
   spine-length delta sequence. -/
theorem min_nonperiodic_size_eight :
    (∀ t, PureS t → leaves t ≤ 7 → HasHnf t) ∧
    (PureS w8 ∧ leaves w8 = 8 ∧ fold w8 = 36) ∧
    (¬ ∃ N p : Nat, 0 < p ∧ ∀ n, N ≤ n →
      spineLen (orb (n + p + 1) w8) - spineLen (orb (n + p) w8) =
      spineLen (orb (n + 1) w8) - spineLen (orb n w8)) :=
  ⟨le_seven_has_hnf, ⟨w8_pure, w8_leaves, w8_fold⟩, w8_not_eventually_periodic⟩

/-! ## Part 2: 11-Leaf Eternal Mod-5 Spine-Residue Avoider `w11` -/

def SS11 : Term := S ⬝ S
def SSS11 : Term := S ⬝ SS11
def S4_11 : Term := S ⬝ SSS11
def A11 : Term := S ⬝ S ⬝ SSS11 ⬝ S4_11
def B11 : Term := S ⬝ SSS11 ⬝ A11
def W11 : Term := S ⬝ SS11 ⬝ S4_11
def Base11 : Term := S ⬝ SS11 ⬝ (S ⬝ S ⬝ SSS11) ⬝ S4_11

/-- The 11-leaf eternal mod-5 avoider `w11 := S (S (S S) (S S)) S (S (S S)) S`. -/
def w11 : Term := S ⬝ (S ⬝ SS11 ⬝ SS11) ⬝ S ⬝ SSS11 ⬝ S

theorem w11_pure : PureS w11 :=
  .app (.app (.app (.app .S (.app (.app .S (.app .S .S)) (.app .S .S))) .S) (.app .S (.app .S .S))) .S

theorem w11_leaves : leaves w11 = 11 := rfl

theorem w11_fold : fold w11 = 36 := by decide

/-- Counter tower `C11 k = W11^{k+1} Base11` (`C11 0 = W11 ⬝ Base11`). -/
def C11 : Nat → Term
  | 0 => W11 ⬝ Base11
  | k + 1 => W11 ⬝ C11 k

def C11Inner : Nat → Term
  | 0 => Base11
  | k + 1 => C11 k

theorem C11_eq_W11_inner (k : Nat) : C11 k = W11 ⬝ C11Inner k := by
  cases k <;> rfl

/-- Universal 10-step engine shared by `w11_intro`, `w11_peel`, and `w11_base`:
from `apps (S ⬝ SSS11 ⬝ P ⬝ (W11 ⬝ Y)) (E :: L)` (spineLen `4 + |L|`), in 10 head steps it reaches
`apps (S ⬝ (P ⬝ (W11 ⬝ Y) ⬝ D1) ⬝ D2 ⬝ D3) (D4 :: D5 :: L)` (spineLen `5 + |L|`),
visiting spine lengths `|L| + [4, 4, 4, 3, 6, 6, 5, 6, 6, 6, 5]` (all `mod 5 ≠ 2` when `|L| % 5 = 0`,
and NEVER stepping with `Δ = +2`). -/
theorem w11_core10 (P Y E : Term) (L : List Term) (hL : L.length % 5 = 0) :
    let t := apps (S ⬝ SSS11 ⬝ P ⬝ (W11 ⬝ Y)) (E :: L)
    (∃ D1 D2 D3 D4 D5 : Term,
      orb 10 t = apps (S ⬝ (P ⬝ (W11 ⬝ Y) ⬝ D1) ⬝ D2 ⬝ D3) (D4 :: D5 :: L)) ∧
    (∀ j < 10, spineLen (orb j t) % 5 ≠ 2) ∧
    (∀ j < 10, spineLen (orb (j + 1) t) ≠ spineLen (orb j t) + 2) := by
  intro t
  let C := W11 ⬝ Y
  let M1 := P ⬝ C
  let M2 := C ⬝ M1
  let M3 := M1 ⬝ M2
  let M5 := S4_11 ⬝ Y
  let M6 := Y ⬝ M5
  let M7 := Y ⬝ M1
  let M8 := M1 ⬝ M7
  let M9 := M7 ⬝ M8
  have h0 : orb 0 t = apps (S ⬝ SSS11 ⬝ P ⬝ C) (E :: L) := rfl
  have h1 : orb 1 t = apps (S ⬝ SS11 ⬝ C ⬝ M1) (E :: L) :=
    orb_S_apps SSS11 P C (E :: L)
  have h2 : orb 2 t = apps (S ⬝ S ⬝ M1 ⬝ M2) (E :: L) := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add, h1]
    exact orb_S_apps SS11 C M1 (E :: L)
  have h3 : orb 3 t = apps (S ⬝ M2 ⬝ M3 ⬝ E) L := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add, h2]
    exact orb_S_apps S M1 M2 (E :: L)
  have h4 : orb 4 t = apps (S ⬝ SS11 ⬝ S4_11 ⬝ Y) (M1 :: E :: (M3 ⬝ E) :: L) := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add, h3]
    exact orb_S_apps M2 M3 E L
  have h5 : orb 5 t = apps (S ⬝ S ⬝ Y ⬝ M5) (M1 :: E :: (M3 ⬝ E) :: L) := by
    rw [show (5 : Nat) = 4 + 1 from rfl, orb_add, h4]
    exact orb_S_apps SS11 S4_11 Y (M1 :: E :: (M3 ⬝ E) :: L)
  have h6 : orb 6 t = apps (S ⬝ M5 ⬝ M6 ⬝ M1) (E :: (M3 ⬝ E) :: L) := by
    rw [show (6 : Nat) = 5 + 1 from rfl, orb_add, h5]
    exact orb_S_apps S Y M5 (M1 :: E :: (M3 ⬝ E) :: L)
  have h7 : orb 7 t = apps (S ⬝ SSS11 ⬝ Y ⬝ M1) ((M6 ⬝ M1) :: E :: (M3 ⬝ E) :: L) := by
    rw [show (7 : Nat) = 6 + 1 from rfl, orb_add, h6]
    exact orb_S_apps M5 M6 M1 (E :: (M3 ⬝ E) :: L)
  have h8 : orb 8 t = apps (S ⬝ SS11 ⬝ M1 ⬝ M7) ((M6 ⬝ M1) :: E :: (M3 ⬝ E) :: L) := by
    rw [show (8 : Nat) = 7 + 1 from rfl, orb_add, h7]
    exact orb_S_apps SSS11 Y M1 ((M6 ⬝ M1) :: E :: (M3 ⬝ E) :: L)
  have h9 : orb 9 t = apps (S ⬝ S ⬝ M7 ⬝ M8) ((M6 ⬝ M1) :: E :: (M3 ⬝ E) :: L) := by
    rw [show (9 : Nat) = 8 + 1 from rfl, orb_add, h8]
    exact orb_S_apps SS11 M1 M7 ((M6 ⬝ M1) :: E :: (M3 ⬝ E) :: L)
  have h10 : orb 10 t = apps (S ⬝ M8 ⬝ M9 ⬝ (M6 ⬝ M1)) (E :: (M3 ⬝ E) :: L) := by
    rw [show (10 : Nat) = 9 + 1 from rfl, orb_add, h9]
    exact orb_S_apps S M7 M8 ((M6 ⬝ M1) :: E :: (M3 ⬝ E) :: L)
  have hs0 : spineLen (orb 0 t) = 4 + L.length := by rw [h0, spineLen_apps_add]; simp [spineLen]; omega
  have hs1 : spineLen (orb 1 t) = 4 + L.length := by rw [h1, spineLen_apps_add]; simp [spineLen]; omega
  have hs2 : spineLen (orb 2 t) = 4 + L.length := by rw [h2, spineLen_apps_add]; simp [spineLen]; omega
  have hs3 : spineLen (orb 3 t) = 3 + L.length := by rw [h3, spineLen_apps_add]; rfl
  have hs4 : spineLen (orb 4 t) = 6 + L.length := by rw [h4, spineLen_apps_add]; simp [spineLen]; omega
  have hs5 : spineLen (orb 5 t) = 6 + L.length := by rw [h5, spineLen_apps_add]; simp [spineLen]; omega
  have hs6 : spineLen (orb 6 t) = 5 + L.length := by rw [h6, spineLen_apps_add]; simp [spineLen]; omega
  have hs7 : spineLen (orb 7 t) = 6 + L.length := by rw [h7, spineLen_apps_add]; simp [spineLen]; omega
  have hs8 : spineLen (orb 8 t) = 6 + L.length := by rw [h8, spineLen_apps_add]; simp [spineLen]; omega
  have hs9 : spineLen (orb 9 t) = 6 + L.length := by rw [h9, spineLen_apps_add]; simp [spineLen]; omega
  have hs10 : spineLen (orb 10 t) = 5 + L.length := by rw [h10, spineLen_apps_add]; simp [spineLen]; omega
  refine ⟨⟨M7, M9, M6 ⬝ M1, E, M3 ⬝ E, h10⟩, ?_, ?_⟩
  · intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hs0]; omega
    · rw [hs1]; omega
    · rw [hs2]; omega
    · rw [hs3]; omega
    · rw [hs4]; omega
    · rw [hs5]; omega
    · rw [hs6]; omega
    · rw [hs7]; omega
    · rw [hs8]; omega
    · rw [hs9]; omega
  · intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hs1, hs0]; omega
    · rw [hs2, hs1]; omega
    · rw [hs3, hs2]; omega
    · rw [hs4, hs3]; omega
    · rw [hs5, hs4]; omega
    · rw [hs6, hs5]; omega
    · rw [hs7, hs6]; omega
    · rw [hs8, hs7]; omega
    · rw [hs9, hs8]; omega
    · rw [hs10, hs9]; omega

/-- 3-step finish for `P = W11 ⬝ Z` (shared by `w11_intro` and `w11_peel`):
lengths `|L| + [5, 9, 9, 8]`, `L'.length = L.length + 5`, never `2 mod 5`, never `Δ = +2`. -/
theorem w11_finish_W (Z Y D1 D2 D3 D4 D5 : Term) (L : List Term) (hL : L.length % 5 = 0) :
    let t := apps (S ⬝ (W11 ⬝ Z ⬝ (W11 ⬝ Y) ⬝ D1) ⬝ D2 ⬝ D3) (D4 :: D5 :: L)
    (∃ X' : Term, ∃ L' : List Term, L'.length = L.length + 5 ∧
      orb 3 t = apps (S ⬝ (S4_11 ⬝ Z) ⬝ X' ⬝ (W11 ⬝ Y)) L') ∧
    (∀ j < 3, spineLen (orb j t) % 5 ≠ 2) ∧
    (∀ j < 3, spineLen (orb (j + 1) t) ≠ spineLen (orb j t) + 2) := by
  intro t
  let Ltail : List Term := (W11 ⬝ Y) :: D1 :: D3 :: (D2 ⬝ D3) :: D4 :: D5 :: L
  have h0 : orb 0 t = apps (S ⬝ (W11 ⬝ Z ⬝ (W11 ⬝ Y) ⬝ D1) ⬝ D2 ⬝ D3) (D4 :: D5 :: L) := rfl
  have h1 : orb 1 t = apps (S ⬝ SS11 ⬝ S4_11 ⬝ Z) Ltail :=
    orb_S_apps (W11 ⬝ Z ⬝ (W11 ⬝ Y) ⬝ D1) D2 D3 (D4 :: D5 :: L)
  have h2 : orb 2 t = apps (S ⬝ S ⬝ Z ⬝ (S4_11 ⬝ Z)) Ltail := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add, h1]
    exact orb_S_apps SS11 S4_11 Z Ltail
  have h3 : orb 3 t = apps (S ⬝ (S4_11 ⬝ Z) ⬝ (Z ⬝ (S4_11 ⬝ Z)) ⬝ (W11 ⬝ Y))
      (D1 :: D3 :: (D2 ⬝ D3) :: D4 :: D5 :: L) := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add, h2]
    exact orb_S_apps S Z (S4_11 ⬝ Z) Ltail
  have hs0 : spineLen (orb 0 t) = 5 + L.length := by rw [h0, spineLen_apps_add]; simp [spineLen]; omega
  have hs1 : spineLen (orb 1 t) = 9 + L.length := by rw [h1, spineLen_apps_add]; simp [spineLen, Ltail]; omega
  have hs2 : spineLen (orb 2 t) = 9 + L.length := by rw [h2, spineLen_apps_add]; simp [spineLen, Ltail]; omega
  have hs3 : spineLen (orb 3 t) = 8 + L.length := by rw [h3, spineLen_apps_add]; simp [spineLen]; omega
  refine ⟨⟨Z ⬝ (S4_11 ⬝ Z), D1 :: D3 :: (D2 ⬝ D3) :: D4 :: D5 :: L, by simp, h3⟩, ?_, ?_⟩
  · intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [hs0]; omega
    · rw [hs1]; omega
    · rw [hs2]; omega
  · intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [hs1, hs0]; omega
    · rw [hs2, hs1]; omega
    · rw [hs3, hs2]; omega

/-- 3-step finish for `P = Base11` (used by `w11_base`):
lengths `|L| + [5, 9, 9, 8]`, `L'.length = L.length + 5`, never `2 mod 5`, never `Δ = +2`. -/
theorem w11_finish_Base (Y D1 D2 D3 D4 D5 : Term) (L : List Term) (hL : L.length % 5 = 0) :
    let t := apps (S ⬝ (Base11 ⬝ (W11 ⬝ Y) ⬝ D1) ⬝ D2 ⬝ D3) (D4 :: D5 :: L)
    (∃ L' : List Term, L'.length = L.length + 5 ∧
      orb 3 t = apps (S ⬝ A11 ⬝ B11 ⬝ (W11 ⬝ Y)) L') ∧
    (∀ j < 3, spineLen (orb j t) % 5 ≠ 2) ∧
    (∀ j < 3, spineLen (orb (j + 1) t) ≠ spineLen (orb j t) + 2) := by
  intro t
  let Ltail : List Term := (W11 ⬝ Y) :: D1 :: D3 :: (D2 ⬝ D3) :: D4 :: D5 :: L
  have h0 : orb 0 t = apps (S ⬝ (Base11 ⬝ (W11 ⬝ Y) ⬝ D1) ⬝ D2 ⬝ D3) (D4 :: D5 :: L) := rfl
  have h1 : orb 1 t = apps (S ⬝ SS11 ⬝ (S ⬝ S ⬝ SSS11) ⬝ S4_11) Ltail :=
    orb_S_apps (Base11 ⬝ (W11 ⬝ Y) ⬝ D1) D2 D3 (D4 :: D5 :: L)
  have h2 : orb 2 t = apps (S ⬝ S ⬝ S4_11 ⬝ A11) Ltail := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add, h1]
    exact orb_S_apps SS11 (S ⬝ S ⬝ SSS11) S4_11 Ltail
  have h3 : orb 3 t = apps (S ⬝ A11 ⬝ B11 ⬝ (W11 ⬝ Y))
      (D1 :: D3 :: (D2 ⬝ D3) :: D4 :: D5 :: L) := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add, h2]
    exact orb_S_apps S S4_11 A11 Ltail
  have hs0 : spineLen (orb 0 t) = 5 + L.length := by rw [h0, spineLen_apps_add]; simp [spineLen]; omega
  have hs1 : spineLen (orb 1 t) = 9 + L.length := by rw [h1, spineLen_apps_add]; simp [spineLen, Ltail]; omega
  have hs2 : spineLen (orb 2 t) = 9 + L.length := by rw [h2, spineLen_apps_add]; simp [spineLen, Ltail]; omega
  have hs3 : spineLen (orb 3 t) = 8 + L.length := by rw [h3, spineLen_apps_add]; simp [spineLen]; omega
  refine ⟨⟨D1 :: D3 :: (D2 ⬝ D3) :: D4 :: D5 :: L, by simp, h3⟩, ?_, ?_⟩
  · intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [hs0]; omega
    · rw [hs1]; omega
    · rw [hs2]; omega
  · intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [hs1, hs0]; omega
    · rw [hs2, hs1]; omega
    · rw [hs3, hs2]; omega

/-- Intro block of `w11` (16 steps = 3 + `w11_core10` + `w11_finish_W`):
from `apps (S ⬝ A11 ⬝ B11 ⬝ (W11 ⬝ Z)) L`, in 16 steps reaches
`apps (S ⬝ (S4_11 ⬝ Z) ⬝ X' ⬝ (W11 ⬝ (W11 ⬝ Z))) L'` with `|L'| = |L| + 5`,
avoiding `2 mod 5` throughout and hitting `Δ = +2` uniquely at step `0`. -/
theorem w11_intro (Z : Term) (L : List Term) (hL : L.length % 5 = 0) :
    let t := apps (S ⬝ A11 ⬝ B11 ⬝ (W11 ⬝ Z)) L
    (∃ X' : Term, ∃ L' : List Term, L'.length = L.length + 5 ∧
      orb 16 t = apps (S ⬝ (S4_11 ⬝ Z) ⬝ X' ⬝ (W11 ⬝ (W11 ⬝ Z))) L') ∧
    (∀ j < 16, spineLen (orb j t) % 5 ≠ 2) ∧
    spineLen (orb 1 t) = spineLen (orb 0 t) + 2 ∧
    (∀ j, 1 ≤ j → j < 16 → spineLen (orb (j + 1) t) ≠ spineLen (orb j t) + 2) := by
  intro t
  let C := W11 ⬝ Z
  have h0 : orb 0 t = apps (S ⬝ A11 ⬝ B11 ⬝ C) L := rfl
  have h1 : orb 1 t = apps (S ⬝ S ⬝ SSS11 ⬝ S4_11) (C :: (B11 ⬝ C) :: L) :=
    orb_S_apps A11 B11 C L
  have h2 : orb 2 t = apps (S ⬝ S4_11 ⬝ W11 ⬝ C) ((B11 ⬝ C) :: L) := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add, h1]
    exact orb_S_apps S SSS11 S4_11 (C :: (B11 ⬝ C) :: L)
  have h3 : orb 3 t = apps (S ⬝ SSS11 ⬝ C ⬝ (W11 ⬝ C)) ((B11 ⬝ C) :: L) := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add, h2]
    exact orb_S_apps S4_11 W11 C ((B11 ⬝ C) :: L)
  have hs0 : spineLen (orb 0 t) = 3 + L.length := by rw [h0, spineLen_apps_add]; rfl
  have hs1 : spineLen (orb 1 t) = 5 + L.length := by rw [h1, spineLen_apps_add]; simp [spineLen]; omega
  have hs2 : spineLen (orb 2 t) = 4 + L.length := by rw [h2, spineLen_apps_add]; simp [spineLen]; omega
  have hs3 : spineLen (orb 3 t) = 4 + L.length := by rw [h3, spineLen_apps_add]; simp [spineLen]; omega
  rcases w11_core10 C C (B11 ⬝ C) L hL with ⟨⟨D1, D2, D3, D4, D5, h10⟩, hc_mod, hc_no2⟩
  have h13 : orb 13 t = apps (S ⬝ (C ⬝ (W11 ⬝ C) ⬝ D1) ⬝ D2 ⬝ D3) (D4 :: D5 :: L) := by
    rw [show (13 : Nat) = 3 + 10 from rfl, orb_add, h3]; exact h10
  rcases w11_finish_W Z C D1 D2 D3 D4 D5 L hL with ⟨⟨X', L', hL'len, h3f⟩, hf_mod, hf_no2⟩
  have h16 : orb 16 t = apps (S ⬝ (S4_11 ⬝ Z) ⬝ X' ⬝ (W11 ⬝ C)) L' := by
    rw [show (16 : Nat) = 13 + 3 from rfl, orb_add, h13]; exact h3f
  refine ⟨⟨X', L', hL'len, h16⟩, ?_, by rw [hs1, hs0]; omega, ?_⟩
  · intro j hj
    rcases Nat.lt_or_ge j 3 with hlt | hge
    · have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · rw [hs0]; omega
      · rw [hs1]; omega
      · rw [hs2]; omega
    · rcases Nat.lt_or_ge j 13 with hlt2 | hge2
      · rw [show j = 3 + (j - 3) from by omega, orb_add, h3]
        exact hc_mod (j - 3) (by omega)
      · rw [show j = 13 + (j - 13) from by omega, orb_add, h13]
        exact hf_mod (j - 13) (by omega)
  · intro j hj1 hjlt
    rcases Nat.lt_or_ge j 3 with hlt | hge
    · have hcases : j = 1 ∨ j = 2 := by omega
      rcases hcases with rfl | rfl
      · rw [hs2, hs1]; omega
      · rw [hs3, hs2]; omega
    · rcases Nat.lt_or_ge j 13 with hlt2 | hge2
      · have hEq1 : orb j t = orb (j - 3) (apps (S ⬝ SSS11 ⬝ C ⬝ (W11 ⬝ C)) ((B11 ⬝ C) :: L)) := by
          conv => lhs; rw [show j = 3 + (j - 3) from by omega]
          rw [orb_add, h3]
        have hEq2 : orb (j + 1) t = orb (j - 3 + 1) (apps (S ⬝ SSS11 ⬝ C ⬝ (W11 ⬝ C)) ((B11 ⬝ C) :: L)) := by
          conv => lhs; rw [show j + 1 = 3 + (j - 3 + 1) from by omega]
          rw [orb_add, h3]
        rw [hEq2, hEq1]; exact hc_no2 (j - 3) (by omega)
      · have hEq1 : orb j t = orb (j - 13) (apps (S ⬝ (C ⬝ (W11 ⬝ C) ⬝ D1) ⬝ D2 ⬝ D3) (D4 :: D5 :: L)) := by
          conv => lhs; rw [show j = 13 + (j - 13) from by omega]
          rw [orb_add, h13]
        have hEq2 : orb (j + 1) t = orb (j - 13 + 1) (apps (S ⬝ (C ⬝ (W11 ⬝ C) ⬝ D1) ⬝ D2 ⬝ D3) (D4 :: D5 :: L)) := by
          conv => lhs; rw [show j + 1 = 13 + (j - 13 + 1) from by omega]
          rw [orb_add, h13]
        rw [hEq2, hEq1]; exact hf_no2 (j - 13) (by omega)

/-- Peel block of `w11` (14 steps = 1 + `w11_core10` + `w11_finish_W`):
from `apps (S ⬝ (S4_11 ⬝ (W11 ⬝ Z)) ⬝ X ⬝ (W11 ⬝ Y)) L`, in 14 steps reaches
`apps (S ⬝ (S4_11 ⬝ Z) ⬝ X' ⬝ (W11 ⬝ Y)) L'` with `|L'| = |L| + 5`,
avoiding `2 mod 5` throughout and NEVER stepping with `Δ = +2`. -/
theorem w11_peel (Z X Y : Term) (L : List Term) (hL : L.length % 5 = 0) :
    let t := apps (S ⬝ (S4_11 ⬝ (W11 ⬝ Z)) ⬝ X ⬝ (W11 ⬝ Y)) L
    (∃ X' : Term, ∃ L' : List Term, L'.length = L.length + 5 ∧
      orb 14 t = apps (S ⬝ (S4_11 ⬝ Z) ⬝ X' ⬝ (W11 ⬝ Y)) L') ∧
    (∀ j < 14, spineLen (orb j t) % 5 ≠ 2) ∧
    (∀ j < 14, spineLen (orb (j + 1) t) ≠ spineLen (orb j t) + 2) := by
  intro t
  let C := W11 ⬝ Y
  have h0 : orb 0 t = apps (S ⬝ (S4_11 ⬝ (W11 ⬝ Z)) ⬝ X ⬝ C) L := rfl
  have h1 : orb 1 t = apps (S ⬝ SSS11 ⬝ (W11 ⬝ Z) ⬝ C) ((X ⬝ C) :: L) :=
    orb_S_apps (S4_11 ⬝ (W11 ⬝ Z)) X C L
  have hs0 : spineLen (orb 0 t) = 3 + L.length := by rw [h0, spineLen_apps_add]; rfl
  have hs1 : spineLen (orb 1 t) = 4 + L.length := by rw [h1, spineLen_apps_add]; simp [spineLen]; omega
  rcases w11_core10 (W11 ⬝ Z) Y (X ⬝ C) L hL with ⟨⟨D1, D2, D3, D4, D5, h10⟩, hc_mod, hc_no2⟩
  have h11 : orb 11 t = apps (S ⬝ (W11 ⬝ Z ⬝ C ⬝ D1) ⬝ D2 ⬝ D3) (D4 :: D5 :: L) := by
    rw [show (11 : Nat) = 1 + 10 from rfl, orb_add, h1]; exact h10
  rcases w11_finish_W Z Y D1 D2 D3 D4 D5 L hL with ⟨⟨X', L', hL'len, h3f⟩, hf_mod, hf_no2⟩
  have h14 : orb 14 t = apps (S ⬝ (S4_11 ⬝ Z) ⬝ X' ⬝ C) L' := by
    rw [show (14 : Nat) = 11 + 3 from rfl, orb_add, h11]; exact h3f
  refine ⟨⟨X', L', hL'len, h14⟩, ?_, ?_⟩
  · intro j hj
    cases j with
    | zero => rw [hs0]; omega
    | succ j' =>
      rcases Nat.lt_or_ge j' 10 with hlt | hge
      · rw [show j' + 1 = 1 + j' from by omega, orb_add, h1]; exact hc_mod j' hlt
      · rw [show j' + 1 = 11 + (j' - 10) from by omega, orb_add, h11]; exact hf_mod (j' - 10) (by omega)
  · intro j hj
    cases j with
    | zero => rw [hs1, hs0]; omega
    | succ j' =>
      rcases Nat.lt_or_ge j' 10 with hlt | hge
      · have hEq1 : orb (j' + 1) t = orb j' (apps (S ⬝ SSS11 ⬝ (W11 ⬝ Z) ⬝ C) ((X ⬝ C) :: L)) := by
          conv => lhs; rw [show j' + 1 = 1 + j' from by omega]
          rw [orb_add, h1]
        have hEq2 : orb (j' + 1 + 1) t = orb (j' + 1) (apps (S ⬝ SSS11 ⬝ (W11 ⬝ Z) ⬝ C) ((X ⬝ C) :: L)) := by
          conv => lhs; rw [show j' + 1 + 1 = 1 + (j' + 1) from by omega]
          rw [orb_add, h1]
        rw [hEq2, hEq1]; exact hc_no2 j' hlt
      · have hEq1 : orb (j' + 1) t = orb (j' - 10) (apps (S ⬝ (W11 ⬝ Z ⬝ C ⬝ D1) ⬝ D2 ⬝ D3) (D4 :: D5 :: L)) := by
          conv => lhs; rw [show j' + 1 = 11 + (j' - 10) from by omega]
          rw [orb_add, h11]
        have hEq2 : orb (j' + 1 + 1) t = orb (j' - 10 + 1) (apps (S ⬝ (W11 ⬝ Z ⬝ C ⬝ D1) ⬝ D2 ⬝ D3) (D4 :: D5 :: L)) := by
          conv => lhs; rw [show j' + 1 + 1 = 11 + (j' - 10 + 1) from by omega]
          rw [orb_add, h11]
        rw [hEq2, hEq1]; exact hf_no2 (j' - 10) (by omega)

/-- Base block of `w11` (14 steps = 1 + `w11_core10` + `w11_finish_Base`):
from `apps (S ⬝ (S4_11 ⬝ Base11) ⬝ X ⬝ (W11 ⬝ Y)) L`, in 14 steps returns to
`apps (S ⬝ A11 ⬝ B11 ⬝ (W11 ⬝ Y)) L'` with `|L'| = |L| + 5`,
avoiding `2 mod 5` throughout and NEVER stepping with `Δ = +2`. -/
theorem w11_base (X Y : Term) (L : List Term) (hL : L.length % 5 = 0) :
    let t := apps (S ⬝ (S4_11 ⬝ Base11) ⬝ X ⬝ (W11 ⬝ Y)) L
    (∃ L' : List Term, L'.length = L.length + 5 ∧
      orb 14 t = apps (S ⬝ A11 ⬝ B11 ⬝ (W11 ⬝ Y)) L') ∧
    (∀ j < 14, spineLen (orb j t) % 5 ≠ 2) ∧
    (∀ j < 14, spineLen (orb (j + 1) t) ≠ spineLen (orb j t) + 2) := by
  intro t
  let C := W11 ⬝ Y
  have h0 : orb 0 t = apps (S ⬝ (S4_11 ⬝ Base11) ⬝ X ⬝ C) L := rfl
  have h1 : orb 1 t = apps (S ⬝ SSS11 ⬝ Base11 ⬝ C) ((X ⬝ C) :: L) :=
    orb_S_apps (S4_11 ⬝ Base11) X C L
  have hs0 : spineLen (orb 0 t) = 3 + L.length := by rw [h0, spineLen_apps_add]; rfl
  have hs1 : spineLen (orb 1 t) = 4 + L.length := by rw [h1, spineLen_apps_add]; simp [spineLen]; omega
  rcases w11_core10 Base11 Y (X ⬝ C) L hL with ⟨⟨D1, D2, D3, D4, D5, h10⟩, hc_mod, hc_no2⟩
  have h11 : orb 11 t = apps (S ⬝ (Base11 ⬝ C ⬝ D1) ⬝ D2 ⬝ D3) (D4 :: D5 :: L) := by
    rw [show (11 : Nat) = 1 + 10 from rfl, orb_add, h1]; exact h10
  rcases w11_finish_Base Y D1 D2 D3 D4 D5 L hL with ⟨⟨L', hL'len, h3f⟩, hf_mod, hf_no2⟩
  have h14 : orb 14 t = apps (S ⬝ A11 ⬝ B11 ⬝ C) L' := by
    rw [show (14 : Nat) = 11 + 3 from rfl, orb_add, h11]; exact h3f
  refine ⟨⟨L', hL'len, h14⟩, ?_, ?_⟩
  · intro j hj
    cases j with
    | zero => rw [hs0]; omega
    | succ j' =>
      rcases Nat.lt_or_ge j' 10 with hlt | hge
      · rw [show j' + 1 = 1 + j' from by omega, orb_add, h1]; exact hc_mod j' hlt
      · rw [show j' + 1 = 11 + (j' - 10) from by omega, orb_add, h11]; exact hf_mod (j' - 10) (by omega)
  · intro j hj
    cases j with
    | zero => rw [hs1, hs0]; omega
    | succ j' =>
      rcases Nat.lt_or_ge j' 10 with hlt | hge
      · have hEq1 : orb (j' + 1) t = orb j' (apps (S ⬝ SSS11 ⬝ Base11 ⬝ C) ((X ⬝ C) :: L)) := by
          conv => lhs; rw [show j' + 1 = 1 + j' from by omega]
          rw [orb_add, h1]
        have hEq2 : orb (j' + 1 + 1) t = orb (j' + 1) (apps (S ⬝ SSS11 ⬝ Base11 ⬝ C) ((X ⬝ C) :: L)) := by
          conv => lhs; rw [show j' + 1 + 1 = 1 + (j' + 1) from by omega]
          rw [orb_add, h1]
        rw [hEq2, hEq1]; exact hc_no2 j' hlt
      · have hEq1 : orb (j' + 1) t = orb (j' - 10) (apps (S ⬝ (Base11 ⬝ C ⬝ D1) ⬝ D2 ⬝ D3) (D4 :: D5 :: L)) := by
          conv => lhs; rw [show j' + 1 = 11 + (j' - 10) from by omega]
          rw [orb_add, h11]
        have hEq2 : orb (j' + 1 + 1) t = orb (j' - 10 + 1) (apps (S ⬝ (Base11 ⬝ C ⬝ D1) ⬝ D2 ⬝ D3) (D4 :: D5 :: L)) := by
          conv => lhs; rw [show j' + 1 + 1 = 11 + (j' - 10 + 1) from by omega]
          rw [orb_add, h11]
        rw [hEq2, hEq1]; exact hf_no2 (j' - 10) (by omega)

/-- Peeling `k` layers of `C11Inner k` down to `Base11` and finishing via `w11_base`:
takes `14 * (k + 1)` steps, increases `L.length` by `5 * (k + 1)`, avoids `2 mod 5`, never hits `Δ = +2`. -/
theorem w11_peel_all : ∀ (k : Nat) (X Y : Term) (L : List Term), L.length % 5 = 0 →
    let t := apps (S ⬝ (S4_11 ⬝ C11Inner k) ⬝ X ⬝ (W11 ⬝ Y)) L
    (∃ L' : List Term, L'.length = L.length + 5 * (k + 1) ∧
      orb (14 * (k + 1)) t = apps (S ⬝ A11 ⬝ B11 ⬝ (W11 ⬝ Y)) L') ∧
    (∀ j < 14 * (k + 1), spineLen (orb j t) % 5 ≠ 2) ∧
    (∀ j < 14 * (k + 1), spineLen (orb (j + 1) t) ≠ spineLen (orb j t) + 2)
  | 0, X, Y, L, hL => w11_base X Y L hL
  | k + 1, X, Y, L, hL => by
    intro t
    have hpeel := w11_peel (C11Inner k) X Y L hL
    -- Note: `C11Inner (k + 1) = C11 k = W11 ⬝ C11Inner k`!
    have hCeq : C11Inner (k + 1) = W11 ⬝ C11Inner k := C11_eq_W11_inner k
    rw [← hCeq] at hpeel
    rcases hpeel with ⟨⟨X', L1, hL1len, h14⟩, hp_mod, hp_no2⟩
    have hL1 : L1.length % 5 = 0 := by omega
    rcases w11_peel_all k X' Y L1 hL1 with ⟨⟨L', hL'len, hrest⟩, hr_mod, hr_no2⟩
    refine ⟨⟨L', by omega, ?_⟩, ?_, ?_⟩
    · rw [show 14 * (k + 1 + 1) = 14 + 14 * (k + 1) from by omega, orb_add, h14]
      exact hrest
    · intro j hj
      rcases Nat.lt_or_ge j 14 with hlt | hge
      · exact hp_mod j hlt
      · rw [show j = 14 + (j - 14) from by omega, orb_add, h14]
        exact hr_mod (j - 14) (by omega)
    · intro j hj
      rcases Nat.lt_or_ge j 14 with hlt | hge
      · exact hp_no2 j hlt
      · have hEq1 : orb j t = orb (j - 14) (apps (S ⬝ (S4_11 ⬝ C11Inner k) ⬝ X' ⬝ (W11 ⬝ Y)) L1) := by
          conv => lhs; rw [show j = 14 + (j - 14) from by omega]
          rw [orb_add, h14]
        have hEq2 : orb (j + 1) t = orb (j - 14 + 1) (apps (S ⬝ (S4_11 ⬝ C11Inner k) ⬝ X' ⬝ (W11 ⬝ Y)) L1) := by
          conv => lhs; rw [show j + 1 = 14 + (j - 14 + 1) from by omega]
          rw [orb_add, h14]
        rw [hEq2, hEq1]; exact hr_no2 (j - 14) (by omega)

/-- **Exact 1-Stage Recurrence for 11-Leaf `w11`**:
From `apps (S ⬝ A11 ⬝ B11 ⬝ C11 k) L` (with `L.length % 5 = 0`), in `30 + 14 * k` steps it reaches
`apps (S ⬝ A11 ⬝ B11 ⬝ C11 (k + 1)) L'` with `L'.length = L.length + 5 * (k + 2)`,
avoiding `2 mod 5` at EVERY step and hitting `Δ = +2` uniquely at step `0`. -/
theorem w11_stage_step (k : Nat) (L : List Term) (hL : L.length % 5 = 0) :
    let t := apps (S ⬝ A11 ⬝ B11 ⬝ C11 k) L
    (∃ L' : List Term, L'.length = L.length + 5 * (k + 2) ∧
      orb (30 + 14 * k) t = apps (S ⬝ A11 ⬝ B11 ⬝ C11 (k + 1)) L') ∧
    (∀ j < 30 + 14 * k, spineLen (orb j t) % 5 ≠ 2) ∧
    spineLen (orb 1 t) = spineLen (orb 0 t) + 2 ∧
    (∀ j, 1 ≤ j → j < 30 + 14 * k → spineLen (orb (j + 1) t) ≠ spineLen (orb j t) + 2) := by
  intro t
  have hCeq : C11 k = W11 ⬝ C11Inner k := C11_eq_W11_inner k
  have hint := w11_intro (C11Inner k) L hL
  rw [← hCeq] at hint
  rcases hint with ⟨⟨X', L1, hL1len, h16⟩, hi_mod, hi_sp, hi_no2⟩
  have hL1 : L1.length % 5 = 0 := by omega
  rcases w11_peel_all k X' (C11 k) L1 hL1 with ⟨⟨L', hL'len, hpeel⟩, hp_mod, hp_no2⟩
  have hfin : orb (30 + 14 * k) t = apps (S ⬝ A11 ⬝ B11 ⬝ C11 (k + 1)) L' := by
    rw [show 30 + 14 * k = 16 + 14 * (k + 1) from by omega, orb_add, h16]
    exact hpeel
  refine ⟨⟨L', by omega, hfin⟩, ?_, hi_sp, ?_⟩
  · intro j hj
    rcases Nat.lt_or_ge j 16 with hlt | hge
    · exact hi_mod j hlt
    · rw [show j = 16 + (j - 16) from by omega, orb_add, h16]
      exact hp_mod (j - 16) (by omega)
  · intro j hj1 hjlt
    rcases Nat.lt_or_ge j 16 with hlt | hge
    · exact hi_no2 j hj1 hlt
    · have hEq1 : orb j t = orb (j - 16) (apps (S ⬝ (S4_11 ⬝ C11Inner k) ⬝ X' ⬝ (W11 ⬝ C11 k)) L1) := by
        conv => lhs; rw [show j = 16 + (j - 16) from by omega]
        rw [orb_add, h16]
      have hEq2 : orb (j + 1) t = orb (j - 16 + 1) (apps (S ⬝ (S4_11 ⬝ C11Inner k) ⬝ X' ⬝ (W11 ⬝ C11 k)) L1) := by
        conv => lhs; rw [show j + 1 = 16 + (j - 16 + 1) from by omega]
        rw [orb_add, h16]
      rw [hEq2, hEq1]; exact hp_no2 (j - 16) (by omega)

/-- Exact entry of `w11` at step 19 into `apps (S ⬝ A11 ⬝ B11 ⬝ C11 0) L₀` with `L₀.length = 5`. -/
theorem w11_init19 :
    ∃ L₀ : List Term, L₀.length = 5 ∧ orb 19 w11 = apps (S ⬝ A11 ⬝ B11 ⬝ C11 0) L₀ := by
  let p := headArgs (orb 19 w11)
  have hchk : (p.1 == S && p.2.take 3 == [A11, B11, C11 0] && p.2.length == 8) = true := by decide
  have hp1 : p.1 = S := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.1.1
  have hp2 : p.2.take 3 = [A11, B11, C11 0] := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.1.2
  have hplen : p.2.length = 8 := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.2
  refine ⟨p.2.drop 3, by simp [hplen], ?_⟩
  have hsplit : p.2 = [A11, B11, C11 0] ++ p.2.drop 3 := by
    rw [← hp2, List.take_append_drop]
  have happ : apps p.1 p.2 = orb 19 w11 := apps_headArgs (orb 19 w11)
  rw [← happ, hp1, hsplit]
  rfl

/-- Prefix steps `0..18` of `w11` all avoid `spineLen % 5 = 2`. -/
theorem w11_prefix_avoids_mod5 : ∀ j < 19, spineLen (orb j w11) % 5 ≠ 2 := by
  have h : (List.range 19).all (fun j => decide (spineLen (orb j w11) % 5 ≠ 2)) = true := by
    decide
  intro j hj
  have hmem : j ∈ List.range 19 := List.mem_range.mpr hj
  exact of_decide_eq_true (List.all_eq_true.mp h j hmem)

/-- Stage-`k` start time for `w11`: `19, 49, 93, 151, ...` (gaps `30 + 14 * k`). -/
def stageStep11 : Nat → Nat
  | 0 => 19
  | k + 1 => stageStep11 k + (30 + 14 * k)

theorem w11_stage_orbit : ∀ k : Nat,
    ∃ L : List Term, L.length % 5 = 0 ∧ orb (stageStep11 k) w11 = apps (S ⬝ A11 ⬝ B11 ⬝ C11 k) L
  | 0 => by
    rcases w11_init19 with ⟨L₀, hlen, h19⟩
    exact ⟨L₀, by omega, h19⟩
  | k + 1 => by
    rcases w11_stage_orbit k with ⟨L, hL5, hk⟩
    rcases (w11_stage_step k L hL5).1 with ⟨L', hL'len, hnext⟩
    exact ⟨L', by omega, by rw [stageStep11, orb_add, hk]; exact hnext⟩

theorem stageStep11_ge (k : Nat) : k ≤ stageStep11 k := by
  induction k with
  | zero => simp [stageStep11]
  | succ m ih => simp only [stageStep11]; omega

/-- Locate any `n ≥ 19` inside a unique stage `[stageStep11 k, stageStep11 (k + 1))`. -/
theorem stageStep11_cover (n : Nat) (hn : 19 ≤ n) :
    ∃ k : Nat, stageStep11 k ≤ n ∧ n < stageStep11 (k + 1) := by
  induction n with
  | zero => exfalso; omega
  | succ m ih =>
    rcases Nat.lt_or_ge m 19 with hlt | hge
    · exact ⟨0, by simp [stageStep11]; omega, by simp [stageStep11]; omega⟩
    · rcases ih hge with ⟨k, hk1, hk2⟩
      rcases Nat.lt_or_ge (m + 1) (stageStep11 (k + 1)) with hlt' | hge'
      · exact ⟨k, by omega, hlt'⟩
      · exact ⟨k + 1, by omega, by show m + 1 < stageStep11 (k + 1) + (30 + 14 * (k + 1)); omega⟩

/-- **11-Leaf Eternal Mod-5 Spine-Residue Avoidance (`w11_avoids_mod5`)**:
For EVERY `n : Nat`, `spineLen (orb n w11) % 5 ≠ 2`. -/
theorem w11_avoids_mod5 (n : Nat) : spineLen (orb n w11) % 5 ≠ 2 := by
  rcases Nat.lt_or_ge n 19 with hlt | hge
  · exact w11_prefix_avoids_mod5 n hlt
  · rcases stageStep11_cover n hge with ⟨k, hk1, hk2⟩
    rcases w11_stage_orbit k with ⟨L, hL5, hk⟩
    have hmod := (w11_stage_step k L hL5).2.1
    rw [show n = stageStep11 k + (n - stageStep11 k) from by omega, orb_add, hk]
    exact hmod (n - stageStep11 k) (by simp only [stageStep11] at hk2; omega)

/-- **11-Leaf Non-Periodicity (`w11_not_eventually_periodic`)**:
The spine-length delta sequence of `w11` hits `Δ = +2` at `stageStep11 k` and nowhere inside
`(stageStep11 k, stageStep11 (k + 1))`, with gaps `30 + 14 * k → ∞`. -/
theorem w11_not_eventually_periodic :
    ¬ ∃ N p : Nat, 0 < p ∧ ∀ n, N ≤ n →
      spineLen (orb (n + p + 1) w11) - spineLen (orb (n + p) w11) =
      spineLen (orb (n + 1) w11) - spineLen (orb n w11) := by
  rintro ⟨N, p, hp, hper⟩
  let k := N + p
  have hNk : N ≤ stageStep11 k := Nat.le_trans (by omega) (stageStep11_ge k)
  rcases w11_stage_orbit k with ⟨L, hL5, hk⟩
  have hsp := (w11_stage_step k L hL5).2.2.1
  have hno := (w11_stage_step k L hL5).2.2.2 p hp (by omega)
  have heq := hper (stageStep11 k) hNk
  have h1 : spineLen (orb (stageStep11 k + 1) w11) - spineLen (orb (stageStep11 k) w11) = 2 := by
    rw [orb_add, hk]; change spineLen (orb 1 _) - spineLen (orb 0 _) = 2; omega
  rw [h1] at heq
  apply hno
  have ha : orb (stageStep11 k + p) w11 = orb p (apps (S ⬝ A11 ⬝ B11 ⬝ C11 k) L) := by
    rw [orb_add, hk]
  have hb : orb (stageStep11 k + p + 1) w11 = orb (p + 1) (apps (S ⬝ A11 ⬝ B11 ⬝ C11 k) L) := by
    rw [show stageStep11 k + p + 1 = stageStep11 k + (p + 1) from by omega, orb_add, hk]
  rw [← ha, ← hb]; omega

/-- Padding `w11` by `d` frozen `S` arguments on the right shifts `spineLen` by `+d` at every step. -/
def padS : Nat → Term → Term
  | 0, t => t
  | d + 1, t => padS d t ⬝ S

theorem padS_pure (d : Nat) {t : Term} (ht : PureS t) : PureS (padS d t) := by
  induction d with
  | zero => exact ht
  | succ k ih => exact .app ih .S

theorem padS_fold36 (d : Nat) {t : Term} (h36 : fold t = 36) : fold (padS d t) = 36 := by
  induction d with
  | zero => exact h36
  | succ k ih => show β (fold (padS k t)) 0 = 36; rw [ih]; rfl

theorem padS_leaves (d : Nat) (t : Term) : leaves (padS d t) = leaves t + d := by
  induction d with
  | zero => rfl
  | succ k ih => show leaves (padS k t) + 1 = leaves t + (k + 1); omega

theorem padS_orb (d : Nat) {t : Term} (ht : PureS t) (h36 : fold t = 36) (n : Nat) :
    orb n (padS d t) = padS d (orb n t) := by
  induction d with
  | zero => rfl
  | succ k ih =>
    have hpk := padS_pure k ht
    have hfk := padS_fold36 k h36
    show orb n (padS k t ⬝ S) = padS k (orb n t) ⬝ S
    rw [orb_app_frozen hpk hfk S .S n, ih]

theorem padS_spineLen (d : Nat) (t : Term) : spineLen (padS d t) = spineLen t + d := by
  induction d with
  | zero => rfl
  | succ k ih => show spineLen (padS k t) + 1 = spineLen t + (k + 1); omega

/-- For EVERY residue `r : Fin 5`, there is a closed pure-`S` `fold = 36` term of size `≤ 15`
whose head-reduction orbit avoids `r mod 5` forever. -/
theorem w11_avoids_mod5_all_residues (r : Fin 5) :
    ∃ t : Term, PureS t ∧ fold t = 36 ∧ leaves t ≤ 15 ∧ ∀ n : Nat, spineLen (orb n t) % 5 ≠ r.val := by
  have hd : (r.val + 3) % 5 < 5 := Nat.mod_lt _ (by decide)
  refine ⟨padS ((r.val + 3) % 5) w11, padS_pure _ w11_pure, padS_fold36 _ w11_fold, ?_, ?_⟩
  · rw [padS_leaves, w11_leaves]; omega
  · intro n
    rw [padS_orb _ w11_pure w11_fold n, padS_spineLen]
    have h := w11_avoids_mod5 n
    have hr : r.val < 5 := r.isLt
    omega

/-- The 5-state left-only cyclic automaton `spineMod5Aut` (`eval t = spineLen t % 5`). -/
def spineMod5Aut : TreeAut (Fin 5) where
  N := 5
  qS := ⟨0, by decide⟩
  qK := ⟨0, by decide⟩
  qI := ⟨0, by decide⟩
  app := fun x _ => ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
  out := id

theorem spineMod5Aut_left_only (x y₁ y₂ : Fin 5) :
    spineMod5Aut.app x y₁ = spineMod5Aut.app x y₂ := rfl

theorem spineMod5Aut_eval : ∀ {t : Term}, PureS t → (spineMod5Aut.eval t).val = spineLen t % 5
  | _, .S => rfl
  | _, .app hf _ => by
    have ih := spineMod5Aut_eval hf
    show ((spineMod5Aut.eval _).val + 1) % 5 = (spineLen _ + 1) % 5
    rw [ih]; omega

theorem spineMod5Aut_actL_val : ∀ (L : List Term) (q : Fin spineMod5Aut.N),
    (actL spineMod5Aut L q).val = (q.val + L.length) % 5
  | [], q => by
    simp only [actL, List.foldl_nil, List.length_nil, Nat.add_zero]
    have hlt : q.val < 5 := q.isLt
    exact (Nat.mod_eq_of_lt hlt).symm
  | w :: L, q => by
    have ih := spineMod5Aut_actL_val L (spineMod5Aut.app q (spineMod5Aut.eval w))
    change (actL spineMod5Aut L (spineMod5Aut.app q (spineMod5Aut.eval w))).val =
      (q.val + (L.length + 1)) % 5
    rw [ih]
    show ((q.val + 1) % 5 + L.length) % 5 = (q.val + (L.length + 1)) % 5
    omega

theorem spineMod5Aut_non_collapsing (L : List Term) : ¬ OutConst spineMod5Aut L := by
  intro hc
  have h01 := hc ⟨0, by decide⟩ ⟨1, by decide⟩
  have hv : (actL spineMod5Aut L ⟨0, by decide⟩).val =
      (actL spineMod5Aut L ⟨1, by decide⟩).val := congrArg Fin.val h01
  rw [spineMod5Aut_actL_val, spineMod5Aut_actL_val] at hv
  have h0 : (⟨0, by decide⟩ : Fin spineMod5Aut.N).val = 0 := rfl
  have h1 : (⟨1, by decide⟩ : Fin spineMod5Aut.N).val = 1 := rfl
  rw [h0, h1] at hv
  omega

/-- **Eternal Mod-5 Left-Only Non-Collapsing Witness (`spineMod5Aut_has_non_collapsing_eternal`)**:
for EVERY target `r : Fin 5`, the 5-state left-only cyclic automaton `spineMod5Aut` admits a closed
pure-`S` `fold = 36` term `t` (size `≤ 15`) that is eternal for `(spineMod5Aut, r)` AND never
collapses to `OutConst`. -/
theorem spineMod5Aut_has_non_collapsing_eternal (r : Fin 5) :
    ∃ t : Term, PureS t ∧ fold t = 36 ∧ leaves t ≤ 15 ∧
      Eternal spineMod5Aut.obs r t ∧
      (∀ n f L, orb n t = apps f L → fold f = 36 → ¬ OutConst spineMod5Aut L) := by
  obtain ⟨t, ht, h36, hsz, havoid⟩ := w11_avoids_mod5_all_residues r
  refine ⟨t, ht, h36, hsz, ?_, fun _ _ L _ _ => spineMod5Aut_non_collapsing L⟩
  rintro ⟨n, v, hhd, hobs⟩
  rw [← orb_of_hd hhd] at hobs
  have hv : (spineMod5Aut.eval (orb n t)).val = r.val := congrArg Fin.val hobs
  rw [spineMod5Aut_eval (orb_pure ht n)] at hv
  exact havoid n hv

end SDynamicsMin
