import Ski.SDynamicsGrowth
import Ski.A6Wall2Diag
open Term

/-!
# Sharp Pure-`S` Combinatory Dynamics: Two-Consecutive-Spine-Lengths Lower Bound (S56 Prop 21) & Full-Run Polish

This module completes the mechanization of S56 (`Ski.SDynamics`, `Ski.SDynamicsMin`,
`Ski.SDynamicsGrowth`) and sharpens the pure-`S` dynamical hierarchy:

1. **Two-Consecutive-Spine-Lengths Lower Bound (S56 Prop 21)**:
   * `two_consecutive_spine_lengths`: for every closed pure-`S` hnf-less term `t`
     (`PureS t`, `HnfS.fold t = 36`), its head-reduction orbit visits **two consecutive integers
     as spine lengths**: `∃ n₁ n₂, spineLen (orb n₂ t) = spineLen (orb n₁ t) + 1`.
   * `spine_len_mod_ge_two_residues`: for **every** modulus `m ≥ 2` (even AND odd!) and every
     closed pure-`S` `fold = 36` term `t`, `spineLen (orb n t) % m` takes **at least 2 distinct
     values** — establishing `SDynamicsGrowth.W m`'s 2-residue upper bound as the **exact
     kernel-verified minimum** across all `m ≥ 3` (with `m = 2` hitting both residues).

2. **S56 Statement Polish (`≤ 7`-leaf periodicity, `w8_no_hnf`, and `e11` full-run `Δ = +3` spikes)**:
   * `le_seven_eventually_constant` & `le_seven_eventually_periodic`: every closed pure-`S` term
     with `leaves t ≤ 7` reaches a `Whnf`, so its head-reduction orbit `orb n t` is eventually
     constant (period `1`), hence `spineLen (orb n t)` is eventually periodic.
   * `w8_no_hnf` & `e11_no_hnf`: `¬ HasHnf SDynamicsMin.w8` and `¬ HasHnf SDynamicsGrowth.e11`.
   * `e11_entry49_is_spike3`, `e11_no_early_spike3`, and `e11_isSpike3_iff`: **full-run**
     characterization of `Δ = +3` spikes of `e11` (`∀ n, 1 ≤ n → (IsSpike3 e11 n ↔ ∃ m, n = expStageStep m)`),
     confirming step `49` is the very first `Δ = +3` spike and `92 = expStageStep 1 - expStageStep 0`
     is the proved first spike-to-spike gap.

3. **Complete 15-Term Minimal 8-Leaf `fold = 36` Orbit-Reduction Atlas**:
   * `bot8Terms`, `bot8Terms_eq_filter`, `mem_bot8Terms`: exhaustive kernel-verified classification
     of all 15 closed pure-`S` `fold = 36` terms of size `8` (out of all 429 size-8 terms).
   * `bot8_orbit_merges` & `bot8_14_not_eventually_periodic`: 7 exact 1–2 step head-reduction merges
     collapsing the 15 minimal 8-leaf terms into 8 orbit representatives, and non-periodicity of
     `bot8_14 = S ⬝ (S ⬝ S) ⬝ S ⬝ S ⬝ S ⬝ S ⬝ S` (merging into `w8` in 1 step).
-/

namespace SDynamicsSharp
open HnfS HeadRec Conv FireSemidec FireDecidable FireUnbounded FireTwoStateComplete
open SDynamics SDynamicsMin SDynamicsGrowth

/-! ## Section 1: Two-Consecutive-Spine-Lengths Lower Bound (S56 Prop 21) -/

/-- Strong-induction form of S56 Prop 21: every closed pure-`S` `fold = 36` term visits two
consecutive integers as spine lengths along its head-reduction orbit. -/
theorem two_consecutive_spine_lengths_aux : ∀ (N : Nat) {t : Term}, tsize t ≤ N → PureS t →
    fold t = 36 → ∃ n₁ n₂, spineLen (orb n₂ t) = spineLen (orb n₁ t) + 1 := by
  intro N
  induction N with
  | zero =>
    intro t hsz _ _
    have := tsize_pos t; exfalso; omega
  | succ N ih =>
    intro t hsz ht h36
    have hnh : ¬ IsHnf t := fun hh => fold_hnf ht hh h36
    obtain ⟨a, b, c, L, et, ha, hb, hc⟩ := decompose_non_hnf ht hnh
    obtain ⟨k, v, ea, hv, hnv, hszv⟩ := strip_leading_S a ha
    have hv_lt : tsize v ≤ N := by
      have h1 : tsize (S ⬝ a ⬝ b ⬝ c) ≤ tsize t := by rw [et]; exact tsize_apps_ge _ L
      have h2 : tsize a < tsize (S ⬝ a ⬝ b ⬝ c) := by
        show tsize a < ((1 + tsize a) + tsize b) + tsize c
        have := tsize_pos b; have := tsize_pos c; omega
      omega
    obtain ⟨B, C, hstrip⟩ := strip_S_steps k v b c L
    rw [← ea, ← et] at hstrip
    have hstep1 : Steps t (apps (v ⬝ C ⬝ (B ⬝ C)) L) :=
      hstrip.trans (steps_apps L (.step (.S v B C) (.refl _)))
    obtain ⟨m0, hm0⟩ := steps_to_hd ht hstrip
    obtain ⟨m1, hm1⟩ := steps_to_hd ht hstep1
    have esp0 : spineLen (orb m0 t) = 3 + L.length := by
      rw [orb_of_hd hm0, spineLen_apps]; rfl
    rcases v with _ | _ | _ | ⟨vf, vx⟩
    · -- v = S: spineLen (orb m1 t) = 2 + |L|, spineLen (orb m0 t) = 3 + |L|
      have esp1 : spineLen (orb m1 t) = 2 + L.length := by
        rw [orb_of_hd hm1, spineLen_apps]; rfl
      exact ⟨m1, m0, by omega⟩
    · exact absurd hv PureS.not_K
    · exact absurd hv PureS.not_I
    · cases vf with
      | S => exact absurd rfl (hnv vx)
      | K => exact absurd hv.app_inv.1 PureS.not_K
      | I => exact absurd hv.app_inv.1 PureS.not_I
      | app vf₁ vy =>
        cases vf₁ with
        | S =>
          -- v = S vy vx: spineLen (orb m0 t) = 3 + |L|, spineLen (orb m1 t) = 4 + |L|
          have esp1 : spineLen (orb m1 t) = 4 + L.length := by
            rw [orb_of_hd hm1, spineLen_apps]; rfl
          exact ⟨m0, m1, by omega⟩
        | K => exact absurd hv.app_inv.1.app_inv.1 PureS.not_K
        | I => exact absurd hv.app_inv.1.app_inv.1 PureS.not_I
        | app vf₂ vz =>
          have hnhv : ¬ IsHnf (vf₂ ⬝ vz ⬝ vy ⬝ vx) := by
            rintro (e | ⟨_, e⟩ | ⟨_, _, e⟩)
            · cases e
            · cases e
            · injection e with e1 _; injection e1 with e2 _; cases e2
          rcases Nat.decEq (fold (vf₂ ⬝ vz ⬝ vy ⬝ vx)) 36 with hvne | hv36
          · -- fold v ≠ 36: v head-reduces in ≥ 1 steps to an HNF H with spineLen H = 2
            obtain ⟨H, hsH, hT⟩ := Conv.reach_frame hv
            have hH : IsHnf H := by
              rcases hT with hH | ⟨f₁, w₁, rfl, hf₁36⟩
              · exact hH
              · have h1 := InfNF.steps_fold hv hsH
                have h2 := Full.fold_frame (InfNF.steps_pure hv hsH).app_inv.2 hf₁36
                exact absurd (h1.symm.trans h2) hvne
            have hneH : vf₂ ⬝ vz ⬝ vy ⬝ vx ≠ H := fun e => hnhv (e ▸ hH)
            have hge2 : 2 ≤ spineLen H := spineLen_steps_pos_ge_two hv hsH hneH
            have hspH : spineLen H = 2 := by
              rcases hH with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
              · simp [spineLen] at hge2
              · simp [spineLen] at hge2
              · rfl
            have hsAll : Steps t (apps H (C :: (B ⬝ C) :: L)) :=
              hstep1.trans (steps_apps (C :: (B ⬝ C) :: L) hsH)
            obtain ⟨m2, hm2⟩ := steps_to_hd ht hsAll
            have esp2 : spineLen (orb m2 t) = 4 + L.length := by
              rw [orb_of_hd hm2, spineLen_apps, hspH]
              simp only [List.length_cons]; omega
            exact ⟨m0, m2, by omega⟩
          · -- fold v = 36: apply IH to v, shifted by 2 + |L|
            obtain ⟨j1, j2, hj⟩ := ih hv_lt hv hv36
            have hs1 : Steps t (apps (orb j1 (vf₂ ⬝ vz ⬝ vy ⬝ vx)) (C :: (B ⬝ C) :: L)) :=
              hstep1.trans (steps_apps (C :: (B ⬝ C) :: L) (orb_to_steps hv j1))
            have hs2 : Steps t (apps (orb j2 (vf₂ ⬝ vz ⬝ vy ⬝ vx)) (C :: (B ⬝ C) :: L)) :=
              hstep1.trans (steps_apps (C :: (B ⬝ C) :: L) (orb_to_steps hv j2))
            obtain ⟨n1, hn1⟩ := steps_to_hd ht hs1
            obtain ⟨n2, hn2⟩ := steps_to_hd ht hs2
            have esp1' : spineLen (orb n1 t) = spineLen (orb j1 (vf₂ ⬝ vz ⬝ vy ⬝ vx)) + (L.length + 2) := by
              rw [orb_of_hd hn1, spineLen_apps]; simp only [List.length_cons]
            have esp2' : spineLen (orb n2 t) = spineLen (orb j2 (vf₂ ⬝ vz ⬝ vy ⬝ vx)) + (L.length + 2) := by
              rw [orb_of_hd hn2, spineLen_apps]; simp only [List.length_cons]
            exact ⟨n1, n2, by omega⟩

/-- **S56 Prop 21 (`two_consecutive_spine_lengths`)**:
every closed pure-`S` hnf-less term `t` (`fold t = 36`) visits two consecutive integers as spine
lengths along its head-reduction orbit. -/
theorem two_consecutive_spine_lengths {t : Term} (ht : PureS t) (h36 : fold t = 36) :
    ∃ n₁ n₂, spineLen (orb n₂ t) = spineLen (orb n₁ t) + 1 :=
  two_consecutive_spine_lengths_aux (tsize t) (Nat.le_refl _) ht h36

/-- **Exact `≥ 2` Residues Lower Bound (`spine_len_mod_ge_two_residues`)**:
for **every** modulus `m ≥ 2` (even AND odd!) and every closed pure-`S` hnf-less term `t`,
`spineLen (orb n t) % m` takes at least 2 distinct values — proving `SDynamicsGrowth.W m`'s
2-residue bound (`W_only_two_residues_mod_m`) is the exact theoretical minimum for every `m ≥ 3`. -/
theorem spine_len_mod_ge_two_residues {m : Nat} (hm : 2 ≤ m) {t : Term} (ht : PureS t)
    (h36 : fold t = 36) :
    ∃ n₁ n₂, spineLen (orb n₁ t) % m ≠ spineLen (orb n₂ t) % m := by
  obtain ⟨n₁, n₂, hsucc⟩ := two_consecutive_spine_lengths ht h36
  refine ⟨n₁, n₂, ?_⟩
  rw [hsucc]
  intro heq
  have hlt : spineLen (orb n₁ t) % m < m := Nat.mod_lt _ (by omega)
  by_cases hlast : spineLen (orb n₁ t) % m + 1 < m
  · have hmod : (spineLen (orb n₁ t) + 1) % m = spineLen (orb n₁ t) % m + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt hlast]
    omega
  · have hq : spineLen (orb n₁ t) % m + 1 = m := by omega
    have hmod : (spineLen (orb n₁ t) + 1) % m = 0 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m), hq, Nat.mod_self]
    omega

/-! ## Section 2: S56 Cleanups (`≤ 7`-leaf periodicity, `w8_no_hnf`, and `e11` full-run spikes) -/

/-- `step? t = none` on any head normal form `IsHnf t`. -/
theorem step?_none_of_isHnf {t : Term} (h : IsHnf t) : step? t = none := by
  rcases h with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- Once `orb N t` reaches an HNF, `orb (N + k) t = orb N t` for all `k`. -/
theorem orb_add_of_isHnf {t : Term} {N : Nat} (h : IsHnf (orb N t)) :
    ∀ k, orb (N + k) t = orb N t
  | 0 => rfl
  | k + 1 => by
    have ih := orb_add_of_isHnf h k
    show orb (N + k + 1) t = orb N t
    rw [orb_add (N + k) 1, ih]
    simp only [orb, nxt, step?_none_of_isHnf h, Option.getD_none, ite_self]

/-- Every closed pure-`S` term with `fold t ≠ 36` has an eventually constant head-reduction orbit. -/
theorem eventually_constant_of_fold_ne_36 {t : Term} (ht : PureS t) (hne : fold t ≠ 36) :
    ∃ N, ∀ n, N ≤ n → orb n t = orb N t := by
  obtain ⟨H, hsH, hT⟩ := Conv.reach_frame ht
  have hH : IsHnf H := by
    rcases hT with hH | ⟨f₁, w₁, rfl, hf₁36⟩
    · exact hH
    · have h1 := InfNF.steps_fold ht hsH
      have h2 := Full.fold_frame (InfNF.steps_pure ht hsH).app_inv.2 hf₁36
      exact absurd (h1.symm.trans h2) hne
  obtain ⟨N, hN⟩ := steps_to_hd ht hsH
  refine ⟨N, fun n hn => ?_⟩
  have heq : n = N + (n - N) := by omega
  rw [heq]
  exact orb_add_of_isHnf (by rw [orb_of_hd hN]; exact hH) (n - N)

/-- Every closed pure-`S` term with `leaves t ≤ 7` has an eventually constant head-reduction orbit
(hence `spineLen (orb n t)` is eventually periodic with period `1`). -/
theorem le_seven_eventually_constant {t : Term} (ht : PureS t) (hle : leaves t ≤ 7) :
    ∃ N, ∀ n, N ≤ n → orb n t = orb N t :=
  eventually_constant_of_fold_ne_36 ht (no_bot_le_seven t ht hle)

theorem le_seven_eventually_periodic {t : Term} (ht : PureS t) (hle : leaves t ≤ 7) :
    ∃ N p, 0 < p ∧ ∀ n, N ≤ n → spineLen (orb (n + p) t) = spineLen (orb n t) := by
  obtain ⟨N, hN⟩ := le_seven_eventually_constant ht hle
  exact ⟨N, 1, Nat.zero_lt_one, fun n hn => by rw [hN (n + 1) (by omega), hN n hn]⟩

/-- `w8` has no head normal form (`¬ HasHnf SDynamicsMin.w8`). -/
theorem w8_no_hnf : ¬ HasHnf SDynamicsMin.w8 :=
  no_hnf_of_bot SDynamicsMin.w8_pure SDynamicsMin.w8_fold

/-- `e11` has no head normal form (`¬ HasHnf SDynamicsGrowth.e11`). -/
theorem e11_no_hnf : ¬ HasHnf SDynamicsGrowth.e11 :=
  no_hnf_of_bot SDynamicsGrowth.e11_pure SDynamicsGrowth.e11_fold

/-- Step `49 = expStageStep 0` of `e11` is a `Δ = +3` spike (`IsSpike3 e11 49`). -/
theorem e11_entry49_is_spike3 : IsSpike3 e11 49 := by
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
  obtain ⟨_, _, _, _, hsp49⟩ := e11_pU_step 0 (pArg (pArg u0)) L45
  unfold IsSpike3
  rw [show (49 : Nat) = 45 + 4 from rfl, show (45 + 4 - 1 : Nat) = 45 + 3 from rfl,
    orb_add 45 4, orb_add 45 3, h45]
  exact hsp49

/-- No step `1 ≤ n < 49` of `e11` is a `Δ = +3` spike:
steps `1..10` checked directly by `decide`, steps `11..48` discharged via `DeltaLe2` from the
symbolic `e11_entry49` derivation. -/
theorem e11_no_early_spike3_le10 :
    ((List.range 10).all fun i => spineLen (orb (i + 1) e11) != spineLen (orb i e11) + 3) = true := by
  decide

theorem e11_no_early_spike3 {n : Nat} (hn1 : 1 ≤ n) (hn49 : n < 49) : ¬ IsSpike3 e11 n := by
  rcases Nat.lt_or_ge n 11 with hle10 | hge11
  · have hchk := e11_no_early_spike3_le10
    simp only [List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hchk
    have hne := hchk (n - 1) (by omega)
    have e1 : n - 1 + 1 = n := by omega
    rw [e1] at hne
    exact hne
  · obtain ⟨L₁₀, h10⟩ := e11_entry10
    let a0 := aE 0
    let b0 := bE 0
    let u0 := S ⬝ a0 ⬝ b0
    have hqa0 : spineLen (qArg a0) ≤ 3 := by rw [spineLen_qArg, spineLen_aE]; omega
    obtain ⟨h16', hd16⟩ := e11_a0_step (pArg a0) (qArg a0) L₁₀ hqa0
    let L16 : List Term := pArg (qArg a0) :: qArg (qArg a0) :: (pArg a0 ⬝ qArg a0) :: L₁₀
    have h16 : orb 16 e11 = apps (b0 ⬝ pArg a0) L16 := by
      rw [show (16 : Nat) = 10 + 6 from rfl, orb_add 10 6, h10]; exact h16'
    have hpa0 : spineLen (pArg a0) ≤ 3 := by rw [spineLen_pArg]; exact Nat.le_refl 3
    obtain ⟨R22, _, h22', hd22⟩ := e11_b_step 0 (pArg a0) L16 hpa0
    let L22 : List Term := qArg (pArg a0) :: (R22 ++ L16)
    have h22 : orb 22 e11 = apps (pArg a0) (pArg (pArg a0) :: L22) := by
      rw [show (22 : Nat) = 16 + 6 from rfl, orb_add 16 6, h16]; exact h22'
    obtain ⟨h26', hd26⟩ := e11_pA_step 0 (pArg (pArg a0)) L22
    let L26 : List Term := pArg (pArg a0) :: ((u0 ⬝ (b0 ⬝ u0)) ⬝ pArg (pArg a0)) :: L22
    have h26 : orb 26 e11 = apps (b0 ⬝ u0) L26 := by
      rw [show (26 : Nat) = 22 + 4 from rfl, orb_add 22 4, h22]; exact h26'
    have hu0 : spineLen u0 ≤ 3 := by show 2 ≤ 3; omega
    obtain ⟨R32, _, h32', hd32⟩ := e11_b_step 0 u0 L26 hu0
    let L32 : List Term := qArg u0 :: (R32 ++ L26)
    have h32 : orb 32 e11 = apps (S ⬝ a0 ⬝ b0 ⬝ pArg u0) L32 := by
      rw [show (32 : Nat) = 26 + 6 from rfl, orb_add 26 6, h26]; exact h32'
    have hpu0 : spineLen (pArg u0) ≤ 3 := by rw [spineLen_pArg]; exact Nat.le_refl 3
    obtain ⟨R45, _, h45', hd45⟩ := e11_u_step 0 (pArg u0) L32 hpu0
    let L45 : List Term := qArg (pArg u0) :: (R45 ++ L32)
    have h45 : orb 45 e11 = apps (pArg u0) (pArg (pArg u0) :: L45) := by
      rw [show (45 : Nat) = 32 + 13 from rfl, orb_add 32 13, h32]; exact h45'
    obtain ⟨_, _, _, hd49, _⟩ := e11_pU_step 0 (pArg (pArg u0)) L45
    intro hsp
    unfold IsSpike3 at hsp
    have hle : spineLen (orb n e11) ≤ spineLen (orb (n - 1) e11) + 2 := by
      have step_sub : ∀ (a k : Nat) (u : Term), n = a + (k + 1) → orb a e11 = u →
          spineLen (orb (k + 1) u) ≤ spineLen (orb k u) + 2 →
          spineLen (orb n e11) ≤ spineLen (orb (n - 1) e11) + 2 := by
        intro a k u hn_eq ha hdk
        have hn1_eq : n - 1 = a + k := by omega
        rw [hn1_eq, hn_eq, orb_add a (k + 1), orb_add a k, ha]
        exact hdk
      by_cases h1 : n ≤ 16
      · exact step_sub 10 (n - 11) _ (by omega) h10 (hd16 (n - 11) (by omega))
      · by_cases h2 : n ≤ 22
        · exact step_sub 16 (n - 17) _ (by omega) h16
            (hd22 (n - 17) (by show n - 17 < aSteps 0; simp only [aSteps]; omega))
        · by_cases h3 : n ≤ 26
          · exact step_sub 22 (n - 23) _ (by omega) h22 (hd26 (n - 23) (by omega))
          · by_cases h4 : n ≤ 32
            · exact step_sub 26 (n - 27) _ (by omega) h26
                (hd32 (n - 27) (by show n - 27 < aSteps 0; simp only [aSteps]; omega))
            · by_cases h5 : n ≤ 45
              · exact step_sub 32 (n - 33) _ (by omega) h32
                  (hd45 (n - 33) (by show n - 33 < uSteps 0; simp only [uSteps]; omega))
              · exact step_sub 45 (n - 46) _ (by omega) h45 (hd49 (n - 46) (by omega))
    omega

/-- **Complete Full-Run `Δ = +3` Spike Characterization for `e11`**:
for every step `n ≥ 1`, `IsSpike3 e11 n ↔ ∃ m, n = expStageStep m` (so `49, 141, 329, 709, ...`
are the exact and complete `Δ = +3` spike times of `e11`, with first gap `expStageStep 1 - expStageStep 0 = 92`). -/
theorem e11_isSpike3_iff {n : Nat} (hn : 1 ≤ n) :
    IsSpike3 e11 n ↔ ∃ m, n = expStageStep m := by
  constructor
  · intro hsp
    by_cases h49 : n < 49
    · exact absurd hsp (e11_no_early_spike3 hn h49)
    · -- Find the unique `m` with `expStageStep m ≤ n < expStageStep (m + 1)`.
      have hex : ∀ k, n < expStageStep k → ∃ m, expStageStep m ≤ n ∧ n < expStageStep (m + 1) := by
        intro k
        induction k with
        | zero => intro hlt; exact absurd hlt h49
        | succ k ih =>
          intro hlt
          by_cases hk : n < expStageStep k
          · exact ih hk
          · exact ⟨k, by omega, hlt⟩
      obtain ⟨k, hk⟩ := expStageStep_unbounded n
      obtain ⟨m, hm_le, hm_lt⟩ := hex k hk
      rcases Nat.eq_or_lt_of_le hm_le with rfl | hgt
      · exact ⟨m, rfl⟩
      · exact absurd hsp (e11_no_interior_spike3 m hgt hm_lt)
  · rintro ⟨m, rfl⟩
    cases m with
    | zero => exact e11_entry49_is_spike3
    | succ m => exact e11_stage_is_spike3 m

/-! ## Section 3: Complete 15-Term Minimal 8-Leaf `fold = 36` Orbit-Reduction Atlas -/

/-- The 15 minimal 8-leaf closed pure-`S` hnf-less (`fold = 36`) terms. -/
def bot8_0  : Term := S ⬝ (S ⬝ S ⬝ S) ⬝ S ⬝ (S ⬝ S ⬝ S)
def bot8_1  : Term := S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ S
def bot8_2  : Term := S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ S ⬝ S) ⬝ S
def bot8_3  : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ S) ⬝ S
def bot8_4  : Term := S ⬝ S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S
def bot8_5  : Term := S ⬝ (S ⬝ S ⬝ S) ⬝ S ⬝ (S ⬝ S) ⬝ S
def bot8_6  : Term := S ⬝ (S ⬝ S) ⬝ S ⬝ S ⬝ (S ⬝ S) ⬝ S
def bot8_7  : Term := S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ S ⬝ S
def bot8_8  : Term := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) ⬝ S ⬝ S
def bot8_9  : Term := S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ S) ⬝ S ⬝ S
def bot8_10 : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ S ⬝ S ⬝ S
def bot8_11 : Term := S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ S ⬝ S ⬝ S
def bot8_12 : Term := S ⬝ S ⬝ S ⬝ (S ⬝ S) ⬝ S ⬝ S ⬝ S
def bot8_13 : Term := S ⬝ (S ⬝ (S ⬝ S)) ⬝ S ⬝ S ⬝ S ⬝ S
def bot8_14 : Term := S ⬝ (S ⬝ S) ⬝ S ⬝ S ⬝ S ⬝ S ⬝ S

/-- Exhaustive list of all 15 minimal 8-leaf `fold = 36` closed pure-`S` terms. -/
def bot8Terms : List Term :=
  [bot8_0, bot8_1, bot8_2, bot8_3, bot8_4, bot8_5, bot8_6, bot8_7,
   bot8_8, bot8_9, bot8_10, bot8_11, bot8_12, bot8_13, bot8_14]

theorem bot8Terms_length : bot8Terms.length = 15 := rfl

/-- Exact equality between `bot8Terms` and the filtered exhaustive size-8 enumeration
(kernel-verified over all 429 closed pure-`S` terms of size 8). -/
theorem bot8Terms_eq_filter :
    (A6Wall2Diag.termsOfSize 8).filter (fun t => fold t == 36) = bot8Terms := by
  decide +kernel

/-- **Exhaustive 8-leaf `fold = 36` Classification**:
every closed pure-`S` term `t` with `leaves t = 8` and `fold t = 36` is one of the 15 terms in
`bot8Terms`. -/
theorem mem_bot8Terms {t : Term} (ht : PureS t) (h8 : leaves t = 8) (h36 : fold t = 36) :
    t ∈ bot8Terms := by
  rw [← bot8Terms_eq_filter, List.mem_filter]
  refine ⟨A6Wall2Diag.mem_termsOfSize 8 t ht ?_, beq_iff_eq.mpr h36⟩
  rw [← A6Wall2Diag.leaves_eq_sz t ht]; exact h8

/-- Exact 1–2 step head-reduction orbit merges collapsing the 15 minimal 8-leaf `fold = 36` terms
into 8 orbit representatives `{bot8_0, bot8_1, bot8_2, bot8_4, bot8_5, bot8_7, bot8_9, bot8_12}`. -/
theorem bot8_orbit_merges :
    orb 1 bot8_3 = bot8_0 ∧
    orb 1 bot8_6 = bot8_4 ∧
    orb 1 bot8_8 = bot8_2 ∧
    orb 1 bot8_10 = bot8_5 ∧
    orb 2 bot8_11 = bot8_4 ∧
    orb 1 bot8_13 = bot8_9 ∧
    orb 1 bot8_14 = SDynamicsMin.w8 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `bot8_14 = S ⬝ (S ⬝ S) ⬝ S ⬝ S ⬝ S ⬝ S ⬝ S` (8 leaves) is non-periodic, since `orb 1 bot8_14 = w8`. -/
theorem bot8_14_not_eventually_periodic :
    ¬ ∃ N p, 0 < p ∧ ∀ n, N ≤ n → spineLen (orb (n + p) bot8_14) = spineLen (orb n bot8_14) := by
  rintro ⟨N, p, hp, hper⟩
  apply SDynamicsMin.w8_not_eventually_periodic
  refine ⟨N, p, hp, fun n hn => ?_⟩
  have hshift : ∀ k, orb (k + 1) bot8_14 = orb k SDynamicsMin.w8 := fun k => by
    rw [show k + 1 = 1 + k by omega, orb_add 1 k]; rfl
  have heq1 : spineLen (orb (n + p) SDynamicsMin.w8) = spineLen (orb n SDynamicsMin.w8) := by
    rw [← hshift (n + p), ← hshift n, show n + p + 1 = (n + 1) + p by omega]
    exact hper (n + 1) (by omega)
  have heq2 : spineLen (orb (n + p + 1) SDynamicsMin.w8) = spineLen (orb (n + 1) SDynamicsMin.w8) := by
    rw [← hshift (n + p + 1), ← hshift (n + 1), show n + p + 1 + 1 = (n + 2) + p by omega]
    exact hper (n + 2) (by omega)
  rw [heq1, heq2]

end SDynamicsSharp
