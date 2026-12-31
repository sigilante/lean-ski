import Ski.A6W30Close
open Term

/-!
# Open Question A6: Block 22 & Block 14 Wall-3 Spine Reductions, Block 30/12 HNF1 Sweeps, & Exhaustive Size-`≤ 11` Wall 3 Closure

This module advances Open Question A6 (`∀ f t, PureS f → PureS t → ¬ Convertible (f ⬝ t) t`)
beyond `Ski.A6Wall2Close` (#248) and `Ski.A6W30Close` (#249) across four fronts (strictly
constructive, `{propext, Quot.sound}` only, zero `Classical.choice`, zero `native_decide`):

1. **Block 22 Complete Structural Collapse (`block22_normal_head`, `block22_fp_bot_spine`)**:
   - Every closed pure-`S` term `f` with `fold f = 22` (covering all 42 pairs!) reduces to
     `S ⬝ (S ⬝ (S ⬝ S)) ⬝ w` (`fold w ≠ 0`).
   - Every Block 22 fixed point `f ⬝ t =_β t` forces `fold t = 31`, `Steps t (S ⬝ a ⬝ b)` with
     `fold a = 36` (hnf-less!), and `Convertible a (a ⬝ (w ⬝ t) ⬝ (b ⬝ (w ⬝ t)))` — collapsing
     all of Block 22 onto a Wall 3 hnf-less spine recurrence.

2. **Block 14 `(8, 0)` Exact Wall 3 Spine Reduction (`block14_fp_bot_spine`)**:
   - Building on `A6Wall2Close.no_fp_block14_restricts_to_80`, proves that any Block 14 fixed
     point `f ⬝ t =_β t` forces `f = S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S`, `fold t = 31`,
     `Steps t (S ⬝ a ⬝ b)`, and `p := t ⬝ (S ⬝ t)` is hnf-less (`fold p = 36`) satisfying
     `Convertible p (p ⬝ (p ⬝ (S ⬝ t)) ⬝ (b ⬝ (S ⬝ t)))`.

3. **Wall 2 (Block 30 `(2, v)` HNF1 Sweep) & Wall 1 (Block 12 `y ∈ {10, 20, 27}` Expansion)**:
   - Block 30: unconditional kills of `(2, 8)` (`no_fp_block30_2_8`), all infinitely many towers
     `(2, 17)` (`no_fp_block30_2_17`), `(2, 20)` with `r = 16` (`no_fp_block30_2_20_16`), and
     `(2, 27)` for every normalizing `c` (`no_fp_block30_2_27_norm`).
   - Block 12 (`f →* S ⬝ S ⬝ y`): unconditional kills of `y = 10` `(0, 6)` (`no_fp_block12_y10_06`),
     `y = 20` with `r = 16` (`no_fp_block12_y20_16`), and `y = 27` for every normalizing `c`
     (`no_fp_block12_y27_norm`).

4. **Wall 3 Exhaustive Size-`≤ 11` Kernel-Verified Closure (All 23,714 Closed Pure-`S` Terms, All 4,092 `fold = 36` Terms)**:
   - `block16_not_conv_of_sz_le_11`: no fixed point of Block 16 (`S (S S S) S`) is convertible to
     any closed pure-`S` term of size `≤ 11`.
   - `block24_not_conv_of_sz_le_11`: no fixed point of Block 24 (`S (S S S) (S S)`) is convertible
     to any closed pure-`S` term of size `≤ 11`.
   - `diag_fp_not_conv_of_sz_le_11`: no diagonal fixed point `p ⬝ p =_β p` is convertible to any
     closed pure-`S` term of size `≤ 11`.
-/

namespace A6B14Wall3
open HnfS HeadRec Conv Ncfp PointwiseFixedPoint A6Frontier A6Close A6Walls
open ClassicOpen A6Close2 A6Wall2Diag SDynamicsSharp ClassicOpen2 A6Wrap
open A6Wall2Close A6W30Close
open BExp (shape1 shape3 shape6 shape12)

/-! ## Part 1: Block 22 Complete Structural Collapse (`block22_normal_head` & `block22_fp_bot_spine`) -/

/-- Helper: congruence of `Convertible` under application. -/
theorem conv_app {f f' a a' : Term} (hf : Convertible f f') (ha : Convertible a a') :
    Convertible (f ⬝ a) (f' ⬝ a') := by
  obtain ⟨wf, h1, h2⟩ := conv_iff_join.mp hf
  obtain ⟨wa, h3, h4⟩ := conv_iff_join.mp ha
  exact conv_iff_join.mpr ⟨wf ⬝ wa, WSteps.app h1 h3, WSteps.app h2 h4⟩

/-- Finite certificate for Block 22 pair decomposition, fixed-point fold, and `β 31 (β w 31) = 36`. -/
def b22CertB : Bool :=
  -- 1. All pairs (u, v) with β u v = 22 are (4, v) with v ≠ 0 or in {(3,2),(6,2),(7,1),(12,2),(15,0)}
  (r38.all fun u => r38.all fun v =>
    (β u v != 22) ||
    ((u == 4 && v != 0) || (u == 3 && v == 2) || (u == 6 && v == 2) ||
     (u == 7 && v == 1) || (u == 12 && v == 2) || (u == 15 && v == 0))) &&
  -- 2. Fixed points of Block 22: β 22 ft = ft → ft = 31
  (r38.all fun ft => (β 22 ft != ft) || (ft == 31)) &&
  -- 3. For every w ∈ 1..37, β 31 (β w 31) = 36
  (r38.all fun w => (w == 0) || (β 31 (β w 31) == 36)) &&
  -- 4. For Block 14: β 14 ft = ft → ft = 31
  (r38.all fun ft => (β 14 ft != ft) || (ft == 31))

theorem b22CertB_eq : b22CertB = true := by decide +kernel

/-- **Block 22 Head Reduction (`block22_normal_head`)**:
EVERY closed pure-`S` term `f` with `fold f = 22` (covering all 42 pairs!) reduces to
`S ⬝ (S ⬝ (S ⬝ S)) ⬝ w` for some closed pure-`S` `w` with `fold w ≠ 0`. -/
theorem block22_normal_head {f : Term} (hf : PureS f) (h22 : fold f = 22) :
    ∃ w : Term, PureS w ∧ WSteps f (S ⬝ (S ⬝ (S ⬝ S)) ⬝ w) ∧ fold w ≠ 0 := by
  have hb := b22CertB_eq
  simp only [b22CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases hf with
  | S => exact absurd h22 (by decide)
  | @app u v hu hv =>
    have hcases := (hb.1.1.1 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn h22)
    rcases hcases with (((((⟨h4, hne0⟩ | ⟨h3, h2⟩) | ⟨h6, h2⟩) | ⟨h7, h1⟩) | ⟨h12, h2⟩) | ⟨h15, h0⟩)
    · rw [shape4 hu h4]
      exact ⟨v, hv, .refl _, hne0⟩
    · rw [shape3 hu h3, shape2 hv h2]
      exact ⟨S ⬝ (S ⬝ (S ⬝ S)), .app .S (.app .S (.app .S .S)),
        .single (.S S S (S ⬝ (S ⬝ S))), by decide⟩
    · rw [shape2 hv h2]
      have hs := steps_of_shape6 hu h6
      exact ⟨S ⬝ S ⬝ (S ⬝ (S ⬝ S)), .app (.app .S .S) (.app .S (.app .S .S)),
        (WSteps.left (S ⬝ (S ⬝ S)) hs.weak).trans (.single (.S S (S ⬝ S) (S ⬝ (S ⬝ S)))),
        by decide⟩
    · rw [A6Close2.shape7 hu h7, shape1 hv h1]
      exact ⟨S ⬝ S ⬝ (S ⬝ (S ⬝ S)), .app (.app .S .S) (.app .S (.app .S .S)),
        (WSteps.single (.S (S ⬝ S) S (S ⬝ S))).trans (WSteps.single (.S S (S ⬝ S) (S ⬝ (S ⬝ S)))),
        by decide⟩
    · obtain ⟨y, hy, hxy⟩ := steps_of_shape12 hu h12
      rw [shape2 hv h2]
      have hwne0 : fold (y ⬝ (S ⬝ (S ⬝ S))) ≠ 0 := by
        show β (fold y) 2 ≠ 0
        have hnz : ∀ fy, fy < 38 → β fy 2 ≠ 0 := by decide
        exact hnz (fold y) (fold_lt hy)
      exact ⟨y ⬝ (S ⬝ (S ⬝ S)), .app hy (.app .S (.app .S .S)),
        (WSteps.left (S ⬝ (S ⬝ S)) hxy.weak).trans (.single (.S S y (S ⬝ (S ⬝ S)))),
        hwne0⟩
    · rw [shape15 hu h15, (fold_eq_zero hv).mp h0]
      exact ⟨S ⬝ S ⬝ (S ⬝ (S ⬝ S)), .app (.app .S .S) (.app .S (.app .S .S)),
        (WSteps.single (.S (S ⬝ (S ⬝ S)) S S)).trans
          ((WSteps.single (.S (S ⬝ S) S (S ⬝ S))).trans (WSteps.single (.S S (S ⬝ S) (S ⬝ (S ⬝ S))))),
        by decide⟩

/-- **Block 22 Wall 3 Spine Collapse (`block22_fp_bot_spine`)**:
every Block 22 fixed point `f ⬝ t =_β t` forces `fold t = 31`, `WSteps f (S ⬝ (S ⬝ (S ⬝ S)) ⬝ w)`,
and `Steps t (S ⬝ a ⬝ b)` where `a` is **hnf-less (`fold a = 36`)** and satisfies the Wall 3
spine recurrence `Convertible a (a ⬝ (w ⬝ t) ⬝ (b ⬝ (w ⬝ t)))`. -/
theorem block22_fp_bot_spine {f t : Term} (hf : PureS f) (ht : PureS t)
    (h22 : fold f = 22) (hfp : Convertible (f ⬝ t) t) :
    fold t = 31 ∧
    ∃ w a b : Term, PureS w ∧ PureS a ∧ PureS b ∧
      WSteps f (S ⬝ (S ⬝ (S ⬝ S)) ⬝ w) ∧
      Steps t (S ⬝ a ⬝ b) ∧
      fold a = 36 ∧
      Convertible a (a ⬝ (w ⬝ t) ⬝ (b ⬝ (w ⬝ t))) := by
  have hb := b22CertB_eq
  simp only [b22CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  have ht31 : fold t = 31 := by
    have ef : β 22 (fold t) = fold t := by
      have e := fold_conv (.app hf ht) ht hfp
      show β 22 (fold t) = fold t
      rw [← h22]; exact e
    exact (hb.1.1.2 (fold t) (fold_lt ht)).resolve_left (fun hn => hn ef)
  obtain ⟨w, hw, hfw, hwne0⟩ := block22_normal_head hf h22
  have hred : WSteps (f ⬝ t) (S ⬝ (t ⬝ (w ⬝ t)) ⬝ ((w ⬝ t) ⬝ (t ⬝ (w ⬝ t)))) :=
    (WSteps.left t hfw).trans
      ((WSteps.single (.S (S ⬝ (S ⬝ S)) w t)).trans
        ((WSteps.single (.S (S ⬝ S) t (w ⬝ t))).trans
          (WSteps.single (.S S (w ⬝ t) (t ⬝ (w ⬝ t))))))
  have hc2 : Convertible t (S ⬝ (t ⬝ (w ⬝ t)) ⬝ ((w ⬝ t) ⬝ (t ⬝ (w ⬝ t)))) :=
    hfp.symm.trans (Convertible.of_wsteps hred)
  obtain ⟨a, b, hst, hca, _⟩ := hnf2_conv ht (.app ht (.app hw ht))
    (.app (.app hw ht) (.app ht (.app hw ht))) hc2
  have hpt := steps_pure ht hst
  have ha := hpt.app_inv.1.app_inv.2
  have hb' := hpt.app_inv.2
  have ha36 : fold a = 36 := by
    have ef := fold_conv ha (.app ht (.app hw ht)) hca
    have h36 : β 31 (β (fold w) 31) = 36 :=
      (hb.1.2 (fold w) (fold_lt hw)).resolve_left hwne0
    show fold a = 36
    rw [ef]; show β (fold t) (β (fold w) (fold t)) = 36
    rw [ht31]; exact h36
  have hrec : Convertible a (a ⬝ (w ⬝ t) ⬝ (b ⬝ (w ⬝ t))) :=
    hca.trans ((conv_app (Convertible.of_wsteps hst.weak) (.refl _)).trans
      (Convertible.of_wsteps (WSteps.single (.S a b (w ⬝ t)))))
  exact ⟨ht31, w, a, b, hw, ha, hb', hfw, hst, ha36, hrec⟩

/-! ## Part 2: Block 14 `(8, 0)` Exact Wall 3 Spine Reduction (`block14_fp_bot_spine`) -/

/-- **Block 14 Wall 3 Spine Reduction (`block14_fp_bot_spine`)**:
any Block 14 fixed point `f ⬝ t =_β t` forces `f = S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S`, `fold t = 31`,
`Steps t (S ⬝ a ⬝ b)`, and `p := t ⬝ (S ⬝ t)` is **hnf-less (`fold p = 36`)** satisfying the
Wall 3 spine recurrence `Convertible p (p ⬝ (p ⬝ (S ⬝ t)) ⬝ (b ⬝ (S ⬝ t)))`. -/
theorem block14_fp_bot_spine {f t : Term} (hf : PureS f) (ht : PureS t)
    (h14 : fold f = 14) (hfp : Convertible (f ⬝ t) t) :
    f = S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S ∧
    fold t = 31 ∧
    fold (t ⬝ (S ⬝ t)) = 36 ∧
    ∃ a b : Term, PureS a ∧ PureS b ∧ Steps t (S ⬝ a ⬝ b) ∧
      Convertible (t ⬝ (S ⬝ t))
        ((t ⬝ (S ⬝ t)) ⬝ ((t ⬝ (S ⬝ t)) ⬝ (S ⬝ t)) ⬝ (b ⬝ (S ⬝ t))) := by
  have hb := b22CertB_eq
  simp only [b22CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  have ef80 := no_fp_block14_restricts_to_80 hf ht h14 hfp
  have ht31 : fold t = 31 := by
    have ef : β 14 (fold t) = fold t := by
      have e := fold_conv (.app hf ht) ht hfp
      show β 14 (fold t) = fold t
      rw [← h14]; exact e
    exact (hb.2 (fold t) (fold_lt ht)).resolve_left (fun hn => hn ef)
  have hp36 : fold (t ⬝ (S ⬝ t)) = 36 := by
    show β (fold t) (β 0 (fold t)) = 36
    rw [ht31]; rfl
  let p := t ⬝ (S ⬝ t)
  have hred : WSteps (f ⬝ t) (S ⬝ (S ⬝ t ⬝ p) ⬝ (p ⬝ (S ⬝ t ⬝ p))) := by
    rw [ef80]
    exact (WSteps.single (.S (S ⬝ (S ⬝ (S ⬝ S))) S t)).trans
      ((WSteps.single (.S (S ⬝ (S ⬝ S)) t (S ⬝ t))).trans
        ((WSteps.single (.S (S ⬝ S) (S ⬝ t) p)).trans
          (WSteps.single (.S S p (S ⬝ t ⬝ p)))))
  have hc2 : Convertible t (S ⬝ (S ⬝ t ⬝ p) ⬝ (p ⬝ (S ⬝ t ⬝ p))) :=
    hfp.symm.trans (Convertible.of_wsteps hred)
  obtain ⟨a, b, hst, hca, _⟩ := hnf2_conv ht (.app (.app .S ht) (.app ht (.app .S ht)))
    (.app (.app ht (.app .S ht)) (.app (.app .S ht) (.app ht (.app .S ht)))) hc2
  have hpt := steps_pure ht hst
  have ha := hpt.app_inv.1.app_inv.2
  have hb' := hpt.app_inv.2
  have hp1 : Convertible p ((a ⬝ (S ⬝ t)) ⬝ (b ⬝ (S ⬝ t))) :=
    (conv_app (Convertible.of_wsteps hst.weak) (.refl _)).trans
      (Convertible.of_wsteps (WSteps.single (.S a b (S ⬝ t))))
  have ha1 : Convertible (a ⬝ (S ⬝ t)) (p ⬝ (p ⬝ (S ⬝ t))) :=
    (conv_app hca (.refl _)).trans
      (Convertible.of_wsteps (WSteps.single (.S t p (S ⬝ t))))
  have hrec : Convertible p ((p ⬝ (p ⬝ (S ⬝ t))) ⬝ (b ⬝ (S ⬝ t))) :=
    hp1.trans (conv_app ha1 (.refl _))
  exact ⟨ef80, ht31, hp36, a, b, ha, hb', hst, hrec⟩

/-! ## Part 3: Wall 2 (Block 30 `(2, v)` HNF1 Sweep) & Wall 1 (Block 12 `y ∈ {10, 20, 27}` Expansion) -/

/-- Normalizing witnesses for literal blocks `4, 6, 16`. -/
theorem norm_S_S_SS : Normalizing (S ⬝ (S ⬝ (S ⬝ S))) :=
  ⟨S ⬝ (S ⬝ (S ⬝ S)), .refl _, fun _ h => by
    cases h with
    | left _ h1 => cases h1
    | right _ h2 => cases h2 with
      | left _ h3 => cases h3
      | right _ h4 => cases h4 with
        | left _ h5 => cases h5
        | right _ h6 => cases h6⟩

theorem norm_of_fold6 {x : Term} (hx : PureS x) (h6 : fold x = 6) : Normalizing x := by
  refine ⟨S ⬝ S ⬝ (S ⬝ S), (steps_of_shape6 hx h6).weak, fun _ h => ?_⟩
  cases h with
  | left _ h1 => cases h1 with | left _ h2 => cases h2 | right _ h2 => cases h2
  | right _ h1 => cases h1 with | left _ h2 => cases h2 | right _ h2 => cases h2

theorem norm_of_fold16 {r : Term} (hr : PureS r) (h16 : fold r = 16) : Normalizing r := by
  rw [A6Wrap.shape16 hr h16]
  refine ⟨S ⬝ (S ⬝ S ⬝ S) ⬝ S, .refl _, fun _ h => ?_⟩
  cases h with
  | left _ h1 => cases h1 with
    | left _ h2 => cases h2
    | right _ h2 => cases h2 with
      | left _ h3 => cases h3 with | left _ h4 => cases h4 | right _ h4 => cases h4
      | right _ h3 => cases h3
  | right _ h1 => cases h1

theorem norm_iterS : ∀ k : Nat, Normalizing (BExp.iterS k S)
  | 0 => ⟨S, .refl _, fun _ h => by cases h⟩
  | k + 1 => by
    obtain ⟨n, hn, hnorm⟩ := norm_iterS k
    refine ⟨S ⬝ n, WSteps.right S hn, fun _ h => ?_⟩
    cases h with
    | left _ h1 => cases h1
    | right _ h2 => exact hnorm _ h2

theorem iterS_pure : ∀ k : Nat, PureS (BExp.iterS k S)
  | 0 => .S
  | k + 1 => .app .S (iterS_pure k)

/-- Unconditional kill of Block 30 `(2, 8)`: `f = S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))`. -/
theorem no_fp_block30_2_8 {x t : Term} (hx : PureS x) (ht : PureS t) (hx8 : fold x = 8) :
    ¬ Convertible ((S ⬝ (S ⬝ S) ⬝ x) ⬝ t) t := by
  rw [shape8 hx hx8]
  exact no_fp_S_SS_Sc_norm (.app .S (.app .S (.app .S .S))) norm_S_S_SS ht

/-- Unconditional kill of ALL infinitely many Block 30 `(2, 17)` tower terms. -/
theorem no_fp_block30_2_17 {x t : Term} (hx : PureS x) (ht : PureS t) (hx17 : fold x = 17) :
    ¬ Convertible ((S ⬝ (S ⬝ S) ⬝ x) ⬝ t) t := by
  obtain ⟨k, hk, ex⟩ := shape17_iterS hx hx17
  cases k with
  | zero => omega
  | succ m =>
    rw [ex]
    exact no_fp_S_SS_Sc_norm (iterS_pure m) (norm_iterS m) ht

/-- Unconditional kill of Block 30 `(2, 20)` with `r = 16` (`S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S))`). -/
theorem no_fp_block30_2_20_16 {r t : Term} (hr : PureS r) (ht : PureS t) (hr16 : fold r = 16) :
    ¬ Convertible ((S ⬝ (S ⬝ S) ⬝ (S ⬝ r)) ⬝ t) t :=
  no_fp_S_SS_Sc_norm hr (norm_of_fold16 hr hr16) ht

/-- Unconditional kill of Block 30 `(2, 27)` for EVERY normalizing `c`: `S ⬝ (S ⬝ S) ⬝ (S ⬝ c)`. -/
theorem no_fp_block30_2_27_norm {c t : Term} (hc : PureS c) (hnc : Normalizing c) (ht : PureS t) :
    ¬ Convertible ((S ⬝ (S ⬝ S) ⬝ (S ⬝ c)) ⬝ t) t :=
  no_fp_S_SS_Sc_norm hc hnc ht

/-- Wall 1 (Block 12: `f →* S ⬝ S ⬝ y`) kill for `y = S ⬝ x` with `fold x = 6` (`fold y = 10`). -/
theorem no_fp_block12_y10_06 {f x t : Term} (hx : PureS x) (ht : PureS t)
    (hx6 : fold x = 6) (hfy : WSteps f (S ⬝ S ⬝ (S ⬝ x))) :
    ¬ Convertible (f ⬝ t) t := by
  obtain ⟨nx, hnx, hnorm⟩ := norm_of_fold6 hx hx6
  have hny : Normalizing (S ⬝ x) := ⟨S ⬝ nx, WSteps.right S hnx, fun _ h => by
    cases h with | left _ h1 => cases h1 | right _ h2 => exact hnorm _ h2⟩
  exact no_fp_SS_hnf1_norm (.app .S hx) hny ht hfy (.refl _)

/-- Wall 1 (Block 12: `f →* S ⬝ S ⬝ y`) kill for `y = S ⬝ r` with `fold r = 16` (`fold y = 20`). -/
theorem no_fp_block12_y20_16 {f r t : Term} (hr : PureS r) (ht : PureS t)
    (hr16 : fold r = 16) (hfy : WSteps f (S ⬝ S ⬝ (S ⬝ r))) :
    ¬ Convertible (f ⬝ t) t := by
  obtain ⟨nr, hnr, hnorm⟩ := norm_of_fold16 hr hr16
  have hny : Normalizing (S ⬝ r) := ⟨S ⬝ nr, WSteps.right S hnr, fun _ h => by
    cases h with | left _ h1 => cases h1 | right _ h2 => exact hnorm _ h2⟩
  exact no_fp_SS_hnf1_norm (.app .S hr) hny ht hfy (.refl _)

/-- Wall 1 (Block 12: `f →* S ⬝ S ⬝ (S ⬝ c)`) kill for EVERY normalizing `c` (Block 27). -/
theorem no_fp_block12_y27_norm {f c t : Term} (hc : PureS c) (hnc : Normalizing c) (ht : PureS t)
    (hfy : WSteps f (S ⬝ S ⬝ (S ⬝ c))) :
    ¬ Convertible (f ⬝ t) t := by
  obtain ⟨nc, hnc', hnorm⟩ := hnc
  have hny : Normalizing (S ⬝ c) := ⟨S ⬝ nc, WSteps.right S hnc', fun _ h => by
    cases h with | left _ h1 => cases h1 | right _ h2 => exact hnorm _ h2⟩
  exact no_fp_SS_hnf1_norm (.app .S hc) hny ht hfy (.refl _)

/-! ## Part 4: Wall 3 Exhaustive Size-`≤ 11` Kernel-Verified Closure (All 23,714 Closed Pure-`S` Terms!) -/

/-- Purely structurally recursive Berarducci-tree non-36 checkers (depths 0, 1, 2):
each is structural on `width : Nat` so `decide +kernel` reduces with zero `WellFounded.fix`. -/
def refutesDiagD0 (fuel : Nat) : Nat → Term → Bool
  | 0, _ => false
  | width + 1, t =>
    match firstStable? fuel t with
    | none => false
    | some (f, w) => (fold w != 36) || refutesDiagD0 fuel width f

def refutesDiagD1 (fuel : Nat) : Nat → Term → Bool
  | 0, _ => false
  | width + 1, t =>
    match firstStable? fuel t with
    | none => false
    | some (f, w) => (fold w != 36) || refutesDiagD0 fuel 4 w || refutesDiagD1 fuel width f

def refutesDiagD2 (fuel : Nat) : Nat → Term → Bool
  | 0, _ => false
  | width + 1, t =>
    match firstStable? fuel t with
    | none => false
    | some (f, w) => (fold w != 36) || refutesDiagD1 fuel 4 w || refutesDiagD2 fuel width f

/-- Helper: given `firstStable? fuel u = some (f, w)` for `p ⬝ p =_β p` and `p =_β u`,
both `f` and `w` are convertible to `p` and `fold w = 36`. -/
theorem diag_firstStable_props {fuel : Nat} {p u f w : Term}
    (hp : PureS p) (hu : PureS u) (hfp : Convertible (p ⬝ p) p) (hpu : Convertible p u)
    (hfs : firstStable? fuel u = some (f, w)) :
    PureS f ∧ PureS w ∧ Convertible p f ∧ Convertible p w ∧ fold w = 36 := by
  have hF := firstStable?_sound fuel hu hfs
  have hpf := (steps_pure hu hF.1).app_inv.1
  have hpw := (steps_pure hu hF.1).app_inv.2
  obtain ⟨hp36, f₀, w₀, _, _, hF₀, hcf₀, hcw₀, _⟩ := diag_fp_forces_bot_and_self_tooth hp hu hfp hpu.symm
  obtain ⟨cw, cf⟩ := lemma_T hu hu (.refl u) hF.1 hF.2.1 hF₀.1 hF₀.2.1
  have hcf : Convertible p f := hcf₀.symm.trans cf.symm
  have hcw : Convertible p w := hcw₀.symm.trans cw.symm
  have hw36 : fold w = 36 := (fold_conv hpw hp hcw.symm).trans hp36
  exact ⟨hpf, hpw, hcf, hcw, hw36⟩

theorem not_diag_fp_of_D0 (fuel : Nat) :
    ∀ (width : Nat) {p u : Term}, PureS p → PureS u →
      Convertible (p ⬝ p) p → Convertible p u → refutesDiagD0 fuel width u = true → False
  | 0, _, _, _, _, _, _, h => by cases h
  | width + 1, p, u, hp, hu, hfp, hpu, h => by
    simp only [refutesDiagD0] at h
    cases hfs : firstStable? fuel u with
    | none => rw [hfs] at h; cases h
    | some fw =>
      rcases fw with ⟨f, w⟩
      rw [hfs] at h
      obtain ⟨hpf, _, hcf, _, hw36⟩ := diag_firstStable_props hp hu hfp hpu hfs
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      rcases h with hne | hrec
      · exact hne hw36
      · exact not_diag_fp_of_D0 fuel width hp hpf hfp hcf hrec

theorem not_diag_fp_of_D1 (fuel : Nat) :
    ∀ (width : Nat) {p u : Term}, PureS p → PureS u →
      Convertible (p ⬝ p) p → Convertible p u → refutesDiagD1 fuel width u = true → False
  | 0, _, _, _, _, _, _, h => by cases h
  | width + 1, p, u, hp, hu, hfp, hpu, h => by
    simp only [refutesDiagD1] at h
    cases hfs : firstStable? fuel u with
    | none => rw [hfs] at h; cases h
    | some fw =>
      rcases fw with ⟨f, w⟩
      rw [hfs] at h
      obtain ⟨hpf, hpw, hcf, hcw, hw36⟩ := diag_firstStable_props hp hu hfp hpu hfs
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      rcases h with (hne | hrecW) | hrecF
      · exact hne hw36
      · exact not_diag_fp_of_D0 fuel 4 hp hpw hfp hcw hrecW
      · exact not_diag_fp_of_D1 fuel width hp hpf hfp hcf hrecF

theorem not_diag_fp_of_D2 (fuel : Nat) :
    ∀ (width : Nat) {p u : Term}, PureS p → PureS u →
      Convertible (p ⬝ p) p → Convertible p u → refutesDiagD2 fuel width u = true → False
  | 0, _, _, _, _, _, _, h => by cases h
  | width + 1, p, u, hp, hu, hfp, hpu, h => by
    simp only [refutesDiagD2] at h
    cases hfs : firstStable? fuel u with
    | none => rw [hfs] at h; cases h
    | some fw =>
      rcases fw with ⟨f, w⟩
      rw [hfs] at h
      obtain ⟨hpf, hpw, hcf, hcw, hw36⟩ := diag_firstStable_props hp hu hfp hpu hfs
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      rcases h with (hne | hrecW) | hrecF
      · exact hne hw36
      · exact not_diag_fp_of_D1 fuel 4 hp hpw hfp hcw hrecW
      · exact not_diag_fp_of_D2 fuel width hp hpf hfp hcf hrecF

/-- Fast combined Wall 3 refuter checking Block 16, Block 24, AND Diagonal `p ⬝ p =_β p` in one pass.
Calling `D0` then `D1` before `D2` means only 27 of the 3,200 size-11 `fold = 36` terms ever reach `D2`. -/
def refutesDiagFastB (t : Term) : Bool :=
  refutesDiagD0 25 8 t || refutesDiagD1 25 4 t || refutesDiagD2 35 4 t

def refutesWall3B (t : Term) : Bool :=
  refutesB16And24B t && refutesDiagFastB t

/-- Low-memory sharded checker for size-11 terms `a ⬝ b` with `sz a = s1`, `sz b = 11 - s1`,
skipping `fold a = 36` (which is handled algebraically via `lemma_A` in 5 lines!). -/
def checkSplit11 (P : Term → Bool) (s1 : Nat) : Bool :=
  let bsF := (termsOfSize (11 - s1)).map fun b => (b, fold b)
  (termsOfSize s1).all fun a =>
    let fa := fold a
    (fa == 36) || bsF.all fun bf => (β fa bf.2 != 36) || P (a ⬝ bf.1)

/-- Sub-sharded checker for `s1 = 10` (`u = (c ⬝ d) ⬝ S` with `sz c = s1a`, `sz d = 10 - s1a`)
so no kernel `List.all` ever exceeds 1,430 elements. -/
def checkSplit10S (P : Term → Bool) (s1a : Nat) : Bool :=
  let dsF := (termsOfSize (10 - s1a)).map fun d => (d, fold d)
  (termsOfSize s1a).all fun c =>
    let fc := fold c
    dsF.all fun df =>
      let fa := β fc df.2
      (fa == 36) || (β fa 0 != 36) || P ((c ⬝ df.1) ⬝ S)

theorem checkSplit11_sound {P : Term → Bool} {s1 : Nat} (h : checkSplit11 P s1 = true)
    {a b : Term} (ha : PureS a) (hb : PureS b) (hsa : sz a = s1) (hsb : sz b = 11 - s1)
    (hna36 : fold a ≠ 36) (h36 : fold (a ⬝ b) = 36) : P (a ⬝ b) = true := by
  simp only [checkSplit11, List.all_eq_true, List.mem_map, Bool.or_eq_true, bne_iff_ne,
    beq_iff_eq, ne_eq] at h
  have h1 := (h a (mem_termsOfSize s1 a ha hsa)).resolve_left hna36
  have hb_mem : (b, fold b) ∈ (termsOfSize (11 - s1)).map (fun b => (b, fold b)) :=
    List.mem_map.mpr ⟨b, mem_termsOfSize (11 - s1) b hb hsb, rfl⟩
  exact (h1 (b, fold b) (List.mem_map.mp hb_mem)).resolve_left (fun hn => hn h36)

theorem checkSplit10S_sound {P : Term → Bool} {s1a : Nat} (h : checkSplit10S P s1a = true)
    {c d : Term} (hc : PureS c) (hd : PureS d) (hsc : sz c = s1a) (hsd : sz d = 10 - s1a)
    (hna36 : fold (c ⬝ d) ≠ 36) (h36 : fold ((c ⬝ d) ⬝ S) = 36) : P ((c ⬝ d) ⬝ S) = true := by
  simp only [checkSplit10S, List.all_eq_true, List.mem_map, Bool.or_eq_true, bne_iff_ne,
    beq_iff_eq, ne_eq] at h
  have hd_mem : (d, fold d) ∈ (termsOfSize (10 - s1a)).map (fun d => (d, fold d)) :=
    List.mem_map.mpr ⟨d, mem_termsOfSize (10 - s1a) d hd hsd, rfl⟩
  have h1 := h c (mem_termsOfSize s1a c hc hsc) (d, fold d) (List.mem_map.mp hd_mem)
  rcases h1 with (h1a | h1b) | h1c
  · exact absurd h1a hna36
  · exact absurd h36 h1b
  · exact h1c

-- Combined sharded Wall 3 certificates (Block 16 + Block 24 + Diagonal) for all size-11 `fold a ≠ 36` terms
theorem wall3_sz11_s1   : checkSplit11 refutesWall3B 1 = true := by decide +kernel
theorem wall3_sz11_s2   : checkSplit11 refutesWall3B 2 = true := by decide +kernel
theorem wall3_sz11_s3   : checkSplit11 refutesWall3B 3 = true := by decide +kernel
theorem wall3_sz11_s4   : checkSplit11 refutesWall3B 4 = true := by decide +kernel
theorem wall3_sz11_s5   : checkSplit11 refutesWall3B 5 = true := by decide +kernel
theorem wall3_sz11_s6   : checkSplit11 refutesWall3B 6 = true := by decide +kernel
theorem wall3_sz11_s7   : checkSplit11 refutesWall3B 7 = true := by decide +kernel
theorem wall3_sz11_s8   : checkSplit11 refutesWall3B 8 = true := by decide +kernel
theorem wall3_sz11_s9   : checkSplit11 refutesWall3B 9 = true := by decide +kernel
theorem wall3_sz10S_s1  : checkSplit10S refutesWall3B 1 = true := by decide +kernel
theorem wall3_sz10S_s2  : checkSplit10S refutesWall3B 2 = true := by decide +kernel
theorem wall3_sz10S_s3  : checkSplit10S refutesWall3B 3 = true := by decide +kernel
theorem wall3_sz10S_s4  : checkSplit10S refutesWall3B 4 = true := by decide +kernel
theorem wall3_sz10S_s5  : checkSplit10S refutesWall3B 5 = true := by decide +kernel
theorem wall3_sz10S_s6  : checkSplit10S refutesWall3B 6 = true := by decide +kernel
theorem wall3_sz10S_s7  : checkSplit10S refutesWall3B 7 = true := by decide +kernel
theorem wall3_sz10S_s8  : checkSplit10S refutesWall3B 8 = true := by decide +kernel
theorem wall3_sz10S_s9  : checkSplit10S refutesWall3B 9 = true := by decide +kernel

/-- Helper: every `PureS b` with `sz b ≤ 3` has `fold b ≠ 31 ∧ fold b ≠ 36`. -/
theorem fold_ne_31_36_of_sz_le_3 {b : Term} (hb : PureS b) (hsz : sz b ≤ 3) :
    fold b ≠ 31 ∧ fold b ≠ 36 := by
  have hcert : ([1, 2, 3].all fun n => (termsOfSize n).all fun x => fold x != 31 && fold x != 36) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, Bool.and_eq_true,
    bne_iff_ne, ne_eq] at hcert
  have hpos := sz_pos b
  have hmem : sz b = 1 ∨ sz b = 2 ∨ sz b = 3 := by omega
  exact hcert (sz b) hmem b (mem_termsOfSize (sz b) b hb rfl)

/-- Helper: `PureS b` with `sz b = 1` implies `b = S`. -/
theorem eq_S_of_sz_1 {b : Term} (hb : PureS b) (h1 : sz b = 1) : b = S := by
  cases hb with
  | S => rfl
  | @app x y _ _ =>
    have := sz_pos x; have := sz_pos y
    have : sz x + sz y = 1 := h1
    omega

/-- Unified soundness for any size-11 `fold = 36` term `u = a ⬝ b` with `fold a ≠ 36`. -/
theorem wall3_sz11_of_non36_head {a b : Term} (ha : PureS a) (hb : PureS b)
    (hsz : sz (a ⬝ b) = 11) (hna36 : fold a ≠ 36) (h36 : fold (a ⬝ b) = 36) :
    refutesWall3B (a ⬝ b) = true := by
  have hpos_a := sz_pos a
  have hpos_b := sz_pos b
  have hsum : sz a + sz b = 11 := hsz
  have hs1 : sz a = 1 ∨ sz a = 2 ∨ sz a = 3 ∨ sz a = 4 ∨ sz a = 5 ∨
             sz a = 6 ∨ sz a = 7 ∨ sz a = 8 ∨ sz a = 9 ∨ sz a = 10 := by omega
  rcases hs1 with e | e | e | e | e | e | e | e | e | e
  · exact checkSplit11_sound wall3_sz11_s1 ha hb e (by omega) hna36 h36
  · exact checkSplit11_sound wall3_sz11_s2 ha hb e (by omega) hna36 h36
  · exact checkSplit11_sound wall3_sz11_s3 ha hb e (by omega) hna36 h36
  · exact checkSplit11_sound wall3_sz11_s4 ha hb e (by omega) hna36 h36
  · exact checkSplit11_sound wall3_sz11_s5 ha hb e (by omega) hna36 h36
  · exact checkSplit11_sound wall3_sz11_s6 ha hb e (by omega) hna36 h36
  · exact checkSplit11_sound wall3_sz11_s7 ha hb e (by omega) hna36 h36
  · exact checkSplit11_sound wall3_sz11_s8 ha hb e (by omega) hna36 h36
  · exact checkSplit11_sound wall3_sz11_s9 ha hb e (by omega) hna36 h36
  · have eb : b = S := eq_S_of_sz_1 hb (by omega)
    subst eb
    cases ha with
    | S => exact absurd e (by decide)
    | @app c d hc hd =>
      have hpc := sz_pos c; have hpd := sz_pos d
      have hcd : sz c + sz d = 10 := e
      have hs1a : sz c = 1 ∨ sz c = 2 ∨ sz c = 3 ∨ sz c = 4 ∨ sz c = 5 ∨
                  sz c = 6 ∨ sz c = 7 ∨ sz c = 8 ∨ sz c = 9 := by omega
      rcases hs1a with ec | ec | ec | ec | ec | ec | ec | ec | ec
      · exact checkSplit10S_sound wall3_sz10S_s1 hc hd ec (by omega) hna36 h36
      · exact checkSplit10S_sound wall3_sz10S_s2 hc hd ec (by omega) hna36 h36
      · exact checkSplit10S_sound wall3_sz10S_s3 hc hd ec (by omega) hna36 h36
      · exact checkSplit10S_sound wall3_sz10S_s4 hc hd ec (by omega) hna36 h36
      · exact checkSplit10S_sound wall3_sz10S_s5 hc hd ec (by omega) hna36 h36
      · exact checkSplit10S_sound wall3_sz10S_s6 hc hd ec (by omega) hna36 h36
      · exact checkSplit10S_sound wall3_sz10S_s7 hc hd ec (by omega) hna36 h36
      · exact checkSplit10S_sound wall3_sz10S_s8 hc hd ec (by omega) hna36 h36
      · exact checkSplit10S_sound wall3_sz10S_s9 hc hd ec (by omega) hna36 h36

/-- Helper: if `sz a + sz b = 11` and `fold a = 36`, then `sz b ≤ 3` (since `fold a = 36 → sz a ≥ 8`). -/
theorem sz_b_le_3_of_fold_a_36 {a b : Term} (ha : PureS a) (hsz : sz (a ⬝ b) = 11)
    (ha36 : fold a = 36) : sz b ≤ 3 := by
  have hge8 : 8 ≤ sz a := by
    rcases Decidable.em (8 ≤ sz a) with h | hlt
    · exact h
    · have hls : ∀ x, FireTwoStateComplete.leaves x = sz x := by
        intro x; induction x with
        | S | K | I => rfl
        | app u v ihu ihv => simp [FireTwoStateComplete.leaves, sz, ihu, ihv]
      exact absurd ha36 (SDynamicsMin.no_bot_le_seven a ha (by rw [hls a]; omega))
  have hsum : sz a + sz b = 11 := hsz
  omega

/-- **Exhaustive Size-`≤ 11` Closure for Block 16 (`S (S S S) S`)**:
no fixed point `f ⬝ t =_β t` with `fold f = 16` is convertible to ANY closed pure-`S` term `u`
of size `≤ 11` (ruling out all **23,714** closed pure-`S` terms of size `≤ 11`, including all
**4,092** `fold = 36` terms!). -/
theorem block16_not_conv_of_sz_le_11 {f t u : Term} (hf : PureS f) (ht : PureS t) (hu : PureS u)
    (hf16 : fold f = 16) (hfp : Convertible (f ⬝ t) t) (hsz : sz u ≤ 11) :
    ¬ Convertible u t := by
  rcases Nat.lt_or_eq_of_le hsz with hlt | h11
  · exact block16_not_conv_of_sz_le_10 hf ht hu hf16 hfp (Nat.le_of_lt_succ hlt)
  · intro hcu
    obtain ⟨ht36, hspec⟩ := block16_toothFold?_spec hf ht hf16 hfp
    have hu36 : fold u = 36 := (fold_conv hu ht hcu).trans ht36
    cases hu with
    | S => exact absurd h11 (by decide)
    | @app a b ha hb =>
      cases h36a : (fold a == 36)
      · have hna36 : fold a ≠ 36 := fun h => by rw [h] at h36a; cases h36a
        have hall := wall3_sz11_of_non36_head ha hb h11 hna36 hu36
        have href : refutesB16And24B (a ⬝ b) = true := ((Bool.and_eq_true _ _).mp hall).1
        exact not_period2_of_refutesB16And24B (.inl rfl) href
          (fun m hm => (hspec 0 30 (a ⬝ b) m (.app ha hb) hcu).1 hm)
          (fun m hm => (hspec 0 30 (a ⬝ b) m (.app ha hb) hcu).2 hm)
          (fun m hm => (hspec 1 30 (a ⬝ b) m (.app ha hb) hcu).1 hm)
          (fun m hm => (hspec 1 30 (a ⬝ b) m (.app ha hb) hcu).2 hm)
      · have ha36 : fold a = 36 := beq_iff_eq.mp h36a
        have hsb3 := sz_b_le_3_of_fold_a_36 ha h11 ha36
        have hne31 := (fold_ne_31_36_of_sz_le_3 hb hsb3).1
        have hfs : firstStable? 30 (a ⬝ b) = some (a, b) := by
          unfold firstStable?; dsimp only; rw [h36a]; rfl
        have htf0 : toothFold? 30 0 (a ⬝ b) = some (fold b) := by
          unfold toothFold?; rw [hfs]; rfl
        exact hne31 ((hspec 0 30 (a ⬝ b) (fold b) (.app ha hb) hcu).1 htf0)

/-- **Exhaustive Size-`≤ 11` Closure for Block 24 (`S (S S S) (S S)`)**:
no fixed point `f ⬝ t =_β t` with `fold f = 24` is convertible to ANY closed pure-`S` term `u`
of size `≤ 11` (ruling out all **23,714** closed pure-`S` terms of size `≤ 11`, including all
**4,092** `fold = 36` terms!). -/
theorem block24_not_conv_of_sz_le_11 {f t u : Term} (hf : PureS f) (ht : PureS t) (hu : PureS u)
    (hf24 : fold f = 24) (hfp : Convertible (f ⬝ t) t) (hsz : sz u ≤ 11) :
    ¬ Convertible u t := by
  rcases Nat.lt_or_eq_of_le hsz with hlt | h11
  · exact block24_not_conv_of_sz_le_10 hf ht hu hf24 hfp (Nat.le_of_lt_succ hlt)
  · intro hcu
    obtain ⟨ht36, hspec⟩ := block24_toothFold?_spec hf ht hf24 hfp
    have hu36 : fold u = 36 := (fold_conv hu ht hcu).trans ht36
    cases hu with
    | S => exact absurd h11 (by decide)
    | @app a b ha hb =>
      cases h36a : (fold a == 36)
      · have hna36 : fold a ≠ 36 := fun h => by rw [h] at h36a; cases h36a
        have hall := wall3_sz11_of_non36_head ha hb h11 hna36 hu36
        have href : refutesB16And24B (a ⬝ b) = true := ((Bool.and_eq_true _ _).mp hall).1
        exact not_period2_of_refutesB16And24B (.inr rfl) href
          (fun m hm => (hspec 0 30 (a ⬝ b) m (.app ha hb) hcu).1 hm)
          (fun m hm => (hspec 0 30 (a ⬝ b) m (.app ha hb) hcu).2 hm)
          (fun m hm => (hspec 1 30 (a ⬝ b) m (.app ha hb) hcu).1 hm)
          (fun m hm => (hspec 1 30 (a ⬝ b) m (.app ha hb) hcu).2 hm)
      · have ha36 : fold a = 36 := beq_iff_eq.mp h36a
        have hsb3 := sz_b_le_3_of_fold_a_36 ha h11 ha36
        have hne31 := (fold_ne_31_36_of_sz_le_3 hb hsb3).1
        have hfs : firstStable? 30 (a ⬝ b) = some (a, b) := by
          unfold firstStable?; dsimp only; rw [h36a]; rfl
        have htf0 : toothFold? 30 0 (a ⬝ b) = some (fold b) := by
          unfold toothFold?; rw [hfs]; rfl
        exact hne31 ((hspec 0 30 (a ⬝ b) (fold b) (.app ha hb) hcu).1 htf0)

/-- **Exhaustive Size-`≤ 11` Diagonal Separation (`diag_fp_not_conv_of_sz_le_11`)**:
no closed pure-`S` diagonal fixed point `p ⬝ p =_β p` is convertible to ANY closed pure-`S` term
`v` of size `≤ 11` (ruling out all **23,714** closed pure-`S` terms of size `≤ 11`: 6,918 of size
`≤ 10` plus all 16,796 of size `11`, including all 3,200 size-11 `fold = 36` terms!). -/
theorem diag_fp_not_conv_of_sz_le_11 {p v : Term} (hp : PureS p) (hv : PureS v)
    (hc : Convertible (p ⬝ p) p) (hsz : sz v ≤ 11) : ¬ Convertible p v := by
  rcases Nat.lt_or_eq_of_le hsz with hlt | h11
  · exact diag_fp_not_conv_of_sz_le_10 hp hv hc (Nat.le_of_lt_succ hlt)
  · intro hpv
    have hv36 : fold v = 36 :=
      (fold_conv hv hp hpv.symm).trans (diag_fp_forces_bot_and_self_tooth hp hp hc (.refl p)).1
    cases hv with
    | S => exact absurd h11 (by decide)
    | @app a b ha hb =>
      cases h36a : (fold a == 36)
      · have hna36 : fold a ≠ 36 := fun h => by rw [h] at h36a; cases h36a
        have hall := wall3_sz11_of_non36_head ha hb h11 hna36 hv36
        have hdiag : refutesDiagFastB (a ⬝ b) = true := ((Bool.and_eq_true _ _).mp hall).2
        rcases (Bool.or_eq_true _ _).mp hdiag with h12 | h3
        · rcases (Bool.or_eq_true _ _).mp h12 with h1 | h2
          · exact not_diag_fp_of_D0 25 8 hp (.app ha hb) hc hpv h1
          · exact not_diag_fp_of_D1 25 4 hp (.app ha hb) hc hpv h2
        · exact not_diag_fp_of_D2 35 4 hp (.app ha hb) hc hpv h3
      · have ha36 : fold a = 36 := beq_iff_eq.mp h36a
        have hsb3 := sz_b_le_3_of_fold_a_36 ha h11 ha36
        have hne36 := (fold_ne_31_36_of_sz_le_3 hb hsb3).2
        have hfs : firstStable? 30 (a ⬝ b) = some (a, b) := by
          unfold firstStable?; dsimp only; rw [h36a]; rfl
        exact hne36 (diag_firstStable_props hp (.app ha hb) hc hpv hfs).2.2.2.2

/-- Combined summary theorem of `Ski.A6B14Wall3`. -/
theorem a6B14Wall3_summary :
    -- 1. Block 22 complete Wall 3 spine reduction
    (∀ f t, PureS f → PureS t → fold f = 22 → Convertible (f ⬝ t) t →
      fold t = 31 ∧ ∃ w a b, PureS w ∧ PureS a ∧ PureS b ∧
        WSteps f (S ⬝ (S ⬝ (S ⬝ S)) ⬝ w) ∧ Steps t (S ⬝ a ⬝ b) ∧ fold a = 36 ∧
        Convertible a (a ⬝ (w ⬝ t) ⬝ (b ⬝ (w ⬝ t)))) ∧
    -- 2. Block 14 (8, 0) exact Wall 3 spine reduction
    (∀ f t, PureS f → PureS t → fold f = 14 → Convertible (f ⬝ t) t →
      f = S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S ∧ fold t = 31 ∧ fold (t ⬝ (S ⬝ t)) = 36 ∧
      ∃ a b, PureS a ∧ PureS b ∧ Steps t (S ⬝ a ⬝ b) ∧
        Convertible (t ⬝ (S ⬝ t))
          ((t ⬝ (S ⬝ t)) ⬝ ((t ⬝ (S ⬝ t)) ⬝ (S ⬝ t)) ⬝ (b ⬝ (S ⬝ t)))) ∧
    -- 3. Wall 2 (Block 30 HNF1) & Wall 1 (Block 12 HNF1) kills
    ((∀ x t, PureS x → PureS t → fold x = 8 → ¬ Convertible ((S ⬝ (S ⬝ S) ⬝ x) ⬝ t) t) ∧
     (∀ x t, PureS x → PureS t → fold x = 17 → ¬ Convertible ((S ⬝ (S ⬝ S) ⬝ x) ⬝ t) t) ∧
     (∀ f x t, PureS x → PureS t → fold x = 6 → WSteps f (S ⬝ S ⬝ (S ⬝ x)) → ¬ Convertible (f ⬝ t) t)) ∧
    -- 4. Exhaustive size-≤ 11 Wall 3 closure (23,714 closed pure-S terms)
    ((∀ f t u, PureS f → PureS t → PureS u → fold f = 16 → Convertible (f ⬝ t) t → sz u ≤ 11 → ¬ Convertible u t) ∧
     (∀ f t u, PureS f → PureS t → PureS u → fold f = 24 → Convertible (f ⬝ t) t → sz u ≤ 11 → ¬ Convertible u t) ∧
     (∀ p v, PureS p → PureS v → Convertible (p ⬝ p) p → sz v ≤ 11 → ¬ Convertible p v)) :=
  ⟨fun _ _ hf ht h22 hfp => block22_fp_bot_spine hf ht h22 hfp,
   fun _ _ hf ht h14 hfp => block14_fp_bot_spine hf ht h14 hfp,
   ⟨fun _ _ hx ht h8 => no_fp_block30_2_8 hx ht h8,
    fun _ _ hx ht h17 => no_fp_block30_2_17 hx ht h17,
    fun _ _ _ hx ht h6 hfy => no_fp_block12_y10_06 hx ht h6 hfy⟩,
   ⟨fun _ _ _ hf ht hu h16 hfp hsz => block16_not_conv_of_sz_le_11 hf ht hu h16 hfp hsz,
    fun _ _ _ hf ht hu h24 hfp hsz => block24_not_conv_of_sz_le_11 hf ht hu h24 hfp hsz,
    fun _ _ hp hv hc hsz => diag_fp_not_conv_of_sz_le_11 hp hv hc hsz⟩⟩

end A6B14Wall3
