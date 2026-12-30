import Ski.A6Wall2Close
open Term

/-!
# Open Question A6 Wall 2 Closure (`w = 30`): `no_S_St_w_v` to 36/38 Blocks

This module extends `Ski.A6Wall2Close` (#248) by closing **`fold w = 30`** unconditionally for
`S ⬝ (S ⬝ t ⬝ w) ⬝ v`:

1. **Syntactic Predecessor Rigidity & Tower Fibonacci Divergence**:
   * `steps_S_Sx_S_S_eq`: 0-step rigidity of `S ⬝ (S ⬝ x) ⬝ S ⬝ S`.
   * `steps_S_x_S_SS_cases`: `S ⬝ x ⬝ S ⬝ (S ⬝ S)` has at most 1 predecessor (`S ⬝ (S ⬝ x) ⬝ S ⬝ S`),
     both of size `sz x + 4`.
   * `steps_S_x_SS_SSS_sz`: for `x ≠ S`, every closed pure-`S` predecessor of
     `S ⬝ x ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))` has size `≥ sz x + 5`.
   * `shape17_iterS` & `fibT_add5_y0_fold36`: for `k ≥ 5`, `BExp.iterS k S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))`
     head-reduces to an HNF2 `S ⬝ f_k ⬝ f_{k+1}` with `fold f_k = 36 ≠ 31`.

2. **Unconditional `no_S_St_w_v_w30` → 36/38 Blocks (`no_S_St_w_v_36`)**:
   * `no_S_St_w_v_w30`: for all closed pure-`S` `t, v, w` with `fold w = 30`,
     `¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v)`.
   * `no_S_St_w_v_36`: covers **36 of 38 blocks of `w`** unconditionally (all except `{31, 36}`).

3. **Block 21 Sharpening (`no_fp_block21_restricts_y_31_36`)**:
   * Eliminates `y ∈ {2, 8, 17}` (`β y 31 = 30`) from Block 21's sole remaining `(2, 12)` form,
     reducing all of Block 21 to `f = S ⬝ (S ⬝ S) ⬝ x`, `fold x = 12`, `Steps x (S ⬝ S ⬝ y)`,
     with `β (fold y) 31 = 31 ∨ β (fold y) 31 = 36`.
-/

namespace A6W30Close
open HnfS HeadRec Conv Ncfp PointwiseFixedPoint A6Frontier A6Close A6Walls
open ClassicOpen A6Close2 A6Wall2Diag ClassicOpen2 A6Wrap A6Wall2Close
open BExp (shape1 shape3 shape6 shape12 iterS_run fibT)

/-! ## Section 1: Syntactic Rigidity, Tower Decomposition, & Finite Certificates for `w = 30` -/

/-- 0-step rigidity of `S ⬝ (S ⬝ x) ⬝ S ⬝ S` for any `PureS t`. -/
theorem steps_S_Sx_S_S_eq {t x : Term} (ht : PureS t)
    (hs : Steps t (S ⬝ (S ⬝ x) ⬝ S ⬝ S)) : t = S ⬝ (S ⬝ x) ⬝ S ⬝ S := by
  rcases Decidable.em (t = S ⬝ (S ⬝ x) ⬝ S ⬝ S) with rfl | hne
  · rfl
  · exfalso
    obtain ⟨F, hsF, s⟩ := plus_last (plus_of_steps_ne hs hne)
    have hF := steps_pure ht hsF
    cases s with
    | K _ _ => exact hF.app_inv.1.app_inv.1.not_K
    | I _ => exact hF.app_inv.1.not_I
    | left _ s1 =>
      have hF1 := hF.app_inv.1
      cases s1 with
      | K _ _ => exact hF1.app_inv.1.app_inv.1.not_K
      | I _ => exact hF1.app_inv.1.not_I
      | left _ s2 =>
        have hF2 := hF1.app_inv.1
        cases s2 with
        | K _ _ => exact hF2.app_inv.1.app_inv.1.not_K
        | I _ => exact hF2.app_inv.1.not_I
        | left _ s3 =>
          have hF3 := hF2.app_inv.1
          cases s3 with
          | K _ _ => exact hF3.app_inv.1.app_inv.1.not_K
          | I _ => exact hF3.app_inv.1.not_I

/-- `S ⬝ x ⬝ S ⬝ (S ⬝ S)` has at most one predecessor: either `t = S ⬝ x ⬝ S ⬝ (S ⬝ S)`
or `t = S ⬝ (S ⬝ x) ⬝ S ⬝ S` (both of size `sz x + 4`). -/
theorem steps_S_x_S_SS_cases {t x : Term} (ht : PureS t)
    (hs : Steps t (S ⬝ x ⬝ S ⬝ (S ⬝ S))) :
    t = S ⬝ x ⬝ S ⬝ (S ⬝ S) ∨ t = S ⬝ (S ⬝ x) ⬝ S ⬝ S := by
  rcases Decidable.em (t = S ⬝ x ⬝ S ⬝ (S ⬝ S)) with rfl | hne
  · exact .inl rfl
  · obtain ⟨F, hsF, s⟩ := plus_last (plus_of_steps_ne hs hne)
    have hF := steps_pure ht hsF
    cases s with
    | S a b c => exact .inr (steps_S_Sx_S_S_eq ht hsF)
    | K _ _ => exact (hF.app_inv.1.app_inv.1.not_K).elim
    | I _ => exact (hF.app_inv.1.not_I).elim
    | left _ s1 =>
      exfalso
      have hF1 := hF.app_inv.1
      cases s1 with
      | K _ _ => exact hF1.app_inv.1.app_inv.1.not_K
      | I _ => exact hF1.app_inv.1.not_I
      | left _ s2 =>
        have hF2 := hF1.app_inv.1
        cases s2 with
        | K _ _ => exact hF2.app_inv.1.app_inv.1.not_K
        | I _ => exact hF2.app_inv.1.not_I
        | left _ s3 =>
          have hF3 := hF2.app_inv.1
          cases s3 with
          | K _ _ => exact hF3.app_inv.1.app_inv.1.not_K
          | I _ => exact hF3.app_inv.1.not_I

/-- Size lower bound for predecessors of `S ⬝ x ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))` when `x ≠ S`:
every `PureS t` stepping to it has `sz x + 5 ≤ sz t`. -/
theorem steps_S_x_SS_SSS_sz {t x : Term} (ht : PureS t) (hxne : x ≠ S)
    (hs : Steps t (S ⬝ x ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) : sz x + 5 ≤ sz t := by
  rcases Decidable.em (t = S ⬝ x ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) with rfl | hne
  · show sz x + 5 ≤ ((1 + sz x) + (1 + 1)) + (1 + (1 + 1)); omega
  · obtain ⟨F, hsF, s⟩ := plus_last (plus_of_steps_ne hs hne)
    have hF := steps_pure ht hsF
    cases s with
    | S a b c =>
      rcases steps_S_x_S_SS_cases ht hsF with rfl | rfl
      · show sz x + 5 ≤ ((1 + (1 + sz x)) + 1) + (1 + 1); omega
      · show sz x + 5 ≤ ((1 + (1 + (1 + sz x))) + 1) + 1; omega
    | K _ _ => exact (hF.app_inv.1.app_inv.1.not_K).elim
    | I _ => exact (hF.app_inv.1.not_I).elim
    | left _ s1 =>
      exfalso
      have hF1 := hF.app_inv.1
      cases s1 with
      | S a b c => exact hxne rfl
      | K _ _ => exact hF1.app_inv.1.app_inv.1.not_K
      | I _ => exact hF1.app_inv.1.not_I
      | left _ s2 =>
        have hF2 := hF1.app_inv.1
        cases s2 with
        | K _ _ => exact hF2.app_inv.1.app_inv.1.not_K
        | I _ => exact hF2.app_inv.1.not_I
        | left _ s3 =>
          have hF3 := hF2.app_inv.1
          cases s3 with
          | K _ _ => exact hF3.app_inv.1.app_inv.1.not_K
          | I _ => exact hF3.app_inv.1.not_I

/-- Helper: `fold x ∈ {3, 6, 12}` implies `∃ z, PureS z ∧ Steps x (S ⬝ S ⬝ z)`. -/
theorem steps_of_shape3_6_12 {x : Term} (hx : PureS x)
    (h : fold x = 3 ∨ fold x = 6 ∨ fold x = 12) :
    ∃ z, PureS z ∧ Steps x (S ⬝ S ⬝ z) := by
  rcases h with h3 | h6 | h12
  · rw [shape3 hx h3]; exact ⟨.S, .S, .refl _⟩
  · exact ⟨S ⬝ S, .app .S .S, steps_of_shape6 hx h6⟩
  · exact steps_of_shape12 hx h12

/-- Helper: any `PureS z` with `fold z = 17` is a literal tower `BExp.iterS k S` with `k ≥ 5`. -/
theorem shape17_iterS : ∀ {z : Term}, PureS z → fold z = 17 →
    ∃ k, 5 ≤ k ∧ z = BExp.iterS k S := by
  intro z hz h17
  induction z with
  | S => exact absurd h17 (by decide)
  | K => exact hz.not_K.elim
  | I => exact hz.not_I.elim
  | app a b _ ihb =>
    have ha := hz.app_inv.1
    have hb := hz.app_inv.2
    have hcert : ∀ u ∈ r38, ∀ v ∈ r38, β u v = 17 → u = 0 ∧ (v = 8 ∨ v = 17) := by decide
    obtain ⟨hu0, hv⟩ := hcert (fold a) (List.mem_range.mpr (fold_lt ha))
      (fold b) (List.mem_range.mpr (fold_lt hb)) h17
    have ea : a = S := (fold_eq_zero ha).mp hu0
    rw [ea]
    rcases hv with h8 | h17'
    · rw [shape8 hb h8]
      exact ⟨5, Nat.le_refl 5, rfl⟩
    · obtain ⟨k, hk, eb⟩ := ihb hb h17'
      exact ⟨k + 1, by omega, by rw [eb]; rfl⟩

/-- Helper: no `PureS r` with `fold r ∈ {4, 8, 17}` satisfies `Steps r (S ⬝ (S ⬝ S) ⬝ p)`. -/
theorem fold4_8_17_not_S_SS_self {r p : Term} (hr : PureS r)
    (h : fold r = 4 ∨ fold r = 8 ∨ fold r = 17)
    (hs : Steps r (S ⬝ (S ⬝ S) ⬝ p)) : False := by
  rcases h with h4 | h8 | h17
  · rw [shape4 hr h4] at hs
    have eq := InfNF.steps_from_hnf (.inr (.inl ⟨_, rfl⟩)) hs; cases eq
  · rw [shape8 hr h8] at hs
    have eq := InfNF.steps_from_hnf (.inr (.inl ⟨_, rfl⟩)) hs; cases eq
  · obtain ⟨k, hk, ek⟩ := shape17_iterS hr h17
    cases k with
    | zero => omega
    | succ k' =>
      rw [ek] at hs
      have eq := InfNF.steps_from_hnf (.inr (.inl ⟨_, rfl⟩)) hs; cases eq

/-- `fibT` preserves `fold = 36` on both components. -/
theorem fibT_fold36 : ∀ (m : Nat) (p : Term × Term),
    fold p.1 = 36 → fold p.2 = 36 →
    fold (fibT m p).1 = 36 ∧ fold (fibT m p).2 = 36 := by
  intro m
  induction m with
  | zero => intro p h1 h2; exact ⟨h1, h2⟩
  | succ m ih =>
    intro p h1 h2
    apply ih
    · exact h2
    · show β (fold p.1) (fold p.2) = 36; rw [h1, h2]; rfl

/-- `fibT (m + 5)` on `(S ⬝ (S ⬝ S), S ⬝ S ⬝ (S ⬝ (S ⬝ S)))` has `fold = 36` in its first component. -/
theorem fibT_add5_y0_fold36 (m : Nat) :
    fold (fibT (m + 5) (S ⬝ (S ⬝ S), S ⬝ S ⬝ (S ⬝ (S ⬝ S)))).1 = 36 := by
  have h5 : fold (fibT 5 (S ⬝ (S ⬝ S), S ⬝ S ⬝ (S ⬝ (S ⬝ S)))).1 = 36 ∧
      fold (fibT 5 (S ⬝ (S ⬝ S), S ⬝ S ⬝ (S ⬝ (S ⬝ S)))).2 = 36 := by
    constructor <;> decide +kernel
  have hadd : ∀ (a b : Nat) (p : Term × Term), fibT (a + b) p = fibT a (fibT b p) := by
    intro a b
    induction b with
    | zero => intro p; rfl
    | succ b ih =>
      intro p
      have : a + (b + 1) = (a + b) + 1 := by omega
      rw [this]
      exact ih (p.2, p.1 ⬝ p.2)
  rw [hadd m 5]
  exact (fibT_fold36 m _ h5.1 h5.2).1

/-- Finite certificates for `no_S_St_w_v_w30`. -/
def w30CertB : Bool :=
  -- 1. ft: β (β 0 (β (β 0 ft) 30)) fv = ft → ft = 31
  (r38.all fun ft => r38.all fun fv => (β (β 0 (β (β 0 ft) 30)) fv != ft) || (ft == 31)) &&
  -- 2. y₀: β y₀ 31 = 30 → y₀ ∈ {2, 8, 17}
  (r38.all fun y₀ => (β y₀ 31 != 30) || (y₀ == 2 || y₀ == 8 || y₀ == 17)) &&
  -- 3. x₀ ≠ 0, q: β x₀ q = 12 → x₀ = 1 ∨ q = 0
  (r38.all fun x₀ => r38.all fun q => (x₀ == 0) || (β x₀ q != 12) || (x₀ == 1 || q == 0)) &&
  -- 4. Form 0 P3: β b' 27 = 30 → b' ∈ {2, 8, 17}
  (r38.all fun b' => (β b' 27 != 30) || (b' == 2 || b' == 8 || b' == 17)) &&
  -- 5. Form 0 P3: β x' 31 = 22 → x' = 4
  (r38.all fun x' => (β x' 31 != 22) || (x' == 4)) &&
  -- 6. Form 1 P3 lr2 for y₀ ∈ {8, 17}: x' = 4
  ([8, 17].all fun y₀ => r38.all fun x' => r38.all fun b' =>
    (β b' 12 != 31) || (β x' y₀ != β 4 b') || (β (β (β 0 x') 1) y₀ != 31) || (x' == 4)) &&
  -- 7. Form 1 P3 lr2 for y₀ = 2: x' ∈ {3, 4, 6, 12}
  (r38.all fun x' => r38.all fun b' =>
    (β b' 12 != 31) || (β x' 2 != β 4 b') || (β (β (β 0 x') 1) 2 != 31) ||
    (x' == 3 || x' == 4 || x' == 6 || x' == 12)) &&
  -- 8. Form 1 y₀ = 2, z: β 1 fz ∈ {3, 6, 12} ∧ β (β fz 2) 12 = 31 → fz ∈ {2, 3, 4, 6, 7, 8, 12, 17}
  (r38.all fun fz =>
    (!(β 1 fz == 3 || β 1 fz == 6 || β 1 fz == 12)) || (β (β fz 2) 12 != 31) ||
    (fz == 2 || fz == 3 || fz == 4 || fz == 6 || fz == 7 || fz == 8 || fz == 12 || fz == 17)) &&
  -- 9. Form 2a lr2 (in a) for (y₀, r) = (2, 1): x₁ ∈ {8, 12, 17}
  (r38.all fun x₁ => r38.all fun p =>
    (β p 2 != 31) || (β x₁ 1 != β 2 p) || (β (β (β 0 x₁) 0) 1 != 31) ||
    (x₁ == 8 || x₁ == 12 || x₁ == 17)) &&
  -- 10. Form 2a u-step for (y₀, r) = (2, 1): x' ∈ {8, 12, 17}
  (r38.all fun x' => r38.all fun p =>
    (β p 2 != 31) || (β x' 1 != β 2 (β 2 p)) || (β (β (β 0 x') 0) 1 != 31) ||
    (x' == 8 || x' == 12 || x' == 17)) &&
  -- 11. Form 2a lr2 (in a) for (y₀, r) ∈ {(8, 4), (17, 8), (17, 17)}: x₁ ∈ {2, 3, 6, 7, 8, 12, 17}
  ([(8, 4), (17, 8), (17, 17)].all fun yr => r38.all fun x₁ => r38.all fun p =>
    (β p yr.1 != 31) || (β x₁ yr.2 != β 2 p) || (β (β (β 0 x₁) 0) yr.2 != 31) ||
    (x₁ == 2 || x₁ == 3 || x₁ == 6 || x₁ == 7 || x₁ == 8 || x₁ == 12 || x₁ == 17)) &&
  -- 12. Form 2a u-step for (y₀, r) ∈ {(8, 4), (17, 8), (17, 17)}: x' ∈ {2, 3, 6, 7, 8, 12, 17}
  ([(8, 4), (17, 8), (17, 17)].all fun yr => r38.all fun x' => r38.all fun p =>
    (β p yr.1 != 31) || (β x' yr.2 != β 2 (β 2 p)) || (β (β (β 0 x') 0) yr.2 != 31) ||
    (x' == 2 || x' == 3 || x' == 6 || x' == 7 || x' == 8 || x' == 12 || x' == 17))

theorem w30CertB_eq : w30CertB = true := by decide +kernel

/-- **Unconditional `S (S t w) v` obstruction for `fold w = 30`**:
for all closed pure-`S` `t, v, w` with `fold w = 30` (normalizing or not, hnf-less or not),
`¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v)`. -/
theorem no_S_St_w_v_w30 {t v w : Term} (ht : PureS t) (hv : PureS v) (hw : PureS w)
    (hw30 : fold w = 30) : ¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v) := by
  intro hfp
  have hcert := w30CertB_eq
  simp only [w30CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq, Bool.not_eq_true', Bool.or_eq_false_iff,
    beq_eq_false_iff_ne] at hcert
  have h_ft      := hcert.1.1.1.1.1.1.1.1.1.1.1
  have h_y0      := hcert.1.1.1.1.1.1.1.1.1.1.2
  have h_x0q     := hcert.1.1.1.1.1.1.1.1.1.2
  have h_p3b     := hcert.1.1.1.1.1.1.1.1.2
  have h_p3x     := hcert.1.1.1.1.1.1.1.2
  have h_f1_817  := hcert.1.1.1.1.1.1.2
  have h_f1_2    := hcert.1.1.1.1.1.2
  have h_f1_z    := hcert.1.1.1.1.2
  have h_f2a_2   := hcert.1.1.1.2
  have h_f2u_2   := hcert.1.1.2
  have h_f2a_817 := hcert.1.2
  have h_f2u_817 := hcert.2
  have ht31 : fold t = 31 := by
    have ef : fold t = β (β 0 (β (β 0 (fold t)) 30)) (fold v) := by
      have e := fold_conv ht (.app (.app .S (.app (.app .S ht) hw)) hv) hfp
      show fold t = β (β 0 (β (β 0 (fold t)) 30)) (fold v)
      rw [← hw30]; exact e
    exact (h_ft (fold t) (fold_lt ht) (fold v) (fold_lt hv)).resolve_left (fun hn => hn ef.symm)
  have y0_valid : ∀ {y₀ : Term}, PureS y₀ → fold y₀ = 2 ∨ fold y₀ = 8 ∨ fold y₀ = 17 →
      (∀ w, y₀ ≠ w ⬝ S) ∧ β 1 (fold y₀) = 12 := by
    intro y₀ hy₀ h3
    constructor
    · intro w ew; rw [ew] at h3
      have hw' : PureS w := by rw [ew] at hy₀; exact hy₀.app_inv.1
      have hnot0 : ∀ fw, fw < 38 → β fw 0 ≠ 2 ∧ β fw 0 ≠ 8 ∧ β fw 0 ≠ 17 := by decide
      obtain ⟨n2, n8, n17⟩ := hnot0 (fold w) (fold_lt hw')
      rcases h3 with h2 | h8 | h17
      · exact n2 h2
      · exact n8 h8
      · exact n17 h17
    · rcases h3 with h | h | h <;> rw [h] <;> rfl
  have y0_decompose : ∀ {y₀ : Term}, PureS y₀ →
      fold y₀ = 2 ∨ fold y₀ = 8 ∨ fold y₀ = 17 →
      (fold y₀ = 2 ∧ y₀ = S ⬝ (S ⬝ S)) ∨
      (∃ r, PureS r ∧ y₀ = S ⬝ r ∧
        ((fold y₀ = 8 ∧ fold r = 4) ∨ (fold y₀ = 17 ∧ (fold r = 8 ∨ fold r = 17)))) := by
    intro y₀ hy₀ h3
    rcases h3 with h2 | h8 | h17
    · exact .inl ⟨h2, shape2 hy₀ h2⟩
    · right
      exact ⟨S ⬝ (S ⬝ (S ⬝ S)), .app .S (.app .S (.app .S .S)), shape8 hy₀ h8, .inl ⟨h8, rfl⟩⟩
    · right
      obtain ⟨k, hk, ek⟩ := shape17_iterS hy₀ h17
      cases k with
      | zero => exact absurd hk (by decide)
      | succ k' =>
        have hr : PureS (BExp.iterS k' S) := by rw [ek] at hy₀; exact hy₀.app_inv.2
        have hfr : fold (BExp.iterS k' S) = 8 ∨ fold (BExp.iterS k' S) = 17 := by
          have hcert17 : ∀ v, v < 38 → β 0 v = 17 → v = 8 ∨ v = 17 := by decide
          have ef : β 0 (fold (BExp.iterS k' S)) = 17 := by rw [ek] at h17; exact h17
          exact hcert17 _ (fold_lt hr) ef
        exact ⟨BExp.iterS k' S, hr, ek, .inr ⟨h17, hfr⟩⟩
  have a_forms_aux : ∀ {a u' w' : Term}, PureS a → PureS u' → PureS w' →
      fold u' = 31 → fold w' = 30 → Steps a (S ⬝ u' ⬝ w') →
      (a = S ⬝ u' ⬝ w') ∨
      (∃ y₀, PureS y₀ ∧ (fold y₀ = 2 ∨ fold y₀ = 8 ∨ fold y₀ = 17) ∧
        a = (S ⬝ S ⬝ y₀) ⬝ u' ∧ w' = y₀ ⬝ u') ∨
      (∃ e₀ p y₀, PureS e₀ ∧ PureS p ∧ PureS y₀ ∧
        (fold y₀ = 2 ∨ fold y₀ = 8 ∨ fold y₀ = 17) ∧
        a = e₀ ⬝ y₀ ∧ Steps e₀ (S ⬝ (S ⬝ S) ⬝ p) ∧ u' = p ⬝ y₀) ∨
      (∃ x₁ z, PureS x₁ ∧ PureS z ∧
        (a = S ⬝ x₁ ⬝ S ⬝ (S ⬝ S) ∨ a = S ⬝ (S ⬝ x₁) ⬝ S ⬝ S) ∧
        Steps x₁ (S ⬝ S ⬝ z) ∧ u' = (z ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))) := by
    intro a u' w' ha hu' hw' hu'31 hw'30 hsa
    have ha31 : fold a = 31 := by
      have ef := (fold_wsteps hsa.weak ha).2
      have hf : fold (S ⬝ u' ⬝ w') = 31 := by
        show β (β 0 (fold u')) (fold w') = 31; rw [hu'31, hw'30]; rfl
      exact ef.symm.trans hf
    rcases Decidable.em (a = S ⬝ u' ⬝ w') with e | ne
    · exact .inl e
    · obtain ⟨y₀, ew', _, hTDa⟩ := lemma_TD ha (plus_of_steps_ne hsa ne)
      rcases hTDa with ⟨um, ea, hss⟩ | ⟨x₀, p, q, hsx₀, hnx₀, epq, hxq₀⟩
      · have hum : PureS um := by rw [ea] at ha; exact ha.app_inv.1
        have hy₀ : PureS y₀ := (steps_pure hum hss).app_inv.2
        have hy₀3 : fold y₀ = 2 ∨ fold y₀ = 8 ∨ fold y₀ = 17 := by
          have e : β (fold y₀) 31 = 30 := by rw [← hu'31]; rw [ew'] at hw'30; exact hw'30
          rcases h_y0 (fold y₀) (fold_lt hy₀) with hne' | (h2 | h8) | h17
          · exact absurd e hne'
          · exact .inl h2
          · exact .inr (.inl h8)
          · exact .inr (.inr h17)
        have eum := steps_SS_no_appS_eq hum (y0_valid hy₀ hy₀3).1 hss
        rw [eum] at ea
        exact .inr (.inl ⟨y₀, hy₀, hy₀3, ea, ew'⟩)
      · have hpx₀ := steps_pure ha hsx₀
        have hx₀ := hpx₀.app_inv.1.app_inv.1.app_inv.2
        have hp := hpx₀.app_inv.1.app_inv.2
        have hq := hpx₀.app_inv.2
        have hy₀ : PureS y₀ := (steps_pure (.app hx₀ hq) hxq₀).app_inv.2
        have hy₀3 : fold y₀ = 2 ∨ fold y₀ = 8 ∨ fold y₀ = 17 := by
          have e : β (fold y₀) 31 = 30 := by rw [← hu'31]; rw [ew'] at hw'30; exact hw'30
          rcases h_y0 (fold y₀) (fold_lt hy₀) with hne' | (h2 | h8) | h17
          · exact absurd e hne'
          · exact .inl h2
          · exact .inr (.inl h8)
          · exact .inr (.inr h17)
        have hx₀ne0 : fold x₀ ≠ 0 := fun h0 => hnx₀ ((fold_eq_zero hx₀).mp h0)
        have hx₀q12 : β (fold x₀) (fold q) = 12 := by
          have ef := (fold_wsteps hxq₀.weak (.app hx₀ hq)).2.symm
          exact ef.trans (y0_valid hy₀ hy₀3).2
        have hcases : fold x₀ = 1 ∨ fold q = 0 := by
          rcases h_x0q (fold x₀) (fold_lt hx₀) (fold q) (fold_lt hq) with (h1 | h2) | h3
          · exact absurd h1 hx₀ne0
          · exact absurd hx₀q12 h2
          · exact h3
        rcases hcases with hx₀1 | hq0
        · have ex₀ : x₀ = S ⬝ S := shape1 hx₀ hx₀1
          rw [ex₀] at hxq₀ hsx₀
          have eqy₀ : S ⬝ S ⬝ y₀ = S ⬝ S ⬝ q :=
            InfNF.steps_from_hnf (.inr (.inr ⟨S, q, rfl⟩)) hxq₀
          injection eqy₀ with _ eq_y₀
          rw [← eq_y₀] at hsx₀ epq
          rcases Decidable.em (a = S ⬝ (S ⬝ S) ⬝ p ⬝ y₀) with rfl | hne2
          · exact .inr (.inr (.inl ⟨S ⬝ (S ⬝ S) ⬝ p, p, y₀,
              .app (.app .S (.app .S .S)) hp, hp, hy₀, hy₀3, rfl, .refl _, epq⟩))
          · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx₀ hne2
            obtain ⟨e₀, l₀, ee₀⟩ := step_app s0
            rcases last_root hsx₀ ee₀ ha with ⟨_, eF, hsu₀⟩ | ⟨x₁, p₁, q₁, _, hsx₁, eF, hxq₁⟩
            · injection eF with eF1 eF2
              rw [← eF1] at hsu₀
              rw [← eF2] at ee₀
              have he₀ : PureS e₀ := by rw [ee₀] at ha; exact ha.app_inv.1
              exact .inr (.inr (.inl ⟨e₀, p, y₀, he₀, hp, hy₀, hy₀3, ee₀, hsu₀, epq⟩))
            · injection eF with eF1 eF2
              rcases y0_decompose hy₀ hy₀3 with ⟨hy2, ey2⟩ | ⟨r, hr, ey₀, hinfo⟩
              · -- `y₀ = 2 = S ⬝ (S ⬝ S)`: `x₁ ∈ {8, 12, 17}`
                rw [ey2] at eF2
                injection eF2 with ep₁ eq₁
                rw [← ep₁, ← eq₁] at hsx₁
                rw [← eq₁, ← eF1] at hxq₁
                have hx₁ := (steps_pure ha hsx₁).app_inv.1.app_inv.1.app_inv.2
                have hp2 : β (fold p) 2 = 31 := by rw [← hy2]; rw [epq] at hu'31; exact hu'31
                have hx₁1 : β (fold x₁) 1 = β 2 (fold p) :=
                  (fold_wsteps hxq₁.weak (.app hx₁ (.app .S .S))).2.symm
                have ha31' : β (β (β 0 (fold x₁)) 0) 1 = 31 := by
                  have ef := (fold_wsteps hsx₁.weak ha).2
                  rw [ha31] at ef; exact ef
                have hx₁_cases : fold x₁ = 8 ∨ fold x₁ = 12 ∨ fold x₁ = 17 := by
                  have hm := h_f2a_2 (fold x₁) (fold_lt hx₁) (fold p) (fold_lt hp)
                  rcases hm with ((h1 | h2) | h3) | ((h4 | h5) | h6)
                  · exact absurd hp2 h1
                  · exact absurd hx₁1 h2
                  · exact absurd ha31' h3
                  · exact .inl h4
                  · exact .inr (.inl h5)
                  · exact .inr (.inr h6)
                rcases hx₁_cases with hx₁8 | hx₁12 | hx₁17
                · exact (fold8_17_not_S_SS hx₁ (.inl hx₁8) hxq₁).elim
                · obtain ⟨z, hz, hx₁_ss⟩ := steps_of_shape12 hx₁ hx₁12
                  have hred : Steps (x₁ ⬝ (S ⬝ S)) (S ⬝ (S ⬝ S) ⬝ (z ⬝ (S ⬝ S))) :=
                    (Steps.left (S ⬝ S) hx₁_ss).trans (.step (.S S z (S ⬝ S)) (.refl _))
                  have eqp : S ⬝ (S ⬝ S) ⬝ p = S ⬝ (S ⬝ S) ⬝ (z ⬝ (S ⬝ S)) := by
                    rcases InfNF.steps_cmp hxq₁ hred with h1 | h1
                    · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                    · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                  injection eqp with _ epz
                  rw [epz, ey2] at epq
                  exact .inr (.inr (.inr ⟨x₁, z, hx₁, hz, steps_S_x_S_SS_cases ha hsx₁, hx₁_ss, epq⟩))
                · exact (fold8_17_not_S_SS hx₁ (.inr hx₁17) hxq₁).elim
              · -- `y₀ ∈ {8, 17}`, `r ∈ {4, 8, 17}`: `x₁ ∈ {2, 3, 6, 7, 8, 12, 17}` — ALL DEAD!
                exfalso
                rw [ey₀] at eF2
                injection eF2 with ep₁ eq₁
                rw [← ep₁, ← eq₁] at hsx₁
                rw [← eq₁, ← eF1] at hxq₁
                have hx₁ := (steps_pure ha hsx₁).app_inv.1.app_inv.1.app_inv.2
                have hpy₀ : β (fold p) (fold y₀) = 31 := by rw [epq] at hu'31; exact hu'31
                have hx₁r : β (fold x₁) (fold r) = β 2 (fold p) :=
                  (fold_wsteps hxq₁.weak (.app hx₁ hr)).2.symm
                have ha31' : β (β (β 0 (fold x₁)) 0) (fold r) = 31 := by
                  have ef := (fold_wsteps hsx₁.weak ha).2
                  rw [ha31] at ef; exact ef
                have hmem_yr : (fold y₀, fold r) ∈ [(8, 4), (17, 8), (17, 17)] := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
                  rcases hinfo with ⟨h8, hr4⟩ | ⟨h17, hr8 | hr17⟩
                  · exact .inl ⟨h8, hr4⟩
                  · exact .inr (.inl ⟨h17, hr8⟩)
                  · exact .inr (.inr ⟨h17, hr17⟩)
                have hr4817 : fold r = 4 ∨ fold r = 8 ∨ fold r = 17 := by
                  rcases hinfo with ⟨_, hr4⟩ | ⟨_, hr8 | hr17⟩
                  · exact .inl hr4
                  · exact .inr (.inl hr8)
                  · exact .inr (.inr hr17)
                have hx₁_cases : fold x₁ = 2 ∨ (fold x₁ = 3 ∨ fold x₁ = 6 ∨ fold x₁ = 12) ∨
                    fold x₁ = 7 ∨ (fold x₁ = 8 ∨ fold x₁ = 17) := by
                  have hm := h_f2a_817 (fold y₀, fold r) hmem_yr
                    (fold x₁) (fold_lt hx₁) (fold p) (fold_lt hp)
                  rcases hm with ((h1 | h2) | h3) | ((((((h2' | h3') | h6') | h7') | h8') | h12') | h17')
                  · exact absurd hpy₀ h1
                  · exact absurd hx₁r h2
                  · exact absurd ha31' h3
                  · exact .inl h2'
                  · exact .inr (.inl (.inl h3'))
                  · exact .inr (.inl (.inr (.inl h6')))
                  · exact .inr (.inr (.inl h7'))
                  · exact .inr (.inr (.inr (.inl h8')))
                  · exact .inr (.inl (.inr (.inr h12')))
                  · exact .inr (.inr (.inr (.inr h17')))
                rcases hx₁_cases with hx₁2 | hx₁_ss | hx₁7 | hx₁817
                · rw [shape2 hx₁ hx₁2] at hxq₁
                  have eq := InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ S, r, rfl⟩)) hxq₁
                  injection eq with _ epr
                  rw [epr] at hpy₀
                  rcases hinfo with ⟨h8, hr4⟩ | ⟨h17, hr8 | hr17⟩
                  · rw [h8, hr4] at hpy₀; exact absurd hpy₀ (by decide)
                  · rw [h17, hr8] at hpy₀; exact absurd hpy₀ (by decide)
                  · rw [h17, hr17] at hpy₀; exact absurd hpy₀ (by decide)
                · obtain ⟨z, _, hx₁_ss⟩ := steps_of_shape3_6_12 hx₁ hx₁_ss
                  have hred : Steps (x₁ ⬝ r) (S ⬝ r ⬝ (z ⬝ r)) :=
                    (Steps.left r hx₁_ss).trans (.step (.S S z r) (.refl _))
                  have eq_hnf : S ⬝ (S ⬝ S) ⬝ p = S ⬝ r ⬝ (z ⬝ r) := by
                    rcases InfNF.steps_cmp hxq₁ hred with h1 | h1
                    · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                    · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                  injection eq_hnf with eq1 _
                  injection eq1 with _ eSSr
                  rw [← eSSr] at hr4817
                  rcases hr4817 with h' | h' | h' <;> exact absurd h' (by decide)
                · rw [A6Close2.shape7 hx₁ hx₁7] at hxq₁
                  have hred : Steps (S ⬝ (S ⬝ S) ⬝ S ⬝ r) (S ⬝ (S ⬝ r) ⬝ (r ⬝ (S ⬝ r))) :=
                    .step (.S (S ⬝ S) S r) (.step (.S S r (S ⬝ r)) (.refl _))
                  have eq_hnf : S ⬝ (S ⬝ S) ⬝ p = S ⬝ (S ⬝ r) ⬝ (r ⬝ (S ⬝ r)) := by
                    rcases InfNF.steps_cmp hxq₁ hred with h1 | h1
                    · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                    · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                  injection eq_hnf with eq1 _; injection eq1 with _ eq2; injection eq2 with _ erS
                  rw [← erS] at hr4817
                  rcases hr4817 with h' | h' | h' <;> exact absurd h' (by decide)
                · exact fold8_17_not_S_SS hx₁ hx₁817 hxq₁
        · exfalso
          have eq0 : q = S := (fold_eq_zero hq).mp hq0
          rw [eq0] at hxq₀
          have heq := steps_SS_no_appS_eq (.app hx₀ .S) (y0_valid hy₀ hy₀3).1 hxq₀
          injection heq with _ e2
          rw [← e2] at hy₀3
          rcases hy₀3 with h | h | h <;> exact absurd h (by decide)
  have sz_a_of_steps : ∀ {a u' w' : Term}, PureS a → PureS u' → PureS w' →
      fold u' = 31 → fold w' = 30 → Steps a (S ⬝ u' ⬝ w') → sz u' + 1 ≤ sz a := by
    intro a u' w' ha hu' hw' hu'31 hw'30 hsa
    rcases a_forms_aux ha hu' hw' hu'31 hw'30 hsa with rfl | ⟨y₀, _, _, rfl, _⟩ |
        ⟨e₀, p, y₀, he₀, _, _, _, rfl, hse₀, rfl⟩ | ⟨x₁, z, hx₁, _, ea, hx₁_ss, rfl⟩
    · have := sz_pos w'; show sz u' + 1 ≤ (1 + sz u') + sz w'; omega
    · have := sz_pos y₀; show sz u' + 1 ≤ ((1 + 1) + sz y₀) + sz u'; omega
    · have hsz_e₀ := lemma_S_SS_sz he₀ hse₀
      show (sz p + sz y₀) + 1 ≤ sz e₀ + sz y₀; omega
    · have hsz_x₁ := lemma_SS_sz hx₁ hx₁_ss
      rcases ea with rfl | rfl
      · show ((sz z + (1 + 1)) + (1 + (1 + 1))) + 1 ≤ ((1 + sz x₁) + 1) + (1 + 1); omega
      · show ((sz z + (1 + 1)) + (1 + (1 + 1))) + 1 ≤ ((1 + (1 + sz x₁)) + 1) + 1; omega
  suffices aux : ∀ (n : Nat) (u : Term), sz u ≤ n → PureS u → Convertible u t → False from
    aux (sz t) t (Nat.le_refl _) ht (.refl t)
  intro n
  induction n with
  | zero => intro u hsz _ _; have := sz_pos u; exfalso; omega
  | succ n ih =>
    intro u hsz hu hcu
    have hlt_ih : ∀ {z : Term}, PureS z → Convertible z t → sz z < sz u → False :=
      fun {z} hz hcz hlt => ih z (by omega) hz hcz
    have hu31 : fold u = 31 := (fold_conv hu ht hcu).trans ht31
    have h2 : Convertible u (S ⬝ (S ⬝ t ⬝ w) ⬝ v) := hcu.trans hfp
    obtain ⟨a, b, hs, hca, _⟩ := hnf2_conv hu (.app (.app .S ht) hw) hv h2
    have ha := (steps_pure hu hs).app_inv.1.app_inv.2
    obtain ⟨u', w', hsa, hcu', hcw'⟩ := hnf2_conv ha ht hw hca
    have hpa := steps_pure ha hsa
    have hu' := hpa.app_inv.1.app_inv.2
    have hw' := hpa.app_inv.2
    have hu'31 : fold u' = 31 := (fold_conv hu' ht hcu').trans ht31
    have hw'30 : fold w' = 30 := (fold_conv hw' hw hcw').trans hw30
    have hu'neS : u' ≠ S := by intro e; rw [e] at hu'31; exact absurd hu'31 (by decide)
    have hw'neS : w' ≠ S := by intro e; rw [e] at hw'30; exact absurd hw'30 (by decide)
    have h_a_forms := a_forms_aux ha hu' hw' hu'31 hw'30 hsa
    have hsz_a := sz_a_of_steps ha hu' hw' hu'31 hw'30 hsa
    rcases Decidable.em (u = S ⬝ a ⬝ b) with eu | neu
    · exact hlt_ih hu' hcu' (by
        rw [eu]; have : sz (S ⬝ a ⬝ b) = (1 + sz a) + sz b := rfl; have := sz_pos b; omega)
    · obtain ⟨y, _, _, hTD⟩ := lemma_TD hu (plus_of_steps_ne hs neu)
      rcases hTD with ⟨um, eum, _⟩ | ⟨x, p, q, hsx, hnx, epq, hxq⟩
      · exact hlt_ih hu' hcu' (by
          rw [eum]; have : sz (um ⬝ a) = sz um + sz a := rfl; have := sz_pos um; omega)
      · rcases h_a_forms with ea0 | ⟨y₀, hy₀, hy₀3, ea1, _⟩ |
            ⟨e₀, p₀, y₀, he₀, hp₀, hy₀, hy₀3, ea2, hse₀, eu'2⟩ | ⟨x₁, z, hx₁, _, ea3, hx₁_ss, eu'3⟩
        · -- Form 0: `a = S ⬝ u' ⬝ w'`
          rw [ea0] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rw [← eq] at hxq
          have hx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
          have hy := (steps_pure (.app hx hw') hxq).app_inv.2
          have ex : x = S ⬝ S := xq_SS_is_1 hx hw' hy hnx hw'neS hxq
          rw [ex] at hsx
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ (S ⬝ u') ⬝ w') with eu2 | neu2
          · exact hlt_ih hu' hcu' (by
              rw [eu2]; have := sz_pos w'
              show sz u' < ((1 + (1 + 1)) + (1 + sz u')) + sz w'; omega)
          · obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
            rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', eF, ew'b⟩ | ⟨b', _, eSu'⟩
            · rw [eF] at hsF
              rcases Decidable.em (u = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' ⬝ (S ⬝ u')) with euF | neuF
              · exact hlt_ih hu' hcu' (by
                  rw [euF]; have := sz_pos b'
                  show sz u' < ((1 + (1 + (1 + 1))) + sz b') + (1 + sz u'); omega)
              · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsF neuF
                obtain ⟨e₁, l₁, eu₁⟩ := step_app s0
                rcases last_root hsF eu₁ hu with ⟨_, eF', _⟩ | ⟨x', p', q', _, hsx', eF', hxq'⟩
                · injection eF' with _ eF2
                  rw [← eF2] at eu₁
                  exact hlt_ih hu' hcu' (by
                    rw [eu₁]; have := sz_pos e₁; show sz u' < sz e₁ + (1 + sz u'); omega)
                · injection eF' with eF1 eF2
                  injection eF2 with ep' eq'
                  rw [← ep', ← eq'] at hsx'
                  rw [← eq', ← eF1] at hxq'
                  have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                  have hb' := (steps_pure (.app hx' hu') hxq').app_inv.2
                  have hb'3 : fold b' = 2 ∨ fold b' = 8 ∨ fold b' = 17 := by
                    have e : β (fold b') 27 = 30 := by
                      have ef : fold (b' ⬝ (S ⬝ u')) = 30 := ew'b ▸ hw'30
                      have ef' : β (fold b') (β 0 (fold u')) = 30 := ef
                      rw [hu'31] at ef'; exact ef'
                    rcases h_p3b (fold b') (fold_lt hb') with hne' | (h2 | h8) | h17
                    · exact absurd e hne'
                    · exact .inl h2
                    · exact .inr (.inl h8)
                    · exact .inr (.inr h17)
                  have h4b' : β 4 (fold b') = 22 := by
                    rcases hb'3 with h | h | h <;> rw [h] <;> rfl
                  have hx'22 : β (fold x') 31 = 22 := by
                    have ef := (fold_wsteps hxq'.weak (.app hx' hu')).2.symm
                    rw [← hu'31]; exact ef.trans h4b'
                  have hx'4 : fold x' = 4 :=
                    (h_p3x (fold x') (fold_lt hx')).resolve_left (fun hn => hn hx'22)
                  rw [shape4 hx' hx'4] at hxq'
                  have eq := InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ (S ⬝ S), u', rfl⟩)) hxq'
                  injection eq with _ eu'b'
                  rw [eu'b', hu'31] at hb'3
                  rcases hb'3 with h2 | h8 | h17
                  · exact absurd h2 (by decide)
                  · exact absurd h8 (by decide)
                  · exact absurd h17 (by decide)
            · injection eSu' with _ eu'SS
              rw [eu'SS] at hu'31
              exact absurd hu'31 (by decide)
        · -- Form 1: `a = (S ⬝ S ⬝ y₀) ⬝ u'`
          rw [ea1] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rw [← eq] at hxq
          have hx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
          have hy := (steps_pure (.app hx hu') hxq).app_inv.2
          have ex : x = S ⬝ S := xq_SS_is_1 hx hu' hy hnx hu'neS hxq
          rw [ex] at hsx
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ y₀) ⬝ u') with eu2 | neu2
          · exact hlt_ih hu' hcu' (by
              rw [eu2]; have := sz_pos y₀
              show sz u' < ((1 + (1 + 1)) + ((1 + 1) + sz y₀)) + sz u'; omega)
          · obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
            rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', eF, eu'b⟩ | ⟨b', _, eSSy₀⟩
            · rw [eF] at hsF
              rcases Decidable.em (u = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' ⬝ (S ⬝ S ⬝ y₀)) with euF | neuF
              · exact hlt_ih hu' hcu' (by
                  rw [euF, eu'b]
                  show sz b' + ((1 + 1) + sz y₀) <
                    ((1 + (1 + (1 + 1))) + sz b') + ((1 + 1) + sz y₀); omega)
              · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsF neuF
                obtain ⟨e₁, l₁, eu₁⟩ := step_app s0
                rcases last_root hsF eu₁ hu with ⟨_, eF', hsu₁⟩ | ⟨x', p', q', _, hsx', eF', hxq'⟩
                · injection eF' with eF1 eF2
                  rw [← eF1] at hsu₁
                  rw [← eF2] at eu₁
                  have he₁ : PureS e₁ := by rw [eu₁] at hu; exact hu.app_inv.1
                  rcases Decidable.em (e₁ = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b') with e1 | ne1
                  · exact hlt_ih hu' hcu' (by
                      rw [eu'b, eu₁, e1]
                      show sz b' + ((1 + 1) + sz y₀) <
                        ((1 + (1 + (1 + 1))) + sz b') + ((1 + 1) + sz y₀); omega)
                  · obtain ⟨y', eb', _, hTD2⟩ := lemma_TD he₁ (plus_of_steps_ne hsu₁ ne1)
                    rcases hTD2 with ⟨um', eum', hss⟩ | ⟨x'', p'', q'', hsx'', hnx'', epq'', hxq''⟩
                    · have hum' : PureS um' := by rw [eum'] at he₁; exact he₁.app_inv.1
                      have hsz_um' := lemma_SS_sz hum' hss
                      exact hlt_ih hu' hcu' (by
                        rw [eu'b, eb', eu₁, eum']
                        show (sz y' + (1 + (1 + 1))) + ((1 + 1) + sz y₀) <
                          (sz um' + (1 + (1 + 1))) + ((1 + 1) + sz y₀); omega)
                    · injection epq'' with ep'' eq''
                      rw [← ep'', ← eq''] at hsx''
                      rw [← eq''] at hxq''
                      have hx'' := (steps_pure he₁ hsx'').app_inv.1.app_inv.1.app_inv.2
                      have hy' := (steps_pure (.app hx'' (.app .S .S)) hxq'').app_inv.2
                      have ex'' : x'' = S ⬝ S :=
                        xq_SS_is_1 hx'' (.app .S .S) hy' hnx'' (by intro h; cases h) hxq''
                      rw [ex''] at hxq''
                      have ey' : S ⬝ S ⬝ y' = S ⬝ S ⬝ (S ⬝ S) :=
                        InfNF.steps_from_hnf (.inr (.inr ⟨S, S ⬝ S, rfl⟩)) hxq''
                      injection ey' with _ ey''
                      rw [ey''] at eb'
                      rw [eu'b, eb'] at hu'31
                      have ef : β 12 12 = 31 := by
                        have ef' : β (fold ((S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (β 1 (fold y₀)) = 31 := hu'31
                        rw [(y0_valid hy₀ hy₀3).2] at ef'; exact ef'
                      exact absurd ef (by decide)
                · injection eF' with eF1 eF2
                  injection eF2 with ep' eq'
                  rw [← ep', ← eq'] at hsx'
                  rw [← eq', ← eF1] at hxq'
                  have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                  have hb' := (steps_pure (.app hx' hy₀) hxq').app_inv.2
                  have hb'12 : β (fold b') 12 = 31 := by
                    have ef : β (fold b') (β 1 (fold y₀)) = 31 := by rw [eu'b] at hu'31; exact hu'31
                    rw [(y0_valid hy₀ hy₀3).2] at ef; exact ef
                  have hx'y₀ : β (fold x') (fold y₀) = β 4 (fold b') :=
                    (fold_wsteps hxq'.weak (.app hx' hy₀)).2.symm
                  have hu31' : β (β (β 0 (fold x')) 1) (fold y₀) = 31 := by
                    have ef := (fold_wsteps hsx'.weak hu).2
                    rw [hu31] at ef; exact ef
                  rcases hy₀3 with hy2 | hy817
                  · -- `y₀ = 2`: `x' ∈ {3, 4, 6, 12}`
                    have hx'_cases : fold x' = 4 ∨ (fold x' = 3 ∨ fold x' = 6 ∨ fold x' = 12) := by
                      have hm := h_f1_2 (fold x') (fold_lt hx') (fold b') (fold_lt hb')
                      rcases hm with ((h1 | h2) | h3) | (((h3' | h4') | h6') | h12')
                      · exact absurd hb'12 h1
                      · exact absurd (hy2 ▸ hx'y₀) h2
                      · exact absurd (hy2 ▸ hu31') h3
                      · exact .inr (.inl h3')
                      · exact .inl h4'
                      · exact .inr (.inr (.inl h6'))
                      · exact .inr (.inr (.inr h12'))
                    rcases hx'_cases with hx'4 | hx'3612
                    · rw [shape4 hx' hx'4] at hxq'
                      have eq := InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ (S ⬝ S), y₀, rfl⟩)) hxq'
                      injection eq with _ ey₀b'
                      rw [ey₀b', hy2] at hb'12
                      exact absurd hb'12 (by decide)
                    · -- `x' ∈ {3, 6, 12}`: `Steps x' (S ⬝ S ⬝ z)` gives `b' = z ⬝ (S ⬝ (S ⬝ S))`
                      have ey2 : y₀ = S ⬝ (S ⬝ S) := shape2 hy₀ hy2
                      obtain ⟨z, hz, hx'_ss⟩ := steps_of_shape3_6_12 hx' hx'3612
                      have hx'neS : x' ≠ S := by
                        intro e; rw [e] at hx'3612
                        rcases hx'3612 with h | h | h <;> exact absurd h (by decide)
                      have hsz_x' : sz x' = sz z + 2 := lemma_SS_sz hx' hx'_ss
                      have hsz_u : sz x' + 5 ≤ sz u := steps_S_x_SS_SSS_sz hu hx'neS (ey2 ▸ hsx')
                      have hred : Steps (x' ⬝ y₀) (S ⬝ y₀ ⬝ (z ⬝ y₀)) :=
                        (Steps.left y₀ hx'_ss).trans (.step (.S S z y₀) (.refl _))
                      have eqb' : S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' = S ⬝ (S ⬝ (S ⬝ S)) ⬝ (z ⬝ (S ⬝ (S ⬝ S))) := by
                        rw [ey2] at hred hxq'
                        rcases InfNF.steps_cmp hxq' hred with h1 | h1
                        · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                        · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                      injection eqb' with _ eb'z
                      have hfz_cond1 : β 1 (fold z) = 3 ∨ β 1 (fold z) = 6 ∨ β 1 (fold z) = 12 := by
                        have ef : fold x' = β 1 (fold z) := (fold_wsteps hx'_ss.weak hx').2.symm
                        rw [← ef]; exact hx'3612
                      have hfz_cond2 : β (β (fold z) 2) 12 = 31 := by
                        have efb' : fold b' = β (fold z) 2 := by rw [eb'z]; rfl
                        rw [← efb']; exact hb'12
                      have hfz_cases : fold z = 2 ∨ fold z = 4 ∨ fold z = 7 ∨ fold z = 8 ∨ fold z = 17 ∨
                          (fold z = 3 ∨ fold z = 6 ∨ fold z = 12) := by
                        have hm := h_f1_z (fold z) (fold_lt hz)
                        rcases hm with (h1 | h2) | (((((((h2' | h3') | h4') | h6') | h7') | h8') | h12') | h17')
                        · rcases hfz_cond1 with h | h | h
                          · exact absurd h h1.1.1
                          · exact absurd h h1.1.2
                          · exact absurd h h1.2
                        · exact absurd hfz_cond2 h2
                        · exact .inl h2'
                        · exact .inr (.inr (.inr (.inr (.inr (.inl h3')))))
                        · exact .inr (.inl h4')
                        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h6'))))))
                        · exact .inr (.inr (.inl h7'))
                        · exact .inr (.inr (.inr (.inl h8')))
                        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h12'))))))
                        · exact .inr (.inr (.inr (.inr (.inl h17'))))
                      have hcu'2 : Convertible u' (S ⬝ (S ⬝ t ⬝ w) ⬝ v) := hcu'.trans hfp
                      obtain ⟨a₁, b₁, hsu', hca₁, _⟩ := hnf2_conv hu' (.app (.app .S ht) hw) hv hcu'2
                      have ha₁ := (steps_pure hu' hsu').app_inv.1.app_inv.2
                      have ha₁31 : fold a₁ = 31 := by
                        have ef := fold_conv ha₁ (.app (.app .S ht) hw) hca₁
                        have hf : fold (S ⬝ t ⬝ w) = 31 := by
                          show β (β 0 (fold t)) (fold w) = 31; rw [ht31, hw30]; rfl
                        exact ef.trans hf
                      rw [eu'b, eb'z, ey2] at hsu'
                      rcases hfz_cases with fz2 | fz4 | fz7 | fz8 | fz17 | fz_ss
                      · -- `fz = 2`: `z = S ⬝ (S ⬝ S)` → `fold a₁ = 21 ≠ 31`
                        rw [shape2 hz fz2] at hsu'
                        have hrun := iterS_run 2 S (S ⬝ (S ⬝ S)) (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))
                        have eq_hnf : S ⬝ a₁ ⬝ b₁ =
                            S ⬝ (fibT 2 (S ⬝ (S ⬝ S), S ⬝ S ⬝ (S ⬝ (S ⬝ S)))).1 ⬝
                              (fibT 2 (S ⬝ (S ⬝ S), S ⬝ S ⬝ (S ⬝ (S ⬝ S)))).2 := by
                          rcases InfNF.steps_cmp hsu' hrun with h1 | h1
                          · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                          · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                        injection eq_hnf with eq1 _; injection eq1 with _ ea₁
                        rw [ea₁] at ha₁31; exact absurd ha₁31 (by decide)
                      · -- `fz = 4`: `z = BExp.iterS 3 S` → `a₁ →* S u₂ w₂` with `fold u₂ = 21 ≠ 31`
                        rw [shape4 hz fz4] at hsu'
                        have hrun := iterS_run 3 S (S ⬝ (S ⬝ S)) (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))
                        have eq_hnf : S ⬝ a₁ ⬝ b₁ =
                            S ⬝ (fibT 3 (S ⬝ (S ⬝ S), S ⬝ S ⬝ (S ⬝ (S ⬝ S)))).1 ⬝
                              (fibT 3 (S ⬝ (S ⬝ S), S ⬝ S ⬝ (S ⬝ (S ⬝ S)))).2 := by
                          rcases InfNF.steps_cmp hsu' hrun with h1 | h1
                          · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                          · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                        injection eq_hnf with eq1 _; injection eq1 with _ ea₁
                        obtain ⟨u₂, w₂, hsa₁, hcu₂, _⟩ := hnf2_conv ha₁ ht hw hca₁
                        have hu₂31 : fold u₂ = 31 :=
                          (fold_conv (steps_pure ha₁ hsa₁).app_inv.1.app_inv.2 ht hcu₂).trans ht31
                        rw [ea₁] at hsa₁
                        have hstep2 : Steps (fibT 3 (S ⬝ (S ⬝ S), S ⬝ S ⬝ (S ⬝ (S ⬝ S)))).1
                            (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) ⬝
                              ((S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) :=
                          .step (.S S (S ⬝ (S ⬝ S)) (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) (.refl _)
                        have eq2 : S ⬝ u₂ ⬝ w₂ =
                            S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) ⬝
                              ((S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) := by
                          rcases InfNF.steps_cmp hsa₁ hstep2 with h1 | h1
                          · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                          · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                        injection eq2 with eq21 _; injection eq21 with _ eu₂
                        rw [eu₂] at hu₂31; exact absurd hu₂31 (by decide)
                      · -- `fz = 7`: `z = S ⬝ (S ⬝ S) ⬝ S` → `fold a₁ = 36 ≠ 31`
                        rw [A6Close2.shape7 hz fz7] at hsu'
                        let y := S ⬝ (S ⬝ S)
                        let ssy := S ⬝ S ⬝ y
                        let a0 := y ⬝ (S ⬝ y) ⬝ ssy
                        let b0 := ssy ⬝ a0
                        have hstep' : Steps (((S ⬝ (S ⬝ S) ⬝ S) ⬝ y) ⬝ ssy)
                            (S ⬝ (a0 ⬝ b0) ⬝ (b0 ⬝ (a0 ⬝ b0))) :=
                          Steps.step (.left ssy (.S (S ⬝ S) S y))
                            (Steps.step (.left ssy (.S S y (S ⬝ y)))
                              (Steps.step (.S (S ⬝ y) (y ⬝ (S ⬝ y)) ssy)
                                (Steps.step (.S y ssy a0)
                                  (Steps.step (.S (S ⬝ S) a0 b0)
                                    (Steps.step (.S S b0 (a0 ⬝ b0)) (.refl _))))))
                        have eq_hnf : S ⬝ a₁ ⬝ b₁ = S ⬝ (a0 ⬝ b0) ⬝ (b0 ⬝ (a0 ⬝ b0)) := by
                          rcases InfNF.steps_cmp hsu' hstep' with h1 | h1
                          · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                          · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                        injection eq_hnf with eq1 _; injection eq1 with _ ea₁
                        rw [ea₁] at ha₁31; exact absurd ha₁31 (by decide)
                      · -- `fz = 8`: `z = BExp.iterS 4 S` → `a₁ →* S u₂ w₂` with `fold w₂ = 36 ≠ 30`
                        rw [shape8 hz fz8] at hsu'
                        have hrun := iterS_run 4 S (S ⬝ (S ⬝ S)) (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))
                        have eq_hnf : S ⬝ a₁ ⬝ b₁ =
                            S ⬝ (fibT 4 (S ⬝ (S ⬝ S), S ⬝ S ⬝ (S ⬝ (S ⬝ S)))).1 ⬝
                              (fibT 4 (S ⬝ (S ⬝ S), S ⬝ S ⬝ (S ⬝ (S ⬝ S)))).2 := by
                          rcases InfNF.steps_cmp hsu' hrun with h1 | h1
                          · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                          · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                        injection eq_hnf with eq1 _; injection eq1 with _ ea₁
                        obtain ⟨u₂, w₂, hsa₁, _, hcw₂⟩ := hnf2_conv ha₁ ht hw hca₁
                        have hw₂30 : fold w₂ = 30 :=
                          (fold_conv (steps_pure ha₁ hsa₁).app_inv.2 hw hcw₂).trans hw30
                        rw [ea₁] at hsa₁
                        let y := S ⬝ (S ⬝ S)
                        let ssy := S ⬝ S ⬝ y
                        let f3 := ssy ⬝ (y ⬝ ssy)
                        have hstep2 : Steps (fibT 4 (y, ssy)).1 (S ⬝ (ssy ⬝ f3) ⬝ (f3 ⬝ (ssy ⬝ f3))) :=
                          Steps.step (.S (S ⬝ S) ssy f3)
                            (Steps.step (.S S f3 (ssy ⬝ f3)) (.refl _))
                        have eq2 : S ⬝ u₂ ⬝ w₂ = S ⬝ (ssy ⬝ f3) ⬝ (f3 ⬝ (ssy ⬝ f3)) := by
                          rcases InfNF.steps_cmp hsa₁ hstep2 with h1 | h1
                          · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                          · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                        injection eq2 with _ ew₂
                        rw [ew₂] at hw₂30; exact absurd hw₂30 (by decide)
                      · -- `fz = 17`: `z = BExp.iterS k S` with `k ≥ 5` → `fold a₁ = 36 ≠ 31`
                        obtain ⟨k, hk, ek⟩ := shape17_iterS hz fz17
                        rw [ek] at hsu'
                        have hrun := iterS_run k S (S ⬝ (S ⬝ S)) (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))
                        have eq_hnf : S ⬝ a₁ ⬝ b₁ =
                            S ⬝ (fibT k (S ⬝ (S ⬝ S), S ⬝ S ⬝ (S ⬝ (S ⬝ S)))).1 ⬝
                              (fibT k (S ⬝ (S ⬝ S), S ⬝ S ⬝ (S ⬝ (S ⬝ S)))).2 := by
                          rcases InfNF.steps_cmp hsu' hrun with h1 | h1
                          · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                          · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                        injection eq_hnf with eq1 _; injection eq1 with _ ea₁
                        have hk_eq : k = (k - 5) + 5 := (Nat.sub_add_cancel hk).symm
                        rw [hk_eq] at ea₁
                        rw [ea₁, fibT_add5_y0_fold36 (k - 5)] at ha₁31
                        exact absurd ha₁31 (by decide)
                      · -- `fz ∈ {3, 6, 12}`: `Steps z (S ⬝ S ⬝ z')` → `sz u₂ = sz z + 6 < sz z + 7 ≤ sz u`!
                        obtain ⟨z', hz', hz_ss⟩ := steps_of_shape3_6_12 hz fz_ss
                        have hsz_z : sz z = sz z' + 2 := lemma_SS_sz hz hz_ss
                        let y := S ⬝ (S ⬝ S)
                        let ssy := S ⬝ S ⬝ y
                        let u2_cand := z' ⬝ y ⬝ ssy
                        have hstep : Steps (z ⬝ y ⬝ ssy)
                            (S ⬝ (ssy ⬝ u2_cand) ⬝ (u2_cand ⬝ (ssy ⬝ u2_cand))) :=
                          (Steps.left ssy ((Steps.left y hz_ss).trans (Steps.step (.S S z' y) (.refl _)))).trans
                            ((Steps.step (.S y (z' ⬝ y) ssy) (.refl _)).trans
                              (Steps.step (.S (S ⬝ S) ssy u2_cand)
                                (Steps.step (.S S u2_cand (ssy ⬝ u2_cand)) (.refl _))))
                        have eq_hnf : S ⬝ a₁ ⬝ b₁ = S ⬝ (ssy ⬝ u2_cand) ⬝ (u2_cand ⬝ (ssy ⬝ u2_cand)) := by
                          rcases InfNF.steps_cmp hsu' hstep with h1 | h1
                          · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                          · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                        injection eq_hnf with eq1 _; injection eq1 with _ ea₁
                        obtain ⟨u₂, w₂, hsa₁, hcu₂, _⟩ := hnf2_conv ha₁ ht hw hca₁
                        have hu₂ := (steps_pure ha₁ hsa₁).app_inv.1.app_inv.2
                        rw [ea₁] at hsa₁
                        have hstep2 : Steps (ssy ⬝ u2_cand) (S ⬝ u2_cand ⬝ (y ⬝ u2_cand)) :=
                          Steps.step (.S S y u2_cand) (.refl _)
                        have eq2 : S ⬝ u₂ ⬝ w₂ = S ⬝ u2_cand ⬝ (y ⬝ u2_cand) := by
                          rcases InfNF.steps_cmp hsa₁ hstep2 with h1 | h1
                          · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                          · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                        injection eq2 with eq21 _; injection eq21 with _ eu₂
                        exact hlt_ih hu₂ hcu₂ (by
                          rw [eu₂]
                          have : sz u2_cand = (sz z' + (1 + (1 + 1))) + ((1 + 1) + (1 + (1 + 1))) := rfl
                          omega)
                  · -- `y₀ ∈ {8, 17}`: `x' = 4` only!
                    have hmem_y₀ : fold y₀ ∈ [8, 17] := by
                      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hy817
                    have hx'4 : fold x' = 4 := by
                      have hm := h_f1_817 (fold y₀) hmem_y₀ (fold x') (fold_lt hx') (fold b') (fold_lt hb')
                      rcases hm with ((h1 | h2) | h3) | h4
                      · exact absurd hb'12 h1
                      · exact absurd hx'y₀ h2
                      · exact absurd hu31' h3
                      · exact h4
                    rw [shape4 hx' hx'4] at hxq'
                    have eq := InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ (S ⬝ S), y₀, rfl⟩)) hxq'
                    injection eq with _ ey₀b'
                    rw [ey₀b'] at hb'12
                    rcases hy817 with h | h <;> rw [h] at hb'12 <;> exact absurd hb'12 (by decide)
            · injection eSSy₀ with _ ey₀SS
              exact (y0_valid hy₀ hy₀3).1 S ey₀SS
        · -- Form 2a: `a = e₀ ⬝ y₀`, `Steps e₀ (S ⬝ (S ⬝ S) ⬝ p₀)`, `u' = p₀ ⬝ y₀`
          rw [ea2] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rw [← eq] at hxq
          have hx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
          have hy := (steps_pure (.app hx hy₀) hxq).app_inv.2
          have hy₀neS : y₀ ≠ S := by
            intro e; rw [e] at hy₀3
            rcases hy₀3 with h2 | h8 | h17
            · exact absurd h2 (by decide)
            · exact absurd h8 (by decide)
            · exact absurd h17 (by decide)
          have ex : x = S ⬝ S := xq_SS_is_1 hx hy₀ hy hnx hy₀neS hxq
          rw [ex] at hsx
          have hsz_e₀ : sz p₀ + 2 ≤ sz e₀ := lemma_S_SS_sz he₀ hse₀
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ e₀ ⬝ y₀) with eu2 | neu2
          · exact hlt_ih hu' hcu' (by
              rw [eu2, eu'2]; show sz p₀ + sz y₀ < ((1 + (1 + 1)) + sz e₀) + sz y₀; omega)
          · obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
            rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', _, ey₀b⟩ | ⟨b', eF, ee₀b⟩
            · rcases y0_decompose hy₀ hy₀3 with ⟨_, ey2⟩ | ⟨r, hr, ey₀, hinfo⟩
              · rw [ey2] at ey₀b; injection ey₀b with _ er_e₀
                rw [← er_e₀] at hse₀
                have eq := InfNF.steps_from_hnf (.inr (.inl ⟨S, rfl⟩)) hse₀; cases eq
              · rw [ey₀] at ey₀b; injection ey₀b with _ er_e₀
                rw [← er_e₀] at hse₀
                have hr4817 : fold r = 4 ∨ fold r = 8 ∨ fold r = 17 := by
                  rcases hinfo with ⟨_, hr4⟩ | ⟨_, hr8 | hr17⟩
                  · exact .inl hr4
                  · exact .inr (.inl hr8)
                  · exact .inr (.inr hr17)
                exact fold4_8_17_not_S_SS_self hr hr4817 hse₀
            · rw [eF] at hsF
              rcases lemma_S_SS_forms he₀ hse₀ with he₀0 | ⟨um₁, y₁, _, _, he₀1, _, ep₀1, hsz_um₁⟩ |
                  ⟨x₁, y₁, _, _, he₀2, _, _, ep₀2, hsz_x₁⟩
              · rw [he₀0] at ee₀b
                injection ee₀b with _ ep₀SS
                rw [eu'2, ep₀SS] at hu'31
                have ef : β 1 (fold y₀) = 31 := hu'31
                rw [(y0_valid hy₀ hy₀3).2] at ef; exact absurd ef (by decide)
              · rw [he₀1] at ee₀b
                injection ee₀b with eb' _
                rw [← eb'] at hsF
                rcases Decidable.em (u = S ⬝ S ⬝ um₁ ⬝ (S ⬝ S) ⬝ y₀) with euF | neuF
                · exact hlt_ih hu' hcu' (by
                    rw [euF, eu'2, ep₀1]
                    show (sz y₁ + (1 + 1)) + sz y₀ <
                      (((1 + 1) + sz um₁) + (1 + 1)) + sz y₀; omega)
                · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsF neuF
                  obtain ⟨u₀, l₀, eu₀⟩ := step_app s0
                  rcases last_root hsF eu₀ hu with ⟨_, eF', hsu₀⟩ | ⟨x', p', q', _, hsx', eF', hxq'⟩
                  · injection eF' with eF1 eF2
                    rw [← eF1] at hsu₀
                    rw [← eF2] at eu₀
                    have hu₀ : PureS u₀ := by rw [eu₀] at hu; exact hu.app_inv.1
                    have hsz_u₀ := lemma_SS_b_SS_sz hu₀ hsu₀
                    exact hlt_ih hu' hcu' (by
                      rw [eu₀, eu'2, ep₀1]
                      show (sz y₁ + (1 + 1)) + sz y₀ < sz u₀ + sz y₀; omega)
                  · injection eF' with eF1 eF2
                    have hfe₀ : fold e₀ = β 2 (fold p₀) := (fold_wsteps hse₀.weak he₀).2.symm
                    have hstep2 : Steps (S ⬝ S ⬝ um₁ ⬝ (S ⬝ S)) (S ⬝ (S ⬝ S) ⬝ e₀) := by
                      rw [he₀1]; exact .step (.S S um₁ (S ⬝ S)) (.refl _)
                    rcases y0_decompose hy₀ hy₀3 with ⟨hy2, ey2⟩ | ⟨r, hr, ey₀, hinfo⟩
                    · -- `y₀ = 2 = S ⬝ (S ⬝ S)`: `x' ∈ {8, 12, 17}`
                      rw [ey2] at eF2
                      injection eF2 with ep' eq'
                      rw [← ep', ← eq'] at hsx'
                      rw [← eq', ← eF1] at hxq'
                      have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                      have hp₀2 : β (fold p₀) 2 = 31 := by rw [← hy2]; rw [eu'2] at hu'31; exact hu'31
                      have hx'1 : β (fold x') 1 = β 2 (β 2 (fold p₀)) := by
                        have ef := (fold_wsteps (hxq'.trans hstep2).weak (.app hx' (.app .S .S))).2.symm
                        exact ef.trans (by show β 2 (fold e₀) = β 2 (β 2 (fold p₀)); rw [hfe₀])
                      have hu31' : β (β (β 0 (fold x')) 0) 1 = 31 := by
                        have ef := (fold_wsteps hsx'.weak hu).2
                        rw [hu31] at ef; exact ef
                      have hx'_cases : fold x' = 8 ∨ fold x' = 12 ∨ fold x' = 17 := by
                        have hm := h_f2u_2 (fold x') (fold_lt hx') (fold p₀) (fold_lt hp₀)
                        rcases hm with ((h1 | h2) | h3) | ((h4 | h5) | h6)
                        · exact absurd hp₀2 h1
                        · exact absurd hx'1 h2
                        · exact absurd hu31' h3
                        · exact .inl h4
                        · exact .inr (.inl h5)
                        · exact .inr (.inr h6)
                      rcases hx'_cases with hx'8 | hx'12 | hx'17
                      · exact fold8_17_not_S_SS hx' (.inl hx'8) (hxq'.trans hstep2)
                      · obtain ⟨z', _, hx'_ss⟩ := steps_of_shape12 hx' hx'12
                        have hred : Steps (x' ⬝ (S ⬝ S)) (S ⬝ (S ⬝ S) ⬝ (z' ⬝ (S ⬝ S))) :=
                          (Steps.left (S ⬝ S) hx'_ss).trans (.step (.S S z' (S ⬝ S)) (.refl _))
                        have eqe : S ⬝ (S ⬝ S) ⬝ e₀ = S ⬝ (S ⬝ S) ⬝ (z' ⬝ (S ⬝ S)) := by
                          rcases InfNF.steps_cmp (hxq'.trans hstep2) hred with h1 | h1
                          · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                          · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                        injection eqe with _ ee₀z
                        rw [he₀1] at ee₀z
                        injection ee₀z with ez'_eq _
                        have hsz_x' : sz x' = sz um₁ + 2 := by
                          rw [ez'_eq]; exact lemma_SS_sz hx' hx'_ss
                        rcases steps_S_x_S_SS_cases hu hsx' with eu_eq | eu_eq
                        · exact hlt_ih hu' hcu' (by
                            rw [eu_eq, eu'2, ep₀1, ey2]
                            show (sz y₁ + (1 + 1)) + (1 + (1 + 1)) <
                              ((1 + sz x') + 1) + (1 + 1); omega)
                        · exact hlt_ih hu' hcu' (by
                            rw [eu_eq, eu'2, ep₀1, ey2]
                            show (sz y₁ + (1 + 1)) + (1 + (1 + 1)) <
                              ((1 + (1 + sz x')) + 1) + 1; omega)
                      · exact fold8_17_not_S_SS hx' (.inr hx'17) (hxq'.trans hstep2)
                    · -- `y₀ ∈ {8, 17}`, `r ∈ {4, 8, 17}`: `x' ∈ {2, 3, 6, 7, 8, 12, 17}` — ALL DEAD!
                      exfalso
                      rw [ey₀] at eF2
                      injection eF2 with ep' eq'
                      rw [← ep', ← eq'] at hsx'
                      rw [← eq', ← eF1] at hxq'
                      have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                      have hp₀y₀ : β (fold p₀) (fold y₀) = 31 := by rw [eu'2] at hu'31; exact hu'31
                      have hx'r : β (fold x') (fold r) = β 2 (β 2 (fold p₀)) := by
                        have ef := (fold_wsteps (hxq'.trans hstep2).weak (.app hx' hr)).2.symm
                        exact ef.trans (by show β 2 (fold e₀) = β 2 (β 2 (fold p₀)); rw [hfe₀])
                      have hu31' : β (β (β 0 (fold x')) 0) (fold r) = 31 := by
                        have ef := (fold_wsteps hsx'.weak hu).2
                        rw [hu31] at ef; exact ef
                      have hmem_yr : (fold y₀, fold r) ∈ [(8, 4), (17, 8), (17, 17)] := by
                        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
                        rcases hinfo with ⟨h8, hr4⟩ | ⟨h17, hr8 | hr17⟩
                        · exact .inl ⟨h8, hr4⟩
                        · exact .inr (.inl ⟨h17, hr8⟩)
                        · exact .inr (.inr ⟨h17, hr17⟩)
                      have hr4817 : fold r = 4 ∨ fold r = 8 ∨ fold r = 17 := by
                        rcases hinfo with ⟨_, hr4⟩ | ⟨_, hr8 | hr17⟩
                        · exact .inl hr4
                        · exact .inr (.inl hr8)
                        · exact .inr (.inr hr17)
                      have hx'_cases : fold x' = 2 ∨ (fold x' = 3 ∨ fold x' = 6 ∨ fold x' = 12) ∨
                          fold x' = 7 ∨ (fold x' = 8 ∨ fold x' = 17) := by
                        have hm := h_f2u_817 (fold y₀, fold r) hmem_yr
                          (fold x') (fold_lt hx') (fold p₀) (fold_lt hp₀)
                        rcases hm with ((h1 | h2) | h3) | ((((((h2' | h3') | h6') | h7') | h8') | h12') | h17')
                        · exact absurd hp₀y₀ h1
                        · exact absurd hx'r h2
                        · exact absurd hu31' h3
                        · exact .inl h2'
                        · exact .inr (.inl (.inl h3'))
                        · exact .inr (.inl (.inr (.inl h6')))
                        · exact .inr (.inr (.inl h7'))
                        · exact .inr (.inr (.inr (.inl h8')))
                        · exact .inr (.inl (.inr (.inr h12')))
                        · exact .inr (.inr (.inr (.inr h17')))
                      rcases hx'_cases with hx'2 | hx'_ss | hx'7 | hx'817
                      · have hst := hxq'.trans hstep2
                        rw [shape2 hx' hx'2] at hst
                        have eq := InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ S, r, rfl⟩)) hst
                        injection eq with _ ee₀r
                        rw [ee₀r] at hse₀
                        exact fold4_8_17_not_S_SS_self hr hr4817 hse₀
                      · obtain ⟨z', _, hx'_ss⟩ := steps_of_shape3_6_12 hx' hx'_ss
                        have hred : Steps (x' ⬝ r) (S ⬝ r ⬝ (z' ⬝ r)) :=
                          (Steps.left r hx'_ss).trans (.step (.S S z' r) (.refl _))
                        have eq_hnf : S ⬝ (S ⬝ S) ⬝ e₀ = S ⬝ r ⬝ (z' ⬝ r) := by
                          rcases InfNF.steps_cmp (hxq'.trans hstep2) hred with h1 | h1
                          · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                          · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                        injection eq_hnf with eq1 _; injection eq1 with _ eSSr
                        rw [← eSSr] at hr4817
                        rcases hr4817 with h' | h' | h' <;> exact absurd h' (by decide)
                      · have hst := hxq'.trans hstep2
                        rw [A6Close2.shape7 hx' hx'7] at hst
                        have hred : Steps (S ⬝ (S ⬝ S) ⬝ S ⬝ r) (S ⬝ (S ⬝ r) ⬝ (r ⬝ (S ⬝ r))) :=
                          .step (.S (S ⬝ S) S r) (.step (.S S r (S ⬝ r)) (.refl _))
                        have eq_hnf : S ⬝ (S ⬝ S) ⬝ e₀ = S ⬝ (S ⬝ r) ⬝ (r ⬝ (S ⬝ r)) := by
                          rcases InfNF.steps_cmp hst hred with h1 | h1
                          · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                          · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                        injection eq_hnf with eq1 _; injection eq1 with _ eq2; injection eq2 with _ erS
                        rw [← erS] at hr4817
                        rcases hr4817 with h' | h' | h' <;> exact absurd h' (by decide)
                      · exact fold8_17_not_S_SS hx' hx'817 (hxq'.trans hstep2)
              · rw [he₀2] at ee₀b
                injection ee₀b with _ eS_SS
                cases eS_SS
        · -- Form 3: `a = S ⬝ x₁ ⬝ S ⬝ (S ⬝ S)` or `a = S ⬝ (S ⬝ x₁) ⬝ S ⬝ S`
          have hsz_x₁ := lemma_SS_sz hx₁ hx₁_ss
          rcases ea3 with ea3 | ea3
          · rw [ea3] at epq
            injection epq with ep eq
            rw [← ep, ← eq] at hsx
            rw [← eq] at hxq
            have hx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
            have hy := (steps_pure (.app hx (.app .S .S)) hxq).app_inv.2
            have ex : x = S ⬝ S := xq_SS_is_1 hx (.app .S .S) hy hnx (by intro h; cases h) hxq
            rw [ex] at hsx
            rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ (S ⬝ x₁ ⬝ S) ⬝ (S ⬝ S)) with eu2 | neu2
            · exact hlt_ih hu' hcu' (by
                rw [eu2, eu'3]
                show (sz z + (1 + 1)) + (1 + (1 + 1)) <
                  ((1 + (1 + 1)) + ((1 + sz x₁) + 1)) + (1 + 1); omega)
            · obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
              rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', _, eSSb⟩ | ⟨b', _, eSpb⟩
              · cases eSSb
              · injection eSpb with _ e3; cases e3
          · rw [ea3] at epq
            injection epq with ep eq
            rw [← ep, ← eq] at hsx
            rcases Decidable.em (u = S ⬝ x ⬝ (S ⬝ (S ⬝ x₁) ⬝ S) ⬝ S) with eu2 | neu2
            · exact hlt_ih hu' hcu' (by
                rw [eu2, eu'3]
                have := sz_pos x
                show (sz z + (1 + 1)) + (1 + (1 + 1)) <
                  ((1 + sz x) + ((1 + (1 + sz x₁)) + 1)) + 1; omega)
            · obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
              rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', _, eSb⟩ | ⟨b', _, eSpb⟩
              · cases eSb
              · injection eSpb with _ exS
                exact absurd exS.symm hnx

/-! ## Section 2: 36/38 `no_S_St_w_v_36` & Block 21 Sharpening -/

/-- **Combined unconditional `S (S t w) v` obstruction (36 of 38 blocks of `w`)**:
for every closed pure-`S` `t, v, w` with `fold w ≠ 31` and `fold w ≠ 36`,
`¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v)`. -/
theorem no_S_St_w_v_36 {t v w : Term} (ht : PureS t) (hv : PureS v) (hw : PureS w)
    (hnot : fold w ≠ 31 ∧ fold w ≠ 36) :
    ¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v) := by
  by_cases h30 : fold w = 30
  · exact no_S_St_w_v_w30 ht hv hw h30
  · exact no_S_St_w_v_35 ht hv hw ⟨h30, hnot.1, hnot.2⟩

/-- **Sharpened Block 21 structural collapse**:
every Block 21 fixed point `f ⬝ t =_β t` must have `f = S ⬝ (S ⬝ S) ⬝ x` with `fold x = 12`,
`Steps x (S ⬝ S ⬝ y)`, and `β (fold y) 31 = 31 ∨ β (fold y) 31 = 36`
(eliminating `y ∈ {2, 8, 17}` via `no_S_St_w_v_w30`!). -/
theorem no_fp_block21_restricts_y_31_36 {f t : Term} (hf : PureS f) (ht : PureS t)
    (hf21 : fold f = 21) (hfp : Convertible (f ⬝ t) t) :
    ∃ x y : Term, PureS x ∧ PureS y ∧ f = S ⬝ (S ⬝ S) ⬝ x ∧ fold x = 12 ∧
      Steps x (S ⬝ S ⬝ y) ∧ (β (fold y) 31 = 31 ∨ β (fold y) 31 = 36) := by
  obtain ⟨x, y, hx, hy, ef, hx12, hxy, h303136⟩ := no_fp_block21_restricts_y hf ht hf21 hfp
  rcases h303136 with h30 | h31 | h36
  · exfalso
    have ht31 : fold t = 31 := fold_t_of_fp_block21 hf ht hf21 hfp
    have hred : WSteps (f ⬝ t) (S ⬝ (S ⬝ t ⬝ (y ⬝ t)) ⬝ (t ⬝ (S ⬝ t ⬝ (y ⬝ t)))) := by
      rw [ef]
      have h1 : WSteps (S ⬝ (S ⬝ S) ⬝ x ⬝ t) (S ⬝ S ⬝ t ⬝ (x ⬝ t)) :=
        .step (.S (S ⬝ S) x t) (.refl _)
      have h2 : WSteps (S ⬝ S ⬝ t ⬝ (x ⬝ t)) (S ⬝ S ⬝ t ⬝ (S ⬝ S ⬝ y ⬝ t)) :=
        WSteps.right (S ⬝ S ⬝ t) (WSteps.left t hxy.weak)
      have h3 : WSteps (S ⬝ S ⬝ t ⬝ (S ⬝ S ⬝ y ⬝ t)) (S ⬝ S ⬝ t ⬝ (S ⬝ t ⬝ (y ⬝ t))) :=
        WSteps.right (S ⬝ S ⬝ t) (.step (.S S y t) (.refl _))
      have h4 : WSteps (S ⬝ S ⬝ t ⬝ (S ⬝ t ⬝ (y ⬝ t)))
          (S ⬝ (S ⬝ t ⬝ (y ⬝ t)) ⬝ (t ⬝ (S ⬝ t ⬝ (y ⬝ t)))) :=
        .step (.S S t (S ⬝ t ⬝ (y ⬝ t))) (.refl _)
      exact h1.trans (h2.trans (h3.trans h4))
    have hc : Convertible t (S ⬝ (S ⬝ t ⬝ (y ⬝ t)) ⬝ (t ⬝ (S ⬝ t ⬝ (y ⬝ t)))) :=
      hfp.symm.trans (Convertible.of_wsteps hred)
    have hyt30 : fold (y ⬝ t) = 30 := by
      show β (fold y) (fold t) = 30; rw [ht31]; exact h30
    exact no_S_St_w_v_w30 ht (.app ht (.app (.app .S ht) (.app hy ht))) (.app hy ht) hyt30 hc
  · exact ⟨x, y, hx, hy, ef, hx12, hxy, .inl h31⟩
  · exact ⟨x, y, hx, hy, ef, hx12, hxy, .inr h36⟩

/-- Combined summary theorem of `Ski.A6W30Close`. -/
theorem a6W30Close_summary :
    (∀ {t v w : Term}, PureS t → PureS v → PureS w →
      fold w ≠ 31 ∧ fold w ≠ 36 → ¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v)) ∧
    (∀ {f t : Term}, PureS f → PureS t → fold f = 21 → Convertible (f ⬝ t) t →
      ∃ x y : Term, PureS x ∧ PureS y ∧ f = S ⬝ (S ⬝ S) ⬝ x ∧ fold x = 12 ∧
        Steps x (S ⬝ S ⬝ y) ∧ (β (fold y) 31 = 31 ∨ β (fold y) 31 = 36)) :=
  ⟨fun ht hv hw h => no_S_St_w_v_36 ht hv hw h,
   fun hf ht h21 hfp => no_fp_block21_restricts_y_31_36 hf ht h21 hfp⟩

end A6W30Close
