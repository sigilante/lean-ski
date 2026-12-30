import Ski.A6Wrap
import Ski.SDynamicsHighGrowth
open Term

/-!
# Open Question A6 Wall 2 Closure: `S (S t w) v` to 35/38 (`w = 25`), Block 21 Collapse, & Block 14 Isolation

This module advances Open Question A6 (`∀ f t, PureS f → PureS t → ¬ Convertible (f ⬝ t) t`)
beyond `Ski.A6Wrap` (#234):

1. **Unconditional `no_S_St_w_v_w25` → 35/38 Blocks (`no_S_St_w_v_35`)**:
   * `steps_SS_no_appS_eq`: general 0-step rigidity `(∀ w, y₀ ≠ w ⬝ S) → Steps um (S ⬝ S ⬝ y₀) → um = S ⬝ S ⬝ y₀`.
   * `steps_S_x_SSS_SS_eq`: syntactic 0-step rigidity of `S ⬝ x ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)`
     for any `x ≠ S ⬝ S` (closing the `y₀ = 13` `x₁ = 12` and `x' = 12` subcases cleanly!).
   * `no_S_St_w_v_w25`: for ALL closed pure-`S` `t, v, w` with `fold w = 25`,
     `¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v)`.
   * `no_S_St_w_v_35`: covers **35 of 38 blocks of `w`** unconditionally (all except `{30, 31, 36}`).

2. **Complete Non-`(2, 12)` Closure & `y ∈ {5, 10, 11, 13}` Kills for Block 21**:
   * `no_fp_block21_2_3`, `no_fp_block21_2_6`, `no_fp_block21_6_1`, `no_fp_block21_16_0`:
     eliminates ALL FOUR non-`(2, 12)` pairs of Block 21 unconditionally.
   * `no_fp_block21_2_12_of_not30_31_36`: eliminates all 9 `y`-blocks `{0, 1, 4, 5, 10, 11, 13, 19, 20}`
     of Block 21's `(2, 12)` case via `no_S_St_w_v_35`.
   * `no_fp_block21_restricts_y`: reduces ALL of Block 21 to `f = S ⬝ (S ⬝ S) ⬝ x` with
     `fold x = 12`, `Steps x (S ⬝ S ⬝ y)`, and `β (fold y) 31 ∈ {30, 31, 36}`.

3. **Block 14 Isolation**:
   * `no_fp_block14_restricts_to_80`: eliminates 3 of the 4 pairs of Block 14 (`(2, 2)`, `(3, 1)`,
     `(7, 0)`) unconditionally, isolating the single 6-leaf literal term `S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S`
     as the sole remaining candidate in all of Block 14!

4. **Wall 3 — Diagonal Self-Application `p ⬝ p ≠_β p` vs. Minimal Exponential Doublers (`e9`, `e10`)**:
   * `diag_fp_not_conv_e9` & `diag_fp_not_conv_e10`: neither `e9` nor `e10` is convertible to any
     diagonal fixed point `p ⬝ p =_β p` (via `A6Wall2Diag.diag_fp_treeToothFold?_eq_36`).
-/

namespace A6Wall2Close
open HnfS HeadRec Conv Ncfp PointwiseFixedPoint A6Frontier A6Close A6Walls
open ClassicOpen A6Close2 A6Wall2Diag SDynamicsSharp ClassicOpen2 A6Wrap
open SDynamicsSuper SDynamicsHighGrowth
open BExp (shape1 shape3 shape6 shape12)

/-! ## Section 1: Syntactic 0-Step Rigidity Helpers & Finite Certificates for `w = 25` -/

/-- General 0-step rigidity: for any `y₀` not ending in `⬝ S`, `Steps um (S ⬝ S ⬝ y₀)` implies
`um = S ⬝ S ⬝ y₀` (via `Ncfp.ss_link`). -/
theorem steps_SS_no_appS_eq {um y₀ : Term} (hum : PureS um) (hne : ∀ w, y₀ ≠ w ⬝ S)
    (hs : Steps um (S ⬝ S ⬝ y₀)) : um = S ⬝ S ⬝ y₀ := by
  rcases Decidable.em (um = S ⬝ S ⬝ y₀) with rfl | hne_um
  · rfl
  · exfalso
    obtain ⟨_, w, _, e2, _⟩ := ss_link hum (plus_of_steps_ne hs hne_um)
    exact hne w e2

/-- Purely syntactic 0-step rigidity: for any closed pure-`S` `t` and any `x ≠ S ⬝ S`,
`S ⬝ x ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)` has ZERO `Step` predecessors! -/
theorem steps_S_x_SSS_SS_eq {t x : Term} (ht : PureS t) (hx : x ≠ S ⬝ S)
    (hs : Steps t (S ⬝ x ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) :
    t = S ⬝ x ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) := by
  rcases Decidable.em (t = S ⬝ x ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) with rfl | hne
  · rfl
  · exfalso
    obtain ⟨F, hsF, sF⟩ := plus_last (plus_of_steps_ne hs hne)
    have hF : PureS F := steps_pure ht hsF
    cases sF with
    | K _ _ => exact hF.app_inv.1.app_inv.1.not_K
    | I _ => exact hF.app_inv.1.not_I
    | left _ s1 =>
      have hF1 := hF.app_inv.1
      cases s1 with
      | S _ _ _ => exact hx rfl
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

/-- Finite certificates for `no_S_St_w_v_w25`, Block 21 shape decomposition, and Block 14 shape decomposition. -/
def w25CertB : Bool :=
  -- 1. ft: β (β 0 (β (β 0 ft) 25)) fv = ft → ft = 31
  (r38.all fun ft => r38.all fun fv => (β (β 0 (β (β 0 ft) 25)) fv != ft) || (ft == 31)) &&
  -- 2. y₀: β y₀ 31 = 25 → y₀ ∈ {5, 10, 11, 13}
  (r38.all fun y₀ => (β y₀ 31 != 25) || (y₀ == 5 || y₀ == 10 || y₀ == 11 || y₀ == 13)) &&
  -- 3. x₀ ≠ 0, q: β x₀ q = 12 → x₀ = 1 ∨ q = 0
  (r38.all fun x₀ => r38.all fun q => (x₀ == 0) || (β x₀ q != 12) || (x₀ == 1 || q == 0)) &&
  -- 4. Form 0 P3: β b' 27 = 25 → b' ∈ {5, 10, 11, 13}
  (r38.all fun b' => (β b' 27 != 25) || (b' == 5 || b' == 10 || b' == 11 || b' == 13)) &&
  -- 5. Form 0 P3: β x' 31 = 22 → x' = 4
  (r38.all fun x' => (β x' 31 != 22) || (x' == 4)) &&
  -- 6. Form 1 P3 lr2: y₀ ∈ {5, 10, 11, 13} ∧ β b' 12 = 31 ∧ β x' y₀ = β 4 b' ∧ β (β (β 0 x') 1) y₀ = 31 → x' = 4
  ([5, 10, 11, 13].all fun y₀ => r38.all fun x' => r38.all fun b' =>
    (β b' 12 != 31) || (β x' y₀ != β 4 b') || (β (β (β 0 x') 1) y₀ != 31) || (x' == 4)) &&
  -- 7. Form 2a lr2 (in a) for y₀ ∈ {5, 10, 11}: (y₀, r) ∈ {(5, 3), (10, 6), (10, 12), (11, 7)} → x₁ ∈ {2, 8, 17}
  ([(5, 3), (10, 6), (10, 12), (11, 7)].all fun yr => r38.all fun x₁ => r38.all fun p =>
    (β p yr.1 != 31) || (β x₁ yr.2 != β 2 p) || (β (β (β 0 x₁) 0) yr.2 != 31) ||
    (x₁ == 2 || x₁ == 8 || x₁ == 17)) &&
  -- 8. Form 2a u-step P3-2 lr2 for y₀ ∈ {5, 10, 11}: → x' ∈ {2, 8, 17}
  ([(5, 3), (10, 6), (10, 12), (11, 7)].all fun yr => r38.all fun x' => r38.all fun p =>
    (β p yr.1 != 31) || (β x' yr.2 != β 2 (β 2 p)) || (β (β (β 0 x') 0) yr.2 != 31) ||
    (x' == 2 || x' == 8 || x' == 17)) &&
  -- 9. Form 2a lr2 (in a) for y₀ = 13 = (2, 1): x₁ ∈ {6, 8, 12, 17}
  (r38.all fun x₁ => r38.all fun p =>
    (β p 13 != 31) || (β x₁ 1 != β 2 p) || (β (β (β 0 x₁) 2) 1 != 31) ||
    (x₁ == 6 || x₁ == 8 || x₁ == 12 || x₁ == 17)) &&
  -- 10. Form 2a u-step P3-2 lr2 for y₀ = 13 = (2, 1): x' ∈ {8, 12, 17}
  (r38.all fun x' => r38.all fun p =>
    (β p 13 != 31) || (β x' 1 != β 2 (β 2 p)) || (β (β (β 0 x') 2) 1 != 31) ||
    (x' == 8 || x' == 12 || x' == 17)) &&
  -- 11. Block 21 pairs: β u v = 21 → (u, v) ∈ {(2, 3), (2, 6), (2, 12), (6, 1), (16, 0)}
  (r38.all fun u => r38.all fun v =>
    (β u v != 21) ||
    ((u == 2 && v == 3) || (u == 2 && v == 6) || (u == 2 && v == 12) ||
     (u == 6 && v == 1) || (u == 16 && v == 0))) &&
  -- 12. Block 14 pairs: β u v = 14 → (u, v) ∈ {(2, 2), (3, 1), (7, 0), (8, 0)}
  (r38.all fun u => r38.all fun v =>
    (β u v != 14) ||
    ((u == 2 && v == 2) || (u == 3 && v == 1) || (u == 7 && v == 0) || (u == 8 && v == 0))) &&
  -- 13. Block 13 pair: β u v = 13 → (u, v) = (2, 1)
  (r38.all fun u => r38.all fun v => (β u v != 13) || (u == 2 && v == 1))

theorem w25CertB_eq : w25CertB = true := by decide +kernel

theorem shape13_exact {y : Term} (hy : PureS y) (h13 : fold y = 13) :
    y = S ⬝ (S ⬝ S) ⬝ (S ⬝ S) := by
  have hb := w25CertB_eq
  simp only [w25CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases hy with
  | S => exact absurd h13 (by decide)
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ := (hb.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn h13)
    rw [shape2 hu eu, shape1 hv ev]

/-- Helper: any `fold r = 6` term head-reduces to `S ⬝ S ⬝ (S ⬝ S)`. -/
theorem steps_of_shape6 {r : Term} (hr : PureS r) (h6 : fold r = 6) :
    Steps r (S ⬝ S ⬝ (S ⬝ S)) := by
  rcases shape6 hr h6 with rfl | rfl
  · exact .refl _
  · exact .step (.S S S S) (.refl _)

/-- Helper: any `fold x = 12` term head-reduces to `S ⬝ S ⬝ z` for some closed pure-`S` `z`. -/
theorem steps_of_shape12 {x : Term} (hx : PureS x) (h12 : fold x = 12) :
    ∃ z, PureS z ∧ Steps x (S ⬝ S ⬝ z) := by
  obtain ⟨z, hxz⟩ := shape12 hx h12
  have hz : PureS z := (fold_wsteps hxz hx).1.app_inv.2
  obtain ⟨a, b, hs, hca, _⟩ := hnf2_conv hx .S hz (Convertible.of_wsteps hxz)
  have hpa := steps_pure hx hs
  have ea : a = S := (fold_eq_zero hpa.app_inv.1.app_inv.2).mp (fold_conv hpa.app_inv.1.app_inv.2 .S hca)
  rw [ea] at hs
  exact ⟨b, hpa.app_inv.2, hs⟩

/-- Helper: no `r` with `fold r ∈ {3, 6, 12}` satisfies `Steps r (S ⬝ (S ⬝ S) ⬝ p)`. -/
theorem fold3_6_12_not_S_SS {r p : Term} (hr : PureS r)
    (h : fold r = 3 ∨ fold r = 6 ∨ fold r = 12)
    (hs : Steps r (S ⬝ (S ⬝ S) ⬝ p)) : False := by
  have hp := (steps_pure hr hs).app_inv.2
  have ef : fold r = β 2 (fold p) := (fold_wsteps hs.weak hr).2.symm
  have hnot : ∀ fp, fp < 38 → β 2 fp ≠ 3 ∧ β 2 fp ≠ 6 ∧ β 2 fp ≠ 12 := by decide
  obtain ⟨h3, h6, h12⟩ := hnot (fold p) (fold_lt hp)
  rcases h with h' | h' | h' <;> omega

/-- **Unconditional `S (S t w) v` obstruction for `fold w = 25`**:
for all closed pure-`S` `t, v, w` with `fold w = 25` (normalizing or not, hnf-less or not),
`¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v)`. -/
theorem no_S_St_w_v_w25 {t v w : Term} (ht : PureS t) (hv : PureS v) (hw : PureS w)
    (hw25 : fold w = 25) : ¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v) := by
  intro hfp
  have hcert := w25CertB_eq
  simp only [w25CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hcert
  have h_ft     := hcert.1.1.1.1.1.1.1.1.1.1.1.1
  have h_y0     := hcert.1.1.1.1.1.1.1.1.1.1.1.2
  have h_x0q    := hcert.1.1.1.1.1.1.1.1.1.1.2
  have h_p3b    := hcert.1.1.1.1.1.1.1.1.1.2
  have h_p3x    := hcert.1.1.1.1.1.1.1.1.2
  have h_f1lr2  := hcert.1.1.1.1.1.1.1.2
  have h_f2a    := hcert.1.1.1.1.1.1.2
  have h_f2u    := hcert.1.1.1.1.1.2
  have h_f2a13  := hcert.1.1.1.1.2
  have h_f2u13  := hcert.1.1.1.2
  have ht31 : fold t = 31 := by
    have ef : fold t = β (β 0 (β (β 0 (fold t)) 25)) (fold v) := by
      have e := fold_conv ht (.app (.app .S (.app (.app .S ht) hw)) hv) hfp
      show fold t = β (β 0 (β (β 0 (fold t)) 25)) (fold v)
      rw [← hw25]; exact e
    exact (h_ft (fold t) (fold_lt ht) (fold v) (fold_lt hv)).resolve_left (fun hn => hn ef.symm)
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
    have hw'25 : fold w' = 25 := (fold_conv hw' hw hcw').trans hw25
    have hu'neS : u' ≠ S := by intro e; rw [e] at hu'31; exact absurd hu'31 (by decide)
    have hw'neS : w' ≠ S := by intro e; rw [e] at hw'25; exact absurd hw'25 (by decide)
    have ha31 : fold a = 31 := by
      have ef := (fold_wsteps hsa.weak ha).2
      have hf : fold (S ⬝ u' ⬝ w') = 31 := by
        show β (β 0 (fold u')) (fold w') = 31; rw [hu'31, hw'25]; rfl
      exact ef.symm.trans hf
    have y0_valid : ∀ {y₀ : Term}, PureS y₀ → fold y₀ = 5 ∨ fold y₀ = 10 ∨ fold y₀ = 11 ∨ fold y₀ = 13 →
        (∀ w, y₀ ≠ w ⬝ S) ∧ β 1 (fold y₀) = 12 := by
      intro y₀ hy₀ h4
      constructor
      · intro w ew; rw [ew] at h4
        have hw : PureS w := by rw [ew] at hy₀; exact hy₀.app_inv.1
        have hnot0 : ∀ fw, fw < 38 → β fw 0 ≠ 5 ∧ β fw 0 ≠ 10 ∧ β fw 0 ≠ 11 ∧ β fw 0 ≠ 13 := by decide
        obtain ⟨n5, n10, n11, n13⟩ := hnot0 (fold w) (fold_lt hw)
        rcases h4 with h5 | h10 | h11 | h13
        · exact n5 h5
        · exact n10 h10
        · exact n11 h11
        · exact n13 h13
      · rcases h4 with h | h | h | h <;> rw [h] <;> rfl
    have y0_decompose : ∀ {y₀ : Term}, PureS y₀ →
        fold y₀ = 5 ∨ fold y₀ = 10 ∨ fold y₀ = 11 ∨ fold y₀ = 13 →
        (∃ r, PureS r ∧ y₀ = S ⬝ r ∧
          ((fold y₀ = 5 ∧ fold r = 3) ∨
           (fold y₀ = 10 ∧ (fold r = 6 ∨ fold r = 12)) ∨
           (fold y₀ = 11 ∧ fold r = 7))) ∨
        (fold y₀ = 13 ∧ y₀ = S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) := by
      intro y₀ hy₀ h4
      rcases h4 with h5 | h10 | h11 | h13
      · left; exact ⟨S ⬝ S ⬝ S, .app (.app .S .S) .S, shape5 hy₀ h5, .inl ⟨h5, rfl⟩⟩
      · left
        obtain ⟨r, hr, ey, hr612⟩ := shape10_head hy₀ h10
        exact ⟨r, hr, ey, .inr (.inl ⟨h10, hr612⟩)⟩
      · left
        exact ⟨S ⬝ (S ⬝ S) ⬝ S, .app (.app .S (.app .S .S)) .S, shape11 hy₀ h11, .inr (.inr ⟨h11, rfl⟩)⟩
      · right; exact ⟨h13, shape13_exact hy₀ h13⟩
    -- Notice: for `a` in `h_a_forms`, in the `y₀ = 13, x₁ = 12` case we ALREADY get `sz u' < sz a`!
    -- So we include a direct size-drop branch `sz u' < sz a` OR the 3 standard forms!
    have h_a_forms :
        (a = S ⬝ u' ⬝ w') ∨
        (∃ y₀, PureS y₀ ∧ (fold y₀ = 5 ∨ fold y₀ = 10 ∨ fold y₀ = 11 ∨ fold y₀ = 13) ∧
          a = (S ⬝ S ⬝ y₀) ⬝ u' ∧ w' = y₀ ⬝ u') ∨
        (∃ e₀ p y₀, PureS e₀ ∧ PureS p ∧ PureS y₀ ∧
          (fold y₀ = 5 ∨ fold y₀ = 10 ∨ fold y₀ = 11 ∨ fold y₀ = 13) ∧
          a = e₀ ⬝ y₀ ∧ Steps e₀ (S ⬝ (S ⬝ S) ⬝ p) ∧ u' = p ⬝ y₀) ∨
        (∃ x₁ z, PureS x₁ ∧ PureS z ∧ a = S ⬝ x₁ ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) ∧
          Steps x₁ (S ⬝ S ⬝ z) ∧ u' = (z ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) := by
      rcases Decidable.em (a = S ⬝ u' ⬝ w') with e | ne
      · exact .inl e
      · obtain ⟨y₀, ew', _, hTDa⟩ := lemma_TD ha (plus_of_steps_ne hsa ne)
        rcases hTDa with ⟨um, ea, hss⟩ | ⟨x₀, p, q, hsx₀, hnx₀, epq, hxq₀⟩
        · have hum : PureS um := by rw [ea] at ha; exact ha.app_inv.1
          have hy₀ : PureS y₀ := (steps_pure hum hss).app_inv.2
          have hy₀4 : fold y₀ = 5 ∨ fold y₀ = 10 ∨ fold y₀ = 11 ∨ fold y₀ = 13 := by
            have e : β (fold y₀) 31 = 25 := by rw [← hu'31]; rw [ew'] at hw'25; exact hw'25
            rcases h_y0 (fold y₀) (fold_lt hy₀) with hne' | ((h5 | h10) | h11) | h13
            · exact absurd e hne'
            · exact .inl h5
            · exact .inr (.inl h10)
            · exact .inr (.inr (.inl h11))
            · exact .inr (.inr (.inr h13))
          have eum := steps_SS_no_appS_eq hum (y0_valid hy₀ hy₀4).1 hss
          rw [eum] at ea
          exact .inr (.inl ⟨y₀, hy₀, hy₀4, ea, ew'⟩)
        · have hpx₀ := steps_pure ha hsx₀
          have hx₀ := hpx₀.app_inv.1.app_inv.1.app_inv.2
          have hp := hpx₀.app_inv.1.app_inv.2
          have hq := hpx₀.app_inv.2
          have hy₀ : PureS y₀ := (steps_pure (.app hx₀ hq) hxq₀).app_inv.2
          have hy₀4 : fold y₀ = 5 ∨ fold y₀ = 10 ∨ fold y₀ = 11 ∨ fold y₀ = 13 := by
            have e : β (fold y₀) 31 = 25 := by rw [← hu'31]; rw [ew'] at hw'25; exact hw'25
            rcases h_y0 (fold y₀) (fold_lt hy₀) with hne' | ((h5 | h10) | h11) | h13
            · exact absurd e hne'
            · exact .inl h5
            · exact .inr (.inl h10)
            · exact .inr (.inr (.inl h11))
            · exact .inr (.inr (.inr h13))
          have hx₀ne0 : fold x₀ ≠ 0 := fun h0 => hnx₀ ((fold_eq_zero hx₀).mp h0)
          have hx₀q12 : β (fold x₀) (fold q) = 12 := by
            have ef := (fold_wsteps hxq₀.weak (.app hx₀ hq)).2.symm
            exact ef.trans (y0_valid hy₀ hy₀4).2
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
                .app (.app .S (.app .S .S)) hp, hp, hy₀, hy₀4, rfl, .refl _, epq⟩))
            · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx₀ hne2
              obtain ⟨e₀, l₀, ee₀⟩ := step_app s0
              rcases last_root hsx₀ ee₀ ha with ⟨_, eF, hsu₀⟩ | ⟨x₁, p₁, q₁, _, hsx₁, eF, hxq₁⟩
              · injection eF with eF1 eF2
                rw [← eF1] at hsu₀
                rw [← eF2] at ee₀
                have he₀ : PureS e₀ := by rw [ee₀] at ha; exact ha.app_inv.1
                exact .inr (.inr (.inl ⟨e₀, p, y₀, he₀, hp, hy₀, hy₀4, ee₀, hsu₀, epq⟩))
              · injection eF with eF1 eF2
                rcases y0_decompose hy₀ hy₀4 with ⟨r, hr, ey₀, hinfo⟩ | ⟨hy13, ey13⟩
                · exfalso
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
                  have hx₁_cases : fold x₁ = 2 ∨ fold x₁ = 8 ∨ fold x₁ = 17 := by
                    have hmem_yr : (fold y₀, fold r) ∈ [(5, 3), (10, 6), (10, 12), (11, 7)] := by
                      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
                      rcases hinfo with ⟨h5, h3⟩ | ⟨h10, h6 | h12⟩ | ⟨h11, h7⟩
                      · exact .inl ⟨h5, h3⟩
                      · exact .inr (.inl ⟨h10, h6⟩)
                      · exact .inr (.inr (.inl ⟨h10, h12⟩))
                      · exact .inr (.inr (.inr ⟨h11, h7⟩))
                    have hm := h_f2a (fold y₀, fold r) hmem_yr
                      (fold x₁) (fold_lt hx₁) (fold p) (fold_lt hp)
                    rcases hm with ((h1 | h2) | h3) | ((h4 | h5) | h6)
                    · exact absurd hpy₀ h1
                    · exact absurd hx₁r h2
                    · exact absurd ha31' h3
                    · exact .inl h4
                    · exact .inr (.inl h5)
                    · exact .inr (.inr h6)
                  rcases hx₁_cases with hx₁2 | hx₁817
                  · rw [shape2 hx₁ hx₁2] at hxq₁
                    have eq := InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ S, r, rfl⟩)) hxq₁
                    injection eq with _ erp
                    rw [erp] at epq
                    have hcu'_u : Convertible u' (S ⬝ a ⬝ b) :=
                      (hcu'.trans hcu.symm).trans (Convertible.of_wsteps hs.weak)
                    obtain ⟨a', b', hsa', hca', _⟩ := hnf2_conv hu' ha
                      (steps_pure hu hs).app_inv.2 hcu'_u
                    have ha'31 : fold a' = 31 :=
                      (fold_conv (steps_pure hu' hsa').app_inv.1.app_inv.2 ha hca').trans ha31
                    rcases hinfo with ⟨h5, h3⟩ | ⟨h10, h6 | h12⟩ | ⟨h11, h7⟩
                    · -- `y₀ = 5, r = 3`: `u' = (S S S) y₀ → S y₀ (S y₀)`, first HNF2 arg `y₀` has fold `5 ≠ 31`
                      have er3 : r = S ⬝ S ⬝ S := shape3 hr h3
                      have hu'_red : Steps u' (S ⬝ y₀ ⬝ (S ⬝ y₀)) := by
                        rw [epq, er3]; exact .step (.S S S y₀) (.refl _)
                      have eq_hnf : S ⬝ a' ⬝ b' = S ⬝ y₀ ⬝ (S ⬝ y₀) := by
                        rcases InfNF.steps_cmp hsa' hu'_red with h1 | h1
                        · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                        · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                      injection eq_hnf with eq1 _; injection eq1 with _ ea'
                      rw [ea', h5] at ha'31; exact absurd ha'31 (by decide)
                    · -- `y₀ = 10, r = 6`: `r →* S S (S S)`, first HNF2 arg `y₀` has fold `10 ≠ 31`
                      have hr_ss : Steps r (S ⬝ S ⬝ (S ⬝ S)) := steps_of_shape6 hr h6
                      have hu'_red : Steps u' (S ⬝ y₀ ⬝ (S ⬝ S ⬝ y₀)) := by
                        rw [epq]
                        exact (Steps.left y₀ hr_ss).trans (.step (.S S (S ⬝ S) y₀) (.refl _))
                      have eq_hnf : S ⬝ a' ⬝ b' = S ⬝ y₀ ⬝ (S ⬝ S ⬝ y₀) := by
                        rcases InfNF.steps_cmp hsa' hu'_red with h1 | h1
                        · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                        · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                      injection eq_hnf with eq1 _; injection eq1 with _ ea'
                      rw [ea', h10] at ha'31; exact absurd ha'31 (by decide)
                    · -- `y₀ = 10, r = 12`: `r →* S S z`, first HNF2 arg `y₀` has fold `10 ≠ 31`
                      obtain ⟨z, _, hr_ss⟩ := steps_of_shape12 hr h12
                      have hu'_red : Steps u' (S ⬝ y₀ ⬝ (z ⬝ y₀)) := by
                        rw [epq]
                        exact (Steps.left y₀ hr_ss).trans (.step (.S S z y₀) (.refl _))
                      have eq_hnf : S ⬝ a' ⬝ b' = S ⬝ y₀ ⬝ (z ⬝ y₀) := by
                        rcases InfNF.steps_cmp hsa' hu'_red with h1 | h1
                        · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                        · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                      injection eq_hnf with eq1 _; injection eq1 with _ ea'
                      rw [ea', h10] at ha'31; exact absurd ha'31 (by decide)
                    · -- `y₀ = 11, r = 7`: `r = S (S S) S`, first HNF2 arg `S y₀` has fold `9 ≠ 31`
                      have er7 : r = S ⬝ (S ⬝ S) ⬝ S := A6Close2.shape7 hr h7
                      have hu'_red : Steps u' (S ⬝ (S ⬝ y₀) ⬝ (y₀ ⬝ (S ⬝ y₀))) := by
                        rw [epq, er7]
                        exact .step (.S (S ⬝ S) S y₀) (.step (.S S y₀ (S ⬝ y₀)) (.refl _))
                      have eq_hnf : S ⬝ a' ⬝ b' = S ⬝ (S ⬝ y₀) ⬝ (y₀ ⬝ (S ⬝ y₀)) := by
                        rcases InfNF.steps_cmp hsa' hu'_red with h1 | h1
                        · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                        · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                      injection eq_hnf with eq1 _; injection eq1 with _ ea'
                      rw [ea'] at ha'31
                      have ef : β 0 (fold y₀) = 31 := ha'31
                      rw [h11] at ef; exact absurd ef (by decide)
                  · exact fold8_17_not_S_SS hx₁ hx₁817 hxq₁
                · -- `y₀ = 13 = S ⬝ (S ⬝ S) ⬝ (S ⬝ S)`: `p₁ = S ⬝ (S ⬝ S)`, `q₁ = S ⬝ S`
                  rw [ey13] at eF2
                  injection eF2 with ep₁ eq₁
                  rw [← ep₁, ← eq₁] at hsx₁
                  rw [← eq₁, ← eF1] at hxq₁
                  have hx₁ := (steps_pure ha hsx₁).app_inv.1.app_inv.1.app_inv.2
                  have hpy₀ : β (fold p) 13 = 31 := by rw [← hy13]; rw [epq] at hu'31; exact hu'31
                  have hx₁1 : β (fold x₁) 1 = β 2 (fold p) :=
                    (fold_wsteps hxq₁.weak (.app hx₁ (.app .S .S))).2.symm
                  have ha31' : β (β (β 0 (fold x₁)) 2) 1 = 31 := by
                    have ef := (fold_wsteps hsx₁.weak ha).2
                    rw [ha31] at ef; exact ef
                  have hx₁_cases : fold x₁ = 6 ∨ fold x₁ = 8 ∨ fold x₁ = 12 ∨ fold x₁ = 17 := by
                    have hm := h_f2a13 (fold x₁) (fold_lt hx₁) (fold p) (fold_lt hp)
                    rcases hm with ((h1 | h2) | h3) | (((h4 | h5) | h6) | h7)
                    · exact absurd hpy₀ h1
                    · exact absurd hx₁1 h2
                    · exact absurd ha31' h3
                    · exact .inl h4
                    · exact .inr (.inl h5)
                    · exact .inr (.inr (.inl h6))
                    · exact .inr (.inr (.inr h7))
                  rcases hx₁_cases with hx₁6 | hx₁8 | hx₁12 | hx₁17
                  · exfalso
                    have hx₁_ss : Steps x₁ (S ⬝ S ⬝ (S ⬝ S)) := steps_of_shape6 hx₁ hx₁6
                    have hred : Steps (x₁ ⬝ (S ⬝ S)) (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S))) :=
                      (Steps.left (S ⬝ S) hx₁_ss).trans (.step (.S S (S ⬝ S) (S ⬝ S)) (.refl _))
                    have eqp : S ⬝ (S ⬝ S) ⬝ p = S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S)) := by
                      rcases InfNF.steps_cmp hxq₁ hred with h1 | h1
                      · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                      · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                    injection eqp with _ ep_ss
                    have hu'_red : Steps u' (S ⬝ y₀ ⬝ (S ⬝ S ⬝ y₀)) := by
                      rw [epq, ep_ss]; exact .step (.S S (S ⬝ S) y₀) (.refl _)
                    have hcu'_u : Convertible u' (S ⬝ a ⬝ b) :=
                      (hcu'.trans hcu.symm).trans (Convertible.of_wsteps hs.weak)
                    obtain ⟨a', b', hsa', hca', _⟩ := hnf2_conv hu' ha
                      (steps_pure hu hs).app_inv.2 hcu'_u
                    have ha'31 : fold a' = 31 :=
                      (fold_conv (steps_pure hu' hsa').app_inv.1.app_inv.2 ha hca').trans ha31
                    have eq_hnf : S ⬝ a' ⬝ b' = S ⬝ y₀ ⬝ (S ⬝ S ⬝ y₀) := by
                      rcases InfNF.steps_cmp hsa' hu'_red with h1 | h1
                      · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                      · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                    injection eq_hnf with eq1 _; injection eq1 with _ ea'
                    rw [ea', hy13] at ha'31; exact absurd ha'31 (by decide)
                  · exact (fold8_17_not_S_SS hx₁ (.inl hx₁8) hxq₁).elim
                  · -- `fold x₁ = 12`: `a = S ⬝ x₁ ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)` (0 steps by `steps_S_x_SSS_SS_eq`)!
                    obtain ⟨z, hz, hx₁_ss⟩ := steps_of_shape12 hx₁ hx₁12
                    have hx₁_ne : x₁ ≠ S ⬝ S := by intro e; rw [e] at hx₁12; exact absurd hx₁12 (by decide)
                    have hred : Steps (x₁ ⬝ (S ⬝ S)) (S ⬝ (S ⬝ S) ⬝ (z ⬝ (S ⬝ S))) :=
                      (Steps.left (S ⬝ S) hx₁_ss).trans (.step (.S S z (S ⬝ S)) (.refl _))
                    have eqp : S ⬝ (S ⬝ S) ⬝ p = S ⬝ (S ⬝ S) ⬝ (z ⬝ (S ⬝ S)) := by
                      rcases InfNF.steps_cmp hxq₁ hred with h1 | h1
                      · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                      · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                    injection eqp with _ epz
                    have ea_eq := steps_S_x_SSS_SS_eq ha hx₁_ne hsx₁
                    rw [epz, ey13] at epq
                    exact .inr (.inr (.inr ⟨x₁, z, hx₁, hz, ea_eq, hx₁_ss, epq⟩))
                  · exact (fold8_17_not_S_SS hx₁ (.inr hx₁17) hxq₁).elim
          · exfalso
            have eq0 : q = S := (fold_eq_zero hq).mp hq0
            rw [eq0] at hxq₀
            have heq := steps_SS_no_appS_eq (.app hx₀ .S) (y0_valid hy₀ hy₀4).1 hxq₀
            injection heq with _ e2
            rw [← e2] at hy₀4
            rcases hy₀4 with h | h | h | h <;> exact absurd h (by decide)
    have hsz_a : sz u' + 1 ≤ sz a := by
      rcases h_a_forms with rfl | ⟨y₀, _, _, rfl, _⟩ |
          ⟨e₀, p, y₀, he₀, _, _, _, rfl, hse₀, rfl⟩ | ⟨x₁, z, hx₁, _, rfl, hx₁_ss, rfl⟩
      · have := sz_pos w'; show sz u' + 1 ≤ (1 + sz u') + sz w'; omega
      · have := sz_pos y₀; show sz u' + 1 ≤ ((1 + 1) + sz y₀) + sz u'; omega
      · have hsz_e₀ := lemma_S_SS_sz he₀ hse₀
        show (sz p + sz y₀) + 1 ≤ sz e₀ + sz y₀; omega
      · have hsz_x₁ := lemma_SS_sz hx₁ hx₁_ss
        show ((sz z + (1 + 1)) + ((1 + (1 + 1)) + (1 + 1))) + 1 ≤
          (((1 + sz x₁) + (1 + (1 + 1))) + (1 + 1)); omega
    rcases Decidable.em (u = S ⬝ a ⬝ b) with eu | neu
    · exact hlt_ih hu' hcu' (by
        rw [eu]; have : sz (S ⬝ a ⬝ b) = (1 + sz a) + sz b := rfl; have := sz_pos b; omega)
    · obtain ⟨y, _, _, hTD⟩ := lemma_TD hu (plus_of_steps_ne hs neu)
      rcases hTD with ⟨um, eum, _⟩ | ⟨x, p, q, hsx, hnx, epq, hxq⟩
      · exact hlt_ih hu' hcu' (by
          rw [eum]; have : sz (um ⬝ a) = sz um + sz a := rfl; have := sz_pos um; omega)
      · rcases h_a_forms with ea0 | ⟨y₀, hy₀, hy₀4, ea1, _⟩ |
            ⟨e₀, p₀, y₀, he₀, hp₀, hy₀, hy₀4, ea2, hse₀, eu'2⟩ | ⟨x₁, z, hx₁, _, ea3, hx₁_ss, eu'3⟩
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
                  have hb'4 : fold b' = 5 ∨ fold b' = 10 ∨ fold b' = 11 ∨ fold b' = 13 := by
                    have e : β (fold b') 27 = 25 := by
                      have ef : fold (b' ⬝ (S ⬝ u')) = 25 := ew'b ▸ hw'25
                      have ef' : β (fold b') (β 0 (fold u')) = 25 := ef
                      rw [hu'31] at ef'; exact ef'
                    rcases h_p3b (fold b') (fold_lt hb') with hne' | ((h5 | h10) | h11) | h13
                    · exact absurd e hne'
                    · exact .inl h5
                    · exact .inr (.inl h10)
                    · exact .inr (.inr (.inl h11))
                    · exact .inr (.inr (.inr h13))
                  have h4b' : β 4 (fold b') = 22 := by
                    rcases hb'4 with h | h | h | h <;> rw [h] <;> rfl
                  have hx'22 : β (fold x') 31 = 22 := by
                    have ef := (fold_wsteps hxq'.weak (.app hx' hu')).2.symm
                    rw [← hu'31]; exact ef.trans h4b'
                  have hx'4 : fold x' = 4 :=
                    (h_p3x (fold x') (fold_lt hx')).resolve_left (fun hn => hn hx'22)
                  rw [shape4 hx' hx'4] at hxq'
                  have eq := InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ (S ⬝ S), u', rfl⟩)) hxq'
                  injection eq with _ eu'b'
                  rw [eu'b', hu'31] at hb'4
                  rcases hb'4 with h5 | h10 | h11 | h13
                  · exact absurd h5 (by decide)
                  · exact absurd h10 (by decide)
                  · exact absurd h11 (by decide)
                  · exact absurd h13 (by decide)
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
                        rw [(y0_valid hy₀ hy₀4).2] at ef'; exact ef'
                      exact absurd ef (by decide)
                · injection eF' with eF1 eF2
                  injection eF2 with ep' eq'
                  rw [← ep', ← eq'] at hsx'
                  rw [← eq', ← eF1] at hxq'
                  have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                  have hb' := (steps_pure (.app hx' hy₀) hxq').app_inv.2
                  have hb'12 : β (fold b') 12 = 31 := by
                    have ef : β (fold b') (β 1 (fold y₀)) = 31 := by rw [eu'b] at hu'31; exact hu'31
                    rw [(y0_valid hy₀ hy₀4).2] at ef; exact ef
                  have hx'y₀ : β (fold x') (fold y₀) = β 4 (fold b') :=
                    (fold_wsteps hxq'.weak (.app hx' hy₀)).2.symm
                  have hu31' : β (β (β 0 (fold x')) 1) (fold y₀) = 31 := by
                    have ef := (fold_wsteps hsx'.weak hu).2
                    rw [hu31] at ef; exact ef
                  have hmem_y₀ : fold y₀ ∈ [5, 10, 11, 13] := by
                    simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hy₀4
                  have hx'4 : fold x' = 4 := by
                    have hm := h_f1lr2 (fold y₀) hmem_y₀ (fold x') (fold_lt hx') (fold b') (fold_lt hb')
                    rcases hm with ((h1 | h2) | h3) | h4
                    · exact absurd hb'12 h1
                    · exact absurd hx'y₀ h2
                    · exact absurd hu31' h3
                    · exact h4
                  rw [shape4 hx' hx'4] at hxq'
                  have eq := InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ (S ⬝ S), y₀, rfl⟩)) hxq'
                  injection eq with _ ey₀b'
                  rw [ey₀b'] at hb'12
                  rcases hy₀4 with h | h | h | h <;> rw [h] at hb'12 <;>
                    exact absurd hb'12 (by decide)
            · injection eSSy₀ with _ ey₀SS
              exact (y0_valid hy₀ hy₀4).1 S ey₀SS
        · -- Form 2a: `a = e₀ ⬝ y₀`, `Steps e₀ (S ⬝ (S ⬝ S) ⬝ p₀)`, `u' = p₀ ⬝ y₀`
          rw [ea2] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rw [← eq] at hxq
          have hx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
          have hy := (steps_pure (.app hx hy₀) hxq).app_inv.2
          have hy₀neS : y₀ ≠ S := by
            intro e; rw [e] at hy₀4
            rcases hy₀4 with h5 | h10 | h11 | h13
            · exact absurd h5 (by decide)
            · exact absurd h10 (by decide)
            · exact absurd h11 (by decide)
            · exact absurd h13 (by decide)
          have ex : x = S ⬝ S := xq_SS_is_1 hx hy₀ hy hnx hy₀neS hxq
          rw [ex] at hsx
          have hsz_e₀ : sz p₀ + 2 ≤ sz e₀ := lemma_S_SS_sz he₀ hse₀
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ e₀ ⬝ y₀) with eu2 | neu2
          · exact hlt_ih hu' hcu' (by
              rw [eu2, eu'2]; show sz p₀ + sz y₀ < ((1 + (1 + 1)) + sz e₀) + sz y₀; omega)
          · obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
            rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', _, ey₀b⟩ | ⟨b', eF, ee₀b⟩
            · rcases y0_decompose hy₀ hy₀4 with ⟨r, hr, ey₀, hinfo⟩ | ⟨hy13, ey13⟩
              · rw [ey₀] at ey₀b
                injection ey₀b with _ er_e₀
                rw [← er_e₀] at hse₀
                rcases hinfo with ⟨_, h3⟩ | ⟨_, h6 | h12⟩ | ⟨h11, h7⟩
                · exact fold3_6_12_not_S_SS hr (.inl h3) hse₀
                · exact fold3_6_12_not_S_SS hr (.inr (.inl h6)) hse₀
                · exact fold3_6_12_not_S_SS hr (.inr (.inr h12)) hse₀
                · -- `r = 7 = S (S S) S`: `Steps (S (S S) S) (S (S S) p₀)` gives `p₀ = S`,
                  -- so `u' = S y₀` has `fold u' = β 0 11 = 9 ≠ 31`!
                  rw [A6Close2.shape7 hr h7] at hse₀
                  have eq := InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ S, S, rfl⟩)) hse₀
                  injection eq with _ ep₀S
                  rw [eu'2, ep₀S] at hu'31
                  have ef : β 0 (fold y₀) = 31 := hu'31
                  rw [h11] at ef; exact absurd ef (by decide)
              · -- `y₀ = 13 = S (S S) (S S)`: `ey₀b : S (S S) (S S) = b' ⬝ e₀` gives `e₀ = S ⬝ S`!
                rw [ey13] at ey₀b
                injection ey₀b with _ ee₀SS
                rw [← ee₀SS] at hse₀
                have eq := InfNF.steps_from_hnf (.inr (.inl ⟨S, rfl⟩)) hse₀
                cases eq
            · rw [eF] at hsF
              rcases lemma_S_SS_forms he₀ hse₀ with he₀0 | ⟨um₁, y₁, _, _, he₀1, _, ep₀1, hsz_um₁⟩ |
                  ⟨x₁, y₁, _, _, he₀2, _, _, ep₀2, hsz_x₁⟩
              · rw [he₀0] at ee₀b
                injection ee₀b with _ ep₀SS
                rw [eu'2, ep₀SS] at hu'31
                have ef : β 1 (fold y₀) = 31 := hu'31
                rw [(y0_valid hy₀ hy₀4).2] at ef; exact absurd ef (by decide)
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
                    rcases y0_decompose hy₀ hy₀4 with ⟨r, hr, ey₀, hinfo⟩ | ⟨hy13, ey13⟩
                    · exfalso
                      rw [ey₀] at eF2
                      injection eF2 with ep' eq'
                      rw [← ep', ← eq'] at hsx'
                      rw [← eq', ← eF1] at hxq'
                      have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                      have hp₀y₀ : β (fold p₀) (fold y₀) = 31 := by rw [eu'2] at hu'31; exact hu'31
                      have hfe₀ : fold e₀ = β 2 (fold p₀) := (fold_wsteps hse₀.weak he₀).2.symm
                      have hstep2 : Steps (S ⬝ S ⬝ um₁ ⬝ (S ⬝ S)) (S ⬝ (S ⬝ S) ⬝ e₀) := by
                        rw [he₀1]; exact .step (.S S um₁ (S ⬝ S)) (.refl _)
                      have hx'r : β (fold x') (fold r) = β 2 (β 2 (fold p₀)) := by
                        have ef := (fold_wsteps (hxq'.trans hstep2).weak (.app hx' hr)).2.symm
                        exact ef.trans (by show β 2 (fold e₀) = β 2 (β 2 (fold p₀)); rw [hfe₀])
                      have hu31' : β (β (β 0 (fold x')) 0) (fold r) = 31 := by
                        have ef := (fold_wsteps hsx'.weak hu).2
                        rw [hu31] at ef; exact ef
                      have hx'_cases : fold x' = 2 ∨ fold x' = 8 ∨ fold x' = 17 := by
                        have hmem_yr : (fold y₀, fold r) ∈ [(5, 3), (10, 6), (10, 12), (11, 7)] := by
                          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
                          rcases hinfo with ⟨h5, h3⟩ | ⟨h10, h6 | h12⟩ | ⟨h11, h7⟩
                          · exact .inl ⟨h5, h3⟩
                          · exact .inr (.inl ⟨h10, h6⟩)
                          · exact .inr (.inr (.inl ⟨h10, h12⟩))
                          · exact .inr (.inr (.inr ⟨h11, h7⟩))
                        have hm := h_f2u (fold y₀, fold r) hmem_yr
                          (fold x') (fold_lt hx') (fold p₀) (fold_lt hp₀)
                        rcases hm with ((h1 | h2) | h3) | ((h4 | h5) | h6)
                        · exact absurd hp₀y₀ h1
                        · exact absurd hx'r h2
                        · exact absurd hu31' h3
                        · exact .inl h4
                        · exact .inr (.inl h5)
                        · exact .inr (.inr h6)
                      rcases hx'_cases with hx'2 | hx'817
                      · have hst := hxq'.trans hstep2
                        rw [shape2 hx' hx'2] at hst
                        have eq := InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ S, r, rfl⟩)) hst
                        injection eq with _ ee₀r
                        rw [ee₀r] at hse₀
                        rcases hinfo with ⟨_, h3⟩ | ⟨_, h6 | h12⟩ | ⟨h11, h7⟩
                        · exact fold3_6_12_not_S_SS hr (.inl h3) hse₀
                        · exact fold3_6_12_not_S_SS hr (.inr (.inl h6)) hse₀
                        · exact fold3_6_12_not_S_SS hr (.inr (.inr h12)) hse₀
                        · rw [A6Close2.shape7 hr h7] at hse₀
                          have eq2 := InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ S, S, rfl⟩)) hse₀
                          injection eq2 with _ ep₀S
                          rw [eu'2, ep₀S] at hu'31
                          have ef : β 0 (fold y₀) = 31 := hu'31
                          rw [h11] at ef; exact absurd ef (by decide)
                      · exact fold8_17_not_S_SS hx' hx'817 (hxq'.trans hstep2)
                    · -- `y₀ = 13`: `x' ∈ {8, 12, 17}`; `8, 17` dead; `12` rigid by `steps_S_x_SSS_SS_eq`!
                      rw [ey13] at eF2
                      injection eF2 with ep' eq'
                      rw [← ep', ← eq'] at hsx'
                      rw [← eq', ← eF1] at hxq'
                      have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                      have hp₀y₀ : β (fold p₀) 13 = 31 := by
                        rw [← hy13]; rw [eu'2] at hu'31; exact hu'31
                      have hfe₀ : fold e₀ = β 2 (fold p₀) := (fold_wsteps hse₀.weak he₀).2.symm
                      have hstep2 : Steps (S ⬝ S ⬝ um₁ ⬝ (S ⬝ S)) (S ⬝ (S ⬝ S) ⬝ e₀) := by
                        rw [he₀1]; exact .step (.S S um₁ (S ⬝ S)) (.refl _)
                      have hx'1 : β (fold x') 1 = β 2 (β 2 (fold p₀)) := by
                        have ef := (fold_wsteps (hxq'.trans hstep2).weak (.app hx' (.app .S .S))).2.symm
                        exact ef.trans (by show β 2 (fold e₀) = β 2 (β 2 (fold p₀)); rw [hfe₀])
                      have hu31' : β (β (β 0 (fold x')) 2) 1 = 31 := by
                        have ef := (fold_wsteps hsx'.weak hu).2
                        rw [hu31] at ef; exact ef
                      have hx'_cases : fold x' = 8 ∨ fold x' = 12 ∨ fold x' = 17 := by
                        have hm := h_f2u13 (fold x') (fold_lt hx') (fold p₀) (fold_lt hp₀)
                        rcases hm with ((h1 | h2) | h3) | ((h4 | h5) | h6)
                        · exact absurd hp₀y₀ h1
                        · exact absurd hx'1 h2
                        · exact absurd hu31' h3
                        · exact .inl h4
                        · exact .inr (.inl h5)
                        · exact .inr (.inr h6)
                      rcases hx'_cases with hx'8 | hx'12 | hx'17
                      · exact fold8_17_not_S_SS hx' (.inl hx'8) (hxq'.trans hstep2)
                      · obtain ⟨z', _, hx'_ss⟩ := steps_of_shape12 hx' hx'12
                        have hx'_ne : x' ≠ S ⬝ S := by intro e; rw [e] at hx'12; exact absurd hx'12 (by decide)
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
                        have eu_eq := steps_S_x_SSS_SS_eq hu hx'_ne hsx'
                        exact hlt_ih hu' hcu' (by
                          rw [eu_eq, eu'2, ep₀1, ey13]
                          show (sz y₁ + (1 + 1)) + ((1 + (1 + 1)) + (1 + 1)) <
                            (((1 + sz x') + (1 + (1 + 1))) + (1 + 1)); omega)
                      · exact fold8_17_not_S_SS hx' (.inr hx'17) (hxq'.trans hstep2)
              · rw [he₀2] at ee₀b
                injection ee₀b with _ eS_SS
                cases eS_SS
        · -- Form 3: `a = S ⬝ (S ⬝ S ⬝ z) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)`, `u' = (z ⬝ (S ⬝ S)) ⬝ y₀`
          -- `a = p ⬝ q` gives `q = S ⬝ S`, `p = S ⬝ (S ⬝ S ⬝ z) ⬝ (S ⬝ (S ⬝ S))`, `x = S ⬝ S`.
          rw [ea3] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rw [← eq] at hxq
          have hx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
          have hy := (steps_pure (.app hx (.app .S .S)) hxq).app_inv.2
          have hSSneS : S ⬝ S ≠ S := fun e => by cases e
          have ex : x = S ⬝ S := xq_SS_is_1 hx (.app .S .S) hy hnx hSSneS hxq
          rw [ex] at hsx
          -- Check if `u = S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ z) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)`:
          -- Actually `sz u' = sz z + 7`, while `S ⬝ (S ⬝ S) ⬝ p ⬝ (S ⬝ S)` has size `sz z + 11`!
          have hsz_x₁ := lemma_SS_sz hx₁ hx₁_ss
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ (S ⬝ x₁ ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) with eu2 | neu2
          · exact hlt_ih hu' hcu' (by
              rw [eu2, eu'3]
              show (sz z + (1 + 1)) + ((1 + (1 + 1)) + (1 + 1)) <
                ((1 + (1 + 1)) + ((1 + sz x₁) + (1 + (1 + 1)))) + (1 + 1); omega)
          · obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
            rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', _, eSSb⟩ | ⟨b', _, eSpb⟩
            · -- `S ⬝ S = b' ⬝ (S ⬝ (S ⬝ S ⬝ z) ⬝ (S ⬝ (S ⬝ S)))` — impossible!
              cases eSSb
            · -- `S ⬝ (S ⬝ S ⬝ z) ⬝ (S ⬝ (S ⬝ S)) = b' ⬝ (S ⬝ S)` — impossible (`S ⬝ (S ⬝ S) ≠ S ⬝ S`)!
              injection eSpb with _ e3
              cases e3

/-- **Combined unconditional `S (S t w) v` obstruction (35 of 38 blocks of `w`)**:
for every closed pure-`S` `t, v, w` with `fold w ∉ {30, 31, 36}`,
`¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v)`. -/
theorem no_S_St_w_v_35 {t v w : Term} (ht : PureS t) (hv : PureS v) (hw : PureS w)
    (hnot : fold w ≠ 30 ∧ fold w ≠ 31 ∧ fold w ≠ 36) :
    ¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v) := by
  by_cases h25 : fold w = 25
  · exact no_S_St_w_v_w25 ht hv hw h25
  · exact no_S_St_w_v_34 ht hv hw ⟨h25, hnot.1, hnot.2.1, hnot.2.2⟩

/-! ## Section 2: Block 21 Structural Collapse & Block 14 Isolation -/

/-- Helper: any Block 21 fixed point `f ⬝ t =_β t` forces `fold t = 31`. -/
theorem fold_t_of_fp_block21 {f t : Term} (hf : PureS f) (ht : PureS t)
    (hf21 : fold f = 21) (hfp : Convertible (f ⬝ t) t) : fold t = 31 := by
  have e := fold_conv (.app hf ht) ht hfp
  have e' : β 21 (fold t) = fold t := by
    change β (fold f) (fold t) = fold t at e; rw [hf21] at e; exact e
  have h : ∀ b, b < 38 → β 21 b = b → b = 31 := by decide
  exact h (fold t) (fold_lt ht) e'

/-- Unconditional kill of Block 21 `(2, 3) = S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S)`. -/
theorem no_fp_block21_2_3 {t : Term} (ht : PureS t) :
    ¬ Convertible ((S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S)) ⬝ t) t := by
  intro hc
  have hf : PureS (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S)) :=
    .app (.app .S (.app .S .S)) (.app (.app .S .S) .S)
  have ht31 : fold t = 31 := fold_t_of_fp_block21 hf ht rfl hc
  have hred : WSteps ((S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S)) ⬝ t)
      (S ⬝ (S ⬝ t ⬝ (S ⬝ t)) ⬝ (t ⬝ (S ⬝ t ⬝ (S ⬝ t)))) :=
    (WSteps.single (.S (S ⬝ S) (S ⬝ S ⬝ S) t)).trans
      ((WSteps.right (S ⬝ S ⬝ t) (.single (.S S S t))).trans
        (.single (.S S t (S ⬝ t ⬝ (S ⬝ t)))))
  have hw27 : fold (S ⬝ t) = 27 := by show β 0 (fold t) = 27; rw [ht31]; rfl
  exact no_S_St_w_v_w27 ht (.app ht (.app (.app .S ht) (.app .S ht))) (.app .S ht) hw27
    (hc.symm.trans (Convertible.of_wsteps hred))

/-- Unconditional kill of Block 21 `(2, 6)`: `f = S ⬝ (S ⬝ S) ⬝ x` with `fold x = 6`. -/
theorem no_fp_block21_2_6 {x t : Term} (hx : PureS x) (ht : PureS t) (hx6 : fold x = 6) :
    ¬ Convertible ((S ⬝ (S ⬝ S) ⬝ x) ⬝ t) t := by
  intro hc
  have hf : PureS (S ⬝ (S ⬝ S) ⬝ x) := .app (.app .S (.app .S .S)) hx
  have hf21 : fold (S ⬝ (S ⬝ S) ⬝ x) = 21 := by show β 2 (fold x) = 21; rw [hx6]; rfl
  have ht31 : fold t = 31 := fold_t_of_fp_block21 hf ht hf21 hc
  have hxss : WSteps x (S ⬝ S ⬝ (S ⬝ S)) := (steps_of_shape6 hx hx6).weak
  have hred : WSteps ((S ⬝ (S ⬝ S) ⬝ x) ⬝ t)
      (S ⬝ (S ⬝ t ⬝ (S ⬝ S ⬝ t)) ⬝ (t ⬝ (S ⬝ t ⬝ (S ⬝ S ⬝ t)))) :=
    (WSteps.single (.S (S ⬝ S) x t)).trans
      ((WSteps.right (S ⬝ S ⬝ t) ((WSteps.left t hxss).trans (.single (.S S (S ⬝ S) t)))).trans
        (.single (.S S t (S ⬝ t ⬝ (S ⬝ S ⬝ t)))))
  have hw12 : fold (S ⬝ S ⬝ t) = 12 := by show β 1 (fold t) = 12; rw [ht31]; rfl
  exact no_S_St_w_v_w12 ht (.app ht (.app (.app .S ht) (.app (.app .S .S) ht)))
    (.app (.app .S .S) ht) hw12 (hc.symm.trans (Convertible.of_wsteps hred))

/-- Unconditional kill of Block 21 `(6, 1)`: `f = x ⬝ (S ⬝ S)` with `fold x = 6`. -/
theorem no_fp_block21_6_1 {x t : Term} (hx : PureS x) (ht : PureS t) (hx6 : fold x = 6) :
    ¬ Convertible ((x ⬝ (S ⬝ S)) ⬝ t) t := by
  intro hc
  have hred : WSteps (x ⬝ (S ⬝ S)) (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S))) :=
    (WSteps.left (S ⬝ S) (steps_of_shape6 hx hx6).weak).trans (.single (.S S (S ⬝ S) (S ⬝ S)))
  exact no_fp_block21_2_6 (.app (.app .S .S) (.app .S .S)) ht rfl
    ((Convertible.of_wsteps (WSteps.left t hred)).symm.trans hc)

/-- Unconditional kill of Block 21 `(16, 0) = (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ S`. -/
theorem no_fp_block21_16_0 {t : Term} (ht : PureS t) :
    ¬ Convertible (((S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ S) ⬝ t) t := by
  intro hc
  have hred : WSteps ((S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ S) (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S))) :=
    (WSteps.single (.S (S ⬝ S ⬝ S) S S)).trans
      ((WSteps.left (S ⬝ S) (.single (.S S S S))).trans (.single (.S S (S ⬝ S) (S ⬝ S))))
  exact no_fp_block21_2_6 (.app (.app .S .S) (.app .S .S)) ht rfl
    ((Convertible.of_wsteps (WSteps.left t hred)).symm.trans hc)

/-- Unified Block 21 `(2, 12)` kill for ALL `y` with `β (fold y) 31 ∉ {30, 31, 36}`
(simultaneously killing `y ∈ {0, 1, 4, 5, 10, 11, 13, 19, 20}` via `no_S_St_w_v_35`!). -/
theorem no_fp_block21_2_12_of_not30_31_36 {x y t : Term} (hx : PureS x) (hy : PureS y) (ht : PureS t)
    (hxy : WSteps x (S ⬝ S ⬝ y)) (hy_ok : β (fold y) 31 ≠ 30 ∧ β (fold y) 31 ≠ 31 ∧ β (fold y) 31 ≠ 36) :
    ¬ Convertible ((S ⬝ (S ⬝ S) ⬝ x) ⬝ t) t := by
  intro hc
  have hx12 : fold x = 12 ∨ fold x = 3 ∨ fold x = 6 := by
    have ef := (fold_wsteps hxy hx).2
    have h1 : ∀ fy, fy < 38 → β 1 fy = 3 ∨ β 1 fy = 6 ∨ β 1 fy = 12 := by decide
    rcases h1 (fold y) (fold_lt hy) with h3 | h6 | h12
    · exact .inr (.inl (ef.symm.trans h3))
    · exact .inr (.inr (ef.symm.trans h6))
    · exact .inl (ef.symm.trans h12)
  rcases hx12 with hx12 | hx3 | hx6
  · have hf21 : fold (S ⬝ (S ⬝ S) ⬝ x) = 21 := by show β 2 (fold x) = 21; rw [hx12]; rfl
    have ht31 : fold t = 31 := fold_t_of_fp_block21 (.app (.app .S (.app .S .S)) hx) ht hf21 hc
    have hred : WSteps ((S ⬝ (S ⬝ S) ⬝ x) ⬝ t)
        (S ⬝ (S ⬝ t ⬝ (y ⬝ t)) ⬝ (t ⬝ (S ⬝ t ⬝ (y ⬝ t)))) :=
      (WSteps.single (.S (S ⬝ S) x t)).trans
        ((WSteps.right (S ⬝ S ⬝ t) ((WSteps.left t hxy).trans (.single (.S S y t)))).trans
          (.single (.S S t (S ⬝ t ⬝ (y ⬝ t)))))
    have hyt : fold (y ⬝ t) = β (fold y) 31 := by show β (fold y) (fold t) = _; rw [ht31]
    exact no_S_St_w_v_35 ht (.app ht (.app (.app .S ht) (.app hy ht))) (.app hy ht)
      ⟨by rw [hyt]; exact hy_ok.1, by rw [hyt]; exact hy_ok.2.1, by rw [hyt]; exact hy_ok.2.2⟩
      (hc.symm.trans (Convertible.of_wsteps hred))
  · rw [shape3 hx hx3] at hc; exact no_fp_block21_2_3 ht hc
  · exact no_fp_block21_2_6 hx ht hx6 hc

/-- **Block 21 Structural Collapse (`no_fp_block21_restricts_y`)**:
any closed pure-`S` fixed point `f ⬝ t =_β t` with `fold f = 21` MUST be of the form
`f = S ⬝ (S ⬝ S) ⬝ x` with `fold x = 12`, `Steps x (S ⬝ S ⬝ y)`, and `β (fold y) 31 ∈ {30, 31, 36}`! -/
theorem no_fp_block21_restricts_y {f t : Term} (hf : PureS f) (ht : PureS t)
    (hf21 : fold f = 21) (hfp : Convertible (f ⬝ t) t) :
    ∃ x y, PureS x ∧ PureS y ∧ f = S ⬝ (S ⬝ S) ⬝ x ∧ fold x = 12 ∧
      Steps x (S ⬝ S ⬝ y) ∧ (β (fold y) 31 = 30 ∨ β (fold y) 31 = 31 ∨ β (fold y) 31 = 36) := by
  have hb := w25CertB_eq
  simp only [w25CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases hf with
  | S => exact absurd hf21 (by decide)
  | @app u v hu hv =>
    have hcases := (hb.1.1.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn hf21)
    rcases hcases with ((((⟨h2, h3⟩ | ⟨h2, h6⟩) | ⟨h2, h12⟩) | ⟨h6, h1⟩) | ⟨h16, h0⟩)
    · rw [shape2 hu h2, shape3 hv h3] at hfp
      exact (no_fp_block21_2_3 ht hfp).elim
    · rw [shape2 hu h2] at hfp
      exact (no_fp_block21_2_6 hv ht h6 hfp).elim
    · obtain ⟨y, hy, hxy⟩ := steps_of_shape12 hv h12
      rw [shape2 hu h2] at hfp
      have h303136 : β (fold y) 31 = 30 ∨ β (fold y) 31 = 31 ∨ β (fold y) 31 = 36 := by
        rcases Decidable.em (β (fold y) 31 = 30) with h30 | hne30
        · exact .inl h30
        · rcases Decidable.em (β (fold y) 31 = 31) with h31 | hne31
          · exact .inr (.inl h31)
          · rcases Decidable.em (β (fold y) 31 = 36) with h36 | hne36
            · exact .inr (.inr h36)
            · exact (no_fp_block21_2_12_of_not30_31_36 hv hy ht hxy.weak ⟨hne30, hne31, hne36⟩ hfp).elim
      exact ⟨v, y, hv, hy, by rw [shape2 hu h2], h12, hxy, h303136⟩
    · rw [shape1 hv h1] at hfp
      exact (no_fp_block21_6_1 hu ht h6 hfp).elim
    · rw [A6Wrap.shape16 hu h16, (fold_eq_zero hv).mp h0] at hfp
      exact (no_fp_block21_16_0 ht hfp).elim

/-- **Block 14 Isolation (`no_fp_block14_restricts_to_80`)**:
eliminates 3 of the 4 pairs of Block 14 (`(2, 2)`, `(3, 1)`, `(7, 0)`) unconditionally,
proving that ANY Block 14 fixed point `f ⬝ t =_β t` MUST have `f = S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S`! -/
theorem no_fp_block14_restricts_to_80 {f t : Term} (hf : PureS f) (ht : PureS t)
    (hf14 : fold f = 14) (hfp : Convertible (f ⬝ t) t) :
    f = S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S := by
  have hb := w25CertB_eq
  simp only [w25CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases hf with
  | S => exact absurd hf14 (by decide)
  | @app u v hu hv =>
    have hcases := (hb.1.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn hf14)
    have h22_dead : ¬ Convertible ((S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ t) t :=
      no_fp_S_SS_Sc_norm (.app .S .S)
        ⟨S ⬝ S, .refl _, fun _ h => by cases h with | left _ h1 => cases h1 | right _ h2 => cases h2⟩ ht
    rcases hcases with (((⟨h2, h2'⟩ | ⟨h3, h1⟩) | ⟨h7, h0⟩) | ⟨h8, h0⟩)
    · rw [shape2 hu h2, shape2 hv h2'] at hfp
      exact (h22_dead hfp).elim
    · rw [shape3 hu h3, shape1 hv h1] at hfp
      have hred : WSteps (S ⬝ S ⬝ S ⬝ (S ⬝ S)) (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) :=
        .single (.S S S (S ⬝ S))
      exact (h22_dead ((Convertible.of_wsteps (WSteps.left t hred)).symm.trans hfp)).elim
    · rw [A6Close2.shape7 hu h7, (fold_eq_zero hv).mp h0] at hfp
      have hred : WSteps (S ⬝ (S ⬝ S) ⬝ S ⬝ S) (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) :=
        (WSteps.single (.S (S ⬝ S) S S)).trans (.single (.S S S (S ⬝ S)))
      exact (h22_dead ((Convertible.of_wsteps (WSteps.left t hred)).symm.trans hfp)).elim
    · rw [shape8 hu h8, (fold_eq_zero hv).mp h0]

/-! ## Section 3: Wall 3 — Diagonal `p ⬝ p ≠_β p` Against Exponential Doublers (`e9`, `e10`) & Summary -/

/-- No diagonal fixed point `p ⬝ p =_β p` is convertible to the 9-leaf exponential doubler `e9`. -/
theorem diag_fp_not_conv_e9 {p : Term} (hp : PureS p) (hfp : Convertible (p ⬝ p) p) :
    ¬ Convertible e9 p := by
  intro hce
  have h1 : treeToothFold? 20 [1] e9 = some 31 := by decide +kernel
  have h36 := diag_fp_treeToothFold?_eq_36 hp hfp [1] 20 31 e9_pure hce h1
  exact absurd h36 (by decide)

/-- No diagonal fixed point `p ⬝ p =_β p` is convertible to the 10-leaf exponential doubler `e10`. -/
theorem diag_fp_not_conv_e10 {p : Term} (hp : PureS p) (hfp : Convertible (p ⬝ p) p) :
    ¬ Convertible e10 p := by
  intro hce
  have h1 : treeToothFold? 20 [0] e10 = some 31 := by decide +kernel
  have h36 := diag_fp_treeToothFold?_eq_36 hp hfp [0] 20 31 e10_pure hce h1
  exact absurd h36 (by decide)

/-- **A6 Wall 2 Closure Summary**:
1. `no_S_St_w_v_35`: unconditional `¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v)` for **35 of 38** blocks of `w`
   (all except `{30, 31, 36}`, adding `fold w = 25` via `no_S_St_w_v_w25`).
2. `no_fp_block21_restricts_y`: reduces all of Block 21 to `f = S ⬝ (S ⬝ S) ⬝ x` (`fold x = 12`,
   `Steps x (S ⬝ S ⬝ y)`, `β (fold y) 31 ∈ {30, 31, 36}`).
3. `no_fp_block14_restricts_to_80`: isolates the single 6-leaf literal term `S (S (S (S S))) S` as
   the sole remaining candidate in all of Block 14.
4. `diag_fp_not_conv_e9` & `diag_fp_not_conv_e10`: neither `e9` nor `e10` is convertible to any
   diagonal fixed point `p ⬝ p =_β p`. -/
theorem a6Wall2Close_summary :
    (∀ t v w, PureS t → PureS v → PureS w →
      fold w ≠ 30 ∧ fold w ≠ 31 ∧ fold w ≠ 36 → ¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v)) ∧
    (∀ f t, PureS f → PureS t → fold f = 21 → Convertible (f ⬝ t) t →
      ∃ x y, PureS x ∧ PureS y ∧ f = S ⬝ (S ⬝ S) ⬝ x ∧ fold x = 12 ∧
        Steps x (S ⬝ S ⬝ y) ∧ (β (fold y) 31 = 30 ∨ β (fold y) 31 = 31 ∨ β (fold y) 31 = 36)) ∧
    (∀ f t, PureS f → PureS t → fold f = 14 → Convertible (f ⬝ t) t →
      f = S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ∧
    (∀ p, PureS p → Convertible (p ⬝ p) p → ¬ Convertible e9 p ∧ ¬ Convertible e10 p) :=
  ⟨fun _ _ _ ht hv hw hnot => no_S_St_w_v_35 ht hv hw hnot,
   fun _ _ hf ht h21 hfp => no_fp_block21_restricts_y hf ht h21 hfp,
   fun _ _ hf ht h14 hfp => no_fp_block14_restricts_to_80 hf ht h14 hfp,
   fun _ hp hfp => ⟨diag_fp_not_conv_e9 hp hfp, diag_fp_not_conv_e10 hp hfp⟩⟩

end A6Wall2Close
