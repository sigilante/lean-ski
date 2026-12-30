import Ski.ClassicOpen2
open Term

/-!
# Open Question A6 Wrap-Up: `S (S t w) v` to 34/38 (`w = 34`), Block 21/12 Expansions, & Block 16/24 Period-2 Tooth Obstruction to Size `≤ 10`

This module extends `Ski.ClassicOpen2` (#233), `Ski.A6Wall2Diag` (#230), `Ski.A6Close2` (#224),
and `Ski.A6Close` (#193) across all three remaining walls of Open Question A6
(`∀ f t, PureS f → PureS t → ¬ Convertible (f ⬝ t) t`):

1. **Wall 2 — Unconditional `no_S_St_w_v_w34` → 34/38 Blocks (`no_S_St_w_v_34`) & Block 21
   `y ∈ {19, 20}`**:
   * `steps_SS_Sr_eq`: general 0-step rigidity `r ≠ S → Steps um (S ⬝ S ⬝ (S ⬝ r)) → um = S ⬝ S ⬝ (S ⬝ r)`
     (via `Ncfp.ss_link`, generalizing `ClassicOpen2.steps_SS_S4_eq`).
   * `no_S_St_w_v_w34`: for all closed pure-`S` `t, v, w` with `fold w = 34` (normalizing or not,
     hnf-less or not), `¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v)`.
   * `no_S_St_w_v_34`: covers **34 of 38 blocks of `w`** unconditionally (all except `{25, 30, 31, 36}`).
   * `no_fp_block21_y19` & `no_fp_block21_y20`: eliminate `fold y ∈ {19, 20}` from Block 21's
     remaining `f = S ⬝ (S ⬝ S) ⬝ x` (`x →* S ⬝ S ⬝ y`) case.

2. **Wall 1 — Block 12 (`f →* S ⬝ S ⬝ y`) Expansion to 11 Normalizing `y`-Blocks**:
   * `no_fp_SS_y10_norm` (and unconditional `no_fp_SS_y10_r6`) & `no_fp_SS_y20_norm` (and
     unconditional `no_fp_SS_y20_r16`), assembled into `no_fp_SS_dead_y_norm11` covering all **11**
     normalizing `y`-blocks `{0, 1, 2, 4, 5, 8, 10, 11, 17, 19, 20}`.

3. **Wall 3 — Block 16 (`S (S S S) S`) & Block 24 (`S (S S S) (S S)`) Period-2 Tooth Obstruction
   & Exhaustive Size-`≤ 10` Closure**:
   * `block16_toothFold?_spec` & `block24_toothFold?_spec`: any A6 fixed point `f ⬝ t =_β t` for
     Block 16 (`fold f = 16`) or Block 24 (`fold f = 24`) must have `fold t = 36` and period-2
     spine tooth folds `(31, 27, 31, 27, ...)` (Block 16) or `(31, 12, 31, 12, ...)` (Block 24).
   * `block16_not_conv_of_sz_le_10` & `block24_not_conv_of_sz_le_10`: kernel-verified over all
     **6,918** closed pure-`S` terms of size `≤ 10` (all 892 `fold = 36` terms of sizes 8–10) —
     no fixed point of Block 16 or Block 24 is convertible to ANY closed pure-`S` term of size `≤ 10`.
-/

namespace A6Wrap
open HnfS HeadRec Conv Ncfp PointwiseFixedPoint A6Frontier A6Close A6Walls
open ClassicOpen A6Close2 A6Wall2Diag SDynamicsSharp ClassicOpen2
open BExp (shape1 shape3 shape6 shape12)

/-! ## Section 1: Unconditional `no_S_St_w_v_w34` → 34/38 Blocks & Block 21 `y = 19, 20` -/

/-- Finite certificates for `shape20_head`, `shape10_head`, `shape16`, `shape24`, and
`no_S_St_w_v_w34` (`fold w = 34`). -/
def w34CertB : Bool :=
  -- 1. Shapes 20, 10, 16, 24
  (r38.all fun u => r38.all fun v => (β u v != 20) || (u == 0 && (v == 16 || v == 26))) &&
  (r38.all fun u => r38.all fun v => (β u v != 10) || (u == 0 && (v == 6 || v == 12))) &&
  (r38.all fun u => r38.all fun v => (β u v != 16) || (u == 5 && v == 0)) &&
  (r38.all fun u => r38.all fun v => (β u v != 24) || (u == 5 && v == 1)) &&
  -- 2. ft: β (β 0 (β (β 0 ft) 34)) fv = ft → ft = 31
  (r38.all fun ft => r38.all fun fv => (β (β 0 (β (β 0 ft) 34)) fv != ft) || (ft == 31)) &&
  -- 3. y₀: β y₀ 31 = 34 → y₀ = 19 ∨ y₀ = 20
  (r38.all fun y₀ => (β y₀ 31 != 34) || (y₀ == 19 || y₀ == 20)) &&
  -- 4. x₀ ≠ 0, q: β x₀ q = 12 → x₀ = 1 ∨ q = 0
  (r38.all fun x₀ => r38.all fun q => (x₀ == 0) || (β x₀ q != 12) || (x₀ == 1 || q == 0)) &&
  -- 5. Form 0 P3: β b' 27 = 34 → b' = 19 ∨ b' = 20
  (r38.all fun b' => (β b' 27 != 34) || (b' == 19 || b' == 20)) &&
  -- 6. Form 0 P3: β x' 31 = 22 → x' = 4
  (r38.all fun x' => (β x' 31 != 22) || (x' == 4)) &&
  -- 7. Form 1 P3 lr2: y₀ ∈ {19, 20} ∧ β b' 12 = 31 ∧ β x' y₀ = β 4 b' ∧ β (β (β 0 x') 1) y₀ = 31 → x' = 4
  ([19, 20].all fun y₀ => r38.all fun x' => r38.all fun b' =>
    (β b' 12 != 31) || (β x' y₀ != β 4 b') || (β (β (β 0 x') 1) y₀ != 31) || (x' == 4)) &&
  -- 8. Form 2a lr2 (in a): (y₀, r) ∈ {(19, 15), (20, 16), (20, 26)} ∧ β p y₀ = 31 ∧ β x₁ r = β 2 p ∧
  --    β (β (β 0 x₁) 0) r = 31 → x₁ ∈ {2, 8, 17}
  ([(19, 15), (20, 16), (20, 26)].all fun yr => r38.all fun x₁ => r38.all fun p =>
    (β p yr.1 != 31) || (β x₁ yr.2 != β 2 p) || (β (β (β 0 x₁) 0) yr.2 != 31) ||
    (x₁ == 2 || x₁ == 8 || x₁ == 17)) &&
  -- 9. Form 2a u-step P3-2 lr2: (y₀, r) ∈ {(19, 15), (20, 16), (20, 26)} ∧ β p y₀ = 31 ∧
  --    β x' r = β 2 (β 2 p) ∧ β (β (β 0 x') 0) r = 31 → x' ∈ {2, 8, 17}
  ([(19, 15), (20, 16), (20, 26)].all fun yr => r38.all fun x' => r38.all fun p =>
    (β p yr.1 != 31) || (β x' yr.2 != β 2 (β 2 p)) || (β (β (β 0 x') 0) yr.2 != 31) ||
    (x' == 2 || x' == 8 || x' == 17))

theorem w34CertB_eq : w34CertB = true := by decide +kernel

/-- General 0-step rigidity: for any `r ≠ S`, `Steps um (S ⬝ S ⬝ (S ⬝ r))` implies
`um = S ⬝ S ⬝ (S ⬝ r)` (via `Ncfp.ss_link`). -/
theorem steps_SS_Sr_eq {um r : Term} (hum : PureS um) (hrS : r ≠ S)
    (hs : Steps um (S ⬝ S ⬝ (S ⬝ r))) : um = S ⬝ S ⬝ (S ⬝ r) := by
  rcases Decidable.em (um = S ⬝ S ⬝ (S ⬝ r)) with rfl | hne
  · rfl
  · exfalso
    obtain ⟨_, _, _, e2, _⟩ := ss_link hum (plus_of_steps_ne hs hne)
    injection e2 with _ erS
    exact hrS erS

theorem shape20_head {y : Term} (hy : PureS y) (h20 : fold y = 20) :
    ∃ r, PureS r ∧ y = S ⬝ r ∧ (fold r = 16 ∨ fold r = 26) := by
  have hb := w34CertB_eq
  simp only [w34CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases hy with
  | S => exact absurd h20 (by decide)
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ := (hb.1.1.1.1.1.1.1.1.1.1.1 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn h20)
    exact ⟨v, hv, by rw [(fold_eq_zero hu).mp eu], ev⟩

theorem shape10_head {y : Term} (hy : PureS y) (h10 : fold y = 10) :
    ∃ r, PureS r ∧ y = S ⬝ r ∧ (fold r = 6 ∨ fold r = 12) := by
  have hb := w34CertB_eq
  simp only [w34CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases hy with
  | S => exact absurd h10 (by decide)
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ := (hb.1.1.1.1.1.1.1.1.1.1.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn h10)
    exact ⟨v, hv, by rw [(fold_eq_zero hu).mp eu], ev⟩

theorem shape16 {f : Term} (hf : PureS f) (h16 : fold f = 16) :
    f = S ⬝ (S ⬝ S ⬝ S) ⬝ S := by
  have hb := w34CertB_eq
  simp only [w34CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases hf with
  | S => exact absurd h16 (by decide)
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ := (hb.1.1.1.1.1.1.1.1.1.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn h16)
    rw [shape5 hu eu, (fold_eq_zero hv).mp ev]

theorem shape24 {f : Term} (hf : PureS f) (h24 : fold f = 24) :
    f = S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S) := by
  have hb := w34CertB_eq
  simp only [w34CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases hf with
  | S => exact absurd h24 (by decide)
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ := (hb.1.1.1.1.1.1.1.1.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn h24)
    rw [shape5 hu eu, shape1 hv ev]

/-- Helper: no `x` with `fold x ∈ {8, 17}` satisfies `Steps (x ⬝ r) (S ⬝ (S ⬝ S) ⬝ p)`. -/
theorem fold8_17_not_S_SS {x r p : Term} (hx : PureS x)
    (h : fold x = 8 ∨ fold x = 17)
    (hs : Steps (x ⬝ r) (S ⬝ (S ⬝ S) ⬝ p)) : False := by
  rcases h with h8 | h17
  · rw [shape8 hx h8] at hs
    have eq := InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) hs
    injection eq with eq1 _
    injection eq1 with _ eq2
    injection eq2 with _ eq3
    cases eq3
  · obtain ⟨r', _, ex⟩ := shape17_head hx h17
    rw [ex] at hs h17
    have eq := InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) hs
    injection eq with eq1 _
    injection eq1 with _ eq2
    rw [← eq2] at h17
    exact absurd h17 (by decide)

/-- Helper: no `r` with `fold r ∈ {15, 16, 26}` satisfies `Steps r (S ⬝ (S ⬝ S) ⬝ p)`. -/
theorem fold15_16_26_not_S_SS {r p : Term} (hr : PureS r)
    (h : fold r = 15 ∨ fold r = 16 ∨ fold r = 26)
    (hs : Steps r (S ⬝ (S ⬝ S) ⬝ p)) : False := by
  rcases h with h15 | h16 | h26
  · rw [shape15 hr h15] at hs
    have eq := InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) hs
    injection eq with eq1 _
    injection eq1 with _ eq2
    injection eq2 with _ eq3
    cases eq3
  · rw [shape16 hr h16] at hs
    have eq := InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) hs
    injection eq with eq1 _
    injection eq1 with _ eq2
    injection eq2 with eq3 _
    cases eq3
  · obtain ⟨x, _, er, hx⟩ := shape26 hr h26
    rw [er] at hs
    have eq := InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) hs
    injection eq with eq1 _
    injection eq1 with _ eq2
    rw [← eq2] at hx
    rcases hx with hx6 | hx12
    · exact absurd hx6 (by decide)
    · exact absurd hx12 (by decide)

/-- **Unconditional `S (S t w) v` obstruction for `fold w = 34`**:
for all closed pure-`S` `t, v, w` with `fold w = 34` (normalizing or not, hnf-less or not),
`¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v)`. -/
theorem no_S_St_w_v_w34 {t v w : Term} (ht : PureS t) (hv : PureS v) (hw : PureS w)
    (hw34 : fold w = 34) : ¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v) := by
  intro hfp
  have hcert := w34CertB_eq
  simp only [w34CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hcert
  have h_ft    := hcert.1.1.1.1.1.1.1.2
  have h_y0    := hcert.1.1.1.1.1.1.2
  have h_x0q   := hcert.1.1.1.1.1.2
  have h_p3b   := hcert.1.1.1.1.2
  have h_p3x   := hcert.1.1.1.2
  have h_f1lr2 := hcert.1.1.2
  have h_f2a   := hcert.1.2
  have h_f2u   := hcert.2
  have ht31 : fold t = 31 := by
    have ef : fold t = β (β 0 (β (β 0 (fold t)) 34)) (fold v) := by
      have e := fold_conv ht (.app (.app .S (.app (.app .S ht) hw)) hv) hfp
      show fold t = β (β 0 (β (β 0 (fold t)) 34)) (fold v)
      rw [← hw34]; exact e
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
    have hw'34 : fold w' = 34 := (fold_conv hw' hw hcw').trans hw34
    have hu'neS : u' ≠ S := by intro e; rw [e] at hu'31; exact absurd hu'31 (by decide)
    have hw'neS : w' ≠ S := by intro e; rw [e] at hw'34; exact absurd hw'34 (by decide)
    have ha31 : fold a = 31 := by
      have ef := (fold_wsteps hsa.weak ha).2
      have hf : fold (S ⬝ u' ⬝ w') = 31 := by
        show β (β 0 (fold u')) (fold w') = 31; rw [hu'31, hw'34]; rfl
      exact ef.symm.trans hf
    have y0_decompose : ∀ {y₀ : Term}, PureS y₀ → fold y₀ = 19 ∨ fold y₀ = 20 →
        ∃ r, PureS r ∧ y₀ = S ⬝ r ∧ r ≠ S ∧
          ((fold y₀ = 19 ∧ fold r = 15) ∨ (fold y₀ = 20 ∧ (fold r = 16 ∨ fold r = 26))) := by
      intro y₀ hy₀ h1920
      rcases h1920 with h19 | h20
      · have ey := shape19 hy₀ h19
        refine ⟨S ⬝ (S ⬝ (S ⬝ S)) ⬝ S,
          .app (.app .S (.app .S (.app .S .S))) .S, ey, ?_, .inl ⟨h19, rfl⟩⟩
        intro h; cases h
      · obtain ⟨r, hr, ey, hr1626⟩ := shape20_head hy₀ h20
        have hrS : r ≠ S := by
          intro e; rw [e] at hr1626
          rcases hr1626 with h16 | h26
          · exact absurd h16 (by decide)
          · exact absurd h26 (by decide)
        exact ⟨r, hr, ey, hrS, .inr ⟨h20, hr1626⟩⟩
    have h_a_forms :
        (a = S ⬝ u' ⬝ w') ∨
        (∃ y₀ r, PureS y₀ ∧ PureS r ∧ y₀ = S ⬝ r ∧ r ≠ S ∧
          ((fold y₀ = 19 ∧ fold r = 15) ∨ (fold y₀ = 20 ∧ (fold r = 16 ∨ fold r = 26))) ∧
          a = (S ⬝ S ⬝ y₀) ⬝ u' ∧ w' = y₀ ⬝ u') ∨
        (∃ e₀ p y₀ r, PureS e₀ ∧ PureS p ∧ PureS y₀ ∧ PureS r ∧ y₀ = S ⬝ r ∧ r ≠ S ∧
          ((fold y₀ = 19 ∧ fold r = 15) ∨ (fold y₀ = 20 ∧ (fold r = 16 ∨ fold r = 26))) ∧
          a = e₀ ⬝ y₀ ∧ Steps e₀ (S ⬝ (S ⬝ S) ⬝ p) ∧ u' = p ⬝ y₀) := by
      rcases Decidable.em (a = S ⬝ u' ⬝ w') with e | ne
      · exact .inl e
      · obtain ⟨y₀, ew', _, hTDa⟩ := lemma_TD ha (plus_of_steps_ne hsa ne)
        rcases hTDa with ⟨um, ea, hss⟩ | ⟨x₀, p, q, hsx₀, hnx₀, epq, hxq₀⟩
        · have hum : PureS um := by rw [ea] at ha; exact ha.app_inv.1
          have hy₀ : PureS y₀ := (steps_pure hum hss).app_inv.2
          have hy₀1920 : fold y₀ = 19 ∨ fold y₀ = 20 := by
            have e : β (fold y₀) 31 = 34 := by rw [← hu'31]; rw [ew'] at hw'34; exact hw'34
            exact (h_y0 (fold y₀) (fold_lt hy₀)).resolve_left (fun hn => hn e)
          obtain ⟨r, hr, ey₀, hrS, hinfo⟩ := y0_decompose hy₀ hy₀1920
          rw [ey₀] at hss
          have eum := steps_SS_Sr_eq hum hrS hss
          rw [← ey₀] at eum
          rw [eum] at ea
          exact .inr (.inl ⟨y₀, r, hy₀, hr, ey₀, hrS, hinfo, ea, ew'⟩)
        · have hpx₀ := steps_pure ha hsx₀
          have hx₀ := hpx₀.app_inv.1.app_inv.1.app_inv.2
          have hp := hpx₀.app_inv.1.app_inv.2
          have hq := hpx₀.app_inv.2
          have hy₀ : PureS y₀ := (steps_pure (.app hx₀ hq) hxq₀).app_inv.2
          have hy₀1920 : fold y₀ = 19 ∨ fold y₀ = 20 := by
            have e : β (fold y₀) 31 = 34 := by rw [← hu'31]; rw [ew'] at hw'34; exact hw'34
            exact (h_y0 (fold y₀) (fold_lt hy₀)).resolve_left (fun hn => hn e)
          obtain ⟨r, hr, ey₀, hrS, hinfo⟩ := y0_decompose hy₀ hy₀1920
          have hx₀ne0 : fold x₀ ≠ 0 := fun h0 => hnx₀ ((fold_eq_zero hx₀).mp h0)
          have h1y0 : β 1 (fold y₀) = 12 := by
            rcases hy₀1920 with h19 | h20
            · rw [h19]; rfl
            · rw [h20]; rfl
          have hx₀q12 : β (fold x₀) (fold q) = 12 := by
            have ef := (fold_wsteps hxq₀.weak (.app hx₀ hq)).2.symm
            exact ef.trans h1y0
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
            · exact .inr (.inr ⟨S ⬝ (S ⬝ S) ⬝ p, p, y₀, r,
                .app (.app .S (.app .S .S)) hp, hp, hy₀, hr, ey₀, hrS, hinfo, rfl, .refl _, epq⟩)
            · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx₀ hne2
              obtain ⟨e₀, l₀, ee₀⟩ := step_app s0
              rcases last_root hsx₀ ee₀ ha with ⟨_, eF, hsu₀⟩ | ⟨x₁, p₁, q₁, _, hsx₁, eF, hxq₁⟩
              · injection eF with eF1 eF2
                rw [← eF1] at hsu₀
                rw [← eF2] at ee₀
                have he₀ : PureS e₀ := by rw [ee₀] at ha; exact ha.app_inv.1
                exact .inr (.inr ⟨e₀, p, y₀, r, he₀, hp, hy₀, hr, ey₀, hrS, hinfo, ee₀, hsu₀, epq⟩)
              · exfalso
                injection eF with eF1 eF2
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
                  have hmem_yr : (fold y₀, fold r) ∈ [(19, 15), (20, 16), (20, 26)] := by
                    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
                    rcases hinfo with ⟨hy19, hr15⟩ | ⟨hy20, hr16 | hr26⟩
                    · exact .inl ⟨hy19, hr15⟩
                    · exact .inr (.inl ⟨hy20, hr16⟩)
                    · exact .inr (.inr ⟨hy20, hr26⟩)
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
                  rw [erp] at hpy₀ epq
                  rcases hinfo with ⟨hy19, hr15⟩ | ⟨hy20, hr16 | hr26⟩
                  · -- `y₀ = 19, r = 15`: `u' = r ⬝ (S ⬝ r)` has first HNF2 arg `y₀ ⬝ (S ⬝ y₀)` of fold `34 ≠ 31 = fold a`!
                    have er15 : r = S ⬝ (S ⬝ (S ⬝ S)) ⬝ S := shape15 hr hr15
                    have hu'_red : Steps u'
                        (S ⬝ (y₀ ⬝ (S ⬝ y₀)) ⬝ ((S ⬝ y₀) ⬝ (y₀ ⬝ (S ⬝ y₀)))) := by
                      rw [epq, er15]
                      exact .step (.S (S ⬝ (S ⬝ S)) S y₀)
                        (.step (.S (S ⬝ S) y₀ (S ⬝ y₀))
                          (.step (.S S (S ⬝ y₀) (y₀ ⬝ (S ⬝ y₀))) (.refl _)))
                    have hcu'_u : Convertible u' (S ⬝ a ⬝ b) :=
                      (hcu'.trans hcu.symm).trans (Convertible.of_wsteps hs.weak)
                    obtain ⟨a', b', hsa', hca', _⟩ := hnf2_conv hu' ha
                      (steps_pure hu hs).app_inv.2 hcu'_u
                    have eq_hnf : S ⬝ a' ⬝ b' =
                        S ⬝ (y₀ ⬝ (S ⬝ y₀)) ⬝ ((S ⬝ y₀) ⬝ (y₀ ⬝ (S ⬝ y₀))) := by
                      rcases InfNF.steps_cmp hsa' hu'_red with h1 | h1
                      · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
                      · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
                    injection eq_hnf with eq_l _
                    injection eq_l with _ ea'
                    have ha' := (steps_pure hu' hsa').app_inv.1.app_inv.2
                    have hfa' : fold a' = 31 := (fold_conv ha' ha hca').trans ha31
                    rw [ea'] at hfa'
                    have hf34 : fold (y₀ ⬝ (S ⬝ y₀)) = 34 := by
                      show β (fold y₀) (β 0 (fold y₀)) = 34
                      rw [hy19]; rfl
                    rw [hf34] at hfa'
                    exact absurd hfa' (by decide)
                  · rw [hr16, hy20] at hpy₀; exact absurd hpy₀ (by decide)
                  · rw [hr26, hy20] at hpy₀; exact absurd hpy₀ (by decide)
                · exact fold8_17_not_S_SS hx₁ hx₁817 hxq₁
          · exfalso
            rw [(fold_eq_zero hq).mp hq0, ey₀] at hxq₀
            have eq := steps_SS_Sr_eq (.app hx₀ .S) hrS hxq₀
            injection eq with _ eS
            cases eS
    have hsz_a : sz u' + 2 ≤ sz a := by
      rcases h_a_forms with rfl | ⟨y₀, r, _, _, _, _, _, rfl, _⟩ |
          ⟨e₀, p, y₀, r, he₀, _, _, _, _, _, _, rfl, hse₀, rfl⟩
      · have := sz_pos w'; show sz u' + 2 ≤ (1 + sz u') + sz w'; omega
      · have := sz_pos y₀; show sz u' + 2 ≤ ((1 + 1) + sz y₀) + sz u'; omega
      · have hsz_e₀ := lemma_S_SS_sz he₀ hse₀
        show (sz p + sz y₀) + 2 ≤ sz e₀ + sz y₀; omega
    rcases Decidable.em (u = S ⬝ a ⬝ b) with eu | neu
    · exact hlt_ih hu' hcu' (by rw [eu]; have : sz (S ⬝ a ⬝ b) = (1 + sz a) + sz b := rfl; have := sz_pos b; omega)
    · obtain ⟨y, _, _, hTD⟩ := lemma_TD hu (plus_of_steps_ne hs neu)
      rcases hTD with ⟨um, eum, _⟩ | ⟨x, p, q, hsx, hnx, epq, hxq⟩
      · exact hlt_ih hu' hcu' (by rw [eum]; have : sz (um ⬝ a) = sz um + sz a := rfl; have := sz_pos um; omega)
      · rcases h_a_forms with ea0 |
            ⟨y₀, r, hy₀, hr, ey₀, hrS, hinfo, ea1, _⟩ |
            ⟨e₀, p₀, y₀, r, he₀, hp₀, hy₀, hr, ey₀, hrS, hinfo, ea2, hse₀, eu'2⟩
        · -- Form 0: `a = S ⬝ u' ⬝ w'`, `p = S ⬝ u'`, `q = w'`, `x = S ⬝ S`.
          rw [ea0] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rw [← eq] at hxq
          have hx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
          have hy := (steps_pure (.app hx hw') hxq).app_inv.2
          have ex : x = S ⬝ S := xq_SS_is_1 hx hw' hy hnx hw'neS hxq
          rw [ex] at hsx
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ (S ⬝ u') ⬝ w') with eu2 | neu2
          · exact hlt_ih hu' hcu' (by rw [eu2]; have := sz_pos w'; show sz u' < ((1 + (1 + 1)) + (1 + sz u')) + sz w'; omega)
          · obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
            rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', eF, ew'b⟩ | ⟨b', _, eSu'⟩
            · rw [eF] at hsF
              rcases Decidable.em (u = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' ⬝ (S ⬝ u')) with euF | neuF
              · exact hlt_ih hu' hcu' (by rw [euF]; have := sz_pos b'; show sz u' < ((1 + (1 + (1 + 1))) + sz b') + (1 + sz u'); omega)
              · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsF neuF
                obtain ⟨e₁, l₁, eu₁⟩ := step_app s0
                rcases last_root hsF eu₁ hu with ⟨_, eF', _⟩ | ⟨x', p', q', _, hsx', eF', hxq'⟩
                · injection eF' with _ eF2
                  rw [← eF2] at eu₁
                  exact hlt_ih hu' hcu' (by rw [eu₁]; have := sz_pos e₁; show sz u' < sz e₁ + (1 + sz u'); omega)
                · injection eF' with eF1 eF2
                  injection eF2 with ep' eq'
                  rw [← ep', ← eq'] at hsx'
                  rw [← eq', ← eF1] at hxq'
                  have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                  have hb' := (steps_pure (.app hx' hu') hxq').app_inv.2
                  have hb'1920 : fold b' = 19 ∨ fold b' = 20 := by
                    have e : β (fold b') 27 = 34 := by
                      have ef : fold (b' ⬝ (S ⬝ u')) = 34 := ew'b ▸ hw'34
                      have ef' : β (fold b') (β 0 (fold u')) = 34 := ef
                      rw [hu'31] at ef'; exact ef'
                    exact (h_p3b (fold b') (fold_lt hb')).resolve_left (fun hn => hn e)
                  have h4b' : β 4 (fold b') = 22 := by
                    rcases hb'1920 with h19 | h20
                    · rw [h19]; rfl
                    · rw [h20]; rfl
                  have hx'22 : β (fold x') 31 = 22 := by
                    have ef := (fold_wsteps hxq'.weak (.app hx' hu')).2.symm
                    show β (fold x') 31 = 22
                    rw [← hu'31]; exact ef.trans h4b'
                  have hx'4 : fold x' = 4 :=
                    (h_p3x (fold x') (fold_lt hx')).resolve_left (fun hn => hn hx'22)
                  rw [shape4 hx' hx'4] at hxq'
                  have eq := InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ (S ⬝ S), u', rfl⟩)) hxq'
                  injection eq with _ eu'b'
                  rw [← eu'b'] at hu'31
                  rcases hb'1920 with h19 | h20
                  · rw [h19] at hu'31; exact absurd hu'31 (by decide)
                  · rw [h20] at hu'31; exact absurd hu'31 (by decide)
            · injection eSu' with _ eu'SS
              rw [eu'SS] at hu'31
              exact absurd hu'31 (by decide)
        · -- Form 1: `a = (S ⬝ S ⬝ y₀) ⬝ u'`, `p = S ⬝ S ⬝ y₀`, `q = u'`, `x = S ⬝ S`.
          rw [ea1] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rw [← eq] at hxq
          have hx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
          have hy := (steps_pure (.app hx hu') hxq).app_inv.2
          have ex : x = S ⬝ S := xq_SS_is_1 hx hu' hy hnx hu'neS hxq
          rw [ex] at hsx
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ y₀) ⬝ u') with eu2 | neu2
          · exact hlt_ih hu' hcu' (by rw [eu2]; exact sz_arg_lt _ u')
          · obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
            rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', eF, eu'b⟩ | ⟨b', _, eSSy₀⟩
            · rw [eF] at hsF
              rcases Decidable.em (u = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' ⬝ (S ⬝ S ⬝ y₀)) with euF | neuF
              · exact hlt_ih hu' hcu' (by
                  rw [eu'b, euF]
                  show sz b' + sz (S ⬝ S ⬝ y₀) < ((1 + (1 + (1 + 1))) + sz b') + sz (S ⬝ S ⬝ y₀); omega)
              · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsF neuF
                obtain ⟨e₁, l₁, eu₁⟩ := step_app s0
                rcases last_root hsF eu₁ hu with ⟨_, eF', hsu₀⟩ | ⟨x', p', q', _, hsx', eF', hxq'⟩
                · injection eF' with eF1 eF2
                  rw [← eF1] at hsu₀
                  rw [← eF2] at eu₁
                  have he₁ : PureS e₁ := by rw [eu₁] at hu; exact hu.app_inv.1
                  rcases Decidable.em (e₁ = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b') with e1 | ne1
                  · exact hlt_ih hu' hcu' (by
                      rw [eu'b, eu₁, e1]
                      show sz b' + sz (S ⬝ S ⬝ y₀) < ((1 + (1 + (1 + 1))) + sz b') + sz (S ⬝ S ⬝ y₀); omega)
                  · obtain ⟨y', eb', _, hTD2⟩ := lemma_TD he₁ (plus_of_steps_ne hsu₀ ne1)
                    rcases hTD2 with ⟨um', eum', hss⟩ | ⟨x'', p'', q'', hsx'', hnx'', epq'', hxq''⟩
                    · have hum' : PureS um' := by rw [eum'] at he₁; exact he₁.app_inv.1
                      have hsz_um' := lemma_SS_sz hum' hss
                      exact hlt_ih hu' hcu' (by
                        rw [eu'b, eb', eu₁, eum']
                        show (sz y' + (1 + (1 + 1))) + sz (S ⬝ S ⬝ y₀) <
                          (sz um' + (1 + (1 + 1))) + sz (S ⬝ S ⬝ y₀); omega)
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
                      have h1y0 : fold (S ⬝ S ⬝ y₀) = 12 := by
                        show β 1 (fold y₀) = 12
                        rcases hinfo with ⟨h19, _⟩ | ⟨h20, _⟩
                        · rw [h19]; rfl
                        · rw [h20]; rfl
                      rw [eu'b, eb'] at hu'31
                      have : β 12 12 = 31 := by
                        have ef : β (fold ((S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (fold (S ⬝ S ⬝ y₀)) = 31 := hu'31
                        rw [h1y0] at ef; exact ef
                      exact absurd this (by decide)
                · injection eF' with eF1 eF2
                  injection eF2 with ep' eq'
                  rw [← ep', ← eq'] at hsx'
                  rw [← eq', ← eF1] at hxq'
                  have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                  have hb' := (steps_pure (.app hx' hy₀) hxq').app_inv.2
                  have h1y0 : fold (S ⬝ S ⬝ y₀) = 12 := by
                    show β 1 (fold y₀) = 12
                    rcases hinfo with ⟨h19, _⟩ | ⟨h20, _⟩
                    · rw [h19]; rfl
                    · rw [h20]; rfl
                  have hb'12 : β (fold b') 12 = 31 := by
                    rw [eu'b] at hu'31
                    have ef : β (fold b') (fold (S ⬝ S ⬝ y₀)) = 31 := hu'31
                    rw [h1y0] at ef; exact ef
                  have hx'y0 : β (fold x') (fold y₀) = β 4 (fold b') :=
                    (fold_wsteps hxq'.weak (.app hx' hy₀)).2.symm
                  have hu31' : β (β (β 0 (fold x')) 1) (fold y₀) = 31 := by
                    have ef := (fold_wsteps hsx'.weak hu).2
                    rw [hu31] at ef; exact ef
                  have hx'eq4 : fold x' = 4 := by
                    have hmem_y : fold y₀ ∈ [19, 20] := by
                      simp only [List.mem_cons, List.not_mem_nil, or_false]
                      rcases hinfo with ⟨h19, _⟩ | ⟨h20, _⟩
                      · exact .inl h19
                      · exact .inr h20
                    rcases h_f1lr2 (fold y₀) hmem_y (fold x') (fold_lt hx')
                      (fold b') (fold_lt hb') with ((h1 | h2) | h3) | h4
                    · exact absurd hb'12 h1
                    · exact absurd hx'y0 h2
                    · exact absurd hu31' h3
                    · exact h4
                  rw [shape4 hx' hx'eq4] at hxq'
                  have eq := InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ (S ⬝ S), y₀, rfl⟩)) hxq'
                  injection eq with _ eb'
                  rw [eb'] at hb'12
                  rcases hinfo with ⟨h19, _⟩ | ⟨h20, _⟩
                  · rw [h19] at hb'12; exact absurd hb'12 (by decide)
                  · rw [h20] at hb'12; exact absurd hb'12 (by decide)
            · injection eSSy₀ with _ ey₀_SS
              rw [ey₀] at ey₀_SS
              injection ey₀_SS with _ erS
              exact hrS erS
        · -- Form 2a: `a = e₀ ⬝ y₀`, `Steps e₀ (S ⬝ (S ⬝ S) ⬝ p₀)`, `u' = p₀ ⬝ y₀`.
          rw [ea2] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rw [← eq] at hxq
          have hx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
          have hy := (steps_pure (.app hx hy₀) hxq).app_inv.2
          have hy₀neS : y₀ ≠ S := by rw [ey₀]; intro h; cases h
          have ex : x = S ⬝ S := xq_SS_is_1 hx hy₀ hy hnx hy₀neS hxq
          rw [ex] at hsx
          have hsz_e₀ : sz p₀ + 2 ≤ sz e₀ := lemma_S_SS_sz he₀ hse₀
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ e₀ ⬝ y₀) with eu2 | neu2
          · exact hlt_ih hu' hcu' (by
              rw [eu2, eu'2]; show sz p₀ + sz y₀ < ((1 + (1 + 1)) + sz e₀) + sz y₀; omega)
          · obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
            rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', _, ey₀b⟩ | ⟨b', eF, ee₀b⟩
            · rw [ey₀] at ey₀b
              injection ey₀b with _ er_e₀
              rw [← er_e₀] at hse₀
              have hr_cases : fold r = 15 ∨ fold r = 16 ∨ fold r = 26 := by
                rcases hinfo with ⟨_, h15⟩ | ⟨_, h16 | h26⟩
                · exact .inl h15
                · exact .inr (.inl h16)
                · exact .inr (.inr h26)
              exact fold15_16_26_not_S_SS hr hr_cases hse₀
            · rw [eF] at hsF
              rcases lemma_S_SS_forms he₀ hse₀ with he₀0 | ⟨um₁, y₁, _, _, he₀1, _, ep₀1, hsz_um₁⟩ |
                  ⟨x₁, y₁, _, _, he₀2, _, _, ep₀2, hsz_x₁⟩
              · rw [he₀0] at ee₀b
                injection ee₀b with _ ep₀SS
                rw [eu'2, ep₀SS] at hu'31
                have ef : β 1 (fold y₀) = 31 := hu'31
                rcases hinfo with ⟨h19, _⟩ | ⟨h20, _⟩
                · rw [h19] at ef; exact absurd ef (by decide)
                · rw [h20] at ef; exact absurd ef (by decide)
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
                  · exfalso
                    injection eF' with eF1 eF2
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
                      have hmem_yr : (fold y₀, fold r) ∈ [(19, 15), (20, 16), (20, 26)] := by
                        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
                        rcases hinfo with ⟨hy19, hr15⟩ | ⟨hy20, hr16 | hr26⟩
                        · exact .inl ⟨hy19, hr15⟩
                        · exact .inr (.inl ⟨hy20, hr16⟩)
                        · exact .inr (.inr ⟨hy20, hr26⟩)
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
                      have hr_cases : fold r = 15 ∨ fold r = 16 ∨ fold r = 26 := by
                        rcases hinfo with ⟨_, h15⟩ | ⟨_, h16 | h26⟩
                        · exact .inl h15
                        · exact .inr (.inl h16)
                        · exact .inr (.inr h26)
                      exact fold15_16_26_not_S_SS hr hr_cases hse₀
                    · exact fold8_17_not_S_SS hx' hx'817 (hxq'.trans hstep2)
              · rw [he₀2] at ee₀b
                injection ee₀b with _ eS_SS
                cases eS_SS

/-- **Combined unconditional `S (S t w) v` obstruction (34 of 38 blocks of `w`)**:
for every closed pure-`S` `t, v, w` with `fold w ∉ {25, 30, 31, 36}`,
`¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v)`. -/
theorem no_S_St_w_v_34 {t v w : Term} (ht : PureS t) (hv : PureS v) (hw : PureS w)
    (hnot : fold w ≠ 25 ∧ fold w ≠ 30 ∧ fold w ≠ 31 ∧ fold w ≠ 36) :
    ¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v) := by
  by_cases h34 : fold w = 34
  · exact no_S_St_w_v_w34 ht hv hw h34
  · exact no_S_St_w_v_33 ht hv hw ⟨hnot.1, hnot.2.1, hnot.2.2.1, h34, hnot.2.2.2⟩

/-- **Block 21 `y = 19` kill**: for `f = S ⬝ (S ⬝ S) ⬝ x` with `WSteps x (S ⬝ S ⬝ y)` and
`fold y = 19`, `f` has no pointwise fixed point. -/
theorem no_fp_block21_y19 {x y t : Term} (hx : PureS x) (hy : PureS y) (ht : PureS t)
    (hxy : WSteps x (S ⬝ S ⬝ y)) (hy19 : fold y = 19) :
    ¬ Convertible ((S ⬝ (S ⬝ S) ⬝ x) ⬝ t) t := by
  intro hc
  have hx12 : fold x = 12 := by
    have ef := (fold_wsteps hxy hx).2
    rw [← ef]; show β 1 (fold y) = 12; rw [hy19]; rfl
  have hf21 : fold (S ⬝ (S ⬝ S) ⬝ x) = 21 := by
    show β 2 (fold x) = 21; rw [hx12]; rfl
  have ht31 : fold t = 31 := by
    have e := fold_conv (.app (.app (.app .S (.app .S .S)) hx) ht) ht hc
    have e' : β 21 (fold t) = fold t := by
      change β (fold (S ⬝ (S ⬝ S) ⬝ x)) (fold t) = fold t at e
      rw [hf21] at e; exact e
    have h : ∀ b, b < 38 → β 21 b = b → b = 31 := by decide
    exact h (fold t) (fold_lt ht) e'
  have hred : WSteps ((S ⬝ (S ⬝ S) ⬝ x) ⬝ t)
      (S ⬝ (S ⬝ t ⬝ (y ⬝ t)) ⬝ (t ⬝ (S ⬝ t ⬝ (y ⬝ t)))) :=
    (WSteps.single (WStep.S (S ⬝ S) x t)).trans
      ((WSteps.right (S ⬝ S ⬝ t) ((WSteps.left t hxy).trans (.single (.S S y t)))).trans
        (.single (.S S t (S ⬝ t ⬝ (y ⬝ t)))))
  have hw34 : fold (y ⬝ t) = 34 := by
    show β (fold y) (fold t) = 34; rw [hy19, ht31]; rfl
  exact no_S_St_w_v_w34 ht (.app ht (.app (.app .S ht) (.app hy ht))) (.app hy ht) hw34
    (hc.symm.trans (Convertible.of_wsteps hred))

/-- **Block 21 `y = 20` kill**: for `f = S ⬝ (S ⬝ S) ⬝ x` with `WSteps x (S ⬝ S ⬝ y)` and
`fold y = 20`, `f` has no pointwise fixed point. -/
theorem no_fp_block21_y20 {x y t : Term} (hx : PureS x) (hy : PureS y) (ht : PureS t)
    (hxy : WSteps x (S ⬝ S ⬝ y)) (hy20 : fold y = 20) :
    ¬ Convertible ((S ⬝ (S ⬝ S) ⬝ x) ⬝ t) t := by
  intro hc
  have hx12 : fold x = 12 := by
    have ef := (fold_wsteps hxy hx).2
    rw [← ef]; show β 1 (fold y) = 12; rw [hy20]; rfl
  have hf21 : fold (S ⬝ (S ⬝ S) ⬝ x) = 21 := by
    show β 2 (fold x) = 21; rw [hx12]; rfl
  have ht31 : fold t = 31 := by
    have e := fold_conv (.app (.app (.app .S (.app .S .S)) hx) ht) ht hc
    have e' : β 21 (fold t) = fold t := by
      change β (fold (S ⬝ (S ⬝ S) ⬝ x)) (fold t) = fold t at e
      rw [hf21] at e; exact e
    have h : ∀ b, b < 38 → β 21 b = b → b = 31 := by decide
    exact h (fold t) (fold_lt ht) e'
  have hred : WSteps ((S ⬝ (S ⬝ S) ⬝ x) ⬝ t)
      (S ⬝ (S ⬝ t ⬝ (y ⬝ t)) ⬝ (t ⬝ (S ⬝ t ⬝ (y ⬝ t)))) :=
    (WSteps.single (WStep.S (S ⬝ S) x t)).trans
      ((WSteps.right (S ⬝ S ⬝ t) ((WSteps.left t hxy).trans (.single (.S S y t)))).trans
        (.single (.S S t (S ⬝ t ⬝ (y ⬝ t)))))
  have hw34 : fold (y ⬝ t) = 34 := by
    show β (fold y) (fold t) = 34; rw [hy20, ht31]; rfl
  exact no_S_St_w_v_w34 ht (.app ht (.app (.app .S ht) (.app hy ht))) (.app hy ht) hw34
    (hc.symm.trans (Convertible.of_wsteps hred))

/-! ## Section 2: Wall 1 — Block 12 (`f →* S ⬝ S ⬝ y`) Expansion to 11 Normalizing `y`-Blocks -/

/-- **Block 12 `y = 10` (normalizing)**: for any normalizing `y` with `fold y = 10`,
no `f` with `WSteps f (S ⬝ S ⬝ y)` has a pointwise fixed point. -/
theorem no_fp_SS_y10_norm {f y t : Term} (hy : PureS y) (hny : Normalizing y) (ht : PureS t)
    (hfy : WSteps f (S ⬝ S ⬝ y)) (hy10 : fold y = 10) : ¬ Convertible (f ⬝ t) t := by
  obtain ⟨r, _, ey, _⟩ := shape10_head hy hy10
  exact no_fp_SS_hnf1_norm hy hny ht hfy (by rw [ey]; exact .refl _)

/-- **Block 12 `y = 10` (`fold r = 6`, unconditional)**: both `S ⬝ (S ⬝ S ⬝ (S ⬝ S))` and
`S ⬝ (S ⬝ S ⬝ S ⬝ S)` are normalizing, so `f →* S ⬝ S ⬝ (S ⬝ r)` has no pointwise fixed point. -/
theorem no_fp_SS_y10_r6 {f r t : Term} (hr : PureS r) (ht : PureS t)
    (hfy : WSteps f (S ⬝ S ⬝ (S ⬝ r))) (hr6 : fold r = 6) : ¬ Convertible (f ⬝ t) t := by
  have hnf_S : Normal S := fun _ s => by cases s
  have hnf_S1 : ∀ {a : Term}, Normal a → Normal (S ⬝ a) := by
    intro a ha u s; cases s with | left _ s' => cases s' | right _ s' => exact ha _ s'
  have hnf_S2 : ∀ {a b : Term}, Normal a → Normal b → Normal (S ⬝ a ⬝ b) := by
    intro a b ha hb u s
    cases s with
    | left _ s' => cases s' with | left _ s'' => cases s'' | right _ s'' => exact ha _ s''
    | right _ s' => exact hb _ s'
  have hnr : Normalizing (S ⬝ r) := by
    rcases shape6 hr hr6 with rfl | rfl
    · exact ⟨S ⬝ (S ⬝ S ⬝ (S ⬝ S)), .refl _, hnf_S1 (hnf_S2 hnf_S (hnf_S1 hnf_S))⟩
    · exact ⟨S ⬝ (S ⬝ S ⬝ (S ⬝ S)), WSteps.right S (.single (.S S S S)),
        hnf_S1 (hnf_S2 hnf_S (hnf_S1 hnf_S))⟩
  exact no_fp_SS_hnf1_norm (.app .S hr) hnr ht hfy (.refl _)

/-- **Block 12 `y = 20` (normalizing)**: for any normalizing `y` with `fold y = 20`,
no `f` with `WSteps f (S ⬝ S ⬝ y)` has a pointwise fixed point. -/
theorem no_fp_SS_y20_norm {f y t : Term} (hy : PureS y) (hny : Normalizing y) (ht : PureS t)
    (hfy : WSteps f (S ⬝ S ⬝ y)) (hy20 : fold y = 20) : ¬ Convertible (f ⬝ t) t := by
  obtain ⟨r, _, ey, _⟩ := shape20_head hy hy20
  exact no_fp_SS_hnf1_norm hy hny ht hfy (by rw [ey]; exact .refl _)

/-- **Block 12 `y = 20` (`fold r = 16`, unconditional)**: `S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S)` is
normalizing, so `f →* S ⬝ S ⬝ (S ⬝ r)` has no pointwise fixed point. -/
theorem no_fp_SS_y20_r16 {f r t : Term} (hr : PureS r) (ht : PureS t)
    (hfy : WSteps f (S ⬝ S ⬝ (S ⬝ r))) (hr16 : fold r = 16) : ¬ Convertible (f ⬝ t) t := by
  have hnf_S : Normal S := fun _ s => by cases s
  have hnf_S1 : ∀ {a : Term}, Normal a → Normal (S ⬝ a) := by
    intro a ha u s; cases s with | left _ s' => cases s' | right _ s' => exact ha _ s'
  have hnf_S2 : ∀ {a b : Term}, Normal a → Normal b → Normal (S ⬝ a ⬝ b) := by
    intro a b ha hb u s
    cases s with
    | left _ s' => cases s' with | left _ s'' => cases s'' | right _ s'' => exact ha _ s''
    | right _ s' => exact hb _ s'
  have er := shape16 hr hr16
  have hny : Normalizing (S ⬝ r) :=
    ⟨S ⬝ r, .refl _, by rw [er]; exact hnf_S1 (hnf_S2 (hnf_S2 hnf_S hnf_S) hnf_S)⟩
  exact no_fp_SS_hnf1_norm (.app .S hr) hny ht hfy (.refl _)

/-- The 11 dead normalizing `y`-blocks for Block 12 (`f →* S ⬝ S ⬝ y`). -/
def deadSSYNorm11 : List Nat := [0, 1, 2, 4, 5, 8, 10, 11, 17, 19, 20]

/-- **Block 12 `y`-obstruction (11 normalizing blocks)**: for every normalizing `y` with
`fold y ∈ {0, 1, 2, 4, 5, 8, 10, 11, 17, 19, 20}`, no `f` with `WSteps f (S ⬝ S ⬝ y)` has a
pointwise fixed point. -/
theorem no_fp_SS_dead_y_norm11 {f y t : Term} (hy : PureS y) (hny : Normalizing y) (ht : PureS t)
    (hfy : WSteps f (S ⬝ S ⬝ y)) (hb : fold y ∈ deadSSYNorm11) : ¬ Convertible (f ⬝ t) t := by
  simp only [deadSSYNorm11, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with h0 | h1 | h2 | h4 | h5 | h8 | h10 | h11 | h17 | h19 | h20
  · exact no_fp_SS_dead_y_blocks hy ht hfy (by simp [deadSSYBlocks, h0])
  · exact no_fp_SS_dead_y_blocks hy ht hfy (by simp [deadSSYBlocks, h1])
  · exact no_fp_SS_dead_y_blocks hy ht hfy (by simp [deadSSYBlocks, h2])
  · exact no_fp_SS_dead_y_blocks hy ht hfy (by simp [deadSSYBlocks, h4])
  · exact no_fp_SS_dead_y_blocks hy ht hfy (by simp [deadSSYBlocks, h5])
  · exact no_fp_SS_dead_y_blocks hy ht hfy (by simp [deadSSYBlocks, h8])
  · exact no_fp_SS_y10_norm hy hny ht hfy h10
  · exact no_fp_SS_dead_y_blocks hy ht hfy (by simp [deadSSYBlocks, h11])
  · exact no_fp_SS_dead_y_blocks hy ht hfy (by simp [deadSSYBlocks, h17])
  · exact no_fp_SS_dead_y_blocks hy ht hfy (by simp [deadSSYBlocks, h19])
  · exact no_fp_SS_y20_norm hy hny ht hfy h20

/-! ## Section 3: Wall 3 — Block 16 (`S (S S S) S`) & Block 24 (`S (S S S) (S S)`) Period-2 Tooth Obstruction & Size-`≤ 10` Closure -/

/-- Helper: if `Convertible t (t ⬝ a ⬝ b)` with `fold t = 36`, then for every `k` and `fuel`,
any `toothFold? fuel (2 * k) u = some m` with `Convertible u t` has `m = fold b`, and any
`toothFold? fuel (2 * k + 1) u = some m` has `m = fold a`. -/
theorem period2_toothFold?_spec {t a b : Term} (ht : PureS t) (ha : PureS a) (hb : PureS b)
    (ht36 : fold t = 36) (hfp : Convertible t (t ⬝ a ⬝ b)) :
    ∀ (k fuel : Nat) (u : Term) (m : Nat), PureS u → Convertible u t →
      (toothFold? fuel (2 * k) u = some m → m = fold b) ∧
      (toothFold? fuel (2 * k + 1) u = some m → m = fold a) := by
  have hta36' : fold (t ⬝ a) = 36 := by
    have h : (r38.all fun fa => β 36 fa == 36) = true := by decide +kernel
    simp only [r38, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    show β (fold t) (fold a) = 36
    rw [ht36]
    exact h (fold a) (fold_lt ha)
  intro k
  induction k with
  | zero =>
    intro fuel u m hu hcu
    constructor
    · intro hm
      have htb : toothFold? 1 0 (t ⬝ a ⬝ b) = some (fold b) := by
        unfold toothFold? firstStable?
        dsimp only
        rw [hta36']
        rfl
      have h1 : Convertible u (t ⬝ a ⬝ b) := hcu.trans hfp
      exact toothFold?_conv 0 hu (.app (.app ht ha) hb) h1 hm htb
    · intro hm
      have hta : toothFold? 1 1 (t ⬝ a ⬝ b) = some (fold a) := by
        unfold toothFold? firstStable?
        dsimp only
        rw [hta36']
        change toothFold? 1 0 (t ⬝ a) = some (fold a)
        unfold toothFold? firstStable?
        dsimp only
        rw [ht36]
        rfl
      have h1 : Convertible u (t ⬝ a ⬝ b) := hcu.trans hfp
      exact toothFold?_conv 1 hu (.app (.app ht ha) hb) h1 hm hta
  | succ k ih =>
    intro fuel u m hu hcu
    have step2 : ∀ (d : Nat), toothFold? fuel (d + 2) u = some m →
        ∃ f₂, PureS f₂ ∧ Convertible f₂ t ∧ toothFold? fuel d f₂ = some m := by
      intro d hm
      simp only [toothFold?] at hm
      cases h1 : firstStable? fuel u with
      | none => rw [h1] at hm; cases hm
      | some p1 =>
        rcases p1 with ⟨f1, w1⟩
        rw [h1] at hm
        dsimp only at hm
        have hF1 := firstStable?_sound fuel hu h1
        have hf1 := (steps_pure hu hF1.1).app_inv.1
        cases h2 : firstStable? fuel f1 with
        | none => rw [h2] at hm; cases hm
        | some p2 =>
          rcases p2 with ⟨f2, w2⟩
          rw [h2] at hm
          dsimp only at hm
          have hF2 := firstStable?_sound fuel hf1 h2
          have hf2 := (steps_pure hf1 hF2.1).app_inv.1
          obtain ⟨_, hcf1⟩ := lemma_T hu (.app (.app ht ha) hb) (hcu.trans hfp)
            hF1.1 hF1.2.1 (.refl _) hta36'
          obtain ⟨_, hcf2⟩ := lemma_T hf1 (.app ht ha) hcf1
            hF2.1 hF2.2.1 (.refl _) ht36
          exact ⟨f2, hf2, hcf2, hm⟩
    constructor
    · intro hm
      have hm' : toothFold? fuel (2 * k + 2) u = some m := by
        have : 2 * (k + 1) = 2 * k + 2 := by omega
        rwa [← this]
      obtain ⟨f2, hf2, hcf2, hmf2⟩ := step2 (2 * k) hm'
      exact (ih fuel f2 m hf2 hcf2).1 hmf2
    · intro hm
      have hm' : toothFold? fuel ((2 * k + 1) + 2) u = some m := by
        have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        rwa [← this]
      obtain ⟨f2, hf2, hcf2, hmf2⟩ := step2 (2 * k + 1) hm'
      exact (ih fuel f2 m hf2 hcf2).2 hmf2

/-- **Block 16 (`f = S ⬝ (S ⬝ S ⬝ S) ⬝ S`) period-2 tooth-fold obstruction**:
any A6 fixed point `f ⬝ t =_β t` with `fold f = 16` must have `fold t = 36`, even spine teeth
of fold `31`, and odd spine teeth of fold `27`. -/
theorem block16_toothFold?_spec {f t : Term} (hf : PureS f) (ht : PureS t) (hf16 : fold f = 16)
    (hfp : Convertible (f ⬝ t) t) :
    fold t = 36 ∧
    ∀ (k fuel : Nat) (u : Term) (m : Nat), PureS u → Convertible u t →
      (toothFold? fuel (2 * k) u = some m → m = 31) ∧
      (toothFold? fuel (2 * k + 1) u = some m → m = 27) := by
  have ht36 : fold t = 36 := by
    have e := fold_conv (.app hf ht) ht hfp
    have e' : β 16 (fold t) = fold t := by
      change β (fold f) (fold t) = fold t at e; rw [hf16] at e; exact e
    have h : (r38.all fun b => (β 16 b != b) || (b == 36)) = true := by decide +kernel
    simp only [r38, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at h
    exact (h (fold t) (fold_lt ht)).resolve_left (fun hn => hn e')
  have ef : f = S ⬝ (S ⬝ S ⬝ S) ⬝ S := shape16 hf hf16
  have hred : WSteps (f ⬝ t) (t ⬝ (S ⬝ t) ⬝ (S ⬝ t ⬝ (S ⬝ t))) := by
    rw [ef]
    exact (WSteps.single (.S (S ⬝ S ⬝ S) S t)).trans
      ((WSteps.left (S ⬝ t) (.single (.S S S t))).trans
        (.single (.S t (S ⬝ t) (S ⬝ t))))
  have hconv : Convertible t (t ⬝ (S ⬝ t) ⬝ (S ⬝ t ⬝ (S ⬝ t))) :=
    hfp.symm.trans (Convertible.of_wsteps hred)
  have hfSt : fold (S ⬝ t) = 27 := by show β 0 (fold t) = 27; rw [ht36]; rfl
  have hfStSt : fold (S ⬝ t ⬝ (S ⬝ t)) = 31 := by
    show β (fold (S ⬝ t)) (fold (S ⬝ t)) = 31; rw [hfSt]; rfl
  refine ⟨ht36, fun k fuel u m hu hcu => ?_⟩
  have hspec := period2_toothFold?_spec ht (.app .S ht) (.app (.app .S ht) (.app .S ht)) ht36
    hconv k fuel u m hu hcu
  rw [hfSt, hfStSt] at hspec
  exact hspec

/-- **Block 24 (`f = S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S)`) period-2 tooth-fold obstruction**:
any A6 fixed point `f ⬝ t =_β t` with `fold f = 24` must have `fold t = 36`, even spine teeth
of fold `31`, and odd spine teeth of fold `12`. -/
theorem block24_toothFold?_spec {f t : Term} (hf : PureS f) (ht : PureS t) (hf24 : fold f = 24)
    (hfp : Convertible (f ⬝ t) t) :
    fold t = 36 ∧
    ∀ (k fuel : Nat) (u : Term) (m : Nat), PureS u → Convertible u t →
      (toothFold? fuel (2 * k) u = some m → m = 31) ∧
      (toothFold? fuel (2 * k + 1) u = some m → m = 12) := by
  have ht36 : fold t = 36 := by
    have e := fold_conv (.app hf ht) ht hfp
    have e' : β 24 (fold t) = fold t := by
      change β (fold f) (fold t) = fold t at e; rw [hf24] at e; exact e
    have h : (r38.all fun b => (β 24 b != b) || (b == 36)) = true := by decide +kernel
    simp only [r38, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at h
    exact (h (fold t) (fold_lt ht)).resolve_left (fun hn => hn e')
  have ef : f = S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S) := shape24 hf hf24
  have hred : WSteps (f ⬝ t) (t ⬝ (S ⬝ S ⬝ t) ⬝ (S ⬝ t ⬝ (S ⬝ S ⬝ t))) := by
    rw [ef]
    exact (WSteps.single (.S (S ⬝ S ⬝ S) (S ⬝ S) t)).trans
      ((WSteps.left (S ⬝ S ⬝ t) (.single (.S S S t))).trans
        (.single (.S t (S ⬝ t) (S ⬝ S ⬝ t))))
  have hconv : Convertible t (t ⬝ (S ⬝ S ⬝ t) ⬝ (S ⬝ t ⬝ (S ⬝ S ⬝ t))) :=
    hfp.symm.trans (Convertible.of_wsteps hred)
  have hfSSt : fold (S ⬝ S ⬝ t) = 12 := by show β 1 (fold t) = 12; rw [ht36]; rfl
  have hfSt : fold (S ⬝ t) = 27 := by show β 0 (fold t) = 27; rw [ht36]; rfl
  have hfStSSt : fold (S ⬝ t ⬝ (S ⬝ S ⬝ t)) = 31 := by
    show β (fold (S ⬝ t)) (fold (S ⬝ S ⬝ t)) = 31; rw [hfSt, hfSSt]; rfl
  refine ⟨ht36, fun k fuel u m hu hcu => ?_⟩
  have hspec := period2_toothFold?_spec ht (.app (.app .S .S) ht)
    (.app (.app .S ht) (.app (.app .S .S) ht)) ht36 hconv k fuel u m hu hcu
  rw [hfSSt, hfStSSt] at hspec
  exact hspec

/-- Boolean refutation of BOTH Block 16 `(31, 27, 31, 27)` and Block 24 `(31, 12, 31, 12)`
4-tooth prefixes at fuel `30` (computing each spine tooth only once). -/
def refutesB16And24B (u : Term) : Bool :=
  match firstStable? 30 u with
  | none => false
  | some (f1, w0) =>
    let m0 := fold w0
    if m0 != 31 then true
    else match firstStable? 30 f1 with
    | none => false
    | some (f2, w1) =>
      let m1 := fold w1
      if m1 != 27 && m1 != 12 then true
      else match firstStable? 30 f2 with
      | none => false
      | some (f3, w2) =>
        let m2 := fold w2
        if m2 != 31 then true
        else match firstStable? 30 f3 with
        | none => false
        | some (_, w3) =>
          let m3 := fold w3
          (m1 != 27 || m3 != 27) && (m1 != 12 || m3 != 12)

/-- Kernel-checked certificate that NONE of the 892 `fold = 36` closed pure-`S` terms of size
`8, 9, 10` matches Block 16's `(31, 27, 31, 27)` or Block 24's `(31, 12, 31, 12)` 4-tooth prefix. -/
def b16_24_sz10CertB : Bool :=
  [8, 9, 10].all fun n =>
    (termsOfSize n).all fun u =>
      (fold u != 36) || refutesB16And24B u

theorem b16_24_sz10CertB_eq : b16_24_sz10CertB = true := by decide +kernel

/-- Soundness of `refutesB16And24B` against any `(e, o) ∈ {(31, 27), (31, 12)}` period-2 tooth spec. -/
theorem not_period2_of_refutesB16And24B {u : Term} {o : Nat}
    (ho : o = 27 ∨ o = 12) (href : refutesB16And24B u = true)
    (h0 : ∀ m, toothFold? 30 0 u = some m → m = 31)
    (h1 : ∀ m, toothFold? 30 1 u = some m → m = o)
    (h2 : ∀ m, toothFold? 30 2 u = some m → m = 31)
    (h3 : ∀ m, toothFold? 30 3 u = some m → m = o) : False := by
  simp only [refutesB16And24B] at href
  cases hf0 : firstStable? 30 u with
  | none => rw [hf0] at href; cases href
  | some p0 =>
    rcases p0 with ⟨f1, w0⟩
    rw [hf0] at href
    have em0 : fold w0 = 31 := h0 (fold w0) (by simp [toothFold?, hf0])
    simp only [em0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at href
    cases hf1 : firstStable? 30 f1 with
    | none => rw [hf1] at href; cases href
    | some p1 =>
      rcases p1 with ⟨f2, w1⟩
      rw [hf1] at href
      have em1 : fold w1 = o := h1 (fold w1) (by simp [toothFold?, hf0, hf1])
      have hne1 : (fold w1 != 27 && fold w1 != 12) = false := by
        rw [em1]; rcases ho with rfl | rfl <;> decide
      simp only [hne1, Bool.false_eq_true, ↓reduceIte] at href
      cases hf2 : firstStable? 30 f2 with
      | none => rw [hf2] at href; cases href
      | some p2 =>
        rcases p2 with ⟨f3, w2⟩
        rw [hf2] at href
        have em2 : fold w2 = 31 := h2 (fold w2) (by simp [toothFold?, hf0, hf1, hf2])
        simp only [em2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at href
        cases hf3 : firstStable? 30 f3 with
        | none => rw [hf3] at href; cases href
        | some p3 =>
          rcases p3 with ⟨_, w3⟩
          rw [hf3] at href
          dsimp only at href
          have em3 : fold w3 = o := h3 (fold w3) (by simp [toothFold?, hf0, hf1, hf2, hf3])
          rw [em1, em3] at href
          rcases ho with rfl | rfl <;> exact absurd href (by decide)

/-- **Exhaustive Size-`≤ 10` Closure for Block 16 (`S (S S S) S`)**:
no fixed point `f ⬝ t =_β t` with `fold f = 16` is convertible to ANY closed pure-`S` term `u`
of size `≤ 10` (ruling out all 6,918 closed pure-`S` terms of size `≤ 10`). -/
theorem block16_not_conv_of_sz_le_10 {f t u : Term} (hf : PureS f) (ht : PureS t) (hu : PureS u)
    (hf16 : fold f = 16) (hfp : Convertible (f ⬝ t) t) (hsz : sz u ≤ 10) :
    ¬ Convertible u t := by
  intro hcu
  obtain ⟨ht36, hspec⟩ := block16_toothFold?_spec hf ht hf16 hfp
  have hu36 : fold u = 36 := (fold_conv hu ht hcu).trans ht36
  have hge8 : 8 ≤ sz u := by
    rcases Decidable.em (8 ≤ sz u) with h | hlt
    · exact h
    · have hls : ∀ x, FireTwoStateComplete.leaves x = sz x := by
        intro x; induction x with
        | S | K | I => rfl
        | app a b iha ihb => simp [FireTwoStateComplete.leaves, sz, iha, ihb]
      exact absurd hu36 (SDynamicsMin.no_bot_le_seven u hu (by rw [hls u]; omega))
  have hmem_n : sz u ∈ [8, 9, 10] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hcert := b16_24_sz10CertB_eq
  simp only [b16_24_sz10CertB, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hcert
  have href := (hcert (sz u) hmem_n u (mem_termsOfSize (sz u) u hu rfl)).resolve_left
    (fun hn => hn hu36)
  exact not_period2_of_refutesB16And24B (.inl rfl) href
    (fun m hm => (hspec 0 30 u m hu hcu).1 hm)
    (fun m hm => (hspec 0 30 u m hu hcu).2 hm)
    (fun m hm => (hspec 1 30 u m hu hcu).1 hm)
    (fun m hm => (hspec 1 30 u m hu hcu).2 hm)

/-- **Exhaustive Size-`≤ 10` Closure for Block 24 (`S (S S S) (S S)`)**:
no fixed point `f ⬝ t =_β t` with `fold f = 24` is convertible to ANY closed pure-`S` term `u`
of size `≤ 10` (ruling out all 6,918 closed pure-`S` terms of size `≤ 10`). -/
theorem block24_not_conv_of_sz_le_10 {f t u : Term} (hf : PureS f) (ht : PureS t) (hu : PureS u)
    (hf24 : fold f = 24) (hfp : Convertible (f ⬝ t) t) (hsz : sz u ≤ 10) :
    ¬ Convertible u t := by
  intro hcu
  obtain ⟨ht36, hspec⟩ := block24_toothFold?_spec hf ht hf24 hfp
  have hu36 : fold u = 36 := (fold_conv hu ht hcu).trans ht36
  have hge8 : 8 ≤ sz u := by
    rcases Decidable.em (8 ≤ sz u) with h | hlt
    · exact h
    · have hls : ∀ x, FireTwoStateComplete.leaves x = sz x := by
        intro x; induction x with
        | S | K | I => rfl
        | app a b iha ihb => simp [FireTwoStateComplete.leaves, sz, iha, ihb]
      exact absurd hu36 (SDynamicsMin.no_bot_le_seven u hu (by rw [hls u]; omega))
  have hmem_n : sz u ∈ [8, 9, 10] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hcert := b16_24_sz10CertB_eq
  simp only [b16_24_sz10CertB, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hcert
  have href := (hcert (sz u) hmem_n u (mem_termsOfSize (sz u) u hu rfl)).resolve_left
    (fun hn => hn hu36)
  exact not_period2_of_refutesB16And24B (.inr rfl) href
    (fun m hm => (hspec 0 30 u m hu hcu).1 hm)
    (fun m hm => (hspec 0 30 u m hu hcu).2 hm)
    (fun m hm => (hspec 1 30 u m hu hcu).1 hm)
    (fun m hm => (hspec 1 30 u m hu hcu).2 hm)

end A6Wrap
