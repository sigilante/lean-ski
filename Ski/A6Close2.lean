import Ski.ClassicOpen
open Term

/-!
# Open Question A6: Block 21 Collapse (`block21_exact_12`), Block 15/14 Bridges, & Diagonal Self-Application

This module advances Open Question A6 (`∀ f t, PureS f → PureS t → ¬ Convertible (f ⬝ t) t`)
beyond `Ski.PointwiseFixedPoint` (#190), `Ski.A6Frontier` (#191), `Ski.A6Close` (#193),
`Ski.A6Walls` (#209), and `Ski.ClassicOpen` (#211) across Walls 2 and 3:

1. **Block 21 Collapse (`no_S_St_w_v_w27`, `no_S_St_w_v_w12`, `block21_exact_12` — Wall 2)**:
   * `no_S_St_w_v_w27`: for all closed pure-`S` `t, v, w` with `fold w = 27`,
     `¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v)` — eliminating `(1, 3) = S (S S) (S S S)` from Block 21
     unconditionally (`no_fp_block21_1_3`).
   * `no_S_St_w_v_w12`: for all closed pure-`S` `t, v, w` with `fold w = 12`,
     `¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v)` — eliminating `(1, 6)` (`S (S S) (S S (S S))` and
     `S (S S) (S S S S)`) as well as `(6, 1)` and `(16, 0)` from Block 21 unconditionally
     (`no_fp_block21_1_6`).
   * `block21_exact_12`: any A6 fixed point `f ⬝ t =_β t` with `fold f = 21` must have
     `fold t = 31` and `f = S ⬝ (S ⬝ S) ⬝ x` with `fold x = 12` (eliminating 4 of the 5 `fold = 21`
     application pairs `(2, 3), (2, 6), (6, 1), (16, 0)` unconditionally).

2. **Block 15 & Block 14 Bridges (Wall 2 → Wall 3)**:
   * `block15_forces_bot_left_comb`: any A6 fixed point `f ⬝ t =_β t` with `fold f = 15`
     (`f = S ⬝ (S ⬝ (S ⬝ S)) ⬝ S`) satisfies `fold t = 31`, `fold (t ⬝ (S ⬝ t)) = 36`,
     `Convertible u₁ (u₁ ⬝ (S ⬝ t) ⬝ ((S ⬝ t) ⬝ u₁ ⬝ (S ⬝ t)))` for `u₁ = t ⬝ (S ⬝ t)`, and a
     sharp 2-frame `FirstStable` spine matching Block 16.
   * `block14_exact_S_St_w_v`: the unique surviving Block 14 literal `S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S`
     reduces to `Convertible t (S ⬝ (S ⬝ t ⬝ (t ⬝ (S ⬝ t))) ⬝ ((t ⬝ (S ⬝ t)) ⬝ (S ⬝ t ⬝ (t ⬝ (S ⬝ t)))))`
     with `fold (t ⬝ (S ⬝ t)) = 36`.

3. **Diagonal Self-Application `p ⬝ p ≠_β p` (Wall 3)**:
   * `no_diag_fp_of_hnf`: for ALL closed pure-`S` `p` with a head normal form (`fold p ≠ 36`,
     all 37 HNF blocks), `¬ Convertible (p ⬝ p) p`.
   * `diag_fp_forces_bot_and_self_tooth` & `diag_fp_toothFold?_eq_36`: any closed pure-`S`
     diagonal fixed point `p ⬝ p =_β p` must have `fold p = 36` and every `FirstStable` tooth at
     every depth `d` has fold `36` (convertible to `p` itself).
   * `diag_fp_not_conv_canonical`: no diagonal fixed point is convertible to any of the 5
     canonical `fold = 36` witnesses with a non-36 tooth (`t13, w10, w9, W8, XT`).
-/

namespace A6Close2
open HnfS HeadRec Conv Ncfp PointwiseFixedPoint A6Frontier A6Close A6Walls ClassicOpen
open BExp (shape1 shape3 shape6 shape12)

/-! ## Section 1: Finite certificates, literal shapes, and size bounds -/

/-- Finite certificates for `shape7`, `shape17_head`, `shape26`, `no_S_St_w_v_w27`,
`no_S_St_w_v_w12`, `block21_exact_12`, `block15`, and `no_diag_fp_of_hnf`. -/
def a6Close2CertB : Bool :=
  -- 1. Shapes 7, 17, 26, 10
  (r38.all fun u => r38.all fun v => (β u v != 7) || (u == 2 && v == 0)) &&
  (r38.all fun u => r38.all fun v => (β u v != 17) || (u == 0 && (v == 8 || v == 17))) &&
  (r38.all fun u => r38.all fun v => (β u v != 26) || (u == 10 && v == 0)) &&
  (r38.all fun u => r38.all fun v => (β u v != 10) || (u == 0 && (v == 6 || v == 12))) &&
  -- 2. Block 21 application pairs & fixed-point fold
  (r38.all fun u => r38.all fun v =>
    (β u v != 21) ||
    ((u == 2 && (v == 3 || v == 6 || v == 12)) || (u == 6 && v == 1) || (u == 16 && v == 0))) &&
  (r38.all fun b => (β 21 b != b) || (b == 31)) &&
  -- 3. Certificates for `no_S_St_w_v_w27`
  (r38.all fun ft => r38.all fun fv => (β (β 0 (β (β 0 ft) 27)) fv != ft) || (ft == 31)) &&
  (r38.all fun y₀ => (β y₀ 31 != 27) || (y₀ == 0)) &&
  (r38.all fun x₀ => r38.all fun q => (x₀ == 0) || (β x₀ q != 3) || (x₀ == 1 && q == 0)) &&
  (r38.all fun b' => (β b' 27 != 27) || (b' == 0)) &&
  (r38.all fun x' => (β x' 31 != 15)) &&
  (r38.all fun b' => (β b' 31 != 3)) &&
  (r38.all fun x' => r38.all fun b' =>
    (β b' 3 != 31) || (β x' 0 != β 4 b') || (β (β (β 0 x') 1) 0 != 31) || (x' == 15)) &&
  -- 4. Certificates for `no_S_St_w_v_w12`
  (r38.all fun ft => r38.all fun fv => (β (β 0 (β (β 0 ft) 12)) fv != ft) || (ft == 31)) &&
  (r38.all fun y₀ => (β y₀ 31 != 12) || (y₀ == 1)) &&
  (r38.all fun x₀ => r38.all fun q =>
    (x₀ == 0) || (β x₀ q != 6) || ((x₀ == 1 && q == 1) || (x₀ == 3 && q == 0))) &&
  (r38.all fun b' => (β b' 27 != 12) || (b' == 1)) &&
  (r38.all fun x' => (β x' 31 != β 4 1) || (x' == 4)) &&
  (r38.all fun b' => (β b' 31 != 6)) &&
  (r38.all fun x' => r38.all fun b' =>
    (β b' 6 != 31) || (β x' 1 != β 4 b') || (β (β (β 0 x') 1) 1 != 31) || (x' == 4 || x' == 7)) &&
  (r38.all fun x' => r38.all fun b' =>
    (β b' 6 != 31) || (β x' 0 != β 4 b') || (β (β (β 0 x') 3) 0 != 31) || (x' == 15)) &&
  (r38.all fun x₁ => r38.all fun p =>
    (β p 1 != 31) || (β x₁ 0 != β 2 p) || (β (β (β 0 x₁) 0) 0 != 31) || (x₁ == 17 || x₁ == 26)) &&
  (r38.all fun y => r38.all fun x' =>
    (β (β y 1) 1 != 31) || (β x' 0 != β 2 (β 1 y)) || (β (β (β 0 x') 0) 0 != 31) || (x' == 16)) &&
  (r38.all fun y => r38.all fun x₁ => r38.all fun x' =>
    (β (β y 1) 1 != 31) || (x₁ == 0) || (β x₁ 0 != β 1 y) ||
    (β x' 0 != β 2 (β (β 0 x₁) 0)) || (β (β (β 0 x') 0) 0 != 31) || (x' == 17 || x' == 26)) &&
  -- 5. Block 15 fixed-point fold & diagonal `β b b = b → b = 36`
  (r38.all fun b => (β 15 b != b) || (b == 31)) &&
  (r38.all fun b => (β b b != b) || (b == 36))

theorem a6Close2CertB_eq : a6Close2CertB = true := by decide +kernel

theorem shape7 {f : Term} (hf : PureS f) (h7 : fold f = 7) : f = S ⬝ (S ⬝ S) ⬝ S := by
  have hb := a6Close2CertB_eq
  simp only [a6Close2CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases hf with
  | S => exact absurd h7 (by decide)
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ :=
      (hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 (fold u) (fold_lt hu)
        (fold v) (fold_lt hv)).resolve_left (fun hn => hn h7)
    rw [shape2 hu eu, (fold_eq_zero hv).mp ev]

theorem shape17_head {f : Term} (hf : PureS f) (h17 : fold f = 17) :
    ∃ r, PureS r ∧ f = S ⬝ (S ⬝ r) := by
  have hb := a6Close2CertB_eq
  simp only [a6Close2CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases hf with
  | S => exact absurd h17 (by decide)
  | @app u v hu hv =>
    obtain ⟨eu, hv_cases⟩ :=
      (hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 (fold u) (fold_lt hu)
        (fold v) (fold_lt hv)).resolve_left (fun hn => hn h17)
    have eu0 : u = S := (fold_eq_zero hu).mp eu
    rcases hv_cases with h8 | hv17
    · rw [eu0, shape8 hv h8]
      exact ⟨S ⬝ (S ⬝ (S ⬝ S)), .app .S (.app .S (.app .S .S)), rfl⟩
    · cases hv with
      | S => exact absurd hv17 (by decide)
      | @app u' v' hu' hv' =>
        obtain ⟨eu', _⟩ :=
          (hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 (fold u') (fold_lt hu')
            (fold v') (fold_lt hv')).resolve_left (fun hn => hn hv17)
        exact ⟨v', hv', by rw [eu0, (fold_eq_zero hu').mp eu']⟩

theorem shape26 {f : Term} (hf : PureS f) (h26 : fold f = 26) :
    ∃ c, PureS c ∧ f = S ⬝ c ⬝ S ∧ (fold c = 6 ∨ fold c = 12) := by
  have hb := a6Close2CertB_eq
  simp only [a6Close2CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases hf with
  | S => exact absurd h26 (by decide)
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ :=
      (hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 (fold u) (fold_lt hu)
        (fold v) (fold_lt hv)).resolve_left (fun hn => hn h26)
    have ev0 : v = S := (fold_eq_zero hv).mp ev
    cases hu with
    | S => exact absurd eu (by decide)
    | @app u' c hu' hc =>
      obtain ⟨eu', ec⟩ :=
        (hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 (fold u') (fold_lt hu')
          (fold c) (fold_lt hc)).resolve_left (fun hn => hn eu)
      exact ⟨c, hc, by rw [ev0, (fold_eq_zero hu').mp eu'], ec⟩

/-- Every closed pure-`S` term `c` with `fold c = 6` or `fold c = 12` head-reduces to `S ⬝ S ⬝ y`. -/
theorem steps_SS_of_fold6_or_12 {c : Term} (hc : PureS c) (h : fold c = 6 ∨ fold c = 12) :
    ∃ y, PureS y ∧ Steps c (S ⬝ S ⬝ y) := by
  rcases h with h6 | h12
  · rcases shape6 hc h6 with rfl | rfl
    · exact ⟨S ⬝ S, .app .S .S, .refl _⟩
    · exact ⟨S ⬝ S, .app .S .S, .step (.S S S S) (.refl _)⟩
  · obtain ⟨z, hw⟩ := shape12 hc h12
    have hz : PureS z := (fold_wsteps hw hc).1.app_inv.2
    obtain ⟨a, y, hs, hca, _⟩ := hnf2_conv hc .S hz (Convertible.of_wsteps hw)
    have hpa := steps_pure hc hs
    have ea : a = S := (fold_eq_zero hpa.app_inv.1.app_inv.2).mp (fold_conv hpa.app_inv.1.app_inv.2 .S hca)
    rw [ea] at hs
    exact ⟨y, hpa.app_inv.2, hs⟩

/-- Any `x₁` with `fold x₁ = 26` satisfies `Steps (x₁ ⬝ S) (S ⬝ (S ⬝ S) ⬝ p) → ∃ y, PureS y ∧ p = y ⬝ S ⬝ (S ⬝ S) ∧ sz x₁ = sz y + 4`. -/
theorem fold26_step_S_SS {x₁ p : Term} (hx₁ : PureS x₁) (h26 : fold x₁ = 26)
    (hs : Steps (x₁ ⬝ S) (S ⬝ (S ⬝ S) ⬝ p)) :
    ∃ y, PureS y ∧ p = y ⬝ S ⬝ (S ⬝ S) ∧ sz x₁ = sz y + 4 := by
  obtain ⟨c, hc, ex₁, hc612⟩ := shape26 hx₁ h26
  obtain ⟨y, hy, hsc⟩ := steps_SS_of_fold6_or_12 hc hc612
  have hsz_c : sz c = sz y + 2 := lemma_SS_sz hc hsc
  have hred : Steps (x₁ ⬝ S) (S ⬝ (S ⬝ S) ⬝ (y ⬝ S ⬝ (S ⬝ S))) := by
    rw [ex₁]
    exact .step (.S c S S)
      ((steps_left (S ⬝ S) (steps_left S hsc)).trans
        (.step (.left (S ⬝ S) (.S S y S))
          (.step (.S S (y ⬝ S) (S ⬝ S)) (.refl _))))
  have eq : S ⬝ (S ⬝ S) ⬝ p = S ⬝ (S ⬝ S) ⬝ (y ⬝ S ⬝ (S ⬝ S)) := by
    rcases InfNF.steps_cmp hs hred with h | h
    · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h).symm
    · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h
  injection eq with _ ep
  refine ⟨y, hy, ep, ?_⟩
  rw [ex₁]
  show (1 + sz c) + 1 = sz y + 4
  omega

/-- A `fold = 17` term applied to `S` is already a `Whnf` and can never head-reduce to `S ⬝ (S ⬝ S) ⬝ p`. -/
theorem fold17_S_not_S_SS {x₁ p : Term} (hx₁ : PureS x₁) (h17 : fold x₁ = 17)
    (hs : Steps (x₁ ⬝ S) (S ⬝ (S ⬝ S) ⬝ p)) : False := by
  obtain ⟨r, _, ex₁⟩ := shape17_head hx₁ h17
  rw [ex₁] at hs h17
  have eq := InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ r, S, rfl⟩)) hs
  injection eq with eq1 _
  injection eq1 with _ eq2
  rw [← eq2] at h17
  exact absurd h17 (by decide)

/-- Size bound for `Steps e (S ⬝ x' ⬝ p')` when `fold x' = 6` and `fold (p' ⬝ (S ⬝ S)) = 31`. -/
theorem lemma_S_f6_sz {e x' p' : Term} (he : PureS e) (hx' : PureS x') (hx'6 : fold x' = 6)
    (hp'31 : fold (p' ⬝ (S ⬝ S)) = 31) (hs : Steps e (S ⬝ x' ⬝ p')) : sz p' + 1 ≤ sz e := by
  rcases Decidable.em (e = S ⬝ x' ⬝ p') with rfl | hne
  · have := sz_pos x'; show sz p' + 1 ≤ (1 + sz x') + sz p'; omega
  · obtain ⟨y, ep', _, hTD⟩ := lemma_TD he (plus_of_steps_ne hs hne)
    rcases hTD with ⟨um, eum, hss⟩ | ⟨x₃, p₃, q₃, hsx₃, hnx₃, epq₃, hxq₃⟩
    · have hum : PureS um := by rw [eum] at he; exact he.app_inv.1
      have hsz := lemma_SS_sz hum hss
      rw [eum, ep']; show (sz y + sz x') + 1 ≤ sz um + sz x'; omega
    · rcases shape6 hx' hx'6 with ex' | ex'
      · exfalso
        rw [ex'] at epq₃ ep'
        injection epq₃ with ep₃ eq₃
        rw [← ep₃, ← eq₃] at hsx₃
        rw [← eq₃] at hxq₃
        have hx₃ := (steps_pure he hsx₃).app_inv.1.app_inv.1.app_inv.2
        have hy := (steps_pure (.app hx₃ (.app .S .S)) hxq₃).app_inv.2
        have ex₃ : x₃ = S ⬝ S :=
          xq_SS_is_1 hx₃ (.app .S .S) hy hnx₃ (by intro h; cases h) hxq₃
        rw [ex₃] at hxq₃
        have ey : S ⬝ S ⬝ y = S ⬝ S ⬝ (S ⬝ S) :=
          InfNF.steps_from_hnf (.inr (.inr ⟨S, S ⬝ S, rfl⟩)) hxq₃
        injection ey with _ ey'
        rw [ep', ey'] at hp'31
        exact absurd hp'31 (by decide)
      · rw [ex'] at epq₃ ep'
        injection epq₃ with ep₃ eq₃
        rw [← ep₃, ← eq₃] at hsx₃
        rw [← eq₃] at hxq₃
        have hx₃ := (steps_pure he hsx₃).app_inv.1.app_inv.1.app_inv.2
        have hsz_x₃ : sz (x₃ ⬝ S) = sz y + 2 := lemma_SS_sz (.app hx₃ .S) hxq₃
        have ee : e = S ⬝ x₃ ⬝ (S ⬝ S ⬝ S) ⬝ S := by
          rcases Decidable.em (e = S ⬝ x₃ ⬝ (S ⬝ S ⬝ S) ⬝ S) with rfl | hne2
          · rfl
          · exfalso
            obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx₃ hne2
            obtain ⟨e₀, l₀, ee₀⟩ := step_app s0
            rcases last_root hsx₃ ee₀ he with ⟨_, eF, hsu₀⟩ | ⟨_, _, _, _, _, eS, _⟩
            · injection eF with eF1 eF2
              rw [← eF1] at hsu₀
              rw [← eF2] at ee₀
              have he₀ : PureS e₀ := by rw [ee₀] at he; exact he.app_inv.1
              rcases Decidable.em (e₀ = S ⬝ x₃ ⬝ (S ⬝ S ⬝ S)) with e0 | ne0
              · exact hne2 (by rw [ee₀, e0])
              · obtain ⟨_, eSSS', _, _⟩ := lemma_TD he₀ (plus_of_steps_ne hsu₀ ne0)
                injection eSSS' with _ ex₃S
                exact hnx₃ ex₃S.symm
            · injection eS with _ eS'
              cases eS'
        rw [ee, ep']
        have : sz (x₃ ⬝ S) = sz x₃ + 1 := rfl
        show (sz y + (((1 + 1) + 1) + 1)) + 1 ≤ ((1 + sz x₃) + ((1 + 1) + 1)) + 1; omega

/-- Size bound for `Steps e (S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ p')` when `fold (p' ⬝ S) = 31`. -/
theorem lemma_S_f16_sz {e p' : Term} (he : PureS e) (hp'31 : fold (p' ⬝ S) = 31)
    (hs : Steps e (S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ p')) : sz p' + 1 ≤ sz e := by
  rcases Decidable.em (e = S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ p') with rfl | hne
  · show sz p' + 1 ≤ (1 + ((1 + ((1 + 1) + 1)) + 1)) + sz p'; omega
  · obtain ⟨y, ep', _, hTD⟩ := lemma_TD he (plus_of_steps_ne hs hne)
    rcases hTD with ⟨um, eum, hss⟩ | ⟨x₃, p₃, q₃, hsx₃, _, epq₃, hxq₃⟩
    · have hum : PureS um := by rw [eum] at he; exact he.app_inv.1
      have hsz := lemma_SS_sz hum hss
      rw [eum, ep']
      show (sz y + ((1 + ((1 + 1) + 1)) + 1)) + 1 ≤ sz um + ((1 + ((1 + 1) + 1)) + 1); omega
    · injection epq₃ with ep₃ eq₃
      rw [← ep₃, ← eq₃] at hsx₃
      rw [← eq₃] at hxq₃
      have hx₃ := (steps_pure he hsx₃).app_inv.1.app_inv.1.app_inv.2
      have hsz_x₃ : sz (x₃ ⬝ S) = sz y + 2 := lemma_SS_sz (.app hx₃ .S) hxq₃
      rcases Decidable.em (e = S ⬝ x₃ ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ S) with rfl | hne2
      · rw [ep']
        have : sz (x₃ ⬝ S) = sz x₃ + 1 := rfl
        show (sz y + ((1 + ((1 + 1) + 1)) + 1)) + 1 ≤ ((1 + sz x₃) + (1 + ((1 + 1) + 1))) + 1; omega
      · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx₃ hne2
        obtain ⟨e₀, l₀, ee₀⟩ := step_app s0
        rcases last_root hsx₃ ee₀ he with ⟨_, eF, hsu₀⟩ | ⟨_, _, _, _, _, eS, _⟩
        · injection eF with eF1 eF2
          rw [← eF1] at hsu₀
          rw [← eF2] at ee₀
          have he₀ : PureS e₀ := by rw [ee₀] at he; exact he.app_inv.1
          rcases Decidable.em (e₀ = S ⬝ x₃ ⬝ (S ⬝ (S ⬝ S ⬝ S))) with e0 | ne0
          · rw [ee₀, e0, ep']
            have : sz (x₃ ⬝ S) = sz x₃ + 1 := rfl
            show (sz y + ((1 + ((1 + 1) + 1)) + 1)) + 1 ≤ ((1 + sz x₃) + (1 + ((1 + 1) + 1))) + 1; omega
          · exfalso
            obtain ⟨_, e5, _, _⟩ := lemma_TD he₀ (plus_of_steps_ne hsu₀ ne0)
            injection e5 with _ ex₃_eq
            rw [← ex₃_eq] at hxq₃
            have h1s : Steps (S ⬝ S ⬝ S ⬝ S) (S ⬝ S ⬝ (S ⬝ S)) := .step (.S S S S) (.refl _)
            have ey : S ⬝ S ⬝ y = S ⬝ S ⬝ (S ⬝ S) := by
              rcases InfNF.steps_cmp hxq₃ h1s with h | h
              · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h).symm
              · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h
            injection ey with _ ey'
            rw [ep', ey'] at hp'31
            exact absurd hp'31 (by decide)
        · injection eS with _ eS'
          cases eS'

/-- Size bound for `Steps u₀ (S ⬝ S ⬝ b' ⬝ (S ⬝ S))`: `sz b' + 4 ≤ sz u₀`. -/
theorem lemma_SS_b_SS_sz {u₀ b' : Term} (hu₀ : PureS u₀) (hs : Steps u₀ (S ⬝ S ⬝ b' ⬝ (S ⬝ S))) :
    sz b' + 4 ≤ sz u₀ := by
  rcases Decidable.em (u₀ = S ⬝ S ⬝ b' ⬝ (S ⬝ S)) with rfl | hne
  · show sz b' + 4 ≤ (((1 + 1) + sz b') + (1 + 1)); omega
  · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hs hne
    obtain ⟨u₁, l₁, eu₁⟩ := step_app s0
    rcases last_root hs eu₁ hu₀ with ⟨_, eF, hsu₁⟩ | ⟨x'', p'', q'', _, hsx'', eF, hxq''⟩
    · injection eF with eF1 eF2
      rw [← eF1] at hsu₁
      rw [← eF2] at eu₁
      have hu₁ : PureS u₁ := by rw [eu₁] at hu₀; exact hu₀.app_inv.1
      have hsz := lemma_SS_sz hu₁ hsu₁
      rw [eu₁]; show sz b' + 4 ≤ sz u₁ + (1 + 1); omega
    · injection eF with eF1 eF2
      injection eF2 with ep'' eq''
      rw [← ep'', ← eq''] at hsx''
      rw [← eq'', ← eF1] at hxq''
      have eu₀' : u₀ = S ⬝ x'' ⬝ S ⬝ S := steps_S_x_S_S_eq hu₀ hsx''
      have hx'' : PureS x'' := by rw [eu₀'] at hu₀; exact hu₀.app_inv.1.app_inv.1.app_inv.2
      have hsz := lemma_SS_sz (.app hx'' .S) hxq''
      rw [eu₀']
      have : sz (x'' ⬝ S) = sz x'' + 1 := rfl
      show sz b' + 4 ≤ (((1 + sz x'') + 1) + 1); omega

/-! ## Section 2: Block 21 Collapse (`no_S_St_w_v_w27`, `no_S_St_w_v_w12`, `block21_exact_12`) -/

/-- **Unconditional `S (S t w) v` obstruction for `fold w = 27`**: for all closed pure-`S` `t, v, w`
with `fold w = 27` (normalizing or not, hnf-less or not),
`¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v)`. -/
theorem no_S_St_w_v_w27 {t v w : Term} (ht : PureS t) (hv : PureS v) (hw : PureS w)
    (hw27 : fold w = 27) : ¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v) := by
  intro hfp
  have hcert := a6Close2CertB_eq
  simp only [a6Close2CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hcert
  have h_ft := hcert.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have h_y0 := hcert.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have h_x0q := hcert.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have h_p3b := hcert.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have h_p3x := hcert.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have h_f1lr2 := hcert.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have ht31 : fold t = 31 := by
    have ef : fold t = β (β 0 (β (β 0 (fold t)) 27)) (fold v) := by
      have e := fold_conv ht (.app (.app .S (.app (.app .S ht) hw)) hv) hfp
      show fold t = β (β 0 (β (β 0 (fold t)) 27)) (fold v)
      rw [← hw27]; exact e
    exact (h_ft (fold t) (fold_lt ht) (fold v) (fold_lt hv)).resolve_left (fun hn => hn ef.symm)
  suffices aux : ∀ (n : Nat) (u : Term), sz u ≤ n → PureS u → Convertible u t → False from
    aux (sz t) t (Nat.le_refl _) ht (.refl t)
  intro n
  induction n with
  | zero =>
    intro u hsz _ _; have := sz_pos u; exfalso; omega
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
    have hw'27 : fold w' = 27 := (fold_conv hw' hw hcw').trans hw27
    have hu'neS : u' ≠ S := by intro e; rw [e] at hu'31; exact absurd hu'31 (by decide)
    have hw'neS : w' ≠ S := by intro e; rw [e] at hw'27; exact absurd hw'27 (by decide)
    have h_a_forms :
        (a = S ⬝ u' ⬝ w') ∨
        (a = (S ⬝ S ⬝ S) ⬝ u' ∧ w' = S ⬝ u') ∨
        (∃ e₀ p, PureS e₀ ∧ PureS p ∧ a = e₀ ⬝ S ∧ Steps e₀ (S ⬝ (S ⬝ S) ⬝ p) ∧ u' = p ⬝ S) := by
      rcases Decidable.em (a = S ⬝ u' ⬝ w') with e | ne
      · exact .inl e
      · obtain ⟨y₀, ew', _, hTDa⟩ := lemma_TD ha (plus_of_steps_ne hsa ne)
        rcases hTDa with ⟨um, ea, hss⟩ | ⟨x₀, p, q, hsx₀, hnx₀, epq, hxq₀⟩
        · have hum : PureS um := by rw [ea] at ha; exact ha.app_inv.1
          have hy₀ : PureS y₀ := (steps_pure hum hss).app_inv.2
          have hy₀0 : fold y₀ = 0 := by
            have e : β (fold y₀) 31 = 27 := by rw [← hu'31]; rw [ew'] at hw'27; exact hw'27
            exact (h_y0 (fold y₀) (fold_lt hy₀)).resolve_left (fun hn => hn e)
          have ey₀ : y₀ = S := (fold_eq_zero hy₀).mp hy₀0
          rw [ey₀] at hss ew'
          have hum3 : fold um = 3 := (fold_wsteps hss.weak hum).2.symm
          have eum : um = S ⬝ S ⬝ S := shape3 hum hum3
          rw [eum] at ea
          exact .inr (.inl ⟨ea, ew'⟩)
        · have hpx₀ := steps_pure ha hsx₀
          have hx₀ := hpx₀.app_inv.1.app_inv.1.app_inv.2
          have hp := hpx₀.app_inv.1.app_inv.2
          have hq := hpx₀.app_inv.2
          have hy₀ : PureS y₀ := (steps_pure (.app hx₀ hq) hxq₀).app_inv.2
          have hy₀0 : fold y₀ = 0 := by
            have e : β (fold y₀) 31 = 27 := by rw [← hu'31]; rw [ew'] at hw'27; exact hw'27
            exact (h_y0 (fold y₀) (fold_lt hy₀)).resolve_left (fun hn => hn e)
          have ey₀ : y₀ = S := (fold_eq_zero hy₀).mp hy₀0
          rw [ey₀] at hxq₀
          have hx₀ne0 : fold x₀ ≠ 0 := fun h0 => hnx₀ ((fold_eq_zero hx₀).mp h0)
          have hx₀q3 : β (fold x₀) (fold q) = 3 := (fold_wsteps hxq₀.weak (.app hx₀ hq)).2.symm
          have hpair := h_x0q (fold x₀) (fold_lt hx₀) (fold q) (fold_lt hq)
          obtain ⟨hx₀1, hq0⟩ : fold x₀ = 1 ∧ fold q = 0 := by
            rcases hpair with (h1 | h2) | h3
            · exact absurd h1 hx₀ne0
            · exact absurd hx₀q3 h2
            · exact h3
          have ex₀ : x₀ = S ⬝ S := shape1 hx₀ hx₀1
          have eq0 : q = S := (fold_eq_zero hq).mp hq0
          rw [ex₀, eq0] at hsx₀
          rw [eq0] at epq
          rcases Decidable.em (a = S ⬝ (S ⬝ S) ⬝ p ⬝ S) with rfl | hne2
          · exact .inr (.inr ⟨S ⬝ (S ⬝ S) ⬝ p, p, .app (.app .S (.app .S .S)) hp, hp, rfl, .refl _, epq⟩)
          · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx₀ hne2
            obtain ⟨e₀, l₀, ee₀⟩ := step_app s0
            rcases last_root hsx₀ ee₀ ha with ⟨_, eF, hsu₀⟩ | ⟨_, _, _, _, _, eS, _⟩
            · injection eF with eF1 eF2
              rw [← eF1] at hsu₀
              rw [← eF2] at ee₀
              have he₀ : PureS e₀ := by rw [ee₀] at ha; exact ha.app_inv.1
              exact .inr (.inr ⟨e₀, p, he₀, hp, ee₀, hsu₀, epq⟩)
            · injection eS with _ eS'
              cases eS'
    have hsz_a : sz u' + 2 ≤ sz a := by
      rcases h_a_forms with rfl | ⟨rfl, _⟩ | ⟨e₀, p, he₀, _, rfl, hse₀, rfl⟩
      · have := sz_pos w'; show sz u' + 2 ≤ (1 + sz u') + sz w'; omega
      · show sz u' + 2 ≤ ((1 + 1) + 1) + sz u'; omega
      · have hsz_e₀ := lemma_S_SS_sz he₀ hse₀
        show (sz p + 1) + 2 ≤ sz e₀ + 1; omega
    rcases Decidable.em (u = S ⬝ a ⬝ b) with eu | neu
    · exact hlt_ih hu' hcu' (by rw [eu]; have : sz (S ⬝ a ⬝ b) = (1 + sz a) + sz b := rfl; have := sz_pos b; omega)
    · obtain ⟨y, _, _, hTD⟩ := lemma_TD hu (plus_of_steps_ne hs neu)
      rcases hTD with ⟨um, eum, _⟩ | ⟨x, p, q, hsx, hnx, epq, hxq⟩
      · exact hlt_ih hu' hcu' (by rw [eum]; have : sz (um ⬝ a) = sz um + sz a := rfl; have := sz_pos um; omega)
      · rcases h_a_forms with ea0 | ⟨ea1, _⟩ | ⟨e₀, p₀, he₀, hp₀, ea2, hse₀, eu'2⟩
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
                  have hb'0 : fold b' = 0 := by
                    have e : β (fold b') 27 = 27 := by
                      have ef : fold (b' ⬝ (S ⬝ u')) = 27 := ew'b ▸ hw'27
                      show β (fold b') 27 = 27
                      have ef' : β (fold b') (β 0 (fold u')) = 27 := ef
                      rw [hu'31] at ef'; exact ef'
                    exact (h_p3b (fold b') (fold_lt hb')).resolve_left (fun hn => hn e)
                  have hx'15 : β (fold x') 31 = 15 := by
                    have ef := (fold_wsteps hxq'.weak (.app hx' hu')).2.symm
                    show β (fold x') 31 = 15
                    rw [← hu'31]; refine ef.trans ?_
                    show β 4 (fold b') = 15; rw [hb'0]; rfl
                  exact h_p3x (fold x') (fold_lt hx') hx'15
            · injection eSu' with _ eu'SS
              rw [eu'SS] at hu'31
              exact absurd hu'31 (by decide)
        · -- Form 1: `a = (S ⬝ S ⬝ S) ⬝ u'`, `p = S ⬝ S ⬝ S`, `q = u'`, `x = S ⬝ S`.
          rw [ea1] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rw [← eq] at hxq
          have hx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
          have hy := (steps_pure (.app hx hu') hxq).app_inv.2
          have ex : x = S ⬝ S := xq_SS_is_1 hx hu' hy hnx hu'neS hxq
          rw [ex] at hsx
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S) ⬝ u') with eu2 | neu2
          · exact hlt_ih hu' hcu' (by rw [eu2]; exact sz_arg_lt _ u')
          · obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
            rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', eF, eu'b⟩ | ⟨b', _, eSSS⟩
            · rw [eF] at hsF
              rcases Decidable.em (u = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' ⬝ (S ⬝ S ⬝ S)) with euF | neuF
              · exact hlt_ih hu' hcu' (by
                  rw [eu'b, euF]
                  show sz b' + ((1 + 1) + 1) < ((1 + (1 + (1 + 1))) + sz b') + ((1 + 1) + 1); omega)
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
                      show sz b' + ((1 + 1) + 1) < ((1 + (1 + (1 + 1))) + sz b') + ((1 + 1) + 1); omega)
                  · obtain ⟨y', eb', _, hTD2⟩ := lemma_TD he₁ (plus_of_steps_ne hsu₀ ne1)
                    rcases hTD2 with ⟨um', eum', hss⟩ | ⟨x'', p'', q'', hsx'', hnx'', epq'', hxq''⟩
                    · have hum' : PureS um' := by rw [eum'] at he₁; exact he₁.app_inv.1
                      have hsz_um' := lemma_SS_sz hum' hss
                      exact hlt_ih hu' hcu' (by
                        rw [eu'b, eb', eu₁, eum']
                        show (sz y' + (1 + (1 + 1))) + ((1 + 1) + 1) <
                          (sz um' + (1 + (1 + 1))) + ((1 + 1) + 1); omega)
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
                      exact absurd hu'31 (by decide)
                · -- Branch 2 of `last_root`: `S ⬝ S ⬝ S = p' ⬝ q'`, so `p' = S ⬝ S`, `q' = S`, `x' = 15`.
                  injection eF' with eF1 eF2
                  injection eF2 with ep' eq'
                  rw [← ep', ← eq'] at hsx'
                  rw [← eq', ← eF1] at hxq'
                  have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                  have hb' := (steps_pure (.app hx' .S) hxq').app_inv.2
                  have hb'3 : β (fold b') 3 = 31 := by rw [eu'b] at hu'31; exact hu'31
                  have hx'0 : β (fold x') 0 = β 4 (fold b') :=
                    (fold_wsteps hxq'.weak (.app hx' .S)).2.symm
                  have hu31' : β (β (β 0 (fold x')) 1) 0 = 31 := by
                    have ef := (fold_wsteps hsx'.weak hu).2
                    rw [hu31] at ef; exact ef
                  have hx'15 : fold x' = 15 := by
                    rcases h_f1lr2 (fold x') (fold_lt hx') (fold b') (fold_lt hb') with
                      ((h1 | h2) | h3) | h4
                    · exact absurd hb'3 h1
                    · exact absurd hx'0 h2
                    · exact absurd hu31' h3
                    · exact h4
                  rw [shape15 hx' hx'15] at hxq'
                  have h3 : Steps (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S ⬝ S)
                      (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) :=
                    .step (.S (S ⬝ (S ⬝ S)) S S)
                      (.step (.S (S ⬝ S) S (S ⬝ S))
                        (.step (.S S (S ⬝ S) (S ⬝ (S ⬝ S))) (.refl _)))
                  have eb : S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' =
                      S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) := by
                    rcases InfNF.steps_cmp hxq' h3 with h | h
                    · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h).symm
                    · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h
                  injection eb with _ eb'
                  rw [eu'b, eb'] at hu'31
                  exact absurd hu'31 (by decide)
            · injection eSSS with _ eS_SS
              cases eS_SS
        · -- Form 2: `a = e₀ ⬝ S`, `Steps e₀ (S ⬝ (S ⬝ S) ⬝ p₀)`, `u' = p₀ ⬝ S`.
          rw [ea2] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rw [← eq] at hxq
          have hsz_e₀ : sz p₀ + 2 ≤ sz e₀ := lemma_S_SS_sz he₀ hse₀
          rcases Decidable.em (u = S ⬝ x ⬝ e₀ ⬝ S) with eu2 | neu2
          · exact hlt_ih hu' hcu' (by
              rw [eu2, eu'2]; have := sz_pos x
              show sz p₀ + 1 < ((1 + sz x) + sz e₀) + 1; omega)
          · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx neu2
            obtain ⟨u₀, l₀, eu₀⟩ := step_app s0
            rcases last_root hsx eu₀ hu with ⟨_, eF', hsu₀⟩ | ⟨_, _, _, _, _, eS', _⟩
            · injection eF' with eF1 eF2
              rw [← eF1] at hsu₀
              rw [← eF2] at eu₀
              have hu₀ : PureS u₀ := by rw [eu₀] at hu; exact hu.app_inv.1
              rcases Decidable.em (u₀ = S ⬝ x ⬝ e₀) with e0 | ne0
              · exact hlt_ih hu' hcu' (by
                  rw [eu₀, e0, eu'2]; have := sz_pos x
                  show sz p₀ + 1 < ((1 + sz x) + sz e₀) + 1; omega)
              · obtain ⟨y', ee₀', _, hTD2⟩ := lemma_TD hu₀ (plus_of_steps_ne hsu₀ ne0)
                rcases hTD2 with ⟨um', eum', hss⟩ | ⟨x', p', q', hsx', _, epq', hxq'⟩
                · have hum' : PureS um' := by rw [eum'] at hu₀; exact hu₀.app_inv.1
                  have hsz_um' := lemma_SS_sz hum' hss
                  exact hlt_ih hu' hcu' (by
                    rw [eu₀, eum', eu'2]
                    have h1 : sz e₀ = sz y' + sz x := by rw [ee₀']; rfl
                    show sz p₀ + 1 < (sz um' + sz x) + 1; omega)
                · rcases lemma_S_SS_forms he₀ hse₀ with he₀0 | ⟨um₁, y₁, _, _, he₀1, _, ep₀1, hsz_um₁⟩ |
                      ⟨x₁, y₁, _, _, he₀2, _, _, _, _⟩
                  · rw [he₀0] at ee₀'
                    injection ee₀' with _ ex_p₀
                    rw [← ex_p₀] at hxq
                    rw [← eu'2] at hxq
                    have hy := (steps_pure hu' hxq).app_inv.2
                    have h1 : fold u' = β 1 (fold y) := (fold_wsteps hxq.weak hu').2.symm
                    rw [hu'31] at h1
                    have hbad : (r38.all fun k => β 1 k != 31) = true := by decide +kernel
                    simp only [r38, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hbad
                    exact hbad (fold y) (fold_lt hy) h1.symm
                  · rw [he₀1] at ee₀'
                    injection ee₀' with ey' exSS
                    rw [← exSS] at epq'
                    injection epq' with ep'S eq'S
                    rw [← ep'S, ← eq'S] at hsx'
                    rw [← eq'S, ← ey'] at hxq'
                    have eu₀' : u₀ = S ⬝ x' ⬝ S ⬝ S := steps_S_x_S_S_eq hu₀ hsx'
                    have hx' : PureS x' := by rw [eu₀'] at hu₀; exact hu₀.app_inv.1.app_inv.1.app_inv.2
                    have hsz_x' : sz (x' ⬝ S) = sz um₁ + 2 := lemma_SS_sz (.app hx' .S) hxq'
                    exact hlt_ih hu' hcu' (by
                      rw [eu₀, eu₀', eu'2, ep₀1]
                      have : sz (x' ⬝ S) = sz x' + 1 := rfl
                      show (sz y₁ + (1 + 1)) + 1 < (((1 + sz x') + 1) + 1) + 1; omega)
                  · rw [he₀2] at ee₀'
                    injection ee₀' with _ exS
                    exact hnx exS.symm
            · injection eS' with _ eS''
              cases eS''

/-- **Block 21 `(1, 3)` eliminated unconditionally**: `f = S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S)` has no
pointwise fixed point in closed pure `S`. -/
theorem no_fp_block21_1_3 {t : Term} (ht : PureS t) :
    ¬ Convertible (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S) ⬝ t) t := by
  intro hc
  have ht31 : fold t = 31 := by
    have hb := a6Close2CertB_eq
    simp only [a6Close2CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
      bne_iff_ne, ne_eq, beq_iff_eq] at hb
    have ef : β 21 (fold t) = fold t :=
      fold_conv (.app (.app (.app .S (.app .S .S)) (.app (.app .S .S) .S)) ht) ht hc
    exact (hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 (fold t) (fold_lt ht)).resolve_left
      (fun hn => hn ef)
  have hred : WSteps (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S) ⬝ t)
      (S ⬝ (S ⬝ t ⬝ (S ⬝ t)) ⬝ (t ⬝ (S ⬝ S ⬝ S ⬝ t))) :=
    .step (.S (S ⬝ S) (S ⬝ S ⬝ S) t)
      (.step (.S S t (S ⬝ S ⬝ S ⬝ t))
        (.step (.left (t ⬝ (S ⬝ S ⬝ S ⬝ t)) (.right S (.S S S t))) (.refl _)))
  have hw27 : fold (S ⬝ t) = 27 := by show β 0 (fold t) = 27; rw [ht31]; rfl
  exact no_S_St_w_v_w27 ht
    (.app ht (.app (.app (.app .S .S) .S) ht)) (.app .S ht) hw27
    (hc.symm.trans (Convertible.of_wsteps hred))

/-- **Unconditional `S (S t w) v` obstruction for `fold w = 12`**: for all closed pure-`S` `t, v, w`
with `fold w = 12` (normalizing or not, hnf-less or not),
`¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v)`. -/
theorem no_S_St_w_v_w12 {t v w : Term} (ht : PureS t) (hv : PureS v) (hw : PureS w)
    (hw12 : fold w = 12) : ¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v) := by
  intro hfp
  have hcert := a6Close2CertB_eq
  simp only [a6Close2CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hcert
  have h_blk21 := hcert.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have h_ft    := hcert.1.1.1.1.1.1.1.1.1.1.1.1.2
  have h_y0    := hcert.1.1.1.1.1.1.1.1.1.1.1.2
  have h_x0q   := hcert.1.1.1.1.1.1.1.1.1.1.2
  have h_p3b   := hcert.1.1.1.1.1.1.1.1.1.2
  have h_p3x   := hcert.1.1.1.1.1.1.1.1.2
  have h_f1lrA := hcert.1.1.1.1.1.1.2
  have h_f1lrB := hcert.1.1.1.1.1.2
  have h_f2x1  := hcert.1.1.1.1.2
  have ht31 : fold t = 31 := by
    have ef : fold t = β (β 0 (β (β 0 (fold t)) 12)) (fold v) := by
      have e := fold_conv ht (.app (.app .S (.app (.app .S ht) hw)) hv) hfp
      show fold t = β (β 0 (β (β 0 (fold t)) 12)) (fold v)
      rw [← hw12]; exact e
    exact (h_ft (fold t) (fold_lt ht) (fold v) (fold_lt hv)).resolve_left (fun hn => hn ef.symm)
  suffices aux : ∀ (n : Nat) (u : Term), sz u ≤ n → PureS u → Convertible u t → False from
    aux (sz t) t (Nat.le_refl _) ht (.refl t)
  intro n
  induction n with
  | zero =>
    intro u hsz _ _; have := sz_pos u; exfalso; omega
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
    have hw'12 : fold w' = 12 := (fold_conv hw' hw hcw').trans hw12
    have hu'neS : u' ≠ S := by intro e; rw [e] at hu'31; exact absurd hu'31 (by decide)
    have hw'neS : w' ≠ S := by intro e; rw [e] at hw'12; exact absurd hw'12 (by decide)
    have h_a_forms :
        (a = S ⬝ u' ⬝ w') ∨
        (∃ um, PureS um ∧ a = um ⬝ u' ∧ fold um = 6 ∧ w' = S ⬝ S ⬝ u') ∨
        (∃ e₀ p, PureS e₀ ∧ PureS p ∧ a = e₀ ⬝ (S ⬝ S) ∧ Steps e₀ (S ⬝ (S ⬝ S) ⬝ p) ∧ u' = p ⬝ (S ⬝ S)) ∨
        (∃ x₁ y₁, PureS x₁ ∧ PureS y₁ ∧ a = S ⬝ x₁ ⬝ S ⬝ S ∧ u' = (y₁ ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) ∧
          sz x₁ = sz y₁ + 4) ∨
        (∃ e₀ p, PureS e₀ ∧ PureS p ∧ a = e₀ ⬝ S ∧ Steps e₀ (S ⬝ (S ⬝ S ⬝ S) ⬝ p) ∧ u' = p ⬝ S) := by
      rcases Decidable.em (a = S ⬝ u' ⬝ w') with e | ne
      · exact .inl e
      · obtain ⟨y₀, ew', _, hTDa⟩ := lemma_TD ha (plus_of_steps_ne hsa ne)
        rcases hTDa with ⟨um, ea, hss⟩ | ⟨x₀, p, q, hsx₀, hnx₀, epq, hxq₀⟩
        · have hum : PureS um := by rw [ea] at ha; exact ha.app_inv.1
          have hy₀ : PureS y₀ := (steps_pure hum hss).app_inv.2
          have hy₀1 : fold y₀ = 1 := by
            have e : β (fold y₀) 31 = 12 := by rw [← hu'31]; rw [ew'] at hw'12; exact hw'12
            exact (h_y0 (fold y₀) (fold_lt hy₀)).resolve_left (fun hn => hn e)
          have ey₀ : y₀ = S ⬝ S := shape1 hy₀ hy₀1
          rw [ey₀] at hss ew'
          have hum6 : fold um = 6 := (fold_wsteps hss.weak hum).2.symm
          exact .inr (.inl ⟨um, hum, ea, hum6, ew'⟩)
        · have hpx₀ := steps_pure ha hsx₀
          have hx₀ := hpx₀.app_inv.1.app_inv.1.app_inv.2
          have hp := hpx₀.app_inv.1.app_inv.2
          have hq := hpx₀.app_inv.2
          have hy₀ : PureS y₀ := (steps_pure (.app hx₀ hq) hxq₀).app_inv.2
          have hy₀1 : fold y₀ = 1 := by
            have e : β (fold y₀) 31 = 12 := by rw [← hu'31]; rw [ew'] at hw'12; exact hw'12
            exact (h_y0 (fold y₀) (fold_lt hy₀)).resolve_left (fun hn => hn e)
          have ey₀ : y₀ = S ⬝ S := shape1 hy₀ hy₀1
          rw [ey₀] at hxq₀
          have hx₀ne0 : fold x₀ ≠ 0 := fun h0 => hnx₀ ((fold_eq_zero hx₀).mp h0)
          have hx₀q6 : β (fold x₀) (fold q) = 6 := (fold_wsteps hxq₀.weak (.app hx₀ hq)).2.symm
          have hpair := h_x0q (fold x₀) (fold_lt hx₀) (fold q) (fold_lt hq)
          have hcases : (fold x₀ = 1 ∧ fold q = 1) ∨ (fold x₀ = 3 ∧ fold q = 0) := by
            rcases hpair with (h1 | h2) | h3
            · exact absurd h1 hx₀ne0
            · exact absurd hx₀q6 h2
            · exact h3
          rcases hcases with ⟨hx₀1, hq1⟩ | ⟨hx₀3, hq0⟩
          · have ex₀ : x₀ = S ⬝ S := shape1 hx₀ hx₀1
            have eq1 : q = S ⬝ S := shape1 hq hq1
            rw [ex₀, eq1] at hsx₀
            rw [eq1] at epq
            rcases Decidable.em (a = S ⬝ (S ⬝ S) ⬝ p ⬝ (S ⬝ S)) with rfl | hne2
            · exact .inr (.inr (.inl ⟨S ⬝ (S ⬝ S) ⬝ p, p, .app (.app .S (.app .S .S)) hp, hp, rfl, .refl _, epq⟩))
            · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx₀ hne2
              obtain ⟨e₀, l₀, ee₀⟩ := step_app s0
              rcases last_root hsx₀ ee₀ ha with ⟨_, eF, hsu₀⟩ | ⟨x₁, p₁, q₁, _, hsx₁, eF, hxq₁⟩
              · injection eF with eF1 eF2
                rw [← eF1] at hsu₀
                rw [← eF2] at ee₀
                have he₀ : PureS e₀ := by rw [ee₀] at ha; exact ha.app_inv.1
                exact .inr (.inr (.inl ⟨e₀, p, he₀, hp, ee₀, hsu₀, epq⟩))
              · injection eF with eF1 eF2
                injection eF2 with ep₁ eq₁
                rw [← ep₁, ← eq₁] at hsx₁
                rw [← eq₁, ← eF1] at hxq₁
                have ea_lit : a = S ⬝ x₁ ⬝ S ⬝ S := steps_S_x_S_S_eq ha hsx₁
                have hx₁ : PureS x₁ := by rw [ea_lit] at ha; exact ha.app_inv.1.app_inv.1.app_inv.2
                have hp1 : β (fold p) 1 = 31 := by rw [epq] at hu'31; exact hu'31
                have hx₁0 : β (fold x₁) 0 = β 2 (fold p) :=
                  (fold_wsteps hxq₁.weak (.app hx₁ .S)).2.symm
                have ha31 : β (β (β 0 (fold x₁)) 0) 0 = 31 := by
                  have ef := (fold_wsteps hsa.weak ha).2
                  rw [ea_lit] at ef
                  have hf : fold (S ⬝ u' ⬝ w') = 31 := by
                    show β (β 0 (fold u')) (fold w') = 31; rw [hu'31, hw'12]; rfl
                  rw [hf] at ef; exact ef.symm
                have hx₁_cases : fold x₁ = 17 ∨ fold x₁ = 26 := by
                  rcases h_f2x1 (fold x₁) (fold_lt hx₁) (fold p) (fold_lt hp) with
                    ((h1 | h2) | h3) | h4
                  · exact absurd hp1 h1
                  · exact absurd hx₁0 h2
                  · exact absurd ha31 h3
                  · exact h4
                rcases hx₁_cases with hx₁17 | hx₁26
                · exact absurd (fold17_S_not_S_SS hx₁ hx₁17 hxq₁) (by intro h; exact h)
                · obtain ⟨y₁, hy₁, ep_eq, hsz_x₁⟩ := fold26_step_S_SS hx₁ hx₁26 hxq₁
                  rw [ep_eq] at epq
                  exact .inr (.inr (.inr (.inl ⟨x₁, y₁, hx₁, hy₁, ea_lit, epq, hsz_x₁⟩)))
          · have ex₀ : x₀ = S ⬝ S ⬝ S := shape3 hx₀ hx₀3
            have eq0 : q = S := (fold_eq_zero hq).mp hq0
            rw [ex₀, eq0] at hsx₀
            rw [eq0] at epq
            rcases Decidable.em (a = S ⬝ (S ⬝ S ⬝ S) ⬝ p ⬝ S) with rfl | hne2
            · exact .inr (.inr (.inr (.inr ⟨S ⬝ (S ⬝ S ⬝ S) ⬝ p, p, .app (.app .S (.app (.app .S .S) .S)) hp, hp, rfl, .refl _, epq⟩)))
            · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx₀ hne2
              obtain ⟨e₀, l₀, ee₀⟩ := step_app s0
              rcases last_root hsx₀ ee₀ ha with ⟨_, eF, hsu₀⟩ | ⟨_, _, _, _, _, eS, _⟩
              · injection eF with eF1 eF2
                rw [← eF1] at hsu₀
                rw [← eF2] at ee₀
                have he₀ : PureS e₀ := by rw [ee₀] at ha; exact ha.app_inv.1
                exact .inr (.inr (.inr (.inr ⟨e₀, p, he₀, hp, ee₀, hsu₀, epq⟩)))
              · injection eS with _ eS'
                cases eS'
    have hsz_a : sz u' + 2 ≤ sz a := by
      rcases h_a_forms with rfl | ⟨um, hum, rfl, hum6, _⟩ | ⟨e₀, p, he₀, _, rfl, hse₀, rfl⟩ |
          ⟨x₁, y₁, _, _, rfl, rfl, hsz_x₁⟩ | ⟨e₀, p, he₀, _, rfl, hse₀, rfl⟩
      · have := sz_pos w'; show sz u' + 2 ≤ (1 + sz u') + sz w'; omega
      · rcases shape6 hum hum6 with rfl | rfl
        · show sz u' + 2 ≤ ((1 + 1) + (1 + 1)) + sz u'; omega
        · show sz u' + 2 ≤ (((1 + 1) + 1) + 1) + sz u'; omega
      · have hsz_e₀ := lemma_S_SS_sz he₀ hse₀
        show (sz p + (1 + 1)) + 2 ≤ sz e₀ + (1 + 1); omega
      · show (((sz y₁ + 1) + (1 + 1)) + (1 + 1)) + 2 ≤ (((1 + sz x₁) + 1) + 1); omega
      · have hsz_e₀ := lemma_S_SSS_sz he₀ hse₀
        show (sz p + 1) + 2 ≤ sz e₀ + 1; omega
    rcases Decidable.em (u = S ⬝ a ⬝ b) with eu | neu
    · exact hlt_ih hu' hcu' (by rw [eu]; have : sz (S ⬝ a ⬝ b) = (1 + sz a) + sz b := rfl; have := sz_pos b; omega)
    · obtain ⟨y, _, _, hTD⟩ := lemma_TD hu (plus_of_steps_ne hs neu)
      rcases hTD with ⟨um, eum, _⟩ | ⟨x, p, q, hsx, hnx, epq, hxq⟩
      · exact hlt_ih hu' hcu' (by rw [eum]; have : sz (um ⬝ a) = sz um + sz a := rfl; have := sz_pos um; omega)
      · rcases h_a_forms with ea0 | ⟨um, hum, ea1, hum6, _⟩ | ⟨e₀, p₀, he₀, hp₀, ea2, hse₀, eu'2⟩ |
            ⟨x₁, y₁, _, _, ea3, eu'3, hsz_x₁⟩ | ⟨e₀, p₀, he₀, hp₀, ea4, hse₀, eu'4⟩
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
                  have hb'1 : fold b' = 1 := by
                    have e : β (fold b') 27 = 12 := by
                      have ef : fold (b' ⬝ (S ⬝ u')) = 12 := ew'b ▸ hw'12
                      have ef' : β (fold b') (β 0 (fold u')) = 12 := ef
                      rw [hu'31] at ef'; exact ef'
                    exact (h_p3b (fold b') (fold_lt hb')).resolve_left (fun hn => hn e)
                  have hx'22 : β (fold x') 31 = β 4 1 := by
                    have ef := (fold_wsteps hxq'.weak (.app hx' hu')).2.symm
                    show β (fold x') 31 = β 4 1
                    rw [← hu'31]; refine ef.trans ?_
                    show β 4 (fold b') = β 4 1; rw [hb'1]
                  have hx'4 : fold x' = 4 :=
                    (h_p3x (fold x') (fold_lt hx')).resolve_left (fun hn => hn hx'22)
                  rw [shape4 hx' hx'4] at hxq'
                  have eq := InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ (S ⬝ S), u', rfl⟩)) hxq'
                  injection eq with _ eu'b'
                  rw [← eu'b', hb'1] at hu'31
                  exact absurd hu'31 (by decide)
            · injection eSu' with _ eu'SS
              rw [eu'SS] at hu'31
              exact absurd hu'31 (by decide)
        · -- Form 1: `a = um ⬝ u'`, `fold um = 6`, `p = um`, `q = u'`, `x = S ⬝ S`.
          rw [ea1] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rw [← eq] at hxq
          have hx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
          have hy := (steps_pure (.app hx hu') hxq).app_inv.2
          have ex : x = S ⬝ S := xq_SS_is_1 hx hu' hy hnx hu'neS hxq
          rw [ex] at hsx
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ um ⬝ u') with eu2 | neu2
          · exact hlt_ih hu' hcu' (by rw [eu2]; exact sz_arg_lt _ u')
          · obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
            rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', eF, eu'b⟩ | ⟨b', eF, eum_eq⟩
            · rw [eF] at hsF
              rcases Decidable.em (u = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' ⬝ um) with euF | neuF
              · exact hlt_ih hu' hcu' (by
                  rw [eu'b, euF]
                  show sz b' + sz um < ((1 + (1 + (1 + 1))) + sz b') + sz um; omega)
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
                      show sz b' + sz um < ((1 + (1 + (1 + 1))) + sz b') + sz um; omega)
                  · obtain ⟨y', eb', _, hTD2⟩ := lemma_TD he₁ (plus_of_steps_ne hsu₀ ne1)
                    rcases hTD2 with ⟨um', eum', hss⟩ | ⟨x'', p'', q'', hsx'', hnx'', epq'', hxq''⟩
                    · have hum' : PureS um' := by rw [eum'] at he₁; exact he₁.app_inv.1
                      have hsz_um' := lemma_SS_sz hum' hss
                      exact hlt_ih hu' hcu' (by
                        rw [eu'b, eb', eu₁, eum']
                        show (sz y' + (1 + (1 + 1))) + sz um < (sz um' + (1 + (1 + 1))) + sz um; omega)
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
                      have h31' : β 12 6 = 31 := by
                        rw [← hum6]; rw [eu'b, eb'] at hu'31; exact hu'31
                      exact absurd h31' (by decide)
                · injection eF' with eF1 eF2
                  rcases shape6 hum hum6 with eum1 | eum2
                  · rw [eum1] at eF2
                    injection eF2 with ep' eq'
                    rw [← ep', ← eq'] at hsx'
                    rw [← eq', ← eF1] at hxq'
                    have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                    have hb' := (steps_pure (.app hx' (.app .S .S)) hxq').app_inv.2
                    have hb'6 : β (fold b') 6 = 31 := by rw [← hum6]; rw [eu'b] at hu'31; exact hu'31
                    have hx'1 : β (fold x') 1 = β 4 (fold b') :=
                      (fold_wsteps hxq'.weak (.app hx' (.app .S .S))).2.symm
                    have hu31' : β (β (β 0 (fold x')) 1) 1 = 31 := by
                      have ef := (fold_wsteps hsx'.weak hu).2
                      rw [hu31] at ef; exact ef
                    have hx'_cases : fold x' = 4 ∨ fold x' = 7 := by
                      rcases h_f1lrA (fold x') (fold_lt hx') (fold b') (fold_lt hb') with
                        ((h1 | h2) | h3) | h4
                      · exact absurd hb'6 h1
                      · exact absurd hx'1 h2
                      · exact absurd hu31' h3
                      · exact h4
                    rcases hx'_cases with hx'4 | hx'7
                    · rw [shape4 hx' hx'4] at hxq'
                      have eq := InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ (S ⬝ S), S ⬝ S, rfl⟩)) hxq'
                      injection eq with _ eb'
                      rw [eu'b, eb', eum1] at hu'31
                      exact absurd hu'31 (by decide)
                    · rw [shape7 hx' hx'7] at hxq'
                      have h2s : Steps (S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ S))
                          (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) :=
                        .step (.S (S ⬝ S) S (S ⬝ S))
                          (.step (.S S (S ⬝ S) (S ⬝ (S ⬝ S))) (.refl _))
                      have eb : S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' =
                          S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) := by
                        rcases InfNF.steps_cmp hxq' h2s with h | h
                        · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h).symm
                        · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h
                      injection eb with _ eb'
                      rw [eu'b, eb', eum1] at hu'31
                      exact absurd hu'31 (by decide)
                  · rw [eum2] at eF2
                    injection eF2 with ep' eq'
                    rw [← ep', ← eq'] at hsx'
                    rw [← eq', ← eF1] at hxq'
                    have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                    have hb' := (steps_pure (.app hx' .S) hxq').app_inv.2
                    have hb'6 : β (fold b') 6 = 31 := by rw [← hum6]; rw [eu'b] at hu'31; exact hu'31
                    have hx'0 : β (fold x') 0 = β 4 (fold b') :=
                      (fold_wsteps hxq'.weak (.app hx' .S)).2.symm
                    have hu31' : β (β (β 0 (fold x')) 3) 0 = 31 := by
                      have ef := (fold_wsteps hsx'.weak hu).2
                      rw [hu31] at ef; exact ef
                    have hx'15 : fold x' = 15 := by
                      rcases h_f1lrB (fold x') (fold_lt hx') (fold b') (fold_lt hb') with
                        ((h1 | h2) | h3) | h4
                      · exact absurd hb'6 h1
                      · exact absurd hx'0 h2
                      · exact absurd hu31' h3
                      · exact h4
                    rw [shape15 hx' hx'15] at hxq'
                    have h3 : Steps (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S ⬝ S)
                        (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) :=
                      .step (.S (S ⬝ (S ⬝ S)) S S)
                        (.step (.S (S ⬝ S) S (S ⬝ S))
                          (.step (.S S (S ⬝ S) (S ⬝ (S ⬝ S))) (.refl _)))
                    have eb : S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' =
                        S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) := by
                      rcases InfNF.steps_cmp hxq' h3 with h | h
                      · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h).symm
                      · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h
                    injection eb with _ eb'
                    rw [eu'b, eb', eum2] at hu'31
                    exact absurd hu'31 (by decide)
            · -- `lemma_P3` branch 2: `um = b' ⬝ (S ⬝ S)` and `F' = S ⬝ S ⬝ b' ⬝ (S ⬝ S) ⬝ u'`.
              rcases shape6 hum hum6 with eum1 | eum2
              · rw [eum1] at eum_eq
                injection eum_eq with eb' _
                rw [eF, ← eb'] at hsF
                rcases Decidable.em (u = S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ u') with euF | neuF
                · exact hlt_ih hu' hcu' (by rw [euF]; exact sz_arg_lt _ u')
                · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsF neuF
                  obtain ⟨e₁, l₁, eu₁⟩ := step_app s0
                  rcases last_root hsF eu₁ hu with ⟨_, eF', _⟩ | ⟨x', p', q', _, hsx', eF', hxq'⟩
                  · injection eF' with _ eF2
                    rw [← eF2] at eu₁
                    exact hlt_ih hu' hcu' (by rw [eu₁]; exact sz_arg_lt e₁ u')
                  · injection eF' with eF1 eF2
                    rw [← eF1] at hxq'
                    have hpx' := steps_pure hu hsx'
                    have hx' := hpx'.app_inv.1.app_inv.1.app_inv.2
                    have hp' := hpx'.app_inv.1.app_inv.2
                    have hq' := hpx'.app_inv.2
                    have h21 : β (fold x') (fold q') = 21 :=
                      (fold_wsteps hxq'.weak (.app hx' hq')).2.symm
                    have hcases21 :=
                      (h_blk21 (fold x') (fold_lt hx') (fold q') (fold_lt hq')).resolve_left
                        (fun hn => hn h21)
                    rcases hcases21 with (⟨hx'2, _⟩ | ⟨hx'6, hq'1⟩) | ⟨hx'16, hq'0⟩
                    · -- `x' = S ⬝ (S ⬝ S)`: `x' ⬝ q'` is a `Whnf`, cannot step to `S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S)`.
                      rw [shape2 hx' hx'2] at hxq'
                      have h0 := InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ S, q', rfl⟩)) hxq'
                      injection h0 with h0a _
                      injection h0a with h0b _
                      cases h0b
                    · -- `(6, 1)`: `fold x' = 6`, `q' = S ⬝ S`, `u' = p' ⬝ (S ⬝ S)`.
                      have eq'1 : q' = S ⬝ S := shape1 hq' hq'1
                      rw [eq'1] at hsx' eF2
                      have hp'31 : fold (p' ⬝ (S ⬝ S)) = 31 := by rw [← eF2]; exact hu'31
                      rcases Decidable.em (u = S ⬝ x' ⬝ p' ⬝ (S ⬝ S)) with euF2 | neuF2
                      · exact hlt_ih hu' hcu' (by
                          rw [euF2, eF2]; have := sz_pos x'
                          show sz p' + (1 + 1) < ((1 + sz x') + sz p') + (1 + 1); omega)
                      · obtain ⟨_, s1, _⟩ := plus_of_steps_ne hsx' neuF2
                        obtain ⟨u₀, l₀, eu₀⟩ := step_app s1
                        rcases last_root hsx' eu₀ hu with ⟨_, eF'', hsu₀⟩ | ⟨x₂, p₂, q₂, _, hsx₂, eF'', hxq₂⟩
                        · injection eF'' with eF1' eF2'
                          rw [← eF1'] at hsu₀
                          rw [← eF2'] at eu₀
                          have hu₀ : PureS u₀ := by rw [eu₀] at hu; exact hu.app_inv.1
                          have hsz_u₀ := lemma_S_f6_sz hu₀ hx' hx'6 hp'31 hsu₀
                          exact hlt_ih hu' hcu' (by
                            rw [eu₀, eF2]; show sz p' + (1 + 1) < sz u₀ + (1 + 1); omega)
                        · injection eF'' with eF1' eF2'
                          injection eF2' with ep₂ eq₂
                          rw [← ep₂, ← eq₂] at hsx₂
                          rw [← eq₂, ← eF1'] at hxq₂
                          have eu_lit : u = S ⬝ x₂ ⬝ S ⬝ S := steps_S_x_S_S_eq hu hsx₂
                          have hx₂ : PureS x₂ := by rw [eu_lit] at hu; exact hu.app_inv.1.app_inv.1.app_inv.2
                          have hsz_x₂ := lemma_S_f6_sz (.app hx₂ .S) hx' hx'6 hp'31 hxq₂
                          exact hlt_ih hu' hcu' (by
                            rw [eu_lit, eF2]
                            have : sz (x₂ ⬝ S) = sz x₂ + 1 := rfl
                            show sz p' + (1 + 1) < (((1 + sz x₂) + 1) + 1); omega)
                    · -- `(16, 0)`: `x' = S ⬝ (S ⬝ S ⬝ S) ⬝ S`, `q' = S`, `u' = p' ⬝ S`.
                      have ex'16 : x' = S ⬝ (S ⬝ S ⬝ S) ⬝ S := shape16 hx' hx'16
                      have eq'0 : q' = S := (fold_eq_zero hq').mp hq'0
                      rw [ex'16, eq'0] at hsx'
                      rw [eq'0] at eF2
                      have hp'31 : fold (p' ⬝ S) = 31 := by rw [← eF2]; exact hu'31
                      rcases Decidable.em (u = S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ p' ⬝ S) with euF2 | neuF2
                      · exact hlt_ih hu' hcu' (by
                          rw [euF2, eF2]
                          show sz p' + 1 < ((1 + ((1 + ((1 + 1) + 1)) + 1)) + sz p') + 1; omega)
                      · obtain ⟨_, s1, _⟩ := plus_of_steps_ne hsx' neuF2
                        obtain ⟨u₀, l₀, eu₀⟩ := step_app s1
                        rcases last_root hsx' eu₀ hu with ⟨_, eF'', hsu₀⟩ | ⟨_, _, _, _, _, eS'', _⟩
                        · injection eF'' with eF1' eF2'
                          rw [← eF1'] at hsu₀
                          rw [← eF2'] at eu₀
                          have hu₀ : PureS u₀ := by rw [eu₀] at hu; exact hu.app_inv.1
                          have hsz_u₀ := lemma_S_f16_sz hu₀ hp'31 hsu₀
                          exact hlt_ih hu' hcu' (by
                            rw [eu₀, eF2]; show sz p' + 1 < sz u₀ + 1; omega)
                        · injection eS'' with _ eS'''
                          cases eS'''
              · rw [eum2] at eum_eq
                injection eum_eq with _ eS_SS
                cases eS_SS
        · -- Form 2a: `a = e₀ ⬝ (S ⬝ S)`, `Steps e₀ (S ⬝ (S ⬝ S) ⬝ p₀)`, `u' = p₀ ⬝ (S ⬝ S)`.
          rw [ea2] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rw [← eq] at hxq
          have hx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
          have hy := (steps_pure (.app hx (.app .S .S)) hxq).app_inv.2
          have ex : x = S ⬝ S := xq_SS_is_1 hx (.app .S .S) hy hnx (by intro h; cases h) hxq
          rw [ex] at hsx
          have hsz_e₀ : sz p₀ + 2 ≤ sz e₀ := lemma_S_SS_sz he₀ hse₀
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ e₀ ⬝ (S ⬝ S)) with eu2 | neu2
          · exact hlt_ih hu' hcu' (by
              rw [eu2, eu'2]; show sz p₀ + (1 + 1) < ((1 + (1 + 1)) + sz e₀) + (1 + 1); omega)
          · obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
            rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', _, eSS⟩ | ⟨b', eF, ee₀b⟩
            · injection eSS with _ ee₀S
              rw [← ee₀S] at hse₀
              have hS := InfNF.steps_from_hnf (.inl rfl) hse₀
              cases hS
            · -- `e₀ = b' ⬝ (S ⬝ S)` and `Steps u (S ⬝ S ⬝ b' ⬝ (S ⬝ S) ⬝ (S ⬝ S))`.
              rw [eF] at hsF
              rcases lemma_S_SS_forms he₀ hse₀ with he₀0 | ⟨um₁, y₁, _, _, he₀1, _, ep₀1, hsz_um₁⟩ |
                  ⟨x₁, y₁, _, _, he₀2, _, _, ep₀2, hsz_x₁⟩
              · rw [he₀0] at ee₀b
                injection ee₀b with _ ep₀SS
                rw [eu'2, ep₀SS] at hu'31
                exact absurd hu'31 (by decide)
              · rw [he₀1] at ee₀b
                injection ee₀b with eb' _
                rw [← eb'] at hsF
                rcases Decidable.em (u = S ⬝ S ⬝ um₁ ⬝ (S ⬝ S) ⬝ (S ⬝ S)) with euF | neuF
                · exact hlt_ih hu' hcu' (by
                    rw [euF, eu'2, ep₀1]
                    show (sz y₁ + (1 + 1)) + (1 + 1) <
                      (((1 + 1) + sz um₁) + (1 + 1)) + (1 + 1); omega)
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
                      show (sz y₁ + (1 + 1)) + (1 + 1) < sz u₀ + (1 + 1); omega)
                  · injection eF' with eF1 eF2
                    injection eF2 with ep' eq'
                    rw [← ep', ← eq'] at hsx'
                    rw [← eq', ← eF1] at hxq'
                    have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                    have hsz_x'S := lemma_SS_b_SS_sz (.app hx' .S) hxq'
                    have eu_lit : u = S ⬝ x' ⬝ S ⬝ S := steps_S_x_S_S_eq hu hsx'
                    exact hlt_ih hu' hcu' (by
                      rw [eu_lit, eu'2, ep₀1]
                      have : sz (x' ⬝ S) = sz x' + 1 := rfl
                      show (sz y₁ + (1 + 1)) + (1 + 1) < (((1 + sz x') + 1) + 1); omega)
              · rw [he₀2] at ee₀b
                injection ee₀b with eb' _
                rw [← eb'] at hsF
                rcases Decidable.em (u = S ⬝ S ⬝ (S ⬝ x₁ ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ S)) with euF | neuF
                · exact hlt_ih hu' hcu' (by
                    rw [euF, eu'2, ep₀2]
                    show (sz y₁ + (1 + 1)) + (1 + 1) <
                      (((1 + 1) + ((1 + sz x₁) + 1)) + (1 + 1)) + (1 + 1); omega)
                · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsF neuF
                  obtain ⟨u₀, l₀, eu₀⟩ := step_app s0
                  rcases last_root hsF eu₀ hu with ⟨_, eF', hsu₀⟩ | ⟨x', p', q', _, hsx', eF', hxq'⟩
                  · injection eF' with eF1 eF2
                    rw [← eF1] at hsu₀
                    rw [← eF2] at eu₀
                    have hu₀ : PureS u₀ := by rw [eu₀] at hu; exact hu.app_inv.1
                    have hsz_u₀ := lemma_SS_b_SS_sz hu₀ hsu₀
                    exact hlt_ih hu' hcu' (by
                      rw [eu₀, eu'2, ep₀2]
                      have : sz (S ⬝ x₁ ⬝ S) = (1 + sz x₁) + 1 := rfl
                      show (sz y₁ + (1 + 1)) + (1 + 1) < sz u₀ + (1 + 1); omega)
                  · injection eF' with eF1 eF2
                    injection eF2 with ep' eq'
                    rw [← ep', ← eq'] at hsx'
                    rw [← eq', ← eF1] at hxq'
                    have eu_lit : u = S ⬝ x' ⬝ S ⬝ S := steps_S_x_S_S_eq hu hsx'
                    have hx' : PureS x' := by rw [eu_lit] at hu; exact hu.app_inv.1.app_inv.1.app_inv.2
                    have hsz_x'S := lemma_SS_b_SS_sz (.app hx' .S) hxq'
                    exact hlt_ih hu' hcu' (by
                      rw [eu_lit, eu'2, ep₀2]
                      have : sz (x' ⬝ S) = sz x' + 1 := rfl
                      have : sz (S ⬝ x₁ ⬝ S) = (1 + sz x₁) + 1 := rfl
                      show (sz y₁ + (1 + 1)) + (1 + 1) < (((1 + sz x') + 1) + 1); omega)
        · -- Form 2b: `a = S ⬝ x₁ ⬝ S ⬝ S`, `u' = (y₁ ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)`, `sz x₁ = sz y₁ + 4`.
          rw [ea3] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rcases Decidable.em (u = S ⬝ x ⬝ (S ⬝ x₁ ⬝ S) ⬝ S) with eu2 | neu2
          · exact hlt_ih hu' hcu' (by
              rw [eu2, eu'3]; have := sz_pos x
              show (((sz y₁ + 1) + (1 + 1)) + (1 + 1)) <
                ((1 + sz x) + ((1 + sz x₁) + 1)) + 1; omega)
          · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx neu2
            obtain ⟨u₀, l₀, eu₀⟩ := step_app s0
            rcases last_root hsx eu₀ hu with ⟨_, eF', hsu₀⟩ | ⟨_, _, _, _, _, eS', _⟩
            · injection eF' with eF1 eF2
              rw [← eF1] at hsu₀
              rw [← eF2] at eu₀
              have hu₀ : PureS u₀ := by rw [eu₀] at hu; exact hu.app_inv.1
              rcases Decidable.em (u₀ = S ⬝ x ⬝ (S ⬝ x₁ ⬝ S)) with e0 | ne0
              · exact hlt_ih hu' hcu' (by
                  rw [eu₀, e0, eu'3]; have := sz_pos x
                  show (((sz y₁ + 1) + (1 + 1)) + (1 + 1)) <
                    ((1 + sz x) + ((1 + sz x₁) + 1)) + 1; omega)
              · obtain ⟨y', eSx₁S, _, hTD2⟩ := lemma_TD hu₀ (plus_of_steps_ne hsu₀ ne0)
                rcases hTD2 with ⟨um', eum', hss⟩ | ⟨_, _, _, _, _, _, _⟩
                · have hum' : PureS um' := by rw [eum'] at hu₀; exact hu₀.app_inv.1
                  have hsz_um' := lemma_SS_sz hum' hss
                  exact hlt_ih hu' hcu' (by
                    rw [eu₀, eum', eu'3]
                    have h1 : sz (S ⬝ x₁ ⬝ S) = sz y' + sz x := by rw [eSx₁S]; rfl
                    have h2 : sz (S ⬝ x₁ ⬝ S) = (1 + sz x₁) + 1 := rfl
                    show (((sz y₁ + 1) + (1 + 1)) + (1 + 1)) < (sz um' + sz x) + 1; omega)
                · injection eSx₁S with _ exS
                  exact hnx exS.symm
            · injection eS' with _ eS''
              cases eS''
        · -- Form 2c: `a = e₀ ⬝ S`, `Steps e₀ (S ⬝ (S ⬝ S ⬝ S) ⬝ p₀)`, `u' = p₀ ⬝ S`.
          rw [ea4] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rw [← eq] at hxq
          have hsz_e₀ : sz p₀ + 2 ≤ sz e₀ := lemma_S_SSS_sz he₀ hse₀
          rcases Decidable.em (u = S ⬝ x ⬝ e₀ ⬝ S) with eu2 | neu2
          · exact hlt_ih hu' hcu' (by
              rw [eu2, eu'4]; have := sz_pos x
              show sz p₀ + 1 < ((1 + sz x) + sz e₀) + 1; omega)
          · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx neu2
            obtain ⟨u₀, l₀, eu₀⟩ := step_app s0
            rcases last_root hsx eu₀ hu with ⟨_, eF', hsu₀⟩ | ⟨_, _, _, _, _, eS', _⟩
            · injection eF' with eF1 eF2
              rw [← eF1] at hsu₀
              rw [← eF2] at eu₀
              have hu₀ : PureS u₀ := by rw [eu₀] at hu; exact hu.app_inv.1
              rcases Decidable.em (u₀ = S ⬝ x ⬝ e₀) with e0 | ne0
              · exact hlt_ih hu' hcu' (by
                  rw [eu₀, e0, eu'4]; have := sz_pos x
                  show sz p₀ + 1 < ((1 + sz x) + sz e₀) + 1; omega)
              · obtain ⟨y', ee₀', _, hTD2⟩ := lemma_TD hu₀ (plus_of_steps_ne hsu₀ ne0)
                rcases hTD2 with ⟨um', eum', hss⟩ | ⟨x', p', q', hsx', _, epq', hxq'⟩
                · have hum' : PureS um' := by rw [eum'] at hu₀; exact hu₀.app_inv.1
                  have hsz_um' := lemma_SS_sz hum' hss
                  exact hlt_ih hu' hcu' (by
                    rw [eu₀, eum', eu'4]
                    have h1 : sz e₀ = sz y' + sz x := by rw [ee₀']; rfl
                    show sz p₀ + 1 < (sz um' + sz x) + 1; omega)
                · rcases lemma_S_SSS_forms he₀ hse₀ with he₀0 | ⟨um₁, y₁, _, _, he₀1, _, ep₀1, hsz_um₁⟩ |
                      ⟨x₁, y₁, _, _, he₀2, _, _, _, _⟩
                  · rw [he₀0] at ee₀'
                    injection ee₀' with _ ex_p₀
                    rw [← ex_p₀] at hxq
                    rw [← eu'4] at hxq
                    have hy := (steps_pure hu' hxq).app_inv.2
                    have h1 : fold u' = β 1 (fold y) := (fold_wsteps hxq.weak hu').2.symm
                    rw [hu'31] at h1
                    have hbad : (r38.all fun k => β 1 k != 31) = true := by decide +kernel
                    simp only [r38, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hbad
                    exact hbad (fold y) (fold_lt hy) h1.symm
                  · rw [he₀1] at ee₀'
                    injection ee₀' with ey' exSSS
                    rw [← exSSS] at epq'
                    injection epq' with ep'SS eq'S
                    rw [← ep'SS, ← eq'S] at hsx'
                    rw [← eq'S, ← ey'] at hxq'
                    have hsz_u₀ : sz x' + 4 ≤ sz u₀ := by
                      rcases Decidable.em (u₀ = S ⬝ x' ⬝ (S ⬝ S) ⬝ S) with rfl | hne3
                      · show sz x' + 4 ≤ ((1 + sz x') + (1 + 1)) + 1; omega
                      · exfalso
                        obtain ⟨_, s1, _⟩ := plus_of_steps_ne hsx' hne3
                        obtain ⟨u₁, l₁, eu₁⟩ := step_app s1
                        rcases last_root hsx' eu₁ hu₀ with ⟨_, eF1', hsu₁⟩ | ⟨_, _, _, _, _, eS'', _⟩
                        · injection eF1' with eF1a eF1b
                          rw [← eF1a] at hsu₁
                          rw [← eF1b] at eu₁
                          have hu₁ : PureS u₁ := by rw [eu₁] at hu₀; exact hu₀.app_inv.1
                          rcases Decidable.em (u₁ = S ⬝ x' ⬝ (S ⬝ S)) with e1 | ne1
                          · exact hne3 (by rw [eu₁, e1])
                          · obtain ⟨_, eSS', _, _⟩ := lemma_TD hu₁ (plus_of_steps_ne hsu₁ ne1)
                            injection eSS' with _ ex'S
                            rw [← ex'S] at hxq'
                            have h0 := InfNF.steps_from_hnf (.inr (.inl ⟨S, rfl⟩)) hxq'
                            cases h0
                        · injection eS'' with _ eS'''
                          cases eS'''
                    have hx' := (steps_pure hu₀ hsx').app_inv.1.app_inv.1.app_inv.2
                    have hsz_x' : sz (x' ⬝ S) = sz um₁ + 2 := lemma_SS_sz (.app hx' .S) hxq'
                    exact hlt_ih hu' hcu' (by
                      rw [eu₀, eu'4, ep₀1]
                      have : sz (x' ⬝ S) = sz x' + 1 := rfl
                      show (sz y₁ + ((1 + 1) + 1)) + 1 < sz u₀ + 1; omega)
                  · rw [he₀2] at ee₀'
                    injection ee₀' with _ exS
                    exact hnx exS.symm
            · injection eS' with _ eS''
              cases eS''

/-- **Block 21 `(1, 6)` eliminated unconditionally**: every `f = S ⬝ (S ⬝ S) ⬝ x` with `fold x = 6`
(`S ⬝ S ⬝ (S ⬝ S)` and `S ⬝ S ⬝ S ⬝ S`) has no pointwise fixed point in closed pure `S`. -/
theorem no_fp_block21_1_6 {x t : Term} (hx : PureS x) (ht : PureS t) (hx6 : fold x = 6) :
    ¬ Convertible (S ⬝ (S ⬝ S) ⬝ x ⬝ t) t := by
  intro hc
  have ht31 : fold t = 31 := by
    have hb := a6Close2CertB_eq
    simp only [a6Close2CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
      bne_iff_ne, ne_eq, beq_iff_eq] at hb
    have ef : β 21 (fold t) = fold t := by
      have e := fold_conv (.app (.app (.app .S (.app .S .S)) hx) ht) ht hc
      show β 21 (fold t) = fold t
      have hf21 : fold (S ⬝ (S ⬝ S) ⬝ x) = 21 := by
        show β 2 (fold x) = 21; rw [hx6]; rfl
      rw [← hf21]; exact e
    exact (hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 (fold t) (fold_lt ht)).resolve_left
      (fun hn => hn ef)
  have hxred : WSteps x (S ⬝ S ⬝ (S ⬝ S)) := by
    rcases shape6 hx hx6 with rfl | rfl
    · exact .refl _
    · exact .single (.S S S S)
  have hred : WSteps (S ⬝ (S ⬝ S) ⬝ x ⬝ t)
      (S ⬝ (S ⬝ t ⬝ (S ⬝ S ⬝ t)) ⬝ (t ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ t))) :=
    (WSteps.left t (WSteps.right (S ⬝ (S ⬝ S)) hxred)).trans
      (.step (.S (S ⬝ S) (S ⬝ S ⬝ (S ⬝ S)) t)
        (.step (.S S t (S ⬝ S ⬝ (S ⬝ S) ⬝ t))
          (.step (.left (t ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ t)) (.right S (.S S (S ⬝ S) t))) (.refl _))))
  have hw12 : fold (S ⬝ S ⬝ t) = 12 := by show β 1 (fold t) = 12; rw [ht31]; rfl
  exact no_S_St_w_v_w12 ht
    (.app ht (.app (.app (.app .S .S) (.app .S .S)) ht))
    (.app (.app .S .S) ht) hw12
    (hc.symm.trans (Convertible.of_wsteps hred))

/-- **Block 21 Collapse (`block21_exact_12`)**: any closed pure-`S` A6 fixed point `f ⬝ t =_β t`
with `fold f = 21` must have `fold t = 31` and `f = S ⬝ (S ⬝ S) ⬝ x` with `fold x = 12`
(eliminating `(2, 3)`, `(2, 6)`, `(6, 1)`, and `(16, 0)` unconditionally). -/
theorem block21_exact_12 {f t : Term} (hf : PureS f) (ht : PureS t) (h21 : fold f = 21)
    (hc : Convertible (f ⬝ t) t) :
    fold t = 31 ∧ ∃ x, PureS x ∧ f = S ⬝ (S ⬝ S) ⬝ x ∧ fold x = 12 := by
  have hb := a6Close2CertB_eq
  simp only [a6Close2CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  have ht31 : fold t = 31 := by
    have ef : β 21 (fold t) = fold t := by rw [← h21]; exact fold_conv (.app hf ht) ht hc
    exact (hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 (fold t) (fold_lt ht)).resolve_left
      (fun hn => hn ef)
  refine ⟨ht31, ?_⟩
  cases hf with
  | S => exact absurd h21 (by decide)
  | @app u v hu hv =>
    have hcases :=
      (hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 (fold u) (fold_lt hu)
        (fold v) (fold_lt hv)).resolve_left (fun hn => hn h21)
    rcases hcases with (⟨eu, hv_cases⟩ | ⟨eu6, ev1⟩) | ⟨eu16, ev0⟩
    · have eu2 : u = S ⬝ (S ⬝ S) := shape2 hu eu
      rcases hv_cases with (ev3 | ev6) | ev12
      · exfalso
        rw [eu2, shape3 hv ev3] at hc
        exact no_fp_block21_1_3 ht hc
      · exfalso
        rw [eu2] at hc
        exact no_fp_block21_1_6 hv ht ev6 hc
      · exact ⟨v, hv, by rw [eu2], ev12⟩
    · exfalso
      rw [shape1 hv ev1] at hc
      have hred : WSteps (u ⬝ (S ⬝ S)) (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S))) := by
        rcases shape6 hu eu6 with rfl | rfl
        · exact .single (.S S (S ⬝ S) (S ⬝ S))
        · exact .step (.left (S ⬝ S) (.S S S S)) (.single (.S S (S ⬝ S) (S ⬝ S)))
      exact no_fp_block21_1_6 (.app (.app .S .S) (.app .S .S)) ht rfl
        ((Convertible.of_wsteps (WSteps.left t hred)).symm.trans hc)
    · exfalso
      rw [shape16 hu eu16, (fold_eq_zero hv).mp ev0] at hc
      have hred : WSteps (S ⬝ (S ⬝ S ⬝ S) ⬝ S ⬝ S) (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S))) :=
        .step (.S (S ⬝ S ⬝ S) S S)
          (.step (.left (S ⬝ S) (.S S S S)) (.single (.S S (S ⬝ S) (S ⬝ S))))
      exact no_fp_block21_1_6 (.app (.app .S .S) (.app .S .S)) ht rfl
        ((Convertible.of_wsteps (WSteps.left t hred)).symm.trans hc)

/-! ## Section 3: Block 15 & Block 14 Bridges (Wall 2 → Wall 3) -/

/-- **Block 15 → Wall 3 Bridge (`block15_forces_bot_left_comb`)**:
any closed pure-`S` A6 fixed point `f ⬝ t =_β t` with `fold f = 15` satisfies:
- `f = S ⬝ (S ⬝ (S ⬝ S)) ⬝ S`, `fold t = 31`,
- `u₁ := t ⬝ (S ⬝ t)` is hnf-less (`fold u₁ = 36`) and satisfies the left-comb self-embedding
  `Convertible u₁ (u₁ ⬝ (S ⬝ t) ⬝ ((S ⬝ t) ⬝ u₁ ⬝ (S ⬝ t)))`, and
- for every `u =_β u₁`, `FirstStable` yields a 2-frame spine `u →* f₁ ⬝ w₁`, `f₁ →* f₂ ⬝ (S ⬝ t')`
  with `f₂ =_β u₁` and `t' =_β t` (matching Block 16's `FirstStable` structure). -/
theorem block15_forces_bot_left_comb {f t u : Term} (hf : PureS f) (ht : PureS t) (hu : PureS u)
    (h15 : fold f = 15) (hc : Convertible (f ⬝ t) t) (hcu : Convertible u (t ⬝ (S ⬝ t))) :
    f = S ⬝ (S ⬝ (S ⬝ S)) ⬝ S ∧ fold t = 31 ∧ fold (t ⬝ (S ⬝ t)) = 36 ∧
      Convertible (t ⬝ (S ⬝ t))
        ((t ⬝ (S ⬝ t)) ⬝ (S ⬝ t) ⬝ ((S ⬝ t) ⬝ (t ⬝ (S ⬝ t)) ⬝ (S ⬝ t))) ∧
      ∃ f₁ w₁ f₂ t', PureS f₁ ∧ PureS w₁ ∧ PureS f₂ ∧ PureS t' ∧
        FirstStable u f₁ w₁ ∧ FirstStable f₁ f₂ (S ⬝ t') ∧
        Convertible f₁ ((t ⬝ (S ⬝ t)) ⬝ (S ⬝ t)) ∧
        Convertible w₁ ((S ⬝ t) ⬝ (t ⬝ (S ⬝ t)) ⬝ (S ⬝ t)) ∧
        Convertible f₂ (t ⬝ (S ⬝ t)) ∧ Convertible t' t := by
  have hb := a6Close2CertB_eq
  simp only [a6Close2CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  have ef : f = S ⬝ (S ⬝ (S ⬝ S)) ⬝ S := shape15 hf h15
  have ht31 : fold t = 31 := by
    have e : β 15 (fold t) = fold t := by rw [← h15]; exact fold_conv (.app hf ht) ht hc
    exact (hb.1.2 (fold t) (fold_lt ht)).resolve_left (fun hn => hn e)
  let u₁ : Term := t ⬝ (S ⬝ t)
  have hu₁ : PureS u₁ := .app ht (.app .S ht)
  have hu₁36 : fold u₁ = 36 := by show β (fold t) (β 0 (fold t)) = 36; rw [ht31]; rfl
  have hred : WSteps (f ⬝ t) (S ⬝ u₁ ⬝ ((S ⬝ t) ⬝ u₁)) := by
    rw [ef]
    exact .step (.S (S ⬝ (S ⬝ S)) S t)
      (.step (.S (S ⬝ S) t (S ⬝ t))
        (.step (.S S (S ⬝ t) (t ⬝ (S ⬝ t))) (.refl _)))
  have ht_eq : Convertible t (S ⬝ u₁ ⬝ ((S ⬝ t) ⬝ u₁)) := hc.symm.trans (Convertible.of_wsteps hred)
  have hu₁_comb : Convertible u₁ (u₁ ⬝ (S ⬝ t) ⬝ ((S ⬝ t) ⬝ u₁ ⬝ (S ⬝ t))) := by
    obtain ⟨w, hw1, hw2⟩ := conv_iff_join.mp ht_eq
    have hleft : Convertible (t ⬝ (S ⬝ t)) (S ⬝ u₁ ⬝ ((S ⬝ t) ⬝ u₁) ⬝ (S ⬝ t)) :=
      conv_iff_join.mpr ⟨w ⬝ (S ⬝ t), WSteps.left (S ⬝ t) hw1, WSteps.left (S ⬝ t) hw2⟩
    exact hleft.trans (Convertible.of_wsteps (WSteps.single (.S u₁ ((S ⬝ t) ⬝ u₁) (S ⬝ t))))
  have hu36 : fold u = 36 := (fold_conv hu hu₁ hcu).trans hu₁36
  have hu₁St36 : fold (u₁ ⬝ (S ⬝ t)) = 36 := by
    show β (fold u₁) (β 0 (fold t)) = 36; rw [hu₁36, ht31]; rfl
  obtain ⟨f₁, w₁, hF₁⟩ := firstStable_exists hu hu36
  have hp1 := steps_pure hu hF₁.1
  have hf₁ := hp1.app_inv.1
  have hw₁ := hp1.app_inv.2
  obtain ⟨cw₁, cf₁⟩ := lemma_T hu
    (.app (.app hu₁ (.app .S ht)) (.app (.app (.app .S ht) hu₁) (.app .S ht)))
    (hcu.trans hu₁_comb) hF₁.1 hF₁.2.1 (.refl _) hu₁St36
  obtain ⟨f₂, w₂, hF₂⟩ := firstStable_exists hf₁ hF₁.2.1
  have hp2 := steps_pure hf₁ hF₂.1
  have hf₂ := hp2.app_inv.1
  have hw₂ := hp2.app_inv.2
  obtain ⟨cw₂, cf₂⟩ := lemma_T hf₁ (.app hu₁ (.app .S ht)) cf₁ hF₂.1 hF₂.2.1 (.refl _) hu₁36
  obtain ⟨t', ew₂, ct'⟩ := hnf1_conv hw₂ ht cw₂
  have ht' : PureS t' := by rw [ew₂] at hw₂; exact hw₂.app_inv.2
  rw [ew₂] at hF₂
  exact ⟨ef, ht31, hu₁36, hu₁_comb, f₁, w₁, f₂, t', hf₁, hw₁, hf₂, ht', hF₁, hF₂, cf₁, cw₁, cf₂, ct'⟩

/-- **Block 14 `(8, 0)` → `S (S t w) v` Bridge (`block14_exact_S_St_w_v`)**:
any closed pure-`S` A6 fixed point `f ⬝ t =_β t` with `fold f = 14` must have the unique literal
`f = S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S`, `fold t = 31`, `fold (t ⬝ (S ⬝ t)) = 36`, and
`Convertible t (S ⬝ (S ⬝ t ⬝ (t ⬝ (S ⬝ t))) ⬝ ((t ⬝ (S ⬝ t)) ⬝ (S ⬝ t ⬝ (t ⬝ (S ⬝ t)))))`. -/
theorem block14_exact_S_St_w_v {f t : Term} (hf : PureS f) (ht : PureS t) (h14 : fold f = 14)
    (hc : Convertible (f ⬝ t) t) :
    f = S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S ∧ fold t = 31 ∧ fold (t ⬝ (S ⬝ t)) = 36 ∧
      Convertible t (S ⬝ (S ⬝ t ⬝ (t ⬝ (S ⬝ t))) ⬝ ((t ⬝ (S ⬝ t)) ⬝ (S ⬝ t ⬝ (t ⬝ (S ⬝ t))))) := by
  obtain ⟨ef, ht31⟩ := block14_exact hf ht h14 hc
  have hu36 : fold (t ⬝ (S ⬝ t)) = 36 := by show β (fold t) (β 0 (fold t)) = 36; rw [ht31]; rfl
  have hred : WSteps (f ⬝ t)
      (S ⬝ (S ⬝ t ⬝ (t ⬝ (S ⬝ t))) ⬝ ((t ⬝ (S ⬝ t)) ⬝ (S ⬝ t ⬝ (t ⬝ (S ⬝ t))))) := by
    rw [ef]
    exact .step (.S (S ⬝ (S ⬝ (S ⬝ S))) S t)
      (.step (.S (S ⬝ (S ⬝ S)) t (S ⬝ t))
        (.step (.S (S ⬝ S) (S ⬝ t) (t ⬝ (S ⬝ t)))
          (.step (.S S (t ⬝ (S ⬝ t)) (S ⬝ t ⬝ (t ⬝ (S ⬝ t))))
            (.refl _))))
  exact ⟨ef, ht31, hu36, hc.symm.trans (Convertible.of_wsteps hred)⟩

/-! ## Section 4: Diagonal Self-Application `p ⬝ p ≠_β p` (Wall 3) -/

/-- **No diagonal self-application fixed point on any of the 37 HNF blocks (`no_diag_fp_of_hnf`)**:
for every closed pure-`S` term `p` with a head normal form (`fold p ≠ 36`),
`¬ Convertible (p ⬝ p) p`. -/
theorem no_diag_fp_of_hnf {p : Term} (hp : PureS p) (hne : fold p ≠ 36) :
    ¬ Convertible (p ⬝ p) p := by
  intro hc
  have hb := a6Close2CertB_eq
  simp only [a6Close2CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  have ef : β (fold p) (fold p) = fold p := fold_conv (.app hp hp) hp hc
  exact hne ((hb.2 (fold p) (fold_lt hp)).resolve_left (fun hn => hn ef))

/-- **Diagonal self-application forces hnf-less `fold = 36` and self-similar `FirstStable` spine**:
if `Convertible (p ⬝ p) p` for closed pure-`S` `p`, then `fold p = 36`, and for every `u =_β p`,
the unique `FirstStable u f₁ w₁` satisfies `Convertible f₁ p`, `Convertible w₁ p`, and
`fold w₁ = 36` (every tooth along the infinite `FirstStable` spine is convertible to `p` itself). -/
theorem diag_fp_forces_bot_and_self_tooth {p u : Term} (hp : PureS p) (hu : PureS u)
    (hc : Convertible (p ⬝ p) p) (hcu : Convertible u p) :
    fold p = 36 ∧
      ∃ f₁ w₁, PureS f₁ ∧ PureS w₁ ∧ FirstStable u f₁ w₁ ∧
        Convertible f₁ p ∧ Convertible w₁ p ∧ fold w₁ = 36 := by
  have hp36 : fold p = 36 := by
    rcases Decidable.em (fold p = 36) with h36 | hne
    · exact h36
    · exact absurd hc (no_diag_fp_of_hnf hp hne)
  have hu36 : fold u = 36 := (fold_conv hu hp hcu).trans hp36
  obtain ⟨f₁, w₁, hF₁⟩ := firstStable_exists hu hu36
  have hp1 := steps_pure hu hF₁.1
  have hf₁ := hp1.app_inv.1
  have hw₁ := hp1.app_inv.2
  obtain ⟨cw₁, cf₁⟩ := lemma_T hu (.app hp hp) (hcu.trans hc.symm) hF₁.1 hF₁.2.1 (.refl _) hp36
  have hw₁36 : fold w₁ = 36 := (fold_conv hw₁ hp cw₁).trans hp36
  exact ⟨hp36, f₁, w₁, hf₁, hw₁, hF₁, cf₁, cw₁, hw₁36⟩

/-- Every `FirstStable` tooth at every depth `d` of any `u =_β p` for a diagonal fixed point
`p ⬝ p =_β p` must have fold `36`. -/
theorem diag_fp_toothFold?_eq_36 {p : Term} (hp : PureS p) (hc : Convertible (p ⬝ p) p) :
    ∀ (d fuel k : Nat) {u : Term}, PureS u → Convertible u p →
      toothFold? fuel d u = some k → k = 36 := by
  intro d
  induction d with
  | zero =>
    intro fuel k u hu hcu htf
    obtain ⟨_, f₁, w₁, _, _, hF₁, _, _, hw₁36⟩ :=
      diag_fp_forces_bot_and_self_tooth hp hu hc hcu
    cases hfs : firstStable? fuel u with
    | none => simp only [toothFold?, hfs] at htf; cases htf
    | some fw =>
      obtain ⟨f', w'⟩ := fw
      simp only [toothFold?, hfs] at htf
      injection htf with ek
      have hF' := firstStable?_sound fuel hu hfs
      obtain ⟨cw, _⟩ := lemma_T hu hu (.refl u) hF'.1 hF'.2.1 hF₁.1 hF₁.2.1
      have hw' := (steps_pure hu hF'.1).app_inv.2
      have hw₁ := (steps_pure hu hF₁.1).app_inv.2
      rw [← ek]
      exact (fold_conv hw' hw₁ cw).trans hw₁36
  | succ d ih =>
    intro fuel k u hu hcu htf
    obtain ⟨_, f₁, _, _, _, hF₁, cf₁, _, _⟩ :=
      diag_fp_forces_bot_and_self_tooth hp hu hc hcu
    cases hfs : firstStable? fuel u with
    | none => simp only [toothFold?, hfs] at htf; cases htf
    | some fw =>
      obtain ⟨f', w'⟩ := fw
      simp only [toothFold?, hfs] at htf
      have hF' := firstStable?_sound fuel hu hfs
      obtain ⟨_, cf'⟩ := lemma_T hu hu (.refl u) hF'.1 hF'.2.1 hF₁.1 hF₁.2.1
      have hf' := (steps_pure hu hF'.1).app_inv.1
      exact ih fuel k hf' (cf'.trans cf₁) htf

/-- Any hypothetical diagonal fixed point `p ⬝ p =_β p` is non-convertible to any term `v`
having a `FirstStable` tooth of fold `≠ 36` at any depth `d`. -/
theorem diag_fp_not_conv_of_toothFold?_ne {p v : Term} (hp : PureS p) (hv : PureS v)
    (hc : Convertible (p ⬝ p) p) {fuel d k : Nat} (htf : toothFold? fuel d v = some k)
    (hne : k ≠ 36) : ¬ Convertible p v :=
  fun hpv => hne (diag_fp_toothFold?_eq_36 hp hc d fuel k hv hpv.symm htf)

/-- **Diagonal fixed points are non-convertible to all 5 canonical `fold = 36` witnesses
with a non-36 tooth** (`t13`, `w10`, `w9`, `W8`, `XT`). -/
theorem diag_fp_not_conv_canonical {p : Term} (hp : PureS p) (hc : Convertible (p ⬝ p) p) :
    ¬ Convertible p FireSubgrammar.t13 ∧
    ¬ Convertible p FireNonCollapsing.w10 ∧
    ¬ Convertible p FireNonCollapsing.w9 ∧
    ¬ Convertible p ClassicOpen.W8 ∧
    ¬ Convertible p ClassicOpen.XT := by
  have h := ClassicOpen.canonTeethB_eq
  simp only [ClassicOpen.canonTeethB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, t13_0⟩, _⟩, _⟩, _⟩, w10_2⟩,
    _⟩, w9_1⟩, _⟩, _⟩, w8_1⟩, _⟩, xt_0⟩, _⟩ := h
  exact
    ⟨diag_fp_not_conv_of_toothFold?_ne hp FireSubgrammar.t13_pure hc t13_0 (by decide),
     diag_fp_not_conv_of_toothFold?_ne hp FireNonCollapsing.w10_pure hc w10_2 (by decide),
     diag_fp_not_conv_of_toothFold?_ne hp FireNonCollapsing.w9_pure hc w9_1 (by decide),
     diag_fp_not_conv_of_toothFold?_ne hp ClassicOpen.W8_pure hc w8_1 (by decide),
     diag_fp_not_conv_of_toothFold?_ne hp ClassicOpen.XT_pure hc xt_0 (by decide)⟩

end A6Close2
