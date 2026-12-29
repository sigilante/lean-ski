import Ski.A6Close2
import Ski.SDynamicsMin
import Ski.SDynamicsGrowth
open Term

/-!
# Open Question A6: Universal Normalizing `S (S c t) v` Collapse, Block 29/30 Kills, & Nested-Tooth Diagonal Obstruction

This module advances Open Question A6 (`∀ f t, PureS f → PureS t → ¬ Convertible (f ⬝ t) t`)
beyond `Ski.A6Close2` (#224) across Wall 2 (normalizing `f` on `fold t = 31`, Blocks 29/30/21) and
Wall 3 (diagonal self-application `p ⬝ p ≠_β p`):

1. **Master Universal Normalizing First-Item Comb Theorem (`no_S_S_c_t_v_norm` — Wall 2)**:
   * For **every** closed pure-`S` normalizing term `c` (all 37 normalizing blocks!) and **every**
     closed pure-`S` `t, v` (normalizing or not, hnf-less or not),
     `¬ Convertible t (S ⬝ (S ⬝ c ⬝ t) ⬝ v)`.
   * Proved via `Ncfp.finite_descent` (with `D := Desc` and bound `B := 2 * sz nc + 6`), unifying
     all 35 blocks `3 ≤ fold c` in one theorem and dispatching `fold c ∈ {0, 1, 2}` to
     `A6Frontier.no_S_SSt_v`, `A6Walls.no_S_S_SS_t_v`, and `A6Walls.no_S_S_iterS_S_t_v 2`.
   * **`no_fp_block29_norm`**: **no normalizing closed pure-`S` `f` in Block 29** has any pointwise
     fixed point `t` (closing Block 29 completely for normalizing `f`!).
   * **`no_fp_S_SS_Sc_norm`**: for every normalizing `c`, `f = S ⬝ (S ⬝ S) ⬝ (S ⬝ c)` has no
     pointwise fixed point (eliminating all normalizing `(2, S c)` forms across Blocks 29 & 30!).
   * **`no_fp_block30_2_11`**, **`no_fp_block30_2_19`**, **`no_fp_block30_2_20_16`**: unconditional
     literal Block 30 kills.

2. **Unconditional `S (S t w) v` Obstruction for 32/38 Blocks (`no_S_St_w_v_of_not_col31`, `no_S_St_w_v_32`)**:
   * Eliminates all **30** blocks of `w` outside `{12, 22, 25, 27, 30, 31, 34, 36}` unconditionally,
     and combines with `A6Close2.{no_S_St_w_v_w12, no_S_St_w_v_w27}` to cover **32 of 38 blocks of `w`**.

3. **Diagonal Self-Application `p ⬝ p ≠_β p` (Wall 3)**:
   * **`no_diag_fp_wsteps`** & **`no_left_comb_wsteps`**: direct reduction `WSteps p (p ⬝ p)` (and
     `WSteps p (apps p L)` for `L ≠ []`) is impossible for ALL closed pure-`S` `p` (via `Desc.irrefl`).
   * **Nested Berarducci-tree tooth invariance (`treeTooth?`, `treeToothFold?`,
     `diag_fp_treeToothFold?_eq_36`)**: any hypothetical diagonal fixed point `p ⬝ p =_β p` must
     have fold `36` at **every** nested binary Berarducci-tree tooth path `path : List Nat`
     (strictly stronger than `A6Close2`'s spine-only `toothFold?`, which cannot separate size-9
     all-36-spine terms!).
   * **`diag_fp_not_conv_of_sz_le_9`**: kernel-verified over all 2,056 closed pure-`S` terms of
     size `≤ 9` (including all 151 `fold = 36` terms of sizes 8 and 9) — **no closed pure-`S` term
     convertible to any term of size `≤ 9` satisfies `p ⬝ p =_β p`**.
   * **`diag_fp_not_conv_dynamics`**: no diagonal fixed point is convertible to `w8`, `w12`, or `e11`.
-/

namespace A6Wall2Diag
open HnfS HeadRec Conv Ncfp PointwiseFixedPoint A6Frontier A6Close A6Walls ClassicOpen A6Close2
open BExp (shape1 shape3 shape6 shape12)

/-! ## Section 1: Finite certificates and descent helpers -/

/-- Finite certificates for `no_S_S_c_t_v_norm_ge3` (all 35 blocks `3 ≤ fold c`) and
`no_S_St_w_v_of_not_col31` (all 30 non-column-31 blocks of `w`). -/
def a6Wall2CertB : Bool :=
  -- 1. For all fc ≥ 3, ft, fv: β (β 0 (β (β 0 fc) ft)) fv = ft → ft = 31
  (r38.all fun fc => (fc < 3) || r38.all fun ft => r38.all fun fv =>
    (β (β 0 (β (β 0 fc) ft)) fv != ft) || (ft == 31)) &&
  -- 2. For all fc ≥ 3, y₀: β y₀ fc = 31 → β 1 y₀ = 12
  (r38.all fun fc => (fc < 3) || r38.all fun y₀ =>
    (β y₀ fc != 31) || (β 1 y₀ == 12)) &&
  -- 3. For all x₀ ≠ 0, q: β x₀ q = 12 → x₀ = 1 ∨ q = 0
  (r38.all fun x₀ => r38.all fun q =>
    (x₀ == 0) || (β x₀ q != 12) || (x₀ == 1 || q == 0)) &&
  -- 4. For all fc ≥ 3, x, b: β (β (β 0 x) 0) fc = 31 ∧ β x fc = β 4 b → x = 4
  (r38.all fun fc => (fc < 3) || r38.all fun x => r38.all fun b =>
    (β (β (β 0 x) 0) fc != 31) || (β x fc != β 4 b) || (x == 4)) &&
  -- 5. For all x ≠ 0: β 1 (β 0 x) = 12
  (r38.all fun x => (x == 0) || (β 1 (β 0 x) == 12)) &&
  -- 6. For all fw ∉ {12, 22, 25, 27, 30, 31, 34, 36}, ft, fv:
  --    β (β 0 (β (β 0 ft) fw)) fv = ft → ft = 31
  (r38.all fun fw =>
    (fw == 12 || fw == 22 || fw == 25 || fw == 27 || fw == 30 || fw == 31 || fw == 34 || fw == 36) ||
    r38.all fun ft => r38.all fun fv => (β (β 0 (β (β 0 ft) fw)) fv != ft) || (ft == 31)) &&
  -- 7. For all fw ∉ col31, y₀: β y₀ 31 ≠ fw
  (r38.all fun fw =>
    (fw == 12 || fw == 22 || fw == 25 || fw == 27 || fw == 30 || fw == 31 || fw == 34 || fw == 36) ||
    r38.all fun y₀ => β y₀ 31 != fw) &&
  -- 8. For all fw ∉ col31, b: β b 27 ≠ fw
  (r38.all fun fw =>
    (fw == 12 || fw == 22 || fw == 25 || fw == 27 || fw == 30 || fw == 31 || fw == 34 || fw == 36) ||
    r38.all fun b => β b 27 != fw)

theorem a6Wall2CertB_eq : a6Wall2CertB = true := by decide +kernel

/-- Step-based wrapper around `Ncfp.finite_descent`: if every `u ∈ P` has a `D`-descendant `u' ∈ P`
that is either strictly smaller (`sz u' < sz u`) or already below `B` (`sz u' ≤ B`), then `P` is empty. -/
theorem finite_descent_of_step {B : Nat} {P : Term → Prop} {D : Term → Term → Prop}
    (hp : ∀ u, P u → PureS u)
    (trans : ∀ {a b c : Term}, D a b → D b c → D a c)
    (irr : ∀ u, P u → ¬ D u u)
    (step : ∀ u, P u → ∃ u', P u' ∧ D u u' ∧ (sz u' < sz u ∨ sz u' ≤ B)) :
    ∀ u, ¬ P u := by
  refine finite_descent (B := B) (P := P) (D := D) hp trans irr ?_
  suffices aux : ∀ (n : Nat) (u : Term), sz u ≤ n → P u → ∃ t₃, P t₃ ∧ D u t₃ ∧ sz t₃ ≤ B from
    fun u hP => aux (sz u) u (Nat.le_refl _) hP
  intro n
  induction n with
  | zero =>
    intro u hsz _
    have := sz_pos u
    exfalso; omega
  | succ n ih =>
    intro u hsz hP
    obtain ⟨u', hP', hD, hlt | hle⟩ := step u hP
    · obtain ⟨t₃, hPt₃, hD', hle'⟩ := ih u' (by omega) hP'
      exact ⟨t₃, hPt₃, trans hD hD', hle'⟩
    · exact ⟨u', hP', hD, hle⟩

/-- Any closed pure-`S` term `c'` convertible to a term `c` with normal form `nc` satisfies
`sz c' ≤ sz nc`. -/
theorem sz_le_of_conv_normal {c c' nc : Term} (hc' : PureS c') (hcc' : Convertible c' c)
    (hcn : WSteps c nc) (hnf : Normal nc) : sz c' ≤ sz nc := by
  obtain ⟨w, h1, h2⟩ := conv_iff_join.mp hcc'
  exact sz_wsteps hc' (h1.trans (wsteps_to_normal h2 hcn hnf))

/-- Normal form constructors for `S`, `S ⬝ a`, `S ⬝ a ⬝ b`. -/
theorem normal_S : Normal S := fun _ s => by cases s

theorem normal_S1 {a : Term} (ha : Normal a) : Normal (S ⬝ a) := by
  intro u s
  cases s with
  | left _ s' => cases s'
  | right _ s' => exact ha _ s'

theorem normal_S2 {a b : Term} (ha : Normal a) (hb : Normal b) : Normal (S ⬝ a ⬝ b) := by
  intro u s
  cases s with
  | left _ s' =>
    cases s' with
    | left _ s'' => cases s''
    | right _ s'' => exact ha _ s''
  | right _ s' => exact hb _ s'

/-- If `S ⬝ (S ⬝ S) ⬝ (S ⬝ x)` is normalizing, then `x` is normalizing. -/
theorem normalizing_of_S_SS_Sx {x : Term} (hx : PureS x)
    (hnorm : Normalizing (S ⬝ (S ⬝ S) ⬝ (S ⬝ x))) : Normalizing x := by
  obtain ⟨n, hwn, hnf⟩ := hnorm
  have h1 : PureS (S ⬝ (S ⬝ S) ⬝ (S ⬝ x)) := .app (.app .S (.app .S .S)) (.app .S hx)
  obtain ⟨a', b', en, _, hwb⟩ := hnf2_wsteps h1 hwn
  rw [en] at hnf
  have hnfb : Normal b' := fun u s => hnf (S ⬝ a' ⬝ u) (.right (S ⬝ a') s)
  obtain ⟨x', eb', hwx⟩ := hnf1_wsteps (.app .S hx) hwb
  rw [eb'] at hnfb
  exact ⟨x', hwx, fun u s => hnfb (S ⬝ u) (.right S s)⟩

/-! ## Section 2: Master Universal Normalizing First-Item Comb Theorem (`no_S_S_c_t_v_norm`) -/

/-- **Master Theorem (35 blocks `3 ≤ fold c`)**: for every closed pure-`S` normalizing `c` with
`3 ≤ fold c`, and every closed pure-`S` `t, v` (normalizing or not, hnf-less or not),
`¬ Convertible t (S ⬝ (S ⬝ c ⬝ t) ⬝ v)`. -/
theorem no_S_S_c_t_v_norm_ge3 {c t v : Term} (hc : PureS c) (hnc_ex : Normalizing c)
    (hc3 : 3 ≤ fold c) (ht : PureS t) (hv : PureS v) :
    ¬ Convertible t (S ⬝ (S ⬝ c ⬝ t) ⬝ v) := by
  intro hfp
  obtain ⟨nc, hcn, hnf_nc⟩ := hnc_ex
  have hcert := a6Wall2CertB_eq
  simp only [a6Wall2CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at hcert
  have h_ft  := hcert.1.1.1.1.1.1.1
  have h_y0  := hcert.1.1.1.1.1.1.2
  have h_x0q := hcert.1.1.1.1.1.2
  have h_p3x := hcert.1.1.1.1.2
  have h_10x := hcert.1.1.1.2
  have hcert21 := a6Close2CertB_eq
  simp only [a6Close2CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hcert21
  have h_blk21 := hcert21.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have ht31 : fold t = 31 := by
    have ef : fold t = β (β 0 (β (β 0 (fold c)) (fold t))) (fold v) :=
      fold_conv ht (.app (.app .S (.app (.app .S hc) ht)) hv) hfp
    rcases h_ft (fold c) (fold_lt hc) with hlt3 | hrest
    · omega
    · exact (hrest (fold t) (fold_lt ht) (fold v) (fold_lt hv)).resolve_left (fun hn => hn ef.symm)
  let B : Nat := 2 * sz nc + 6
  refine finite_descent_of_step (B := B)
    (P := fun u => PureS u ∧ Convertible u t) (D := Desc)
    (fun _ hP => hP.1) Desc.trans (fun _ hP => Desc.irrefl hP.1) ?_ t ⟨ht, .refl t⟩
  rintro u ⟨hu, hcu⟩
  have hu31 : fold u = 31 := (fold_conv hu ht hcu).trans ht31
  have h2 : Convertible u (S ⬝ (S ⬝ c ⬝ t) ⬝ v) := hcu.trans hfp
  obtain ⟨a, b, hs, hca, _⟩ := hnf2_conv hu (.app (.app .S hc) ht) hv h2
  have ha := (steps_pure hu hs).app_inv.1.app_inv.2
  obtain ⟨c', u', hsa, hcc', hcu'⟩ := hnf2_conv ha hc ht hca
  have hpa := steps_pure ha hsa
  have hc' := hpa.app_inv.1.app_inv.2
  have hu' := hpa.app_inv.2
  have hc'fc : fold c' = fold c := fold_conv hc' hc hcc'
  have hc'3 : 3 ≤ fold c' := by rw [hc'fc]; exact hc3
  have hsz_c' : sz c' ≤ sz nc := sz_le_of_conv_normal hc' hcc' hcn hnf_nc
  have hu'31 : fold u' = 31 := (fold_conv hu' ht hcu').trans ht31
  have hu'neS : u' ≠ S := by intro e; rw [e] at hu'31; exact absurd hu'31 (by decide)
  have hc'neS : c' ≠ S := by intro e; rw [e] at hc'3; exact absurd hc'3 (by decide)
  have hDesc : Desc u u' :=
    ⟨S ⬝ (S ⬝ c' ⬝ u') ⬝ b,
      hs.weak.trans (WSteps.left b (WSteps.right S hsa.weak)),
      .left b (.right S (.right (S ⬝ c') .refl))⟩
  have ret_lt : sz u' < sz u → ∃ w, (PureS w ∧ Convertible w t) ∧ Desc u w ∧ (sz w < sz u ∨ sz w ≤ B) :=
    fun h => ⟨u', ⟨hu', hcu'⟩, hDesc, .inl h⟩
  have ret_le : sz u' ≤ B → ∃ w, (PureS w ∧ Convertible w t) ∧ Desc u w ∧ (sz w < sz u ∨ sz w ≤ B) :=
    fun h => ⟨u', ⟨hu', hcu'⟩, hDesc, .inr h⟩
  -- Classify `Steps a (S ⬝ c' ⬝ u')`
  have h_a_cases :
      (sz u' ≤ B) ∨
      (a = S ⬝ c' ⬝ u') ∨
      (∃ um y₀, PureS um ∧ PureS y₀ ∧ a = um ⬝ c' ∧ Steps um (S ⬝ S ⬝ y₀) ∧
        u' = y₀ ⬝ c' ∧ sz um = sz y₀ + 2 ∧ fold um = 12) ∨
      (∃ x₀ p y₀, PureS x₀ ∧ PureS p ∧ PureS y₀ ∧ a = S ⬝ x₀ ⬝ p ⬝ S ∧ x₀ ≠ S ∧
        c' = p ⬝ S ∧ Steps (x₀ ⬝ S) (S ⬝ S ⬝ y₀) ∧ u' = y₀ ⬝ c' ∧ sz x₀ = sz y₀ + 1) := by
    rcases Decidable.em (a = S ⬝ c' ⬝ u') with e | ne
    · exact .inr (.inl e)
    · obtain ⟨y₀, eu', _, hTDa⟩ := lemma_TD ha (plus_of_steps_ne hsa ne)
      rcases hTDa with ⟨um, ea, hss⟩ | ⟨x₀, p, q, hsx₀, hnx₀, epq, hxq₀⟩
      · have hum : PureS um := by rw [ea] at ha; exact ha.app_inv.1
        have hy₀ : PureS y₀ := (steps_pure hum hss).app_inv.2
        have h12 : β 1 (fold y₀) = 12 := by
          rcases h_y0 (fold c') (fold_lt hc') with hlt3 | hrest
          · omega
          · have e31 : β (fold y₀) (fold c') = 31 := by rw [eu'] at hu'31; exact hu'31
            exact (hrest (fold y₀) (fold_lt hy₀)).resolve_left (fun hn => hn e31)
        have hum12 : fold um = 12 := ((fold_wsteps hss.weak hum).2.symm).trans h12
        exact .inr (.inr (.inl ⟨um, y₀, hum, hy₀, ea, hss, eu', lemma_SS_sz hum hss, hum12⟩))
      · have hpx₀ := steps_pure ha hsx₀
        have hx₀ := hpx₀.app_inv.1.app_inv.1.app_inv.2
        have hp := hpx₀.app_inv.1.app_inv.2
        have hq := hpx₀.app_inv.2
        have hy₀ : PureS y₀ := (steps_pure (.app hx₀ hq) hxq₀).app_inv.2
        have h12 : β 1 (fold y₀) = 12 := by
          rcases h_y0 (fold c') (fold_lt hc') with hlt3 | hrest
          · omega
          · have e31 : β (fold y₀) (fold c') = 31 := by rw [eu'] at hu'31; exact hu'31
            exact (hrest (fold y₀) (fold_lt hy₀)).resolve_left (fun hn => hn e31)
        have hx₀q12 : β (fold x₀) (fold q) = 12 :=
          ((fold_wsteps hxq₀.weak (.app hx₀ hq)).2.symm).trans h12
        have hx₀ne0 : fold x₀ ≠ 0 := fun h0 => hnx₀ ((fold_eq_zero hx₀).mp h0)
        have hcases : fold x₀ = 1 ∨ fold q = 0 := by
          rcases h_x0q (fold x₀) (fold_lt hx₀) (fold q) (fold_lt hq) with (h1 | h2) | h3
          · exact absurd h1 hx₀ne0
          · exact absurd hx₀q12 h2
          · exact h3
        rcases hcases with hx₀1 | hq0
        · rw [shape1 hx₀ hx₀1] at hxq₀
          have ey : S ⬝ S ⬝ y₀ = S ⬝ S ⬝ q :=
            InfNF.steps_from_hnf (.inr (.inr ⟨S, q, rfl⟩)) hxq₀
          injection ey with _ eyq
          rw [eyq] at eu'
          have hsz_q : sz q < sz c' := by rw [epq]; exact sz_arg_lt p q
          exact .inl (by rw [eu']; show sz q + sz c' ≤ 2 * sz nc + 6; omega)
        · have eqS : q = S := (fold_eq_zero hq).mp hq0
          rw [eqS] at hsx₀ epq hxq₀
          have hsz_x₀ : sz x₀ = sz y₀ + 1 := by
            have h1 := lemma_SS_sz (.app hx₀ .S) hxq₀
            have : sz (x₀ ⬝ S) = sz x₀ + 1 := rfl
            omega
          rcases Decidable.em (a = S ⬝ x₀ ⬝ p ⬝ S) with ea | nea
          · exact .inr (.inr (.inr ⟨x₀, p, y₀, hx₀, hp, hy₀, ea, hnx₀, epq, hxq₀, eu', hsz_x₀⟩))
          · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx₀ nea
            obtain ⟨e₀, l₀, ee₀⟩ := step_app s0
            rcases last_root hsx₀ ee₀ ha with ⟨_, eF, hsu₀⟩ | ⟨_, _, _, _, _, eS, _⟩
            · injection eF with eF1 eF2
              rw [← eF1] at hsu₀
              rw [← eF2] at ee₀
              have he₀ : PureS e₀ := by rw [ee₀] at ha; exact ha.app_inv.1
              rcases Decidable.em (e₀ = S ⬝ x₀ ⬝ p) with e0 | ne0
              · exact .inr (.inr (.inr ⟨x₀, p, y₀, hx₀, hp, hy₀, by rw [ee₀, e0], hnx₀, epq, hxq₀, eu', hsz_x₀⟩))
              · obtain ⟨y₁, ep_eq, _, _⟩ := lemma_TD he₀ (plus_of_steps_ne hsu₀ ne0)
                have hsz_x₀_lt : sz x₀ < sz c' := by
                  rw [epq, ep_eq]
                  have : sz (y₁ ⬝ x₀ ⬝ S) = (sz y₁ + sz x₀) + 1 := rfl
                  have := sz_pos y₁
                  omega
                exact .inl (by rw [eu']; show sz y₀ + sz c' ≤ 2 * sz nc + 6; omega)
            · injection eS with _ eS'; cases eS'
  rcases h_a_cases with hle | ha_form
  · exact ret_le hle
  · have hsz_a : sz u' + 2 ≤ sz a := by
      rcases ha_form with rfl | ⟨um, y₀, _, _, rfl, _, rfl, hsz_um, _⟩ |
          ⟨x₀, p, y₀, _, _, _, rfl, _, rfl, _, rfl, hsz_x₀⟩
      · have := sz_pos c'; show sz u' + 2 ≤ (1 + sz c') + sz u'; omega
      · show (sz y₀ + sz c') + 2 ≤ sz um + sz c'; omega
      · show (sz y₀ + (sz p + 1)) + 2 ≤ ((1 + sz x₀) + sz p) + 1; omega
    rcases Decidable.em (u = S ⬝ a ⬝ b) with eu | neu
    · exact ret_lt (by rw [eu]; have : sz (S ⬝ a ⬝ b) = (1 + sz a) + sz b := rfl; have := sz_pos b; omega)
    · obtain ⟨y, _, _, hTD⟩ := lemma_TD hu (plus_of_steps_ne hs neu)
      rcases hTD with ⟨um, eum, _⟩ | ⟨x, p, q, hsx, hnx, epq, hxq⟩
      · exact ret_lt (by rw [eum]; have : sz (um ⬝ a) = sz um + sz a := rfl; have := sz_pos um; omega)
      · rcases ha_form with ea0 | ⟨um, y₀, hum, hy₀, ea1, hsum, eu'1, hsz_um, hum12⟩ |
            ⟨x₀, p₀, y₀, hx₀, hp₀, hy₀, ea2, hnx₀, ec'2, hxq₀, eu'2, hsz_x₀⟩
        · -- Form 0: `a = S ⬝ c' ⬝ u'`, `p = S ⬝ c'`, `q = u'`, `x = S ⬝ S`.
          rw [ea0] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rw [← eq] at hxq
          have hx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
          have hy := (steps_pure (.app hx hu') hxq).app_inv.2
          have ex : x = S ⬝ S := xq_SS_is_1 hx hu' hy hnx hu'neS hxq
          rw [ex] at hsx
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ (S ⬝ c') ⬝ u') with eu2 | neu2
          · exact ret_lt (by rw [eu2]; exact sz_arg_lt _ u')
          · obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
            rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', eF, eu'b⟩ | ⟨b', _, eSc'⟩
            · rw [eF] at hsF
              rcases Decidable.em (u = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' ⬝ (S ⬝ c')) with euF | neuF
              · exact ret_lt (by
                  rw [eu'b, euF]
                  show sz b' + (1 + sz c') < ((1 + (1 + (1 + 1))) + sz b') + (1 + sz c'); omega)
              · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsF neuF
                obtain ⟨e₁, l₁, eu₁⟩ := step_app s0
                rcases last_root hsF eu₁ hu with ⟨_, eF', hsu₀⟩ | ⟨x', p', q', _, hsx', eF', hxq'⟩
                · injection eF' with eF1 eF2
                  rw [← eF1] at hsu₀
                  rw [← eF2] at eu₁
                  have he₁ : PureS e₁ := by rw [eu₁] at hu; exact hu.app_inv.1
                  rcases Decidable.em (e₁ = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b') with e1 | ne1
                  · exact ret_lt (by
                      rw [eu'b, eu₁, e1]
                      show sz b' + (1 + sz c') < ((1 + (1 + (1 + 1))) + sz b') + (1 + sz c'); omega)
                  · obtain ⟨y', eb', _, hTD2⟩ := lemma_TD he₁ (plus_of_steps_ne hsu₀ ne1)
                    rcases hTD2 with ⟨um', eum', hss⟩ | ⟨x'', p'', q'', hsx'', hnx'', epq'', hxq''⟩
                    · have hum' : PureS um' := by rw [eum'] at he₁; exact he₁.app_inv.1
                      have hsz_um' := lemma_SS_sz hum' hss
                      exact ret_lt (by
                        rw [eu'b, eb', eu₁, eum']
                        show (sz y' + (1 + (1 + 1))) + (1 + sz c') <
                          (sz um' + (1 + (1 + 1))) + (1 + sz c'); omega)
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
                      exact ret_le (by
                        rw [eu'b, eb']
                        show ((1 + 1) + (1 + (1 + 1))) + (1 + sz c') ≤ 2 * sz nc + 6; omega)
                · injection eF' with eF1 eF2
                  injection eF2 with ep' eq'
                  rw [← ep', ← eq'] at hsx'
                  rw [← eq', ← eF1] at hxq'
                  have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                  have hb' := (steps_pure (.app hx' hc') hxq').app_inv.2
                  have h31x : β (β (β 0 (fold x')) 0) (fold c') = 31 := by
                    have ef := (fold_wsteps hsx'.weak hu).2
                    rw [hu31] at ef; exact ef
                  have h4b : β (fold x') (fold c') = β 4 (fold b') :=
                    (fold_wsteps hxq'.weak (.app hx' hc')).2.symm
                  have hx'4 : fold x' = 4 := by
                    rcases h_p3x (fold c') (fold_lt hc') with hlt3 | hrest
                    · omega
                    · rcases hrest (fold x') (fold_lt hx') (fold b') (fold_lt hb') with (h1 | h2) | h3
                      · exact absurd h31x h1
                      · exact absurd h4b h2
                      · exact h3
                  rw [shape4 hx' hx'4] at hxq'
                  have eb : S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' = S ⬝ (S ⬝ (S ⬝ S)) ⬝ c' :=
                    InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ (S ⬝ S), c', rfl⟩)) hxq'
                  injection eb with _ eb'
                  exact ret_le (by
                    rw [eu'b, eb']
                    show sz c' + (1 + sz c') ≤ 2 * sz nc + 6; omega)
            · injection eSc' with _ ec'SS
              rw [ec'SS] at hc'3
              exact absurd hc'3 (by decide)
        · -- Form 1: `a = um ⬝ c'`, `fold um = 12`, `u' = y₀ ⬝ c'`, `sz um = sz y₀ + 2`.
          rw [ea1] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rw [← eq] at hxq
          have hx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
          have hy := (steps_pure (.app hx hc') hxq).app_inv.2
          have ex : x = S ⬝ S := xq_SS_is_1 hx hc' hy hnx hc'neS hxq
          rw [ex] at hsx
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ um ⬝ c') with eu2 | neu2
          · exact ret_lt (by
              rw [eu2, eu'1]
              show sz y₀ + sz c' < ((1 + (1 + 1)) + sz um) + sz c'; omega)
          · obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
            rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', _, ec'b⟩ | ⟨b', eF, eumb⟩
            · have hsz_um_lt : sz um < sz c' := by rw [ec'b]; exact sz_arg_lt b' um
              exact ret_le (by rw [eu'1]; show sz y₀ + sz c' ≤ 2 * sz nc + 6; omega)
            · rw [eF] at hsF
              have hsz_b' : sz b' = sz y₀ := by
                have : sz um = sz b' + (1 + 1) := by rw [eumb]; rfl
                omega
              rcases Decidable.em (u = S ⬝ S ⬝ b' ⬝ (S ⬝ S) ⬝ c') with euF | neuF
              · exact ret_lt (by
                  rw [euF, eu'1]
                  show sz y₀ + sz c' < ((((1 + 1) + sz b') + (1 + 1)) + sz c'); omega)
              · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsF neuF
                obtain ⟨u₀, l₀, eu₀⟩ := step_app s0
                rcases last_root hsF eu₀ hu with ⟨_, eF', hsu₀⟩ | ⟨x', p', q', _, hsx', eF', hxq'⟩
                · injection eF' with eF1 eF2
                  rw [← eF1] at hsu₀
                  rw [← eF2] at eu₀
                  have hu₀ : PureS u₀ := by rw [eu₀] at hu; exact hu.app_inv.1
                  have hsz_u₀ := lemma_SS_b_SS_sz hu₀ hsu₀
                  exact ret_lt (by rw [eu₀, eu'1]; show sz y₀ + sz c' < sz u₀ + sz c'; omega)
                · injection eF' with eF1 eF2
                  rw [← eF1] at hxq'
                  have hpx' := steps_pure hu hsx'
                  have hx' := hpx'.app_inv.1.app_inv.1.app_inv.2
                  have hq' := hpx'.app_inv.2
                  have hstep21 : Step (S ⬝ S ⬝ b' ⬝ (S ⬝ S)) (S ⬝ (S ⬝ S) ⬝ (b' ⬝ (S ⬝ S))) :=
                    .S S b' (S ⬝ S)
                  have hpb' : PureS b' := by rw [eumb] at hum; exact hum.app_inv.1
                  have h21_eq : fold (S ⬝ S ⬝ b' ⬝ (S ⬝ S)) = 21 := by
                    have ef := (fold_wsteps (WSteps.single hstep21.weak)
                      (.app (.app (.app .S .S) hpb') (.app .S .S))).2
                    rw [← eumb] at ef
                    have ef2 : fold (S ⬝ (S ⬝ S) ⬝ um) = 21 := by
                      show β 2 (fold um) = 21; rw [hum12]; rfl
                    exact ef.symm.trans ef2
                  have h21 : β (fold x') (fold q') = 21 :=
                    ((fold_wsteps hxq'.weak (.app hx' hq')).2.symm).trans h21_eq
                  have hcases21 :=
                    (h_blk21 (fold x') (fold_lt hx') (fold q') (fold_lt hq')).resolve_left
                      (fun hn => hn h21)
                  rcases hcases21 with (⟨hx'2, _⟩ | ⟨hx'6, hq'1⟩) | ⟨hx'16, hq'0⟩
                  · rw [shape2 hx' hx'2] at hxq'
                    have h0 := InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ S, q', rfl⟩)) hxq'
                    injection h0 with h0a _
                    injection h0a with h0b _
                    cases h0b
                  · rw [shape1 hq' hq'1] at hxq'
                    have hred : Steps (x' ⬝ (S ⬝ S)) (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) := by
                      rcases shape6 hx' hx'6 with rfl | rfl
                      · exact .refl _
                      · exact .step (.left (S ⬝ S) (.S S S S)) (.refl _)
                    have h1s : Steps (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S))) :=
                      .step (.S S (S ⬝ S) (S ⬝ S)) (.refl _)
                    have h2s : Steps (S ⬝ S ⬝ b' ⬝ (S ⬝ S)) (S ⬝ (S ⬝ S) ⬝ (b' ⬝ (S ⬝ S))) :=
                      .step (.S S b' (S ⬝ S)) (.refl _)
                    have eq_hnf : S ⬝ (S ⬝ S) ⬝ (b' ⬝ (S ⬝ S)) = S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S)) := by
                      rcases InfNF.steps_cmp (hxq'.trans h2s) (hred.trans h1s) with h | h
                      · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h).symm
                      · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h
                    injection eq_hnf with _ eb1
                    injection eb1 with eb' _
                    exact ret_le (by
                      rw [eu'1]; rw [eb'] at hsz_b'
                      have : sz (S ⬝ S) = 2 := rfl
                      show sz y₀ + sz c' ≤ 2 * sz nc + 6; omega)
                  · rw [shape16 hx' hx'16, (fold_eq_zero hq').mp hq'0] at hxq'
                    have hred : Steps (S ⬝ (S ⬝ S ⬝ S) ⬝ S ⬝ S) (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S))) :=
                      .step (.S (S ⬝ S ⬝ S) S S)
                        (.step (.left (S ⬝ S) (.S S S S))
                          (.step (.S S (S ⬝ S) (S ⬝ S)) (.refl _)))
                    have h2s : Steps (S ⬝ S ⬝ b' ⬝ (S ⬝ S)) (S ⬝ (S ⬝ S) ⬝ (b' ⬝ (S ⬝ S))) :=
                      .step (.S S b' (S ⬝ S)) (.refl _)
                    have eq_hnf : S ⬝ (S ⬝ S) ⬝ (b' ⬝ (S ⬝ S)) = S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S)) := by
                      rcases InfNF.steps_cmp (hxq'.trans h2s) hred with h | h
                      · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h).symm
                      · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h
                    injection eq_hnf with _ eb1
                    injection eb1 with eb' _
                    exact ret_le (by
                      rw [eu'1]; rw [eb'] at hsz_b'
                      have : sz (S ⬝ S) = 2 := rfl
                      show sz y₀ + sz c' ≤ 2 * sz nc + 6; omega)
        · -- Form 2b: `a = S ⬝ x₀ ⬝ p₀ ⬝ S`, `c' = p₀ ⬝ S`, `sz x₀ = sz y₀ + 1`, `u' = y₀ ⬝ c'`.
          rw [ea2] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rcases Decidable.em (u = S ⬝ x ⬝ (S ⬝ x₀ ⬝ p₀) ⬝ S) with eu2 | neu2
          · exact ret_lt (by
              rw [eu2, eu'2, ec'2]; have := sz_pos x
              show sz y₀ + (sz p₀ + 1) < ((1 + sz x) + ((1 + sz x₀) + sz p₀)) + 1; omega)
          · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx neu2
            obtain ⟨u₀, l₀, eu₀⟩ := step_app s0
            rcases last_root hsx eu₀ hu with ⟨_, eF', hsu₀⟩ | ⟨_, _, _, _, _, eS', _⟩
            · injection eF' with eF1 eF2
              rw [← eF1] at hsu₀
              rw [← eF2] at eu₀
              have hu₀ : PureS u₀ := by rw [eu₀] at hu; exact hu.app_inv.1
              rcases Decidable.em (u₀ = S ⬝ x ⬝ (S ⬝ x₀ ⬝ p₀)) with e0 | ne0
              · exact ret_lt (by
                  rw [eu₀, e0, eu'2, ec'2]; have := sz_pos x
                  show sz y₀ + (sz p₀ + 1) < ((1 + sz x) + ((1 + sz x₀) + sz p₀)) + 1; omega)
              · obtain ⟨y'', eSxp, _, hTD2⟩ := lemma_TD hu₀ (plus_of_steps_ne hsu₀ ne0)
                rcases hTD2 with ⟨um'', eum'', hss⟩ | ⟨x'', p'', q'', hsx'', hnx'', epq'', hxq''⟩
                · have hum'' : PureS um'' := by rw [eum''] at hu₀; exact hu₀.app_inv.1
                  have hsz_um'' := lemma_SS_sz hum'' hss
                  exact ret_lt (by
                    rw [eu₀, eum'', eu'2, ec'2]
                    have h1 : sz (S ⬝ x₀ ⬝ p₀) = sz y'' + sz x := by rw [eSxp]; rfl
                    have h2 : sz (S ⬝ x₀ ⬝ p₀) = (1 + sz x₀) + sz p₀ := rfl
                    show sz y₀ + (sz p₀ + 1) < (sz um'' + sz x) + 1; omega)
                · injection eSxp with ey'' ex_p₀
                  rw [← ey''] at hxq''
                  rw [← ex_p₀] at epq''
                  have hpx'' := steps_pure hu₀ hsx''
                  have hx'' := hpx''.app_inv.1.app_inv.1.app_inv.2
                  have hp'' := hpx''.app_inv.1.app_inv.2
                  have hq'' := hpx''.app_inv.2
                  have hx₀ne0 : fold x₀ ≠ 0 := fun h0 => hnx₀ ((fold_eq_zero hx₀).mp h0)
                  have h12'' : β 1 (β 0 (fold x₀)) = 12 :=
                    (h_10x (fold x₀) (fold_lt hx₀)).resolve_left hx₀ne0
                  have hx''q''12 : β (fold x'') (fold q'') = 12 :=
                    ((fold_wsteps hxq''.weak (.app hx'' hq'')).2.symm).trans h12''
                  have hx''ne0 : fold x'' ≠ 0 := fun h0 => hnx'' ((fold_eq_zero hx'').mp h0)
                  have hcases'' : fold x'' = 1 ∨ fold q'' = 0 := by
                    rcases h_x0q (fold x'') (fold_lt hx'') (fold q'') (fold_lt hq'') with (h1 | h2) | h3
                    · exact absurd h1 hx''ne0
                    · exact absurd hx''q''12 h2
                    · exact h3
                  rcases hcases'' with hx''1 | hq''0
                  · rw [shape1 hx'' hx''1] at hxq''
                    have eq_S : S ⬝ S ⬝ (S ⬝ x₀) = S ⬝ S ⬝ q'' :=
                      InfNF.steps_from_hnf (.inr (.inr ⟨S, q'', rfl⟩)) hxq''
                    injection eq_S with _ eSx₀q''
                    have hsz_lt : sz x₀ < sz c' := by
                      rw [ec'2, epq'', ← eSx₀q'']
                      have : sz (p'' ⬝ (S ⬝ x₀) ⬝ S) = (sz p'' + (1 + sz x₀)) + 1 := rfl
                      have := sz_pos p''
                      omega
                    exact ret_le (by rw [eu'2]; show sz y₀ + sz c' ≤ 2 * sz nc + 6; omega)
                  · have eqS'' : q'' = S := (fold_eq_zero hq'').mp hq''0
                    rw [eqS''] at hsx'' epq'' hxq''
                    have hsz_x'' : sz x'' = sz y₀ + 3 := by
                      have h1 := lemma_SS_sz (.app hx'' .S) hxq''
                      have : sz (x'' ⬝ S) = sz x'' + 1 := rfl
                      have : sz (S ⬝ x₀) = 1 + sz x₀ := rfl
                      omega
                    rcases Decidable.em (u₀ = S ⬝ x'' ⬝ p'' ⬝ S) with eu₀_lit | neu₀_lit
                    · exact ret_lt (by
                        rw [eu₀, eu₀_lit, eu'2, ec'2, epq'']
                        show sz y₀ + ((sz p'' + 1) + 1) < (((1 + sz x'') + sz p'') + 1) + 1; omega)
                    · obtain ⟨_, s1, _⟩ := plus_of_steps_ne hsx'' neu₀_lit
                      obtain ⟨e₂, l₂, ee₂⟩ := step_app s1
                      rcases last_root hsx'' ee₂ hu₀ with ⟨_, eF'', hse₂⟩ | ⟨_, _, _, _, _, eS'', _⟩
                      · injection eF'' with eF1' eF2'
                        rw [← eF1'] at hse₂
                        rw [← eF2'] at ee₂
                        have he₂ : PureS e₂ := by rw [ee₂] at hu₀; exact hu₀.app_inv.1
                        rcases Decidable.em (e₂ = S ⬝ x'' ⬝ p'') with e2_lit | ne2_lit
                        · exact ret_lt (by
                            rw [eu₀, ee₂, e2_lit, eu'2, ec'2, epq'']
                            show sz y₀ + ((sz p'' + 1) + 1) < (((1 + sz x'') + sz p'') + 1) + 1; omega)
                        · obtain ⟨y₃, ep''_eq, _, _⟩ := lemma_TD he₂ (plus_of_steps_ne hse₂ ne2_lit)
                          have hsz_x''_lt : sz x'' < sz c' := by
                            rw [ec'2, epq'', ep''_eq]
                            have : sz (y₃ ⬝ x'' ⬝ S ⬝ S) = ((sz y₃ + sz x'') + 1) + 1 := rfl
                            have := sz_pos y₃
                            omega
                          exact ret_le (by rw [eu'2]; show sz y₀ + sz c' ≤ 2 * sz nc + 6; omega)
                      · injection eS'' with _ eS'''; cases eS'''
            · injection eS' with _ eS''; cases eS''

/-- **Master Universal Normalizing First-Item Comb Theorem (`no_S_S_c_t_v_norm`)**:
for **every** closed pure-`S` normalizing term `c` (all 37 normalizing blocks) and **every**
closed pure-`S` `t, v` (normalizing or not, hnf-less or not),
`¬ Convertible t (S ⬝ (S ⬝ c ⬝ t) ⬝ v)`. -/
theorem no_S_S_c_t_v_norm {c t v : Term} (hc : PureS c) (hnc : Normalizing c)
    (ht : PureS t) (hv : PureS v) : ¬ Convertible t (S ⬝ (S ⬝ c ⬝ t) ⬝ v) := by
  by_cases h0 : fold c = 0
  · rw [(fold_eq_zero hc).mp h0]
    exact no_S_SSt_v ht hv
  · by_cases h1 : fold c = 1
    · rw [shape1 hc h1]
      exact no_S_S_SS_t_v ht hv
    · by_cases h2 : fold c = 2
      · rw [shape2 hc h2]
        exact no_S_S_iterS_S_t_v 2 ht hv
      · exact no_S_S_c_t_v_norm_ge3 hc hnc (by omega) ht hv

/-- **Universal `S (S S) (S c)` obstruction for every normalizing `c`**:
for every closed pure-`S` normalizing `c`, `f = S ⬝ (S ⬝ S) ⬝ (S ⬝ c)` has no pointwise fixed point
`t` (eliminating all normalizing `(2, S c)` forms across Blocks 29 and 30 in one theorem). -/
theorem no_fp_S_SS_Sc_norm {c t : Term} (hc : PureS c) (hnc : Normalizing c) (ht : PureS t) :
    ¬ Convertible (S ⬝ (S ⬝ S) ⬝ (S ⬝ c) ⬝ t) t := by
  intro hfp
  have hred : WSteps (S ⬝ (S ⬝ S) ⬝ (S ⬝ c) ⬝ t)
      (S ⬝ (S ⬝ c ⬝ t) ⬝ (t ⬝ (S ⬝ c ⬝ t))) :=
    .step (.S (S ⬝ S) (S ⬝ c) t)
      (.step (.S S t (S ⬝ c ⬝ t)) (.refl _))
  exact no_S_S_c_t_v_norm hc hnc ht (.app ht (.app (.app .S hc) ht))
    (hfp.symm.trans (Convertible.of_wsteps hred))

/-- **Block 29 closed for ALL normalizing `f` (`no_fp_block29_norm`)**:
no normalizing closed pure-`S` term `f` with `fold f = 29` has any pointwise fixed point `t`
(normalizing or not, HNF or hnf-less). -/
theorem no_fp_block29_norm {f t : Term} (hf : PureS f) (hnf : Normalizing f) (ht : PureS t)
    (h29 : fold f = 29) : ¬ Convertible (f ⬝ t) t := by
  intro hfp
  obtain ⟨_, x, hx, ef, _⟩ := block29_exact_12 hf ht h29 hfp
  rw [ef] at hnf hfp
  exact no_fp_S_SS_Sc_norm hx (normalizing_of_S_SS_Sx hx hnf) ht hfp

/-- **Block 30 `(2, 11)` eliminated unconditionally**:
`f = S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S))` has no pointwise fixed point in closed pure `S`. -/
theorem no_fp_block30_2_11 {t : Term} (ht : PureS t) :
    ¬ Convertible (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S)) ⬝ t) t :=
  no_fp_S_SS_Sc_norm (.app (.app .S (.app .S .S)) .S)
    ⟨_, .refl _, normal_S2 (normal_S1 normal_S) normal_S⟩ ht

/-- **Block 30 `(2, 19)` eliminated unconditionally**:
`f = S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S))` has no pointwise fixed point in closed pure `S`. -/
theorem no_fp_block30_2_19 {t : Term} (ht : PureS t) :
    ¬ Convertible (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S)) ⬝ t) t :=
  no_fp_S_SS_Sc_norm (.app (.app .S (.app .S (.app .S .S))) .S)
    ⟨_, .refl _, normal_S2 (normal_S1 (normal_S1 normal_S)) normal_S⟩ ht

/-- **Block 30 `(2, 20)` literal `(16)` eliminated unconditionally**:
`f = S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S))` has no pointwise fixed point in closed pure `S`. -/
theorem no_fp_block30_2_20_16 {t : Term} (ht : PureS t) :
    ¬ Convertible (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S)) ⬝ t) t :=
  no_fp_S_SS_Sc_norm (.app (.app .S (.app (.app .S .S) .S)) .S)
    ⟨_, .refl _, normal_S2 (normal_S2 normal_S normal_S) normal_S⟩ ht

/-! ## Section 3: Unconditional `S (S t w) v` Obstruction for 32/38 Blocks -/

/-- **Unconditional `S (S t w) v` obstruction for all 30 non-column-31 blocks of `w`**:
for every closed pure-`S` `t, v, w` with `fold w ∉ {12, 22, 25, 27, 30, 31, 34, 36}`,
`¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v)`. -/
theorem no_S_St_w_v_of_not_col31 {t v w : Term} (ht : PureS t) (hv : PureS v) (hw : PureS w)
    (hnot : fold w ≠ 12 ∧ fold w ≠ 22 ∧ fold w ≠ 25 ∧ fold w ≠ 27 ∧
      fold w ≠ 30 ∧ fold w ≠ 31 ∧ fold w ≠ 34 ∧ fold w ≠ 36) :
    ¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v) := by
  intro hfp
  have hcert := a6Wall2CertB_eq
  simp only [a6Wall2CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at hcert
  have h_ft := hcert.1.1.2
  have h_y0 := hcert.1.2
  have h_b  := hcert.2
  have hnot_or : ¬ (((((((fold w = 12 ∨ fold w = 22) ∨ fold w = 25) ∨ fold w = 27) ∨
      fold w = 30) ∨ fold w = 31) ∨ fold w = 34) ∨ fold w = 36) := by
    rintro (((((((h | h) | h) | h) | h) | h) | h) | h)
    · exact hnot.1 h
    · exact hnot.2.1 h
    · exact hnot.2.2.1 h
    · exact hnot.2.2.2.1 h
    · exact hnot.2.2.2.2.1 h
    · exact hnot.2.2.2.2.2.1 h
    · exact hnot.2.2.2.2.2.2.1 h
    · exact hnot.2.2.2.2.2.2.2 h
  have ht31 : fold t = 31 := by
    have ef : fold t = β (β 0 (β (β 0 (fold t)) (fold w))) (fold v) :=
      fold_conv ht (.app (.app .S (.app (.app .S ht) hw)) hv) hfp
    have h1 := (h_ft (fold w) (fold_lt hw)).resolve_left hnot_or
    exact (h1 (fold t) (fold_lt ht) (fold v) (fold_lt hv)).resolve_left (fun hn => hn ef.symm)
  have h_no_y0 : ∀ y₀ : Nat, y₀ < 38 → β y₀ 31 ≠ fold w :=
    (h_y0 (fold w) (fold_lt hw)).resolve_left hnot_or
  have h_no_b : ∀ b : Nat, b < 38 → β b 27 ≠ fold w :=
    (h_b (fold w) (fold_lt hw)).resolve_left hnot_or
  suffices aux : ∀ (n : Nat) (u : Term), sz u ≤ n → PureS u → Convertible u t → False from
    aux (sz t) t (Nat.le_refl _) ht (.refl t)
  intro n
  induction n with
  | zero => intro u hsz _ _; have := sz_pos u; exfalso; omega
  | succ n ih =>
    intro u hsz hu hcu
    have hlt_ih : ∀ {z : Term}, PureS z → Convertible z t → sz z < sz u → False :=
      fun {z} hz hcz hlt => ih z (by omega) hz hcz
    have h2 : Convertible u (S ⬝ (S ⬝ t ⬝ w) ⬝ v) := hcu.trans hfp
    obtain ⟨a, b, hs, hca, _⟩ := hnf2_conv hu (.app (.app .S ht) hw) hv h2
    have ha := (steps_pure hu hs).app_inv.1.app_inv.2
    obtain ⟨u', w', hsa, hcu', hcw'⟩ := hnf2_conv ha ht hw hca
    have hpa := steps_pure ha hsa
    have hu' := hpa.app_inv.1.app_inv.2
    have hw' := hpa.app_inv.2
    have hu'31 : fold u' = 31 := (fold_conv hu' ht hcu').trans ht31
    have hw'fw : fold w' = fold w := fold_conv hw' hw hcw'
    have ea : a = S ⬝ u' ⬝ w' := by
      rcases Decidable.em (a = S ⬝ u' ⬝ w') with e | ne
      · exact e
      · exfalso
        obtain ⟨y₀, ew', _, hTDa⟩ := lemma_TD ha (plus_of_steps_ne hsa ne)
        have hy₀ : PureS y₀ := by rw [ew'] at hw'; exact hw'.app_inv.1
        have e : β (fold y₀) 31 = fold w := by
          rw [← hu'31, ← hw'fw, ew']; rfl
        exact h_no_y0 (fold y₀) (fold_lt hy₀) e
    rcases Decidable.em (u = S ⬝ a ⬝ b) with eu | neu
    · exact hlt_ih hu' hcu' (by
        rw [eu, ea]; have := sz_pos w'; have := sz_pos b
        show sz u' < (1 + ((1 + sz u') + sz w')) + sz b; omega)
    · obtain ⟨y, _, _, hTD⟩ := lemma_TD hu (plus_of_steps_ne hs neu)
      rcases hTD with ⟨um, eum, _⟩ | ⟨x, p, q, hsx, hnx, epq, hxq⟩
      · exact hlt_ih hu' hcu' (by
          rw [eum, ea]; have := sz_pos um; have := sz_pos w'
          show sz u' < sz um + ((1 + sz u') + sz w'); omega)
      · rw [ea] at epq
        injection epq with ep eq
        rw [← ep, ← eq] at hsx
        rw [← eq] at hxq
        have hx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
        have hy := (steps_pure (.app hx hw') hxq).app_inv.2
        rcases Decidable.em (w' = S) with ew'S | hw'neS
        · rw [ew'S] at hsx hxq
          rcases Decidable.em (u = S ⬝ x ⬝ (S ⬝ u') ⬝ S) with eu2 | neu2
          · exact hlt_ih hu' hcu' (by
              rw [eu2]; have := sz_pos x
              show sz u' < ((1 + sz x) + (1 + sz u')) + 1; omega)
          · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx neu2
            obtain ⟨u₀, l₀, eu₀⟩ := step_app s0
            rcases last_root hsx eu₀ hu with ⟨_, eF', hsu₀⟩ | ⟨_, _, _, _, _, eS', _⟩
            · injection eF' with eF1 eF2
              rw [← eF1] at hsu₀
              rw [← eF2] at eu₀
              have hu₀ : PureS u₀ := by rw [eu₀] at hu; exact hu.app_inv.1
              rcases Decidable.em (u₀ = S ⬝ x ⬝ (S ⬝ u')) with e0 | ne0
              · exact hlt_ih hu' hcu' (by
                  rw [eu₀, e0]; have := sz_pos x
                  show sz u' < ((1 + sz x) + (1 + sz u')) + 1; omega)
              · obtain ⟨y', eSu', _, hTD2⟩ := lemma_TD hu₀ (plus_of_steps_ne hsu₀ ne0)
                rcases hTD2 with ⟨um', eum', hss⟩ | ⟨_, _, _, _, _, _, _⟩
                · have hum' : PureS um' := by rw [eum'] at hu₀; exact hu₀.app_inv.1
                  have hsz_um' := lemma_SS_sz hum' hss
                  exact hlt_ih hu' hcu' (by
                    rw [eu₀, eum']
                    have h1 : sz (S ⬝ u') = sz y' + sz x := by rw [eSu']; rfl
                    have h2 : sz (S ⬝ u') = 1 + sz u' := rfl
                    show sz u' < (sz um' + sz x) + 1; omega)
                · injection eSu' with _ ex_u'
                  rw [← ex_u'] at hxq
                  have h1 : fold (u' ⬝ S) = β 1 (fold y) := (fold_wsteps hxq.weak (.app hu' .S)).2.symm
                  have h31_0 : fold (u' ⬝ S) = 36 := by show β (fold u') 0 = 36; rw [hu'31]; rfl
                  rw [h31_0] at h1
                  have hbad : (r38.all fun k => β 1 k != 36) = true := by decide +kernel
                  simp only [r38, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hbad
                  exact hbad (fold y) (fold_lt hy) h1.symm
            · injection eS' with _ eS''; cases eS''
        · have ex : x = S ⬝ S := xq_SS_is_1 hx hw' hy hnx hw'neS hxq
          rw [ex] at hsx
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ (S ⬝ u') ⬝ w') with eu2 | neu2
          · exact hlt_ih hu' hcu' (by
              rw [eu2]; have := sz_pos w'
              show sz u' < ((1 + (1 + 1)) + (1 + sz u')) + sz w'; omega)
          · obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
            rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', _, ew'b⟩ | ⟨b', _, eSu'⟩
            · have hb' : PureS b' := by rw [ew'b] at hw'; exact hw'.app_inv.1
              have e : β (fold b') 27 = fold w := by
                have e1 : fold (b' ⬝ (S ⬝ u')) = fold w := ew'b ▸ hw'fw
                have e2 : β (fold b') (β 0 (fold u')) = fold w := e1
                rw [hu'31] at e2; exact e2
              exact h_no_b (fold b') (fold_lt hb') e
            · injection eSu' with _ eu'SS
              rw [eu'SS] at hu'31
              exact absurd hu'31 (by decide)

/-- **Combined unconditional `S (S t w) v` obstruction (32 of 38 blocks of `w`)**:
for every closed pure-`S` `t, v, w` with `fold w ∉ {22, 25, 30, 31, 34, 36}`,
`¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v)`. -/
theorem no_S_St_w_v_32 {t v w : Term} (ht : PureS t) (hv : PureS v) (hw : PureS w)
    (hnot : fold w ≠ 22 ∧ fold w ≠ 25 ∧ fold w ≠ 30 ∧ fold w ≠ 31 ∧ fold w ≠ 34 ∧ fold w ≠ 36) :
    ¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v) := by
  by_cases h12 : fold w = 12
  · exact no_S_St_w_v_w12 ht hv hw h12
  · by_cases h27 : fold w = 27
    · exact no_S_St_w_v_w27 ht hv hw h27
    · exact no_S_St_w_v_of_not_col31 ht hv hw
        ⟨h12, hnot.1, hnot.2.1, h27, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2.1, hnot.2.2.2.2.2⟩

/-! ## Section 4: Diagonal Self-Application `p ⬝ p ≠_β p` & Nested Berarducci-Tree Teeth (Wall 3) -/

/-- No closed pure-`S` term `p` weakly reduces to `p ⬝ p` (direct consequence of `Desc.irrefl`). -/
theorem no_diag_fp_wsteps {p : Term} (hp : PureS p) : ¬ WSteps p (p ⬝ p) :=
  fun h => Desc.irrefl hp ⟨p ⬝ p, h, .left p .refl⟩

/-- No closed pure-`S` term `p` weakly reduces to `apps p L` for any non-empty `L`. -/
theorem no_left_comb_wsteps {p : Term} (hp : PureS p) {L : List Term} (hL : L ≠ []) :
    ¬ WSteps p (apps p L) := by
  intro h
  have hpsub : PSub p (apps p L) := by
    cases L with
    | nil => exact absurd rfl hL
    | cons a L' =>
      suffices ∀ (acc : Term) (M : List Term), PSub p acc → PSub p (apps acc M) from
        this (p ⬝ a) L' (.left a .refl)
      intro acc M hacc
      induction M generalizing acc with
      | nil => exact hacc
      | cons b M ih => exact ih (acc ⬝ b) (.left b hacc.sub)
  exact Desc.irrefl hp ⟨apps p L, h, hpsub⟩

/-- Computable spine-tooth extractor: `spineTooth? fuel d u` returns the `d`-th `FirstStable`
tooth `w` of `u` (at spine depth `d`). -/
def spineTooth? (fuel : Nat) : Nat → Term → Option Term
  | 0, u => (firstStable? fuel u).map Prod.snd
  | d + 1, u =>
    match firstStable? fuel u with
    | none => none
    | some (f, _) => spineTooth? fuel d f

/-- Computable nested binary Berarducci-tree tooth extractor along a finite path `path : List Nat`:
each entry `d` takes the `d`-th `FirstStable` tooth `w` and descends into `w`. -/
def treeTooth? (fuel : Nat) : List Nat → Term → Option Term
  | [], u => some u
  | d :: rest, u =>
    match spineTooth? fuel d u with
    | none => none
    | some w => treeTooth? fuel rest w

/-- Fold of the nested Berarducci-tree tooth at `path : List Nat`. -/
def treeToothFold? (fuel : Nat) (path : List Nat) (u : Term) : Option Nat :=
  (treeTooth? fuel path u).map fold

/-- Every spine tooth of any `u =_β p` for a diagonal fixed point `p ⬝ p =_β p` is pure and
convertible to `p`. -/
theorem diag_fp_spineTooth?_conv {p : Term} (hp : PureS p) (hc : Convertible (p ⬝ p) p) :
    ∀ (d fuel : Nat) {u w : Term}, PureS u → Convertible u p →
      spineTooth? fuel d u = some w → PureS w ∧ Convertible w p := by
  intro d
  induction d with
  | zero =>
    intro fuel u w hu hcu hst
    obtain ⟨_, f₁, w₁, _, hw₁, hF₁, _, cw₁, _⟩ :=
      diag_fp_forces_bot_and_self_tooth hp hu hc hcu
    cases hfs : firstStable? fuel u with
    | none => simp only [spineTooth?, hfs, Option.map_none] at hst; cases hst
    | some fw =>
      obtain ⟨f', w'⟩ := fw
      simp only [spineTooth?, hfs, Option.map_some] at hst
      injection hst with ew
      rw [← ew]
      have hF' := firstStable?_sound fuel hu hfs
      obtain ⟨cw, _⟩ := lemma_T hu hu (.refl u) hF'.1 hF'.2.1 hF₁.1 hF₁.2.1
      exact ⟨(steps_pure hu hF'.1).app_inv.2, cw.trans cw₁⟩
  | succ d ih =>
    intro fuel u w hu hcu hst
    obtain ⟨_, f₁, _, _, _, hF₁, cf₁, _, _⟩ :=
      diag_fp_forces_bot_and_self_tooth hp hu hc hcu
    cases hfs : firstStable? fuel u with
    | none => simp only [spineTooth?, hfs] at hst; cases hst
    | some fw =>
      obtain ⟨f', w'⟩ := fw
      simp only [spineTooth?, hfs] at hst
      have hF' := firstStable?_sound fuel hu hfs
      obtain ⟨_, cf'⟩ := lemma_T hu hu (.refl u) hF'.1 hF'.2.1 hF₁.1 hF₁.2.1
      exact ih fuel (steps_pure hu hF'.1).app_inv.1 (cf'.trans cf₁) hst

/-- Every nested Berarducci-tree tooth at any finite path `path : List Nat` of any `u =_β p` for a
diagonal fixed point `p ⬝ p =_β p` is pure and convertible to `p`. -/
theorem diag_fp_treeTooth?_conv {p : Term} (hp : PureS p) (hc : Convertible (p ⬝ p) p) :
    ∀ (path : List Nat) (fuel : Nat) {u w : Term}, PureS u → Convertible u p →
      treeTooth? fuel path u = some w → PureS w ∧ Convertible w p := by
  intro path
  induction path with
  | nil =>
    intro fuel u w hu hcu h
    simp only [treeTooth?] at h
    injection h with ew
    rw [← ew]
    exact ⟨hu, hcu⟩
  | cons d rest ih =>
    intro fuel u w hu hcu h
    cases hst : spineTooth? fuel d u with
    | none => simp only [treeTooth?, hst] at h; cases h
    | some w₁ =>
      simp only [treeTooth?, hst] at h
      obtain ⟨hw₁, cw₁⟩ := diag_fp_spineTooth?_conv hp hc d fuel hu hcu hst
      exact ih fuel hw₁ cw₁ h

/-- **Nested Berarducci-tree tooth fold obstruction**: for a diagonal fixed point `p ⬝ p =_β p`,
every nested tree tooth at every finite path `path : List Nat` must have fold `36`. -/
theorem diag_fp_treeToothFold?_eq_36 {p : Term} (hp : PureS p) (hc : Convertible (p ⬝ p) p)
    (path : List Nat) (fuel k : Nat) {u : Term} (hu : PureS u) (hcu : Convertible u p)
    (htf : treeToothFold? fuel path u = some k) : k = 36 := by
  have hp36 : fold p = 36 := (diag_fp_forces_bot_and_self_tooth hp hp hc (.refl p)).1
  cases htt : treeTooth? fuel path u with
  | none => simp only [treeToothFold?, htt, Option.map_none] at htf; cases htf
  | some w =>
    simp only [treeToothFold?, htt, Option.map_some] at htf
    injection htf with ek
    obtain ⟨hw, cw⟩ := diag_fp_treeTooth?_conv hp hc path fuel hu hcu htt
    rw [← ek]
    exact (fold_conv hw hp cw).trans hp36

theorem diag_fp_not_conv_of_treeToothFold?_ne {p v : Term} (hp : PureS p) (hv : PureS v)
    (hc : Convertible (p ⬝ p) p) {fuel k : Nat} {path : List Nat}
    (htf : treeToothFold? fuel path v = some k) (hne : k ≠ 36) : ¬ Convertible p v :=
  fun hpv => hne (diag_fp_treeToothFold?_eq_36 hp hc path fuel k hv hpv.symm htf)

/-- Bottom-up memoized enumeration of all closed pure-`S` terms of leaf counts `0 .. k`. -/
def termsUpTo : Nat → List (List Term)
  | 0 => [[]]
  | k + 1 =>
    let prev := termsUpTo k
    let next :=
      if k == 0 then [S]
      else
        (List.range k).flatMap fun i =>
          let l := prev.getD (i + 1) []
          let r := prev.getD (k - i) []
          l.flatMap fun a => r.map fun b => a ⬝ b
    prev ++ [next]

/-- Complete enumeration of all closed pure-`S` terms of exact leaf count `n`. -/
def termsOfSize (n : Nat) : List Term := (termsUpTo n).getD n []

theorem termsUpTo_length : ∀ k, (termsUpTo k).length = k + 1
  | 0 => rfl
  | k + 1 => by
    simp only [termsUpTo, List.length_append, List.length_singleton]
    rw [termsUpTo_length k]

theorem termsUpTo_getD_le : ∀ {k j : Nat}, j ≤ k →
    (termsUpTo k).getD j [] = (termsUpTo j).getD j [] := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have : j = 0 := Nat.le_zero.mp hj
    subst this; rfl
  | succ k ih =>
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · rfl
    · have hjk : j ≤ k := Nat.le_of_lt_succ hlt
      simp only [termsUpTo, List.getD_eq_getElem?_getD]
      have hlen : j < (termsUpTo k).length := by rw [termsUpTo_length]; omega
      rw [List.getElem?_append_left hlen]
      simpa only [List.getD_eq_getElem?_getD] using ih hjk

theorem termsOfSize_zero : termsOfSize 0 = [] := rfl
theorem termsOfSize_one : termsOfSize 1 = [S] := rfl

theorem termsOfSize_succ_succ (m : Nat) :
    termsOfSize (m + 2) =
      (List.range (m + 1)).flatMap fun i =>
        let l := termsOfSize (i + 1)
        let r := termsOfSize (m + 1 - i)
        l.flatMap fun a => r.map fun b => a ⬝ b := by
  have hlen : (termsUpTo (m + 1)).length = m + 2 := termsUpTo_length (m + 1)
  have hstep : termsUpTo (m + 2) = termsUpTo (m + 1) ++
      [(List.range (m + 1)).flatMap fun i =>
        let l := (termsUpTo (m + 1)).getD (i + 1) []
        let r := (termsUpTo (m + 1)).getD (m + 1 - i) []
        l.flatMap fun a => r.map fun b => a ⬝ b] := rfl
  unfold termsOfSize
  rw [hstep, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  have flatMap_congr : ∀ {α β : Type} (l : List α) (f g : α → List β),
      (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := by
    intro α β l f g h
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons]
      rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]
  refine flatMap_congr (List.range (m + 1)) _ _ fun i hi => ?_
  have hlt : i < m + 1 := List.mem_range.mp hi
  have h1 : (termsUpTo (m + 1)).getD (i + 1) [] = (termsUpTo (i + 1)).getD (i + 1) [] :=
    termsUpTo_getD_le (by omega)
  have h2 : (termsUpTo (m + 1)).getD (m + 1 - i) [] = (termsUpTo (m + 1 - i)).getD (m + 1 - i) [] :=
    termsUpTo_getD_le (by omega)
  simp only [h1, h2]

theorem mem_termsOfSize : ∀ (n : Nat) (t : Term), PureS t → sz t = n → t ∈ termsOfSize n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t ht hsz
    cases ht with
    | S =>
      have : n = 1 := hsz.symm
      subst this; simp [termsOfSize_one]
    | @app a b ha hb =>
      have hsa := sz_pos a
      have hsb := sz_pos b
      have hsum : sz a + sz b = n := hsz
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [termsOfSize_succ_succ]
      simp only [List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨sz a - 1, by omega, a, ?_, b, ?_, rfl⟩
      · have heq1 : sz a - 1 + 1 = sz a := by omega
        rw [heq1]
        exact ih (sz a) (by omega) a ha rfl
      · have heq2 : m + 1 - (sz a - 1) = sz b := by omega
        rw [heq2]
        exact ih (sz b) (by omega) b hb rfl

/-- The 8 nested Berarducci-tree paths (including depth-2 `[2, 1]`) separating all 151 `fold = 36`
terms of size `≤ 9`. -/
def diagPaths9 : List (List Nat) :=
  [[0], [1], [2], [3], [4], [6], [7], [2, 1]]

def hasNon36TreeToothB (fuel : Nat) (paths : List (List Nat)) (t : Term) : Bool :=
  paths.any fun path =>
    match treeToothFold? fuel path t with
    | some k => k != 36
    | none => false

theorem diag_fp_not_conv_of_hasNon36TreeToothB {p v : Term} (hp : PureS p) (hv : PureS v)
    (hc : Convertible (p ⬝ p) p) {fuel : Nat} {paths : List (List Nat)}
    (hb : hasNon36TreeToothB fuel paths v = true) : ¬ Convertible p v := by
  simp only [hasNon36TreeToothB, List.any_eq_true] at hb
  obtain ⟨path, _, hmatch⟩ := hb
  cases htf : treeToothFold? fuel path v with
  | none => rw [htf] at hmatch; cases hmatch
  | some k =>
    rw [htf] at hmatch
    simp only [bne_iff_ne, ne_eq] at hmatch
    exact diag_fp_not_conv_of_treeToothFold?_ne hp hv hc htf hmatch

/-- Finite kernel-checked certificate: every `fold = 36` closed pure-`S` term of size `8` or `9`
(all 151 terms) has a non-36 nested Berarducci-tree tooth along `diagPaths9` within fuel `30`. -/
def sz89DiagCertB : Bool :=
  ((termsOfSize 8).all fun t => (fold t != 36) || hasNon36TreeToothB 30 diagPaths9 t) &&
  ((termsOfSize 9).all fun t => (fold t != 36) || hasNon36TreeToothB 30 diagPaths9 t)

theorem sz89DiagCertB_eq : sz89DiagCertB = true := by decide +kernel

theorem leaves_eq_sz : ∀ t : Term, PureS t → FireTwoStateComplete.leaves t = sz t
  | .S, _ => rfl
  | .app a b, h => by
    show FireTwoStateComplete.leaves a + FireTwoStateComplete.leaves b = sz a + sz b
    rw [leaves_eq_sz a h.app_inv.1, leaves_eq_sz b h.app_inv.2]

/-- **Exhaustive Size-`≤ 9` Diagonal Separation (`diag_fp_not_conv_of_sz_le_9`)**:
no closed pure-`S` diagonal fixed point `p ⬝ p =_β p` is convertible to ANY closed pure-`S` term
`v` of size `≤ 9` (all 2,056 terms: sizes `≤ 7` have `fold ≠ 36`, sizes 8–9 all have a non-36
nested Berarducci-tree tooth). -/
theorem diag_fp_not_conv_of_sz_le_9 {p v : Term} (hp : PureS p) (hv : PureS v)
    (hc : Convertible (p ⬝ p) p) (hsz : sz v ≤ 9) : ¬ Convertible p v := by
  intro hpv
  have hv36 : fold v = 36 :=
    (fold_conv hv hp hpv.symm).trans (diag_fp_forces_bot_and_self_tooth hp hp hc (.refl p)).1
  have hge8 : 8 ≤ sz v := by
    rcases Nat.lt_or_ge (sz v) 8 with hlt | hge
    · exact absurd hv36 (SDynamicsMin.no_bot_le_seven v hv (by rw [leaves_eq_sz v hv]; omega))
    · exact hge
  have hcert := sz89DiagCertB_eq
  simp only [sz89DiagCertB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at hcert
  have h89 : sz v = 8 ∨ sz v = 9 := by omega
  rcases h89 with h8 | h9
  · have hmem := mem_termsOfSize 8 v hv h8
    have hok := (hcert.1 v hmem).resolve_left (fun hn => hn hv36)
    exact diag_fp_not_conv_of_hasNon36TreeToothB hp hv hc hok hpv
  · have hmem := mem_termsOfSize 9 v hv h9
    have hok := (hcert.2 v hmem).resolve_left (fun hn => hn hv36)
    exact diag_fp_not_conv_of_hasNon36TreeToothB hp hv hc hok hpv

/-- Certificate separating the dynamical witnesses `w8`, `w12`, and `e11` from any diagonal fixed
point `p ⬝ p =_β p`. -/
def dynDiagCertB : Bool :=
  hasNon36TreeToothB 30 [[0]] SDynamicsMin.w8 &&
  hasNon36TreeToothB 30 [[1, 1]] SDynamics.w12 &&
  hasNon36TreeToothB 30 [[0]] SDynamicsGrowth.e11

theorem dynDiagCertB_eq : dynDiagCertB = true := by decide +kernel

/-- No diagonal fixed point `p ⬝ p =_β p` is convertible to `w8`, `w12`, or `e11`. -/
theorem diag_fp_not_conv_dynamics {p : Term} (hp : PureS p) (hc : Convertible (p ⬝ p) p) :
    ¬ Convertible p SDynamicsMin.w8 ∧
    ¬ Convertible p SDynamics.w12 ∧
    ¬ Convertible p SDynamicsGrowth.e11 := by
  have h := dynDiagCertB_eq
  simp only [dynDiagCertB, Bool.and_eq_true] at h
  exact
    ⟨diag_fp_not_conv_of_hasNon36TreeToothB hp SDynamicsMin.w8_pure hc h.1.1,
     diag_fp_not_conv_of_hasNon36TreeToothB hp SDynamics.w12_pure hc h.1.2,
     diag_fp_not_conv_of_hasNon36TreeToothB hp SDynamicsGrowth.e11_pure hc h.2⟩

end A6Wall2Diag
