import Ski.SDynamicsSharp
open Term

/-!
# Classic Open Questions of Pure `S`: `S (S t w) v` (33/38 Blocks), Complete 8-Leaf `=_β` Classification, & Size-`≤ 10` Diagonal Separation

This module extends `Ski.ClassicOpen` (#211), `Ski.A6Wall2Diag` (#230), and `Ski.SDynamicsSharp`
(#232) on both Open Question A6 (`f ⬝ t ≠_β t`) and the non-normalizing Word Problem (`=_β` on
`fold = 36`):

1. **Unconditional `S (S t w) v` Obstruction for `fold w = 22` → 33/38 Blocks (`no_S_St_w_v_w22`,
   `no_S_St_w_v_33`, `no_fp_block21_y4`)**:
   * `steps_SS_S4_eq`: 0-step rigidity `Steps um (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) → um = S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))`
     (via `Ncfp.ss_link`), eliminating both non-literal Form 1 and Form 2b (`q = S`) in one stroke.
   * `no_S_St_w_v_w22`: for all closed pure-`S` `t, v, w` with `fold w = 22` (normalizing or not,
     hnf-less or not), `¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v)`.
   * `no_S_St_w_v_33`: combines `A6Wall2Diag.no_S_St_w_v_32` and `no_S_St_w_v_w22` to cover
     **33 of 38 blocks of `w`** unconditionally (all except `{25, 30, 31, 34, 36}`).
   * `no_fp_block21_y4`: eliminates `fold y = 4` (`y = S ⬝ (S ⬝ (S ⬝ S))`) from Block 21's
     remaining `f = S ⬝ (S ⬝ S) ⬝ x` (`x →* S ⬝ S ⬝ y`) case.

2. **General Nested Berarducci-Tree `Convertible` Invariance & Exact `=_β`-Classification of All
   15 Minimal 8-Leaf `fold = 36` Terms**:
   * `treeToothFold?_conv` & `not_conv_of_treeToothFold?_ne`: general nested binary Berarducci-tree
     tooth-fold invariance under `Convertible u v` for arbitrary finite tree paths `path : List Nat`
     (generalizing `ClassicOpen.toothFold?_conv`).
   * `bot8_reps_pairwise_not_conv`: proves pairwise non-convertibility `¬ Convertible u v` across
     all **28 pairs** of the 8 minimal 8-leaf orbit representatives
     `{bot8_0, bot8_1, bot8_2, bot8_4, bot8_5, bot8_7, bot8_9, bot8_12}` (showing the 15 minimal
     8-leaf `fold = 36` terms partition into **exact 8 `=_β`-equivalence classes** coinciding
     1-to-1 with their 8 head-reduction orbits).

3. **Exhaustive Size-`≤ 10` Diagonal Self-Application Separation (`diag_fp_not_conv_of_sz_le_10`)**:
   * Extends `A6Wall2Diag.diag_fp_not_conv_of_sz_le_9` across all 4,862 size-10 closed pure-`S`
     terms (all 741 `fold = 36` terms covered by 18 nested Berarducci-tree paths at fuel `25`,
     including depth-3 paths `[0, 1, 1]` and `[1, 1, 1]`): **no closed pure-`S` diagonal fixed
     point `p ⬝ p =_β p` is convertible to ANY closed pure-`S` term of size `≤ 10`** (6,918 terms).
-/

namespace ClassicOpen2
open HnfS HeadRec Conv Ncfp PointwiseFixedPoint A6Frontier A6Close A6Walls
open ClassicOpen A6Close2 A6Wall2Diag SDynamicsSharp FireSemidec FireDecidable FireUnbounded FireTwoStateComplete
open BExp (shape1 shape3 shape6 shape12)

/-! ## Section 1: Unconditional `no_S_St_w_v_w22`, `no_S_St_w_v_33`, & Block 21 `y = 4` -/

/-- Finite certificates for `no_S_St_w_v_w22` (`fold w = 22`). -/
def w22CertB : Bool :=
  -- 1. ft: β (β 0 (β (β 0 ft) 22)) fv = ft → ft = 31
  (r38.all fun ft => r38.all fun fv => (β (β 0 (β (β 0 ft) 22)) fv != ft) || (ft == 31)) &&
  -- 2. y₀: β y₀ 31 = 22 → y₀ = 4
  (r38.all fun y₀ => (β y₀ 31 != 22) || (y₀ == 4)) &&
  -- 3. x₀ ≠ 0, q: β x₀ q = 12 → x₀ = 1 ∨ q = 0
  (r38.all fun x₀ => r38.all fun q => (x₀ == 0) || (β x₀ q != 12) || (x₀ == 1 || q == 0)) &&
  -- 4. Form 0 P3: β b' 27 = 22 → b' = 4
  (r38.all fun b' => (β b' 27 != 22) || (b' == 4)) &&
  -- 5. Form 0 P3: β x' 31 = β 4 4 → x' = 4
  (r38.all fun x' => (β x' 31 != β 4 4) || (x' == 4)) &&
  -- 6. Form 1 P3 lr2: β b' 12 = 31 ∧ β x' 4 = β 4 b' ∧ β (β (β 0 x') 1) 4 = 31 → x' = 4
  (r38.all fun x' => r38.all fun b' =>
    (β b' 12 != 31) || (β x' 4 != β 4 b') || (β (β (β 0 x') 1) 4 != 31) || (x' == 4)) &&
  -- 7. Form 2a lr2 (in a): β p 4 = 31 ∧ β x₁ 2 = β 2 p ∧ β (β (β 0 x₁) 0) 2 = 31 → x₁ ∈ {7, 8, 17}
  (r38.all fun x₁ => r38.all fun p =>
    (β p 4 != 31) || (β x₁ 2 != β 2 p) || (β (β (β 0 x₁) 0) 2 != 31) ||
    (x₁ == 7 || x₁ == 8 || x₁ == 17)) &&
  -- 8. Form 2a u-step P3-2 lr2: β p 4 = 31 ∧ β x' 2 = β 2 (β 2 p) ∧ β (β (β 0 x') 0) 2 = 31 → x' ∈ {7, 8, 17}
  (r38.all fun x' => r38.all fun p =>
    (β p 4 != 31) || (β x' 2 != β 2 (β 2 p)) || (β (β (β 0 x') 0) 2 != 31) ||
    (x' == 7 || x' == 8 || x' == 17))

theorem w22CertB_eq : w22CertB = true := by decide +kernel

/-- Zero-step rigidity: `Steps um (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))` implies
`um = S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))` (via `Ncfp.ss_link`). -/
theorem steps_SS_S4_eq {um : Term} (hum : PureS um)
    (hs : Steps um (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) :
    um = S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) := by
  rcases Decidable.em (um = S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) with rfl | hne
  · rfl
  · exfalso
    obtain ⟨_, _, _, e2, _⟩ := ss_link hum (plus_of_steps_ne hs hne)
    injection e2 with _ eSS
    cases eSS

/-- Helper: no `x` with `fold x ∈ {7, 8, 17}` satisfies `Steps (x ⬝ (S ⬝ (S ⬝ S))) (S ⬝ (S ⬝ S) ⬝ p)`. -/
theorem fold7_8_17_not_S_SS {x p : Term} (hx : PureS x)
    (h : fold x = 7 ∨ fold x = 8 ∨ fold x = 17)
    (hs : Steps (x ⬝ (S ⬝ (S ⬝ S))) (S ⬝ (S ⬝ S) ⬝ p)) : False := by
  rcases h with h7 | h8 | h17
  · rw [A6Close2.shape7 hx h7] at hs
    have hred : Steps (S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ (S ⬝ S)))
        (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) :=
      .step (.S (S ⬝ S) S (S ⬝ (S ⬝ S)))
        (.step (.S S (S ⬝ (S ⬝ S)) (S ⬝ (S ⬝ (S ⬝ S)))) (.refl _))
    have eq : S ⬝ (S ⬝ S) ⬝ p =
        S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) := by
      rcases InfNF.steps_cmp hs hred with h1 | h1
      · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1).symm
      · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h1
    injection eq with eq1 _
    injection eq1 with _ eq2
    injection eq2 with _ eq3
    cases eq3
  · rw [shape8 hx h8] at hs
    have eq := InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) hs
    injection eq with eq1 _
    injection eq1 with _ eq2
    injection eq2 with _ eq3
    cases eq3
  · obtain ⟨r, _, ex⟩ := shape17_head hx h17
    rw [ex] at hs h17
    have eq := InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) hs
    injection eq with eq1 _
    injection eq1 with _ eq2
    rw [← eq2] at h17
    exact absurd h17 (by decide)

/-- Helper: no `x` with `fold x ∈ {7, 8, 17}` satisfies `Steps (x ⬝ (S ⬝ (S ⬝ S))) (S ⬝ S ⬝ b' ⬝ (S ⬝ S))`. -/
theorem fold7_8_17_not_SS_b_SS {x b' : Term} (hx : PureS x)
    (h : fold x = 7 ∨ fold x = 8 ∨ fold x = 17)
    (hs : Steps (x ⬝ (S ⬝ (S ⬝ S))) (S ⬝ S ⬝ b' ⬝ (S ⬝ S))) : False :=
  fold7_8_17_not_S_SS hx h (hs.trans (.step (.S S b' (S ⬝ S)) (.refl _)))

/-- **Unconditional `S (S t w) v` obstruction for `fold w = 22`**:
for all closed pure-`S` `t, v, w` with `fold w = 22` (normalizing or not, hnf-less or not),
`¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v)`. -/
theorem no_S_St_w_v_w22 {t v w : Term} (ht : PureS t) (hv : PureS v) (hw : PureS w)
    (hw22 : fold w = 22) : ¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v) := by
  intro hfp
  let S4 : Term := S ⬝ (S ⬝ (S ⬝ S))
  have hcert := w22CertB_eq
  simp only [w22CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hcert
  have h_ft    := hcert.1.1.1.1.1.1.1
  have h_y0    := hcert.1.1.1.1.1.1.2
  have h_x0q   := hcert.1.1.1.1.1.2
  have h_p3b   := hcert.1.1.1.1.2
  have h_p3x   := hcert.1.1.1.2
  have h_f1lr2 := hcert.1.1.2
  have h_f2a   := hcert.1.2
  have h_f2u   := hcert.2
  have ht31 : fold t = 31 := by
    have ef : fold t = β (β 0 (β (β 0 (fold t)) 22)) (fold v) := by
      have e := fold_conv ht (.app (.app .S (.app (.app .S ht) hw)) hv) hfp
      show fold t = β (β 0 (β (β 0 (fold t)) 22)) (fold v)
      rw [← hw22]; exact e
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
    have hw'22 : fold w' = 22 := (fold_conv hw' hw hcw').trans hw22
    have hu'neS : u' ≠ S := by intro e; rw [e] at hu'31; exact absurd hu'31 (by decide)
    have hw'neS : w' ≠ S := by intro e; rw [e] at hw'22; exact absurd hw'22 (by decide)
    have h_a_forms :
        (a = S ⬝ u' ⬝ w') ∨
        (a = (S ⬝ S ⬝ S4) ⬝ u' ∧ w' = S4 ⬝ u') ∨
        (∃ e₀ p, PureS e₀ ∧ PureS p ∧ a = e₀ ⬝ S4 ∧ Steps e₀ (S ⬝ (S ⬝ S) ⬝ p) ∧ u' = p ⬝ S4) := by
      rcases Decidable.em (a = S ⬝ u' ⬝ w') with e | ne
      · exact .inl e
      · obtain ⟨y₀, ew', _, hTDa⟩ := lemma_TD ha (plus_of_steps_ne hsa ne)
        rcases hTDa with ⟨um, ea, hss⟩ | ⟨x₀, p, q, hsx₀, hnx₀, epq, hxq₀⟩
        · have hum : PureS um := by rw [ea] at ha; exact ha.app_inv.1
          have hy₀ : PureS y₀ := (steps_pure hum hss).app_inv.2
          have hy₀4 : fold y₀ = 4 := by
            have e : β (fold y₀) 31 = 22 := by rw [← hu'31]; rw [ew'] at hw'22; exact hw'22
            exact (h_y0 (fold y₀) (fold_lt hy₀)).resolve_left (fun hn => hn e)
          have ey₀ : y₀ = S4 := shape4 hy₀ hy₀4
          rw [ey₀] at hss ew'
          rw [steps_SS_S4_eq hum hss] at ea
          exact .inr (.inl ⟨ea, ew'⟩)
        · have hpx₀ := steps_pure ha hsx₀
          have hx₀ := hpx₀.app_inv.1.app_inv.1.app_inv.2
          have hp := hpx₀.app_inv.1.app_inv.2
          have hq := hpx₀.app_inv.2
          have hy₀ : PureS y₀ := (steps_pure (.app hx₀ hq) hxq₀).app_inv.2
          have hy₀4 : fold y₀ = 4 := by
            have e : β (fold y₀) 31 = 22 := by rw [← hu'31]; rw [ew'] at hw'22; exact hw'22
            exact (h_y0 (fold y₀) (fold_lt hy₀)).resolve_left (fun hn => hn e)
          have ey₀ : y₀ = S4 := shape4 hy₀ hy₀4
          rw [ey₀] at hxq₀
          have hx₀ne0 : fold x₀ ≠ 0 := fun h0 => hnx₀ ((fold_eq_zero hx₀).mp h0)
          have hx₀q12 : β (fold x₀) (fold q) = 12 := (fold_wsteps hxq₀.weak (.app hx₀ hq)).2.symm
          have hcases : fold x₀ = 1 ∨ fold q = 0 := by
            rcases h_x0q (fold x₀) (fold_lt hx₀) (fold q) (fold_lt hq) with (h1 | h2) | h3
            · exact absurd h1 hx₀ne0
            · exact absurd hx₀q12 h2
            · exact h3
          rcases hcases with hx₀1 | hq0
          · have ex₀ : x₀ = S ⬝ S := shape1 hx₀ hx₀1
            rw [ex₀] at hxq₀ hsx₀
            have eq4 : S ⬝ S ⬝ S4 = S ⬝ S ⬝ q :=
              InfNF.steps_from_hnf (.inr (.inr ⟨S, q, rfl⟩)) hxq₀
            injection eq4 with _ eqS4
            rw [← eqS4] at hsx₀ epq
            rcases Decidable.em (a = S ⬝ (S ⬝ S) ⬝ p ⬝ S4) with rfl | hne2
            · exact .inr (.inr ⟨S ⬝ (S ⬝ S) ⬝ p, p, .app (.app .S (.app .S .S)) hp, hp, rfl, .refl _, epq⟩)
            · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx₀ hne2
              obtain ⟨e₀, l₀, ee₀⟩ := step_app s0
              rcases last_root hsx₀ ee₀ ha with ⟨_, eF, hsu₀⟩ | ⟨x₁, p₁, q₁, _, hsx₁, eF, hxq₁⟩
              · injection eF with eF1 eF2
                rw [← eF1] at hsu₀
                rw [← eF2] at ee₀
                have he₀ : PureS e₀ := by rw [ee₀] at ha; exact ha.app_inv.1
                exact .inr (.inr ⟨e₀, p, he₀, hp, ee₀, hsu₀, epq⟩)
              · exfalso
                injection eF with eF1 eF2
                injection eF2 with ep₁ eq₁
                rw [← ep₁, ← eq₁] at hsx₁
                rw [← eq₁, ← eF1] at hxq₁
                have hx₁ := (steps_pure ha hsx₁).app_inv.1.app_inv.1.app_inv.2
                have hp4 : β (fold p) 4 = 31 := by rw [epq] at hu'31; exact hu'31
                have hx₁2 : β (fold x₁) 2 = β 2 (fold p) :=
                  (fold_wsteps hxq₁.weak (.app hx₁ (.app .S (.app .S .S)))).2.symm
                have ha31 : β (β (β 0 (fold x₁)) 0) 2 = 31 := by
                  have ef := (fold_wsteps hsa.weak ha).2
                  have ef2 := (fold_wsteps hsx₁.weak ha).2
                  have hf : fold (S ⬝ u' ⬝ w') = 31 := by
                    show β (β 0 (fold u')) (fold w') = 31; rw [hu'31, hw'22]; rfl
                  rw [hf] at ef
                  exact ef2.trans ef.symm
                have hx₁_cases : fold x₁ = 7 ∨ fold x₁ = 8 ∨ fold x₁ = 17 := by
                  rcases h_f2a (fold x₁) (fold_lt hx₁) (fold p) (fold_lt hp) with
                    ((h1 | h2) | h3) | ((h4 | h5) | h6)
                  · exact absurd hp4 h1
                  · exact absurd hx₁2 h2
                  · exact absurd ha31 h3
                  · exact .inl h4
                  · exact .inr (.inl h5)
                  · exact .inr (.inr h6)
                exact fold7_8_17_not_S_SS hx₁ hx₁_cases hxq₁
          · exfalso
            rw [(fold_eq_zero hq).mp hq0] at hxq₀
            have eq := steps_SS_S4_eq (.app hx₀ .S) hxq₀
            injection eq with _ eS
            cases eS
    have hsz_a : sz u' + 2 ≤ sz a := by
      rcases h_a_forms with rfl | ⟨rfl, _⟩ | ⟨e₀, p, he₀, _, rfl, hse₀, rfl⟩
      · have := sz_pos w'; show sz u' + 2 ≤ (1 + sz u') + sz w'; omega
      · show sz u' + 2 ≤ ((1 + 1) + (1 + (1 + (1 + 1)))) + sz u'; omega
      · have hsz_e₀ := lemma_S_SS_sz he₀ hse₀
        show (sz p + sz S4) + 2 ≤ sz e₀ + sz S4; omega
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
                  have hb'4 : fold b' = 4 := by
                    have e : β (fold b') 27 = 22 := by
                      have ef : fold (b' ⬝ (S ⬝ u')) = 22 := ew'b ▸ hw'22
                      have ef' : β (fold b') (β 0 (fold u')) = 22 := ef
                      rw [hu'31] at ef'; exact ef'
                    exact (h_p3b (fold b') (fold_lt hb')).resolve_left (fun hn => hn e)
                  have hx'22 : β (fold x') 31 = β 4 4 := by
                    have ef := (fold_wsteps hxq'.weak (.app hx' hu')).2.symm
                    show β (fold x') 31 = β 4 4
                    rw [← hu'31]; refine ef.trans ?_
                    show β 4 (fold b') = β 4 4; rw [hb'4]
                  have hx'4 : fold x' = 4 :=
                    (h_p3x (fold x') (fold_lt hx')).resolve_left (fun hn => hn hx'22)
                  rw [shape4 hx' hx'4] at hxq'
                  have eq := InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ (S ⬝ S), u', rfl⟩)) hxq'
                  injection eq with _ eu'b'
                  rw [← eu'b', hb'4] at hu'31
                  exact absurd hu'31 (by decide)
            · injection eSu' with _ eu'SS
              rw [eu'SS] at hu'31
              exact absurd hu'31 (by decide)
        · -- Form 1: `a = (S ⬝ S ⬝ S4) ⬝ u'`, `p = S ⬝ S ⬝ S4`, `q = u'`, `x = S ⬝ S`.
          rw [ea1] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rw [← eq] at hxq
          have hx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
          have hy := (steps_pure (.app hx hu') hxq).app_inv.2
          have ex : x = S ⬝ S := xq_SS_is_1 hx hu' hy hnx hu'neS hxq
          rw [ex] at hsx
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S4) ⬝ u') with eu2 | neu2
          · exact hlt_ih hu' hcu' (by rw [eu2]; exact sz_arg_lt _ u')
          · obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
            rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', eF, eu'b⟩ | ⟨b', _, eSSS4⟩
            · rw [eF] at hsF
              rcases Decidable.em (u = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' ⬝ (S ⬝ S ⬝ S4)) with euF | neuF
              · exact hlt_ih hu' hcu' (by
                  rw [eu'b, euF]
                  show sz b' + sz (S ⬝ S ⬝ S4) < ((1 + (1 + (1 + 1))) + sz b') + sz (S ⬝ S ⬝ S4); omega)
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
                      show sz b' + sz (S ⬝ S ⬝ S4) < ((1 + (1 + (1 + 1))) + sz b') + sz (S ⬝ S ⬝ S4); omega)
                  · obtain ⟨y', eb', _, hTD2⟩ := lemma_TD he₁ (plus_of_steps_ne hsu₀ ne1)
                    rcases hTD2 with ⟨um', eum', hss⟩ | ⟨x'', p'', q'', hsx'', hnx'', epq'', hxq''⟩
                    · have hum' : PureS um' := by rw [eum'] at he₁; exact he₁.app_inv.1
                      have hsz_um' := lemma_SS_sz hum' hss
                      exact hlt_ih hu' hcu' (by
                        rw [eu'b, eb', eu₁, eum']
                        show (sz y' + (1 + (1 + 1))) + sz (S ⬝ S ⬝ S4) <
                          (sz um' + (1 + (1 + 1))) + sz (S ⬝ S ⬝ S4); omega)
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
                · injection eF' with eF1 eF2
                  injection eF2 with ep' eq'
                  rw [← ep', ← eq'] at hsx'
                  rw [← eq', ← eF1] at hxq'
                  have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                  have hS4p : PureS S4 := .app .S (.app .S (.app .S .S))
                  have hb' := (steps_pure (.app hx' hS4p) hxq').app_inv.2
                  have hb'12 : β (fold b') 12 = 31 := by rw [eu'b] at hu'31; exact hu'31
                  have hx'4 : β (fold x') 4 = β 4 (fold b') :=
                    (fold_wsteps hxq'.weak (.app hx' hS4p)).2.symm
                  have hu31' : β (β (β 0 (fold x')) 1) 4 = 31 := by
                    have ef := (fold_wsteps hsx'.weak hu).2
                    rw [hu31] at ef; exact ef
                  have hx'eq4 : fold x' = 4 := by
                    rcases h_f1lr2 (fold x') (fold_lt hx') (fold b') (fold_lt hb') with
                      ((h1 | h2) | h3) | h4
                    · exact absurd hb'12 h1
                    · exact absurd hx'4 h2
                    · exact absurd hu31' h3
                    · exact h4
                  rw [shape4 hx' hx'eq4] at hxq'
                  have eq := InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ (S ⬝ S), S4, rfl⟩)) hxq'
                  injection eq with _ eb'
                  rw [eu'b, eb'] at hu'31
                  exact absurd hu'31 (by decide)
            · injection eSSS4 with _ eS4_SS
              have eS4' : S ⬝ (S ⬝ (S ⬝ S)) = S ⬝ S := eS4_SS
              injection eS4' with _ eSS_S
              cases eSS_S
        · -- Form 2a: `a = e₀ ⬝ S4`, `Steps e₀ (S ⬝ (S ⬝ S) ⬝ p₀)`, `u' = p₀ ⬝ S4`.
          rw [ea2] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rw [← eq] at hxq
          have hS4p : PureS S4 := .app .S (.app .S (.app .S .S))
          have hx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
          have hy := (steps_pure (.app hx hS4p) hxq).app_inv.2
          have ex : x = S ⬝ S :=
            xq_SS_is_1 hx hS4p hy hnx (by intro h; change S ⬝ (S ⬝ (S ⬝ S)) = S at h; cases h) hxq
          rw [ex] at hsx
          have hsz_e₀ : sz p₀ + 2 ≤ sz e₀ := lemma_S_SS_sz he₀ hse₀
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ e₀ ⬝ S4) with eu2 | neu2
          · exact hlt_ih hu' hcu' (by
              rw [eu2, eu'2]; show sz p₀ + sz S4 < ((1 + (1 + 1)) + sz e₀) + sz S4; omega)
          · obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
            rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', _, eS4b⟩ | ⟨b', eF, ee₀b⟩
            · have eS4b' : S ⬝ (S ⬝ (S ⬝ S)) = b' ⬝ e₀ := eS4b
              injection eS4b' with _ ee₀_SS
              rw [← ee₀_SS] at hse₀
              have h0 := InfNF.steps_from_hnf (.inr (.inl ⟨S ⬝ S, rfl⟩)) hse₀
              injection h0 with h0a _
              cases h0a
            · rw [eF] at hsF
              rcases lemma_S_SS_forms he₀ hse₀ with he₀0 | ⟨um₁, y₁, _, _, he₀1, _, ep₀1, hsz_um₁⟩ |
                  ⟨x₁, y₁, _, _, he₀2, _, _, ep₀2, hsz_x₁⟩
              · rw [he₀0] at ee₀b
                injection ee₀b with _ ep₀SS
                rw [eu'2, ep₀SS] at hu'31
                exact absurd hu'31 (by decide)
              · rw [he₀1] at ee₀b
                injection ee₀b with eb' _
                rw [← eb'] at hsF
                rcases Decidable.em (u = S ⬝ S ⬝ um₁ ⬝ (S ⬝ S) ⬝ S4) with euF | neuF
                · exact hlt_ih hu' hcu' (by
                    rw [euF, eu'2, ep₀1]
                    show (sz y₁ + (1 + 1)) + sz S4 <
                      (((1 + 1) + sz um₁) + (1 + 1)) + sz S4; omega)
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
                      show (sz y₁ + (1 + 1)) + sz S4 < sz u₀ + sz S4; omega)
                  · exfalso
                    injection eF' with eF1 eF2
                    injection eF2 with ep' eq'
                    rw [← ep', ← eq'] at hsx'
                    rw [← eq', ← eF1] at hxq'
                    have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                    have hp₀4 : β (fold p₀) 4 = 31 := by rw [eu'2] at hu'31; exact hu'31
                    have hfe₀ : fold e₀ = β 2 (fold p₀) := (fold_wsteps hse₀.weak he₀).2.symm
                    have hstep2 : Steps (S ⬝ S ⬝ um₁ ⬝ (S ⬝ S)) (S ⬝ (S ⬝ S) ⬝ e₀) := by
                      rw [he₀1]; exact .step (.S S um₁ (S ⬝ S)) (.refl _)
                    have hx'2 : β (fold x') 2 = β 2 (β 2 (fold p₀)) := by
                      have ef := (fold_wsteps (hxq'.trans hstep2).weak (.app hx' (.app .S (.app .S .S)))).2.symm
                      exact ef.trans (by show β 2 (fold e₀) = β 2 (β 2 (fold p₀)); rw [hfe₀])
                    have hu31' : β (β (β 0 (fold x')) 0) 2 = 31 := by
                      have ef := (fold_wsteps hsx'.weak hu).2
                      rw [hu31] at ef; exact ef
                    have hx'_cases : fold x' = 7 ∨ fold x' = 8 ∨ fold x' = 17 := by
                      rcases h_f2u (fold x') (fold_lt hx') (fold p₀) (fold_lt hp₀) with
                        ((h1 | h2) | h3) | ((h4 | h5) | h6)
                      · exact absurd hp₀4 h1
                      · exact absurd hx'2 h2
                      · exact absurd hu31' h3
                      · exact .inl h4
                      · exact .inr (.inl h5)
                      · exact .inr (.inr h6)
                    exact fold7_8_17_not_SS_b_SS hx' hx'_cases hxq'
              · rw [he₀2] at ee₀b
                injection ee₀b with _ eS_SS
                cases eS_SS

/-- **Combined unconditional `S (S t w) v` obstruction (33 of 38 blocks of `w`)**:
for every closed pure-`S` `t, v, w` with `fold w ∉ {25, 30, 31, 34, 36}`,
`¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v)`. -/
theorem no_S_St_w_v_33 {t v w : Term} (ht : PureS t) (hv : PureS v) (hw : PureS w)
    (hnot : fold w ≠ 25 ∧ fold w ≠ 30 ∧ fold w ≠ 31 ∧ fold w ≠ 34 ∧ fold w ≠ 36) :
    ¬ Convertible t (S ⬝ (S ⬝ t ⬝ w) ⬝ v) := by
  by_cases h22 : fold w = 22
  · exact no_S_St_w_v_w22 ht hv hw h22
  · exact no_S_St_w_v_32 ht hv hw ⟨h22, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2⟩

/-- **Block 21 `y = 4` eliminated unconditionally**:
every `f = S ⬝ (S ⬝ S) ⬝ x` with `WSteps x (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))` has no pointwise fixed
point in closed pure `S`. -/
theorem no_fp_block21_y4 {x t : Term} (hx : PureS x) (ht : PureS t)
    (hxred : WSteps x (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) :
    ¬ Convertible (S ⬝ (S ⬝ S) ⬝ x ⬝ t) t := by
  intro hc
  have hx12 : fold x = 12 := (fold_wsteps hxred hx).2.symm
  have hf21 : fold (S ⬝ (S ⬝ S) ⬝ x) = 21 := by show β 2 (fold x) = 21; rw [hx12]; rfl
  have ht31 : fold t = 31 := (block21_exact_12 (.app (.app .S (.app .S .S)) hx) ht hf21 hc).1
  let S4 : Term := S ⬝ (S ⬝ (S ⬝ S))
  have hred : WSteps (S ⬝ (S ⬝ S) ⬝ x ⬝ t)
      (S ⬝ (S ⬝ t ⬝ (S4 ⬝ t)) ⬝ (t ⬝ (S ⬝ S ⬝ S4 ⬝ t))) :=
    (WSteps.left t (WSteps.right (S ⬝ (S ⬝ S)) hxred)).trans
      (.step (.S (S ⬝ S) (S ⬝ S ⬝ S4) t)
        (.step (.S S t (S ⬝ S ⬝ S4 ⬝ t))
          (.step (.left (t ⬝ (S ⬝ S ⬝ S4 ⬝ t)) (.right S (.S S S4 t))) (.refl _))))
  have hw22 : fold (S4 ⬝ t) = 22 := by show β 4 (fold t) = 22; rw [ht31]; rfl
  exact no_S_St_w_v_w22 ht
    (.app ht (.app (.app (.app .S .S) (.app .S (.app .S (.app .S .S)))) ht))
    (.app (.app .S (.app .S (.app .S .S))) ht) hw22
    (hc.symm.trans (Convertible.of_wsteps hred))

/-! ## Section 2: Nested Berarducci-Tree `Convertible` Invariance & Exact 8-Leaf `=_β` Atlas -/

/-- General spine-tooth convertibility invariance: if `u =_β v`, then any `spineTooth?` extracted
from `u` and `v` at the same depth `d` are pure and `=_β`-convertible. -/
theorem spineTooth?_conv : ∀ (d fuel₁ fuel₂ : Nat) {u v w₁ w₂ : Term},
    PureS u → PureS v → Convertible u v →
    spineTooth? fuel₁ d u = some w₁ → spineTooth? fuel₂ d v = some w₂ →
    PureS w₁ ∧ PureS w₂ ∧ Convertible w₁ w₂ := by
  intro d
  induction d with
  | zero =>
    intro fuel₁ fuel₂ u v w₁ w₂ hu hv huv h1 h2
    cases hfs1 : firstStable? fuel₁ u with
    | none => simp only [spineTooth?, hfs1, Option.map_none] at h1; cases h1
    | some fw1 =>
      cases hfs2 : firstStable? fuel₂ v with
      | none => simp only [spineTooth?, hfs2, Option.map_none] at h2; cases h2
      | some fw2 =>
        obtain ⟨f1, w1'⟩ := fw1
        obtain ⟨f2, w2'⟩ := fw2
        simp only [spineTooth?, hfs1, Option.map_some] at h1
        simp only [spineTooth?, hfs2, Option.map_some] at h2
        injection h1 with ew1; injection h2 with ew2
        rw [← ew1, ← ew2]
        have hF1 := firstStable?_sound fuel₁ hu hfs1
        have hF2 := firstStable?_sound fuel₂ hv hfs2
        obtain ⟨cw, _⟩ := lemma_T hu hv huv hF1.1 hF1.2.1 hF2.1 hF2.2.1
        exact ⟨(steps_pure hu hF1.1).app_inv.2, (steps_pure hv hF2.1).app_inv.2, cw⟩
  | succ d ih =>
    intro fuel₁ fuel₂ u v w₁ w₂ hu hv huv h1 h2
    cases hfs1 : firstStable? fuel₁ u with
    | none => simp only [spineTooth?, hfs1] at h1; cases h1
    | some fw1 =>
      cases hfs2 : firstStable? fuel₂ v with
      | none => simp only [spineTooth?, hfs2] at h2; cases h2
      | some fw2 =>
        obtain ⟨f1, _⟩ := fw1
        obtain ⟨f2, _⟩ := fw2
        simp only [spineTooth?, hfs1] at h1
        simp only [spineTooth?, hfs2] at h2
        have hF1 := firstStable?_sound fuel₁ hu hfs1
        have hF2 := firstStable?_sound fuel₂ hv hfs2
        obtain ⟨_, cf⟩ := lemma_T hu hv huv hF1.1 hF1.2.1 hF2.1 hF2.2.1
        exact ih fuel₁ fuel₂ (steps_pure hu hF1.1).app_inv.1 (steps_pure hv hF2.1).app_inv.1 cf h1 h2

/-- General nested binary Berarducci-tree tooth convertibility invariance. -/
theorem treeTooth?_conv : ∀ (path : List Nat) (fuel₁ fuel₂ : Nat) {u v w₁ w₂ : Term},
    PureS u → PureS v → Convertible u v →
    treeTooth? fuel₁ path u = some w₁ → treeTooth? fuel₂ path v = some w₂ →
    PureS w₁ ∧ PureS w₂ ∧ Convertible w₁ w₂ := by
  intro path
  induction path with
  | nil =>
    intro fuel₁ fuel₂ u v w₁ w₂ hu hv huv h1 h2
    simp only [treeTooth?] at h1 h2
    injection h1 with ew1; injection h2 with ew2
    rw [← ew1, ← ew2]
    exact ⟨hu, hv, huv⟩
  | cons d rest ih =>
    intro fuel₁ fuel₂ u v w₁ w₂ hu hv huv h1 h2
    cases hst1 : spineTooth? fuel₁ d u with
    | none => simp only [treeTooth?, hst1] at h1; cases h1
    | some a1 =>
      cases hst2 : spineTooth? fuel₂ d v with
      | none => simp only [treeTooth?, hst2] at h2; cases h2
      | some a2 =>
        simp only [treeTooth?, hst1] at h1
        simp only [treeTooth?, hst2] at h2
        obtain ⟨ha1, ha2, ca⟩ := spineTooth?_conv d fuel₁ fuel₂ hu hv huv hst1 hst2
        exact ih fuel₁ fuel₂ ha1 ha2 ca h1 h2

/-- **General Nested Berarducci-Tree Tooth-Fold Invariance (`treeToothFold?_conv`)**:
if `Convertible u v` for closed pure-`S` `u, v`, then `treeToothFold?` agrees at every finite
binary tree path `path : List Nat` where both terminate. -/
theorem treeToothFold?_conv {u v : Term} (hu : PureS u) (hv : PureS v) (huv : Convertible u v)
    {fuel₁ fuel₂ k₁ k₂ : Nat} {path : List Nat}
    (h1 : treeToothFold? fuel₁ path u = some k₁) (h2 : treeToothFold? fuel₂ path v = some k₂) :
    k₁ = k₂ := by
  cases htt1 : treeTooth? fuel₁ path u with
  | none => simp only [treeToothFold?, htt1, Option.map_none] at h1; cases h1
  | some w1 =>
    cases htt2 : treeTooth? fuel₂ path v with
    | none => simp only [treeToothFold?, htt2, Option.map_none] at h2; cases h2
    | some w2 =>
      simp only [treeToothFold?, htt1, Option.map_some] at h1
      simp only [treeToothFold?, htt2, Option.map_some] at h2
      injection h1 with ek1; injection h2 with ek2
      obtain ⟨hw1, hw2, cw⟩ := treeTooth?_conv path fuel₁ fuel₂ hu hv huv htt1 htt2
      rw [← ek1, ← ek2]
      exact fold_conv hw1 hw2 cw

theorem not_conv_of_treeToothFold?_ne {u v : Term} (hu : PureS u) (hv : PureS v)
    {fuel₁ fuel₂ k₁ k₂ : Nat} {path : List Nat}
    (h1 : treeToothFold? fuel₁ path u = some k₁) (h2 : treeToothFold? fuel₂ path v = some k₂)
    (hne : k₁ ≠ k₂) : ¬ Convertible u v :=
  fun huv => hne (treeToothFold?_conv hu hv huv h1 h2)

/-- The 8 minimal 8-leaf `fold = 36` orbit representatives. -/
def bot8Reps : List Term :=
  [bot8_0, bot8_1, bot8_2, bot8_4, bot8_5, bot8_7, bot8_9, bot8_12]

/-- Boolean check that two terms are separated by `toothFold? 30 d` for some `d < 5`. -/
def sepByTooth5B (u v : Term) : Bool :=
  (List.range 5).any fun d =>
    match toothFold? 30 d u, toothFold? 30 d v with
    | some k1, some k2 => k1 != k2
    | _, _ => false

theorem not_conv_of_sepByTooth5B {u v : Term} (hu : PureS u) (hv : PureS v)
    (h : sepByTooth5B u v = true) : ¬ Convertible u v := by
  simp only [sepByTooth5B, List.any_eq_true, List.mem_range] at h
  obtain ⟨d, _, hm⟩ := h
  cases h1 : toothFold? 30 d u with
  | none => rw [h1] at hm; cases hm
  | some k1 =>
    cases h2 : toothFold? 30 d v with
    | none => rw [h1, h2] at hm; cases hm
    | some k2 =>
      rw [h1, h2] at hm
      simp only [bne_iff_ne, ne_eq] at hm
      exact not_conv_of_toothFold?_ne hu hv h1 h2 hm

/-- Kernel-checked certificate that ALL 28 distinct pairs of `bot8Reps` are separated by
`toothFold? 30 d` (`d < 5`). -/
def bot8SepCertB : Bool :=
  (List.range 8).all fun i =>
    (List.range 8).all fun j =>
      (i == j) || sepByTooth5B (bot8Reps.getD i S) (bot8Reps.getD j S)

theorem bot8SepCertB_eq : bot8SepCertB = true := by decide +kernel

theorem bot8Reps_pure : ∀ i, i < 8 → PureS (bot8Reps.getD i S) := by
  intro i hi
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    repeat (first | exact .S | apply PureS.app)

/-- **Complete Pairwise Non-Convertibility of All 8 Minimal 8-Leaf Orbit Classes (28/28 Pairs)**:
for all `i ≠ j < 8`, `¬ Convertible (bot8Reps.getD i S) (bot8Reps.getD j S)`. -/
theorem bot8_reps_pairwise_not_conv {i j : Nat} (hi : i < 8) (hj : j < 8) (hne : i ≠ j) :
    ¬ Convertible (bot8Reps.getD i S) (bot8Reps.getD j S) := by
  have h := bot8SepCertB_eq
  simp only [bot8SepCertB, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  have hsep := (h i hi j hj).resolve_left hne
  exact not_conv_of_sepByTooth5B (bot8Reps_pure i hi) (bot8Reps_pure j hj) hsep

/-- **Exact `=_β`-Convertibility Classification of All 15 Minimal 8-Leaf `fold = 36` Terms**:
every closed pure-`S` `fold = 36` term of size `8` is `=_β`-convertible to a **unique**
representative `bot8Reps.getD i S` (`i < 8`), so the 15 minimal 8-leaf `fold = 36` terms
partition into **exact 8 `=_β`-equivalence classes** coinciding with their 8 head-reduction orbits. -/
theorem bot8_exact_conv_partition {t : Term} (ht : PureS t) (h8 : leaves t = 8) (h36 : fold t = 36) :
    ∃ i, i < 8 ∧ Convertible t (bot8Reps.getD i S) ∧
      ∀ j, j < 8 → Convertible t (bot8Reps.getD j S) → j = i := by
  have hmem := mem_bot8Terms ht h8 h36
  obtain ⟨m3, m6, m8, m10, m11, m13, m14⟩ := bot8_orbit_merges
  have conv_of_orb : ∀ {a b : Term} {k : Nat}, PureS a → orb k a = b → Convertible a b := by
    intro a b k ha hk
    rw [← hk]
    exact Convertible.of_wsteps (orb_to_steps ha k).weak
  have hex : ∃ i, i < 8 ∧ Convertible t (bot8Reps.getD i S) := by
    simp only [bot8Terms, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
    · exact ⟨0, by decide, .refl _⟩
    · exact ⟨1, by decide, .refl _⟩
    · exact ⟨2, by decide, .refl _⟩
    · exact ⟨0, by decide, conv_of_orb ht m3⟩
    · exact ⟨3, by decide, .refl _⟩
    · exact ⟨4, by decide, .refl _⟩
    · exact ⟨3, by decide, conv_of_orb ht m6⟩
    · exact ⟨5, by decide, .refl _⟩
    · exact ⟨2, by decide, conv_of_orb ht m8⟩
    · exact ⟨6, by decide, .refl _⟩
    · exact ⟨4, by decide, conv_of_orb ht m10⟩
    · exact ⟨3, by decide, conv_of_orb ht m11⟩
    · exact ⟨7, by decide, .refl _⟩
    · exact ⟨6, by decide, conv_of_orb ht m13⟩
    · exact ⟨7, by decide, conv_of_orb ht m14⟩
  obtain ⟨i, hi, hci⟩ := hex
  refine ⟨i, hi, hci, fun j hj hcj => ?_⟩
  by_cases hij : j = i
  · exact hij
  · exact absurd (hcj.symm.trans hci) (bot8_reps_pairwise_not_conv hj hi hij)

/-! ## Section 3: Exhaustive Size-`≤ 10` Diagonal Separation (`diag_fp_not_conv_of_sz_le_10`) -/

/-- The 18 nested Berarducci-tree paths (including depth-3 `[0, 1, 1]` and `[1, 1, 1]`) separating
all 741 size-10 `fold = 36` closed pure-`S` terms from any diagonal fixed point `p ⬝ p =_β p`. -/
def diagPaths10 : List (List Nat) :=
  [[0], [1], [2], [3], [4], [5], [6], [7],
   [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [2, 1], [2, 3],
   [0, 1, 1], [1, 1, 1]]

/-- Finite kernel-checked certificate over all 4,862 size-10 closed pure-`S` terms (all 741
`fold = 36` terms have a non-36 nested Berarducci-tree tooth along `diagPaths10` within fuel `25`). -/
def sz10DiagCertB : Bool :=
  (termsOfSize 10).all fun t => (fold t != 36) || hasNon36TreeToothB 25 diagPaths10 t

theorem sz10DiagCertB_eq : sz10DiagCertB = true := by decide +kernel

/-- **Exhaustive Size-`≤ 10` Diagonal Separation (`diag_fp_not_conv_of_sz_le_10`)**:
no closed pure-`S` diagonal fixed point `p ⬝ p =_β p` is convertible to ANY closed pure-`S` term
`v` of size `≤ 10` (ruling out all 6,918 closed pure-`S` terms of size `≤ 10`: 2,056 of size `≤ 9`
plus all 4,862 of size `10`, including all 741 size-10 `fold = 36` terms). -/
theorem diag_fp_not_conv_of_sz_le_10 {p v : Term} (hp : PureS p) (hv : PureS v)
    (hc : Convertible (p ⬝ p) p) (hsz : sz v ≤ 10) : ¬ Convertible p v := by
  rcases Nat.lt_or_eq_of_le hsz with hlt | h10
  · exact diag_fp_not_conv_of_sz_le_9 hp hv hc (by omega)
  · intro hpv
    have hv36 : fold v = 36 :=
      (fold_conv hv hp hpv.symm).trans (diag_fp_forces_bot_and_self_tooth hp hp hc (.refl p)).1
    have hcert := sz10DiagCertB_eq
    simp only [sz10DiagCertB, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hcert
    have hmem := mem_termsOfSize 10 v hv h10
    have hok := (hcert v hmem).resolve_left (fun hn => hn hv36)
    exact diag_fp_not_conv_of_hasNon36TreeToothB hp hv hc hok hpv

end ClassicOpen2
