import Ski.A6Walls
import Ski.SDynamics
import Ski.FireSubgrammar
open Term

/-!
# Classic Open Questions of Pure `S`: A6 Block 29 Collapse & Non-Normalizing Word Problem (`fold = 36`)

This module advances two classic Waldmann / Statman open questions of pure `S`:

1. **Open Question A6 (`f ⬝ t ≠_β t`) — Sharp Collapse of Block 29 (`block29_exact_12`)**:
   * `lemma_S_SSS_forms`: exact 3-form syntactic classification of `Steps a (S ⬝ (S ⬝ S ⬝ S) ⬝ u')`
     refining `A6Walls.lemma_S_SSS_sz`.
   * `no_S_S_SSS_t_v`: for all closed pure-`S` `t, v` (normalizing or not, hnf-less or not),
     `¬ Convertible t (S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ t) ⬝ v)`, eliminating `(2, 5) = S (S S) (S (S S S))`
     from Block 29 unconditionally.
   * `no_S_S_SSSS_t_v`: for all closed pure-`S` `t, v`,
     `¬ Convertible t (S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ t) ⬝ v)`, eliminating `(2, 10)` with `fold x = 6`
     from Block 29 unconditionally.
   * `block29_exact_12`: any A6 fixed point `f ⬝ t =_β t` with `fold f = 29` must have `fold t = 31`
     and `f = S ⬝ (S ⬝ S) ⬝ (S ⬝ x)` with `fold x = 12`.

2. **Non-Normalizing Word Problem (`=_β` & `InfNF` Separation on `fold = 36`)**:
   * `infNF_cut_conv`: depth-`d` Berarducci-tree (`InfNF.NF d`) invariance under `Convertible` for
     ALL closed pure-`S` terms (including `fold = 36`).
   * `firstStable?` / `firstStable?_sound` and `toothFold?` / `toothFold?_conv` /
     `not_conv_of_toothFold?_ne`: a general, computable, kernel-verified non-convertibility
     criterion on `fold = 36` via `FirstStable` tooth-fold sequences.
   * `canonical_fold36_pairwise_not_conv`: proves pairwise non-convertibility across all **15 pairs**
     of the 6 canonical `fold = 36` dynamical witnesses `{w12, t13, w10, w9, W8, XT}`.
   * `block16_tooth2_fold` & `block24_tooth2_fold`: sharp `FirstStable` tooth-2 fold obstructions
     for A6 Wall 3 (`fold f = 16` forces 2nd tooth fold `27`; `fold f = 24` forces 2nd tooth fold `12`).
-/

namespace ClassicOpen
open HnfS HeadRec Conv Ncfp PointwiseFixedPoint A6Frontier A6Close A6Walls
open InfNF (NF nf_wsteps nf_wsteps_back nf_unique)
open BExp (shape1 shape3 shape6 shape12)
open FireDecidable (step?_of_step step_of_step?_some)

/-! ## Section 1: A6 Block 29 Collapse (`no_S_S_SSS_t_v`, `no_S_S_SSSS_t_v`, `block29_exact_12`) -/

/-- Exact 3-form classification of `Steps a (S ⬝ (S ⬝ S ⬝ S) ⬝ u')`. -/
theorem lemma_S_SSS_forms {a u' : Term} (ha : PureS a) (hs : Steps a (S ⬝ (S ⬝ S ⬝ S) ⬝ u')) :
    (a = S ⬝ (S ⬝ S ⬝ S) ⬝ u') ∨
    (∃ um y₀, PureS um ∧ PureS y₀ ∧ a = um ⬝ (S ⬝ S ⬝ S) ∧ Steps um (S ⬝ S ⬝ y₀) ∧
      u' = y₀ ⬝ (S ⬝ S ⬝ S) ∧ sz um = sz y₀ + 2) ∨
    (∃ x₀ y₀, PureS x₀ ∧ PureS y₀ ∧ a = S ⬝ x₀ ⬝ (S ⬝ S) ⬝ S ∧ x₀ ≠ S ∧
      Steps (x₀ ⬝ S) (S ⬝ S ⬝ y₀) ∧ u' = y₀ ⬝ (S ⬝ S ⬝ S) ∧ sz x₀ = sz y₀ + 1) := by
  rcases Decidable.em (a = S ⬝ (S ⬝ S ⬝ S) ⬝ u') with e | ne
  · exact .inl e
  · obtain ⟨y₀, eu', _, hTD⟩ := lemma_TD ha (plus_of_steps_ne hs ne)
    rcases hTD with ⟨um, ea, hss⟩ | ⟨x₀, p, q, hsx, hnx, epq, hxq⟩
    · have hum : PureS um := by rw [ea] at ha; exact ha.app_inv.1
      have hy₀ : PureS y₀ := (steps_pure hum hss).app_inv.2
      exact .inr (.inl ⟨um, y₀, hum, hy₀, ea, hss, eu', lemma_SS_sz hum hss⟩)
    · injection epq with ep eq
      rw [← ep, ← eq] at hsx
      rw [← eq] at hxq
      have ea : a = S ⬝ x₀ ⬝ (S ⬝ S) ⬝ S := by
        rcases Decidable.em (a = S ⬝ x₀ ⬝ (S ⬝ S) ⬝ S) with rfl | hne2
        · rfl
        · exfalso
          obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx hne2
          obtain ⟨e₀, l₀, ee₀⟩ := step_app s0
          rcases last_root hsx ee₀ ha with ⟨u₀, eF, hsu₀⟩ | ⟨_, _, _, _, _, eS, _⟩
          · injection eF with eF1 eF2
            rw [← eF1] at hsu₀
            rw [← eF2] at ee₀
            have he₀ : PureS e₀ := by rw [ee₀] at ha; exact ha.app_inv.1
            rcases Decidable.em (e₀ = S ⬝ x₀ ⬝ (S ⬝ S)) with e0 | ne0
            · exact hne2 (by rw [ee₀, e0])
            · obtain ⟨_, eSS', _, _⟩ := lemma_TD he₀ (plus_of_steps_ne hsu₀ ne0)
              injection eSS' with _ ex₀S
              exact hnx ex₀S.symm
          · injection eS with _ eS'
            cases eS'
      have hx₀ : PureS x₀ := by rw [ea] at ha; exact ha.app_inv.1.app_inv.1.app_inv.2
      have hy₀ : PureS y₀ := (steps_pure (.app hx₀ .S) hxq).app_inv.2
      have hsz : sz (x₀ ⬝ S) = sz y₀ + 2 := lemma_SS_sz (.app hx₀ .S) hxq
      have hsz' : sz x₀ = sz y₀ + 1 := by
        have : sz (x₀ ⬝ S) = sz x₀ + 1 := rfl; omega
      exact .inr (.inr ⟨x₀, y₀, hx₀, hy₀, ea, hnx, hxq, eu', hsz'⟩)

/-- Finite certificates for `no_S_S_SSS_t_v` and `no_S_S_SSSS_t_v`. -/
def blk29CertB : Bool :=
  (r38.all fun b => r38.all fun v => (β (β 0 (β 5 b)) v != b) || (b == 31)) &&
  (r38.all fun x => r38.all fun b' =>
    (β (β (β 0 x) 0) 3 != 31) || (β x 3 != β 4 b') || (x == 4)) &&
  (r38.all fun y₀ => (β y₀ 3 != 31) || (β 1 y₀ == 12)) &&
  (r38.all fun b => r38.all fun v => (β (β 0 (β 10 b)) v != b) || (b == 31)) &&
  (r38.all fun x => r38.all fun b' =>
    (β (β (β 0 x) 0) 6 != 31) || (β x 6 != β 4 b') || (x == 4)) &&
  (r38.all fun y₀ => (β y₀ 6 != 31) || (β 1 y₀ == 12)) &&
  (r38.all fun x => (β x 1 != β 2 12) || (x == 6))

theorem blk29CertB_eq : blk29CertB = true := by decide +kernel

/-- Helper: `S ⬝ (S ⬝ c) ⬝ d` cannot be convertible to `S ⬝ (S ⬝ c ⬝ t) ⬝ v` when
`fold (S ⬝ c) ≠ fold (S ⬝ c ⬝ t)`. -/
theorem not_conv_hnf2_first_fold {c d t v : Term} (hc : PureS c) (hd : PureS d)
    (ht : PureS t) (hv : PureS v)
    (hne : fold (S ⬝ c) ≠ fold (S ⬝ c ⬝ t)) :
    ¬ Convertible (S ⬝ (S ⬝ c) ⬝ d) (S ⬝ (S ⬝ c ⬝ t) ⬝ v) := by
  intro hconv
  obtain ⟨a, _, hs, hca, _⟩ :=
    hnf2_conv (.app (.app .S (.app .S hc)) hd) (.app (.app .S hc) ht) hv hconv
  have eq := InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ c, d, rfl⟩)) hs
  injection eq with eq1 _
  injection eq1 with _ ea
  rw [ea] at hca
  exact hne (fold_conv (.app .S hc) (.app (.app .S hc) ht) hca)

/-- **Unconditional `S (S (S S S) t) v` obstruction**: for all closed pure-`S` `t, v`
(normalizing or not, hnf-less or not), `¬ Convertible t (S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ t) ⬝ v)`. -/
theorem no_S_S_SSS_t_v {t v : Term} (ht : PureS t) (hv : PureS v) :
    ¬ Convertible t (S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ t) ⬝ v) := by
  intro hfp
  let c : Term := S ⬝ S ⬝ S
  have hc_pure : PureS c := .app (.app .S .S) .S
  have hcert := blk29CertB_eq
  simp only [blk29CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hcert
  have ht31 : fold t = 31 := by
    have ef : fold t = β (β 0 (β 5 (fold t))) (fold v) :=
      fold_conv ht (.app (.app .S (.app (.app .S hc_pure) ht)) hv) hfp
    exact (hcert.1.1.1.1.1.1 (fold t) (fold_lt ht) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn ef.symm)
  have hcert16 := sSSStvB_eq
  simp only [sSSStvB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hcert16
  suffices aux : ∀ (n : Nat) (u : Term), sz u ≤ n → PureS u → Convertible u t → False from
    aux (sz t) t (Nat.le_refl _) ht (.refl t)
  intro n
  induction n with
  | zero =>
    intro u hsz _ _; have := sz_pos u; exfalso; omega
  | succ n ih =>
    intro u hsz hu hcu
    have hlt_ih : ∀ {w : Term}, PureS w → Convertible w t → sz w < sz u → False :=
      fun {w} hw hcw hlt => ih w (by omega) hw hcw
    have hu31 : fold u = 31 := (fold_conv hu ht hcu).trans ht31
    have h2 : Convertible u (S ⬝ (S ⬝ c ⬝ t) ⬝ v) := hcu.trans hfp
    obtain ⟨a, b, hs, hca, _⟩ := hnf2_conv hu (.app (.app .S hc_pure) ht) hv h2
    have ha := (steps_pure hu hs).app_inv.1.app_inv.2
    obtain ⟨c', u', hsa, hcc', hcu'⟩ := hnf2_conv ha hc_pure ht hca
    have hpa := steps_pure ha hsa
    have hc' := hpa.app_inv.1.app_inv.2
    have hu' := hpa.app_inv.2
    have ec' : c' = c := shape3 hc' (fold_conv hc' hc_pure hcc')
    rw [ec'] at hsa
    have hsz_a : sz u' + 2 ≤ sz a := lemma_S_SSS_sz ha hsa
    have hu'31 : fold u' = 31 := (fold_conv hu' ht hcu').trans ht31
    have hu'neS : u' ≠ S := by
      intro e; rw [e] at hu'31; exact absurd hu'31 (by decide)
    -- Literal case: `u = S ⬝ a ⬝ b`.
    rcases Decidable.em (u = S ⬝ a ⬝ b) with eu | neu
    · exact hlt_ih hu' hcu' (by rw [eu]; have : sz (S ⬝ a ⬝ b) = (1 + sz a) + sz b := rfl; have := sz_pos b; omega)
    · obtain ⟨y, _, _, hTD⟩ := lemma_TD hu (plus_of_steps_ne hs neu)
      rcases hTD with ⟨um, eum, _⟩ | ⟨x, p, q, hsx, hnx, epq, hxq⟩
      · exact hlt_ih hu' hcu' (by rw [eum]; have : sz (um ⬝ a) = sz um + sz a := rfl; have := sz_pos um; omega)
      · rcases lemma_S_SSS_forms ha hsa with ea0 | ⟨um, y₀, hum, hy₀, ea1, hsum, eu'1, hsz_um⟩ |
            ⟨x₀, y₀, hx₀, hy₀, ea2, _, _, eu'2, hsz_x₀⟩
        · -- Form 0: `a = S ⬝ c ⬝ u'`, `p = S ⬝ c`, `q = u'`, `x = S ⬝ S`.
          rw [ea0] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rw [← eq] at hxq
          have hx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
          have hy := (steps_pure (.app hx hu') hxq).app_inv.2
          have ex : x = S ⬝ S := xq_SS_is_1 hx hu' hy hnx hu'neS hxq
          rw [ex] at hsx
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ (S ⬝ c) ⬝ u') with eu2 | neu2
          · exact hlt_ih hu' hcu' (by rw [eu2]; exact sz_arg_lt _ u')
          · obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
            rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', eF, eu'b⟩ | ⟨b', _, eSc⟩
            · rw [eF] at hsF
              rcases Decidable.em (u = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' ⬝ (S ⬝ c)) with euF | neuF
              · exact hlt_ih hu' hcu' (by
                  rw [eu'b, euF]
                  show sz b' + sz (S ⬝ c) < (1 + (1 + (1 + 1)) + sz b') + sz (S ⬝ c)
                  omega)
              · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsF neuF
                obtain ⟨e₀, l₀, eu₀l⟩ := step_app s0
                rcases last_root hsF eu₀l hu with ⟨u₀, eF', hsu₀⟩ | ⟨x', p', q', _, hsx', eF', hxq'⟩
                · -- Branch 1 of `last_root`: `u = e₀ ⬝ (S ⬝ c)` and `Steps e₀ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ b')`.
                  injection eF' with eF1 eF2
                  rw [← eF1] at hsu₀
                  rw [← eF2] at eu₀l
                  have hu₀ : PureS e₀ := by rw [eu₀l] at hu; exact hu.app_inv.1
                  rcases Decidable.em (e₀ = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b') with e0 | ne0
                  · exact hlt_ih hu' hcu' (by
                      rw [eu'b, eu₀l, e0]
                      show sz b' + sz (S ⬝ c) < (1 + (1 + (1 + 1)) + sz b') + sz (S ⬝ c)
                      omega)
                  · obtain ⟨y', eb', _, hTD2⟩ := lemma_TD hu₀ (plus_of_steps_ne hsu₀ ne0)
                    rcases hTD2 with ⟨um', eum', hss⟩ | ⟨x'', p'', q'', hsx'', hnx'', epq'', hxq''⟩
                    · have hum' : PureS um' := by rw [eum'] at hu₀; exact hu₀.app_inv.1
                      have hsz_um' := lemma_SS_sz hum' hss
                      exact hlt_ih hu' hcu' (by
                        rw [eu'b, eb', eu₀l, eum']
                        show (sz y' + (1 + (1 + 1))) + sz (S ⬝ c) <
                          (sz um' + (1 + (1 + 1))) + sz (S ⬝ c)
                        omega)
                    · injection epq'' with ep'' eq''
                      rw [← ep'', ← eq''] at hsx''
                      rw [← eq''] at hxq''
                      have hx'' := (steps_pure hu₀ hsx'').app_inv.1.app_inv.1.app_inv.2
                      have hq'' : PureS (S ⬝ S) := .app .S .S
                      have hy' := (steps_pure (.app hx'' hq'') hxq'').app_inv.2
                      have ex'' : x'' = S ⬝ S :=
                        xq_SS_is_1 hx'' hq'' hy' hnx'' (by intro h; cases h) hxq''
                      rw [ex''] at hxq''
                      have ey' : S ⬝ S ⬝ y' = S ⬝ S ⬝ (S ⬝ S) :=
                        InfNF.steps_from_hnf (.inr (.inr ⟨S, S ⬝ S, rfl⟩)) hxq''
                      injection ey' with _ ey''
                      rw [ey''] at eb'
                      have hstep_u' : Convertible (S ⬝ (S ⬝ c) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ c))) u' := by
                        rw [eu'b, eb']
                        exact (Convertible.of_wsteps
                          (WSteps.single (.S S (S ⬝ (S ⬝ S)) (S ⬝ c)))).symm
                      exact not_conv_hnf2_first_fold hc_pure
                        (.app (.app .S (.app .S .S)) (.app .S hc_pure)) ht hv
                        (by show (5 : Nat) ≠ β 5 (fold t); rw [ht31]; decide)
                        (hstep_u'.trans (hcu'.trans hfp))
                · -- Branch 2 of `last_root`: `S ⬝ c = p' ⬝ q'`, so `p' = S`, `q' = c`, `fold x' = 4`.
                  injection eF' with eF1 eF2
                  injection eF2 with ep' eq'
                  rw [← ep', ← eq'] at hsx'
                  rw [← eq', ← eF1] at hxq'
                  have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                  have hb' := (steps_pure (.app hx' hc_pure) hxq').app_inv.2
                  have h31x : β (β (β 0 (fold x')) 0) 3 = 31 := by
                    have ef := (fold_wsteps hsx'.weak hu).2
                    rw [hu31] at ef; exact ef
                  have h4b : β (fold x') 3 = β 4 (fold b') :=
                    (fold_wsteps hxq'.weak (.app hx' hc_pure)).2.symm
                  have hx4 : fold x' = 4 := by
                    rcases hcert.1.1.1.1.1.2 (fold x') (fold_lt hx') (fold b') (fold_lt hb') with
                      (h1 | h2) | h3
                    · exact absurd h31x h1
                    · exact absurd h4b h2
                    · exact h3
                  rw [shape4 hx' hx4] at hxq'
                  have eb : S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' = S ⬝ (S ⬝ (S ⬝ S)) ⬝ c :=
                    InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ (S ⬝ S), c, rfl⟩)) hxq'
                  injection eb with _ eb'
                  have hstep_u' : Convertible (S ⬝ (S ⬝ c) ⬝ (S ⬝ (S ⬝ c))) u' := by
                    rw [eu'b, eb']
                    exact (Convertible.of_wsteps (WSteps.single (.S S S (S ⬝ c)))).symm
                  exact not_conv_hnf2_first_fold hc_pure (.app .S (.app .S hc_pure)) ht hv
                    (by show (5 : Nat) ≠ β 5 (fold t); rw [ht31]; decide)
                    (hstep_u'.trans (hcu'.trans hfp))
            · injection eSc with _ eSSS
              injection eSSS with eSS _
              cases eSS
        · -- Form 1: `a = um ⬝ c`, `p = um`, `q = c`, `x = S ⬝ S`, `fold um = 12`.
          rw [ea1] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rw [← eq] at hxq
          have hx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
          have hy := (steps_pure (.app hx hc_pure) hxq).app_inv.2
          have ex : x = S ⬝ S :=
            xq_SS_is_1 hx hc_pure hy hnx (by change S ⬝ S ⬝ S ≠ S; intro h; cases h) hxq
          rw [ex] at hsx
          have hum12 : fold um = 12 := by
            have hy₀31 : β (fold y₀) 3 = 31 := by rw [eu'1] at hu'31; exact hu'31
            have h12 : β 1 (fold y₀) = 12 :=
              (hcert.1.1.1.1.2 (fold y₀) (fold_lt hy₀)).resolve_left (fun hn => hn hy₀31)
            exact (fold_wsteps hsum.weak hum).2.symm.trans h12
          have hsz_u' : sz u' + 2 = sz um + sz c := by
            rw [eu'1]; show (sz y₀ + sz c) + 2 = sz um + sz c; omega
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ um ⬝ c) with eu2 | neu2
          · exact hlt_ih hu' hcu' (by rw [eu2]; show sz u' < ((1 + (1 + 1)) + sz um) + sz c; omega)
          · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx neu2
            obtain ⟨e₀, l₀, eu₀l⟩ := step_app s0
            rcases last_root hsx eu₀l hu with ⟨u₀, eF', hsu₀⟩ | ⟨x', p', q', _, hsx', eF', hxq'⟩
            · injection eF' with eF1 eF2
              rw [← eF1] at hsu₀
              rw [← eF2] at eu₀l
              have he₀ : PureS e₀ := by rw [eu₀l] at hu; exact hu.app_inv.1
              have hsz_e₀ : sz um + 2 ≤ sz e₀ := lemma_S_SS_sz he₀ hsu₀
              exact hlt_ih hu' hcu' (by rw [eu₀l]; show sz u' < sz e₀ + sz c; omega)
            · injection eF' with eF1 eF2
              injection eF2 with ep' eq'
              rw [← ep', ← eq'] at hsx'
              rw [← eq', ← eF1] at hxq'
              have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
              have hx'0 : β (fold x') 0 = β 2 12 := by
                have ef := (fold_wsteps hxq'.weak (.app hx' .S)).2.symm
                show β (fold x') 0 = β 2 12; rw [← hum12]; exact ef
              have hx'16 : fold x' = 16 :=
                (hcert16.2 (fold x') (fold_lt hx')).resolve_left (fun hn => hn hx'0)
              rw [shape16 hx' hx'16] at hxq'
              have h3 : Steps (S ⬝ (S ⬝ S ⬝ S) ⬝ S ⬝ S)
                  (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S))) :=
                .step (.S (S ⬝ S ⬝ S) S S)
                  (.step (.left (S ⬝ S) (.S S S S))
                    (.step (.S S (S ⬝ S) (S ⬝ S)) (.refl _)))
              have eum : S ⬝ (S ⬝ S) ⬝ um = S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S)) := by
                rcases InfNF.steps_cmp hxq' h3 with h | h
                · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h).symm
                · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h
              injection eum with _ eum'
              rw [eum'] at hum12
              exact absurd hum12 (by decide)
        · -- Form 2: `a = S ⬝ x₀ ⬝ (S ⬝ S) ⬝ S`, `p = S ⬝ x₀ ⬝ (S ⬝ S)`, `q = S`, `sz p = sz u' + 1`.
          rw [ea2] at epq
          injection epq with ep eq
          rw [← eq] at hsx
          have hsz_p : sz p = sz u' + 1 := by
            rw [← ep, eu'2]; show (1 + sz x₀) + (1 + 1) = (sz y₀ + ((1 + 1) + 1)) + 1; omega
          rcases Decidable.em (u = S ⬝ x ⬝ p ⬝ S) with eu2 | neu2
          · exact hlt_ih hu' hcu' (by rw [eu2]; have := sz_pos x; show sz u' < ((1 + sz x) + sz p) + 1; omega)
          · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx neu2
            obtain ⟨e₀, l₀, eu₀l⟩ := step_app s0
            rcases last_root hsx eu₀l hu with ⟨u₀, eF', hsu₀⟩ | ⟨_, _, _, _, _, eS', _⟩
            · injection eF' with eF1 eF2
              rw [← eF1] at hsu₀
              rw [← eF2] at eu₀l
              have he₀ : PureS e₀ := by rw [eu₀l] at hu; exact hu.app_inv.1
              rcases Decidable.em (e₀ = S ⬝ x ⬝ p) with e0 | ne0
              · exact hlt_ih hu' hcu' (by rw [eu₀l, e0]; have := sz_pos x; show sz u' < ((1 + sz x) + sz p) + 1; omega)
              · obtain ⟨y', ep', _, hTD2⟩ := lemma_TD he₀ (plus_of_steps_ne hsu₀ ne0)
                rcases hTD2 with ⟨um', eum', hss⟩ | ⟨x', p', q', hsx', _, epq', hxq'⟩
                · have hum' : PureS um' := by rw [eum'] at he₀; exact he₀.app_inv.1
                  have hsz_um' := lemma_SS_sz hum' hss
                  exact hlt_ih hu' hcu' (by
                    rw [eu₀l, eum']
                    have h1 : sz p = sz y' + sz x := by rw [ep']; rfl
                    show sz u' < (sz um' + sz x) + 1; omega)
                · have epx : S ⬝ x₀ ⬝ (S ⬝ S) = y' ⬝ x := ep.trans ep'
                  injection epx with ey' exSS
                  rw [← exSS] at epq'
                  injection epq' with ep'S eq'S
                  rw [← ep'S, ← eq'S] at hsx'
                  rw [← eq'S, ← ey'] at hxq'
                  have ee₀ : e₀ = S ⬝ x' ⬝ S ⬝ S := steps_S_x_S_S_eq he₀ hsx'
                  have hx' : PureS x' := by rw [ee₀] at he₀; exact he₀.app_inv.1.app_inv.1.app_inv.2
                  have hsz_x' : sz (x' ⬝ S) = sz (S ⬝ x₀) + 2 := lemma_SS_sz (.app hx' .S) hxq'
                  exact hlt_ih hu' hcu' (by
                    rw [eu₀l, ee₀, eu'2]
                    have : sz (x' ⬝ S) = sz x' + 1 := rfl
                    have : sz (S ⬝ x₀) = 1 + sz x₀ := rfl
                    show sz y₀ + ((1 + 1) + 1) < (((1 + sz x') + 1) + 1) + 1
                    omega)
            · injection eS' with _ eS''
              cases eS''

/-- **Unconditional `S (S (S S (S S)) t) v` obstruction**: for all closed pure-`S` `t, v`
(normalizing or not, hnf-less or not), `¬ Convertible t (S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ t) ⬝ v)`. -/
theorem no_S_S_SSSS_t_v {t v : Term} (ht : PureS t) (hv : PureS v) :
    ¬ Convertible t (S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ t) ⬝ v) := by
  intro hfp
  let c : Term := S ⬝ S ⬝ (S ⬝ S)
  have hc_pure : PureS c := .app (.app .S .S) (.app .S .S)
  have hcert := blk29CertB_eq
  simp only [blk29CertB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hcert
  have ht31 : fold t = 31 := by
    have ef : fold t = β (β 0 (β 10 (fold t))) (fold v) :=
      fold_conv ht (.app (.app .S (.app (.app .S hc_pure) ht)) hv) hfp
    exact (hcert.1.1.1.2 (fold t) (fold_lt ht) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn ef.symm)
  suffices aux : ∀ (n : Nat) (u : Term), sz u ≤ n → PureS u → Convertible u t → False from
    aux (sz t) t (Nat.le_refl _) ht (.refl t)
  intro n
  induction n with
  | zero =>
    intro u hsz _ _; have := sz_pos u; exfalso; omega
  | succ n ih =>
    intro u hsz hu hcu
    have hlt_ih : ∀ {w : Term}, PureS w → Convertible w t → sz w < sz u → False :=
      fun {w} hw hcw hlt => ih w (by omega) hw hcw
    have hu31 : fold u = 31 := (fold_conv hu ht hcu).trans ht31
    have h2 : Convertible u (S ⬝ (S ⬝ c ⬝ t) ⬝ v) := hcu.trans hfp
    obtain ⟨a, b, hs, hca, _⟩ := hnf2_conv hu (.app (.app .S hc_pure) ht) hv h2
    have ha := (steps_pure hu hs).app_inv.1.app_inv.2
    obtain ⟨c', u', hsa, hcc', hcu'⟩ := hnf2_conv ha hc_pure ht hca
    have hpa := steps_pure ha hsa
    have hc' := hpa.app_inv.1.app_inv.2
    have hu' := hpa.app_inv.2
    have hc'6 : fold c' = 6 := fold_conv hc' hc_pure hcc'
    have hu'31 : fold u' = 31 := (fold_conv hu' ht hcu').trans ht31
    have hu'neS : u' ≠ S := by
      intro e; rw [e] at hu'31; exact absurd hu'31 (by decide)
    have h_a_forms :
        (a = S ⬝ c' ⬝ u') ∨
        (∃ um y₀, PureS um ∧ PureS y₀ ∧ a = um ⬝ c' ∧ Steps um (S ⬝ S ⬝ y₀) ∧
          u' = y₀ ⬝ c' ∧ sz um = sz y₀ + 2) ∨
        (c' = S ⬝ S ⬝ S ⬝ S ∧ ∃ x₀ y₀, PureS x₀ ∧ PureS y₀ ∧ a = S ⬝ x₀ ⬝ (S ⬝ S ⬝ S) ⬝ S ∧
          x₀ ≠ S ∧ Steps (x₀ ⬝ S) (S ⬝ S ⬝ y₀) ∧ u' = y₀ ⬝ (S ⬝ S ⬝ S ⬝ S) ∧ sz x₀ = sz y₀ + 1) := by
      rcases Decidable.em (a = S ⬝ c' ⬝ u') with e | ne
      · exact .inl e
      · obtain ⟨y₀, eu', _, hTDa⟩ := lemma_TD ha (plus_of_steps_ne hsa ne)
        rcases hTDa with ⟨um, ea, hss⟩ | ⟨x₀, p₀, q₀, hsx₀, hnx₀, epq₀, hxq₀⟩
        · have hum : PureS um := by rw [ea] at ha; exact ha.app_inv.1
          have hy₀ : PureS y₀ := (steps_pure hum hss).app_inv.2
          exact .inr (.inl ⟨um, y₀, hum, hy₀, ea, hss, eu', lemma_SS_sz hum hss⟩)
        · rcases shape6 hc' hc'6 with ec'1 | ec'2
          · exfalso
            rw [ec'1] at epq₀ eu'
            injection epq₀ with ep₀ eq₀
            rw [← ep₀, ← eq₀] at hsx₀
            rw [← eq₀] at hxq₀
            have hx₀ := (steps_pure ha hsx₀).app_inv.1.app_inv.1.app_inv.2
            have hy₀ := (steps_pure (.app hx₀ (.app .S .S)) hxq₀).app_inv.2
            have ex₀ : x₀ = S ⬝ S :=
              xq_SS_is_1 hx₀ (.app .S .S) hy₀ hnx₀ (by intro h; cases h) hxq₀
            rw [ex₀] at hxq₀
            have ey₀ : S ⬝ S ⬝ y₀ = S ⬝ S ⬝ (S ⬝ S) :=
              InfNF.steps_from_hnf (.inr (.inr ⟨S, S ⬝ S, rfl⟩)) hxq₀
            injection ey₀ with _ ey₀'
            rw [ey₀'] at eu'
            rw [eu'] at hu'31
            exact absurd hu'31 (by decide)
          · rw [ec'2] at epq₀ eu'
            injection epq₀ with ep₀ eq₀
            rw [← ep₀, ← eq₀] at hsx₀
            rw [← eq₀] at hxq₀
            have ea : a = S ⬝ x₀ ⬝ (S ⬝ S ⬝ S) ⬝ S := by
              rcases Decidable.em (a = S ⬝ x₀ ⬝ (S ⬝ S ⬝ S) ⬝ S) with rfl | hne2
              · rfl
              · exfalso
                obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx₀ hne2
                obtain ⟨e₀, l₀, ee₀⟩ := step_app s0
                rcases last_root hsx₀ ee₀ ha with ⟨u₀, eF, hsu₀⟩ | ⟨_, _, _, _, _, eS, _⟩
                · injection eF with eF1 eF2
                  rw [← eF1] at hsu₀
                  rw [← eF2] at ee₀
                  have he₀ : PureS e₀ := by rw [ee₀] at ha; exact ha.app_inv.1
                  rcases Decidable.em (e₀ = S ⬝ x₀ ⬝ (S ⬝ S ⬝ S)) with e0 | ne0
                  · exact hne2 (by rw [ee₀, e0])
                  · obtain ⟨_, eSSS', _, _⟩ := lemma_TD he₀ (plus_of_steps_ne hsu₀ ne0)
                    injection eSSS' with _ ex₀S
                    exact hnx₀ ex₀S.symm
                · injection eS with _ eS'
                  cases eS'
            have hx₀ : PureS x₀ := by rw [ea] at ha; exact ha.app_inv.1.app_inv.1.app_inv.2
            have hy₀ : PureS y₀ := (steps_pure (.app hx₀ .S) hxq₀).app_inv.2
            have hsz : sz (x₀ ⬝ S) = sz y₀ + 2 := lemma_SS_sz (.app hx₀ .S) hxq₀
            have hsz' : sz x₀ = sz y₀ + 1 := by have : sz (x₀ ⬝ S) = sz x₀ + 1 := rfl; omega
            exact .inr (.inr ⟨ec'2, x₀, y₀, hx₀, hy₀, ea, hnx₀, hxq₀, eu', hsz'⟩)
    have hsz_a : sz u' + 2 ≤ sz a := by
      rcases h_a_forms with e | ⟨um, y₀, _, _, ea, _, eu', hsz_um⟩ | ⟨_, x₀, y₀, _, _, ea, _, _, eu', hsz_x₀⟩
      · rw [e]; have := sz_pos c'; show sz u' + 2 ≤ (1 + sz c') + sz u'; omega
      · rw [ea, eu']; show (sz y₀ + sz c') + 2 ≤ sz um + sz c'; omega
      · rw [ea, eu']; show (sz y₀ + (((1 + 1) + 1) + 1)) + 2 ≤ ((1 + sz x₀) + ((1 + 1) + 1)) + 1; omega
    -- Literal case: `u = S ⬝ a ⬝ b`.
    rcases Decidable.em (u = S ⬝ a ⬝ b) with eu | neu
    · exact hlt_ih hu' hcu' (by rw [eu]; have : sz (S ⬝ a ⬝ b) = (1 + sz a) + sz b := rfl; have := sz_pos b; omega)
    · obtain ⟨y, _, _, hTD⟩ := lemma_TD hu (plus_of_steps_ne hs neu)
      rcases hTD with ⟨um, eum, _⟩ | ⟨x, p, q, hsx, hnx, epq, hxq⟩
      · exact hlt_ih hu' hcu' (by rw [eum]; have : sz (um ⬝ a) = sz um + sz a := rfl; have := sz_pos um; omega)
      · rcases h_a_forms with ea0 | ⟨um, y₀, hum, hy₀, ea1, hsum, eu'1, hsz_um⟩ |
            ⟨ec'2, x₀, y₀, hx₀, hy₀, ea2, _, _, eu'2, hsz_x₀⟩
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
          · exact hlt_ih hu' hcu' (by rw [eu2]; exact sz_arg_lt _ u')
          · obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
            rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', eF, eu'b⟩ | ⟨b', _, eSc⟩
            · rw [eF] at hsF
              rcases Decidable.em (u = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' ⬝ (S ⬝ c')) with euF | neuF
              · exact hlt_ih hu' hcu' (by
                  rw [eu'b, euF]
                  show sz b' + sz (S ⬝ c') < (1 + (1 + (1 + 1)) + sz b') + sz (S ⬝ c')
                  omega)
              · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsF neuF
                obtain ⟨e₀, l₀, eu₀l⟩ := step_app s0
                rcases last_root hsF eu₀l hu with ⟨u₀, eF', hsu₀⟩ | ⟨x', p', q', _, hsx', eF', hxq'⟩
                · injection eF' with eF1 eF2
                  rw [← eF1] at hsu₀
                  rw [← eF2] at eu₀l
                  have hu₀ : PureS e₀ := by rw [eu₀l] at hu; exact hu.app_inv.1
                  rcases Decidable.em (e₀ = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b') with e0 | ne0
                  · exact hlt_ih hu' hcu' (by
                      rw [eu'b, eu₀l, e0]
                      show sz b' + sz (S ⬝ c') < (1 + (1 + (1 + 1)) + sz b') + sz (S ⬝ c')
                      omega)
                  · obtain ⟨y', eb', _, hTD2⟩ := lemma_TD hu₀ (plus_of_steps_ne hsu₀ ne0)
                    rcases hTD2 with ⟨um', eum', hss⟩ | ⟨x'', p'', q'', hsx'', hnx'', epq'', hxq''⟩
                    · have hum' : PureS um' := by rw [eum'] at hu₀; exact hu₀.app_inv.1
                      have hsz_um' := lemma_SS_sz hum' hss
                      exact hlt_ih hu' hcu' (by
                        rw [eu'b, eb', eu₀l, eum']
                        show (sz y' + (1 + (1 + 1))) + sz (S ⬝ c') <
                          (sz um' + (1 + (1 + 1))) + sz (S ⬝ c')
                        omega)
                    · injection epq'' with ep'' eq''
                      rw [← ep'', ← eq''] at hsx''
                      rw [← eq''] at hxq''
                      have hx'' := (steps_pure hu₀ hsx'').app_inv.1.app_inv.1.app_inv.2
                      have hq'' : PureS (S ⬝ S) := .app .S .S
                      have hy' := (steps_pure (.app hx'' hq'') hxq'').app_inv.2
                      have ex'' : x'' = S ⬝ S :=
                        xq_SS_is_1 hx'' hq'' hy' hnx'' (by intro h; cases h) hxq''
                      rw [ex''] at hxq''
                      have ey' : S ⬝ S ⬝ y' = S ⬝ S ⬝ (S ⬝ S) :=
                        InfNF.steps_from_hnf (.inr (.inr ⟨S, S ⬝ S, rfl⟩)) hxq''
                      injection ey' with _ ey''
                      rw [ey''] at eb'
                      have hstep_u' : Convertible (S ⬝ (S ⬝ c') ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ c'))) u' := by
                        rw [eu'b, eb']
                        exact (Convertible.of_wsteps
                          (WSteps.single (.S S (S ⬝ (S ⬝ S)) (S ⬝ c')))).symm
                      have hconv_c' : Convertible (S ⬝ (S ⬝ c') ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ c')))
                          (S ⬝ (S ⬝ c' ⬝ t) ⬝ v) := by
                        have hc'_c : Convertible (S ⬝ (S ⬝ c ⬝ t) ⬝ v) (S ⬝ (S ⬝ c' ⬝ t) ⬝ v) := by
                          obtain ⟨w, hw1, hw2⟩ := conv_iff_join.mp hcc'.symm
                          exact conv_iff_join.mpr ⟨S ⬝ (S ⬝ w ⬝ t) ⬝ v,
                            WSteps.left v (WSteps.right S (WSteps.left t (WSteps.right S hw1))),
                            WSteps.left v (WSteps.right S (WSteps.left t (WSteps.right S hw2)))⟩
                        exact (hstep_u'.trans (hcu'.trans hfp)).trans hc'_c
                      exact not_conv_hnf2_first_fold hc' (.app (.app .S (.app .S .S)) (.app .S hc')) ht hv
                        (by show β 0 (fold c') ≠ β (β 0 (fold c')) (fold t); rw [hc'6, ht31]; decide)
                        hconv_c'
                · -- Branch 2 of `last_root`: `S ⬝ c' = p' ⬝ q'`, so `p' = S`, `q' = c'`, `fold x' = 4`.
                  injection eF' with eF1 eF2
                  injection eF2 with ep' eq'
                  rw [← ep', ← eq'] at hsx'
                  rw [← eq', ← eF1] at hxq'
                  have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                  have hb' := (steps_pure (.app hx' hc') hxq').app_inv.2
                  have h31x : β (β (β 0 (fold x')) 0) 6 = 31 := by
                    have ef : β (β (β 0 (fold x')) 0) (fold c') = fold u :=
                      (fold_wsteps hsx'.weak hu).2
                    rw [hu31, hc'6] at ef; exact ef
                  have h4b : β (fold x') 6 = β 4 (fold b') := by
                    have ef : β (fold x') (fold c') = β 4 (fold b') :=
                      (fold_wsteps hxq'.weak (.app hx' hc')).2.symm
                    rw [hc'6] at ef; exact ef
                  have hx4 : fold x' = 4 := by
                    rcases hcert.1.1.2 (fold x') (fold_lt hx') (fold b') (fold_lt hb') with
                      (h1 | h2) | h3
                    · exact absurd h31x h1
                    · exact absurd h4b h2
                    · exact h3
                  rw [shape4 hx' hx4] at hxq'
                  have eb : S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' = S ⬝ (S ⬝ (S ⬝ S)) ⬝ c' :=
                    InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ (S ⬝ S), c', rfl⟩)) hxq'
                  injection eb with _ eb'
                  have hstep_u' : Convertible (S ⬝ (S ⬝ c') ⬝ (S ⬝ S ⬝ (S ⬝ c'))) u' := by
                    rw [eu'b, eb']
                    rcases shape6 hc' hc'6 with ec'1 | ec'2
                    · rw [ec'1]
                      exact (Convertible.of_wsteps (WSteps.single (.S S (S ⬝ S) (S ⬝ (S ⬝ S ⬝ (S ⬝ S)))))).symm
                    · rw [ec'2]
                      exact (Convertible.of_wsteps
                        ((WSteps.left (S ⬝ (S ⬝ S ⬝ S ⬝ S)) (WSteps.single (.S S S S))).trans
                          (WSteps.single (.S S (S ⬝ S) (S ⬝ (S ⬝ S ⬝ S ⬝ S)))))).symm
                  have hconv_c' : Convertible (S ⬝ (S ⬝ c') ⬝ (S ⬝ S ⬝ (S ⬝ c')))
                      (S ⬝ (S ⬝ c' ⬝ t) ⬝ v) := by
                    have hc'_c : Convertible (S ⬝ (S ⬝ c ⬝ t) ⬝ v) (S ⬝ (S ⬝ c' ⬝ t) ⬝ v) := by
                      obtain ⟨w, hw1, hw2⟩ := conv_iff_join.mp hcc'.symm
                      exact conv_iff_join.mpr ⟨S ⬝ (S ⬝ w ⬝ t) ⬝ v,
                        WSteps.left v (WSteps.right S (WSteps.left t (WSteps.right S hw1))),
                        WSteps.left v (WSteps.right S (WSteps.left t (WSteps.right S hw2)))⟩
                    exact (hstep_u'.trans (hcu'.trans hfp)).trans hc'_c
                  exact not_conv_hnf2_first_fold hc' (.app (.app .S .S) (.app .S hc')) ht hv
                    (by show β 0 (fold c') ≠ β (β 0 (fold c')) (fold t); rw [hc'6, ht31]; decide)
                    hconv_c'
            · injection eSc with _ ec'SS
              rcases shape6 hc' hc'6 with ec'1 | ec'2
              · rw [ec'1] at ec'SS; injection ec'SS with h_ _; cases h_
              · rw [ec'2] at ec'SS; injection ec'SS with h_ _; cases h_
        · -- Form 1: `a = um ⬝ c'`, `p = um`, `q = c'`, `x = S ⬝ S`, `fold um = 12`.
          rw [ea1] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rw [← eq] at hxq
          have hx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
          have hy := (steps_pure (.app hx hc') hxq).app_inv.2
          have hc'neS : c' ≠ S := by intro e; rw [e] at hc'6; exact absurd hc'6 (by decide)
          have ex : x = S ⬝ S := xq_SS_is_1 hx hc' hy hnx hc'neS hxq
          rw [ex] at hsx
          have hum12 : fold um = 12 := by
            have hy₀31 : β (fold y₀) 6 = 31 := by rw [eu'1] at hu'31; rw [← hc'6]; exact hu'31
            have h12 : β 1 (fold y₀) = 12 :=
              (hcert.1.2 (fold y₀) (fold_lt hy₀)).resolve_left (fun hn => hn hy₀31)
            exact (fold_wsteps hsum.weak hum).2.symm.trans h12
          have hsz_u' : sz u' + 2 = sz um + sz c' := by
            rw [eu'1]; show (sz y₀ + sz c') + 2 = sz um + sz c'; omega
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ um ⬝ c') with eu2 | neu2
          · exact hlt_ih hu' hcu' (by rw [eu2]; show sz u' < ((1 + (1 + 1)) + sz um) + sz c'; omega)
          · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx neu2
            obtain ⟨e₀, l₀, eu₀l⟩ := step_app s0
            rcases last_root hsx eu₀l hu with ⟨u₀, eF', hsu₀⟩ | ⟨x', p', q', _, hsx', eF', hxq'⟩
            · injection eF' with eF1 eF2
              rw [← eF1] at hsu₀
              rw [← eF2] at eu₀l
              have he₀ : PureS e₀ := by rw [eu₀l] at hu; exact hu.app_inv.1
              have hsz_e₀ : sz um + 2 ≤ sz e₀ := lemma_S_SS_sz he₀ hsu₀
              exact hlt_ih hu' hcu' (by rw [eu₀l]; show sz u' < sz e₀ + sz c'; omega)
            · injection eF' with eF1 eF2
              rcases shape6 hc' hc'6 with ec'1 | ec'2
              · rw [ec'1] at eF2
                injection eF2 with ep' eq'
                rw [← ep', ← eq'] at hsx'
                rw [← eq', ← eF1] at hxq'
                have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                have hx'1 : β (fold x') 1 = β 2 12 := by
                  have ef := (fold_wsteps hxq'.weak (.app hx' (.app .S .S))).2.symm
                  show β (fold x') 1 = β 2 12; rw [← hum12]; exact ef
                have hx'6 : fold x' = 6 :=
                  (hcert.2 (fold x') (fold_lt hx')).resolve_left (fun hn => hn hx'1)
                have h2s : Steps (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S))
                    (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S))) :=
                  .step (.S S (S ⬝ S) (S ⬝ S)) (.refl _)
                have eum : S ⬝ (S ⬝ S) ⬝ um = S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S)) := by
                  rcases shape6 hx' hx'6 with ex' | ex'
                  · rw [ex'] at hxq'
                    rcases InfNF.steps_cmp hxq' h2s with h | h
                    · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h).symm
                    · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h
                  · rw [ex'] at hxq'
                    have h3s : Steps (S ⬝ S ⬝ S ⬝ S ⬝ (S ⬝ S))
                        (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S))) :=
                      .step (.left (S ⬝ S) (.S S S S)) h2s
                    rcases InfNF.steps_cmp hxq' h3s with h | h
                    · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h).symm
                    · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h
                injection eum with _ eum'
                rw [eum'] at hum12
                exact absurd hum12 (by decide)
              · rw [ec'2] at eF2
                injection eF2 with ep' eq'
                rw [← ep', ← eq'] at hsx'
                rw [← eq', ← eF1] at hxq'
                have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                have hcert16 := sSSStvB_eq
                simp only [sSSStvB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true,
                  Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hcert16
                have hx'0 : β (fold x') 0 = β 2 12 := by
                  have ef := (fold_wsteps hxq'.weak (.app hx' .S)).2.symm
                  show β (fold x') 0 = β 2 12; rw [← hum12]; exact ef
                have hx'16 : fold x' = 16 :=
                  (hcert16.2 (fold x') (fold_lt hx')).resolve_left (fun hn => hn hx'0)
                rw [shape16 hx' hx'16] at hxq'
                have h3 : Steps (S ⬝ (S ⬝ S ⬝ S) ⬝ S ⬝ S)
                    (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S))) :=
                  .step (.S (S ⬝ S ⬝ S) S S)
                    (.step (.left (S ⬝ S) (.S S S S))
                      (.step (.S S (S ⬝ S) (S ⬝ S)) (.refl _)))
                have eum : S ⬝ (S ⬝ S) ⬝ um = S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S)) := by
                  rcases InfNF.steps_cmp hxq' h3 with h | h
                  · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h).symm
                  · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h
                injection eum with _ eum'
                rw [eum'] at hum12
                exact absurd hum12 (by decide)
        · -- Form 2 (only when `c' = S ⬝ S ⬝ S ⬝ S`): `a = S ⬝ x₀ ⬝ (S ⬝ S ⬝ S) ⬝ S`, `q = S`.
          rw [ea2] at epq
          injection epq with ep eq
          rw [← eq] at hsx
          have hsz_p : sz p = sz u' + 1 := by
            rw [← ep, eu'2]; show (1 + sz x₀) + ((1 + 1) + 1) = (sz y₀ + (((1 + 1) + 1) + 1)) + 1; omega
          rcases Decidable.em (u = S ⬝ x ⬝ p ⬝ S) with eu2 | neu2
          · exact hlt_ih hu' hcu' (by rw [eu2]; have := sz_pos x; show sz u' < ((1 + sz x) + sz p) + 1; omega)
          · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx neu2
            obtain ⟨e₀, l₀, eu₀l⟩ := step_app s0
            rcases last_root hsx eu₀l hu with ⟨u₀, eF', hsu₀⟩ | ⟨_, _, _, _, _, eS', _⟩
            · injection eF' with eF1 eF2
              rw [← eF1] at hsu₀
              rw [← eF2] at eu₀l
              have he₀ : PureS e₀ := by rw [eu₀l] at hu; exact hu.app_inv.1
              rcases Decidable.em (e₀ = S ⬝ x ⬝ p) with e0 | ne0
              · exact hlt_ih hu' hcu' (by rw [eu₀l, e0]; have := sz_pos x; show sz u' < ((1 + sz x) + sz p) + 1; omega)
              · obtain ⟨y', ep', _, hTD2⟩ := lemma_TD he₀ (plus_of_steps_ne hsu₀ ne0)
                rcases hTD2 with ⟨um', eum', hss⟩ | ⟨x', p', q', hsx', _, epq', hxq'⟩
                · have hum' : PureS um' := by rw [eum'] at he₀; exact he₀.app_inv.1
                  have hsz_um' := lemma_SS_sz hum' hss
                  exact hlt_ih hu' hcu' (by
                    rw [eu₀l, eum']
                    have h1 : sz p = sz y' + sz x := by rw [ep']; rfl
                    show sz u' < (sz um' + sz x) + 1; omega)
                · have epx : S ⬝ x₀ ⬝ (S ⬝ S ⬝ S) = y' ⬝ x := ep.trans ep'
                  injection epx with ey' exSSS
                  rw [← exSSS] at epq'
                  injection epq' with ep'SS eq'S
                  rw [← ep'SS, ← eq'S] at hsx'
                  rw [← eq'S, ← ey'] at hxq'
                  have hsz_e₀ : sz x₀ + 6 ≤ sz e₀ := by
                    have hx' := (steps_pure he₀ hsx').app_inv.1.app_inv.1.app_inv.2
                    have hsz_x' : sz (x' ⬝ S) = sz (S ⬝ x₀) + 2 := lemma_SS_sz (.app hx' .S) hxq'
                    have hsz_x'' : sz x' = sz x₀ + 2 := by
                      have : sz (x' ⬝ S) = sz x' + 1 := rfl
                      have : sz (S ⬝ x₀) = 1 + sz x₀ := rfl
                      omega
                    rcases Decidable.em (e₀ = S ⬝ x' ⬝ (S ⬝ S) ⬝ S) with rfl | hne3
                    · show sz x₀ + 6 ≤ ((1 + sz x') + (1 + 1)) + 1; omega
                    · obtain ⟨_, s1, _⟩ := plus_of_steps_ne hsx' hne3
                      obtain ⟨e₁, l₁, ee₁⟩ := step_app s1
                      rcases last_root hsx' ee₁ he₀ with ⟨u₁, eF₁, hsu₁⟩ | ⟨_, _, _, _, _, eS'', _⟩
                      · injection eF₁ with e1a e1b
                        rw [← e1a] at hsu₁
                        rw [← e1b] at ee₁
                        have he₁ : PureS e₁ := by rw [ee₁] at he₀; exact he₀.app_inv.1
                        rcases Decidable.em (e₁ = S ⬝ x' ⬝ (S ⬝ S)) with ee₁' | nee₁'
                        · rw [ee₁, ee₁']; show sz x₀ + 6 ≤ ((1 + sz x') + (1 + 1)) + 1; omega
                        · obtain ⟨_, eSS'', _, _⟩ := lemma_TD he₁ (plus_of_steps_ne hsu₁ nee₁')
                          injection eSS'' with _ ex'S
                          have : sz x' = 1 := by rw [← ex'S]; rfl
                          omega
                      · injection eS'' with _ eS'''
                        cases eS'''
                  exact hlt_ih hu' hcu' (by
                    rw [eu₀l, eu'2]
                    show sz y₀ + (((1 + 1) + 1) + 1) < sz e₀ + 1
                    omega)
            · injection eS' with _ eS''
              cases eS''

/-- **Block 29 Sharp Collapse (eliminating `(2, 4)`, `(2, 5)`, and `(2, 10)` with `fold x = 6`)**:
any closed pure-`S` fixed point `f ⬝ t =_β t` with `fold f = 29` must have `fold t = 31` and
`f = S ⬝ (S ⬝ S) ⬝ (S ⬝ x)` with `fold x = 12`. -/
theorem block29_exact_12 {f t : Term} (hf : PureS f) (ht : PureS t) (h29 : fold f = 29)
    (hc : Convertible (f ⬝ t) t) :
    fold t = 31 ∧ ∃ x, PureS x ∧ f = S ⬝ (S ⬝ S) ⬝ (S ⬝ x) ∧ fold x = 12 := by
  obtain ⟨ht31, hcases⟩ := block29_exact hf ht h29 hc
  refine ⟨ht31, ?_⟩
  rcases hcases with ef5 | ⟨x, hx, efx, hx6 | hx12⟩
  · exfalso
    rw [ef5] at hc
    have hs : WSteps (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ t)
        (S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ t) ⬝ (t ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ t))) :=
      .step (.S (S ⬝ S) (S ⬝ (S ⬝ S ⬝ S)) t)
        (.step (.S S t (S ⬝ (S ⬝ S ⬝ S) ⬝ t)) (.refl _))
    exact no_S_S_SSS_t_v ht (.app ht (.app (.app .S (.app (.app .S .S) .S)) ht))
      (hc.symm.trans (Convertible.of_wsteps hs))
  · exfalso
    rw [efx] at hc
    have hxc : Convertible (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝ t) t := by
      rcases shape6 hx hx6 with ex | ex
      · rw [← ex]; exact hc
      · rw [ex] at hc
        have hw : WSteps (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S)) ⬝ t)
            (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝ t) :=
          WSteps.left t (WSteps.right (S ⬝ (S ⬝ S)) (WSteps.right S (WSteps.single (.S S S S))))
        exact (Convertible.of_wsteps hw).symm.trans hc
    have hs : WSteps (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝ t)
        (S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ t) ⬝ (t ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ t))) :=
      .step (.S (S ⬝ S) (S ⬝ (S ⬝ S ⬝ (S ⬝ S))) t)
        (.step (.S S t (S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ t)) (.refl _))
    exact no_S_S_SSSS_t_v ht (.app ht (.app (.app .S (.app (.app .S .S) (.app .S .S))) ht))
      (hxc.symm.trans (Convertible.of_wsteps hs))
  · exact ⟨x, hx, efx, hx12⟩

/-! ## Section 2: Non-Normalizing Word Problem (`InfNF` Invariance & `FirstStable` Tooth-Fold Separation) -/

/-- **Berarducci-tree depth-`d` invariance under `Convertible`** (all closed pure-`S` terms,
normalizing or not): if `Convertible u v`, `NF d u P`, and `NF d v Q`, then `P = Q`. -/
theorem infNF_cut_conv {d : Nat} {u v : Term} {P Q : InfNF.PT}
    (hu : PureS u) (hv : PureS v) (hconv : Convertible u v)
    (hP : NF d u P) (hQ : NF d v Q) : P = Q := by
  obtain ⟨w, hw1, hw2⟩ := conv_iff_join.mp hconv
  have hwP : NF d w P := nf_wsteps hu hP hw1
  have hwQ : NF d w Q := nf_wsteps hv hQ hw2
  have hpw : PureS w := (fold_wsteps hw1 hu).1
  exact nf_unique hpw hwP hwQ

/-- Computable bounded `FirstStable` finder: steps head-reduction until `t = f ⬝ w` with `fold f = 36`. -/
def firstStable? : Nat → Term → Option (Term × Term)
  | 0, _ => none
  | fuel + 1, t =>
    match t with
    | .app f w =>
      if fold f == 36 then some (f, w)
      else match step? t with
        | some t' => firstStable? fuel t'
        | none => none
    | _ => none

/-- Soundness of `firstStable?`: if `PureS t` and `firstStable? fuel t = some (f, w)`, then
`FirstStable t f w`. -/
theorem firstStable?_sound : ∀ (fuel : Nat) {t f w : Term},
    PureS t → firstStable? fuel t = some (f, w) → FirstStable t f w
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, t, f, w, ht, h => by
    cases t with
    | app a b =>
      simp only [firstStable?] at h
      split at h
      · rename_i hf36
        have ef36 : fold a = 36 := beq_iff_eq.mp hf36
        injection h with hpair
        injection hpair with e1 e2
        rw [← e1, ← e2]
        exact ⟨.refl _, ef36, fun _ _ hs _ => hs⟩
      · rename_i hne36
        have hne : fold a ≠ 36 := fun he => hne36 (beq_iff_eq.mpr he)
        cases hst : step? (a ⬝ b) with
        | none => rw [hst] at h; cases h
        | some t' =>
          rw [hst] at h
          have hs1 : Step (a ⬝ b) t' := step_of_step?_some ht hst
          have ht' : PureS t' := (fold_wsteps (WSteps.single hs1.weak) ht).1
          have ih := firstStable?_sound fuel ht' h
          refine ⟨.step hs1 ih.1, ih.2.1, fun f' w' hsteps hf'36 => ?_⟩
          cases hsteps with
          | refl => exact absurd hf'36 hne
          | @step _ t'' _ s' rest =>
            have et' : t' = t'' := by
              have h1 := step?_of_step ht hs1
              have h2 := step?_of_step ht s'
              rw [h1] at h2; injection h2
            rw [← et'] at rest
            exact ih.2.2 f' w' rest hf'36
    | S => simp only [firstStable?] at h; cases h
    | K => simp only [firstStable?] at h; cases h
    | I => simp only [firstStable?] at h; cases h

/-- Computable `k`-th `FirstStable` tooth-fold extractor (`k = 0` is the 1st tooth). -/
def toothFold? (fuel : Nat) : Nat → Term → Option Nat
  | 0, t => (firstStable? fuel t).map fun fw => fold fw.2
  | k + 1, t =>
    match firstStable? fuel t with
    | some (f, _) => toothFold? fuel k f
    | none => none

/-- **General `FirstStable` tooth-fold invariance under `Convertible`**:
for any `k : Nat` and any closed pure-`S` `u, v` with `Convertible u v`, if `toothFold? fu k u = some bu`
and `toothFold? fv k v = some bv`, then `bu = bv`. -/
theorem toothFold?_conv : ∀ (k : Nat) {fu fv : Nat} {u v : Term} {bu bv : Nat},
    PureS u → PureS v → Convertible u v →
    toothFold? fu k u = some bu → toothFold? fv k v = some bv → bu = bv
  | 0, fu, fv, u, v, bu, bv, hu, hv, hconv, h1, h2 => by
    simp only [toothFold?, Option.map_eq_some_iff] at h1 h2
    obtain ⟨⟨f₁, w₁⟩, hf₁, eb₁⟩ := h1
    obtain ⟨⟨f₂, w₂⟩, hf₂, eb₂⟩ := h2
    have hF₁ := firstStable?_sound fu hu hf₁
    have hF₂ := firstStable?_sound fv hv hf₂
    obtain ⟨cw, _⟩ := lemma_T hu hv hconv hF₁.1 hF₁.2.1 hF₂.1 hF₂.2.1
    have hw₁ := (steps_pure hu hF₁.1).app_inv.2
    have hw₂ := (steps_pure hv hF₂.1).app_inv.2
    rw [← eb₁, ← eb₂]
    exact fold_conv hw₁ hw₂ cw
  | k + 1, fu, fv, u, v, bu, bv, hu, hv, hconv, h1, h2 => by
    simp only [toothFold?] at h1 h2
    cases hf₁ : firstStable? fu u with
    | none => rw [hf₁] at h1; cases h1
    | some fw₁ =>
      cases hf₂ : firstStable? fv v with
      | none => rw [hf₂] at h2; cases h2
      | some fw₂ =>
        rw [hf₁] at h1
        rw [hf₂] at h2
        have hF₁ := firstStable?_sound fu hu hf₁
        have hF₂ := firstStable?_sound fv hv hf₂
        obtain ⟨_, cf⟩ := lemma_T hu hv hconv hF₁.1 hF₁.2.1 hF₂.1 hF₂.2.1
        have hpf₁ := (steps_pure hu hF₁.1).app_inv.1
        have hpf₂ := (steps_pure hv hF₂.1).app_inv.1
        exact toothFold?_conv k hpf₁ hpf₂ cf h1 h2

/-- **Computable Non-Convertibility Criterion on `fold = 36`**:
if `toothFold? fu k u = some bu`, `toothFold? fv k v = some bv`, and `bu ≠ bv`, then
`¬ Convertible u v`. -/
theorem not_conv_of_toothFold?_ne {fu fv k : Nat} {u v : Term} {bu bv : Nat}
    (hu : PureS u) (hv : PureS v)
    (h1 : toothFold? fu k u = some bu) (h2 : toothFold? fv k v = some bv)
    (hne : bu ≠ bv) : ¬ Convertible u v :=
  fun hconv => hne (toothFold?_conv k hu hv hconv h1 h2)

/-! ## Section 3: Pairwise Non-Convertibility of the 6 Canonical `fold = 36` Dynamical Terms -/

/-- Minimal 8-leaf divergent term `W8 = S S S (S S) (S S) S`. -/
def W8 : Term := S ⬝ S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S

/-- Minimal 8-leaf divergent term `XT = S (S S S) S (S S S)`. -/
def XT : Term := S ⬝ (S ⬝ S ⬝ S) ⬝ S ⬝ (S ⬝ S ⬝ S)

theorem W8_pure : PureS W8 :=
  .app (.app (.app (.app (.app .S .S) .S) (.app .S .S)) (.app .S .S)) .S

theorem XT_pure : PureS XT :=
  .app (.app (.app .S (.app (.app .S .S) .S)) .S) (.app (.app .S .S) .S)

/-- Kernel-checked `toothFold?` values for all 6 canonical `fold = 36` terms at depths `0..3`. -/
def canonTeethB : Bool :=
  (toothFold? 20 0 SDynamics.w12 == some 36) &&
  (toothFold? 20 1 SDynamics.w12 == some 36) &&
  (toothFold? 20 2 SDynamics.w12 == some 36) &&
  (toothFold? 20 0 FireSubgrammar.t13 == some 31) &&
  (toothFold? 20 1 FireSubgrammar.t13 == some 36) &&
  (toothFold? 20 0 FireNonCollapsing.w10 == some 36) &&
  (toothFold? 20 1 FireNonCollapsing.w10 == some 36) &&
  (toothFold? 20 2 FireNonCollapsing.w10 == some 31) &&
  (toothFold? 20 0 FireNonCollapsing.w9 == some 36) &&
  (toothFold? 20 1 FireNonCollapsing.w9 == some 31) &&
  (toothFold? 20 3 FireNonCollapsing.w9 == some 31) &&
  (toothFold? 20 0 W8 == some 36) &&
  (toothFold? 20 1 W8 == some 31) &&
  (toothFold? 20 3 W8 == some 36) &&
  (toothFold? 20 0 XT == some 31) &&
  (toothFold? 20 1 XT == some 31)

theorem canonTeethB_eq : canonTeethB = true := by decide +kernel

/-- **Pairwise Non-Convertibility of All 6 Canonical `fold = 36` Dynamical Terms (All 15 Pairs)**:
no two distinct terms among `{w12, t13, w10, w9, W8, XT}` are `=_β`-convertible. -/
theorem canonical_fold36_pairwise_not_conv :
    ¬ Convertible SDynamics.w12 FireSubgrammar.t13 ∧
    ¬ Convertible SDynamics.w12 FireNonCollapsing.w10 ∧
    ¬ Convertible SDynamics.w12 FireNonCollapsing.w9 ∧
    ¬ Convertible SDynamics.w12 W8 ∧
    ¬ Convertible SDynamics.w12 XT ∧
    ¬ Convertible FireSubgrammar.t13 FireNonCollapsing.w10 ∧
    ¬ Convertible FireSubgrammar.t13 FireNonCollapsing.w9 ∧
    ¬ Convertible FireSubgrammar.t13 W8 ∧
    ¬ Convertible FireSubgrammar.t13 XT ∧
    ¬ Convertible FireNonCollapsing.w10 FireNonCollapsing.w9 ∧
    ¬ Convertible FireNonCollapsing.w10 W8 ∧
    ¬ Convertible FireNonCollapsing.w10 XT ∧
    ¬ Convertible FireNonCollapsing.w9 W8 ∧
    ¬ Convertible FireNonCollapsing.w9 XT ∧
    ¬ Convertible W8 XT := by
  have h := canonTeethB_eq
  simp only [canonTeethB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w12_0, w12_1⟩, w12_2⟩, t13_0⟩, t13_1⟩, w10_0⟩, w10_1⟩, w10_2⟩,
    w9_0⟩, w9_1⟩, w9_3⟩, w8_0⟩, w8_1⟩, w8_3⟩, xt_0⟩, xt_1⟩ := h
  have hw12 := SDynamics.w12_pure
  have ht13 := FireSubgrammar.t13_pure
  have hw10 := FireNonCollapsing.w10_pure
  have hw9 := FireNonCollapsing.w9_pure
  have hw8 := W8_pure
  have hxt := XT_pure
  exact
    ⟨not_conv_of_toothFold?_ne hw12 ht13 w12_0 t13_0 (by decide),
     not_conv_of_toothFold?_ne hw12 hw10 w12_2 w10_2 (by decide),
     not_conv_of_toothFold?_ne hw12 hw9 w12_1 w9_1 (by decide),
     not_conv_of_toothFold?_ne hw12 hw8 w12_1 w8_1 (by decide),
     not_conv_of_toothFold?_ne hw12 hxt w12_0 xt_0 (by decide),
     not_conv_of_toothFold?_ne ht13 hw10 t13_0 w10_0 (by decide),
     not_conv_of_toothFold?_ne ht13 hw9 t13_0 w9_0 (by decide),
     not_conv_of_toothFold?_ne ht13 hw8 t13_0 w8_0 (by decide),
     not_conv_of_toothFold?_ne ht13 hxt t13_1 xt_1 (by decide),
     not_conv_of_toothFold?_ne hw10 hw9 w10_1 w9_1 (by decide),
     not_conv_of_toothFold?_ne hw10 hw8 w10_1 w8_1 (by decide),
     not_conv_of_toothFold?_ne hw10 hxt w10_0 xt_0 (by decide),
     not_conv_of_toothFold?_ne hw9 hw8 w9_3 w8_3 (by decide),
     not_conv_of_toothFold?_ne hw9 hxt w9_0 xt_0 (by decide),
     not_conv_of_toothFold?_ne hw8 hxt w8_0 xt_0 (by decide)⟩

/-! ## Section 4: Wall 3 Tooth-2 Fold Obstructions for Literal Bottom-Only Blocks `16` and `24` -/

/-- **Block 16 tooth-2 fold obstruction**: if `fold f = 16` (`S (S S S) S`) and `Convertible (f ⬝ t) t`,
then `toothFold? fuel 1 t = some b` forces `b = 27` (so no `fold = 36` term whose 2nd tooth fold is
`≠ 27` — in particular none of `w12, t13, w10, w9, W8, XT` — can be a fixed point of block 16). -/
theorem block16_tooth2_fold {f t : Term} {fuel b : Nat} (hf : PureS f) (ht : PureS t)
    (h16 : fold f = 16) (hc : Convertible (f ⬝ t) t) (hb : toothFold? fuel 1 t = some b) :
    b = 27 := by
  obtain ⟨_, ht36, f₁, w₁, f₂, t', hf₁, _, hf₂, ht', hF₁, hF₂, _, _, _, ct'⟩ :=
    block16_spine hf ht ht h16 hc (.refl t)
  simp only [toothFold?] at hb
  cases hf' : firstStable? fuel t with
  | none => rw [hf'] at hb; cases hb
  | some fw₁ =>
    rw [hf'] at hb
    simp only [Option.map_eq_some_iff] at hb
    obtain ⟨⟨g₂, z₂⟩, hg₂, eb⟩ := hb
    have hF₁' := firstStable?_sound fuel ht hf'
    obtain ⟨_, cf₁⟩ := lemma_T ht ht (.refl t) hF₁'.1 hF₁'.2.1 hF₁.1 hF₁.2.1
    have hpf₁' := (steps_pure ht hF₁'.1).app_inv.1
    have hF₂' := firstStable?_sound fuel hpf₁' hg₂
    obtain ⟨cz₂, _⟩ := lemma_T hpf₁' hf₁ cf₁ hF₂'.1 hF₂'.2.1 hF₂.1 hF₂.2.1
    have hz₂ := (steps_pure hpf₁' hF₂'.1).app_inv.2
    have hSt' : fold (S ⬝ t') = 27 := by
      show β 0 (fold t') = 27
      rw [fold_conv ht' ht ct', ht36]; rfl
    rw [← eb]
    exact (fold_conv hz₂ (.app .S ht') cz₂).trans hSt'

/-- **Block 24 tooth-2 fold obstruction**: if `fold f = 24` (`S (S S S) (S S)`) and
`Convertible (f ⬝ t) t`, then `toothFold? fuel 1 t = some b` forces `b = 12` (so none of
`w12, t13, w10, w9, W8, XT` can be a fixed point of block 24). -/
theorem block24_tooth2_fold {f t : Term} {fuel b : Nat} (hf : PureS f) (ht : PureS t)
    (h24 : fold f = 24) (hc : Convertible (f ⬝ t) t) (hb : toothFold? fuel 1 t = some b) :
    b = 12 := by
  obtain ⟨_, ht36, f₁, w₁, f₂, w₂, hf₁, _, hf₂, hw₂, hF₁, hF₂, _, _, _, cw₂⟩ :=
    block24_spine hf ht ht h24 hc (.refl t)
  simp only [toothFold?] at hb
  cases hf' : firstStable? fuel t with
  | none => rw [hf'] at hb; cases hb
  | some fw₁ =>
    rw [hf'] at hb
    simp only [Option.map_eq_some_iff] at hb
    obtain ⟨⟨g₂, z₂⟩, hg₂, eb⟩ := hb
    have hF₁' := firstStable?_sound fuel ht hf'
    obtain ⟨_, cf₁⟩ := lemma_T ht ht (.refl t) hF₁'.1 hF₁'.2.1 hF₁.1 hF₁.2.1
    have hpf₁' := (steps_pure ht hF₁'.1).app_inv.1
    have hF₂' := firstStable?_sound fuel hpf₁' hg₂
    obtain ⟨cz₂, _⟩ := lemma_T hpf₁' hf₁ cf₁ hF₂'.1 hF₂'.2.1 hF₂.1 hF₂.2.1
    have hz₂ := (steps_pure hpf₁' hF₂'.1).app_inv.2
    have hSSt : fold (S ⬝ S ⬝ t) = 12 := by
      show β 1 (fold t) = 12
      rw [ht36]; rfl
    rw [← eb]
    exact (fold_conv hz₂ (.app (.app .S .S) ht) (cz₂.trans cw₂)).trans hSSt

end ClassicOpen
