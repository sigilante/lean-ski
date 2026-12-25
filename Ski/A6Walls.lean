import Ski.A6Close
open Term

/-!
# A6 Walls: Universal Tower First-Item Obstruction, Blocks 14/29/30 Collapse, Block-12 `y = 3`, and Blocks 16/24 Spine Structure

This module extends `Ski.PointwiseFixedPoint` (PR #190), `Ski.A6Frontier` (PR #191), and
`Ski.A6Close` (PR #193) across all three remaining walls of Open Question A6
(`∀ f t, PureS f → PureS t → ¬ Convertible (f ⬝ t) t`):

1. **Universal tower first-item obstruction (`no_S_S_iterS_S_t_v` — Wall 2)**:
   * `steps_S_x_S_S_eq`: `Steps a (S ⬝ x ⬝ S ⬝ S) → a = S ⬝ x ⬝ S ⬝ S` (0-step rigidity).
   * `lemma_S_SS_forms` / `lemma_S_SS_sz`: every `PureS a` with `Steps a (S ⬝ (S ⬝ S) ⬝ u')`
     satisfies `sz u' + 2 ≤ sz a` and falls into one of 3 exact syntactic forms.
   * `no_S_S_SS_t_v`: for all closed pure-`S` `t, v` (normalizing or not, hnf-less or not),
     `¬ Convertible t (S ⬝ (S ⬝ (S ⬝ S) ⬝ t) ⬝ v)`.
   * `no_S_S_tower_succ_t_v` and `no_S_S_iterS_S_t_v`: for **every** `k : Nat` and all closed
     pure-`S` `t, v`, `¬ Convertible t (S ⬝ (S ⬝ iterS k S ⬝ t) ⬝ v)` — unifying `no_S_SSt_v`
     (`k = 0`), `no_S_S_SS_t_v` (`k = 1`), and all higher towers (`k ≥ 2`) in one infinite family.

2. **Block 14, Block 29, and Block 30 tower collapses (Wall 2)**:
   * `no_fp_S_SS_tower`: for every `k : Nat`, `f = S ⬝ (S ⬝ S) ⬝ (S ⬝ iterS k S)` has no
     pointwise fixed point (simultaneously killing block 13, 3/4 of block 14, `(2, 4)` of
     block 29, and all tower-headed `(2, 8)` / `(2, 17)` terms in block 30).
   * `block14_exact`: any A6 fixed point with `fold f = 14` must have the exact unique literal
     `f = S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S` (`(8, 0)`) and `fold t = 31`.
   * `block29_exact`: any A6 fixed point with `fold f = 29` must have `fold t = 31` and
     `f = S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S))` (`(2, 5)`) or `f = S ⬝ (S ⬝ S) ⬝ (S ⬝ x)` with
     `fold x ∈ {6, 12}` (`(2, 10)`).

3. **Block 12 `y`-obstruction expansion (`deadSSYBlocks10` — Wall 1)**:
   * `no_fp_SS_y3`: `f →* S ⬝ S ⬝ (S ⬝ S ⬝ S)` has no pointwise fixed point (via `Ncfp.ncfp_holes`).
   * `no_fp_SS_dead_y_blocks10`: expands `deadSSYBlocks` from 9 to **10** unconditionally dead
     `y`-blocks `[3, 0, 1, 2, 4, 5, 8, 11, 17, 19]`.

4. **Literal bottom-only blocks `16` and `24` (`fold t = 36` — Wall 3)**:
   * `shape16` (`S ⬝ (S ⬝ S ⬝ S) ⬝ S`) and `shape24` (`S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S)`).
   * `block16_spine` and `block24_spine`: sharp `FirstStable` two-frame spine characterizations
     for any fixed point of blocks `16` and `24` (`fold t = 36`).
-/

namespace A6Walls
open HnfS HeadRec Conv Ncfp PointwiseFixedPoint A6Frontier A6Close
open BExp (shape1 shape3 shape6 shape12 tower tower_of_fold tower_pure)

/-! ## Section 1: Rigidity, `S (S S) u'` size bound, and literal shapes 8, 16, 24 -/

theorem steps_left (c : Term) {a b : Term} (h : Steps a b) : Steps (a ⬝ c) (b ⬝ c) := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (.left c s) ih

/-- Universal size bound for `S ⬝ (S ⬝ S ⬝ S) ⬝ p'`: every `PureS e` with
`Steps e (S ⬝ (S ⬝ S ⬝ S) ⬝ p')` satisfies `sz p' + 2 ≤ sz e`. -/
theorem lemma_S_SSS_sz {e p' : Term} (he : PureS e) (hs : Steps e (S ⬝ (S ⬝ S ⬝ S) ⬝ p')) :
    sz p' + 2 ≤ sz e := by
  rcases Decidable.em (e = S ⬝ (S ⬝ S ⬝ S) ⬝ p') with rfl | hne
  · show sz p' + 2 ≤ (1 + ((1 + 1) + 1)) + sz p'; omega
  · obtain ⟨y', ep', _, hTD⟩ := lemma_TD he (plus_of_steps_ne hs hne)
    rcases hTD with ⟨um', eum', hss⟩ | ⟨x', p'', q'', hsx', hnx', epq'', hxq'⟩
    · have hum' : PureS um' := by rw [eum'] at he; exact he.app_inv.1
      have hsz := lemma_SS_sz hum' hss
      rw [eum', ep']; show (sz y' + ((1 + 1) + 1)) + 2 ≤ sz um' + ((1 + 1) + 1); omega
    · injection epq'' with ep'' eq''
      rw [← ep'', ← eq''] at hsx'
      rw [← eq''] at hxq'
      have hx' := (steps_pure he hsx').app_inv.1.app_inv.1.app_inv.2
      have hsz_x' : sz (x' ⬝ S) = sz y' + 2 := lemma_SS_sz (.app hx' .S) hxq'
      have hsz_x'' : sz x' = sz y' + 1 := by
        have : sz (x' ⬝ S) = sz x' + 1 := rfl; omega
      rcases Decidable.em (e = S ⬝ x' ⬝ (S ⬝ S) ⬝ S) with rfl | hne2
      · rw [ep']; show (sz y' + ((1 + 1) + 1)) + 2 ≤ ((1 + sz x') + (1 + 1)) + 1; omega
      · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx' hne2
        obtain ⟨e₀, l₀, ee₀⟩ := step_app s0
        rcases last_root hsx' ee₀ he with ⟨u₀, eF, hsu₀⟩ | ⟨_, _, _, _, _, eS, _⟩
        · injection eF with eF1 eF2
          rw [← eF1] at hsu₀
          rw [← eF2] at ee₀
          have he₀ : PureS e₀ := by rw [ee₀] at he; exact he.app_inv.1
          rcases Decidable.em (e₀ = S ⬝ x' ⬝ (S ⬝ S)) with e0 | ne0
          · rw [ee₀, e0, ep']; show (sz y' + ((1 + 1) + 1)) + 2 ≤ ((1 + sz x') + (1 + 1)) + 1; omega
          · obtain ⟨y'', eSS', _, _⟩ := lemma_TD he₀ (plus_of_steps_ne hsu₀ ne0)
            injection eSS' with _ ex'S
            exact absurd ex'S.symm hnx'
        · injection eS with _ eS'
          cases eS'

/-- Zero-step rigidity: `Steps a (S ⬝ x ⬝ S)` implies `a = S ⬝ x ⬝ S`. -/
theorem steps_S_x_S_eq {a x : Term} (ha : PureS a) (hs : Steps a (S ⬝ x ⬝ S)) :
    a = S ⬝ x ⬝ S := by
  rcases Decidable.em (a = S ⬝ x ⬝ S) with rfl | hne
  · rfl
  · exfalso
    obtain ⟨_, eS, _, _⟩ := lemma_TD ha (plus_of_steps_ne hs hne)
    cases eS

/-- Zero-step rigidity: `Steps a (S ⬝ x ⬝ S ⬝ S)` implies `a = S ⬝ x ⬝ S ⬝ S`. -/
theorem steps_S_x_S_S_eq {a x : Term} (ha : PureS a) (hs : Steps a (S ⬝ x ⬝ S ⬝ S)) :
    a = S ⬝ x ⬝ S ⬝ S := by
  rcases Decidable.em (a = S ⬝ x ⬝ S ⬝ S) with rfl | hne
  · rfl
  · exfalso
    obtain ⟨_, s0, _⟩ := plus_of_steps_ne hs hne
    obtain ⟨e₀, l₀, ea⟩ := step_app s0
    rcases last_root hs ea ha with ⟨u₀, eF, hsu₀⟩ | ⟨_, _, _, _, _, eS, _⟩
    · injection eF with eF1 eF2
      rw [← eF1] at hsu₀
      rw [← eF2] at ea
      have he₀ : PureS e₀ := by rw [ea] at ha; exact ha.app_inv.1
      exact hne (by rw [ea, steps_S_x_S_eq he₀ hsu₀])
    · injection eS with _ eS'
      cases eS'

/-- Zero-step rigidity: `Steps a (S ⬝ x ⬝ S ⬝ (S ⬝ (S ⬝ S)))` implies
`a = S ⬝ x ⬝ S ⬝ (S ⬝ (S ⬝ S))`. -/
theorem steps_S_x_S_t1_eq {a x : Term} (ha : PureS a)
    (hs : Steps a (S ⬝ x ⬝ S ⬝ (S ⬝ (S ⬝ S)))) :
    a = S ⬝ x ⬝ S ⬝ (S ⬝ (S ⬝ S)) := by
  rcases Decidable.em (a = S ⬝ x ⬝ S ⬝ (S ⬝ (S ⬝ S))) with rfl | hne
  · rfl
  · exfalso
    obtain ⟨_, s0, _⟩ := plus_of_steps_ne hs hne
    obtain ⟨e₀, l₀, ea⟩ := step_app s0
    rcases last_root hs ea ha with ⟨u₀, eF, hsu₀⟩ | ⟨x₁, p₁, q₁, _, hsx₁, eF, hxq₁⟩
    · injection eF with eF1 eF2
      rw [← eF1] at hsu₀
      rw [← eF2] at ea
      have he₀ : PureS e₀ := by rw [ea] at ha; exact ha.app_inv.1
      exact hne (by rw [ea, steps_S_x_S_eq he₀ hsu₀])
    · injection eF with eF1 eF2
      injection eF2 with ep₁ eq₁
      rw [← ep₁, ← eq₁] at hsx₁
      rw [← eq₁, ← eF1] at hxq₁
      have hx₁ := (steps_pure ha hsx₁).app_inv.1.app_inv.1.app_inv.2
      have h0 := steps_S_x_S_eq (.app hx₁ (.app .S .S)) hxq₁
      injection h0 with _ hSS
      cases hSS

/-- Exact 3-form classification of `Steps a (S ⬝ (S ⬝ S) ⬝ u')` with `sz u' + 2 ≤ sz a`. -/
theorem lemma_S_SS_forms {a u' : Term} (ha : PureS a) (hs : Steps a (S ⬝ (S ⬝ S) ⬝ u')) :
    (a = S ⬝ (S ⬝ S) ⬝ u') ∨
    (∃ um y₀, PureS um ∧ PureS y₀ ∧ a = um ⬝ (S ⬝ S) ∧ Steps um (S ⬝ S ⬝ y₀) ∧
      u' = y₀ ⬝ (S ⬝ S) ∧ sz um = sz y₀ + 2) ∨
    (∃ x₀ y₀, PureS x₀ ∧ PureS y₀ ∧ a = S ⬝ x₀ ⬝ S ⬝ S ∧ x₀ ≠ S ∧
      Steps (x₀ ⬝ S) (S ⬝ S ⬝ y₀) ∧ u' = y₀ ⬝ (S ⬝ S) ∧ sz x₀ = sz y₀ + 1) := by
  rcases Decidable.em (a = S ⬝ (S ⬝ S) ⬝ u') with e | ne
  · exact .inl e
  · obtain ⟨y₀, eu', _, hTD⟩ := lemma_TD ha (plus_of_steps_ne hs ne)
    rcases hTD with ⟨um, ea, hss⟩ | ⟨x₀, p, q, hsx, hnx, epq, hxq⟩
    · have hum : PureS um := by rw [ea] at ha; exact ha.app_inv.1
      have hy₀ : PureS y₀ := (steps_pure hum hss).app_inv.2
      exact .inr (.inl ⟨um, y₀, hum, hy₀, ea, hss, eu', lemma_SS_sz hum hss⟩)
    · injection epq with ep eq
      rw [← ep, ← eq] at hsx
      rw [← eq] at hxq
      have ea : a = S ⬝ x₀ ⬝ S ⬝ S := steps_S_x_S_S_eq ha hsx
      have hx₀ : PureS x₀ := by rw [ea] at ha; exact ha.app_inv.1.app_inv.1.app_inv.2
      have hy₀ : PureS y₀ := (steps_pure (.app hx₀ .S) hxq).app_inv.2
      have hsz : sz (x₀ ⬝ S) = sz y₀ + 2 := lemma_SS_sz (.app hx₀ .S) hxq
      have hsz' : sz x₀ = sz y₀ + 1 := by
        have : sz (x₀ ⬝ S) = sz x₀ + 1 := rfl
        omega
      exact .inr (.inr ⟨x₀, y₀, hx₀, hy₀, ea, hnx, hxq, eu', hsz'⟩)

/-- Universal size bound: every `PureS a` with `Steps a (S ⬝ (S ⬝ S) ⬝ u')` satisfies
`sz u' + 2 ≤ sz a`. -/
theorem lemma_S_SS_sz {a u' : Term} (ha : PureS a) (hs : Steps a (S ⬝ (S ⬝ S) ⬝ u')) :
    sz u' + 2 ≤ sz a := by
  rcases lemma_S_SS_forms ha hs with e | ⟨um, y₀, _, _, ea, _, eu', hsz⟩ |
      ⟨x₀, y₀, _, _, ea, _, _, eu', hsz⟩
  · rw [e]; show sz u' + 2 ≤ (1 + (1 + 1)) + sz u'; omega
  · rw [ea, eu']; show (sz y₀ + (1 + 1)) + 2 ≤ sz um + (1 + 1); omega
  · rw [ea, eu']; show (sz y₀ + (1 + 1)) + 2 ≤ ((1 + sz x₀) + 1) + 1; omega

/-- Finite certificates for literal shapes `8`, `16`, and `24`. -/
def blk8_16_24B : Bool :=
  (r38.all fun u => r38.all fun v => (β u v != 8) || (u == 0 && v == 4)) &&
  (r38.all fun u => r38.all fun v => (β u v != 16) || (u == 5 && v == 0)) &&
  (r38.all fun u => r38.all fun v => (β u v != 24) || (u == 5 && v == 1))

theorem blk8_16_24B_eq : blk8_16_24B = true := by decide +kernel

theorem shape8 {f : Term} (hf : PureS f) (h8 : fold f = 8) : f = S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) := by
  have hb := blk8_16_24B_eq
  simp only [blk8_16_24B, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases hf with
  | S => cases h8
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ := (hb.1.1 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn h8)
    rw [(fold_eq_zero hu).mp eu, shape4 hv ev]

theorem shape16 {f : Term} (hf : PureS f) (h16 : fold f = 16) : f = S ⬝ (S ⬝ S ⬝ S) ⬝ S := by
  have hb := blk8_16_24B_eq
  simp only [blk8_16_24B, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases hf with
  | S => cases h16
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ := (hb.1.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn h16)
    rw [shape5 hu eu, (fold_eq_zero hv).mp ev]

theorem shape24 {f : Term} (hf : PureS f) (h24 : fold f = 24) :
    f = S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S) := by
  have hb := blk8_16_24B_eq
  simp only [blk8_16_24B, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases hf with
  | S => cases h24
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ := (hb.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn h24)
    rw [shape5 hu eu, shape1 hv ev]

/-! ## Section 2: Unconditional `S (S (S S) t) v` obstruction (`no_S_S_SS_t_v`) -/

/-- Finite certificates for `no_S_S_SS_t_v`:
1. `β (β 0 (β 2 b)) v = b` implies `b = 31`.
2. `β (β (β 0 x) 0) 1 = 31` and `β x 1 = β 4 b'` implies `x = 4 ∨ x = 7`.
3. `β y₀ 1 = 31` implies `β 1 y₀ = 12`.
4. `β x 0 = β 2 12` (= 21) implies `x = 16`. -/
def sSSStvB : Bool :=
  (r38.all fun b => r38.all fun v => (β (β 0 (β 2 b)) v != b) || (b == 31)) &&
  (r38.all fun x => r38.all fun b' =>
    (β (β (β 0 x) 0) 1 != 31) || (β x 1 != β 4 b') || (x == 4 || x == 7)) &&
  (r38.all fun y₀ => (β y₀ 1 != 31) || (β 1 y₀ == 12)) &&
  (r38.all fun x => (β x 0 != β 2 12) || (x == 16))

theorem sSSStvB_eq : sSSStvB = true := by decide +kernel

theorem fold_of_S_S_SS_t_v {t v : Term} (ht : PureS t) (hv : PureS v)
    (hc : Convertible t (S ⬝ (S ⬝ (S ⬝ S) ⬝ t) ⬝ v)) : fold t = 31 := by
  have ef : fold t = β (β 0 (β 2 (fold t))) (fold v) :=
    fold_conv ht (.app (.app .S (.app (.app .S (.app .S .S)) ht)) hv) hc
  have h := sSSStvB_eq
  simp only [sSSStvB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at h
  exact (h.1.1.1 (fold t) (fold_lt ht) (fold v) (fold_lt hv)).resolve_left (fun hn => hn ef.symm)

/-- **Unconditional `S (S (S S) t) v` obstruction**: for every closed pure-`S` `t, v`
(normalizing or not, hnf-less or not), `¬ Convertible t (S ⬝ (S ⬝ (S ⬝ S) ⬝ t) ⬝ v)`. -/
theorem no_S_S_SS_t_v {t v : Term} (ht : PureS t) (hv : PureS v) :
    ¬ Convertible t (S ⬝ (S ⬝ (S ⬝ S) ⬝ t) ⬝ v) := by
  intro hfp
  have ht31 : fold t = 31 := fold_of_S_S_SS_t_v ht hv hfp
  have hcert := sSSStvB_eq
  simp only [sSSStvB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hcert
  suffices aux : ∀ (n : Nat) (u : Term), sz u ≤ n → PureS u → Convertible u t → False from
    aux (sz t) t (Nat.le_refl _) ht (.refl t)
  intro n
  induction n with
  | zero =>
    intro u hsz _ _
    have := sz_pos u
    exfalso; omega
  | succ n ih =>
    intro u hsz hu hcu
    have hu31 : fold u = 31 := (fold_conv hu ht hcu).trans ht31
    have h2 : Convertible u (S ⬝ (S ⬝ (S ⬝ S) ⬝ t) ⬝ v) := hcu.trans hfp
    obtain ⟨a, b, hs, hca, _⟩ := hnf2_conv hu (.app (.app .S (.app .S .S)) ht) hv h2
    have ha := (steps_pure hu hs).app_inv.1.app_inv.2
    obtain ⟨c, u', hsa, hcc, hcu'⟩ := hnf2_conv ha (.app .S .S) ht hca
    have hpa := steps_pure ha hsa
    have hc := hpa.app_inv.1.app_inv.2
    have hu' := hpa.app_inv.2
    have ec : c = S ⬝ S := shape1 hc (fold_conv hc (.app .S .S) hcc)
    rw [ec] at hsa
    have hsz_a : sz u' + 2 ≤ sz a := lemma_S_SS_sz ha hsa
    have hu'31 : fold u' = 31 := (fold_conv hu' ht hcu').trans ht31
    have hu'neS : u' ≠ S := by
      intro e; rw [e] at hu'31; exact absurd hu'31 (by decide)
    -- Literal case: `u = S ⬝ a ⬝ b`.
    rcases Decidable.em (u = S ⬝ a ⬝ b) with eu | neu
    · have hlt : sz u' < sz u := by
        rw [eu]
        have h1 : sz (S ⬝ a ⬝ b) = (1 + sz a) + sz b := rfl
        have := sz_pos b
        omega
      exact ih u' (by omega) hu' hcu'
    · -- Non-literal case: apply `lemma_TD`.
      obtain ⟨y, _, _, hTD⟩ := lemma_TD hu (plus_of_steps_ne hs neu)
      rcases hTD with ⟨um, eum, _⟩ | ⟨x, p, q, hsx, hnx, epq, hxq⟩
      · have hlt : sz u' < sz u := by
          rw [eum]
          have h1 : sz (um ⬝ a) = sz um + sz a := rfl
          have := sz_pos um
          omega
        exact ih u' (by omega) hu' hcu'
      · -- Case (B): split on the 3 exact forms of `a` from `lemma_S_SS_forms`.
        rcases lemma_S_SS_forms ha hsa with ea0 | ⟨um, y₀, hum, hy₀, ea1, hsum, eu'1, hsz_um⟩ |
            ⟨x₀, y₀, hx₀, hy₀, ea2, _, _, eu'2, hsz_x₀⟩
        · -- Form 0: `a = S ⬝ (S ⬝ S) ⬝ u'`, so `p = S ⬝ (S ⬝ S)`, `q = u'`, `x = S ⬝ S`.
          rw [ea0] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rw [← eq] at hxq
          have hx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
          have hy := (steps_pure (.app hx hu') hxq).app_inv.2
          have ex : x = S ⬝ S := xq_SS_is_1 hx hu' hy hnx hu'neS hxq
          rw [ex] at hsx
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ u') with eu2 | neu2
          · have hlt : sz u' < sz u := by rw [eu2]; exact sz_arg_lt _ u'
            exact ih u' (by omega) hu' hcu'
          · obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
            rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', eF, eu'b⟩ | ⟨b', eFb, eSS⟩
            · rw [eF] at hsF
              rcases Decidable.em (u = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' ⬝ (S ⬝ (S ⬝ S))) with euF | neuF
              · have hlt : sz u' < sz u := by
                  rw [eu'b, euF]
                  show sz b' + (1 + (1 + 1)) < (1 + (1 + (1 + 1)) + sz b') + (1 + (1 + 1))
                  omega
                exact ih u' (by omega) hu' hcu'
              · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsF neuF
                obtain ⟨e₀, l₀, eu₀l⟩ := step_app s0
                rcases last_root hsF eu₀l hu with ⟨u₀, eF', hsu₀⟩ | ⟨x', p', q', e', hsx', eF', hxq'⟩
                · -- Branch 1 of `last_root`: `u = e₀ ⬝ (S ⬝ (S ⬝ S))` and `Steps e₀ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ b')`.
                  injection eF' with eF1 eF2
                  rw [← eF1] at hsu₀
                  rw [← eF2] at eu₀l
                  have hu₀ : PureS e₀ := by rw [eu₀l] at hu; exact hu.app_inv.1
                  rcases Decidable.em (e₀ = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b') with e0 | ne0
                  · have hlt : sz u' < sz u := by
                      rw [eu'b, eu₀l, e0]
                      show sz b' + (1 + (1 + 1)) < (1 + (1 + (1 + 1)) + sz b') + (1 + (1 + 1))
                      omega
                    exact ih u' (by omega) hu' hcu'
                  · obtain ⟨y', eb', _, hTD2⟩ := lemma_TD hu₀ (plus_of_steps_ne hsu₀ ne0)
                    rcases hTD2 with ⟨um', eum', hss⟩ | ⟨x'', p'', q'', hsx'', hnx'', epq'', hxq''⟩
                    · have hum' : PureS um' := by rw [eum'] at hu₀; exact hu₀.app_inv.1
                      have hsz_um' := lemma_SS_sz hum' hss
                      have hlt : sz u' < sz u := by
                        rw [eu'b, eb', eu₀l, eum']
                        show (sz y' + (1 + (1 + 1))) + (1 + (1 + 1)) <
                          (sz um' + (1 + (1 + 1))) + (1 + (1 + 1))
                        omega
                      exact ih u' (by omega) hu' hcu'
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
                      rw [eu'b, eb'] at hu'31
                      exact absurd hu'31 (by decide)
                · -- Branch 2 of `last_root`: `S ⬝ (S ⬝ S) = p' ⬝ q'`, so `p' = S`, `q' = S ⬝ S`, `fold x' ∈ {4, 7}`.
                  injection eF' with eF1 eF2
                  injection eF2 with ep' eq'
                  rw [← ep', ← eq'] at hsx'
                  rw [← eq', ← eF1] at hxq'
                  have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                  have hb' := (steps_pure (.app hx' (.app .S .S)) hxq').app_inv.2
                  have h31x : β (β (β 0 (fold x')) 0) 1 = 31 := by
                    have ef := (fold_wsteps hsx'.weak hu).2
                    rw [hu31] at ef
                    exact ef
                  have h4b : β (fold x') 1 = β 4 (fold b') :=
                    (fold_wsteps hxq'.weak (.app hx' (.app .S .S))).2.symm
                  have hx47 : fold x' = 4 ∨ fold x' = 7 := by
                    rcases hcert.1.1.2 (fold x') (fold_lt hx') (fold b') (fold_lt hb') with
                      (h1 | h2) | h3
                    · exact absurd h31x h1
                    · exact absurd h4b h2
                    · exact h3
                  rcases hx47 with hx4 | hx7
                  · rw [shape4 hx' hx4] at hxq'
                    have eb : S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' = S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) :=
                      InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ (S ⬝ S), S ⬝ S, rfl⟩)) hxq'
                    injection eb with _ eb'
                    rw [eu'b, eb'] at hu'31
                    exact absurd hu'31 (by decide)
                  · rw [shape7 hx' hx7] at hxq'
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
                    rw [eu'b, eb'] at hu'31
                    exact absurd hu'31 (by decide)
            · -- `S ⬝ (S ⬝ S) = b' ⬝ (S ⬝ S)`, so `b' = S` and `Steps u (S ⬝ S ⬝ S ⬝ (S ⬝ S) ⬝ u')`.
              injection eSS with eb'S _
              rw [eFb, ← eb'S] at hsF
              rcases Decidable.em (u = S ⬝ S ⬝ S ⬝ (S ⬝ S) ⬝ u') with euF | neuF
              · have hlt : sz u' < sz u := by rw [euF]; exact sz_arg_lt _ u'
                exact ih u' (by omega) hu' hcu'
              · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsF neuF
                obtain ⟨e₀, l₀, eu₀l⟩ := step_app s0
                rcases last_root hsF eu₀l hu with ⟨u₀, eF', _⟩ | ⟨x', p', q', _, hsx', eF', hxq'⟩
                · injection eF' with _ eF2
                  rw [← eF2] at eu₀l
                  have hlt : sz u' < sz u := by rw [eu₀l]; exact sz_arg_lt e₀ u'
                  exact ih u' (by omega) hu' hcu'
                · -- `u' = p' ⬝ q'`, `Steps u (S ⬝ x' ⬝ p' ⬝ q')`, `Steps (x' ⬝ q') (S ⬝ S ⬝ S ⬝ (S ⬝ S))`.
                  injection eF' with eF1 eF2
                  rw [← eF1] at hxq'
                  have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                  have hp' := (steps_pure hu hsx').app_inv.1.app_inv.2
                  have hq' := (steps_pure hu hsx').app_inv.2
                  -- Classify `Steps (x' ⬝ q') (S ⬝ S ⬝ S ⬝ (S ⬝ S))`: either `(x' = S ⬝ S ⬝ S, q' = S ⬝ S)`
                  -- or `(x' = S ⬝ (S ⬝ S) ⬝ S, q' = S)`.
                  have hxq_cases :
                      (x' = S ⬝ S ⬝ S ∧ q' = S ⬝ S) ∨ (x' = S ⬝ (S ⬝ S) ⬝ S ∧ q' = S) := by
                    rcases Decidable.em (x' ⬝ q' = S ⬝ S ⬝ S ⬝ (S ⬝ S)) with e | ne
                    · injection e with ex' eq'; exact .inl ⟨ex', eq'⟩
                    · rcases last_root hxq' rfl (.app hx' hq') with
                          ⟨u₀, eF'', hsu₀⟩ | ⟨x'', p'', q'', _, hsx'', eF'', hxq''⟩
                      · injection eF'' with eF1'' eF2''
                        rw [← eF1''] at hsu₀
                        exact .inl ⟨steps_S_x_S_eq hx' hsu₀, eF2''.symm⟩
                      · injection eF'' with eF1'' eF2''
                        injection eF2'' with ep'' eq''
                        rw [← ep'', ← eq''] at hsx''
                        rw [← eq'', ← eF1''] at hxq''
                        have h0 := steps_S_x_S_S_eq (.app hx' hq') hsx''
                        injection h0 with ex'' eq'S
                        have hx'' : PureS x'' := by
                          rw [ex''] at hx'; exact hx'.app_inv.1.app_inv.2
                        have h1 := steps_S_x_S_eq (.app hx'' .S) hxq''
                        injection h1 with hx''SS _
                        rw [hx''SS] at ex''
                        exact .inr ⟨ex'', eq'S⟩
                  rcases hxq_cases with ⟨ex', eq'⟩ | ⟨ex', eq'⟩
                  · -- Case 1: `Steps u (S ⬝ (S ⬝ S ⬝ S) ⬝ p' ⬝ (S ⬝ S))`, `u' = p' ⬝ (S ⬝ S)`; use `lemma_S_SSS_sz`!
                    rw [ex', eq'] at hsx'
                    rw [eq'] at eF2
                    rcases Decidable.em (u = S ⬝ (S ⬝ S ⬝ S) ⬝ p' ⬝ (S ⬝ S)) with eu2 | neu2
                    · have hlt : sz u' < sz u := by
                        rw [eF2, eu2]
                        show sz p' + (1 + 1) < ((1 + ((1 + 1) + 1)) + sz p') + (1 + 1); omega
                      exact ih u' (by omega) hu' hcu'
                    · obtain ⟨_, s1, _⟩ := plus_of_steps_ne hsx' neu2
                      obtain ⟨e₁, l₁, eu₁⟩ := step_app s1
                      rcases last_root hsx' eu₁ hu with ⟨u₁, eF₁, hsu₁⟩ | ⟨x'', p'', q'', _, hsx'', eF₁, hxq''⟩
                      · injection eF₁ with e1a e1b
                        rw [← e1a] at hsu₁
                        rw [← e1b] at eu₁
                        have he₁ : PureS e₁ := by rw [eu₁] at hu; exact hu.app_inv.1
                        have hsz_e₁ := lemma_S_SSS_sz he₁ hsu₁
                        have hlt : sz u' < sz u := by
                          rw [eF2, eu₁]; show sz p' + (1 + 1) < sz e₁ + (1 + 1); omega
                        exact ih u' (by omega) hu' hcu'
                      · injection eF₁ with e1a e1b
                        injection e1b with ep'' eq''
                        rw [← ep'', ← eq''] at hsx''
                        rw [← eq'', ← e1a] at hxq''
                        have eu_eq := steps_S_x_S_S_eq hu hsx''
                        have hx'' : PureS x'' := by
                          rw [eu_eq] at hu; exact hu.app_inv.1.app_inv.1.app_inv.2
                        have hsz_x'' := lemma_S_SSS_sz (.app hx'' .S) hxq''
                        have hlt : sz u' < sz u := by
                          rw [eF2, eu_eq]
                          have : sz (x'' ⬝ S) = sz x'' + 1 := rfl
                          show sz p' + (1 + 1) < ((1 + sz x'') + 1) + 1; omega
                        exact ih u' (by omega) hu' hcu'
                  · -- Case 2: `Steps u (S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ p' ⬝ S)`, `u' = p' ⬝ S`.
                    rw [ex', eq'] at hsx'
                    rw [eq'] at eF2
                    rcases Decidable.em (u = S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ p' ⬝ S) with eu2 | neu2
                    · have hlt : sz u' < sz u := by
                        rw [eF2, eu2]
                        show sz p' + 1 < ((1 + ((1 + (1 + 1)) + 1)) + sz p') + 1; omega
                      exact ih u' (by omega) hu' hcu'
                    · obtain ⟨_, s1, _⟩ := plus_of_steps_ne hsx' neu2
                      obtain ⟨e₁, l₁, eu₁⟩ := step_app s1
                      rcases last_root hsx' eu₁ hu with ⟨u₁, eF₁, hsu₁⟩ | ⟨_, _, _, _, _, eS', _⟩
                      · injection eF₁ with e1a e1b
                        rw [← e1a] at hsu₁
                        rw [← e1b] at eu₁
                        have he₁ : PureS e₁ := by rw [eu₁] at hu; exact hu.app_inv.1
                        rcases Decidable.em (e₁ = S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ p') with ee₁ | nee₁
                        · have hlt : sz u' < sz u := by
                            rw [eF2, eu₁, ee₁]
                            show sz p' + 1 < ((1 + ((1 + (1 + 1)) + 1)) + sz p') + 1; omega
                          exact ih u' (by omega) hu' hcu'
                        · obtain ⟨y', ep', _, hTD2⟩ := lemma_TD he₁ (plus_of_steps_ne hsu₁ nee₁)
                          rcases hTD2 with ⟨um', eum', hss⟩ | ⟨x'', p'', q'', hsx'', hnx'', epq'', hxq''⟩
                          · have hum' : PureS um' := by rw [eum'] at he₁; exact he₁.app_inv.1
                            have hsz_um' := lemma_SS_sz hum' hss
                            have hlt : sz u' < sz u := by
                              rw [eF2, eu₁, eum', ep']
                              show (sz y' + ((1 + (1 + 1)) + 1)) + 1 <
                                (sz um' + ((1 + (1 + 1)) + 1)) + 1
                              omega
                            exact ih u' (by omega) hu' hcu'
                          · injection epq'' with ep'' eq''
                            rw [← ep'', ← eq''] at hsx''
                            rw [← eq''] at hxq''
                            have hx'' := (steps_pure he₁ hsx'').app_inv.1.app_inv.1.app_inv.2
                            have hsz_x'' := lemma_SS_sz (.app hx'' .S) hxq''
                            rcases Decidable.em (e₁ = S ⬝ x'' ⬝ (S ⬝ (S ⬝ S)) ⬝ S) with ee₂ | nee₂
                            · have hlt : sz u' < sz u := by
                                rw [eF2, eu₁, ee₂, ep']
                                have : sz (x'' ⬝ S) = sz x'' + 1 := rfl
                                show (sz y' + ((1 + (1 + 1)) + 1)) + 1 <
                                  (((1 + sz x'') + (1 + (1 + 1))) + 1) + 1
                                omega
                              exact ih u' (by omega) hu' hcu'
                            · obtain ⟨_, s2, _⟩ := plus_of_steps_ne hsx'' nee₂
                              obtain ⟨e₂, l₂, ee₂⟩ := step_app s2
                              rcases last_root hsx'' ee₂ he₁ with ⟨u₂, eF₂, hsu₂⟩ | ⟨_, _, _, _, _, eS'', _⟩
                              · injection eF₂ with e2a e2b
                                rw [← e2a] at hsu₂
                                rw [← e2b] at ee₂
                                have he₂ : PureS e₂ := by rw [ee₂] at he₁; exact he₁.app_inv.1
                                rcases Decidable.em (e₂ = S ⬝ x'' ⬝ (S ⬝ (S ⬝ S))) with ee₃ | nee₃
                                · have hlt : sz u' < sz u := by
                                    rw [eF2, eu₁, ee₂, ee₃, ep']
                                    have : sz (x'' ⬝ S) = sz x'' + 1 := rfl
                                    show (sz y' + ((1 + (1 + 1)) + 1)) + 1 <
                                      (((1 + sz x'') + (1 + (1 + 1))) + 1) + 1
                                    omega
                                  exact ih u' (by omega) hu' hcu'
                                · obtain ⟨y'', eSSS, _, _⟩ := lemma_TD he₂ (plus_of_steps_ne hsu₂ nee₃)
                                  injection eSSS with _ ex''SS
                                  rw [← ex''SS] at hxq''
                                  have ey' : S ⬝ S ⬝ y' = S ⬝ S ⬝ S :=
                                    InfNF.steps_from_hnf (.inr (.inr ⟨S, S, rfl⟩)) hxq''
                                  injection ey' with _ ey'S
                                  rw [ey'S] at ep'
                                  rw [eF2, ep'] at hu'31
                                  exact absurd hu'31 (by decide)
                              · injection eS'' with _ eS'''
                                cases eS'''
                      · injection eS' with _ eS''
                        cases eS''
        · -- Form 1: `a = um ⬝ (S ⬝ S)`, so `p = um`, `q = S ⬝ S`, `x = S ⬝ S`, `fold um = 12`.
          rw [ea1] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rw [← eq] at hxq
          have hx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
          have hy := (steps_pure (.app hx (.app .S .S)) hxq).app_inv.2
          have ex : x = S ⬝ S := xq_SS_is_1 hx (.app .S .S) hy hnx (by intro h; cases h) hxq
          rw [ex] at hsx
          have hum12 : fold um = 12 := by
            have hy₀31 : β (fold y₀) 1 = 31 := by rw [eu'1] at hu'31; exact hu'31
            have h12 : β 1 (fold y₀) = 12 :=
              (hcert.1.2 (fold y₀) (fold_lt hy₀)).resolve_left (fun hn => hn hy₀31)
            exact (fold_wsteps hsum.weak hum).2.symm.trans h12
          have hsz_u' : sz u' = sz um := by
            rw [eu'1]; show sz y₀ + (1 + 1) = sz um; omega
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ um ⬝ (S ⬝ S)) with eu2 | neu2
          · have hlt : sz u' < sz u := by
              rw [eu2]; show sz u' < ((1 + (1 + 1)) + sz um) + (1 + 1); omega
            exact ih u' (by omega) hu' hcu'
          · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx neu2
            obtain ⟨e₀, l₀, eu₀l⟩ := step_app s0
            rcases last_root hsx eu₀l hu with ⟨u₀, eF', hsu₀⟩ | ⟨x', p', q', e', hsx', eF', hxq'⟩
            · -- Branch 1: `u = e₀ ⬝ (S ⬝ S)` and `Steps e₀ (S ⬝ (S ⬝ S) ⬝ um)`; apply `lemma_S_SS_sz`!
              injection eF' with eF1 eF2
              rw [← eF1] at hsu₀
              rw [← eF2] at eu₀l
              have he₀ : PureS e₀ := by rw [eu₀l] at hu; exact hu.app_inv.1
              have hsz_e₀ : sz um + 2 ≤ sz e₀ := lemma_S_SS_sz he₀ hsu₀
              have hlt : sz u' < sz u := by
                rw [eu₀l]; show sz u' < sz e₀ + (1 + 1); omega
              exact ih u' (by omega) hu' hcu'
            · -- Branch 2: `S ⬝ S = p' ⬝ q'`, so `p' = S`, `q' = S`, `fold x' = 16`, forcing `fold um = 6 ≠ 12`.
              injection eF' with eF1 eF2
              injection eF2 with ep' eq'
              rw [← ep', ← eq'] at hsx'
              rw [← eq', ← eF1] at hxq'
              have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
              have hx'0 : β (fold x') 0 = β 2 12 := by
                have ef := (fold_wsteps hxq'.weak (.app hx' .S)).2.symm
                show β (fold x') 0 = β 2 12
                rw [← hum12]; exact ef
              have hx'16 : fold x' = 16 :=
                (hcert.2 (fold x') (fold_lt hx')).resolve_left (fun hn => hn hx'0)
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
        · -- Form 2: `a = S ⬝ x₀ ⬝ S ⬝ S`, so `p = S ⬝ x₀ ⬝ S`, `q = S`, `sz p = sz u' + 1`.
          rw [ea2] at epq
          injection epq with ep eq
          rw [← eq] at hsx
          have hsz_p : sz p = sz u' + 1 := by
            rw [← ep, eu'2]; show (1 + sz x₀) + 1 = (sz y₀ + (1 + 1)) + 1; omega
          rcases Decidable.em (u = S ⬝ x ⬝ p ⬝ S) with eu2 | neu2
          · have hlt : sz u' < sz u := by
              rw [eu2]; show sz u' < ((1 + sz x) + sz p) + 1; have := sz_pos x; omega
            exact ih u' (by omega) hu' hcu'
          · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx neu2
            obtain ⟨e₀, l₀, eu₀l⟩ := step_app s0
            rcases last_root hsx eu₀l hu with ⟨u₀, eF', hsu₀⟩ | ⟨_, _, _, _, _, eS', _⟩
            · injection eF' with eF1 eF2
              rw [← eF1] at hsu₀
              rw [← eF2] at eu₀l
              have he₀ : PureS e₀ := by rw [eu₀l] at hu; exact hu.app_inv.1
              rcases Decidable.em (e₀ = S ⬝ x ⬝ p) with e0 | ne0
              · have hlt : sz u' < sz u := by
                  rw [eu₀l, e0]; show sz u' < ((1 + sz x) + sz p) + 1; have := sz_pos x; omega
                exact ih u' (by omega) hu' hcu'
              · obtain ⟨y', ep', _, hTD2⟩ := lemma_TD he₀ (plus_of_steps_ne hsu₀ ne0)
                rcases hTD2 with ⟨um', eum', hss⟩ | ⟨_, _, _, _, _, _, _⟩
                · have hum' : PureS um' := by rw [eum'] at he₀; exact he₀.app_inv.1
                  have hsz_um' := lemma_SS_sz hum' hss
                  have hlt : sz u' < sz u := by
                    rw [eu₀l, eum']
                    have h1 : sz p = sz y' + sz x := by rw [ep']; rfl
                    show sz u' < (sz um' + sz x) + 1; omega
                  exact ih u' (by omega) hu' hcu'
                · have epx : S ⬝ x₀ ⬝ S = y' ⬝ x := ep.trans ep'
                  injection epx with _ exS
                  exact hnx exS.symm
            · injection eS' with _ eS''
              cases eS''

/-! ## Section 3: Universal tower first-item obstruction (`no_S_S_iterS_S_t_v`) -/

/-- The fold of `tower k` always lies in `{1, 2, 4, 8, 17}`. -/
theorem fold_tower_mem : ∀ k : Nat,
    fold (tower k) = 1 ∨ fold (tower k) = 2 ∨ fold (tower k) = 4 ∨
      fold (tower k) = 8 ∨ fold (tower k) = 17
  | 0 => .inl rfl
  | k + 1 => by
    have ih := fold_tower_mem k
    show β 0 (fold (tower k)) = 1 ∨ β 0 (fold (tower k)) = 2 ∨ β 0 (fold (tower k)) = 4 ∨
      β 0 (fold (tower k)) = 8 ∨ β 0 (fold (tower k)) = 17
    rcases ih with h | h | h | h | h <;> rw [h] <;> decide

/-- Finite certificates for `no_S_S_tower_succ_t_v` (`c = tower (k + 1) = S ⬝ tower k`,
`fc ∈ {2, 4, 8, 17}`, `fq ∈ {1, 2, 4, 8, 17}`):
1. `β (β 0 (β (β 0 fc) b)) v = b` implies `b = 31 ∨ b = 37`.
2. `β fq fc ∉ {31, 37}` (kills Case B of `lemma_TD` on `a`).
3. `β (β 1 (β 0 fc)) (β 0 fc) ∉ {31, 37}` (kills Form 0 Branch 1 Case B).
4. `β (β (β 0 x) 0) fc ∈ {31, 37}` and `β x fc = β 4 b'` implies `x ∈ {3, 4, 6, 12}`
   (and for `x ≠ 4`, `fc = 2`).
5. `β y₀ fc ∈ {31, 37}` implies `β 1 y₀ = 12` (and `β y₀ fc = 31`).
6. `β (β (β 0 x) 0) fq = 31` and `β x fq = β 2 12` implies `fq = 1 ∧ x = 6`. -/
def sSTowerB : Bool :=
  let tfs := [2, 4, 8, 17]
  let qfs := [1, 2, 4, 8, 17]
  (tfs.all fun fc => r38.all fun b => r38.all fun v =>
    (β (β 0 (β (β 0 fc) b)) v != b) || (b == 31 || b == 37)) &&
  (qfs.all fun fq => tfs.all fun fc =>
    let u := β fq fc
    u != 31 && u != 37) &&
  (tfs.all fun fc =>
    let sc := β 0 fc
    let u := β (β 1 sc) sc
    u != 31 && u != 37) &&
  (tfs.all fun fc => r38.all fun x => r38.all fun b' =>
    let fu := β (β (β 0 x) 0) fc
    ((fu != 31 && fu != 37) || (β x fc != β 4 b')) ||
    (x == 4 || (fc == 2 && (x == 3 || x == 6 || x == 12)))) &&
  (tfs.all fun fc => r38.all fun y₀ =>
    let u := β y₀ fc
    (u != 31 && u != 37) || (β 1 y₀ == 12 && u == 31)) &&
  (qfs.all fun fq => r38.all fun x =>
    (β (β (β 0 x) 0) fq != 31) || (β x fq != β 2 12) || (fq == 1 && x == 6))

theorem sSTowerB_eq : sSTowerB = true := by decide +kernel

/-- Tie-breaking bit for `no_S_S_tower_succ_t_v`: `1` if `u = _ ⬝ c`, else `0`. -/
def rightEqBit (c : Term) : Term → Nat
  | .app _ r => if r = c then 1 else 0
  | _ => 0

/-- **Higher tower first-item obstruction**: for every `k : Nat` and all closed pure-`S` `t, v`
(normalizing or not, hnf-less or not), `¬ Convertible t (S ⬝ (S ⬝ tower (k + 1) ⬝ t) ⬝ v)`. -/
theorem no_S_S_tower_succ_t_v (k : Nat) {t v : Term} (ht : PureS t) (hv : PureS v) :
    ¬ Convertible t (S ⬝ (S ⬝ tower (k + 1) ⬝ t) ⬝ v) := by
  intro hfp
  let c := tower (k + 1)
  have hc_pure : PureS c := tower_pure (k + 1)
  have htk_pure : PureS (tower k) := tower_pure k
  have hfq_mem : fold (tower k) ∈ [1, 2, 4, 8, 17] := by
    rcases fold_tower_mem k with h | h | h | h | h <;> simp [h]
  have hfc_mem : fold c ∈ [2, 4, 8, 17] := by
    change β 0 (fold (tower k)) ∈ [2, 4, 8, 17]
    rcases fold_tower_mem k with h | h | h | h | h <;> rw [h] <;> decide
  have hcert := sSTowerB_eq
  simp only [sSTowerB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hcert
  have ht_blk : fold t = 31 ∨ fold t = 37 := by
    have ef : fold t = β (β 0 (β (β 0 (fold c)) (fold t))) (fold v) :=
      fold_conv ht (.app (.app .S (.app (.app .S hc_pure) ht)) hv) hfp
    exact (hcert.1.1.1.1.1 (fold c) hfc_mem (fold t) (fold_lt ht) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn ef.symm)
  have hbit_le : ∀ w : Term, rightEqBit c w ≤ 1 := by
    intro w
    cases w with
    | app _ r => simp only [rightEqBit]; split <;> omega
    | _ => simp [rightEqBit]
  suffices aux : ∀ (n : Nat) (u : Term), 2 * sz u + rightEqBit c u ≤ n →
      PureS u → Convertible u t → False from
    aux (2 * sz t + rightEqBit c t) t (Nat.le_refl _) ht (.refl t)
  intro n
  induction n with
  | zero =>
    intro u hsz _ _
    have := sz_pos u
    exfalso; omega
  | succ n ih =>
    intro u hsz hu hcu
    have hlt_ih : ∀ {u' : Term}, PureS u' → Convertible u' t → sz u' < sz u → False := by
      intro u' hu' hcu' hlt
      have hb := hbit_le u'
      exact ih u' (by omega) hu' hcu'
    have hu_blk : fold u = 31 ∨ fold u = 37 := by rw [fold_conv hu ht hcu]; exact ht_blk
    have h2 : Convertible u (S ⬝ (S ⬝ c ⬝ t) ⬝ v) := hcu.trans hfp
    obtain ⟨a, b, hs, hca, _⟩ := hnf2_conv hu (.app (.app .S hc_pure) ht) hv h2
    have ha := (steps_pure hu hs).app_inv.1.app_inv.2
    obtain ⟨c', u', hsa, hcc', hcu'⟩ := hnf2_conv ha hc_pure ht hca
    have hpa := steps_pure ha hsa
    have hc' := hpa.app_inv.1.app_inv.2
    have hu' := hpa.app_inv.2
    -- `c' =_β c = tower (k + 1)` forces `c' = c` (repeated `hnf1_conv` + `shape1`).
    have ec' : c' = c := by
      have aux_tower : ∀ (m : Nat) {w : Term}, PureS w → Convertible w (tower m) → w = tower m := by
        intro m
        induction m with
        | zero => intro w hw hcw; exact shape1 hw (fold_conv hw (.app .S .S) hcw)
        | succ m ihm =>
          intro w hw hcw
          obtain ⟨w', ew, hcw'⟩ := hnf1_conv hw (tower_pure m) hcw
          rw [ew] at hw
          rw [ew, ihm hw.app_inv.2 hcw']
          rfl
      exact aux_tower (k + 1) hc' hcc'
    rw [ec'] at hsa
    have hu'_blk : fold u' = 31 ∨ fold u' = 37 := by rw [fold_conv hu' ht hcu']; exact ht_blk
    have hu'neS : u' ≠ S := by
      intro e; rw [e] at hu'_blk
      rcases hu'_blk with h | h <;> exact absurd h (by decide)
    -- Classify `Steps a (S ⬝ c ⬝ u')`: Case B is impossible by `hcert.1.1.1.1.2`.
    have ha_forms :
        (a = S ⬝ c ⬝ u') ∨
        (∃ um y₀, PureS um ∧ PureS y₀ ∧ a = um ⬝ c ∧ Steps um (S ⬝ S ⬝ y₀) ∧
          u' = y₀ ⬝ c ∧ sz um = sz y₀ + 2) := by
      rcases Decidable.em (a = S ⬝ c ⬝ u') with e | ne
      · exact .inl e
      · obtain ⟨y₀, eu', _, hTDa⟩ := lemma_TD ha (plus_of_steps_ne hsa ne)
        rcases hTDa with ⟨um, ea, hss⟩ | ⟨x₀, p₀, q₀, hsx₀, hnx₀, epq₀, hxq₀⟩
        · have hum : PureS um := by rw [ea] at ha; exact ha.app_inv.1
          have hy₀ : PureS y₀ := (steps_pure hum hss).app_inv.2
          exact .inr ⟨um, y₀, hum, hy₀, ea, hss, eu', lemma_SS_sz hum hss⟩
        · exfalso
          have epq0' : S ⬝ tower k = p₀ ⬝ q₀ := epq₀
          injection epq0' with ep₀ eq₀
          rw [← ep₀, ← eq₀] at hsx₀
          rw [← eq₀] at hxq₀
          have hx₀ := (steps_pure ha hsx₀).app_inv.1.app_inv.1.app_inv.2
          have hy₀ := (steps_pure (.app hx₀ htk_pure) hxq₀).app_inv.2
          have htk_neS : tower k ≠ S := by cases k <;> intro h <;> cases h
          have ex₀ : x₀ = S ⬝ S := xq_SS_is_1 hx₀ htk_pure hy₀ hnx₀ htk_neS hxq₀
          rw [ex₀] at hxq₀
          have ey₀ : S ⬝ S ⬝ y₀ = S ⬝ S ⬝ tower k :=
            InfNF.steps_from_hnf (.inr (.inr ⟨S, tower k, rfl⟩)) hxq₀
          injection ey₀ with _ ey₀'
          rw [ey₀'] at eu'
          have hbad := hcert.1.1.1.1.2 (fold (tower k)) hfq_mem (fold c) hfc_mem
          rw [eu'] at hu'_blk
          rcases hu'_blk with h | h
          · exact hbad.1 h
          · exact hbad.2 h
    have hsz_a : sz u' + 2 ≤ sz a := by
      rcases ha_forms with e | ⟨um, y₀, _, _, ea, _, eu', hsz_um⟩
      · rw [e]; show sz u' + 2 ≤ (1 + sz c) + sz u'; have := sz_pos c; omega
      · rw [ea, eu']; show (sz y₀ + sz c) + 2 ≤ sz um + sz c; omega
    -- Literal case: `u = S ⬝ a ⬝ b`.
    rcases Decidable.em (u = S ⬝ a ⬝ b) with eu | neu
    · exact hlt_ih hu' hcu' (by rw [eu]; show sz u' < (1 + sz a) + sz b; have := sz_pos b; omega)
    · -- Non-literal case: apply `lemma_TD`.
      obtain ⟨y, _, _, hTD⟩ := lemma_TD hu (plus_of_steps_ne hs neu)
      rcases hTD with ⟨um, eum, _⟩ | ⟨x, p, q, hsx, hnx, epq, hxq⟩
      · exact hlt_ih hu' hcu' (by rw [eum]; show sz u' < sz um + sz a; have := sz_pos um; omega)
      · rcases ha_forms with ea0 | ⟨um, y₀, hum, hy₀, ea1, hsum, eu'1, hsz_um⟩
        · -- Form 0: `a = S ⬝ c ⬝ u'`, so `p = S ⬝ c`, `q = u'`, `x = S ⬝ S`.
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
                  show sz b' + (1 + sz c) < (1 + (1 + (1 + 1)) + sz b') + (1 + sz c)
                  omega)
              · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsF neuF
                obtain ⟨e₀, l₀, eu₀l⟩ := step_app s0
                rcases last_root hsF eu₀l hu with ⟨u₀, eF', hsu₀⟩ | ⟨x', p', q', e', hsx', eF', hxq'⟩
                · -- Branch 1 of `last_root`: `u = e₀ ⬝ (S ⬝ c)` and `Steps e₀ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ b')`.
                  injection eF' with eF1 eF2
                  rw [← eF1] at hsu₀
                  rw [← eF2] at eu₀l
                  have hu₀ : PureS e₀ := by rw [eu₀l] at hu; exact hu.app_inv.1
                  rcases Decidable.em (e₀ = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b') with e0 | ne0
                  · exact hlt_ih hu' hcu' (by
                      rw [eu'b, eu₀l, e0]
                      show sz b' + (1 + sz c) < (1 + (1 + (1 + 1)) + sz b') + (1 + sz c)
                      omega)
                  · obtain ⟨y', eb', _, hTD2⟩ := lemma_TD hu₀ (plus_of_steps_ne hsu₀ ne0)
                    rcases hTD2 with ⟨um', eum', hss⟩ | ⟨x'', p'', q'', hsx'', hnx'', epq'', hxq''⟩
                    · have hum' : PureS um' := by rw [eum'] at hu₀; exact hu₀.app_inv.1
                      have hsz_um' := lemma_SS_sz hum' hss
                      exact hlt_ih hu' hcu' (by
                        rw [eu'b, eb', eu₀l, eum']
                        show (sz y' + (1 + (1 + 1))) + (1 + sz c) <
                          (sz um' + (1 + (1 + 1))) + (1 + sz c)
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
                      rw [eu'b, eb'] at hu'_blk
                      have efu' : fold ((S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ c)) = β 12 (β 0 (fold c)) := rfl
                      rw [efu'] at hu'_blk
                      rcases fold_tower_mem k with h | h | h | h | h
                      · have : fold c = 2 := by change β 0 (fold (tower k)) = 2; rw [h]; rfl
                        rw [this] at hu'_blk; rcases hu'_blk with h' | h' <;> exact absurd h' (by decide)
                      · have : fold c = 4 := by change β 0 (fold (tower k)) = 4; rw [h]; rfl
                        rw [this] at hu'_blk; rcases hu'_blk with h' | h' <;> exact absurd h' (by decide)
                      · have : fold c = 8 := by change β 0 (fold (tower k)) = 8; rw [h]; rfl
                        rw [this] at hu'_blk; rcases hu'_blk with h' | h' <;> exact absurd h' (by decide)
                      · have : fold c = 17 := by change β 0 (fold (tower k)) = 17; rw [h]; rfl
                        rw [this] at hu'_blk; rcases hu'_blk with h' | h' <;> exact absurd h' (by decide)
                      · have : fold c = 17 := by change β 0 (fold (tower k)) = 17; rw [h]; rfl
                        rw [this] at hu'_blk; rcases hu'_blk with h' | h' <;> exact absurd h' (by decide)
                · -- Branch 2 of `last_root`: `S ⬝ c = p' ⬝ q'`, so `p' = S`, `q' = c`.
                  injection eF' with eF1 eF2
                  injection eF2 with ep' eq'
                  rw [← ep', ← eq'] at hsx'
                  rw [← eq', ← eF1] at hxq'
                  have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                  have hb' := (steps_pure (.app hx' hc_pure) hxq').app_inv.2
                  have hfu : β (β (β 0 (fold x')) 0) (fold c) = 31 ∨
                      β (β (β 0 (fold x')) 0) (fold c) = 37 := by
                    have ef := (fold_wsteps hsx'.weak hu).2
                    rcases hu_blk with h | h <;> rw [h] at ef
                    · exact .inl ef
                    · exact .inr ef
                  have h4b : β (fold x') (fold c) = β 4 (fold b') :=
                    (fold_wsteps hxq'.weak (.app hx' hc_pure)).2.symm
                  have hx_cases := hcert.1.1.2 (fold c) hfc_mem (fold x') (fold_lt hx') (fold b') (fold_lt hb')
                  have hx_res : fold x' = 4 ∨ (fold c = 2 ∧ ((fold x' = 3 ∨ fold x' = 6) ∨ fold x' = 12)) := by
                    rcases hx_cases with (⟨h1, h2⟩ | h3) | h4
                    · rcases hfu with h | h
                      · exact absurd h h1
                      · exact absurd h h2
                    · exact absurd h4b h3
                    · exact h4
                  rcases hx_res with hx4 | ⟨hfc2, hx3612⟩
                  · rw [shape4 hx' hx4] at hxq'
                    have eb : S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' = S ⬝ (S ⬝ (S ⬝ S)) ⬝ c :=
                      InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ (S ⬝ S), c, rfl⟩)) hxq'
                    injection eb with _ eb'
                    rw [eu'b, eb'] at hu'_blk
                    have efu' : fold (c ⬝ (S ⬝ c)) = β (fold c) (β 0 (fold c)) := rfl
                    rw [efu'] at hu'_blk
                    rcases fold_tower_mem k with h | h | h | h | h
                    · have : fold c = 2 := by change β 0 (fold (tower k)) = 2; rw [h]; rfl
                      rw [this] at hu'_blk; rcases hu'_blk with h' | h' <;> exact absurd h' (by decide)
                    · have : fold c = 4 := by change β 0 (fold (tower k)) = 4; rw [h]; rfl
                      rw [this] at hu'_blk; rcases hu'_blk with h' | h' <;> exact absurd h' (by decide)
                    · have : fold c = 8 := by change β 0 (fold (tower k)) = 8; rw [h]; rfl
                      rw [this] at hu'_blk; rcases hu'_blk with h' | h' <;> exact absurd h' (by decide)
                    · have : fold c = 17 := by change β 0 (fold (tower k)) = 17; rw [h]; rfl
                      rw [this] at hu'_blk; rcases hu'_blk with h' | h' <;> exact absurd h' (by decide)
                    · have : fold c = 17 := by change β 0 (fold (tower k)) = 17; rw [h]; rfl
                      rw [this] at hu'_blk; rcases hu'_blk with h' | h' <;> exact absurd h' (by decide)
                  · -- `fold c = 2`, so `c = S ⬝ (S ⬝ S)`, and `u = S ⬝ x' ⬝ S ⬝ c` (0 steps by `steps_S_x_S_t1_eq`!).
                    have ec2 : c = S ⬝ (S ⬝ S) := shape2 hc_pure hfc2
                    have eu_eq : u = S ⬝ x' ⬝ S ⬝ c := by
                      rw [ec2] at hsx' ⊢
                      exact steps_S_x_S_t1_eq hu hsx'
                    -- Obtain `Steps x' (S ⬝ S ⬝ d)` for all three cases `fold x' ∈ {3, 6, 12}`.
                    obtain ⟨d, hxd⟩ : ∃ d, Steps x' (S ⬝ S ⬝ d) := by
                      rcases hx3612 with (h3 | h6) | h12
                      · exact ⟨S, by rw [shape3 hx' h3]; exact .refl _⟩
                      · rcases shape6 hx' h6 with e | e
                        · exact ⟨S ⬝ S, by rw [e]; exact .refl _⟩
                        · exact ⟨S ⬝ S, by rw [e]; exact .step (.S S S S) (.refl _)⟩
                      · obtain ⟨d₀, hwd₀⟩ := shape12 hx' h12
                        have hd₀ := (fold_wsteps hwd₀ hx').1.app_inv.2
                        obtain ⟨s', d', hst, hs', _⟩ :=
                          hnf2_conv hx' .S hd₀ (Convertible.of_wsteps hwd₀)
                        have hs'_p := (steps_pure hx' hst).app_inv.1.app_inv.2
                        have es' : s' = S := (fold_eq_zero hs'_p).mp (fold_conv hs'_p .S hs')
                        rw [es'] at hst
                        exact ⟨d', hst⟩
                    have hsz_x' : sz x' = sz d + 2 := lemma_SS_sz hx' hxd
                    have hsteps_xc : Steps (x' ⬝ c) (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (d ⬝ c)) := by
                      have h1 : Steps (x' ⬝ c) (S ⬝ S ⬝ d ⬝ c) := steps_left c hxd
                      have h2 : Step (S ⬝ S ⬝ d ⬝ c) (S ⬝ c ⬝ (d ⬝ c)) := .S S d c
                      rw [← ec2]
                      exact h1.trans (.step h2 (.refl _))
                    have eb' : S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' = S ⬝ (S ⬝ (S ⬝ S)) ⬝ (d ⬝ c) := by
                      rcases InfNF.steps_cmp hxq' hsteps_xc with h | h
                      · exact (InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h).symm
                      · exact InfNF.steps_from_hnf (.inr (.inr ⟨_, _, rfl⟩)) h
                    injection eb' with _ eb'd
                    -- Now `sz u' = sz d + 7 = sz u`, `rightEqBit c u = 1`, `rightEqBit c u' = 0`!
                    have hsz_eq : sz u' = sz u := by
                      rw [eu'b, eb'd, eu_eq, ec2]
                      show (sz d + (1 + (1 + 1))) + (1 + (1 + (1 + 1))) =
                        ((1 + sz x') + 1) + (1 + (1 + 1))
                      omega
                    have hbit_u : rightEqBit c u = 1 := by
                      rw [eu_eq]; simp [rightEqBit]
                    have hbit_u' : rightEqBit c u' = 0 := by
                      rw [eu'b]
                      have hne_c : S ⬝ c ≠ c := by
                        intro h
                        have := congrArg sz h
                        show False
                        have : sz (S ⬝ c) = 1 + sz c := rfl
                        omega
                      simp [rightEqBit, hne_c]
                    exact ih u' (by omega) hu' hcu'
            · injection eSc with _ ecSS
              have ecSS' : S ⬝ tower k = S ⬝ S := ecSS
              injection ecSS' with _ etkS
              cases k <;> cases etkS
        · -- Form 1: `a = um ⬝ c`, so `p = um`, `q = c ≠ S`, `x = S ⬝ S`, `fold um = 12`, `fold u' = 31`.
          rw [ea1] at epq
          injection epq with ep eq
          rw [← ep, ← eq] at hsx
          rw [← eq] at hxq
          have hx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
          have hy := (steps_pure (.app hx hc_pure) hxq).app_inv.2
          have hc_neS : c ≠ S := by change S ⬝ tower k ≠ S; intro h; cases h
          have ex : x = S ⬝ S := xq_SS_is_1 hx hc_pure hy hnx hc_neS hxq
          rw [ex] at hsx
          have hy₀_res : β 1 (fold y₀) = 12 ∧ β (fold y₀) (fold c) = 31 := by
            have h := hcert.1.2 (fold c) hfc_mem (fold y₀) (fold_lt hy₀)
            rw [eu'1] at hu'_blk
            rcases h with ⟨h1, h2⟩ | h3
            · rcases hu'_blk with h' | h'
              · exact absurd h' h1
              · exact absurd h' h2
            · exact h3
          have hum12 : fold um = 12 :=
            (fold_wsteps hsum.weak hum).2.symm.trans hy₀_res.1
          have hu31 : fold u = 31 := by
            have e1 := fold_conv hu ht hcu
            have e2 := fold_conv hu' ht hcu'
            have hu'31 : fold u' = 31 := by rw [eu'1]; exact hy₀_res.2
            omega
          have hsz_u' : sz u' + 2 = sz um + sz c := by
            rw [eu'1]; show (sz y₀ + sz c) + 2 = sz um + sz c; omega
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ um ⬝ c) with eu2 | neu2
          · exact hlt_ih hu' hcu' (by
              rw [eu2]; show sz u' < ((1 + (1 + 1)) + sz um) + sz c; omega)
          · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx neu2
            obtain ⟨e₀, l₀, eu₀l⟩ := step_app s0
            rcases last_root hsx eu₀l hu with ⟨u₀, eF', hsu₀⟩ | ⟨x', p', q', e', hsx', eF', hxq'⟩
            · -- Branch 1: `u = e₀ ⬝ c` and `Steps e₀ (S ⬝ (S ⬝ S) ⬝ um)`; apply `lemma_S_SS_sz`!
              injection eF' with eF1 eF2
              rw [← eF1] at hsu₀
              rw [← eF2] at eu₀l
              have he₀ : PureS e₀ := by rw [eu₀l] at hu; exact hu.app_inv.1
              have hsz_e₀ : sz um + 2 ≤ sz e₀ := lemma_S_SS_sz he₀ hsu₀
              exact hlt_ih hu' hcu' (by rw [eu₀l]; show sz u' < sz e₀ + sz c; omega)
            · -- Branch 2: `c = S ⬝ tower k = p' ⬝ q'`, so `p' = S`, `q' = tower k`, `fq = 1`, `fold x' = 6`.
              injection eF' with eF1 eF2
              have epq' : S ⬝ tower k = p' ⬝ q' := eF2
              injection epq' with ep' eq'
              rw [← ep', ← eq'] at hsx'
              rw [← eq', ← eF1] at hxq'
              have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
              have h31x : β (β (β 0 (fold x')) 0) (fold (tower k)) = 31 := by
                have ef := (fold_wsteps hsx'.weak hu).2
                rw [hu31] at ef
                exact ef
              have h212 : β (fold x') (fold (tower k)) = β 2 12 := by
                have ef := (fold_wsteps hxq'.weak (.app hx' htk_pure)).2.symm
                show β (fold x') (fold (tower k)) = β 2 12
                rw [← hum12]; exact ef
              have hres := hcert.2 (fold (tower k)) hfq_mem (fold x') (fold_lt hx')
              obtain ⟨hfq1, hx'6⟩ : fold (tower k) = 1 ∧ fold x' = 6 := by
                rcases hres with (h1 | h2) | h3
                · exact absurd h31x h1
                · exact absurd h212 h2
                · exact h3
              have etk : tower k = S ⬝ S := shape1 htk_pure hfq1
              rw [etk] at hxq'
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

/-- **Unified tower first-item obstruction**: for every `k : Nat` and all closed pure-`S` `t, v`,
`¬ Convertible t (S ⬝ (S ⬝ tower k ⬝ t) ⬝ v)`. -/
theorem no_S_S_tower_t_v : ∀ (k : Nat) {t v : Term}, PureS t → PureS v →
    ¬ Convertible t (S ⬝ (S ⬝ tower k ⬝ t) ⬝ v)
  | 0, _, _, ht, hv => no_S_S_SS_t_v ht hv
  | k + 1, _, _, ht, hv => no_S_S_tower_succ_t_v k ht hv

theorem iterS_succ_S : ∀ k : Nat, iterS (k + 1) S = tower k
  | 0 => rfl
  | k + 1 => by show S ⬝ iterS (k + 1) S = S ⬝ tower k; rw [iterS_succ_S k]

/-- **Universal `iterS k S` first-item obstruction (Wall 2 Headline)**: for every `k : Nat`
(`iterS 0 S = S`, `iterS 1 S = S ⬝ S`, `iterS 2 S = S ⬝ (S ⬝ S)`, ...) and all closed pure-`S`
`t, v` (normalizing or not, hnf-less or not),
`¬ Convertible t (S ⬝ (S ⬝ iterS k S ⬝ t) ⬝ v)`. -/
theorem no_S_S_iterS_S_t_v : ∀ (k : Nat) {t v : Term}, PureS t → PureS v →
    ¬ Convertible t (S ⬝ (S ⬝ iterS k S ⬝ t) ⬝ v)
  | 0, _, _, ht, hv => no_S_SSt_v ht hv
  | k + 1, _, _, ht, hv => by rw [iterS_succ_S k]; exact no_S_S_tower_t_v k ht hv

/-! ## Section 4: Block 14, Block 29, and Block 30 tower collapses (Wall 2) -/

/-- **Infinite tower-headed `HNF2` family obstruction**: for every `k : Nat` and every closed
pure-`S` `t`, `f = S ⬝ (S ⬝ S) ⬝ (S ⬝ iterS k S)` has no pointwise fixed point.
Simultaneously eliminates block `13` (`k = 0`), 3/4 of block `14` (`k = 1`), `(2, 4)` of
block `29` (`k = 2`), and all tower-headed `(2, 8)` / `(2, 17)` terms in block `30` (`k ≥ 3`). -/
theorem no_fp_S_SS_tower (k : Nat) {t : Term} (ht : PureS t) :
    ¬ Convertible (S ⬝ (S ⬝ S) ⬝ (S ⬝ iterS k S) ⬝ t) t := by
  have hk_pure : PureS (iterS k S) := by
    induction k with
    | zero => exact .S
    | succ m ih => exact .app .S ih
  intro hc
  have hs : WSteps (S ⬝ (S ⬝ S) ⬝ (S ⬝ iterS k S) ⬝ t)
      (S ⬝ (S ⬝ iterS k S ⬝ t) ⬝ (t ⬝ (S ⬝ iterS k S ⬝ t))) :=
    .step (.S (S ⬝ S) (S ⬝ iterS k S) t)
      (.step (.S S t (S ⬝ iterS k S ⬝ t)) (.refl _))
  exact no_S_S_iterS_S_t_v k ht (.app ht (.app (.app .S hk_pure) ht))
    (hc.symm.trans (Convertible.of_wsteps hs))

/-- Finite certificates for blocks `14` and `29`:
1. `β u v = 14 → (u, v) ∈ {(2, 2), (3, 1), (7, 0), (8, 0)}`.
2. `β 14 b = b → b = 31`.
3. `β u v = 29 → (u, v) ∈ {(2, 4), (2, 5), (2, 10)}`.
4. `β 29 b = b → b = 31`. -/
def blk14_29B : Bool :=
  (r38.all fun u => r38.all fun v =>
    (β u v != 14) || ((u == 2 && v == 2) || (u == 3 && v == 1) || (u == 7 && v == 0) || (u == 8 && v == 0))) &&
  (r38.all fun b => (β 14 b != b) || (b == 31)) &&
  (r38.all fun u => r38.all fun v =>
    (β u v != 29) || (u == 2 && (v == 4 || v == 5 || v == 10))) &&
  (r38.all fun b => (β 29 b != b) || (b == 31))

theorem blk14_29B_eq : blk14_29B = true := by decide +kernel

/-- **Sharp collapse of Block 14 (3 of 4 decompositions unconditionally eliminated)**:
any closed pure-`S` fixed point `f ⬝ t =_β t` with `fold f = 14` must have the exact unique
literal `f = S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S` (`(8, 0)`) and `fold t = 31`. -/
theorem block14_exact {f t : Term} (hf : PureS f) (ht : PureS t) (h14 : fold f = 14)
    (hc : Convertible (f ⬝ t) t) :
    f = S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S ∧ fold t = 31 := by
  have hb := blk14_29B_eq
  simp only [blk14_29B, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  have ht31 : fold t = 31 := by
    have ef : β 14 (fold t) = fold t := by rw [← h14]; exact fold_conv (.app hf ht) ht hc
    exact (hb.1.1.2 (fold t) (fold_lt ht)).resolve_left (fun hn => hn ef)
  refine ⟨?_, ht31⟩
  cases hf with
  | S => exact absurd h14 (by decide)
  | @app u v hu hv =>
    have hpair := (hb.1.1.1 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn h14)
    rcases hpair with ((⟨eu, ev⟩ | ⟨eu, ev⟩) | ⟨eu, ev⟩) | ⟨eu, ev⟩
    · exfalso
      rw [shape2 hu eu, shape2 hv ev] at hc
      exact no_fp_S_SS_tower 1 ht hc
    · exfalso
      rw [shape3 hu eu, shape1 hv ev] at hc
      have hs : WSteps (S ⬝ S ⬝ S ⬝ (S ⬝ S)) (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) :=
        .step (.S S S (S ⬝ S)) (.refl _)
      exact no_fp_S_SS_tower 1 ht ((Convertible.of_wsteps (WSteps.left t hs)).symm.trans hc)
    · exfalso
      rw [shape7 hu eu, (fold_eq_zero hv).mp ev] at hc
      have hs : WSteps (S ⬝ (S ⬝ S) ⬝ S ⬝ S) (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) :=
        .step (.S (S ⬝ S) S S) (.step (.S S S (S ⬝ S)) (.refl _))
      exact no_fp_S_SS_tower 1 ht ((Convertible.of_wsteps (WSteps.left t hs)).symm.trans hc)
    · rw [shape8 hu eu, (fold_eq_zero hv).mp ev]

/-- **Sharp collapse of Block 29 (`(2, 4)` unconditionally eliminated)**:
any closed pure-`S` fixed point `f ⬝ t =_β t` with `fold f = 29` must have `fold t = 31` and
either `f = S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S))` or `f = S ⬝ (S ⬝ S) ⬝ (S ⬝ x)` with
`fold x = 6 ∨ fold x = 12`. -/
theorem block29_exact {f t : Term} (hf : PureS f) (ht : PureS t) (h29 : fold f = 29)
    (hc : Convertible (f ⬝ t) t) :
    fold t = 31 ∧
      (f = S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S)) ∨
        ∃ x, PureS x ∧ f = S ⬝ (S ⬝ S) ⬝ (S ⬝ x) ∧ (fold x = 6 ∨ fold x = 12)) := by
  have hb := blk14_29B_eq
  simp only [blk14_29B, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  have ht31 : fold t = 31 := by
    have ef : β 29 (fold t) = fold t := by rw [← h29]; exact fold_conv (.app hf ht) ht hc
    exact (hb.2 (fold t) (fold_lt ht)).resolve_left (fun hn => hn ef)
  refine ⟨ht31, ?_⟩
  cases hf with
  | S => exact absurd h29 (by decide)
  | @app u v hu hv =>
    obtain ⟨eu, hv_cases⟩ := (hb.1.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn h29)
    have eu2 : u = S ⬝ (S ⬝ S) := shape2 hu eu
    rcases hv_cases with (ev4 | ev5) | ev10
    · exfalso
      rw [eu2, shape4 hv ev4] at hc
      exact no_fp_S_SS_tower 2 ht hc
    · exact .inl (by rw [eu2, shape5 hv ev5])
    · have hb25 := blk25B_eq
      simp only [blk25B, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
        bne_iff_ne, ne_eq, beq_iff_eq] at hb25
      cases hv with
      | S => exact absurd ev10 (by decide)
      | @app a x ha hx =>
        obtain ⟨ea, ex⟩ := (hb25.1.2 (fold a) (fold_lt ha) (fold x) (fold_lt hx)).resolve_left
          (fun hn => hn ev10)
        exact .inr ⟨x, hx, by rw [eu2, (fold_eq_zero ha).mp ea], ex⟩

/-! ## Section 5: Wall 1 expansion — Block 12 `y = 3` (`deadSSYBlocks10`) -/

/-- For `f →* S ⬝ S ⬝ y` with `fold y = 3` (`y = S ⬝ S ⬝ S`), `f ⬝ t →* S ⬝ t ⬝ (S ⬝ t ⬝ (S ⬝ t))`,
so `f` has no pointwise fixed point (via `Ncfp.ncfp_holes`). -/
theorem no_fp_SS_y3 {f y t : Term} (hy : PureS y) (ht : PureS t)
    (hfy : WSteps f (S ⬝ S ⬝ y)) (h3 : fold y = 3) : ¬ Convertible (f ⬝ t) t := by
  rw [shape3 hy h3] at hfy
  intro hc
  have h1 : Convertible t (S ⬝ t ⬝ (S ⬝ t ⬝ (S ⬝ t))) :=
    hc.symm.trans (Convertible.of_wsteps
      ((WSteps.left t hfy).trans
        ((WSteps.single (.S S (S ⬝ S ⬝ S) t)).trans
          (WSteps.right (S ⬝ t) (WSteps.single (.S S S t))))))
  have hE : HCtx (.app (.app .s .hole) (.app (.app .s .hole) (.app .s .hole))) :=
    .two .hole (.two .hole (.one .hole))
  exact ncfp_holes ht hE (fun h => by cases h) h1

/-- Expanded 10 unconditionally dead `y`-blocks for `f →* S ⬝ S ⬝ y` (`3` plus `deadSSYBlocks`). -/
def deadSSYBlocks10 : List Nat := 3 :: deadSSYBlocks

theorem no_fp_SS_dead_y_blocks10 {f y t : Term} (hy : PureS y) (ht : PureS t)
    (hfy : WSteps f (S ⬝ S ⬝ y)) (hb : fold y ∈ deadSSYBlocks10) : ¬ Convertible (f ⬝ t) t := by
  rcases List.mem_cons.mp hb with h3 | hrest
  · exact no_fp_SS_y3 hy ht hfy h3
  · exact no_fp_SS_dead_y_blocks hy ht hfy hrest

/-! ## Section 6: Wall 3 structural spine for literal bottom-only blocks `16` and `24` -/

/-- Finite check: `β 16 b = b → b = 36` and `β 24 b = b → b = 36`. -/
def blk16_24BotB : Bool :=
  (r38.all fun b => (β 16 b != b) || (b == 36)) &&
  (r38.all fun b => (β 24 b != b) || (b == 36))

theorem blk16_24BotB_eq : blk16_24BotB = true := by decide +kernel

/-- **Wall 3 Spine Characterization for Block 16 (`S (S S S) S`)**:
any closed pure-`S` fixed point `f ⬝ t =_β t` with `fold f = 16` satisfies `f = S ⬝ (S ⬝ S ⬝ S) ⬝ S`,
`fold t = 36`, and for every `u =_β t`, `FirstStable u f₁ w₁` yields `f₁ =_β t ⬝ (S ⬝ t)`,
`w₁ =_β (S ⬝ t) ⬝ (S ⬝ t)`, and `FirstStable f₁ f₂ w₂` yields `f₂ =_β t` and `w₂ = S ⬝ t'`
with `t' =_β t`. -/
theorem block16_spine {f t u : Term} (hf : PureS f) (ht : PureS t) (hu : PureS u)
    (h16 : fold f = 16) (hc : Convertible (f ⬝ t) t) (hcu : Convertible u t) :
    f = S ⬝ (S ⬝ S ⬝ S) ⬝ S ∧ fold t = 36 ∧
      ∃ f₁ w₁ f₂ t', PureS f₁ ∧ PureS w₁ ∧ PureS f₂ ∧ PureS t' ∧
        FirstStable u f₁ w₁ ∧ FirstStable f₁ f₂ (S ⬝ t') ∧
        Convertible f₁ (t ⬝ (S ⬝ t)) ∧ Convertible w₁ ((S ⬝ t) ⬝ (S ⬝ t)) ∧
        Convertible f₂ t ∧ Convertible t' t := by
  have hb := blk16_24BotB_eq
  simp only [blk16_24BotB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  have ef : f = S ⬝ (S ⬝ S ⬝ S) ⬝ S := shape16 hf h16
  have ht36 : fold t = 36 := by
    have e : β 16 (fold t) = fold t := by rw [← h16]; exact fold_conv (.app hf ht) ht hc
    exact (hb.1 (fold t) (fold_lt ht)).resolve_left (fun hn => hn e)
  have hu36 : fold u = 36 := (fold_conv hu ht hcu).trans ht36
  have hred : WSteps (f ⬝ t) ((t ⬝ (S ⬝ t)) ⬝ ((S ⬝ t) ⬝ (S ⬝ t))) := by
    rw [ef]
    exact .step (.S (S ⬝ S ⬝ S) S t)
      (.step (.left (S ⬝ t) (.S S S t))
        (.step (.S t (S ⬝ t) (S ⬝ t)) (.refl _)))
  have h1 : Convertible u ((t ⬝ (S ⬝ t)) ⬝ ((S ⬝ t) ⬝ (S ⬝ t))) :=
    (hcu.trans hc.symm).trans (Convertible.of_wsteps hred)
  have htSt36 : fold (t ⬝ (S ⬝ t)) = 36 := by
    show β (fold t) (β 0 (fold t)) = 36; rw [ht36]; rfl
  obtain ⟨f₁, w₁, hF₁⟩ := firstStable_exists hu hu36
  have hp1 := steps_pure hu hF₁.1
  have hf₁ := hp1.app_inv.1
  have hw₁ := hp1.app_inv.2
  obtain ⟨cw₁, cf₁⟩ := lemma_T hu (.app (.app ht (.app .S ht)) (.app (.app .S ht) (.app .S ht)))
    h1 hF₁.1 hF₁.2.1 (.refl _) htSt36
  obtain ⟨f₂, w₂, hF₂⟩ := firstStable_exists hf₁ hF₁.2.1
  have hp2 := steps_pure hf₁ hF₂.1
  have hf₂ := hp2.app_inv.1
  have hw₂ := hp2.app_inv.2
  obtain ⟨cw₂, cf₂⟩ := lemma_T hf₁ (.app ht (.app .S ht)) cf₁ hF₂.1 hF₂.2.1 (.refl _) ht36
  obtain ⟨t', ew₂, ct'⟩ := hnf1_conv hw₂ ht cw₂
  have ht' : PureS t' := by rw [ew₂] at hw₂; exact hw₂.app_inv.2
  rw [ew₂] at hF₂
  exact ⟨ef, ht36, f₁, w₁, f₂, t', hf₁, hw₁, hf₂, ht', hF₁, hF₂, cf₁, cw₁, cf₂, ct'⟩

/-- **Wall 3 Spine Characterization for Block 24 (`S (S S S) (S S)`)**:
any closed pure-`S` fixed point `f ⬝ t =_β t` with `fold f = 24` satisfies `f = S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S)`,
`fold t = 36`, and for every `u =_β t`, `FirstStable u f₁ w₁` yields `f₁ =_β t ⬝ (S ⬝ S ⬝ t)`,
`w₁ =_β (S ⬝ t) ⬝ (S ⬝ S ⬝ t)`, and `FirstStable f₁ f₂ w₂` yields `f₂ =_β t` and
`w₂ =_β S ⬝ S ⬝ t`. -/
theorem block24_spine {f t u : Term} (hf : PureS f) (ht : PureS t) (hu : PureS u)
    (h24 : fold f = 24) (hc : Convertible (f ⬝ t) t) (hcu : Convertible u t) :
    f = S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S) ∧ fold t = 36 ∧
      ∃ f₁ w₁ f₂ w₂, PureS f₁ ∧ PureS w₁ ∧ PureS f₂ ∧ PureS w₂ ∧
        FirstStable u f₁ w₁ ∧ FirstStable f₁ f₂ w₂ ∧
        Convertible f₁ (t ⬝ (S ⬝ S ⬝ t)) ∧ Convertible w₁ ((S ⬝ t) ⬝ (S ⬝ S ⬝ t)) ∧
        Convertible f₂ t ∧ Convertible w₂ (S ⬝ S ⬝ t) := by
  have hb := blk16_24BotB_eq
  simp only [blk16_24BotB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  have ef : f = S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S) := shape24 hf h24
  have ht36 : fold t = 36 := by
    have e : β 24 (fold t) = fold t := by rw [← h24]; exact fold_conv (.app hf ht) ht hc
    exact (hb.2 (fold t) (fold_lt ht)).resolve_left (fun hn => hn e)
  have hu36 : fold u = 36 := (fold_conv hu ht hcu).trans ht36
  have hred : WSteps (f ⬝ t) ((t ⬝ (S ⬝ S ⬝ t)) ⬝ ((S ⬝ t) ⬝ (S ⬝ S ⬝ t))) := by
    rw [ef]
    exact .step (.S (S ⬝ S ⬝ S) (S ⬝ S) t)
      (.step (.left (S ⬝ S ⬝ t) (.S S S t))
        (.step (.S t (S ⬝ t) (S ⬝ S ⬝ t)) (.refl _)))
  have h1 : Convertible u ((t ⬝ (S ⬝ S ⬝ t)) ⬝ ((S ⬝ t) ⬝ (S ⬝ S ⬝ t))) :=
    (hcu.trans hc.symm).trans (Convertible.of_wsteps hred)
  have htSSt36 : fold (t ⬝ (S ⬝ S ⬝ t)) = 36 := by
    show β (fold t) (β 1 (fold t)) = 36; rw [ht36]; rfl
  obtain ⟨f₁, w₁, hF₁⟩ := firstStable_exists hu hu36
  have hp1 := steps_pure hu hF₁.1
  have hf₁ := hp1.app_inv.1
  have hw₁ := hp1.app_inv.2
  obtain ⟨cw₁, cf₁⟩ := lemma_T hu
    (.app (.app ht (.app (.app .S .S) ht)) (.app (.app .S ht) (.app (.app .S .S) ht)))
    h1 hF₁.1 hF₁.2.1 (.refl _) htSSt36
  obtain ⟨f₂, w₂, hF₂⟩ := firstStable_exists hf₁ hF₁.2.1
  have hp2 := steps_pure hf₁ hF₂.1
  have hf₂ := hp2.app_inv.1
  have hw₂ := hp2.app_inv.2
  obtain ⟨cw₂, cf₂⟩ := lemma_T hf₁ (.app ht (.app (.app .S .S) ht)) cf₁ hF₂.1 hF₂.2.1 (.refl _) ht36
  exact ⟨ef, ht36, f₁, w₁, f₂, w₂, hf₁, hw₁, hf₂, hw₂, hF₁, hF₂, cf₁, cw₁, cf₂, cw₂⟩

end A6Walls
