import Ski.PointwiseFixedPoint
open Term

/-!
# A6 Frontier: Closing `S (S^k t) v`, `S (S S t) v`, Block 13, and Normalizing Block 25

This module extends `Ski.PointwiseFixedPoint` (PR #190) further into the remaining A6 frontier
(`f ⬝ t =_β t` for closed pure-`S` `f, t` with `fold t ∈ {25, 31, 36}`):

1. **Iterated-`S` first-item obstruction (`no_S_iterS_t_v`)**:
   For every `k : Nat` and every closed pure-`S` `t, v` (normalizing or not, hnf-less or not),
   `¬ Convertible t (S ⬝ (iterS (k + 1) t) ⬝ v)`, generalizing `PointwiseFixedPoint.no_S_St_v`.

2. **Unconditional `S (S S t) v` obstruction (`no_S_SSt_v`) and Block 13 (`no_fp_block13`)**:
   * `no_S_SSt_v`: for every closed pure-`S` `t, v` (normalizing or not, hnf-less or not),
     `¬ Convertible t (S ⬝ (S ⬝ S ⬝ t) ⬝ v)`.
   * `shape13`: `fold f = 13 → f = S ⬝ (S ⬝ S) ⬝ (S ⬝ S)`.
   * `no_fp_block13`: no `f` of block `13` has a pointwise fixed point `t` (14th unconditionally
     dead `f`-block, `no_fp_of_dead_f_block14`).

3. **Sharp collapse of `fold t = 25` and normalizing-`f` classification**:
   * `no_fp_S_blk12_acyclic`: for `x` of block `12` with `WSteps x (S ⬝ S ⬝ c)`, if
     `0 < rRank (fold c)` (20 of 38 blocks of `c`, including non-normalizing `c`),
     then `¬ Convertible (S ⬝ x ⬝ t) t`.
   * `block25_exact`: any A6 fixed point with `fold t = 25` must have `fold f = 10` with
     `f = S ⬝ x`, `fold x = 12`, `WSteps x (S ⬝ S ⬝ c)`, `¬ Normalizing c`, and
     `fold c ∈ blk17SCC` (combining `no_fp_S_blk12_acyclic` for the 20 acyclic blocks with
     `tower_of_fold` + `tower_normalizing` for block `17`).
   * `no_norm_fp_block25` and `norm_fp_restricts_t`: **no normalizing closed pure-`S` `f`** has
     a fixed point with `fold t = 25`; hence for every normalizing `f`, any fixed point `t`
     satisfies `fold t = 31 ∨ fold t = 36` (**36 of 38 `t`-blocks eliminated**; all HNF fixed
     points of normalizing `f` collapse to the single block `fold t = 31`).

4. **Diagonal self-application (`no_self_app_of_hnf`)**:
   No closed pure-`S` `p` with an HNF satisfies `Convertible (p ⬝ p) p`.

What remains open (not proved here):
* `fold t = 25` with `f = S ⬝ x`, `WSteps x (S ⬝ S ⬝ c)`, non-normalizing `c`, `fold c ∈ blk17SCC`,
* `fold t = 31` with `fold f ∈ {9, 12, 14, 15, 18, 21, 22, 27, 28, 29, 30}` (where `9, 18, 27, 28`
  require non-normalizing `f`),
* `fold t = 36` (hnf-less `t`) with `fold f ∈ botOnlyBlocks` (including hnf-less `p ⬝ p =_β p`).
-/

namespace A6Frontier
open HnfS HeadRec Conv Ncfp PointwiseFixedPoint
open BExp (shape1 shape3 shape6 shape12 tower tower_of_fold tower_pure)

/-! ## Section 1: Iterated-`S` first-item obstruction `t =_β S (S^{k+1} t) v` -/

/-- Repeated `hnf1_conv`: if `a =_β iterS k t`, then `a = iterS k u'` with `u' =_β t`. -/
theorem hnf1_iterS_conv : ∀ (k : Nat) {a t : Term}, PureS a → PureS t →
    Convertible a (iterS k t) → ∃ u', PureS u' ∧ a = iterS k u' ∧ Convertible u' t
  | 0, _, _, ha, _, hc => ⟨_, ha, rfl, hc⟩
  | k + 1, a, t, ha, ht, hc => by
    have hiter : PureS (iterS k t) := by
      clear hc ha a
      induction k with
      | zero => exact ht
      | succ k ih => exact .app .S ih
    obtain ⟨a', ea, hca'⟩ := hnf1_conv ha hiter hc
    rw [ea] at ha
    obtain ⟨u', hu', ea', hcu'⟩ := hnf1_iterS_conv k ha.app_inv.2 ht hca'
    exact ⟨u', hu', by rw [ea, ea']; rfl, hcu'⟩

theorem sz_iterS : ∀ (k : Nat) (t : Term), sz (iterS k t) = k + sz t
  | 0, t => by simp [iterS]
  | k + 1, t => by
    show 1 + sz (iterS k t) = (k + 1) + sz t
    rw [sz_iterS k t]
    omega

/-- **General iterated-`S` first-item obstruction**: for every `k : Nat` and every closed
pure-`S` `t, v` (normalizing or not, hnf-less or not), `¬ Convertible t (S ⬝ (iterS (k + 1) t) ⬝ v)`. -/
theorem no_S_iterS_t_v : ∀ (k : Nat) {t v : Term}, PureS t → PureS v →
    ¬ Convertible t (S ⬝ (iterS (k + 1) t) ⬝ v)
  | 0, _, _, ht, hv => no_S_St_v ht hv
  | k + 1, t, v, ht, hv => by
    intro hfp
    have hiter_pure : ∀ m : Nat, PureS (iterS m t) := by
      intro m; induction m with
      | zero => exact ht
      | succ m ih => exact .app .S ih
    have ht_ne_S : t ≠ S := by
      intro e
      rw [e] at hfp
      have hiter_S : PureS (iterS (k + 2) S) := by rw [← e]; exact hiter_pure (k + 2)
      obtain ⟨_, _, hs, _, _⟩ := hnf2_conv .S hiter_S hv hfp
      have := InfNF.steps_from_hnf (.inl rfl) hs
      cases this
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
      have h2 : Convertible u (S ⬝ (iterS (k + 2) t) ⬝ v) := hcu.trans hfp
      obtain ⟨a, b, hs, hca, _⟩ := hnf2_conv hu (hiter_pure (k + 2)) hv h2
      have ha := (steps_pure hu hs).app_inv.1.app_inv.2
      obtain ⟨u', hu', ea, hcu'⟩ := hnf1_iterS_conv (k + 2) ha ht hca
      rw [ea] at hs
      have hu'neS : u' ≠ S := by
        intro e; rw [e] at hcu'
        have e0 := fold_conv .S ht hcu'
        exact ht_ne_S ((fold_eq_zero ht).mp e0.symm)
      rcases Decidable.em (u = S ⬝ iterS (k + 2) u' ⬝ b) with eu | neu
      · have hlt : sz u' < sz u := by
          rw [eu]
          have h1 : sz (S ⬝ iterS (k + 2) u' ⬝ b) = (1 + sz (iterS (k + 2) u')) + sz b := rfl
          rw [sz_iterS] at h1
          have := sz_pos b
          omega
        exact ih u' (by omega) hu' hcu'
      · obtain ⟨y, _, _, hTD⟩ := lemma_TD hu (plus_of_steps_ne hs neu)
        rcases hTD with ⟨um, eum, _⟩ | ⟨x, p, q, hsx, hnx, epq, hxq⟩
        · have hlt : sz u' < sz u := by
            rw [eum]
            have h1 : sz (um ⬝ iterS (k + 2) u') = sz um + sz (iterS (k + 2) u') := rfl
            rw [sz_iterS] at h1
            have := sz_pos um
            omega
          exact ih u' (by omega) hu' hcu'
        · -- `S ⬝ iterS (k + 1) u' = p ⬝ q`, so `p = S` and `q = iterS (k + 1) u' = S ⬝ iterS k u'`.
          injection epq with ep eq
          rw [← ep] at hsx
          rw [← eq] at hsx hxq
          have hpx := steps_pure hu hsx
          have hx := hpx.app_inv.1.app_inv.1.app_inv.2
          have hq : PureS (iterS (k + 1) u') := by
            clear hxq hsx hpx; induction (k + 1) with
            | zero => exact hu'
            | succ m ihm => exact .app .S ihm
          have hy := (steps_pure (.app hx hq) hxq).app_inv.2
          have hqneS : iterS (k + 1) u' ≠ S := by intro h; cases h
          have ex : x = S ⬝ S := xq_SS_is_1 hx hq hy hnx hqneS hxq
          rw [ex] at hsx
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ S ⬝ iterS (k + 1) u') with eu2 | neu2
          · have hlt : sz u' < sz u := by
              rw [eu2]
              have h1 : sz (S ⬝ (S ⬝ S) ⬝ S ⬝ iterS (k + 1) u') =
                  ((1 + (1 + 1)) + 1) + sz (iterS (k + 1) u') := rfl
              rw [sz_iterS] at h1
              omega
            exact ih u' (by omega) hu' hcu'
          · obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
            rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', _, eiter⟩ | ⟨b', _, eS⟩
            · -- `S ⬝ iterS k u' = b' ⬝ S`, so `iterS k u' = S`, contradicting `u' ≠ S`.
              injection eiter with _ ek
              cases k with
              | zero => exact hu'neS ek
              | succ k' => cases ek
            · cases eS

/-! ## Section 2: Unconditional `S (S S t) v` obstruction and Block 13 -/

/-- Exact literal shapes of blocks `4`, `13`, and `15`. -/
def blk4_13_15B : Bool :=
  (r38.all fun u => r38.all fun v => (β u v != 4) || (u == 0 && v == 2)) &&
  (r38.all fun u => r38.all fun v => (β u v != 13) || (u == 2 && v == 1)) &&
  (r38.all fun u => r38.all fun v => (β u v != 15) || (u == 4 && v == 0)) &&
  (r38.all fun u => r38.all fun v => (β u v != 2) || (u == 0 && v == 1))

theorem blk4_13_15B_eq : blk4_13_15B = true := by decide +kernel

theorem shape2 {f : Term} (hf : PureS f) (h2 : fold f = 2) : f = S ⬝ (S ⬝ S) := by
  have hb := blk4_13_15B_eq
  simp only [blk4_13_15B, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases hf with
  | S => cases h2
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ := (hb.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn h2)
    rw [(fold_eq_zero hu).mp eu, shape1 hv ev]

theorem shape4 {f : Term} (hf : PureS f) (h4 : fold f = 4) : f = S ⬝ (S ⬝ (S ⬝ S)) := by
  have hb := blk4_13_15B_eq
  simp only [blk4_13_15B, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases hf with
  | S => cases h4
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ := (hb.1.1.1 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn h4)
    rw [(fold_eq_zero hu).mp eu, shape2 hv ev]

theorem shape13 {f : Term} (hf : PureS f) (h13 : fold f = 13) : f = S ⬝ (S ⬝ S) ⬝ (S ⬝ S) := by
  have hb := blk4_13_15B_eq
  simp only [blk4_13_15B, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases hf with
  | S => cases h13
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ := (hb.1.1.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn h13)
    rw [shape2 hu eu, shape1 hv ev]

theorem shape15 {f : Term} (hf : PureS f) (h15 : fold f = 15) : f = S ⬝ (S ⬝ (S ⬝ S)) ⬝ S := by
  have hb := blk4_13_15B_eq
  simp only [blk4_13_15B, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases hf with
  | S => cases h15
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ := (hb.1.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn h15)
    rw [shape4 hu eu, (fold_eq_zero hv).mp ev]

/-- Finite certificates for `no_S_SSt_v`:
1. `β (β 0 (β 1 b)) v = b` implies `b ∈ {23, 25, 26, 32}`.
2. No `β 1 y` lies in `{23, 25, 26, 32}`.
3. For `b ∈ {23, 25, 26, 32}`, `β 13 b = 25`.
4. `β (β (β 0 x) 0) 0 = 25` implies `x = 4 ∨ x = 15`. -/
def sSStvB : Bool :=
  (r38.all fun b => r38.all fun v =>
    (β (β 0 (β 1 b)) v != b) || (b == 23 || b == 25 || b == 26 || b == 32)) &&
  (r38.all fun y =>
    let b := β 1 y
    b != 23 && b != 25 && b != 26 && b != 32) &&
  ([23, 25, 26, 32].all fun b => β 13 b == 25) &&
  (r38.all fun x => (β (β (β 0 x) 0) 0 != 25) || (x == 4 || x == 15))

theorem sSStvB_eq : sSStvB = true := by decide +kernel

theorem fold_of_S_SSt_v {t v : Term} (ht : PureS t) (hv : PureS v)
    (hc : Convertible t (S ⬝ (S ⬝ S ⬝ t) ⬝ v)) :
    fold t = 23 ∨ fold t = 25 ∨ fold t = 26 ∨ fold t = 32 := by
  have ef : fold t = β (β 0 (β 1 (fold t))) (fold v) :=
    fold_conv ht (.app (.app .S (.app (.app .S .S) ht)) hv) hc
  have h := sSStvB_eq
  simp only [sSStvB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at h
  have h1 := (h.1.1.1 (fold t) (fold_lt ht) (fold v) (fold_lt hv)).resolve_left (fun hn => hn ef.symm)
  rcases h1 with ((h1 | h1) | h1) | h1
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr (.inl h1))
  · exact .inr (.inr (.inr h1))

theorem beta1_not_sSStv {y : Term} (hy : PureS y) :
    β 1 (fold y) ≠ 23 ∧ β 1 (fold y) ≠ 25 ∧ β 1 (fold y) ≠ 26 ∧ β 1 (fold y) ≠ 32 := by
  have h := sSStvB_eq
  simp only [sSStvB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne,
    ne_eq] at h
  have h1 := h.1.1.2 (fold y) (fold_lt hy)
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

theorem beta13_of_sSStv {b : Nat} (hb : b = 23 ∨ b = 25 ∨ b = 26 ∨ b = 32) : β 13 b = 25 := by
  rcases hb with rfl | rfl | rfl | rfl <;> decide

theorem fold_S_x_S_S_25 {x : Term} (hx : PureS x) (h25 : β (β (β 0 (fold x)) 0) 0 = 25) :
    fold x = 4 ∨ fold x = 15 := by
  have h := sSStvB_eq
  simp only [sSStvB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at h
  exact (h.2 (fold x) (fold_lt hx)).resolve_left (fun hn => hn h25)

/-- **Unconditional `S (S S t) v` obstruction**: for every closed pure-`S` `t` and every closed
pure-`S` `v` (normalizing or not, hnf-less or not), `¬ Convertible t (S ⬝ (S ⬝ S ⬝ t) ⬝ v)`. -/
theorem no_S_SSt_v {t v : Term} (ht : PureS t) (hv : PureS v) :
    ¬ Convertible t (S ⬝ (S ⬝ S ⬝ t) ⬝ v) := by
  intro hfp
  have ht_blk := fold_of_S_SSt_v ht hv hfp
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
    have h2 : Convertible u (S ⬝ (S ⬝ S ⬝ t) ⬝ v) := hcu.trans hfp
    obtain ⟨a, b, hs, hca, _⟩ := hnf2_conv hu (.app (.app .S .S) ht) hv h2
    have ha := (steps_pure hu hs).app_inv.1.app_inv.2
    obtain ⟨c, u', hsa, hcc, hcu'⟩ := hnf2_conv ha .S ht hca
    have hpa := steps_pure ha hsa
    have hc := hpa.app_inv.1.app_inv.2
    have hu' := hpa.app_inv.2
    have ec : c = S := (fold_eq_zero hc).mp (fold_conv hc .S hcc)
    rw [ec] at hsa
    have hsz_a : sz a = sz u' + 2 := lemma_SS_sz ha hsa
    have hu'_blk : fold u' = 23 ∨ fold u' = 25 ∨ fold u' = 26 ∨ fold u' = 32 := by
      rw [fold_conv hu' ht hcu']; exact ht_blk
    have hu'neS : u' ≠ S := by
      intro e; rw [e] at hu'_blk
      rcases hu'_blk with h | h | h | h <;> exact absurd h (by decide)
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
      · -- Case (B): `a = p ⬝ q` with `Steps a (S ⬝ S ⬝ u')`; apply `lemma_SS`.
        obtain ⟨c₀, k, ea, eu'⟩ := lemma_SS (sz a) a u' (Nat.le_refl _) ha hsa
        cases k with
        | succ k' =>
          -- `a = appS k' (S ⬝ S ⬝ c₀) ⬝ S`, so `q = S` and `p = appS k' (S ⬝ S ⬝ c₀)`.
          rw [ea] at epq
          injection epq with ep eq
          rw [← eq] at hsx hxq
          have hsz_p : sz p = sz u' + 1 := by
            have h1 : sz a = sz p + 1 := by rw [ea, ← ep]; rfl
            omega
          rcases Decidable.em (u = S ⬝ x ⬝ p ⬝ S) with eu2 | neu2
          · have hlt : sz u' < sz u := by
              rw [eu2]
              have h1 : sz (S ⬝ x ⬝ p ⬝ S) = ((1 + sz x) + sz p) + 1 := rfl
              have := sz_pos x
              omega
            exact ih u' (by omega) hu' hcu'
          · -- Strip trailing atom `S` via `last_root`.
            obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsx neu2
            obtain ⟨e₀, l₀, eu₀l⟩ := step_app s0
            rcases last_root hsx eu₀l hu with ⟨u₀, eF', hsu₀⟩ | ⟨_, _, _, _, _, eS', _⟩
            · injection eF' with eF1 eF2
              rw [← eF1] at hsu₀
              rw [← eF2] at eu₀l
              have hu₀ : PureS e₀ := by rw [eu₀l] at hu; exact hu.app_inv.1
              rcases Decidable.em (e₀ = S ⬝ x ⬝ p) with e0 | ne0
              · have hlt : sz u' < sz u := by
                  rw [eu₀l, e0]
                  have h1 : sz (S ⬝ x ⬝ p ⬝ S) = ((1 + sz x) + sz p) + 1 := rfl
                  have := sz_pos x
                  omega
                exact ih u' (by omega) hu' hcu'
              · -- Apply `lemma_TD` to `Plus e₀ (S ⬝ x ⬝ p)`.
                obtain ⟨y', ep', _, hTD2⟩ := lemma_TD hu₀ (plus_of_steps_ne hsu₀ ne0)
                rcases hTD2 with ⟨um', eum', hss⟩ | ⟨_, _, _, _, _, _, _⟩
                · have hum' : PureS um' := by rw [eum'] at hu₀; exact hu₀.app_inv.1
                  have hsz_um' := lemma_SS_sz hum' hss
                  have hlt : sz u' < sz u := by
                    rw [eu₀l, eum']
                    have h1 : sz (um' ⬝ x ⬝ S) = (sz um' + sz x) + 1 := rfl
                    have h2 : sz p = sz y' + sz x := by rw [ep']; rfl
                    omega
                  exact ih u' (by omega) hu' hcu'
                · -- Case (B2): `p = y' ⬝ x`, and `p = appS k' (S ⬝ S ⬝ c₀)`.
                  cases k' with
                  | zero =>
                    -- `S ⬝ S ⬝ c₀ = y' ⬝ x`, so `c₀ = x`, hence `u' = x ⬝ S` has `fold u' = β 1 (fold y)`.
                    have epx : S ⬝ S ⬝ c₀ = y' ⬝ x := ep.trans ep'
                    injection epx with _ ecx
                    rw [ecx] at eu'
                    have hpx := (steps_pure hu hsx).app_inv.1.app_inv.1.app_inv.2
                    have hy := (steps_pure (.app hpx .S) hxq).app_inv.2
                    have ef : fold u' = β 1 (fold y) := by
                      rw [eu']
                      exact (fold_wsteps hxq.weak (.app hpx .S)).2.symm
                    have hnot := beta1_not_sSStv hy
                    rw [ef] at hu'_blk
                    rcases hu'_blk with h | h | h | h
                    · exact hnot.1 h
                    · exact hnot.2.1 h
                    · exact hnot.2.2.1 h
                    · exact hnot.2.2.2 h
                  | succ k'' =>
                    -- `appS k'' (S ⬝ S ⬝ c₀) ⬝ S = y' ⬝ x`, so `x = S`, contradicting `hnx`.
                    have epx : appS k'' (S ⬝ S ⬝ c₀) ⬝ S = y' ⬝ x := ep.trans ep'
                    injection epx with _ exS
                    exact hnx exS.symm
            · injection eS' with _ eS''
              cases eS''
        | zero =>
          -- `k = 0`: `a = S ⬝ S ⬝ u'`, so `p = S ⬝ S`, `q = u'`, and `x = S ⬝ S`.
          rw [ea] at epq
          have eu'0 : u' = c₀ := eu'
          rw [← eu'0] at epq
          injection epq with ep eq
          rw [← ep] at hsx
          rw [← eq] at hsx hxq
          have hpx := steps_pure hu hsx
          have hx := hpx.app_inv.1.app_inv.1.app_inv.2
          have hy := (steps_pure (.app hx hu') hxq).app_inv.2
          have ex : x = S ⬝ S := xq_SS_is_1 hx hu' hy hnx hu'neS hxq
          rw [ex] at hsx
          -- Now `Steps u (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ u')`, forcing `fold u = fold u' = 25`.
          have hu25 : fold u = 25 := by
            have ef : fold (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ u') = fold u := (fold_wsteps hsx.weak hu).2
            rw [← ef]
            exact beta13_of_sSStv hu'_blk
          have hu'25 : fold u' = 25 := by
            have e1 := fold_conv hu' ht hcu'
            have e2 := fold_conv hu ht hcu
            omega
          rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ u') with eu2 | neu2
          · have hlt : sz u' < sz u := by rw [eu2]; exact sz_arg_lt _ u'
            exact ih u' (by omega) hu' hcu'
          · obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
            rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', eF, eu'b⟩ | ⟨b', _, eSS⟩
            · -- `F' = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' ⬝ (S ⬝ S)` and `u' = b' ⬝ (S ⬝ S)`.
              rw [eF] at hsF
              rcases Decidable.em (u = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' ⬝ (S ⬝ S)) with euF | neuF
              · have hlt : sz u' < sz u := by
                  rw [eu'b, euF]
                  show sz b' + (1 + 1) < (1 + (1 + (1 + 1)) + sz b') + (1 + 1)
                  omega
                exact ih u' (by omega) hu' hcu'
              · obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsF neuF
                obtain ⟨e₀, l₀, eu₀l⟩ := step_app s0
                rcases last_root hsF eu₀l hu with ⟨u₀, eF', hsu₀⟩ | ⟨x', p', q', e', hsx', eF', hxq'⟩
                · -- Branch 1 of `last_root`: `u = e₀ ⬝ (S ⬝ S)` and `Steps e₀ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ b')`.
                  injection eF' with eF1 eF2
                  rw [← eF1] at hsu₀
                  rw [← eF2] at eu₀l
                  have hu₀ : PureS e₀ := by rw [eu₀l] at hu; exact hu.app_inv.1
                  rcases Decidable.em (e₀ = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b') with e0 | ne0
                  · have hlt : sz u' < sz u := by
                      rw [eu'b, eu₀l, e0]
                      show sz b' + (1 + 1) < (1 + (1 + (1 + 1)) + sz b') + (1 + 1)
                      omega
                    exact ih u' (by omega) hu' hcu'
                  · obtain ⟨y', eb', _, hTD2⟩ := lemma_TD hu₀ (plus_of_steps_ne hsu₀ ne0)
                    rcases hTD2 with ⟨um', eum', hss⟩ | ⟨x'', p'', q'', hsx'', hnx'', epq'', hxq''⟩
                    · have hum' : PureS um' := by rw [eum'] at hu₀; exact hu₀.app_inv.1
                      have hsz_um' := lemma_SS_sz hum' hss
                      have hlt : sz u' < sz u := by
                        rw [eu'b, eb', eu₀l, eum']
                        show (sz y' + (1 + (1 + 1))) + (1 + 1) < (sz um' + (1 + (1 + 1))) + (1 + 1)
                        omega
                      exact ih u' (by omega) hu' hcu'
                    · injection epq'' with ep'' eq''
                      rw [← ep''] at hsx''
                      rw [← eq''] at hsx'' hxq''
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
                      rw [eu'b, eb'] at hu'25
                      exact absurd hu'25 (by decide)
                · -- Branch 2 of `last_root`: `S ⬝ S = p' ⬝ q'`, so `p' = S`, `q' = S`, `fold x' ∈ {4, 15}`.
                  injection eF' with eF1 eF2
                  injection eF2 with ep' eq'
                  rw [← ep', ← eq'] at hsx'
                  rw [← eq', ← eF1] at hxq'
                  have hx' := (steps_pure hu hsx').app_inv.1.app_inv.1.app_inv.2
                  have h25x : β (β (β 0 (fold x')) 0) 0 = 25 := by
                    have ef := (fold_wsteps hsx'.weak hu).2
                    rw [hu25] at ef
                    exact ef
                  rcases fold_S_x_S_S_25 hx' h25x with hx4 | hx15
                  · rw [shape4 hx' hx4] at hxq'
                    have eb : S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' = S ⬝ (S ⬝ (S ⬝ S)) ⬝ S :=
                      InfNF.steps_from_hnf (.inr (.inr ⟨S ⬝ (S ⬝ S), S, rfl⟩)) hxq'
                    injection eb with _ ebS
                    rw [eu'b, ebS] at hu'25
                    exact absurd hu'25 (by decide)
                  · rw [shape15 hx' hx15] at hxq'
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
                    rw [eu'b, eb'] at hu'25
                    exact absurd hu'25 (by decide)
            · -- `S ⬝ S = b' ⬝ (S ⬝ S)`: impossible by leaf count.
              have hsz := congrArg sz eSS
              have := sz_pos b'
              show False
              have h1 : sz (S ⬝ S) = 1 + 1 := rfl
              have h2 : sz (b' ⬝ (S ⬝ S)) = sz b' + (1 + 1) := rfl
              omega

/-- **Block 13 obstruction**: no `f` of block 13 (`S (S S) (S S)`) has a pointwise fixed point. -/
theorem no_fp_block13 {f t : Term} (hf : PureS f) (ht : PureS t) (h13 : fold f = 13) :
    ¬ Convertible (f ⬝ t) t := by
  rw [shape13 hf h13]
  intro hc
  have hs : WSteps (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ t) (S ⬝ (S ⬝ S ⬝ t) ⬝ (t ⬝ (S ⬝ S ⬝ t))) :=
    .step (.S (S ⬝ S) (S ⬝ S) t) (.step (.S S t (S ⬝ S ⬝ t)) (.refl _))
  have h2 : Convertible t (S ⬝ (S ⬝ S ⬝ t) ⬝ (t ⬝ (S ⬝ S ⬝ t))) :=
    hc.symm.trans (Convertible.of_wsteps hs)
  exact no_S_SSt_v ht (.app ht (.app (.app .S .S) ht)) h2

/-! ## Section 3: Block-12 `HNF1` refinement and sharp collapse of `fold t = 25` -/

/-- Finite check: `β u v = 12` implies `u = 1` (`S ⬝ S`) or `v = 0` (`S`). -/
def blk12DecompB : Bool :=
  r38.all fun u => r38.all fun v => (β u v != 12) || (u == 1 || v == 0)

theorem blk12DecompB_eq : blk12DecompB = true := by decide +kernel

/-- A non-empty wrap of a block-12 term (`fold x₀ = 12`) that lands back at block 12 must have
outermost wrapper `S ⬝ S`, so `x' = S ⬝ S ⬝ H'` with `Wrap x₀ H'`. -/
theorem wrap_12_is_SS {x₀ g x' : Term} (hx' : PureS x') (hw : Wrap (g ⬝ x₀) x')
    (h12₀ : fold x₀ = 12) (h12 : fold x' = 12) :
    ∃ H', PureS H' ∧ x' = S ⬝ S ⬝ H' ∧ Wrap x₀ H' := by
  have hb := blk12DecompB_eq
  simp only [blk12DecompB, r38, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne,
    ne_eq, beq_iff_eq] at hb
  cases hw with
  | refl =>
    have hg := hx'.app_inv.1
    have hx₀ := hx'.app_inv.2
    rcases (hb (fold g) (fold_lt hg) (fold x₀) (fold_lt hx₀)).resolve_left (fun hn => hn h12) with
      h1 | h0
    · exact ⟨x₀, hx₀, by rw [shape1 hg h1], .refl⟩
    · rw [h12₀] at h0; exact absurd h0 (by decide)
  | @wrap d H' hw' =>
    have hd := hx'.app_inv.1
    have hH' := hx'.app_inv.2
    rcases (hb (fold d) (fold_lt hd) (fold H') (fold_lt hH')).resolve_left (fun hn => hn h12) with
      h1 | h0
    · exact ⟨H', hH', by rw [shape1 hd h1], Wrap.trans (.wrap g .refl) hw'⟩
    · -- `H'` is a wrap of `g ⬝ x₀`, so `H'` is an application, hence `H' ≠ S`, contradicting `fold H' = 0`.
      have hne : H' ≠ S := by
        cases hw' with
        | refl => intro h; cases h
        | wrap _ _ => intro h; cases h
      exact absurd ((fold_eq_zero hH').mp h0) hne

/-- If `x` has block `12` with `WSteps x (S ⬝ S ⬝ c)` and `0 < rRank (fold c)` (20 of 38 blocks,
including non-normalizing `c`), then `¬ Convertible (S ⬝ x ⬝ t) t`. -/
theorem no_fp_S_blk12_acyclic {x c t : Term} (hx : PureS x) (ht : PureS t)
    (h12 : fold x = 12) (hxc : WSteps x (S ⬝ S ⬝ c)) (hpos : 0 < rRank (fold c)) :
    ¬ Convertible (S ⬝ x ⬝ t) t := by
  have hc : PureS c := (fold_wsteps hxc hx).1.app_inv.2
  intro hfp
  obtain ⟨_, x₀, y₀, _, hx₀, hy₀, hcx₀, hcy₀, _⟩ :=
    nonlit_of_S_fp hx ht hfp (sz t) t (Nat.le_refl _) ht (.refl t)
  have hss : ∀ k : Nat, ∃ y, PureS y ∧ SSPath k y₀ y ∧ Convertible (y ⬝ x₀) t := by
    intro k
    induction k with
    | zero => exact ⟨y₀, hy₀, .zero y₀, hcy₀⟩
    | succ k ih =>
      obtain ⟨y, hy, path, hcy⟩ := ih
      have h2 : Convertible (y ⬝ x₀) (S ⬝ x ⬝ t) := hcy.trans hfp.symm
      obtain ⟨x', u', hs, hcx', hcu'⟩ := hnf2_conv (.app hy hx₀) hx ht h2
      have hx' := (steps_pure (.app hy hx₀) hs).app_inv.1.app_inv.2
      rcases Decidable.em (y ⬝ x₀ = S ⬝ x' ⬝ u') with e | ne
      · injection e with _ e2
        rw [← e2] at hcu'
        have hxt : Convertible x t := hcx₀.symm.trans hcu'
        obtain ⟨w, h1, h2'⟩ := conv_iff_join.mp hxt
        have hStt : Convertible t (S ⬝ t ⬝ t) :=
          hfp.symm.trans
            (conv_iff_join.mpr ⟨S ⬝ w ⬝ t, WSteps.left t (WSteps.right S h1), WSteps.left t (WSteps.right S h2')⟩)
        exact absurd hStt (no_S_p_p ht)
      · obtain ⟨y', hlast, eu'⟩ := lemma_L' (.app hy hx₀) hs ne
        have hy' := (steps_pure (.app hy hx₀) hlast).app_inv.1.app_inv.2
        rcases link_wrap (.app hy hx₀) hlast with ⟨ex', hy_step⟩ | ⟨g, _, hw⟩
        · rw [ex'] at eu'
          rw [eu'] at hcu'
          exact ⟨y', hy', path.snoc hy_step, hcu'⟩
        · -- Wrap case: `x' = S ⬝ S ⬝ H'` with `Wrap x₀ H'` and `H' =_β c`.
          have h12₀ : fold x₀ = 12 := (fold_conv hx₀ hx hcx₀).trans h12
          have h12' : fold x' = 12 := (fold_conv hx' hx hcx').trans h12
          obtain ⟨H', hH', ex', hw'⟩ := wrap_12_is_SS hx' hw h12₀ h12'
          have hH'c : Convertible H' c := by
            have hconv : Convertible (S ⬝ S ⬝ H') (S ⬝ S ⬝ c) :=
              (ex' ▸ hcx').trans (Convertible.of_wsteps hxc)
            obtain ⟨_, c', hstep, _, hcc'⟩ := hnf2_conv (.app (.app .S .S) hH') .S hc hconv
            have eq := InfNF.steps_from_hnf (.inr (.inr ⟨S, H', rfl⟩)) hstep
            injection eq with _ eH'
            rw [eH'] at hcc'
            exact hcc'
          have hrH' : rRank (fold H') ≤ rRank (fold x₀) := wrap_rRank_le hw' hH'
          rw [h12₀] at hrH'
          have hr0 : rRank (fold c) = 0 := by
            rw [← fold_conv hH' hc hH'c]
            have : rRank 12 = 0 := rfl
            omega
          exfalso; omega
  obtain ⟨y, _, path, _⟩ := hss (2 * sz y₀ + 1)
  have hb := ss_bound (sz y₀) y₀ (Nat.le_refl _) hy₀ (2 * sz y₀ + 1) y path
  omega

/-- Finite certificate for `fold t = 25` and `fold f = 10`:
1. The only `a ∉ deadFBlocks ∪ {13}` with `β a 25 = 25` is `a = 10`.
2. `β u v = 10` implies `u = 0` and `v = 6 ∨ v = 12`.
3. Every `b` with `rRank b = 0` and `b ≠ 17` lies in `blk17SCC`. -/
def blk25B : Bool :=
  (r38.all fun a => (β a 25 != 25) || (a ∈ deadFBlocks) || (a == 13) || (a == 10)) &&
  (r38.all fun u => r38.all fun v => (β u v != 10) || (u == 0 && (v == 6 || v == 12))) &&
  (r38.all fun b => decide (0 < rRank b) || (b == 17) || (b ∈ blk17SCC))

theorem blk25B_eq : blk25B = true := by decide +kernel

/-- The 14 unconditionally dead blocks of `f` for A6 (`deadFBlocks` plus block `13`). -/
def deadFBlocks14 : List Nat := 13 :: deadFBlocks

/-- **14 of 38 blocks of `f` have no pointwise fixed point at all** (normalizing or not). -/
theorem no_fp_of_dead_f_block14 {f t : Term} (hf : PureS f) (ht : PureS t)
    (ha : fold f ∈ deadFBlocks14) : ¬ Convertible (f ⬝ t) t := by
  rcases List.mem_cons.mp ha with h13 | hrest
  · exact no_fp_block13 hf ht h13
  · exact no_fp_of_dead_f_block hf ht hrest

/-- **Sharp collapse of `fold t = 25`**: any closed pure-`S` fixed point `f ⬝ t =_β t` with
`fold t = 25` must have `fold f = 10`, `f = S ⬝ x`, `fold x = 12`, `WSteps x (S ⬝ S ⬝ c)`,
`¬ Normalizing c`, and `fold c ∈ blk17SCC`. -/
theorem block25_exact {f t : Term} (hf : PureS f) (ht : PureS t)
    (hc : Convertible (f ⬝ t) t) (h25 : fold t = 25) :
    fold f = 10 ∧ ∃ x c, PureS x ∧ PureS c ∧ f = S ⬝ x ∧ fold x = 12 ∧
      WSteps x (S ⬝ S ⬝ c) ∧ ¬ Normalizing c ∧ fold c ∈ blk17SCC := by
  have hb := blk25B_eq
  simp only [blk25B, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at hb
  have ef : β (fold f) (fold t) = fold t := fold_conv (.app hf ht) ht hc
  rw [h25] at ef
  have hf10 : fold f = 10 := by
    rcases hb.1.1 (fold f) (fold_lt hf) with ((h | h) | h) | h
    · exact absurd ef h
    · exact absurd hc (no_fp_of_dead_f_block hf ht h)
    · exact absurd hc (no_fp_block13 hf ht h)
    · exact h
  refine ⟨hf10, ?_⟩
  cases hf with
  | S => exact absurd hf10 (by decide)
  | @app u x hu hx =>
    obtain ⟨eu, hv⟩ := (hb.1.2 (fold u) (fold_lt hu) (fold x) (fold_lt hx)).resolve_left
      (fun hn => hn hf10)
    have euS : u = S := (fold_eq_zero hu).mp eu
    rw [euS] at hc
    rcases hv with hx6 | hx12
    · exact absurd hc (no_fp_S_acyclic hx ht (by rw [hx6]; decide))
    · obtain ⟨c, hxc⟩ := shape12 hx hx12
      have hpc : PureS c := (fold_wsteps hxc hx).1.app_inv.2
      have hnc : ¬ Normalizing c := by
        intro hnorm
        have hnx : Normalizing x := by
          obtain ⟨n, hcn, nfn⟩ := hnorm
          refine ⟨S ⬝ S ⬝ n, hxc.trans (WSteps.right (S ⬝ S) hcn), ?_⟩
          intro w s
          cases s with
          | left _ s' => cases s' with | left _ s'' => cases s'' | right _ s'' => cases s''
          | right _ s' => exact nfn _ s'
        exact no_fp_S_norm hx hnx ht hc
      have hcscc : fold c ∈ blk17SCC := by
        rcases hb.2 (fold c) (fold_lt hpc) with (hpos | h17) | hscc
        · exact absurd hc (no_fp_S_blk12_acyclic hx ht hx12 hxc hpos)
        · obtain ⟨k, ek⟩ := tower_of_fold hpc (by simp [h17])
          exact absurd (ek ▸ tower_normalizing k) hnc
        · exact hscc
      exact ⟨x, c, hx, hpc, by rw [euS], hx12, hxc, hnc, hcscc⟩

/-- **No normalizing `f` has a fixed point of block 25**. -/
theorem no_norm_fp_block25 {f t : Term} (hf : PureS f) (hnf : Normalizing f) (ht : PureS t)
    (h25 : fold t = 25) : ¬ Convertible (f ⬝ t) t := by
  intro hc
  obtain ⟨_, x, _, _, _, ef, _, _, _, _⟩ := block25_exact hf ht hc h25
  exact no_fp_hnf1_norm hf hnf ht (by rw [ef]; exact .refl _) hc

/-- **Normalizing-`f` A6 classification (36 of 38 `t`-blocks eliminated)**:
for every normalizing closed pure-`S` `f` and every closed pure-`S` `t`,
`Convertible (f ⬝ t) t → fold t = 31 ∨ fold t = 36`.
In particular, every HNF fixed point of a normalizing `f` has `fold t = 31`. -/
theorem norm_fp_restricts_t {f t : Term} (hf : PureS f) (hnf : Normalizing f) (ht : PureS t)
    (hc : Convertible (f ⬝ t) t) : fold t = 31 ∨ fold t = 36 := by
  rcases pointwise_fp_restricts_t hf ht hc with h25 | h31 | h36
  · exact absurd hc (no_norm_fp_block25 hf hnf ht h25)
  · exact .inl h31
  · exact .inr h36

/-! ## Section 4: Diagonal self-application `p ⬝ p =_β p` -/

/-- **No HNF term satisfies `p ⬝ p =_β p`**: self-application fixed points can only occur among
hnf-less terms (`fold p = 36`). -/
theorem no_self_app_of_hnf {p : Term} (hp : PureS p) (hhnf : HasHnf p) :
    ¬ Convertible (p ⬝ p) p := by
  intro hc
  exact Ncfp.thm_NC_hnf hp hhnf (L := [p]) (by intro h; cases h)
    (fun x hx => by simp at hx; rw [hx]; exact hp) hc.symm

end A6Frontier
