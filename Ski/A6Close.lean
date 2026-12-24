import Ski.A6Frontier
open Term

/-!
# A6 Frontier Closing: Unbounded First-Item Combs (`S t v`), Block 12, and Hnf-less Self-Application

This module extends `Ski.PointwiseFixedPoint` (PR #190) and `Ski.A6Frontier` (PR #191) against
Wall 1 (`t =_β S ⬝ t ⬝ v` / block `12`) and Wall 3 (hnf-less self-application `p ⬝ p =_β p`):

1. **Unbounded first-item comb obstruction (`no_S_t_v_restricts_v` — 34 of 38 blocks of `v`)**:
   * `fold_of_S_t_v`: `Convertible t (S ⬝ t ⬝ v) → fold t = 31` (via `BExp.Chain` / `C_ge4`).
   * `nonlit_of_S_t_v`: every `t =_β S ⬝ t ⬝ v` has a non-literal convertible `u`, yielding
     `u' =_β t` and `y` with `y ⬝ u' =_β v` (`lemma_L'`).
   * `no_S_t_v_of_not_col31`: eliminates all 30 blocks of `v` outside column 31 of `β` (including
     18 non-normalizing blocks).
   * `no_S_t_Snt`: for every normalizing `n`, `¬ Convertible t (S ⬝ t ⬝ (S ⬝ n ⬝ t))`
     (via `NcfpPlain.ncfp_depth2`).
   * `no_S_t_v_restricts_v`: for **every** closed pure-`S` `t, v` (normalizing or not),
     `Convertible t (S ⬝ t ⬝ v) → fold v = 25 ∨ fold v = 31 ∨ fold v = 34 ∨ fold v = 36`
     (**34 of 38 blocks of `v` unconditionally eliminated**, closing blocks `12, 22, 27, 30` in
     addition to the 30 non-column-31 blocks).

2. **Block 12 (`f →* S ⬝ S ⬝ y`) obstructions**:
   * `no_fp_SS_hnf1_norm`: for every normalizing `y` with a 1-item HNF `S ⬝ n` (all 14 `HNF1`
     blocks when normalizing), no `f` with `WSteps f (S ⬝ S ⬝ y)` has a pointwise fixed point.
   * `no_fp_SS_dead_y_blocks`: for all 9 blocks `fold y ∈ {0, 1, 2, 4, 5, 8, 11, 17, 19}`
     unconditionally (no normalization hypothesis needed), no `f` with `WSteps f (S ⬝ S ⬝ y)`
     has a pointwise fixed point.

3. **Sharp structural wall for hnf-less self-application (`p ⬝ p =_β p`)**:
   * `firstStable_root_step`: if `FirstStable u f w` and `u ≠ f ⬝ w`, the last step to `f ⬝ w`
     must be a root `S`-step `S ⬝ a ⬝ b ⬝ c → (a ⬝ c) ⬝ (b ⬝ c)`.
   * `self_app_minimal_root`: any closed pure-`S` `p` with `Convertible (p ⬝ p) p` has
     `fold p = 36` (hnf-less), and any minimum-size `u` convertible to `p` must take at least one
     step to a 3-item frame `S ⬝ a ⬝ b ⬝ c` (`u ≠ S ⬝ a ⬝ b ⬝ c`) with `Convertible (a ⬝ c) p`,
     `Convertible (b ⬝ c) p`, `sz u ≤ sz (a ⬝ c)`, and `sz u ≤ sz (b ⬝ c)`.

What remains open (not proved here):
* `t =_β S ⬝ t ⬝ v` for non-normalizing `v` with `fold v ∈ {25, 31, 34, 36}`,
* `f ⬝ t =_β t` for `fold t = 31` with `fold f ∈ {9, 12 (remaining y), 14, 15, 18, 21, 22, 27, 28, 29, 30}`,
* `f ⬝ t =_β t` for `fold t = 25` with `f = S ⬝ x`, `WSteps x (S ⬝ S ⬝ c)`, non-normalizing `c`, `fold c ∈ blk17SCC`,
* `f ⬝ t =_β t` for `fold t = 36` (hnf-less `t`) with `fold f ∈ botOnlyBlocks` (including hnf-less `p ⬝ p =_β p`).
-/

namespace A6Close
open HnfS HeadRec Conv Ncfp PointwiseFixedPoint A6Frontier
open BExp (Chain C_ge4 chain_mem shape1 shape3 shape6 shape12 tower tower_of_fold tower_pure)

/-! ## Section 1: Unbounded first-item combs `t =_β S ⬝ t ⬝ v` (34/38 blocks of `v`) -/

/-- Any `t` with `Convertible t (S ⬝ t ⬝ v)` has `Chain d t` for every `d`, hence `fold t = 31`. -/
theorem chain_of_S_t_v {t v : Term} (ht : PureS t) (hv : PureS v)
    (hfp : Convertible t (S ⬝ t ⬝ v)) : ∀ d : Nat, ∀ u, PureS u → Convertible u t → Chain d u := by
  intro d
  induction d with
  | zero => intro u _ _; exact .zero u
  | succ d ih =>
    intro u hu hcu
    obtain ⟨u', b, hs, hcu', _⟩ := hnf2_conv hu ht hv (hcu.trans hfp)
    have hu' := (steps_pure hu hs).app_inv.1.app_inv.2
    exact .succ hs.weak (ih u' hu' hcu')

theorem fold_of_S_t_v {t v : Term} (ht : PureS t) (hv : PureS v)
    (hfp : Convertible t (S ⬝ t ⬝ v)) : fold t = 31 := by
  have hc4 : Chain 4 t := chain_of_S_t_v ht hv hfp 4 t ht (.refl t)
  have hmem := chain_mem ht hc4
  rw [C_ge4 0] at hmem
  simp at hmem
  exact hmem

/-- Strong induction on leaf count yields a non-literal `u =_β t`, hence `y ⬝ u' =_β v` with
`u' =_β t` by `lemma_L'`. -/
theorem nonlit_of_S_t_v {t v : Term} (ht : PureS t) (hv : PureS v)
    (hfp : Convertible t (S ⬝ t ⬝ v)) :
    ∀ (n : Nat) (u : Term), sz u ≤ n → PureS u → Convertible u t →
      ∃ u' y, PureS u' ∧ PureS y ∧ Convertible u' t ∧ Convertible (y ⬝ u') v := by
  intro n
  induction n with
  | zero =>
    intro u hsz _ _
    have := sz_pos u
    exfalso; omega
  | succ n ih =>
    intro u hsz hu hcu
    obtain ⟨u', b, hs, hcu', hcb⟩ := hnf2_conv hu ht hv (hcu.trans hfp)
    have hps := steps_pure hu hs
    have hu' := hps.app_inv.1.app_inv.2
    rcases Decidable.em (u = S ⬝ u' ⬝ b) with eu | neu
    · have hlt : sz u' < sz u := by
        rw [eu]
        exact Nat.lt_trans (sz_arg_lt S u') (sz_fun_lt (S ⬝ u') b)
      exact ih u' (by omega) hu' hcu'
    · obtain ⟨y, hlast, eb⟩ := lemma_L' hu hs neu
      have hy := (steps_pure hu hlast).app_inv.1.app_inv.2
      rw [eb] at hcb
      exact ⟨u', y, hu', hy, hcu', hcb⟩

/-- For every closed normalizing `n`, `¬ Convertible t (S ⬝ t ⬝ (S ⬝ n ⬝ t))` (`NcfpPlain.ncfp_depth2`). -/
theorem no_S_t_Snt {t n : Term} (ht : PureS t) (hn : PureS n) (hnn : Normalizing n) :
    ¬ Convertible t (S ⬝ t ⬝ (S ⬝ n ⬝ t)) := by
  intro hc
  have hE : PlainD 2 (.app (.app .s .hole) (.app (.app .s (Tower.ofTerm n)) .hole)) :=
    .two .hole (.two (.nf hn hnn) .hole)
  have hh : Holed (.app (.app .s .hole) (.app (.app .s (Tower.ofTerm n)) .hole)) :=
    .left _ (.right _ .hole)
  have hne : (.app (.app .s .hole) (.app (.app .s (Tower.ofTerm n)) .hole) : Phi.Ctx) ≠ .hole := by
    intro h; cases h
  have eplug : (.app (.app .s .hole) (.app (.app .s (Tower.ofTerm n)) .hole) : Phi.Ctx).plug t =
      S ⬝ t ⬝ (S ⬝ n ⬝ t) := by
    show S ⬝ t ⬝ (S ⬝ (Tower.ofTerm n).plug t ⬝ t) = S ⬝ t ⬝ (S ⬝ n ⬝ t)
    rw [Tower.plug_ofTerm hn t]
  rw [← eplug] at hc
  exact ncfp_depth2 ht hE hh hne hc

/-- Finite certificate for `t =_β S ⬝ t ⬝ v`:
for every `y < 38`, `β y 31` is either in `{25, 31, 34, 36}`, or `y = 0`, or `y ∈ {1, 2, 4, 8, 17}`
(a literal tower `S^k (S S)`, hence `S ⬝ n` with normalizing `n`). -/
def col31B : Bool :=
  r38.all fun y =>
    let v := β y 31
    (v == 25 || v == 31 || v == 34 || v == 36) ||
    (y == 0) || (y == 1 || y == 2 || y == 4 || y == 8 || y == 17)

theorem col31B_eq : col31B = true := by decide +kernel

/-- Every literal tower `tower k` has the form `S ⬝ n` with normalizing `n`. -/
theorem tower_eq_S_norm : ∀ k : Nat, ∃ n, PureS n ∧ Normalizing n ∧ tower k = S ⬝ n
  | 0 => ⟨S, .S, ⟨S, .refl _, fun _ s => by cases s⟩, rfl⟩
  | k + 1 => ⟨tower k, tower_pure k, tower_normalizing k, rfl⟩

/-- **Wall 1 Headline Theorem (34 of 38 blocks of `v` unconditionally eliminated)**:
for every closed pure-`S` `t` and every closed pure-`S` `v` (normalizing or not),
`Convertible t (S ⬝ t ⬝ v) → fold v = 25 ∨ fold v = 31 ∨ fold v = 34 ∨ fold v = 36`. -/
theorem no_S_t_v_restricts_v {t v : Term} (ht : PureS t) (hv : PureS v)
    (hfp : Convertible t (S ⬝ t ⬝ v)) :
    fold v = 25 ∨ fold v = 31 ∨ fold v = 34 ∨ fold v = 36 := by
  have ht31 : fold t = 31 := fold_of_S_t_v ht hv hfp
  obtain ⟨u', y, hu', hy, hcu', hcy⟩ := nonlit_of_S_t_v ht hv hfp (sz t) t (Nat.le_refl _) ht (.refl t)
  have hu'31 : fold u' = 31 := (fold_conv hu' ht hcu').trans ht31
  have efv : fold v = β (fold y) 31 := by
    have e : β (fold y) (fold u') = fold v := fold_conv (.app hy hu') hv hcy
    rw [hu'31] at e
    exact e.symm
  have h := col31B_eq
  simp only [col31B, r38, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  have h1 := h (fold y) (fold_lt hy)
  have tower_dead : fold y ∈ [1, 2, 4, 8, 17] → False := by
    intro hmem
    obtain ⟨k, ek⟩ := tower_of_fold hy hmem
    obtain ⟨n, hn, hnn, en⟩ := tower_eq_S_norm k
    rw [ek, en] at hcy
    obtain ⟨w, h1', h2'⟩ := conv_iff_join.mp hcu'
    have hSnt : Convertible (S ⬝ n ⬝ t) v :=
      (conv_iff_join.mpr ⟨S ⬝ n ⬝ w, WSteps.right (S ⬝ n) h2', WSteps.right (S ⬝ n) h1'⟩).trans hcy
    obtain ⟨w', h3', h4'⟩ := conv_iff_join.mp hSnt
    have hEq : Convertible (S ⬝ t ⬝ v) (S ⬝ t ⬝ (S ⬝ n ⬝ t)) :=
      conv_iff_join.mpr ⟨S ⬝ t ⬝ w', WSteps.right (S ⬝ t) h4', WSteps.right (S ⬝ t) h3'⟩
    exact no_S_t_Snt ht hn hnn (hfp.trans hEq)
  rcases h1 with ((((h25 | h31) | h34) | h36) | hy0) | ((((hy1 | hy2) | hy4) | hy8) | hy17)
  · exact .inl (efv.trans h25)
  · exact .inr (.inl (efv.trans h31))
  · exact .inr (.inr (.inl (efv.trans h34)))
  · exact .inr (.inr (.inr (efv.trans h36)))
  · exfalso
    have eyS : y = S := (fold_eq_zero hy).mp hy0
    rw [eyS] at hcy
    obtain ⟨w, h1', h2'⟩ := conv_iff_join.mp hcu'
    have hSt : Convertible (S ⬝ t) v :=
      (conv_iff_join.mpr ⟨S ⬝ w, WSteps.right S h2', WSteps.right S h1'⟩).trans hcy
    obtain ⟨w', h3', h4'⟩ := conv_iff_join.mp hSt
    have hStSt : Convertible (S ⬝ t ⬝ v) (S ⬝ t ⬝ (S ⬝ t)) :=
      conv_iff_join.mpr ⟨S ⬝ t ⬝ w', WSteps.right (S ⬝ t) h4', WSteps.right (S ⬝ t) h3'⟩
    exact no_S_p_Sp ht (hfp.trans hStSt)
  · exact absurd (by simp [hy1]) tower_dead
  · exact absurd (by simp [hy2]) tower_dead
  · exact absurd (by simp [hy4]) tower_dead
  · exact absurd (by simp [hy8]) tower_dead
  · exact absurd (by simp [hy17]) tower_dead

/-- Corollary: any `v` with `fold v ∉ [25, 31, 34, 36]` (in particular all 30 blocks outside
column 31 of `β`) satisfies `¬ Convertible t (S ⬝ t ⬝ v)`. -/
theorem no_S_t_v_of_not_col31 {t v : Term} (ht : PureS t) (hv : PureS v)
    (hnot : fold v ≠ 25 ∧ fold v ≠ 31 ∧ fold v ≠ 34 ∧ fold v ≠ 36) :
    ¬ Convertible t (S ⬝ t ⬝ v) := by
  intro hfp
  rcases no_S_t_v_restricts_v ht hv hfp with h | h | h | h
  · exact hnot.1 h
  · exact hnot.2.1 h
  · exact hnot.2.2.1 h
  · exact hnot.2.2.2 h

/-! ## Section 2: Block 12 (`f →* S ⬝ S ⬝ y`) obstructions -/

/-- No `f` with `WSteps f (S ⬝ S ⬝ y)` where `y` is a normalizing 1-item HNF (`Steps y (S ⬝ n)`)
has a pointwise fixed point. -/
theorem no_fp_SS_hnf1_norm {f y n t : Term} (hy : PureS y) (hny : Normalizing y) (ht : PureS t)
    (hfy : WSteps f (S ⬝ S ⬝ y)) (hys : Steps y (S ⬝ n)) : ¬ Convertible (f ⬝ t) t := by
  have ey := hnf1_literal hy hys
  rw [ey] at hy hny hfy
  have hn := hy.app_inv.2
  have hnn : Normalizing n := by
    obtain ⟨w, hw, nfw⟩ := hny
    obtain ⟨n', ew, hwn⟩ := hnf1_wsteps hy hw
    rw [ew] at nfw
    exact ⟨n', hwn, fun u s => nfw (S ⬝ u) (.right S s)⟩
  intro hc
  have h1 : Convertible t (S ⬝ t ⬝ (S ⬝ n ⬝ t)) :=
    hc.symm.trans (Convertible.of_wsteps ((WSteps.left t hfy).trans (.step (.S S (S ⬝ n) t) (.refl _))))
  exact no_S_t_Snt ht hn hnn h1

/-- Literal normal-form shapes for blocks `5`, `11`, and `19`. -/
def blk5_11_19B : Bool :=
  (r38.all fun u => r38.all fun v => (β u v != 5) || (u == 0 && v == 3)) &&
  (r38.all fun u => r38.all fun v => (β u v != 11) || (u == 0 && v == 7)) &&
  (r38.all fun u => r38.all fun v => (β u v != 19) || (u == 0 && v == 15))

theorem blk5_11_19B_eq : blk5_11_19B = true := by decide +kernel

theorem shape5 {y : Term} (hy : PureS y) (h5 : fold y = 5) : y = S ⬝ (S ⬝ S ⬝ S) := by
  have hb := blk5_11_19B_eq
  simp only [blk5_11_19B, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases hy with
  | S => cases h5
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ := (hb.1.1 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn h5)
    rw [(fold_eq_zero hu).mp eu, shape3 hv ev]

theorem shape11 {y : Term} (hy : PureS y) (h11 : fold y = 11) : y = S ⬝ (S ⬝ (S ⬝ S) ⬝ S) := by
  have hb := blk5_11_19B_eq
  simp only [blk5_11_19B, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases hy with
  | S => cases h11
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ := (hb.1.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn h11)
    rw [(fold_eq_zero hu).mp eu, shape7 hv ev]

theorem shape19 {y : Term} (hy : PureS y) (h19 : fold y = 19) :
    y = S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S) := by
  have hb := blk5_11_19B_eq
  simp only [blk5_11_19B, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases hy with
  | S => cases h19
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ := (hb.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn h19)
    rw [(fold_eq_zero hu).mp eu, shape15 hv ev]

/-- The 9 unconditionally dead `y`-blocks for `f →* S ⬝ S ⬝ y`. -/
def deadSSYBlocks : List Nat := [0, 1, 2, 4, 5, 8, 11, 17, 19]

/-- **Block 12 `y`-obstruction**: for all 9 blocks `fold y ∈ {0, 1, 2, 4, 5, 8, 11, 17, 19}`
unconditionally, no `f` with `WSteps f (S ⬝ S ⬝ y)` has a pointwise fixed point. -/
theorem no_fp_SS_dead_y_blocks {f y t : Term} (hy : PureS y) (ht : PureS t)
    (hfy : WSteps f (S ⬝ S ⬝ y)) (hb : fold y ∈ deadSSYBlocks) : ¬ Convertible (f ⬝ t) t := by
  have hnf_S : Normal S := fun _ s => by cases s
  have hnf_S2 : ∀ {a b : Term}, Normal a → Normal b → Normal (S ⬝ a ⬝ b) := by
    intro a b ha hb u s
    cases s with
    | left _ s' =>
      cases s' with
      | left _ s'' => cases s''
      | right _ s'' => exact ha _ s''
    | right _ s' => exact hb _ s'
  have hnf_S1 : ∀ {a : Term}, Normal a → Normal (S ⬝ a) := by
    intro a ha u s
    cases s with
    | left _ s' => cases s'
    | right _ s' => exact ha _ s'
  simp only [deadSSYBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with h0 | h1 | h2 | h4 | h5 | h8 | h11 | h17 | h19
  · rw [(fold_eq_zero hy).mp h0] at hfy
    intro hc
    have h1 : Convertible t (S ⬝ t ⬝ (S ⬝ t)) :=
      hc.symm.trans (Convertible.of_wsteps ((WSteps.left t hfy).trans (.step (.S S S t) (.refl _))))
    exact no_S_p_Sp ht h1
  · obtain ⟨k, ek⟩ := tower_of_fold hy (by simp [h1])
    obtain ⟨n, _, _, en⟩ := tower_eq_S_norm k
    exact no_fp_SS_hnf1_norm hy (ek ▸ tower_normalizing k) ht hfy (by rw [ek, en]; exact .refl _)
  · obtain ⟨k, ek⟩ := tower_of_fold hy (by simp [h2])
    obtain ⟨n, _, _, en⟩ := tower_eq_S_norm k
    exact no_fp_SS_hnf1_norm hy (ek ▸ tower_normalizing k) ht hfy (by rw [ek, en]; exact .refl _)
  · obtain ⟨k, ek⟩ := tower_of_fold hy (by simp [h4])
    obtain ⟨n, _, _, en⟩ := tower_eq_S_norm k
    exact no_fp_SS_hnf1_norm hy (ek ▸ tower_normalizing k) ht hfy (by rw [ek, en]; exact .refl _)
  · have ey := shape5 hy h5
    have hny : Normalizing y := ⟨y, .refl _, by rw [ey]; exact hnf_S1 (hnf_S2 hnf_S hnf_S)⟩
    exact no_fp_SS_hnf1_norm hy hny ht hfy (by rw [ey]; exact .refl _)
  · obtain ⟨k, ek⟩ := tower_of_fold hy (by simp [h8])
    obtain ⟨n, _, _, en⟩ := tower_eq_S_norm k
    exact no_fp_SS_hnf1_norm hy (ek ▸ tower_normalizing k) ht hfy (by rw [ek, en]; exact .refl _)
  · have ey := shape11 hy h11
    have hny : Normalizing y :=
      ⟨y, .refl _, by rw [ey]; exact hnf_S1 (hnf_S2 (hnf_S1 hnf_S) hnf_S)⟩
    exact no_fp_SS_hnf1_norm hy hny ht hfy (by rw [ey]; exact .refl _)
  · obtain ⟨k, ek⟩ := tower_of_fold hy (by simp [h17])
    obtain ⟨n, _, _, en⟩ := tower_eq_S_norm k
    exact no_fp_SS_hnf1_norm hy (ek ▸ tower_normalizing k) ht hfy (by rw [ek, en]; exact .refl _)
  · have ey := shape19 hy h19
    have hny : Normalizing y :=
      ⟨y, .refl _, by rw [ey]; exact hnf_S1 (hnf_S2 (hnf_S1 (hnf_S1 hnf_S)) hnf_S)⟩
    exact no_fp_SS_hnf1_norm hy hny ht hfy (by rw [ey]; exact .refl _)

/-! ## Section 3: Sharp structural wall for hnf-less self-application `p ⬝ p =_β p` (Wall 3) -/

/-- If `FirstStable u f w` and `u ≠ f ⬝ w`, then the last head step to `f ⬝ w` must be a root
`S`-step `S ⬝ a ⬝ b ⬝ c → (a ⬝ c) ⬝ (b ⬝ c)`. -/
theorem firstStable_root_step {u f w : Term} (hu : PureS u) (hF : FirstStable u f w)
    (hne : u ≠ f ⬝ w) :
    ∃ a b c, Steps u (S ⬝ a ⬝ b ⬝ c) ∧ f = a ⬝ c ∧ w = b ⬝ c := by
  obtain ⟨T, hT, s⟩ := plus_last (plus_of_steps_ne hF.1 hne)
  have hTp := steps_pure hu hT
  obtain ⟨e, l, eT⟩ := step_app s
  rw [eT] at hTp s
  rcases step_inv hTp.app_inv.1 s with ⟨e', se', efw⟩ | ⟨a, b, ee, efw⟩
  · exfalso
    injection efw with ee' el
    have he36 : fold e = 36 := by
      have := (fold_wsteps (WSteps.single se'.weak) hTp.app_inv.1).2
      rw [← ee'] at this
      exact this.symm.trans hF.2.1
    rw [eT] at hT
    exact no_head_cycle hTp s (hF.2.2 e l hT he36)
  · injection efw with ef ew
    rw [ee] at eT
    rw [eT] at hT
    exact ⟨a, b, l, hT, ef, ew⟩

/-- **Wall 3 Structural Characterization**: if `Convertible (p ⬝ p) p`, then `fold p = 36`
(hnf-less), and any minimum-size `u` convertible to `p` must take at least one step to a 3-item
frame `S ⬝ a ⬝ b ⬝ c` (`u ≠ S ⬝ a ⬝ b ⬝ c`) whose reduct `(a ⬝ c) ⬝ (b ⬝ c)` satisfies
`Convertible (a ⬝ c) p`, `Convertible (b ⬝ c) p`, `sz u ≤ sz (a ⬝ c)`, and `sz u ≤ sz (b ⬝ c)`. -/
theorem self_app_minimal_root {p u : Term} (hp : PureS p) (hu : PureS u)
    (hfp : Convertible (p ⬝ p) p) (hcu : Convertible u p)
    (hmin : ∀ v, PureS v → Convertible v p → sz u ≤ sz v) :
    fold p = 36 ∧ ∃ a b c, Steps u (S ⬝ a ⬝ b ⬝ c) ∧ u ≠ S ⬝ a ⬝ b ⬝ c ∧
      Convertible (a ⬝ c) p ∧ Convertible (b ⬝ c) p ∧
      sz u ≤ sz (a ⬝ c) ∧ sz u ≤ sz (b ⬝ c) := by
  have hp36 : fold p = 36 := (Conv.stable_iff hp).mpr fun hhnf => no_self_app_of_hnf hp hhnf hfp
  have hu36 : fold u = 36 := (fold_conv hu hp hcu).trans hp36
  obtain ⟨f, w, hF⟩ := firstStable_exists hu hu36
  obtain ⟨cw, cf⟩ := lemma_T hu (.app hp hp) (hcu.trans hfp.symm) hF.1 hF.2.1 (.refl _) hp36
  have hpfw := steps_pure hu hF.1
  have hminf : sz u ≤ sz f := hmin f hpfw.app_inv.1 cf
  have hminw : sz u ≤ sz w := hmin w hpfw.app_inv.2 cw
  have hne : u ≠ f ⬝ w := by
    intro e
    have := sz_fun_lt f w
    rw [← e] at this
    omega
  obtain ⟨a, b, c, hs, ef, ew⟩ := firstStable_root_step hu hF hne
  rw [ef] at cf hminf
  rw [ew] at cw hminw
  have hne3 : u ≠ S ⬝ a ⬝ b ⬝ c := by
    intro e
    have h1 : sz (S ⬝ a ⬝ b ⬝ c) = ((1 + sz a) + sz b) + sz c := rfl
    have h2 : sz (a ⬝ c) = sz a + sz c := rfl
    have := sz_pos b
    rw [e] at hminf
    omega
  exact ⟨hp36, a, b, c, hs, hne3, cf, cw, hminf, hminw⟩

end A6Close
