import Ski.Ncfp
import Ski.NcfpTheta
import Ski.NcfpC
import Ski.BExp
import Ski.HnfProd
open Term

/-!
# Stage 1: Weak Normalization Classification Across S1's 38-Block Algebra

This module establishes the exact weak-normalization (`Ncfp.Normalizing`) structure of closed
pure-`S` terms across S1's 38-block conversion invariant `HnfS.fold` and `HnfProd.cls`:

1. **Recursive weak-normalization laws** (via Church–Rosser):
   * `norm_S`: `Normalizing S`.
   * `norm_S1_iff`: `PureS a → (Normalizing (S ⬝ a) ↔ Normalizing a)`.
   * `norm_S2_iff`: `PureS a → PureS b → (Normalizing (S ⬝ a ⬝ b) ↔ Normalizing a ∧ Normalizing b)`.
   * `norm_of_conv`: `Convertible t u → (Normalizing t ↔ Normalizing u)`.
   * `not_norm_of_bot`: `PureS t → fold t = 36 → ¬ Normalizing t`.

2. **39-state productivity rejection (`not_norm_of_cls_37`)**:
   * Every closed pure-`S` normal form has `HnfProd.cls n ≠ 37`, and `cls` is a conversion
     invariant (`HnfProd.wsteps_cls`). Hence `cls t = 37 → ¬ Normalizing t` (rejecting all non-productive
     terms, including all `fold t = 36` terms and every term with a `⊥` node at arbitrary depth).

3. **Exact 18 / 1 / 19 partition of all 38 blocks of `HnfS.fold`**:
   * **18 always-normalizing blocks** (`alwaysNormBlocks = [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13,
     14, 15, 16, 17, 19, 24, 35]`): `normalizing_of_alwaysNormBlock` proves that **every** closed
     pure-`S` term in these 18 blocks normalizes.
   * **1 never-normalizing block** (`36`): `not_norm_of_bot`.
   * **19 mixed blocks** (`mixedBlocks = [9, 10, 12, 18, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30,
     31, 32, 33, 34, 37]`): `mixedBlock_has_both` exhibits both a literal normal form (`Normal`)
     and a non-normalizing closed pure-`S` term (`cls = 37`) in every one of the 19 blocks.
   * `block_partition_complete`: every `b < 38` belongs to `alwaysNormBlocks`, `{36}`, or
     `mixedBlocks`.
-/

namespace WeakNormBlocks
open HnfS HeadRec Conv Ncfp BExp HnfProd

/-! ## Section 1: Recursive weak-normalization laws -/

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

theorem norm_S : Normalizing S := ⟨S, .refl S, normal_S⟩

/-- Convertibility preserves `Normalizing` (Church–Rosser). -/
theorem norm_of_conv {t u : Term} (hc : Convertible t u) : Normalizing t ↔ Normalizing u := by
  constructor
  · rintro ⟨n, htn, hnf⟩
    obtain ⟨w, h1, h2⟩ := conv_iff_join.mp (hc.symm.trans (Convertible.of_wsteps htn))
    have e := hnf.wsteps h2
    rw [e] at h1
    exact ⟨n, h1, hnf⟩
  · rintro ⟨n, hun, hnf⟩
    obtain ⟨w, h1, h2⟩ := conv_iff_join.mp (hc.trans (Convertible.of_wsteps hun))
    have e := hnf.wsteps h2
    rw [e] at h1
    exact ⟨n, h1, hnf⟩

theorem norm_S1_iff {a : Term} (ha : PureS a) : Normalizing (S ⬝ a) ↔ Normalizing a := by
  constructor
  · rintro ⟨n, h, hnf⟩
    obtain ⟨a', e, ha'⟩ := hnf1_wsteps (.app .S ha) h
    rw [e] at hnf
    exact ⟨a', ha', fun u s => hnf (S ⬝ u) (.right S s)⟩
  · rintro ⟨n, h, hnf⟩
    exact ⟨S ⬝ n, WSteps.right S h, normal_S1 hnf⟩

theorem norm_S2_iff {a b : Term} (ha : PureS a) (hb : PureS b) :
    Normalizing (S ⬝ a ⬝ b) ↔ Normalizing a ∧ Normalizing b := by
  constructor
  · rintro ⟨n, h, hnf⟩
    obtain ⟨a', b', e, ha', hb'⟩ := hnf2_wsteps (.app (.app .S ha) hb) h
    rw [e] at hnf
    exact ⟨⟨a', ha', fun u s => hnf (S ⬝ u ⬝ b') (.left b' (.right S s))⟩,
           ⟨b', hb', fun u s => hnf (S ⬝ a' ⬝ u) (.right (S ⬝ a') s)⟩⟩
  · rintro ⟨⟨na, ha', nfa⟩, ⟨nb, hb', nfb⟩⟩
    exact ⟨S ⬝ na ⬝ nb,
      (WSteps.left b (WSteps.right S ha')).trans (WSteps.right (S ⬝ na) hb'),
      normal_S2 nfa nfb⟩

/-- Every closed pure-`S` normal form is a head normal form (`S`, `S ⬝ a`, or `S ⬝ a ⬝ b`). -/
theorem normal_isHnf {n : Term} (hn : PureS n) (hN : Normal n) : IsHnf n := by
  cases hn with
  | S => exact .inl rfl
  | @app f x hf hx =>
    cases hf with
    | S => exact .inr (.inl ⟨x, rfl⟩)
    | @app g y hg hy =>
      cases hg with
      | S => exact .inr (.inr ⟨y, x, rfl⟩)
      | @app h z hh hz =>
        exfalso
        have hstep : ∀ {u : Term}, PureS u → (∀ w, ¬ WStep u w) →
            u = S ∨ (∃ a, u = S ⬝ a) ∨ (∃ a b, u = S ⬝ a ⬝ b) := by
          intro u hu
          induction hu with
          | S => intro _; exact .inl rfl
          | @app u₁ u₂ hu₁ _ ih₁ _ =>
            intro hnu
            have hnu₁ : ∀ w, ¬ WStep u₁ w := fun w s => hnu (w ⬝ u₂) (.left u₂ s)
            rcases ih₁ hnu₁ with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
            · exact .inr (.inl ⟨u₂, rfl⟩)
            · exact .inr (.inr ⟨a, u₂, rfl⟩)
            · exact absurd (.S a b u₂) (hnu _)
        have h3 := hstep (.app (.app (.app hh hz) hy) hx) hN
        rcases h3 with e | ⟨_, e⟩ | ⟨_, _, e⟩
        · cases e
        · cases e
        · injection e with e1 _; injection e1 with e2 _; cases e2

/-- Every hnf-less term (`fold t = 36`) is non-normalizing. -/
theorem not_norm_of_bot {t : Term} (ht : PureS t) (h36 : fold t = 36) : ¬ Normalizing t := by
  rintro ⟨n, htn, hN⟩
  have ⟨hnp, ef⟩ := fold_wsteps htn ht
  rw [h36] at ef
  exact fold_hnf hnp (normal_isHnf hnp hN) ef

/-! ## Section 2: 39-state productivity rejection (`cls t = 37 → ¬ Normalizing t`) -/

/-- `S ⬝ a` and `S ⬝ a ⬝ b` preserve `cls ≠ 37`. -/
def clsNormB : Bool :=
  (r39.all fun a => (a == 37) || (γ 0 a != 37)) &&
  (r39.all fun a => r39.all fun b => (a == 37) || (b == 37) || (γ (γ 0 a) b != 37))

theorem clsNormB_eq : clsNormB = true := by decide +kernel

/-- Every closed pure-`S` normal form has `cls n ≠ 37`. -/
theorem cls_ne_37_of_normal : ∀ {n : Term}, PureS n → Normal n → cls n ≠ 37 := by
  have hb := clsNormB_eq
  simp only [clsNormB, r39, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq] at hb
  intro n hn hN
  induction hn with
  | S => decide
  | @app f x hf hx ihf ihx =>
    rcases normal_isHnf (.app hf hx) hN with e | ⟨a, e⟩ | ⟨a, b, e⟩
    · cases e
    · injection e with ef ea
      have hna : Normal x := fun u s => hN (f ⬝ u) (.right f s)
      have hx37 : cls x ≠ 37 := ihx hna
      rw [ef]
      exact (hb.1 (cls x) (cls_lt hx)).resolve_left hx37
    · injection e with ef eb
      have hnb : Normal x := fun u s => hN (f ⬝ u) (.right f s)
      have hx37 : cls x ≠ 37 := ihx hnb
      have hf37 : cls f ≠ 37 := ihf (fun u s => hN (u ⬝ x) (.left x s))
      rw [ef] at hf hf37
      have ha := hf.app_inv.2
      have ha37 : cls a ≠ 37 := by
        intro ha37
        have e37 : cls (S ⬝ a) = 37 := by
          show γ 0 (cls a) = 37; rw [ha37]; exact absorbR (by decide)
        exact hf37 e37
      rw [ef]
      show γ (γ 0 (cls a)) (cls x) ≠ 37
      rcases hb.2 (cls a) (cls_lt ha) (cls x) (cls_lt hx) with (h | h) | h
      · exact absurd h ha37
      · exact absurd h hx37
      · exact h

/-- **39-state productivity rejection**: any closed pure-`S` term with `cls t = 37` is
non-normalizing. -/
theorem not_norm_of_cls_37 {t : Term} (ht : PureS t) (h37 : cls t = 37) : ¬ Normalizing t := by
  rintro ⟨n, htn, hN⟩
  have hnp := (fold_wsteps htn ht).1
  have e := wsteps_cls htn ht
  rw [h37] at e
  exact cls_ne_37_of_normal hnp hN e

/-! ## Section 3: Exact 18 / 1 / 19 weak-normalization partition of all 38 blocks -/

/-- The 18 blocks of `HnfS.fold` in which every closed pure-`S` term normalizes. -/
def alwaysNormBlocks : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 16, 17, 19, 24, 35]

/-- The 19 mixed blocks of `HnfS.fold` (each contains both normalizing and non-normalizing terms). -/
def mixedBlocks : List Nat :=
  [9, 10, 12, 18, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 37]

/-- Finite check: exact `(u, v)` decompositions for the 18 always-normalizing blocks. -/
def alwaysNormDecompB : Bool :=
  (r38.all fun u => r38.all fun v => (β u v != 2) || (u == 0 && v == 1)) &&
  (r38.all fun u => r38.all fun v => (β u v != 4) || (u == 0 && v == 2)) &&
  (r38.all fun u => r38.all fun v => (β u v != 5) || (u == 0 && v == 3)) &&
  (r38.all fun u => r38.all fun v => (β u v != 7) || (u == 2 && v == 0)) &&
  (r38.all fun u => r38.all fun v => (β u v != 8) || (u == 0 && v == 4)) &&
  (r38.all fun u => r38.all fun v => (β u v != 11) || (u == 0 && v == 7)) &&
  (r38.all fun u => r38.all fun v => (β u v != 13) || (u == 2 && v == 1)) &&
  (r38.all fun u => r38.all fun v => (β u v != 14) ||
    ((u == 2 && v == 2) || (u == 3 && v == 1) || (u == 7 && v == 0) || (u == 8 && v == 0))) &&
  (r38.all fun u => r38.all fun v => (β u v != 15) || (u == 4 && v == 0)) &&
  (r38.all fun u => r38.all fun v => (β u v != 16) || (u == 5 && v == 0)) &&
  (r38.all fun u => r38.all fun v => (β u v != 19) || (u == 0 && v == 15)) &&
  (r38.all fun u => r38.all fun v => (β u v != 24) || (u == 5 && v == 1)) &&
  (r38.all fun u => r38.all fun v => (β u v != 35) || (u == 19 && v == 0))

theorem alwaysNormDecompB_eq : alwaysNormDecompB = true := by decide +kernel

theorem tower_normal : ∀ k : Nat, Normal (tower k)
  | 0 => normal_S1 normal_S
  | k + 1 => normal_S1 (tower_normal k)

theorem norm_of_fold_in_tower {t : Term} (ht : PureS t) (h : fold t ∈ [1, 2, 4, 8, 17]) :
    Normalizing t := by
  obtain ⟨k, ek⟩ := tower_of_fold ht h
  exact ⟨t, .refl t, ek ▸ tower_normal k⟩

theorem shape2 {t : Term} (ht : PureS t) (h : fold t = 2) : t = S ⬝ (S ⬝ S) := by
  have hb := alwaysNormDecompB_eq
  simp only [alwaysNormDecompB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases ht with
  | S => cases h
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ := (hb.1.1.1.1.1.1.1.1.1.1.1.1 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left (fun hn => hn h)
    rw [(fold_eq_zero hu).mp eu, shape1 hv ev]

theorem shape4 {t : Term} (ht : PureS t) (h : fold t = 4) : t = S ⬝ (S ⬝ (S ⬝ S)) := by
  have hb := alwaysNormDecompB_eq
  simp only [alwaysNormDecompB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases ht with
  | S => cases h
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ := (hb.1.1.1.1.1.1.1.1.1.1.1.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left (fun hn => hn h)
    rw [(fold_eq_zero hu).mp eu, shape2 hv ev]

theorem shape5 {t : Term} (ht : PureS t) (h : fold t = 5) : t = S ⬝ (S ⬝ S ⬝ S) := by
  have hb := alwaysNormDecompB_eq
  simp only [alwaysNormDecompB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases ht with
  | S => cases h
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ := (hb.1.1.1.1.1.1.1.1.1.1.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left (fun hn => hn h)
    rw [(fold_eq_zero hu).mp eu, shape3 hv ev]

theorem shape7 {t : Term} (ht : PureS t) (h : fold t = 7) : t = S ⬝ (S ⬝ S) ⬝ S := by
  have hb := alwaysNormDecompB_eq
  simp only [alwaysNormDecompB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases ht with
  | S => cases h
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ := (hb.1.1.1.1.1.1.1.1.1.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left (fun hn => hn h)
    rw [shape2 hu eu, (fold_eq_zero hv).mp ev]

theorem shape8 {t : Term} (ht : PureS t) (h : fold t = 8) : t = S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) := by
  have hb := alwaysNormDecompB_eq
  simp only [alwaysNormDecompB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases ht with
  | S => cases h
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ := (hb.1.1.1.1.1.1.1.1.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left (fun hn => hn h)
    rw [(fold_eq_zero hu).mp eu, shape4 hv ev]

theorem shape15 {t : Term} (ht : PureS t) (h : fold t = 15) : t = S ⬝ (S ⬝ (S ⬝ S)) ⬝ S := by
  have hb := alwaysNormDecompB_eq
  simp only [alwaysNormDecompB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases ht with
  | S => cases h
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ := (hb.1.1.1.1.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left (fun hn => hn h)
    rw [shape4 hu eu, (fold_eq_zero hv).mp ev]

theorem shape19 {t : Term} (ht : PureS t) (h : fold t = 19) :
    t = S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S) := by
  have hb := alwaysNormDecompB_eq
  simp only [alwaysNormDecompB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases ht with
  | S => cases h
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ := (hb.1.1.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left (fun hn => hn h)
    rw [(fold_eq_zero hu).mp eu, shape15 hv ev]

/-- **All 18 always-normalizing blocks**: every closed pure-`S` term with
`fold t ∈ alwaysNormBlocks` normalizes. -/
theorem normalizing_of_alwaysNormBlock {t : Term} (ht : PureS t) (h : fold t ∈ alwaysNormBlocks) :
    Normalizing t := by
  have hb := alwaysNormDecompB_eq
  simp only [alwaysNormDecompB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hb
  simp only [alwaysNormBlocks, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h11 | h13 | h14 | h15 | h16 | h17 | h19 | h24 | h35
  · rw [(fold_eq_zero ht).mp h0]; exact norm_S
  · exact norm_of_fold_in_tower ht (by simp [h1])
  · exact norm_of_fold_in_tower ht (by simp [h2])
  · rw [shape3 ht h3]; exact ⟨_, .refl _, normal_S2 normal_S normal_S⟩
  · exact norm_of_fold_in_tower ht (by simp [h4])
  · rw [shape5 ht h5]; exact ⟨_, .refl _, normal_S1 (normal_S2 normal_S normal_S)⟩
  · rcases shape6 ht h6 with e | e
    · rw [e]; exact ⟨_, .refl _, normal_S2 normal_S (normal_S1 normal_S)⟩
    · rw [e]; exact ⟨S ⬝ S ⬝ (S ⬝ S), .step (.S S S S) (.refl _), normal_S2 normal_S (normal_S1 normal_S)⟩
  · rw [shape7 ht h7]; exact ⟨_, .refl _, normal_S2 (normal_S1 normal_S) normal_S⟩
  · exact norm_of_fold_in_tower ht (by simp [h8])
  · cases ht with
    | S => cases h11
    | @app u v hu hv =>
      obtain ⟨eu, ev⟩ := (hb.1.1.1.1.1.1.1.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left (fun hn => hn h11)
      rw [(fold_eq_zero hu).mp eu, shape7 hv ev]
      exact ⟨_, .refl _, normal_S1 (normal_S2 (normal_S1 normal_S) normal_S)⟩
  · cases ht with
    | S => cases h13
    | @app u v hu hv =>
      obtain ⟨eu, ev⟩ := (hb.1.1.1.1.1.1.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left (fun hn => hn h13)
      rw [shape2 hu eu, shape1 hv ev]
      exact ⟨_, .refl _, normal_S2 (normal_S1 normal_S) (normal_S1 normal_S)⟩
  · cases ht with
    | S => cases h14
    | @app u v hu hv =>
      have h14' := (hb.1.1.1.1.1.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left (fun hn => hn h14)
      rcases h14' with (((⟨eu, ev⟩ | ⟨eu, ev⟩) | ⟨eu, ev⟩) | ⟨eu, ev⟩)
      · rw [shape2 hu eu, shape2 hv ev]
        exact ⟨_, .refl _, normal_S2 (normal_S1 normal_S) (normal_S1 (normal_S1 normal_S))⟩
      · rw [shape3 hu eu, shape1 hv ev]
        exact ⟨S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)), .step (.S S S (S ⬝ S)) (.refl _),
          normal_S2 (normal_S1 normal_S) (normal_S1 (normal_S1 normal_S))⟩
      · rw [shape7 hu eu, (fold_eq_zero hv).mp ev]
        exact ⟨S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)),
          .step (.S (S ⬝ S) S S) (.step (.S S S (S ⬝ S)) (.refl _)),
          normal_S2 (normal_S1 normal_S) (normal_S1 (normal_S1 normal_S))⟩
      · rw [shape8 hu eu, (fold_eq_zero hv).mp ev]
        exact ⟨_, .refl _, normal_S2 (normal_S1 (normal_S1 (normal_S1 normal_S))) normal_S⟩
  · rw [shape15 ht h15]; exact ⟨_, .refl _, normal_S2 (normal_S1 (normal_S1 normal_S)) normal_S⟩
  · cases ht with
    | S => cases h16
    | @app u v hu hv =>
      obtain ⟨eu, ev⟩ := (hb.1.1.1.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left (fun hn => hn h16)
      rw [shape5 hu eu, (fold_eq_zero hv).mp ev]
      exact ⟨_, .refl _, normal_S2 (normal_S2 normal_S normal_S) normal_S⟩
  · exact norm_of_fold_in_tower ht (by simp [h17])
  · rw [shape19 ht h19]
    exact ⟨_, .refl _, normal_S1 (normal_S2 (normal_S1 (normal_S1 normal_S)) normal_S)⟩
  · cases ht with
    | S => cases h24
    | @app u v hu hv =>
      obtain ⟨eu, ev⟩ := (hb.1.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left (fun hn => hn h24)
      rw [shape5 hu eu, shape1 hv ev]
      exact ⟨_, .refl _, normal_S2 (normal_S2 normal_S normal_S) (normal_S1 normal_S)⟩
  · cases ht with
    | S => cases h35
    | @app u v hu hv =>
      obtain ⟨eu, ev⟩ := (hb.2 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left (fun hn => hn h35)
      rw [shape19 hu eu, (fold_eq_zero hv).mp ev]
      exact ⟨_, .refl _, normal_S2 (normal_S2 (normal_S1 (normal_S1 normal_S)) normal_S) normal_S⟩

/-- Smallest closed pure-`S` term of block `36` (`fold botTerm = 36`, `cls botTerm = 37`). -/
def botTerm : Term := S ⬝ (S ⬝ S ⬝ S) ⬝ S ⬝ (S ⬝ S ⬝ S)

/-- Explicit literal normal-form witness for each of the 19 mixed blocks. -/
def nfWit : Nat → Term
  | 9  => S ⬝ (S ⬝ (S ⬝ S ⬝ S))
  | 10 => S ⬝ (S ⬝ S ⬝ (S ⬝ S))
  | 12 => S ⬝ S ⬝ (S ⬝ (S ⬝ S))
  | 18 => S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))
  | 20 => S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S)
  | 21 => S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S)
  | 22 => S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)
  | 23 => S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))
  | 25 => S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ S
  | 26 => S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ S
  | 27 => S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S))))
  | 28 => S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))
  | 29 => S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))
  | 30 => S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ S)
  | 31 => S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ S)
  | 32 => S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S))
  | 33 => S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S)
  | 34 => S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S))) ⬝ S
  | 37 => S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S
  | _  => S

/-- Explicit non-normalizing witness (`cls = 37`) for each of the 19 mixed blocks. -/
def nonNormWit : Nat → Term
  | 9  => S ⬝ (S ⬝ (S ⬝ S ⬝ botTerm))
  | 10 => S ⬝ (S ⬝ S ⬝ botTerm)
  | 12 => S ⬝ S ⬝ botTerm
  | 18 => S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ botTerm))
  | 20 => S ⬝ (S ⬝ (S ⬝ S ⬝ botTerm) ⬝ S)
  | 21 => S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ botTerm)
  | 22 => S ⬝ S ⬝ botTerm ⬝ (S ⬝ (S ⬝ S))
  | 23 => S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ botTerm)
  | 25 => S ⬝ S ⬝ botTerm ⬝ (S ⬝ S ⬝ S)
  | 26 => S ⬝ (S ⬝ S ⬝ botTerm) ⬝ S
  | 27 => S ⬝ botTerm
  | 28 => S ⬝ (S ⬝ S ⬝ botTerm ⬝ (S ⬝ (S ⬝ S)))
  | 29 => S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ botTerm))
  | 30 => S ⬝ (S ⬝ S) ⬝ botTerm
  | 31 => S ⬝ botTerm ⬝ (S ⬝ S)
  | 32 => S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ botTerm)
  | 33 => S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ botTerm)
  | 34 => S ⬝ S ⬝ botTerm ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S)
  | 37 => S ⬝ (S ⬝ S ⬝ botTerm ⬝ (S ⬝ (S ⬝ S))) ⬝ S
  | _  => botTerm

/-- Boolean normal-form checker for closed pure-`S` terms. -/
def isNormalB : Term → Bool
  | .S => true
  | .app .S a => isNormalB a
  | .app (.app .S a) b => isNormalB a && isNormalB b
  | _ => false

theorem normal_of_isNormalB : ∀ t : Term, isNormalB t = true → PureS t ∧ Normal t
  | .S, _ => ⟨.S, normal_S⟩
  | .K, h => by cases h
  | .I, h => by cases h
  | .app .S a, h =>
    let ⟨ha, hna⟩ := normal_of_isNormalB a h
    ⟨.app .S ha, normal_S1 hna⟩
  | .app (.app .S a) b, h => by
    simp only [isNormalB, Bool.and_eq_true] at h
    obtain ⟨ha, hna⟩ := normal_of_isNormalB a h.1
    obtain ⟨hb, hnb⟩ := normal_of_isNormalB b h.2
    exact ⟨.app (.app .S ha) hb, normal_S2 hna hnb⟩
  | .app .K _, h => by cases h
  | .app .I _, h => by cases h
  | .app (.app .K _) _, h => by cases h
  | .app (.app .I _) _, h => by cases h
  | .app (.app (.app _ _) _) _, h => by cases h

def isPureSB : Term → Bool
  | .S => true
  | .app f x => isPureSB f && isPureSB x
  | _ => false

theorem pureS_of_isPureSB : ∀ t : Term, isPureSB t = true → PureS t
  | .S, _ => .S
  | .app f x, h => by
    simp only [isPureSB, Bool.and_eq_true] at h
    exact .app (pureS_of_isPureSB f h.1) (pureS_of_isPureSB x h.2)
  | .K, h => by cases h
  | .I, h => by cases h

def mixedWitB : Bool :=
  mixedBlocks.all fun b =>
    isNormalB (nfWit b) && (fold (nfWit b) == b) &&
    isPureSB (nonNormWit b) && (fold (nonNormWit b) == b) && (cls (nonNormWit b) == 37)

theorem mixedWitB_eq : mixedWitB = true := by decide +kernel

/-- **All 19 mixed blocks genuinely contain both normalizing and non-normalizing closed pure-`S`
terms**. -/
theorem mixedBlock_has_both {b : Nat} (hb : b ∈ mixedBlocks) :
    (∃ t, PureS t ∧ fold t = b ∧ Normalizing t) ∧
    (∃ t, PureS t ∧ fold t = b ∧ ¬ Normalizing t) := by
  have h := mixedWitB_eq
  simp only [mixedWitB, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hnf, efnf⟩, hpnn⟩, efnn⟩, hcls⟩ := h b hb
  obtain ⟨hpnf, hN⟩ := normal_of_isNormalB _ hnf
  have hp2 := pureS_of_isPureSB _ hpnn
  exact ⟨⟨nfWit b, hpnf, efnf, nfWit b, .refl _, hN⟩,
         ⟨nonNormWit b, hp2, efnn, not_norm_of_cls_37 hp2 hcls⟩⟩

/-- **Completeness of the 18 / 1 / 19 partition**: every block `b < 38` is always-normalizing,
never-normalizing (`36`), or mixed. -/
def partitionB : Bool :=
  r38.all fun b => (b ∈ alwaysNormBlocks) || (b == 36) || (b ∈ mixedBlocks)

theorem partitionB_eq : partitionB = true := by decide +kernel

theorem block_partition_complete {b : Nat} (hb : b < 38) :
    b ∈ alwaysNormBlocks ∨ b = 36 ∨ b ∈ mixedBlocks := by
  have h := partitionB_eq
  simp only [partitionB, r38, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  rcases h b hb with (h1 | h2) | h3
  · exact .inl h1
  · exact .inr (.inl h2)
  · exact .inr (.inr h3)

end WeakNormBlocks
