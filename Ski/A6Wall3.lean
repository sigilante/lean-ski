import Ski.A6B14Wall3
import Ski.S11Teeth
open Term

/-!
# Open Question A6 Wall 3: Infinite-Tooth Spectra, Minimum-Size Move-B Obstructions, & Wall 1/2 Normalizing Sweeps

Extending `Ski.A6B14Wall3` (#257) and `Ski.S11Teeth` (S11), this module establishes structural
Wall 3 theorems for the three flagship hnf-less fixed-point families (`p ⬝ p =_β p`, Block 16
`S (S S S) S ⬝ t =_β t`, Block 24 `S (S S S) (S S) ⬝ t =_β t`) plus new Wall 1/2 normalizing
eliminations, all strictly constructive (`{propext, Quot.sound}` only, zero `Classical.choice`,
zero `native_decide`):

## Part 1 — Exact Infinite-Tooth & Rest Spectra (`S11.restN`, `S11.tooth`)
- **`diag_inf_teeth`**: every closed pure-`S` diagonal fixed point `p ⬝ p =_β p` has `¬ HasHnf p`
  and satisfies `Convertible (S11.restN n p) p ∧ Convertible (S11.tooth (n + 1) p) p` for EVERY
  `n : Nat`.
- **`block16_inf_teeth`**: every Block 16 fixed point `f ⬝ t =_β t` (`fold f = 16`) has `¬ HasHnf t`
  and an exact period-2 infinite rest/tooth spectrum for EVERY `k : Nat`:
  `restN (2*k) t =_β t`, `restN (2*k+1) t =_β t ⬝ (S ⬝ t)`,
  `tooth (2*k+1) t =_β S ⬝ t ⬝ (S ⬝ t)`, `tooth (2*k+2) t =_β S ⬝ t`.
- **`block24_inf_teeth`**: every Block 24 fixed point `f ⬝ t =_β t` (`fold f = 24`) has `¬ HasHnf t`
  and an exact period-2 infinite rest/tooth spectrum for EVERY `k : Nat`:
  `restN (2*k) t =_β t`, `restN (2*k+1) t =_β t ⬝ (S ⬝ S ⬝ t)`,
  `tooth (2*k+1) t =_β S ⬝ t ⬝ (S ⬝ S ⬝ t)`, `tooth (2*k+2) t =_β S ⬝ S ⬝ t`.

## Part 2 — Minimum-Size Move-B Obstructions for Wall 3 (Forcing `k ≥ 1` & `k ≥ 2` Move-B Steps)
- **`diag_min_no_0step`**: any minimum-size representative `u = a ⬝ b` of `p ⬝ p =_β p` has
  `fold a ≠ 36` (no 0-step first stable frame; must take `k ≥ 1` Move-B steps).
- **`block16_min_no_0step`** & **`block16_shift_min_no_1step`**: in the 2-class union
  `{z | Convertible z t ∨ Convertible z (t ⬝ (S ⬝ t))}` of a Block 16 fixed point, every
  minimum-size member `u = a ⬝ b` has `fold a ≠ 36`, AND if `Convertible u (t ⬝ (S ⬝ t))`, then
  `¬ ∃ a₁ b₁, Steps a (S ⬝ a₁ ⬝ b₁) ∧ fold (a₁ ⬝ b) = 36` (forcing `k ≥ 2` Move-B steps!).
- **`block24_min_no_0step`** & **`block24_shift_min_1step_forces_nonlit`**: in the 2-class union
  `{z | Convertible z t ∨ Convertible z (t ⬝ (S ⬝ S ⬝ t))}` of a Block 24 fixed point, every
  minimum-size member `u = a ⬝ b` has `fold a ≠ 36`, AND if `Convertible u (t ⬝ (S ⬝ S ⬝ t))`
  reaches its first stable frame in 1 Move-B step (`Steps a (S ⬝ a₁ ⬝ b₁) ∧ fold (a₁ ⬝ b) = 36`),
  then `b₁ ⬝ b` cannot be literal `S ⬝ S ⬝ d` and must reduce via `Ncfp.lemma_TD` to
  `S ⬝ S ⬝ y ⬝ S` with `fold y ≠ 36` and `Convertible (y ⬝ S) t` (ruling out `fold y = 36` by
  the tooth-fold mismatch `0 ≠ 31`!).

## Part 3 — Wall 2 (Block 30) & Wall 1 (Block 12) Normalizing Sweeps
- **`norm_of_fold24`**: every closed pure-`S` term with `fold r = 24` is `Normalizing`.
- **`no_fp_block30_2_20_24`**, **`no_fp_block30_2_10_06`**, **`no_fp_block30_2_5`**:
  unconditional kills of Block 30 `(2, 20)` (`fold r = 24`), `(2, 10)` (`fold r = 6`), and `(2, 5)`.
- **`no_fp_block12_y20_24`**: unconditional kill of Wall 1 Block 12 `f →* S ⬝ S ⬝ (S ⬝ r)` with
  `fold r = 24`.
-/

namespace A6Wall3
open HnfS HeadRec Conv Ncfp PointwiseFixedPoint A6Frontier A6Close A6Walls
open ClassicOpen A6Close2 A6Wall2Diag ClassicOpen2 A6Wrap A6Wall2Close A6W30Close A6B14Wall3

/-! ## Part 1: Exact Infinite-Tooth & Rest Spectra for Wall 3 -/

section Part1InfiniteTeeth

/-- Helper: `β 36 y = 36` for all `y < 38`. -/
theorem beta_36_left : ∀ y < 38, β 36 y = 36 := by decide

/-- Helper: if `fold f = 36`, then `f ⬝ w` has `rest1 (f ⬝ w) = f` and `tooth1 (f ⬝ w) = w`. -/
theorem rest1_tooth1_of_bot_app {f w : Term} (hf : PureS f) (hw : PureS w) (hf36 : fold f = 36) :
    S11.rest1 (f ⬝ w) = f ∧ S11.tooth1 (f ⬝ w) = w := by
  have hfw : PureS (f ⬝ w) := .app hf hw
  have hfw36 : fold (f ⬝ w) = 36 := by
    show β (fold f) (fold w) = 36; rw [hf36]; exact beta_36_left (fold w) (fold_lt hw)
  have hno : ¬ HasHnf (f ⬝ w) := no_hnf_of_bot hfw hfw36
  have hF1 : FirstStable (f ⬝ w) (S11.rest1 (f ⬝ w)) (S11.tooth1 (f ⬝ w)) :=
    S11.first_stable_spec hfw hno
  have hF2 : FirstStable (f ⬝ w) f w :=
    ⟨.refl _, hf36, fun _ _ hs _ => hs⟩
  exact S11.first_stable_unique hfw hF1 hF2

/-- **Diagonal Infinite-Tooth Spectrum (`diag_inf_teeth`)**:
every closed pure-`S` diagonal fixed point `p ⬝ p =_β p` has `¬ HasHnf p` and satisfies
`Convertible (S11.restN n p) p ∧ Convertible (S11.tooth (n + 1) p) p` for EVERY `n : Nat`. -/
theorem diag_inf_teeth {p : Term} (hp : PureS p) (hfp : Convertible (p ⬝ p) p) :
    ¬ HasHnf p ∧ ∀ n : Nat,
      Convertible (S11.restN n p) p ∧ Convertible (S11.tooth (n + 1) p) p := by
  have hp36 : fold p = 36 := (diag_fp_forces_bot_and_self_tooth hp hp hfp (.refl p)).1
  have hno : ¬ HasHnf p := no_hnf_of_bot hp hp36
  have hrt : Convertible (S11.rest1 p) p ∧ Convertible (S11.tooth1 p) p := by
    have hinv := S11.inv_first hp (.app hp hp) hfp.symm hno
    obtain ⟨er, et⟩ := rest1_tooth1_of_bot_app hp hp hp36
    rw [er, et] at hinv
    exact ⟨hinv.2.2, hinv.2.1⟩
  refine ⟨hno, ?_⟩
  intro n
  induction n with
  | zero =>
    exact ⟨.refl p, hrt.2⟩
  | succ n ih =>
    have hpn : PureS (S11.restN n p) := S11.restN_pure hp hno n
    have hnon : ¬ HasHnf (S11.restN n p) := S11.restN_nohnf hp hno n
    have hinv := S11.inv_first hpn hp ih.1 hnon
    have hr1 : Convertible (S11.restN (n + 1) p) p := by
      rw [S11.restN_succ]
      exact hinv.2.2.trans hrt.1
    have hpn1 : PureS (S11.restN (n + 1) p) := S11.restN_pure hp hno (n + 1)
    have hnon1 : ¬ HasHnf (S11.restN (n + 1) p) := S11.restN_nohnf hp hno (n + 1)
    have hinv1 := S11.inv_first hpn1 hp hr1 hnon1
    have ht1 : Convertible (S11.tooth (n + 2) p) p := by
      rw [S11.tooth_succ]
      exact hinv1.2.1.trans hrt.2
    exact ⟨hr1, ht1⟩

/-- Helper: Block 16 one-step unfolding `Convertible t ((t ⬝ (S ⬝ t)) ⬝ (S ⬝ t ⬝ (S ⬝ t)))` and `fold t = 36`. -/
theorem block16_unfold {f t : Term} (hf : PureS f) (ht : PureS t) (hf16 : fold f = 16)
    (hfp : Convertible (f ⬝ t) t) :
    fold t = 36 ∧ Convertible t ((t ⬝ (S ⬝ t)) ⬝ (S ⬝ t ⬝ (S ⬝ t))) := by
  have ht36 : fold t = 36 := (block16_toothFold?_spec hf ht hf16 hfp).1
  have hshape : f = S ⬝ (S ⬝ S ⬝ S) ⬝ S := A6Wrap.shape16 hf hf16
  rw [hshape] at hfp
  have h1 : WSteps (S ⬝ (S ⬝ S ⬝ S) ⬝ S ⬝ t) ((S ⬝ S ⬝ S ⬝ t) ⬝ (S ⬝ t)) :=
    WSteps.single (.S _ _ _)
  have h2 : WSteps ((S ⬝ S ⬝ S ⬝ t) ⬝ (S ⬝ t)) ((S ⬝ t ⬝ (S ⬝ t)) ⬝ (S ⬝ t)) :=
    WSteps.left (S ⬝ t) (WSteps.single (.S _ _ _))
  have h3 : WSteps ((S ⬝ t ⬝ (S ⬝ t)) ⬝ (S ⬝ t)) ((t ⬝ (S ⬝ t)) ⬝ (S ⬝ t ⬝ (S ⬝ t))) :=
    WSteps.single (.S _ _ _)
  have hred : WSteps (S ⬝ (S ⬝ S ⬝ S) ⬝ S ⬝ t) ((t ⬝ (S ⬝ t)) ⬝ (S ⬝ t ⬝ (S ⬝ t))) :=
    h1.trans (h2.trans h3)
  exact ⟨ht36, hfp.symm.trans (Convertible.of_wsteps hred)⟩

/-- **Block 16 Exact Period-2 Infinite-Tooth Spectrum (`block16_inf_teeth`)**:
every Block 16 fixed point `f ⬝ t =_β t` (`fold f = 16`) has `¬ HasHnf t` and exact period-2
rests/teeth for EVERY `k : Nat`. -/
theorem block16_inf_teeth {f t : Term} (hf : PureS f) (ht : PureS t) (hf16 : fold f = 16)
    (hfp : Convertible (f ⬝ t) t) :
    ¬ HasHnf t ∧ ∀ k : Nat,
      Convertible (S11.restN (2 * k) t) t ∧
      Convertible (S11.restN (2 * k + 1) t) (t ⬝ (S ⬝ t)) ∧
      Convertible (S11.tooth (2 * k + 1) t) (S ⬝ t ⬝ (S ⬝ t)) ∧
      Convertible (S11.tooth (2 * k + 2) t) (S ⬝ t) := by
  obtain ⟨ht36, hunf⟩ := block16_unfold hf ht hf16 hfp
  have hno : ¬ HasHnf t := no_hnf_of_bot ht ht36
  have hSt : PureS (S ⬝ t) := .app .S ht
  have htSt : PureS (t ⬝ (S ⬝ t)) := .app ht hSt
  have hStSt : PureS (S ⬝ t ⬝ (S ⬝ t)) := .app hSt hSt
  have htSt36 : fold (t ⬝ (S ⬝ t)) = 36 := by
    show β (fold t) (fold (S ⬝ t)) = 36; rw [ht36]; exact beta_36_left _ (fold_lt hSt)
  have hnoSt : ¬ HasHnf (t ⬝ (S ⬝ t)) := no_hnf_of_bot htSt htSt36
  have hr1_t : Convertible (S11.rest1 t) (t ⬝ (S ⬝ t)) ∧
               Convertible (S11.tooth1 t) (S ⬝ t ⬝ (S ⬝ t)) := by
    have hinv := S11.inv_first ht (.app htSt hStSt) hunf hno
    obtain ⟨er, et⟩ := rest1_tooth1_of_bot_app htSt hStSt htSt36
    rw [er, et] at hinv
    exact ⟨hinv.2.2, hinv.2.1⟩
  have hr1_tSt : S11.rest1 (t ⬝ (S ⬝ t)) = t ∧ S11.tooth1 (t ⬝ (S ⬝ t)) = S ⬝ t :=
    rest1_tooth1_of_bot_app ht hSt ht36
  refine ⟨hno, ?_⟩
  intro k
  induction k with
  | zero =>
    have h1 : Convertible (S11.restN 1 t) (t ⬝ (S ⬝ t)) := hr1_t.1
    have h2 : Convertible (S11.tooth 1 t) (S ⬝ t ⬝ (S ⬝ t)) := hr1_t.2
    have hinv1 := S11.inv_first (S11.restN_pure ht hno 1) htSt h1 (S11.restN_nohnf ht hno 1)
    rw [hr1_tSt.2] at hinv1
    exact ⟨.refl t, h1, h2, hinv1.2.1⟩
  | succ k ih =>
    have h2k1_p : PureS (S11.restN (2 * k + 1) t) := S11.restN_pure ht hno (2 * k + 1)
    have h2k1_no : ¬ HasHnf (S11.restN (2 * k + 1) t) := S11.restN_nohnf ht hno (2 * k + 1)
    have hinv_e := S11.inv_first h2k1_p htSt ih.2.1 h2k1_no
    rw [hr1_tSt.1] at hinv_e
    have heven : Convertible (S11.restN (2 * (k + 1)) t) t := by
      have eq1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [eq1, S11.restN_succ]
      exact hinv_e.2.2
    have h2k2_p : PureS (S11.restN (2 * (k + 1)) t) := S11.restN_pure ht hno (2 * (k + 1))
    have h2k2_no : ¬ HasHnf (S11.restN (2 * (k + 1)) t) := S11.restN_nohnf ht hno (2 * (k + 1))
    have hinv_o := S11.inv_first h2k2_p ht heven h2k2_no
    have hodd : Convertible (S11.restN (2 * (k + 1) + 1) t) (t ⬝ (S ⬝ t)) := by
      rw [S11.restN_succ]
      exact hinv_o.2.2.trans hr1_t.1
    have ht_odd : Convertible (S11.tooth (2 * (k + 1) + 1) t) (S ⬝ t ⬝ (S ⬝ t)) := by
      rw [S11.tooth_succ]
      exact hinv_o.2.1.trans hr1_t.2
    have h2k3_p : PureS (S11.restN (2 * (k + 1) + 1) t) := S11.restN_pure ht hno (2 * (k + 1) + 1)
    have h2k3_no : ¬ HasHnf (S11.restN (2 * (k + 1) + 1) t) := S11.restN_nohnf ht hno (2 * (k + 1) + 1)
    have hinv_t2 := S11.inv_first h2k3_p htSt hodd h2k3_no
    rw [hr1_tSt.2] at hinv_t2
    have ht_even : Convertible (S11.tooth (2 * (k + 1) + 2) t) (S ⬝ t) := by
      have eq2 : 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 := by omega
      rw [eq2, S11.tooth_succ]
      exact hinv_t2.2.1
    exact ⟨heven, hodd, ht_odd, ht_even⟩

/-- Helper: Block 24 one-step unfolding `Convertible t ((t ⬝ (S ⬝ S ⬝ t)) ⬝ (S ⬝ t ⬝ (S ⬝ S ⬝ t)))` and `fold t = 36`. -/
theorem block24_unfold {f t : Term} (hf : PureS f) (ht : PureS t) (hf24 : fold f = 24)
    (hfp : Convertible (f ⬝ t) t) :
    fold t = 36 ∧ Convertible t ((t ⬝ (S ⬝ S ⬝ t)) ⬝ (S ⬝ t ⬝ (S ⬝ S ⬝ t))) := by
  have ht36 : fold t = 36 := (block24_toothFold?_spec hf ht hf24 hfp).1
  have hshape : f = S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S) := A6Wrap.shape24 hf hf24
  rw [hshape] at hfp
  have h1 : WSteps (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S) ⬝ t) ((S ⬝ S ⬝ S ⬝ t) ⬝ (S ⬝ S ⬝ t)) :=
    WSteps.single (.S _ _ _)
  have h2 : WSteps ((S ⬝ S ⬝ S ⬝ t) ⬝ (S ⬝ S ⬝ t)) ((S ⬝ t ⬝ (S ⬝ t)) ⬝ (S ⬝ S ⬝ t)) :=
    WSteps.left (S ⬝ S ⬝ t) (WSteps.single (.S _ _ _))
  have h3 : WSteps ((S ⬝ t ⬝ (S ⬝ t)) ⬝ (S ⬝ S ⬝ t)) ((t ⬝ (S ⬝ S ⬝ t)) ⬝ (S ⬝ t ⬝ (S ⬝ S ⬝ t))) :=
    WSteps.single (.S _ _ _)
  have hred : WSteps (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S) ⬝ t) ((t ⬝ (S ⬝ S ⬝ t)) ⬝ (S ⬝ t ⬝ (S ⬝ S ⬝ t))) :=
    h1.trans (h2.trans h3)
  exact ⟨ht36, hfp.symm.trans (Convertible.of_wsteps hred)⟩

/-- **Block 24 Exact Period-2 Infinite-Tooth Spectrum (`block24_inf_teeth`)**:
every Block 24 fixed point `f ⬝ t =_β t` (`fold f = 24`) has `¬ HasHnf t` and exact period-2
rests/teeth for EVERY `k : Nat`. -/
theorem block24_inf_teeth {f t : Term} (hf : PureS f) (ht : PureS t) (hf24 : fold f = 24)
    (hfp : Convertible (f ⬝ t) t) :
    ¬ HasHnf t ∧ ∀ k : Nat,
      Convertible (S11.restN (2 * k) t) t ∧
      Convertible (S11.restN (2 * k + 1) t) (t ⬝ (S ⬝ S ⬝ t)) ∧
      Convertible (S11.tooth (2 * k + 1) t) (S ⬝ t ⬝ (S ⬝ S ⬝ t)) ∧
      Convertible (S11.tooth (2 * k + 2) t) (S ⬝ S ⬝ t) := by
  obtain ⟨ht36, hunf⟩ := block24_unfold hf ht hf24 hfp
  have hno : ¬ HasHnf t := no_hnf_of_bot ht ht36
  have hSSt : PureS (S ⬝ S ⬝ t) := .app (.app .S .S) ht
  have htSSt : PureS (t ⬝ (S ⬝ S ⬝ t)) := .app ht hSSt
  have hStSSt : PureS (S ⬝ t ⬝ (S ⬝ S ⬝ t)) := .app (.app .S ht) hSSt
  have htSSt36 : fold (t ⬝ (S ⬝ S ⬝ t)) = 36 := by
    show β (fold t) (fold (S ⬝ S ⬝ t)) = 36; rw [ht36]; exact beta_36_left _ (fold_lt hSSt)
  have hr1_t : Convertible (S11.rest1 t) (t ⬝ (S ⬝ S ⬝ t)) ∧
               Convertible (S11.tooth1 t) (S ⬝ t ⬝ (S ⬝ S ⬝ t)) := by
    have hinv := S11.inv_first ht (.app htSSt hStSSt) hunf hno
    obtain ⟨er, et⟩ := rest1_tooth1_of_bot_app htSSt hStSSt htSSt36
    rw [er, et] at hinv
    exact ⟨hinv.2.2, hinv.2.1⟩
  have hr1_tSSt : S11.rest1 (t ⬝ (S ⬝ S ⬝ t)) = t ∧ S11.tooth1 (t ⬝ (S ⬝ S ⬝ t)) = S ⬝ S ⬝ t :=
    rest1_tooth1_of_bot_app ht hSSt ht36
  refine ⟨hno, ?_⟩
  intro k
  induction k with
  | zero =>
    have h1 : Convertible (S11.restN 1 t) (t ⬝ (S ⬝ S ⬝ t)) := hr1_t.1
    have h2 : Convertible (S11.tooth 1 t) (S ⬝ t ⬝ (S ⬝ S ⬝ t)) := hr1_t.2
    have hinv1 := S11.inv_first (S11.restN_pure ht hno 1) htSSt h1 (S11.restN_nohnf ht hno 1)
    rw [hr1_tSSt.2] at hinv1
    exact ⟨.refl t, h1, h2, hinv1.2.1⟩
  | succ k ih =>
    have h2k1_p : PureS (S11.restN (2 * k + 1) t) := S11.restN_pure ht hno (2 * k + 1)
    have h2k1_no : ¬ HasHnf (S11.restN (2 * k + 1) t) := S11.restN_nohnf ht hno (2 * k + 1)
    have hinv_e := S11.inv_first h2k1_p htSSt ih.2.1 h2k1_no
    rw [hr1_tSSt.1] at hinv_e
    have heven : Convertible (S11.restN (2 * (k + 1)) t) t := by
      have eq1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [eq1, S11.restN_succ]
      exact hinv_e.2.2
    have h2k2_p : PureS (S11.restN (2 * (k + 1)) t) := S11.restN_pure ht hno (2 * (k + 1))
    have h2k2_no : ¬ HasHnf (S11.restN (2 * (k + 1)) t) := S11.restN_nohnf ht hno (2 * (k + 1))
    have hinv_o := S11.inv_first h2k2_p ht heven h2k2_no
    have hodd : Convertible (S11.restN (2 * (k + 1) + 1) t) (t ⬝ (S ⬝ S ⬝ t)) := by
      rw [S11.restN_succ]
      exact hinv_o.2.2.trans hr1_t.1
    have ht_odd : Convertible (S11.tooth (2 * (k + 1) + 1) t) (S ⬝ t ⬝ (S ⬝ S ⬝ t)) := by
      rw [S11.tooth_succ]
      exact hinv_o.2.1.trans hr1_t.2
    have h2k3_p : PureS (S11.restN (2 * (k + 1) + 1) t) := S11.restN_pure ht hno (2 * (k + 1) + 1)
    have h2k3_no : ¬ HasHnf (S11.restN (2 * (k + 1) + 1) t) := S11.restN_nohnf ht hno (2 * (k + 1) + 1)
    have hinv_t2 := S11.inv_first h2k3_p htSSt hodd h2k3_no
    rw [hr1_tSSt.2] at hinv_t2
    have ht_even : Convertible (S11.tooth (2 * (k + 1) + 2) t) (S ⬝ S ⬝ t) := by
      have eq2 : 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 := by omega
      rw [eq2, S11.tooth_succ]
      exact hinv_t2.2.1
    exact ⟨heven, hodd, ht_odd, ht_even⟩

end Part1InfiniteTeeth

/-! ## Part 2: Minimum-Size Move-B Obstructions for Wall 3 -/

section Part2MinSizeMoveB

/-- **Diagonal Minimum-Size 0-Step Obstruction (`diag_min_no_0step`)**:
for any minimum-size representative `a ⬝ b` of a diagonal fixed point `p ⬝ p =_β p`,
`fold a ≠ 36` (it cannot reach its first stable frame in 0 steps; it must take `k ≥ 1` Move-B steps). -/
theorem diag_min_no_0step {p a b : Term} (hp : PureS p) (ha : PureS a) (hb : PureS b)
    (hfp : Convertible (p ⬝ p) p)
    (hcu : Convertible (a ⬝ b) p)
    (hmin : ∀ z, PureS z → Convertible z p → sz (a ⬝ b) ≤ sz z) :
    fold a ≠ 36 := by
  intro ha36
  have hno_p : ¬ HasHnf p := (diag_inf_teeth hp hfp).1
  have hinv := S11.inv_first (.app ha hb) hp hcu (S11.inv_nohnf hp (.app ha hb) hcu.symm hno_p)
  obtain ⟨er, _⟩ := rest1_tooth1_of_bot_app ha hb ha36
  rw [er] at hinv
  have hr1p : Convertible (S11.rest1 p) p := (diag_inf_teeth hp hfp).2 1 |>.1
  have hle := hmin a ha (hinv.2.2.trans hr1p)
  have hlt : sz a < sz (a ⬝ b) := by simp only [sz]; have := sz_pos b; omega
  omega

/-- **Block 16 Minimum-Size 0-Step Obstruction (`block16_min_no_0step`)**:
in the 2-class union `{z | Convertible z t ∨ Convertible z (t ⬝ (S ⬝ t))}` of a Block 16 fixed
point, EVERY minimum-size member `a ⬝ b` has `fold a ≠ 36` (must take `k ≥ 1` Move-B steps). -/
theorem block16_min_no_0step {f t a b : Term} (hf : PureS f) (ht : PureS t)
    (ha : PureS a) (hb : PureS b) (hf16 : fold f = 16) (hfp : Convertible (f ⬝ t) t)
    (hmem : Convertible (a ⬝ b) t ∨ Convertible (a ⬝ b) (t ⬝ (S ⬝ t)))
    (hmin : ∀ z, PureS z → (Convertible z t ∨ Convertible z (t ⬝ (S ⬝ t))) → sz (a ⬝ b) ≤ sz z) :
    fold a ≠ 36 := by
  intro ha36
  obtain ⟨hno, hspec⟩ := block16_inf_teeth hf ht hf16 hfp
  obtain ⟨ht36, _⟩ := block16_unfold hf ht hf16 hfp
  have hSt : PureS (S ⬝ t) := .app .S ht
  have htSt : PureS (t ⬝ (S ⬝ t)) := .app ht hSt
  have htSt36 : fold (t ⬝ (S ⬝ t)) = 36 := by
    show β (fold t) (fold (S ⬝ t)) = 36; rw [ht36]; exact beta_36_left _ (fold_lt hSt)
  have hnoSt : ¬ HasHnf (t ⬝ (S ⬝ t)) := no_hnf_of_bot htSt htSt36
  obtain ⟨er, _⟩ := rest1_tooth1_of_bot_app ha hb ha36
  have hlt : sz a < sz (a ⬝ b) := by simp only [sz]; have := sz_pos b; omega
  rcases hmem with hct | hctSt
  · have hinv := S11.inv_first (.app ha hb) ht hct (S11.inv_nohnf ht (.app ha hb) hct.symm hno)
    rw [er] at hinv
    have hr1 : Convertible (S11.rest1 t) (t ⬝ (S ⬝ t)) := (hspec 0).2.1
    have hle := hmin a ha (.inr (hinv.2.2.trans hr1))
    omega
  · have hinv := S11.inv_first (.app ha hb) htSt hctSt (S11.inv_nohnf htSt (.app ha hb) hctSt.symm hnoSt)
    rw [er, (rest1_tooth1_of_bot_app ht hSt ht36).1] at hinv
    have hle := hmin a ha (.inl hinv.2.2)
    omega

/-- **Block 16 Shift-Class 1-Step Move-B Obstruction (`block16_shift_min_no_1step`)**:
if a minimum-size member `a ⬝ b` of `{t, t ⬝ (S ⬝ t)}` lies in the shifted class `t ⬝ (S ⬝ t)`,
it CANNOT reach its first stable frame in 1 Move-B step (forcing `k ≥ 2` Move-B steps!). -/
theorem block16_shift_min_no_1step {f t a b : Term} (hf : PureS f) (ht : PureS t)
    (ha : PureS a) (hb : PureS b) (hf16 : fold f = 16) (hfp : Convertible (f ⬝ t) t)
    (hctSt : Convertible (a ⬝ b) (t ⬝ (S ⬝ t)))
    (hmin : ∀ z, PureS z → (Convertible z t ∨ Convertible z (t ⬝ (S ⬝ t))) → sz (a ⬝ b) ≤ sz z) :
    ¬ ∃ a₁ b₁, Steps a (S ⬝ a₁ ⬝ b₁) ∧ fold (a₁ ⬝ b) = 36 := by
  rintro ⟨a₁, b₁, hsa, ha₁b36⟩
  obtain ⟨ht36, _⟩ := block16_unfold hf ht hf16 hfp
  have hSt : PureS (S ⬝ t) := .app .S ht
  have htSt : PureS (t ⬝ (S ⬝ t)) := .app ht hSt
  have htSt36 : fold (t ⬝ (S ⬝ t)) = 36 := by
    show β (fold t) (fold (S ⬝ t)) = 36; rw [ht36]; exact beta_36_left _ (fold_lt hSt)
  have hnoSt : ¬ HasHnf (t ⬝ (S ⬝ t)) := no_hnf_of_bot htSt htSt36
  have ha₁b₁ := steps_pure ha hsa
  have ha₁ : PureS a₁ := ha₁b₁.app_inv.1.app_inv.2
  have hb₁ : PureS b₁ := ha₁b₁.app_inv.2
  -- `a ⬝ b ↠_h (a₁ ⬝ b) ⬝ (b₁ ⬝ b)`, and `fold (a₁ ⬝ b) = 36`, so `(a₁ ⬝ b) ⬝ (b₁ ⬝ b)` is stable!
  have hsteps : Steps (a ⬝ b) ((a₁ ⬝ b) ⬝ (b₁ ⬝ b)) :=
    (S11.steps_left hsa b).trans (.single (.S a₁ b₁ b))
  have hconv_st : Convertible ((a₁ ⬝ b) ⬝ (b₁ ⬝ b)) (t ⬝ (S ⬝ t)) :=
    (Convertible.of_wsteps hsteps.weak).symm.trans hctSt
  have hp_st : PureS ((a₁ ⬝ b) ⬝ (b₁ ⬝ b)) := .app (.app ha₁ hb) (.app hb₁ hb)
  have hinv := S11.inv_first hp_st htSt hconv_st
    (S11.inv_nohnf htSt hp_st hconv_st.symm hnoSt)
  obtain ⟨_, et1⟩ := rest1_tooth1_of_bot_app (.app ha₁ hb) (.app hb₁ hb) ha₁b36
  obtain ⟨_, et2⟩ := rest1_tooth1_of_bot_app ht hSt ht36
  rw [et1, et2] at hinv
  -- `b₁ ⬝ b =_β S ⬝ t` (1-item HNF!) → by `hnf1_conv`, `b₁ ⬝ b = S ⬝ c` with `c =_β t`, so `b = c =_β t`!
  obtain ⟨c, heq, hct⟩ := hnf1_conv (.app hb₁ hb) ht hinv.2.1
  injection heq with _ ebc
  subst ebc
  have hle := hmin b hb (.inl hct)
  have hlt : sz b < sz (a ⬝ b) := by simp only [sz]; have := sz_pos a; omega
  omega

/-- **Block 24 Minimum-Size 0-Step Obstruction (`block24_min_no_0step`)**:
in the 2-class union `{z | Convertible z t ∨ Convertible z (t ⬝ (S ⬝ S ⬝ t))}` of a Block 24 fixed
point, EVERY minimum-size member `a ⬝ b` has `fold a ≠ 36` (must take `k ≥ 1` Move-B steps). -/
theorem block24_min_no_0step {f t a b : Term} (hf : PureS f) (ht : PureS t)
    (ha : PureS a) (hb : PureS b) (hf24 : fold f = 24) (hfp : Convertible (f ⬝ t) t)
    (hmem : Convertible (a ⬝ b) t ∨ Convertible (a ⬝ b) (t ⬝ (S ⬝ S ⬝ t)))
    (hmin : ∀ z, PureS z → (Convertible z t ∨ Convertible z (t ⬝ (S ⬝ S ⬝ t))) → sz (a ⬝ b) ≤ sz z) :
    fold a ≠ 36 := by
  intro ha36
  obtain ⟨hno, hspec⟩ := block24_inf_teeth hf ht hf24 hfp
  obtain ⟨ht36, _⟩ := block24_unfold hf ht hf24 hfp
  have hSSt : PureS (S ⬝ S ⬝ t) := .app (.app .S .S) ht
  have htSSt : PureS (t ⬝ (S ⬝ S ⬝ t)) := .app ht hSSt
  have htSSt36 : fold (t ⬝ (S ⬝ S ⬝ t)) = 36 := by
    show β (fold t) (fold (S ⬝ S ⬝ t)) = 36; rw [ht36]; exact beta_36_left _ (fold_lt hSSt)
  have hnoSSt : ¬ HasHnf (t ⬝ (S ⬝ S ⬝ t)) := no_hnf_of_bot htSSt htSSt36
  obtain ⟨er, _⟩ := rest1_tooth1_of_bot_app ha hb ha36
  have hlt : sz a < sz (a ⬝ b) := by simp only [sz]; have := sz_pos b; omega
  rcases hmem with hct | hctSSt
  · have hinv := S11.inv_first (.app ha hb) ht hct (S11.inv_nohnf ht (.app ha hb) hct.symm hno)
    rw [er] at hinv
    have hr1 : Convertible (S11.rest1 t) (t ⬝ (S ⬝ S ⬝ t)) := (hspec 0).2.1
    have hle := hmin a ha (.inr (hinv.2.2.trans hr1))
    omega
  · have hinv := S11.inv_first (.app ha hb) htSSt hctSSt (S11.inv_nohnf htSSt (.app ha hb) hctSSt.symm hnoSSt)
    rw [er, (rest1_tooth1_of_bot_app ht hSSt ht36).1] at hinv
    have hle := hmin a ha (.inl hinv.2.2)
    omega

/-- **Block 24 Shift-Class 1-Step Move-B Reduction (`block24_shift_min_1step_forces_nonlit`)**:
if a minimum-size member `a ⬝ b` of `{t, t ⬝ (S ⬝ S ⬝ t)}` lies in the shifted class `t ⬝ (S ⬝ S ⬝ t)`
and reaches its first stable frame in 1 Move-B step (`Steps a (S ⬝ a₁ ⬝ b₁) ∧ fold (a₁ ⬝ b) = 36`),
then `b₁ ⬝ b` cannot be literal `S ⬝ S ⬝ d`, and must reduce via `Ncfp.lemma_TD` to `S ⬝ S ⬝ y ⬝ S`
with `fold y ≠ 36` and `Convertible (y ⬝ S) t` (ruling out `fold y = 36` by `0 ≠ 31`). -/
theorem block24_shift_min_1step_forces_nonlit {f t a b a₁ b₁ : Term}
    (hf : PureS f) (ht : PureS t) (ha : PureS a) (hb : PureS b)
    (hf24 : fold f = 24) (hfp : Convertible (f ⬝ t) t)
    (hctSSt : Convertible (a ⬝ b) (t ⬝ (S ⬝ S ⬝ t)))
    (hmin : ∀ z, PureS z → (Convertible z t ∨ Convertible z (t ⬝ (S ⬝ S ⬝ t))) → sz (a ⬝ b) ≤ sz z)
    (hsa : Steps a (S ⬝ a₁ ⬝ b₁)) (ha₁b36 : fold (a₁ ⬝ b) = 36) :
    ∃ y, PureS y ∧ fold y ≠ 36 ∧ Convertible (y ⬝ S) t ∧ Steps (b₁ ⬝ b) (S ⬝ S ⬝ y ⬝ S) := by
  obtain ⟨hno, hspec⟩ := block24_inf_teeth hf ht hf24 hfp
  obtain ⟨ht36, _⟩ := block24_unfold hf ht hf24 hfp
  have hSSt : PureS (S ⬝ S ⬝ t) := .app (.app .S .S) ht
  have htSSt : PureS (t ⬝ (S ⬝ S ⬝ t)) := .app ht hSSt
  have htSSt36 : fold (t ⬝ (S ⬝ S ⬝ t)) = 36 := by
    show β (fold t) (fold (S ⬝ S ⬝ t)) = 36; rw [ht36]; exact beta_36_left _ (fold_lt hSSt)
  have hnoSSt : ¬ HasHnf (t ⬝ (S ⬝ S ⬝ t)) := no_hnf_of_bot htSSt htSSt36
  have ha₁b₁ := steps_pure ha hsa
  have ha₁ : PureS a₁ := ha₁b₁.app_inv.1.app_inv.2
  have hb₁ : PureS b₁ := ha₁b₁.app_inv.2
  have hsteps : Steps (a ⬝ b) ((a₁ ⬝ b) ⬝ (b₁ ⬝ b)) :=
    (S11.steps_left hsa b).trans (.single (.S a₁ b₁ b))
  have hconv_st : Convertible ((a₁ ⬝ b) ⬝ (b₁ ⬝ b)) (t ⬝ (S ⬝ S ⬝ t)) :=
    (Convertible.of_wsteps hsteps.weak).symm.trans hctSSt
  have hp_st : PureS ((a₁ ⬝ b) ⬝ (b₁ ⬝ b)) := .app (.app ha₁ hb) (.app hb₁ hb)
  have hinv := S11.inv_first hp_st htSSt hconv_st
    (S11.inv_nohnf htSSt hp_st hconv_st.symm hnoSSt)
  obtain ⟨_, et1⟩ := rest1_tooth1_of_bot_app (.app ha₁ hb) (.app hb₁ hb) ha₁b36
  obtain ⟨_, et2⟩ := rest1_tooth1_of_bot_app ht hSSt ht36
  rw [et1, et2] at hinv
  obtain ⟨c, d, hsb, hcc, hcd⟩ := hnf2_conv (.app hb₁ hb) .S ht hinv.2.1
  have hcd_p := steps_pure (.app hb₁ hb) hsb
  have hcS : c = S := S11.conv_S hcd_p.app_inv.1.app_inv.2 hcc
  subst hcS
  have hd_p : PureS d := hcd_p.app_inv.2
  rcases Decidable.em (b₁ ⬝ b = S ⬝ S ⬝ d) with heq | hne
  · exfalso
    injection heq with _ ebd
    subst ebd
    have hle := hmin b hb (.inl hcd)
    have hlt : sz b < sz (a ⬝ b) := by simp only [sz]; have := sz_pos a; omega
    omega
  · obtain ⟨y, ed, hsTD, _⟩ := lemma_TD (.app hb₁ hb) (plus_of_steps_ne hsb hne)
    subst ed
    have hy_p : PureS y := hd_p.app_inv.1
    have hyS36 : fold (y ⬝ S) = 36 := (fold_conv hd_p ht hcd).trans ht36
    have hyne36 : fold y ≠ 36 := by
      intro hy36
      have hinv_d := S11.inv_first hd_p ht hcd (no_hnf_of_bot hd_p hyS36)
      obtain ⟨_, et_yS⟩ := rest1_tooth1_of_bot_app hy_p .S hy36
      rw [et_yS] at hinv_d
      have hS_tooth : Convertible S (S ⬝ t ⬝ (S ⬝ S ⬝ t)) :=
        hinv_d.2.1.trans (hspec 0).2.2.1
      have hf031 := fold_conv .S (.app (.app .S ht) hSSt) hS_tooth
      have hf31 : fold (S ⬝ t ⬝ (S ⬝ S ⬝ t)) = 31 := by
        show β (β 0 (fold t)) (β 1 (fold t)) = 31; rw [ht36]; rfl
      rw [hf31] at hf031
      exact absurd hf031 (by decide)
    exact ⟨y, hy_p, hyne36, hcd, hsTD⟩

end Part2MinSizeMoveB

/-! ## Part 3: Wall 2 (Block 30) & Wall 1 (Block 12) Normalizing Sweeps -/

section Part3Wall12Normalizing

/-- Every closed pure-`S` term `r` with `fold r = 24` is literally `S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S)`,
hence `Normalizing`. -/
theorem norm_of_fold24 {r : Term} (hr : PureS r) (h24 : fold r = 24) : Normalizing r := by
  rw [A6Wrap.shape24 hr h24]
  refine ⟨S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S), .refl _, fun _ h => ?_⟩
  cases h with
  | left _ h1 => cases h1 with
    | left _ h2 => cases h2
    | right _ h2 => cases h2 with
      | left _ h3 => cases h3 with | left _ h4 => cases h4 | right _ h4 => cases h4
      | right _ h3 => cases h3
  | right _ h1 => cases h1 with
    | left _ h2 => cases h2
    | right _ h2 => cases h2

/-- Unconditional kill of Block 30 `(2, 20)` with `fold r = 24`:
`f = S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S)))`. -/
theorem no_fp_block30_2_20_24 {r t : Term} (hr : PureS r) (ht : PureS t) (hr24 : fold r = 24) :
    ¬ Convertible ((S ⬝ (S ⬝ S) ⬝ (S ⬝ r)) ⬝ t) t :=
  no_fp_S_SS_Sc_norm hr (norm_of_fold24 hr hr24) ht

/-- Unconditional kill of Block 30 `(2, 10)` with `fold r = 6`:
`f = S ⬝ (S ⬝ S) ⬝ (S ⬝ r)` where `fold r = 6`. -/
theorem no_fp_block30_2_10_06 {r t : Term} (hr : PureS r) (ht : PureS t) (hr6 : fold r = 6) :
    ¬ Convertible ((S ⬝ (S ⬝ S) ⬝ (S ⬝ r)) ⬝ t) t :=
  no_fp_S_SS_Sc_norm hr (norm_of_fold6 hr hr6) ht

/-- Unconditional kill of Block 30 `(2, 5)`: `f = S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S))`. -/
theorem no_fp_block30_2_5 {x t : Term} (hx : PureS x) (ht : PureS t) (hx5 : fold x = 5) :
    ¬ Convertible ((S ⬝ (S ⬝ S) ⬝ x) ⬝ t) t := by
  rw [shape5 hx hx5]
  have hnorm3 : Normalizing (S ⬝ S ⬝ S) := ⟨S ⬝ S ⬝ S, .refl _, fun _ h => by
    cases h with
    | left _ h1 => cases h1 with | left _ h2 => cases h2 | right _ h2 => cases h2
    | right _ h1 => cases h1⟩
  exact no_fp_S_SS_Sc_norm (.app (.app .S .S) .S) hnorm3 ht

/-- Unconditional kill of Wall 1 Block 12 `f →* S ⬝ S ⬝ (S ⬝ r)` with `fold r = 24` (`fold y = 20`). -/
theorem no_fp_block12_y20_24 {f r t : Term} (hr : PureS r) (ht : PureS t)
    (hr24 : fold r = 24) (hfy : WSteps f (S ⬝ S ⬝ (S ⬝ r))) :
    ¬ Convertible (f ⬝ t) t := by
  obtain ⟨nr, hnr, hnorm⟩ := norm_of_fold24 hr hr24
  have hny : Normalizing (S ⬝ r) := ⟨S ⬝ nr, WSteps.right S hnr, fun _ h => by
    cases h with | left _ h1 => cases h1 | right _ h2 => exact hnorm _ h2⟩
  exact no_fp_SS_hnf1_norm (.app .S hr) hny ht hfy (.refl _)

/-- Combined summary theorem of `Ski.A6Wall3`. -/
theorem a6Wall3_summary :
    -- 1. Infinite-tooth spectra for Diagonal, Block 16, and Block 24
    ((∀ p, PureS p → Convertible (p ⬝ p) p →
        ¬ HasHnf p ∧ ∀ n, Convertible (S11.restN n p) p ∧ Convertible (S11.tooth (n + 1) p) p) ∧
     (∀ f t, PureS f → PureS t → fold f = 16 → Convertible (f ⬝ t) t →
        ¬ HasHnf t ∧ ∀ k, Convertible (S11.restN (2 * k) t) t ∧
          Convertible (S11.restN (2 * k + 1) t) (t ⬝ (S ⬝ t)) ∧
          Convertible (S11.tooth (2 * k + 1) t) (S ⬝ t ⬝ (S ⬝ t)) ∧
          Convertible (S11.tooth (2 * k + 2) t) (S ⬝ t)) ∧
     (∀ f t, PureS f → PureS t → fold f = 24 → Convertible (f ⬝ t) t →
        ¬ HasHnf t ∧ ∀ k, Convertible (S11.restN (2 * k) t) t ∧
          Convertible (S11.restN (2 * k + 1) t) (t ⬝ (S ⬝ S ⬝ t)) ∧
          Convertible (S11.tooth (2 * k + 1) t) (S ⬝ t ⬝ (S ⬝ S ⬝ t)) ∧
          Convertible (S11.tooth (2 * k + 2) t) (S ⬝ S ⬝ t))) ∧
    -- 2. Minimum-size Move-B obstructions (k ≥ 1 for Diagonal; k ≥ 2 for shifted B16; non-literal lemma_TD reduction for 1-step shifted B24)
    ((∀ p a b, PureS p → PureS a → PureS b → Convertible (p ⬝ p) p → Convertible (a ⬝ b) p →
        (∀ z, PureS z → Convertible z p → sz (a ⬝ b) ≤ sz z) → fold a ≠ 36) ∧
     (∀ f t a b, PureS f → PureS t → PureS a → PureS b → fold f = 16 → Convertible (f ⬝ t) t →
        Convertible (a ⬝ b) (t ⬝ (S ⬝ t)) →
        (∀ z, PureS z → (Convertible z t ∨ Convertible z (t ⬝ (S ⬝ t))) → sz (a ⬝ b) ≤ sz z) →
        ¬ ∃ a₁ b₁, Steps a (S ⬝ a₁ ⬝ b₁) ∧ fold (a₁ ⬝ b) = 36) ∧
     (∀ f t a b a₁ b₁, PureS f → PureS t → PureS a → PureS b → fold f = 24 → Convertible (f ⬝ t) t →
        Convertible (a ⬝ b) (t ⬝ (S ⬝ S ⬝ t)) →
        (∀ z, PureS z → (Convertible z t ∨ Convertible z (t ⬝ (S ⬝ S ⬝ t))) → sz (a ⬝ b) ≤ sz z) →
        Steps a (S ⬝ a₁ ⬝ b₁) → fold (a₁ ⬝ b) = 36 →
        ∃ y, PureS y ∧ fold y ≠ 36 ∧ Convertible (y ⬝ S) t ∧ Steps (b₁ ⬝ b) (S ⬝ S ⬝ y ⬝ S))) ∧
    -- 3. Wall 2 (Block 30) & Wall 1 (Block 12) normalizing kills
    ((∀ r t, PureS r → PureS t → fold r = 24 → ¬ Convertible ((S ⬝ (S ⬝ S) ⬝ (S ⬝ r)) ⬝ t) t) ∧
     (∀ r t, PureS r → PureS t → fold r = 6 → ¬ Convertible ((S ⬝ (S ⬝ S) ⬝ (S ⬝ r)) ⬝ t) t) ∧
     (∀ x t, PureS x → PureS t → fold x = 5 → ¬ Convertible ((S ⬝ (S ⬝ S) ⬝ x) ⬝ t) t) ∧
     (∀ f r t, PureS r → PureS t → fold r = 24 → WSteps f (S ⬝ S ⬝ (S ⬝ r)) → ¬ Convertible (f ⬝ t) t)) :=
  ⟨⟨fun _ hp hfp => diag_inf_teeth hp hfp,
    fun _ _ hf ht h16 hfp => block16_inf_teeth hf ht h16 hfp,
    fun _ _ hf ht h24 hfp => block24_inf_teeth hf ht h24 hfp⟩,
   ⟨fun _ _ _ hp ha hb hfp hcu hmin => diag_min_no_0step hp ha hb hfp hcu hmin,
    fun _ _ _ _ hf ht ha hb h16 hfp hct hmin => block16_shift_min_no_1step hf ht ha hb h16 hfp hct hmin,
    fun _ _ _ _ _ _ hf ht ha hb h24 hfp hct hmin hsa h36 =>
      block24_shift_min_1step_forces_nonlit hf ht ha hb h24 hfp hct hmin hsa h36⟩,
   ⟨fun _ _ hr ht h24 => no_fp_block30_2_20_24 hr ht h24,
    fun _ _ hr ht h6 => no_fp_block30_2_10_06 hr ht h6,
    fun _ _ hx ht h5 => no_fp_block30_2_5 hx ht h5,
    fun _ _ _ hr ht h24 hfy => no_fp_block12_y20_24 hr ht h24 hfy⟩⟩

end Part3Wall12Normalizing

end A6Wall3
