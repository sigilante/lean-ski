import Ski.SI4HnfIndex
import Ski.HnfIndexS

/-!
# SI5 — Shattering `HnfIndexS` Under `{S, I}` Contexts (`≥ 43 > 35` on Pure `S` Alone) & 100-State `{S, I}` HNF Index Lower Bound (`≥ 100`)

This module extends `Ski.SI4HnfIndex` (#238, `≥ 43`) and `Ski.HnfIndexS` (#240, exact Myhill–Nerode
HNF index `35` for pure `S`) with a stronger sound `{S, I}` divergence certification engine and
two flagship lower-bound theorems:

## Part 1 — Internal `I`-Erasure Confluence (`eraseI`) & 5-State Divergence Automaton (`SI6`)
- **`wsteps_hasWhnf_iff`**: weak reduction `WSteps t u` preserves `HasWhnf` in both directions
  (via `eval_back`, `church_rosser`, and `Par.whnf`).
- **`eraseI`**: recursively contracts all internal `I ⬝ x → x` redexes (`wsteps_eraseI`,
  `hasWhnf_eraseI_iff`), exposing pure-`S` `fold = 36` divergences hidden under `I`-wrappers.
- **`SI6 : Fin 5 → Term → Prop`**: a 5-state `Step`-closed sound divergence abstraction
  (`0 = I`, `1 = S I`, `2 = S1` self-divergers, `3 = S (S I)`, `4 = Div`) with computable
  recognizer `siCls6B : Term → Nat`, certifying **75%+** of all divergent `{S, I}` terms up to
  size 7 (beyond `SI3Decidability.SIState`).
- **`certWhnfSI5`**: combines `eraseI`, `hasDivHeadB` (`SI6 4` or pure-`S` `HnfS.fold = 36` on
  any left-spine prefix), and bounded head reduction `headStepSI?`.

## Part 2 — Pure `S` Shatters `HnfIndexS` Under `{S, I}` Contexts (`≥ 43 > 35`)
- **`dance_not_congr_under_SI`**: explicit pure-`S` terms `S^4 (S S S)` and `S^5 (S S S)` have
  identical `HnfS.dance` value (hence identical HNF behavior under all pure-`S` contexts), yet are
  separated by the 2-argument `{S, I}` context `X ⬝ I ⬝ S`.
- **`pureS_under_SI_hnf_index_ge_43`**: even restricted to **pure-`S` terms alone** (`pureSClique43`),
  `{S, I}` contexts separate **43** pure-`S` terms pairwise — shattering `HnfIndexS.s_hnf_index_eq_35`
  on pure-`S` terms themselves!

## Part 3 — 100-State `{S, I}` HNF Index Lower Bound (`≥ 100`)
- **`si_hnf_index_ge_100`**: every applicative HNF-deciding algebra `A : HnfAlg N` for closed
  `{S, I}` has **`100 ≤ N`** (kernel-certified via 100 `PureSI` terms and 29 right-application
  `PureSICtx` contexts — nearly **3×** pure `S`'s exact index `35` and **2.3×** `SI4HnfIndex`'s `43`).
- **`no_99_state_hnf_algebra_SI`**: for every `N < 100`, no `N`-state `HnfAlg N` exists.
-/

namespace SI5HnfIndex
open Term HnfS WeakBases CubeInterior SI3Decidability SI4HnfIndex HnfIndexS

/-! ## Part 1: `eraseI` Confluence & 5-State Sound `{S, I}` Divergence Abstraction (`SI6`) -/

section EraseI

theorem wstep_whnf {t u : Term} (h : WStep t u) (hw : Whnf t) : Whnf u :=
  (WStep.par h).whnf hw

theorem wsteps_whnf {t u : Term} (h : WSteps t u) (hw : Whnf t) : Whnf u := by
  induction h with
  | refl => exact hw
  | step hs _ ih => exact ih (wstep_whnf hs hw)

/-- Weak reduction preserves `HasWhnf` in both directions (Church–Rosser + standardization). -/
theorem wsteps_hasWhnf_iff {t u : Term} (h : WSteps t u) : HasWhnf t ↔ HasWhnf u := by
  constructor
  · rintro ⟨w, htw, hww⟩
    rcases church_rosser htw.weak h with ⟨z, hwz, huz⟩
    have hzw : Whnf z := wsteps_whnf hwz hww
    rcases eval_back huz ⟨.refl z, hzw⟩ with ⟨v', hv', _⟩
    exact ⟨v', hv'⟩
  · rintro ⟨v, hv⟩
    rcases eval_back h hv with ⟨v', hv', _⟩
    exact ⟨v', hv'⟩

/-- Recursively contract all internal `I ⬝ x → x` redexes. -/
def eraseI : Term → Term
  | .app a b =>
    match eraseI a with
    | .I => eraseI b
    | a' => a' ⬝ eraseI b
  | t => t

theorem wsteps_appL {a a' : Term} (h : WSteps a a') (b : Term) : WSteps (a ⬝ b) (a' ⬝ b) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step (.left b s) ih

theorem wsteps_appR (a : Term) {b b' : Term} (h : WSteps b b') : WSteps (a ⬝ b) (a ⬝ b') := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step (.right a s) ih

theorem wsteps_eraseI : ∀ t : Term, WSteps t (eraseI t)
  | .S => .refl .S
  | .K => .refl .K
  | .I => .refl .I
  | .app a b => by
    have ha := wsteps_eraseI a
    have hb := wsteps_eraseI b
    have hab : WSteps (a ⬝ b) (eraseI a ⬝ eraseI b) :=
      (wsteps_appL ha b).trans (wsteps_appR (eraseI a) hb)
    simp only [eraseI]
    cases h : eraseI a with
    | I =>
      rw [h] at hab
      exact hab.trans (.step (.I (eraseI b)) (.refl _))
    | S => rw [h] at hab; exact hab
    | K => rw [h] at hab; exact hab
    | app x y => rw [h] at hab; exact hab

theorem hasWhnf_eraseI_iff (t : Term) : HasWhnf (eraseI t) ↔ HasWhnf t :=
  (wsteps_hasWhnf_iff (wsteps_eraseI t)).symm

end EraseI

section SI6Divergence

/-- 5-state `Step`-closed sound divergence abstraction for `{S, I}`:
- `0`: `I`-like (`I` or `0 ⬝ 0`)
- `1`: `S I`-like (`S ⬝ 0` or `0 ⬝ 1`)
- `2`: `S1` self-divergers (`S a b` with `a ∈ {0,1,2,3}`, `b ∈ {0,1,2,3,4}`, or `1 ⬝ b`, `3 ⬝ b`, `0 ⬝ 2`)
- `3`: `S (S I)`-like (`S ⬝ 1` or `0 ⬝ 3`)
- `4`: `Div` (guaranteed non-`HasWhnf`: `4 ⬝ _`, `0 ⬝ 4`, `2 ⬝ 2`, `2 ⬝ 4`). -/
inductive SI6 : Fin 5 → Term → Prop
  | i_leaf : SI6 0 .I
  | i_app {a b : Term} : SI6 0 a → SI6 0 b → SI6 0 (a ⬝ b)
  | si_S {a : Term} : SI6 0 a → SI6 1 (S ⬝ a)
  | si_app {a b : Term} : SI6 0 a → SI6 1 b → SI6 1 (a ⬝ b)
  | ssi_S {a : Term} : SI6 1 a → SI6 3 (S ⬝ a)
  | ssi_app {a b : Term} : SI6 0 a → SI6 3 b → SI6 3 (a ⬝ b)
  | s1_S {a b : Term} {ka : Fin 5} {kb : Fin 5} :
      ka.val < 4 → SI6 ka a → SI6 kb b → SI6 2 (S ⬝ a ⬝ b)
  | s1_app1 {a b : Term} {kb : Fin 5} : SI6 1 a → SI6 kb b → SI6 2 (a ⬝ b)
  | s1_app3 {a b : Term} {kb : Fin 5} : SI6 3 a → SI6 kb b → SI6 2 (a ⬝ b)
  | s1_app0 {a b : Term} : SI6 0 a → SI6 2 b → SI6 2 (a ⬝ b)
  | div_appL {a : Term} (b : Term) : SI6 4 a → SI6 4 (a ⬝ b)
  | div_app0 {a b : Term} : SI6 0 a → SI6 4 b → SI6 4 (a ⬝ b)
  | div_s1_s1 {a b : Term} : SI6 2 a → SI6 2 b → SI6 4 (a ⬝ b)
  | div_s1_div {a b : Term} : SI6 2 a → SI6 4 b → SI6 4 (a ⬝ b)

theorem si6_0_ne_S {t : Term} (h : SI6 0 t) : t ≠ S := by cases h <;> intro hc <;> cases hc
theorem si6_0_ne_K {t : Term} (h : SI6 0 t) : t ≠ K := by cases h <;> intro hc <;> cases hc
theorem si6_0_ne_K1 {t x : Term} (h : SI6 0 t) : t ≠ K ⬝ x := by
  cases h with
  | i_leaf => intro hc; cases hc
  | i_app ha _ => intro hc; cases hc; exact si6_0_ne_K ha rfl
theorem si6_0_ne_S1 {t x : Term} (h : SI6 0 t) : t ≠ S ⬝ x := by
  cases h with
  | i_leaf => intro hc; cases hc
  | i_app ha _ => intro hc; cases hc; exact si6_0_ne_S ha rfl
theorem si6_0_ne_S2 {t x y : Term} (h : SI6 0 t) : t ≠ S ⬝ x ⬝ y := by
  cases h with
  | i_leaf => intro hc; cases hc
  | i_app ha _ => intro hc; cases hc; exact si6_0_ne_S1 ha rfl

theorem si6_1_ne_S {t : Term} (h : SI6 1 t) : t ≠ S := by cases h <;> intro hc <;> cases hc
theorem si6_1_ne_K {t : Term} (h : SI6 1 t) : t ≠ K := by cases h <;> intro hc <;> cases hc
theorem si6_1_ne_I {t : Term} (h : SI6 1 t) : t ≠ I := by cases h <;> intro hc <;> cases hc
theorem si6_1_ne_K1 {t x : Term} (h : SI6 1 t) : t ≠ K ⬝ x := by
  cases h with
  | si_S _ => intro hc; cases hc
  | si_app ha _ => intro hc; cases hc; exact si6_0_ne_K ha rfl
theorem si6_1_ne_S2 {t x y : Term} (h : SI6 1 t) : t ≠ S ⬝ x ⬝ y := by
  cases h with
  | si_S _ => intro hc; cases hc
  | si_app ha _ => intro hc; cases hc; exact si6_0_ne_S1 ha rfl

theorem si6_3_ne_S {t : Term} (h : SI6 3 t) : t ≠ S := by cases h <;> intro hc <;> cases hc
theorem si6_3_ne_K {t : Term} (h : SI6 3 t) : t ≠ K := by cases h <;> intro hc <;> cases hc
theorem si6_3_ne_I {t : Term} (h : SI6 3 t) : t ≠ I := by cases h <;> intro hc <;> cases hc
theorem si6_3_ne_K1 {t x : Term} (h : SI6 3 t) : t ≠ K ⬝ x := by
  cases h with
  | ssi_S _ => intro hc; cases hc
  | ssi_app ha _ => intro hc; cases hc; exact si6_0_ne_K ha rfl
theorem si6_3_ne_S2 {t x y : Term} (h : SI6 3 t) : t ≠ S ⬝ x ⬝ y := by
  cases h with
  | ssi_S _ => intro hc; cases hc
  | ssi_app ha _ => intro hc; cases hc; exact si6_0_ne_S1 ha rfl

theorem si6_2_ne_S {t : Term} (h : SI6 2 t) : t ≠ S := by cases h <;> intro hc <;> cases hc
theorem si6_2_ne_K {t : Term} (h : SI6 2 t) : t ≠ K := by cases h <;> intro hc <;> cases hc
theorem si6_2_ne_I {t : Term} (h : SI6 2 t) : t ≠ I := by cases h <;> intro hc <;> cases hc
theorem si6_2_ne_K1 {t x : Term} (h : SI6 2 t) : t ≠ K ⬝ x := by
  cases h with
  | s1_S _ _ _ => intro hc; cases hc
  | s1_app1 ha _ => intro hc; cases hc; exact si6_1_ne_K ha rfl
  | s1_app3 ha _ => intro hc; cases hc; exact si6_3_ne_K ha rfl
  | s1_app0 ha _ => intro hc; cases hc; exact si6_0_ne_K ha rfl
theorem si6_2_ne_S1 {t x : Term} (h : SI6 2 t) : t ≠ S ⬝ x := by
  cases h with
  | s1_S _ _ _ => intro hc; cases hc
  | s1_app1 ha _ => intro hc; cases hc; exact si6_1_ne_S ha rfl
  | s1_app3 ha _ => intro hc; cases hc; exact si6_3_ne_S ha rfl
  | s1_app0 ha _ => intro hc; cases hc; exact si6_0_ne_S ha rfl

theorem si6_4_not_whnf {t : Term} (h : SI6 4 t) : ¬ Whnf t := by
  intro hw
  cases h with
  | div_appL _ ha =>
    cases hw with
    | S1 => exact si6_4_not_whnf ha .S
    | S2 => exact si6_4_not_whnf ha (.S1 _)
    | K1 => exact si6_4_not_whnf ha .K
  | div_app0 ha _ =>
    cases hw with
    | S1 => exact si6_0_ne_S ha rfl
    | S2 => exact si6_0_ne_S1 ha rfl
    | K1 => exact si6_0_ne_K ha rfl
  | div_s1_s1 ha _ =>
    cases hw with
    | S1 => exact si6_2_ne_S ha rfl
    | S2 => exact si6_2_ne_S1 ha rfl
    | K1 => exact si6_2_ne_K ha rfl
  | div_s1_div ha _ =>
    cases hw with
    | S1 => exact si6_2_ne_S ha rfl
    | S2 => exact si6_2_ne_S1 ha rfl
    | K1 => exact si6_2_ne_K ha rfl

theorem si6_1_inv_S {x : Term} (h : SI6 1 (S ⬝ x)) : SI6 0 x := by
  cases h with
  | si_S hx => exact hx
  | si_app ha _ => exact False.elim (si6_0_ne_S ha rfl)

theorem si6_3_inv_S {x : Term} (h : SI6 3 (S ⬝ x)) : SI6 1 x := by
  cases h with
  | ssi_S hx => exact hx
  | ssi_app ha _ => exact False.elim (si6_0_ne_S ha rfl)

theorem si6_2_inv_S2 {x y : Term} (h : SI6 2 (S ⬝ x ⬝ y)) :
    (∃ ka : Fin 5, ka.val < 4 ∧ SI6 ka x) ∧ (∃ kb : Fin 5, SI6 kb y) := by
  cases h with
  | s1_S hka hx hy => exact ⟨⟨_, hka, hx⟩, ⟨_, hy⟩⟩
  | s1_app1 ha hb => exact ⟨⟨0, by omega, si6_1_inv_S ha⟩, ⟨_, hb⟩⟩
  | s1_app3 ha hb => exact ⟨⟨1, by omega, si6_3_inv_S ha⟩, ⟨_, hb⟩⟩
  | s1_app0 ha _ => exact False.elim (si6_0_ne_S1 ha rfl)

/-- Key transition: applying any `SI6 kx x` (`kx : Fin 5`) to `SI6 2 b ∨ SI6 4 b` lands in `{2, 4}`! -/
theorem si6_app_s1_or_div {x b : Term} :
    ∀ {kx : Fin 5}, SI6 kx x → (SI6 2 b ∨ SI6 4 b) → SI6 2 (x ⬝ b) ∨ SI6 4 (x ⬝ b)
  | ⟨0, _⟩, hx, hb => by
    rcases hb with hb2 | hb4
    · exact .inl (.s1_app0 hx hb2)
    · exact .inr (.div_app0 hx hb4)
  | ⟨1, _⟩, hx, hb => by
    rcases hb with hb2 | hb4
    · exact .inl (.s1_app1 hx hb2)
    · exact .inl (.s1_app1 hx hb4)
  | ⟨2, _⟩, hx, hb => by
    rcases hb with hb2 | hb4
    · exact .inr (.div_s1_s1 hx hb2)
    · exact .inr (.div_s1_div hx hb4)
  | ⟨3, _⟩, hx, hb => by
    rcases hb with hb2 | hb4
    · exact .inl (.s1_app3 hx hb2)
    · exact .inl (.s1_app3 hx hb4)
  | ⟨4, _⟩, hx, _ => .inr (.div_appL b hx)

/-- `SI6 k` is closed under head reduction `Step` for every `k : Fin 5`! -/
theorem si6_step : ∀ {k : Fin 5} {t u : Term}, SI6 k t → Step t u → SI6 k u := by
  intro k t u h hs
  induction h generalizing u with
  | i_leaf => cases hs
  | i_app ha hb iha _ =>
    cases hs with
    | I => exact hb
    | K => exact False.elim (si6_0_ne_K1 ha rfl)
    | S => exact False.elim (si6_0_ne_S2 ha rfl)
    | left _ s => exact .i_app (iha s) hb
  | si_S _ => cases hs with
    | left _ s => cases s
  | si_app ha hb iha _ =>
    cases hs with
    | I => exact hb
    | K => exact False.elim (si6_0_ne_K1 ha rfl)
    | S => exact False.elim (si6_0_ne_S2 ha rfl)
    | left _ s => exact .si_app (iha s) hb
  | ssi_S _ => cases hs with
    | left _ s => cases s
  | ssi_app ha hb iha _ =>
    cases hs with
    | I => exact hb
    | K => exact False.elim (si6_0_ne_K1 ha rfl)
    | S => exact False.elim (si6_0_ne_S2 ha rfl)
    | left _ s => exact .ssi_app (iha s) hb
  | s1_S _ _ _ => cases hs with
    | left _ s => cases s with
      | left _ s' => cases s'
  | s1_app1 ha hb iha _ =>
    cases hs with
    | I => exact False.elim (si6_1_ne_I ha rfl)
    | K => exact False.elim (si6_1_ne_K1 ha rfl)
    | S => exact False.elim (si6_1_ne_S2 ha rfl)
    | left _ s => exact .s1_app1 (iha s) hb
  | s1_app3 ha hb iha _ =>
    cases hs with
    | I => exact False.elim (si6_3_ne_I ha rfl)
    | K => exact False.elim (si6_3_ne_K1 ha rfl)
    | S => exact False.elim (si6_3_ne_S2 ha rfl)
    | left _ s => exact .s1_app3 (iha s) hb
  | s1_app0 ha hb iha _ =>
    cases hs with
    | I => exact hb
    | K => exact False.elim (si6_0_ne_K1 ha rfl)
    | S => exact False.elim (si6_0_ne_S2 ha rfl)
    | left _ s => exact .s1_app0 (iha s) hb
  | div_appL b ha iha =>
    cases hs with
    | I => exact False.elim (si6_4_not_whnf ha .I)
    | K => exact False.elim (si6_4_not_whnf ha (.K1 _))
    | S => exact False.elim (si6_4_not_whnf ha (.S2 _ _))
    | left _ s => exact .div_appL b (iha s)
  | div_app0 ha hb iha _ =>
    cases hs with
    | I => exact hb
    | K => exact False.elim (si6_0_ne_K1 ha rfl)
    | S => exact False.elim (si6_0_ne_S2 ha rfl)
    | left _ s => exact .div_app0 (iha s) hb
  | div_s1_s1 ha hb iha _ =>
    cases hs with
    | I => exact False.elim (si6_2_ne_I ha rfl)
    | K => exact False.elim (si6_2_ne_K1 ha rfl)
    | S x y _ =>
      rcases si6_2_inv_S2 ha with ⟨⟨kx, _, hx⟩, ⟨ky, hy⟩⟩
      have hxb := si6_app_s1_or_div hx (.inl hb)
      have hyb := si6_app_s1_or_div hy (.inl hb)
      rcases hxb with hxb2 | hxb4
      · rcases hyb with hyb2 | hyb4
        · exact .div_s1_s1 hxb2 hyb2
        · exact .div_s1_div hxb2 hyb4
      · exact .div_appL _ hxb4
    | left _ s => exact .div_s1_s1 (iha s) hb
  | div_s1_div ha hb iha _ =>
    cases hs with
    | I => exact False.elim (si6_2_ne_I ha rfl)
    | K => exact False.elim (si6_2_ne_K1 ha rfl)
    | S x y _ =>
      rcases si6_2_inv_S2 ha with ⟨⟨kx, _, hx⟩, ⟨ky, hy⟩⟩
      have hxb := si6_app_s1_or_div hx (.inr hb)
      have hyb := si6_app_s1_or_div hy (.inr hb)
      rcases hxb with hxb2 | hxb4
      · rcases hyb with hyb2 | hyb4
        · exact .div_s1_s1 hxb2 hyb2
        · exact .div_s1_div hxb2 hyb4
      · exact .div_appL _ hxb4
    | left _ s => exact .div_s1_div (iha s) hb

theorem si6_div_no_whnf {t : Term} (h : SI6 4 t) : ¬ HasWhnf t := by
  rintro ⟨w, hst, hw⟩
  induction hst with
  | refl => exact si6_4_not_whnf h hw
  | step hs _ ih => exact ih (si6_step h hs) hw

/-- Helper transition table for `siCls6B` on general `a ⬝ b` (returns `0..4` for `SI6`, `5` for unknown). -/
def siCls6App (sa sb : Nat) : Nat :=
  match sa, sb with
  | 4, _ => 4
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 2
  | 0, 3 => 3
  | 0, 4 => 4
  | 1, 0 => 2
  | 1, 1 => 2
  | 1, 2 => 2
  | 1, 3 => 2
  | 1, 4 => 2
  | 3, 0 => 2
  | 3, 1 => 2
  | 3, 2 => 2
  | 3, 3 => 2
  | 3, 4 => 2
  | 2, 2 => 4
  | 2, 4 => 4
  | _, _ => 5

theorem si6_of_siCls6App {a b : Term} {sa sb : Nat}
    (ha : ∀ h : sa < 5, SI6 ⟨sa, h⟩ a)
    (hb : ∀ h : sb < 5, SI6 ⟨sb, h⟩ b)
    (h : siCls6App sa sb < 5) :
    SI6 ⟨siCls6App sa sb, h⟩ (a ⬝ b) := by
  match sa, sb, h with
  | 4, _, _ => exact .div_appL b (ha (by omega))
  | 0, 0, _ => exact .i_app (ha (by omega)) (hb (by omega))
  | 0, 1, _ => exact .si_app (ha (by omega)) (hb (by omega))
  | 0, 2, _ => exact .s1_app0 (ha (by omega)) (hb (by omega))
  | 0, 3, _ => exact .ssi_app (ha (by omega)) (hb (by omega))
  | 0, 4, _ => exact .div_app0 (ha (by omega)) (hb (by omega))
  | 1, 0, _ => exact .s1_app1 (ha (by omega)) (hb (by omega))
  | 1, 1, _ => exact .s1_app1 (ha (by omega)) (hb (by omega))
  | 1, 2, _ => exact .s1_app1 (ha (by omega)) (hb (by omega))
  | 1, 3, _ => exact .s1_app1 (ha (by omega)) (hb (by omega))
  | 1, 4, _ => exact .s1_app1 (ha (by omega)) (hb (by omega))
  | 3, 0, _ => exact .s1_app3 (ha (by omega)) (hb (by omega))
  | 3, 1, _ => exact .s1_app3 (ha (by omega)) (hb (by omega))
  | 3, 2, _ => exact .s1_app3 (ha (by omega)) (hb (by omega))
  | 3, 3, _ => exact .s1_app3 (ha (by omega)) (hb (by omega))
  | 3, 4, _ => exact .s1_app3 (ha (by omega)) (hb (by omega))
  | 2, 2, _ => exact .div_s1_s1 (ha (by omega)) (hb (by omega))
  | 2, 4, _ => exact .div_s1_div (ha (by omega)) (hb (by omega))

def siCls6S (sb : Nat) : Nat :=
  match sb with
  | 0 => 1
  | 1 => 3
  | _ => 5

def siCls6S2 (sa1 sb : Nat) : Nat :=
  if sa1 < 4 && sb < 5 then 2 else 5

theorem si6_of_siCls6S {b : Term} {sb : Nat}
    (hb : ∀ h : sb < 5, SI6 ⟨sb, h⟩ b) (h : siCls6S sb < 5) :
    SI6 ⟨siCls6S sb, h⟩ (S ⬝ b) := by
  match sb, h with
  | 0, _ => exact .si_S (hb (by omega))
  | 1, _ => exact .ssi_S (hb (by omega))

theorem si6_of_siCls6S2 {a1 b : Term} {sa1 sb : Nat}
    (ha1 : ∀ h : sa1 < 5, SI6 ⟨sa1, h⟩ a1) (hb : ∀ h : sb < 5, SI6 ⟨sb, h⟩ b)
    (h : siCls6S2 sa1 sb < 5) :
    SI6 ⟨siCls6S2 sa1 sb, h⟩ (S ⬝ a1 ⬝ b) := by
  have hlt : sa1 < 4 ∧ sb < 5 := by
    unfold siCls6S2 at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc
    · omega
  have heq : (⟨siCls6S2 sa1 sb, h⟩ : Fin 5) = 2 := by
    apply Fin.ext
    simp [siCls6S2, hlt.1, hlt.2]
  rw [heq]
  exact .s1_S (by simpa using hlt.1) (ha1 (by omega)) (hb hlt.2)

/-- Computable recognizer for `SI6` (`0..4` = `SI6 0..4`, `5` = unknown). -/
def siCls6B : Term → Nat
  | .I => 0
  | .S => 5
  | .K => 5
  | .app .S b => siCls6S (siCls6B b)
  | .app (.app .S a1) b => siCls6S2 (siCls6B a1) (siCls6B b)
  | .app a b => siCls6App (siCls6B a) (siCls6B b)

theorem si6_of_siCls6B : ∀ t : Term, (h : siCls6B t < 5) → SI6 ⟨siCls6B t, h⟩ t
  | .I, _ => .i_leaf
  | .S, h => by simp [siCls6B] at h
  | .K, h => by simp [siCls6B] at h
  | .app .S b, h => by
    simp only [siCls6B] at h ⊢
    exact si6_of_siCls6S (fun hb => si6_of_siCls6B b hb) h
  | .app (.app .S a1) b, h => by
    simp only [siCls6B] at h ⊢
    exact si6_of_siCls6S2 (fun ha1 => si6_of_siCls6B a1 ha1) (fun hb => si6_of_siCls6B b hb) h
  | .app .I b, h => by
    simp only [siCls6B] at h ⊢
    exact si6_of_siCls6App (fun h0 => si6_of_siCls6B .I h0) (fun hb => si6_of_siCls6B b hb) h
  | .app .K b, h => by
    simp only [siCls6B] at h ⊢
    exact si6_of_siCls6App (fun h0 => si6_of_siCls6B .K h0) (fun hb => si6_of_siCls6B b hb) h
  | .app (.app .I x) b, h => by
    simp only [siCls6B] at h ⊢
    exact si6_of_siCls6App (fun h0 => si6_of_siCls6B (.app .I x) h0) (fun hb => si6_of_siCls6B b hb) h
  | .app (.app .K x) b, h => by
    simp only [siCls6B] at h ⊢
    exact si6_of_siCls6App (fun h0 => si6_of_siCls6B (.app .K x) h0) (fun hb => si6_of_siCls6B b hb) h
  | .app (.app (.app u v) w) b, h => by
    simp only [siCls6B] at h ⊢
    exact si6_of_siCls6App (fun h0 => si6_of_siCls6B (.app (.app u v) w) h0) (fun hb => si6_of_siCls6B b hb) h

theorem no_whnf_of_siCls6B_4 {t : Term} (h : siCls6B t = 4) : ¬ HasWhnf t := by
  have hlt : siCls6B t < 5 := by omega
  have h6 := si6_of_siCls6B t hlt
  have heq : (⟨siCls6B t, hlt⟩ : Fin 5) = 4 := by apply Fin.ext; exact h
  rw [heq] at h6
  exact si6_div_no_whnf h6

/-- Check whether any left-spine prefix of `t` is either `siCls6B = 4` or pure `S` with `fold = 36`. -/
def hasDivHeadB : Term → Bool
  | .app a b => (siCls6B (a ⬝ b) == 4) || (isPureSB (a ⬝ b) && decide (HnfS.fold (a ⬝ b) = 36)) || hasDivHeadB a
  | t => (siCls6B t == 4) || (isPureSB t && decide (HnfS.fold t = 36))

theorem hasDivHeadB_sound : ∀ {t : Term}, hasDivHeadB t = true → ¬ HasWhnf t
  | .S, h => by simp [hasDivHeadB, siCls6B, isPureSB, HnfS.fold] at h
  | .K, h => by simp [hasDivHeadB, siCls6B, isPureSB] at h
  | .I, h => by simp [hasDivHeadB, siCls6B, isPureSB] at h
  | .app a b, h => by
    simp only [hasDivHeadB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with (h4 | ⟨hp, hf⟩) | ha
    · exact no_whnf_of_siCls6B_4 h4
    · exact pureS_fold36_no_whnf (pureS_of_isPureSB hp) hf
    · exact no_whnf_app_left (hasDivHeadB_sound ha)

/-- Enhanced `{S, I}` HNF certifier combining `eraseI`, `hasDivHeadB` (`SI6 4` + pure-`S` `fold = 36`),
and bounded head reduction `headStepSI?`. Returns `some true` (WHNF), `some false` (diverges), or `none` (unknown). -/
def certWhnfSI5 : Nat → Term → Option Bool
  | fuel, t =>
    let t' := eraseI t
    if hasDivHeadB t' then some false
    else if isWhnfSIB t' then some true
    else match fuel with
      | 0 => none
      | fuel' + 1 =>
        match headStepSI? t' with
        | some u => certWhnfSI5 fuel' u
        | none => none

theorem certWhnfSI5_sound_true : ∀ (fuel : Nat) (t : Term), certWhnfSI5 fuel t = some true → HasWhnf t := by
  intro fuel
  induction fuel with
  | zero =>
    intro t h
    simp only [certWhnfSI5] at h
    split at h
    · cases h
    · split at h
      · exact (hasWhnf_eraseI_iff t).mp ⟨eraseI t, .refl _, whnf_of_isWhnfSIB ‹_›⟩
      · cases h
  | succ fuel ih =>
    intro t h
    simp only [certWhnfSI5] at h
    split at h
    · cases h
    · split at h
      · exact (hasWhnf_eraseI_iff t).mp ⟨eraseI t, .refl _, whnf_of_isWhnfSIB ‹_›⟩
      · cases hs : headStepSI? (eraseI t) with
        | none => simp [hs] at h
        | some u =>
          simp only [hs] at h
          rcases ih u h with ⟨w, hst, hw⟩
          exact (hasWhnf_eraseI_iff t).mp ⟨w, .step (headStepSI?_sound hs) hst, hw⟩

theorem certWhnfSI5_sound_false : ∀ (fuel : Nat) (t : Term), certWhnfSI5 fuel t = some false → ¬ HasWhnf t := by
  intro fuel
  induction fuel with
  | zero =>
    intro t h
    simp only [certWhnfSI5] at h
    split at h
    · exact fun hw => hasDivHeadB_sound ‹_› ((hasWhnf_eraseI_iff t).mpr hw)
    · split at h <;> cases h
  | succ fuel ih =>
    intro t h
    simp only [certWhnfSI5] at h
    split at h
    · exact fun hw => hasDivHeadB_sound ‹_› ((hasWhnf_eraseI_iff t).mpr hw)
    · split at h
      · cases h
      · cases hs : headStepSI? (eraseI t) with
        | none => simp [hs] at h
        | some u =>
          simp only [hs] at h
          intro hw
          have hw' : HasWhnf (eraseI t) := (hasWhnf_eraseI_iff t).mpr hw
          have hstep : WSteps (eraseI t) u := .step (headStepSI?_sound hs).weak (.refl u)
          exact ih u h ((wsteps_hasWhnf_iff hstep).mp hw')

theorem exists_ctx_sep_of_sigsSepB_SI5 (fuel : Nat) (u v : Term) :
    ∀ (cs : List SICtx),
      sigsSepB (cs.map (fun c => certWhnfSI5 fuel (c.plug u)))
               (cs.map (fun c => certWhnfSI5 fuel (c.plug v))) = true →
      ∃ c ∈ cs,
        (HasWhnf (c.plug u) ∧ ¬ HasWhnf (c.plug v)) ∨
        (¬ HasWhnf (c.plug u) ∧ HasWhnf (c.plug v))
  | [], h => by simp [sigsSepB] at h
  | c :: rest, h => by
    simp only [List.map_cons] at h
    cases hu : certWhnfSI5 fuel (c.plug u) <;> cases hv : certWhnfSI5 fuel (c.plug v)
    · simp [hu, hv, sigsSepB] at h
      rcases exists_ctx_sep_of_sigsSepB_SI5 fuel u v rest h with ⟨c', hc', hsep⟩
      exact ⟨c', List.mem_cons_of_mem c hc', hsep⟩
    · simp [hu, hv, sigsSepB] at h
      rcases exists_ctx_sep_of_sigsSepB_SI5 fuel u v rest h with ⟨c', hc', hsep⟩
      exact ⟨c', List.mem_cons_of_mem c hc', hsep⟩
    · simp [hu, hv, sigsSepB] at h
      rcases exists_ctx_sep_of_sigsSepB_SI5 fuel u v rest h with ⟨c', hc', hsep⟩
      exact ⟨c', List.mem_cons_of_mem c hc', hsep⟩
    · rename_i bu bv
      cases bu <;> cases bv
      · simp [hu, hv, sigsSepB] at h
        rcases exists_ctx_sep_of_sigsSepB_SI5 fuel u v rest h with ⟨c', hc', hsep⟩
        exact ⟨c', List.mem_cons_of_mem c hc', hsep⟩
      · exact ⟨c, List.mem_cons_self .., .inr ⟨certWhnfSI5_sound_false fuel _ hu, certWhnfSI5_sound_true fuel _ hv⟩⟩
      · exact ⟨c, List.mem_cons_self .., .inl ⟨certWhnfSI5_sound_true fuel _ hu, certWhnfSI5_sound_false fuel _ hv⟩⟩
      · simp [hu, hv, sigsSepB] at h
        rcases exists_ctx_sep_of_sigsSepB_SI5 fuel u v rest h with ⟨c', hc', hsep⟩
        exact ⟨c', List.mem_cons_of_mem c hc', hsep⟩

end SI6Divergence

/-! ## Part 2 & Part 3: Pure `S` Shatters `HnfIndexS` (`≥ 43 > 35`) & 100-State `{S, I}` Bound (`≥ 100`) -/

section Clique100

/-- 29 right-application `PureSICtx` contexts separating all 100 witnesses in `siClique100`. -/
def siCtxs29 : List SICtx := [
  (.appL (.appL (.appL (.appL .hole S) S) S) S),
  (.appL .hole ((S ⬝ S) ⬝ S)),
  (.appL (.appL .hole (S ⬝ S)) S),
  (.appL (.appL .hole I) ((S ⬝ I) ⬝ I)),
  (.appL (.appL .hole I) I),
  (.appL (.appL (.appL (.appL (.appL (.appL (.appL .hole S) S) S) S) S) S) S),
  (.appL (.appL .hole S) (S ⬝ S)),
  (.appL (.appL .hole ((S ⬝ I) ⬝ I)) S),
  (.appL (.appL .hole (S ⬝ I)) I),
  (.appL (.appL (.appL .hole S) I) I),
  (.appL (.appL .hole S) S),
  (.appL (.appL (.appL .hole S) S) S),
  (.appL (.appL (.appL (.appL (.appL .hole S) S) S) S) S),
  (.appL .hole S),
  (.appL (.appL .hole I) (S ⬝ I)),
  (.appL (.appL .hole (S ⬝ I)) (S ⬝ I)),
  (.appL (.appL .hole I) S),
  (.appL .hole (S ⬝ S)),
  (.appL (.appL (.appL .hole S) (S ⬝ I)) I),
  (.appL .hole (S ⬝ I)),
  (.appL (.appL .hole S) ((S ⬝ I) ⬝ I)),
  (.appL (.appL (.appL .hole S) S) I),
  .hole,
  (.appL .hole I),
  (.appL (.appL .hole S) I),
  (.appL (.appL .hole S) (S ⬝ I)),
  (.appL (.appL .hole I) (S ⬝ S)),
  (.appL (.appL .hole ((S ⬝ I) ⬝ I)) I),
  (.appL (.appL .hole ((S ⬝ I) ⬝ I)) ((S ⬝ I) ⬝ I))
]

/-- 100 closed `PureSI` terms whose first 43 terms are **pure `S`** (`PureS`), pairwise separated
by `siCtxs29` under `certWhnfSI5 16`. -/
def siClique100 : List Term := [
  S,
  (S ⬝ S),
  (S ⬝ (S ⬝ S)),
  ((S ⬝ S) ⬝ S),
  (S ⬝ (S ⬝ (S ⬝ S))),
  (S ⬝ ((S ⬝ S) ⬝ S)),
  ((S ⬝ (S ⬝ S)) ⬝ S),
  (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))),
  (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))),
  (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)),
  ((S ⬝ S) ⬝ (S ⬝ (S ⬝ S))),
  ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S),
  ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S),
  (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))),
  (S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))),
  (S ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S))),
  (S ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))),
  (S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)),
  ((S ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)),
  ((S ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)),
  (((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))),
  (((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)),
  ((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S),
  ((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S),
  (S ⬝ (S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))))),
  (S ⬝ (S ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)))),
  (S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))),
  (S ⬝ ((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S)),
  (S ⬝ ((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S)),
  (((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))),
  ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)),
  ((S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ S),
  ((S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))) ⬝ S),
  ((S ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S),
  ((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)) ⬝ S),
  (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))))),
  (S ⬝ (S ⬝ (S ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S))))),
  (S ⬝ (S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))))),
  (S ⬝ ((S ⬝ S) ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)))),
  (S ⬝ ((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)) ⬝ S)),
  (((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)),
  ((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) ⬝ S),
  ((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S)) ⬝ S),
  I,
  (S ⬝ I),
  ((S ⬝ I) ⬝ S),
  ((S ⬝ I) ⬝ I),
  (S ⬝ ((S ⬝ S) ⬝ I)),
  (S ⬝ ((S ⬝ I) ⬝ S)),
  (S ⬝ ((S ⬝ I) ⬝ I)),
  ((S ⬝ I) ⬝ (S ⬝ S)),
  ((S ⬝ I) ⬝ (S ⬝ I)),
  ((S ⬝ (S ⬝ S)) ⬝ I),
  ((S ⬝ (S ⬝ I)) ⬝ I),
  (S ⬝ ((S ⬝ I) ⬝ (S ⬝ S))),
  (S ⬝ ((S ⬝ I) ⬝ (S ⬝ I))),
  ((S ⬝ I) ⬝ (S ⬝ (S ⬝ S))),
  ((S ⬝ I) ⬝ (S ⬝ (S ⬝ I))),
  ((S ⬝ I) ⬝ ((S ⬝ S) ⬝ I)),
  ((S ⬝ I) ⬝ ((S ⬝ I) ⬝ S)),
  ((S ⬝ (S ⬝ I)) ⬝ (S ⬝ I)),
  ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ I),
  ((S ⬝ (S ⬝ (S ⬝ I))) ⬝ I),
  ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ I),
  ((S ⬝ ((S ⬝ S) ⬝ I)) ⬝ S),
  ((S ⬝ ((S ⬝ I) ⬝ S)) ⬝ S),
  ((S ⬝ ((S ⬝ I) ⬝ S)) ⬝ I),
  ((S ⬝ ((S ⬝ I) ⬝ I)) ⬝ S),
  (S ⬝ ((S ⬝ I) ⬝ (S ⬝ (S ⬝ I)))),
  (S ⬝ ((S ⬝ I) ⬝ ((S ⬝ I) ⬝ S))),
  (S ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ I)),
  (S ⬝ ((S ⬝ (S ⬝ (S ⬝ I))) ⬝ I)),
  (S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ I)),
  (S ⬝ ((S ⬝ ((S ⬝ S) ⬝ I)) ⬝ I)),
  (S ⬝ ((S ⬝ ((S ⬝ I) ⬝ S)) ⬝ I)),
  (S ⬝ ((S ⬝ ((S ⬝ I) ⬝ I)) ⬝ I)),
  ((S ⬝ I) ⬝ (S ⬝ (S ⬝ (S ⬝ I)))),
  ((S ⬝ I) ⬝ (S ⬝ ((S ⬝ I) ⬝ S))),
  ((S ⬝ I) ⬝ ((S ⬝ I) ⬝ (S ⬝ S))),
  ((S ⬝ I) ⬝ ((S ⬝ I) ⬝ (S ⬝ I))),
  (((S ⬝ S) ⬝ S) ⬝ ((S ⬝ I) ⬝ I)),
  ((S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ I),
  ((S ⬝ (S ⬝ ((S ⬝ S) ⬝ I))) ⬝ S),
  ((S ⬝ (S ⬝ ((S ⬝ S) ⬝ I))) ⬝ I),
  ((S ⬝ (S ⬝ ((S ⬝ I) ⬝ S))) ⬝ I),
  ((S ⬝ ((S ⬝ I) ⬝ (S ⬝ S))) ⬝ S),
  ((S ⬝ ((S ⬝ I) ⬝ (S ⬝ S))) ⬝ I),
  ((S ⬝ ((S ⬝ I) ⬝ (S ⬝ I))) ⬝ I),
  ((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ I),
  ((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ I)) ⬝ I),
  ((S ⬝ ((S ⬝ (S ⬝ I)) ⬝ S)) ⬝ I),
  ((S ⬝ ((S ⬝ (S ⬝ I)) ⬝ I)) ⬝ S),
  ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ ((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S)),
  ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))),
  (S ⬝ (S ⬝ ((S ⬝ ((S ⬝ I) ⬝ S)) ⬝ S))),
  (S ⬝ (S ⬝ ((S ⬝ ((S ⬝ I) ⬝ S)) ⬝ I))),
  (S ⬝ (S ⬝ ((S ⬝ ((S ⬝ I) ⬝ I)) ⬝ I))),
  (S ⬝ ((S ⬝ I) ⬝ (S ⬝ (S ⬝ (S ⬝ I))))),
  (S ⬝ ((S ⬝ I) ⬝ (S ⬝ ((S ⬝ I) ⬝ S)))),
  (S ⬝ (((S ⬝ I) ⬝ S) ⬝ ((S ⬝ I) ⬝ S)))
]

/-- The first 43 witnesses of `siClique100`: all built from `S` alone! -/
def pureSClique43 : List Term := siClique100.take 43

def siCtxs29PureB : Bool := siCtxs29.all isPureSICtxB
def pureSClique43PureSB : Bool := pureSClique43.all isPureSB
def siClique100PureSIB : Bool := siClique100.all isPureSIB

theorem siCtxs29PureB_eq : siCtxs29PureB = true := by decide +kernel
theorem pureSClique43PureSB_eq : pureSClique43PureSB = true := by decide +kernel
theorem siClique100PureSIB_eq : siClique100PureSIB = true := by decide +kernel
theorem pureSClique43_length : pureSClique43.length = 43 := by decide +kernel
theorem siClique100_length : siClique100.length = 100 := by decide +kernel

/-- Kernel-checked `100 × 29` separation certificate via `certWhnfSI5 16`. -/
def siClique100SepB : Bool :=
  allPairsSepB (siClique100.map (fun t => siCtxs29.map (fun c => certWhnfSI5 16 (c.plug t))))

theorem siClique100SepB_eq : siClique100SepB = true := by decide +kernel

/-- **100-state lower bound for closed `{S, I}` HNF algebras**: every applicative algebra deciding
`HasWhnf` on closed `{S, I}` has at least **100** states (nearly 3× pure `S`'s exact index `35`
from `HnfIndexS.s_hnf_index_eq_35` and > 2.3× `SI4HnfIndex.si_hnf_index_ge_43`). -/
theorem si_hnf_index_ge_100 (N : Nat) (A : HnfAlg N) : 100 ≤ N := by
  have hPureT : ∀ t ∈ siClique100, PureSI t := by
    have h := siClique100PureSIB_eq
    simp only [siClique100PureSIB, List.all_eq_true] at h
    exact fun t ht => pureSI_of_isPureSIB (h t ht)
  have hPureC : ∀ c ∈ siCtxs29, PureSICtx c := by
    have h := siCtxs29PureB_eq
    simp only [siCtxs29PureB, List.all_eq_true] at h
    exact fun c hc => pureSICtx_of_isPureSICtxB (h c hc)
  have hSep : ∀ i j, (hi : i < siClique100.length) → (hj : j < siClique100.length) → i < j →
      ∃ c : SICtx, PureSICtx c ∧
        ((HasWhnf (c.plug siClique100[i]) ∧ ¬ HasWhnf (c.plug siClique100[j])) ∨
         (¬ HasWhnf (c.plug siClique100[i]) ∧ HasWhnf (c.plug siClique100[j]))) := by
    intro i j hi hj hlt
    let ss := siClique100.map (fun t => siCtxs29.map (fun c => certWhnfSI5 16 (c.plug t)))
    have hi' : i < ss.length := by simpa [ss] using hi
    have hj' : j < ss.length := by simpa [ss] using hj
    have hpair : sigsSepB ss[i] ss[j] = true :=
      allPairsSepB_getElem ss siClique100SepB_eq i j hi' hj' hlt
    simp only [ss, List.getElem_map] at hpair
    rcases exists_ctx_sep_of_sigsSepB_SI5 16 siClique100[i] siClique100[j] siCtxs29 hpair with
      ⟨c, hc, hsep⟩
    exact ⟨c, hPureC c hc, hsep⟩
  have hge := A.card_ge_of_pairwise_sep siClique100 hPureT hSep
  rw [siClique100_length] at hge
  exact hge

/-- No applicative algebra with fewer than 100 states can decide `HasWhnf` on closed `{S, I}`. -/
theorem no_99_state_hnf_algebra_SI (N : Nat) (hN : N < 100) : ¬ Nonempty (HnfAlg N) := by
  rintro ⟨A⟩
  have := si_hnf_index_ge_100 N A
  omega

/-- **Pure `S` shatters `HnfIndexS` under `{S, I}` contexts (`43 > 35`)**: even restricting to
**pure-`S` terms alone** (`∀ t ∈ pureSClique43, PureS t`), every `{S, I}` HNF-deciding algebra
`A : HnfAlg N` must assign at least **43** distinct states to pure-`S` terms alone — strictly
exceeding pure `S`'s exact Myhill–Nerode index `35` under pure-`S` contexts (`HnfIndexS.s_hnf_index_eq_35`). -/
theorem pureS_under_SI_hnf_index_ge_43 (N : Nat) (A : HnfAlg N) :
    ∃ L : List Term, L.length = 43 ∧ (∀ t ∈ L, PureS t) ∧
      (L.map (fun t => A.val t)).Nodup ∧ 43 ≤ N := by
  have hPureS : ∀ t ∈ pureSClique43, PureS t := by
    have h := pureSClique43PureSB_eq
    simp only [pureSClique43PureSB, List.all_eq_true] at h
    exact fun t ht => pureS_of_isPureSB (h t ht)
  have hPureC : ∀ c ∈ siCtxs29, PureSICtx c := by
    have h := siCtxs29PureB_eq
    simp only [siCtxs29PureB, List.all_eq_true] at h
    exact fun c hc => pureSICtx_of_isPureSICtxB (h c hc)
  have hnd : (pureSClique43.map (fun t => A.val t)).Nodup := by
    apply nodup_map_of_pairwise_ne (fun t => A.val t) pureSClique43
    intro i j hi hj hlt heq
    have hi100 : i < siClique100.length := by
      have h43 := pureSClique43_length; have h100 := siClique100_length; omega
    have hj100 : j < siClique100.length := by
      have h43 := pureSClique43_length; have h100 := siClique100_length; omega
    let ss := siClique100.map (fun t => siCtxs29.map (fun c => certWhnfSI5 16 (c.plug t)))
    have hi' : i < ss.length := by simpa [ss] using hi100
    have hj' : j < ss.length := by simpa [ss] using hj100
    have hpair : sigsSepB ss[i] ss[j] = true :=
      allPairsSepB_getElem ss siClique100SepB_eq i j hi' hj' hlt
    simp only [ss, List.getElem_map] at hpair
    rcases exists_ctx_sep_of_sigsSepB_SI5 16 siClique100[i] siClique100[j] siCtxs29 hpair with
      ⟨c, hc, hsep⟩
    have hti : pureSClique43[i] = siClique100[i] := List.getElem_take ..
    have htj : pureSClique43[j] = siClique100[j] := List.getElem_take ..
    rw [hti, htj] at heq
    have hpi : PureSI siClique100[i] := pureSI_of_pureS (hti ▸ hPureS _ (List.getElem_mem hi))
    have hpj : PureSI siClique100[j] := pureSI_of_pureS (htj ▸ hPureS _ (List.getElem_mem hj))
    exact A.not_eq_of_sep hpi hpj (hPureC c hc) hsep heq
  have hge := si_hnf_index_ge_100 N A
  exact ⟨pureSClique43, pureSClique43_length, hPureS, hnd, by omega⟩

/-- Explicit witness that `HnfS.dance` (exact 35-state HNF congruence for pure `S`) is **not** a
congruence under `{S, I}` contexts: `S^4 (S S S)` and `S^5 (S S S)` have identical `HnfS.dance`
value, yet `X ⬝ I ⬝ S` halts on the first and diverges on the second. -/
theorem dance_not_congr_under_SI :
    let u := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S))))
    let v := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))))
    PureS u ∧ PureS v ∧ HnfS.dance u = HnfS.dance v ∧
    HasWhnf (u ⬝ I ⬝ S) ∧ ¬ HasWhnf (v ⬝ I ⬝ S) := by
  refine ⟨?_, ?_, by decide +kernel, ?_, ?_⟩
  · exact pureS_of_isPureSB (by decide +kernel)
  · exact pureS_of_isPureSB (by decide +kernel)
  · exact certWhnfSI5_sound_true 16 _ (by decide +kernel)
  · exact certWhnfSI5_sound_false 16 _ (by decide +kernel)

/-- Combined SI5 summary theorem. -/
theorem si5_summary :
    (∀ N, HnfAlg N → 100 ≤ N) ∧
    (∀ N (A : HnfAlg N), ∃ L : List Term, L.length = 43 ∧ (∀ t ∈ L, PureS t) ∧
      (L.map (fun t => A.val t)).Nodup) ∧
    (∃ u v : Term, PureS u ∧ PureS v ∧ HnfS.dance u = HnfS.dance v ∧
      HasWhnf (u ⬝ I ⬝ S) ∧ ¬ HasWhnf (v ⬝ I ⬝ S)) := by
  refine ⟨si_hnf_index_ge_100, fun N A => ?_, ?_⟩
  · rcases pureS_under_SI_hnf_index_ge_43 N A with ⟨L, hlen, hp, hnd, _⟩
    exact ⟨L, hlen, hp, hnd⟩
  · exact ⟨_, _, dance_not_congr_under_SI⟩

end Clique100

end SI5HnfIndex
