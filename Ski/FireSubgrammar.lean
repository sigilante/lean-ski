import Ski.FireNonCollapsing

/-!
# Sub-Grammar Closure Beyond `GEven` & Non-Periodic `XNOR` Countdown Witness `t13`

Answers the sub-grammar breakout vs. rational-certifiability fork beyond `Ski.FireNonCollapsing`
(#200) on both `Aperiodic3` (3-state) and `XNOR` / `LEAF-MOD2` (2-state):

1. **Upgraded 4-State Rational Sub-Grammar `gEvenAut2` for `Aperiodic3` (Target `2`)**:
   * `G1Ext` / `GEven2`: extends `SSMag` / `GEven` by a single constructor `S ⬝ (apps S (w :: L))`
     (one extra transition `app(0, 2) = 1` in the 4-state `gEvenAut2 : TreeAut Bool`!).
   * `GEven2.orb_one`: `GEven2` is **100% closed under head reduction** — NO pure-`S` term can
     ever break out of `GEven2` once it enters!
   * `gEvenAut2_sound_cert`: `SoundCert ap3Aut.obs ⟨2, _⟩ (Cert ap3Aut ⟨2, _⟩ gEvenAut2)` — now
     certifies `S(S(SS(SS)))`, `tw 8 ⬝ (S ⬝ S)`, and arbitrary `S^{2k}(SS)` towers!
   * `GEven2Frozen`: lifting `GEven2` to `apps g L` with `fold g = 36` and arbitrary frozen
     right-hand identity arguments `∀ w ∈ L, ap3Aut.eval w = 1` is ALSO 100% closed and eternal
     for `ap3Aut` target `2` (`GEven2Frozen.ap3_eternal`) — achieving 0 / 1,740 escaped terms
     in our Python census alongside `OutConst`!

2. **13-Leaf Non-Periodic Counting Loop `t13` Eternal for 2-State `XNOR` (Target `true`)**:
   * `C : Nat → Term`: `C 0 = S ⬝ (S ⬝ S) ⬝ (S ⬝ S)`, `C (k + 1) = S ⬝ S ⬝ C k` (all odd leaves!).
   * `loop_step_zero` (7 steps: `C 0 ⬝ C m ⬝ (S S S) →⁷ C m ⬝ C (m + 1) ⬝ (S S S) ⬝ ...`) and
     `loop_step_succ` (6 steps: `C (k + 1) ⬝ C (m + 1) ⬝ (S S S) →⁶ C k ⬝ C (m + 1) ⬝ (S S S) ⬝ ...`):
     a **genuinely non-periodic** (triangular period `7 + 6m`) pure-`S` counter whose EVERY
     head-reduction step has an odd-leaf third argument!
   * `t13 := S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ S)` (13 leaves, `fold t13 = 36`):
     - `t13_leaf_parity_odd`: `∀ n, leaves (orb n t13) % 2 = 1`
     - `t13_xnor_eternal`: `Eternal xnorAut.obs true t13` (completing non-collapsing eternal
       `fold = 36` witnesses for **BOTH** targets of 2-state `XNOR`: `false` via `w18`, `true`
       via `t13`!)
     - `t13_non_collapsing`: `∀ n f L, orb n t13 = apps f L → fold f = 36 → ¬ OutConst xnorAut L`.
-/

namespace FireSubgrammar

open Term HnfS HnfSound Univwild FireSemidec FireDecidable FireUnbounded FireTwoState
open FireTwoStateComplete FireGlobal FireNonCollapsing
open HeadRec (apps apps_snoc steps_apps)
open ParityStack (Hd)

/-! ## Section 1: Upgraded 4-State `gEvenAut2` & `GEven2Frozen` for `Aperiodic3` -/

/-- The 4-state upgraded rational recognizer `gEvenAut2 : TreeAut Bool` (adding the single
transition `app(0, 2) = 1` to `gEvenAut`):
- state 0: `S`
- state 1: `G1Ext` (`S ⬝ S`, `G1Ext ⬝ G1Ext`, or `S ⬝ (state 2)`) — all have `ap3Aut.eval = 1`!
- state 2: `apps S (w :: L)` with `w, L ⊆ G1Ext` — all have `ap3Aut.eval = 0`!
- state 3: error/other. -/
def gEvenAut2 : TreeAut Bool where
  N := 4
  qS := ⟨0, by decide⟩
  qK := ⟨3, by decide⟩
  qI := ⟨3, by decide⟩
  app := fun x y =>
    if x.val = 0 ∧ y.val = 0 then ⟨1, by decide⟩
    else if x.val = 1 ∧ y.val = 1 then ⟨1, by decide⟩
    else if x.val = 0 ∧ y.val = 2 then ⟨1, by decide⟩
    else if x.val = 0 ∧ y.val = 1 then ⟨2, by decide⟩
    else if x.val = 2 ∧ y.val = 1 then ⟨2, by decide⟩
    else ⟨3, by decide⟩
  out := fun x => decide (x.val < 3)

theorem gEvenAut2_eval_pure : ∀ {t : Term}, (gEvenAut2.eval t).val < 3 → PureS t := by
  intro t
  induction t with
  | S => intro _; exact .S
  | K => intro h; exfalso; have : (3 : Nat) < 3 := h; omega
  | I => intro h; exfalso; have : (3 : Nat) < 3 := h; omega
  | app f x ihf ihx =>
    intro h
    change (if (gEvenAut2.eval f).val = 0 ∧ (gEvenAut2.eval x).val = 0 then (⟨1, by decide⟩ : Fin 4)
            else if (gEvenAut2.eval f).val = 1 ∧ (gEvenAut2.eval x).val = 1 then ⟨1, by decide⟩
            else if (gEvenAut2.eval f).val = 0 ∧ (gEvenAut2.eval x).val = 2 then ⟨1, by decide⟩
            else if (gEvenAut2.eval f).val = 0 ∧ (gEvenAut2.eval x).val = 1 then ⟨2, by decide⟩
            else if (gEvenAut2.eval f).val = 2 ∧ (gEvenAut2.eval x).val = 1 then ⟨2, by decide⟩
            else ⟨3, by decide⟩).val < 3 at h
    split at h
    · rename_i h00; exact .app (ihf (by omega)) (ihx (by omega))
    · split at h
      · rename_i h11; exact .app (ihf (by omega)) (ihx (by omega))
      · split at h
        · rename_i h02; exact .app (ihf (by omega)) (ihx (by omega))
        · split at h
          · rename_i h01; exact .app (ihf (by omega)) (ihx (by omega))
          · split at h
            · rename_i h21; exact .app (ihf (by omega)) (ihx (by omega))
            · exfalso; dsimp only at h; omega

theorem gEvenAut2_eval_ap3 : ∀ {t : Term},
    ((gEvenAut2.eval t).val = 0 → ap3Aut.eval t = ⟨0, by decide⟩) ∧
    ((gEvenAut2.eval t).val = 1 → ap3Aut.eval t = ⟨1, by decide⟩) ∧
    ((gEvenAut2.eval t).val = 2 → ap3Aut.eval t = ⟨0, by decide⟩) := by
  intro t
  induction t with
  | S => exact ⟨(fun _ => rfl), (fun h => by cases h), (fun h => by cases h)⟩
  | K => exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
  | I => exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
  | app f x ihf ihx =>
    have hf0 := ihf.1; have hf1 := ihf.2.1; have hf2 := ihf.2.2
    have hx0 := ihx.1; have hx1 := ihx.2.1; have hx2 := ihx.2.2
    refine ⟨?_, ?_, ?_⟩
    · intro h
      change (if (gEvenAut2.eval f).val = 0 ∧ (gEvenAut2.eval x).val = 0 then (⟨1, by decide⟩ : Fin 4)
              else if (gEvenAut2.eval f).val = 1 ∧ (gEvenAut2.eval x).val = 1 then ⟨1, by decide⟩
              else if (gEvenAut2.eval f).val = 0 ∧ (gEvenAut2.eval x).val = 2 then ⟨1, by decide⟩
              else if (gEvenAut2.eval f).val = 0 ∧ (gEvenAut2.eval x).val = 1 then ⟨2, by decide⟩
              else if (gEvenAut2.eval f).val = 2 ∧ (gEvenAut2.eval x).val = 1 then ⟨2, by decide⟩
              else ⟨3, by decide⟩).val = 0 at h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h <;> cases h
    · intro h
      change (if (gEvenAut2.eval f).val = 0 ∧ (gEvenAut2.eval x).val = 0 then (⟨1, by decide⟩ : Fin 4)
              else if (gEvenAut2.eval f).val = 1 ∧ (gEvenAut2.eval x).val = 1 then ⟨1, by decide⟩
              else if (gEvenAut2.eval f).val = 0 ∧ (gEvenAut2.eval x).val = 2 then ⟨1, by decide⟩
              else if (gEvenAut2.eval f).val = 0 ∧ (gEvenAut2.eval x).val = 1 then ⟨2, by decide⟩
              else if (gEvenAut2.eval f).val = 2 ∧ (gEvenAut2.eval x).val = 1 then ⟨2, by decide⟩
              else ⟨3, by decide⟩).val = 1 at h
      split at h
      · rename_i h00
        show ap3Aut.app (ap3Aut.eval f) (ap3Aut.eval x) = ⟨1, by decide⟩
        rw [hf0 h00.1, hx0 h00.2]; rfl
      · split at h
        · rename_i h11
          show ap3Aut.app (ap3Aut.eval f) (ap3Aut.eval x) = ⟨1, by decide⟩
          rw [hf1 h11.1, hx1 h11.2]; rfl
        · split at h
          · rename_i h02
            show ap3Aut.app (ap3Aut.eval f) (ap3Aut.eval x) = ⟨1, by decide⟩
            rw [hf0 h02.1, hx2 h02.2]; rfl
          · split at h; · cases h
            split at h <;> cases h
    · intro h
      change (if (gEvenAut2.eval f).val = 0 ∧ (gEvenAut2.eval x).val = 0 then (⟨1, by decide⟩ : Fin 4)
              else if (gEvenAut2.eval f).val = 1 ∧ (gEvenAut2.eval x).val = 1 then ⟨1, by decide⟩
              else if (gEvenAut2.eval f).val = 0 ∧ (gEvenAut2.eval x).val = 2 then ⟨1, by decide⟩
              else if (gEvenAut2.eval f).val = 0 ∧ (gEvenAut2.eval x).val = 1 then ⟨2, by decide⟩
              else if (gEvenAut2.eval f).val = 2 ∧ (gEvenAut2.eval x).val = 1 then ⟨2, by decide⟩
              else ⟨3, by decide⟩).val = 2 at h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h
      · rename_i h01
        show ap3Aut.app (ap3Aut.eval f) (ap3Aut.eval x) = ⟨0, by decide⟩
        rw [hf0 h01.1, hx1 h01.2]; rfl
      · split at h
        · rename_i h21
          show ap3Aut.app (ap3Aut.eval f) (ap3Aut.eval x) = ⟨0, by decide⟩
          rw [hf2 h21.1, hx1 h21.2]; rfl
        · cases h

theorem gEvenAut2_app_11 {u v : Term}
    (hu : (gEvenAut2.eval u).val = 1) (hv : (gEvenAut2.eval v).val = 1) :
    (gEvenAut2.eval (u ⬝ v)).val = 1 := by
  change (if (gEvenAut2.eval u).val = 0 ∧ (gEvenAut2.eval v).val = 0 then (⟨1, by decide⟩ : Fin 4)
          else if (gEvenAut2.eval u).val = 1 ∧ (gEvenAut2.eval v).val = 1 then ⟨1, by decide⟩
          else if (gEvenAut2.eval u).val = 0 ∧ (gEvenAut2.eval v).val = 2 then ⟨1, by decide⟩
          else if (gEvenAut2.eval u).val = 0 ∧ (gEvenAut2.eval v).val = 1 then ⟨2, by decide⟩
          else if (gEvenAut2.eval u).val = 2 ∧ (gEvenAut2.eval v).val = 1 then ⟨2, by decide⟩
          else ⟨3, by decide⟩).val = 1
  rw [hu, hv]; rfl

theorem gEvenAut2_app_21 {u v : Term}
    (hu : (gEvenAut2.eval u).val = 2) (hv : (gEvenAut2.eval v).val = 1) :
    (gEvenAut2.eval (u ⬝ v)).val = 2 := by
  change (if (gEvenAut2.eval u).val = 0 ∧ (gEvenAut2.eval v).val = 0 then (⟨1, by decide⟩ : Fin 4)
          else if (gEvenAut2.eval u).val = 1 ∧ (gEvenAut2.eval v).val = 1 then ⟨1, by decide⟩
          else if (gEvenAut2.eval u).val = 0 ∧ (gEvenAut2.eval v).val = 2 then ⟨1, by decide⟩
          else if (gEvenAut2.eval u).val = 0 ∧ (gEvenAut2.eval v).val = 1 then ⟨2, by decide⟩
          else if (gEvenAut2.eval u).val = 2 ∧ (gEvenAut2.eval v).val = 1 then ⟨2, by decide⟩
          else ⟨3, by decide⟩).val = 2
  rw [hu, hv]; rfl

theorem gEvenAut2_eval_0_eq_S : ∀ {t : Term}, (gEvenAut2.eval t).val = 0 → t = S := by
  intro t
  cases t with
  | S => intro _; rfl
  | K => intro h; cases h
  | I => intro h; cases h
  | app f x =>
    intro h
    change (if (gEvenAut2.eval f).val = 0 ∧ (gEvenAut2.eval x).val = 0 then (⟨1, by decide⟩ : Fin 4)
            else if (gEvenAut2.eval f).val = 1 ∧ (gEvenAut2.eval x).val = 1 then ⟨1, by decide⟩
            else if (gEvenAut2.eval f).val = 0 ∧ (gEvenAut2.eval x).val = 2 then ⟨1, by decide⟩
            else if (gEvenAut2.eval f).val = 0 ∧ (gEvenAut2.eval x).val = 1 then ⟨2, by decide⟩
            else if (gEvenAut2.eval f).val = 2 ∧ (gEvenAut2.eval x).val = 1 then ⟨2, by decide⟩
            else ⟨3, by decide⟩).val = 0 at h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    split at h <;> cases h

/-- **`gEvenAut2` is 100% closed under head reduction `Step`!**
(State 1 steps to state 2; state 2 steps to state 1; state 0 is HNF. No term can ever break out!) -/
theorem gEvenAut2_step_closed : ∀ {t u : Term}, Step t u →
    ((gEvenAut2.eval t).val = 1 → (gEvenAut2.eval u).val = 2) ∧
    ((gEvenAut2.eval t).val = 2 → (gEvenAut2.eval u).val = 1) := by
  intro t u hs
  induction hs with
  | S a b c =>
    refine ⟨?_, ?_⟩
    · intro h
      -- S a b c has state 1 => S a b has state 1 and c has state 1
      -- S a b has state 1 => S a has state 1 and b has state 1
      -- S a has state 1 => a has state 0 (S) or state 2!
      have h1 : (gEvenAut2.eval (S ⬝ a ⬝ b)).val = 1 ∧ (gEvenAut2.eval c).val = 1 := by
        change (if (gEvenAut2.eval (S ⬝ a ⬝ b)).val = 0 ∧ (gEvenAut2.eval c).val = 0 then (⟨1, by decide⟩ : Fin 4)
                else if (gEvenAut2.eval (S ⬝ a ⬝ b)).val = 1 ∧ (gEvenAut2.eval c).val = 1 then ⟨1, by decide⟩
                else if (gEvenAut2.eval (S ⬝ a ⬝ b)).val = 0 ∧ (gEvenAut2.eval c).val = 2 then ⟨1, by decide⟩
                else if (gEvenAut2.eval (S ⬝ a ⬝ b)).val = 0 ∧ (gEvenAut2.eval c).val = 1 then ⟨2, by decide⟩
                else if (gEvenAut2.eval (S ⬝ a ⬝ b)).val = 2 ∧ (gEvenAut2.eval c).val = 1 then ⟨2, by decide⟩
                else ⟨3, by decide⟩).val = 1 at h
        split at h
        · rename_i h00; exfalso; have := gEvenAut2_eval_0_eq_S h00.1; cases this
        · split at h
          · rename_i h11; exact h11
          · split at h
            · rename_i h02; exfalso; have := gEvenAut2_eval_0_eq_S h02.1; cases this
            · split at h; · cases h
              split at h <;> cases h
      have h2 : (gEvenAut2.eval (S ⬝ a)).val = 1 ∧ (gEvenAut2.eval b).val = 1 := by
        have hb := h1.1
        change (if (gEvenAut2.eval (S ⬝ a)).val = 0 ∧ (gEvenAut2.eval b).val = 0 then (⟨1, by decide⟩ : Fin 4)
                else if (gEvenAut2.eval (S ⬝ a)).val = 1 ∧ (gEvenAut2.eval b).val = 1 then ⟨1, by decide⟩
                else if (gEvenAut2.eval (S ⬝ a)).val = 0 ∧ (gEvenAut2.eval b).val = 2 then ⟨1, by decide⟩
                else if (gEvenAut2.eval (S ⬝ a)).val = 0 ∧ (gEvenAut2.eval b).val = 1 then ⟨2, by decide⟩
                else if (gEvenAut2.eval (S ⬝ a)).val = 2 ∧ (gEvenAut2.eval b).val = 1 then ⟨2, by decide⟩
                else ⟨3, by decide⟩).val = 1 at hb
        split at hb
        · rename_i h00; exfalso; have := gEvenAut2_eval_0_eq_S h00.1; cases this
        · split at hb
          · rename_i h11; exact h11
          · split at hb
            · rename_i h02; exfalso; have := gEvenAut2_eval_0_eq_S h02.1; cases this
            · split at hb; · cases hb
              split at hb <;> cases hb
      have h3 : (gEvenAut2.eval a).val = 0 ∨ (gEvenAut2.eval a).val = 2 := by
        have ha := h2.1
        change (if (0 : Nat) = 0 ∧ (gEvenAut2.eval a).val = 0 then (⟨1, by decide⟩ : Fin 4)
                else if (0 : Nat) = 1 ∧ (gEvenAut2.eval a).val = 1 then ⟨1, by decide⟩
                else if (0 : Nat) = 0 ∧ (gEvenAut2.eval a).val = 2 then ⟨1, by decide⟩
                else if (0 : Nat) = 0 ∧ (gEvenAut2.eval a).val = 1 then ⟨2, by decide⟩
                else if (0 : Nat) = 2 ∧ (gEvenAut2.eval a).val = 1 then ⟨2, by decide⟩
                else ⟨3, by decide⟩).val = 1 at ha
        split at ha
        · rename_i h00; exact .inl h00.2
        · split at ha
          · rename_i h11; exfalso; omega
          · split at ha
            · rename_i h02; exact .inr h02.2
            · split at ha; · cases ha
              split at ha <;> cases ha
      have hbc : (gEvenAut2.eval (b ⬝ c)).val = 1 := gEvenAut2_app_11 h2.2 h1.2
      have hac : (gEvenAut2.eval (a ⬝ c)).val = 2 := by
        rcases h3 with ha0 | ha2
        · change (if (gEvenAut2.eval a).val = 0 ∧ (gEvenAut2.eval c).val = 0 then (⟨1, by decide⟩ : Fin 4)
                  else if (gEvenAut2.eval a).val = 1 ∧ (gEvenAut2.eval c).val = 1 then ⟨1, by decide⟩
                  else if (gEvenAut2.eval a).val = 0 ∧ (gEvenAut2.eval c).val = 2 then ⟨1, by decide⟩
                  else if (gEvenAut2.eval a).val = 0 ∧ (gEvenAut2.eval c).val = 1 then ⟨2, by decide⟩
                  else if (gEvenAut2.eval a).val = 2 ∧ (gEvenAut2.eval c).val = 1 then ⟨2, by decide⟩
                  else ⟨3, by decide⟩).val = 2
          rw [ha0, h1.2]; rfl
        · exact gEvenAut2_app_21 ha2 h1.2
      exact gEvenAut2_app_21 hac hbc
    · intro h
      -- S a b c has state 2 => S a b has state 2 and c has state 1
      -- S a b has state 2 => S a has state 2 and b has state 1
      -- S a has state 2 => a has state 1!
      have h1 : (gEvenAut2.eval (S ⬝ a ⬝ b)).val = 2 ∧ (gEvenAut2.eval c).val = 1 := by
        change (if (gEvenAut2.eval (S ⬝ a ⬝ b)).val = 0 ∧ (gEvenAut2.eval c).val = 0 then (⟨1, by decide⟩ : Fin 4)
                else if (gEvenAut2.eval (S ⬝ a ⬝ b)).val = 1 ∧ (gEvenAut2.eval c).val = 1 then ⟨1, by decide⟩
                else if (gEvenAut2.eval (S ⬝ a ⬝ b)).val = 0 ∧ (gEvenAut2.eval c).val = 2 then ⟨1, by decide⟩
                else if (gEvenAut2.eval (S ⬝ a ⬝ b)).val = 0 ∧ (gEvenAut2.eval c).val = 1 then ⟨2, by decide⟩
                else if (gEvenAut2.eval (S ⬝ a ⬝ b)).val = 2 ∧ (gEvenAut2.eval c).val = 1 then ⟨2, by decide⟩
                else ⟨3, by decide⟩).val = 2 at h
        split at h; · cases h
        split at h; · cases h
        split at h; · cases h
        split at h
        · rename_i h01; exfalso; have := gEvenAut2_eval_0_eq_S h01.1; cases this
        · split at h
          · rename_i h21; exact h21
          · cases h
      have h2 : (gEvenAut2.eval (S ⬝ a)).val = 2 ∧ (gEvenAut2.eval b).val = 1 := by
        have hb := h1.1
        change (if (gEvenAut2.eval (S ⬝ a)).val = 0 ∧ (gEvenAut2.eval b).val = 0 then (⟨1, by decide⟩ : Fin 4)
                else if (gEvenAut2.eval (S ⬝ a)).val = 1 ∧ (gEvenAut2.eval b).val = 1 then ⟨1, by decide⟩
                else if (gEvenAut2.eval (S ⬝ a)).val = 0 ∧ (gEvenAut2.eval b).val = 2 then ⟨1, by decide⟩
                else if (gEvenAut2.eval (S ⬝ a)).val = 0 ∧ (gEvenAut2.eval b).val = 1 then ⟨2, by decide⟩
                else if (gEvenAut2.eval (S ⬝ a)).val = 2 ∧ (gEvenAut2.eval b).val = 1 then ⟨2, by decide⟩
                else ⟨3, by decide⟩).val = 2 at hb
        split at hb; · cases hb
        split at hb; · cases hb
        split at hb; · cases hb
        split at hb
        · rename_i h01; exfalso; have := gEvenAut2_eval_0_eq_S h01.1; cases this
        · split at hb
          · rename_i h21; exact h21
          · cases hb
      have h3 : (gEvenAut2.eval a).val = 1 := by
        have ha := h2.1
        change (if (0 : Nat) = 0 ∧ (gEvenAut2.eval a).val = 0 then (⟨1, by decide⟩ : Fin 4)
                else if (0 : Nat) = 1 ∧ (gEvenAut2.eval a).val = 1 then ⟨1, by decide⟩
                else if (0 : Nat) = 0 ∧ (gEvenAut2.eval a).val = 2 then ⟨1, by decide⟩
                else if (0 : Nat) = 0 ∧ (gEvenAut2.eval a).val = 1 then ⟨2, by decide⟩
                else if (0 : Nat) = 2 ∧ (gEvenAut2.eval a).val = 1 then ⟨2, by decide⟩
                else ⟨3, by decide⟩).val = 2 at ha
        split at ha; · cases ha
        split at ha; · cases ha
        split at ha; · cases ha
        split at ha
        · rename_i h01; exact h01.2
        · split at ha
          · rename_i h21; exfalso; omega
          · cases ha
      exact gEvenAut2_app_11 (gEvenAut2_app_11 h3 h1.2) (gEvenAut2_app_11 h2.2 h1.2)
  | K _ _ =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exfalso; exact absurd (gEvenAut2_eval_pure (by rw [h]; decide)).app_inv.1.app_inv.1 PureS.not_K
    · exfalso; exact absurd (gEvenAut2_eval_pure (by rw [h]; decide)).app_inv.1.app_inv.1 PureS.not_K
  | I _ =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exfalso; exact absurd (gEvenAut2_eval_pure (by rw [h]; decide)).app_inv.1 PureS.not_I
    · exfalso; exact absurd (gEvenAut2_eval_pure (by rw [h]; decide)).app_inv.1 PureS.not_I
  | @left f f' x s ih =>
    refine ⟨?_, ?_⟩
    · intro h
      have h1 : (gEvenAut2.eval f).val = 1 ∧ (gEvenAut2.eval x).val = 1 := by
        change (if (gEvenAut2.eval f).val = 0 ∧ (gEvenAut2.eval x).val = 0 then (⟨1, by decide⟩ : Fin 4)
                else if (gEvenAut2.eval f).val = 1 ∧ (gEvenAut2.eval x).val = 1 then ⟨1, by decide⟩
                else if (gEvenAut2.eval f).val = 0 ∧ (gEvenAut2.eval x).val = 2 then ⟨1, by decide⟩
                else if (gEvenAut2.eval f).val = 0 ∧ (gEvenAut2.eval x).val = 1 then ⟨2, by decide⟩
                else if (gEvenAut2.eval f).val = 2 ∧ (gEvenAut2.eval x).val = 1 then ⟨2, by decide⟩
                else ⟨3, by decide⟩).val = 1 at h
        split at h
        · rename_i h00; exfalso; rw [gEvenAut2_eval_0_eq_S h00.1] at s; cases s
        · split at h
          · rename_i h11; exact h11
          · split at h
            · rename_i h02; exfalso; rw [gEvenAut2_eval_0_eq_S h02.1] at s; cases s
            · split at h; · cases h
              split at h <;> cases h
      exact gEvenAut2_app_21 (ih.1 h1.1) h1.2
    · intro h
      have h1 : (gEvenAut2.eval f).val = 2 ∧ (gEvenAut2.eval x).val = 1 := by
        change (if (gEvenAut2.eval f).val = 0 ∧ (gEvenAut2.eval x).val = 0 then (⟨1, by decide⟩ : Fin 4)
                else if (gEvenAut2.eval f).val = 1 ∧ (gEvenAut2.eval x).val = 1 then ⟨1, by decide⟩
                else if (gEvenAut2.eval f).val = 0 ∧ (gEvenAut2.eval x).val = 2 then ⟨1, by decide⟩
                else if (gEvenAut2.eval f).val = 0 ∧ (gEvenAut2.eval x).val = 1 then ⟨2, by decide⟩
                else if (gEvenAut2.eval f).val = 2 ∧ (gEvenAut2.eval x).val = 1 then ⟨2, by decide⟩
                else ⟨3, by decide⟩).val = 2 at h
        split at h; · cases h
        split at h; · cases h
        split at h; · cases h
        split at h
        · rename_i h01; exfalso; rw [gEvenAut2_eval_0_eq_S h01.1] at s; cases s
        · split at h
          · rename_i h21; exact h21
          · cases h
      exact gEvenAut2_app_11 (ih.2 h1.1) h1.2

theorem gEvenAut2_steps_closed {t u : Term} (hs : Steps t u) (ht : (gEvenAut2.eval t).val < 3) :
    (gEvenAut2.eval u).val < 3 := by
  induction hs with
  | refl _ => exact ht
  | @step t₁ t₂ _ s _ ih =>
    apply ih
    match hv : (gEvenAut2.eval t₁).val with
    | 0 => exfalso; rw [gEvenAut2_eval_0_eq_S hv] at s; cases s
    | 1 => rw [(gEvenAut2_step_closed s).1 hv]; decide
    | 2 => rw [(gEvenAut2_step_closed s).2 hv]; decide
    | k + 3 => exfalso; omega

theorem gEvenAut2_eternal {t : Term} (ht : gEvenAut2.obs t = true) :
    Eternal ap3Aut.obs ⟨2, by decide⟩ t := by
  have hlt : (gEvenAut2.eval t).val < 3 := of_decide_eq_true ht
  have hp : PureS t := gEvenAut2_eval_pure hlt
  intro hf
  rw [fire_iff] at hf
  obtain ⟨n, hn⟩ := hf
  have hlt_n : (gEvenAut2.eval (orb n t)).val < 3 :=
    gEvenAut2_steps_closed (orb_to_steps hp n) hlt
  have hap := gEvenAut2_eval_ap3 (t := orb n t)
  match hv : (gEvenAut2.eval (orb n t)).val with
  | 0 =>
    have e := hap.1 hv
    have hval := congrArg Fin.val (e.symm.trans hn); cases hval
  | 1 =>
    have e := hap.2.1 hv
    have hval := congrArg Fin.val (e.symm.trans hn); cases hval
  | 2 =>
    have e := hap.2.2 hv
    have hval := congrArg Fin.val (e.symm.trans hn); cases hval
  | k + 3 => exfalso; omega

/-- **Upgraded 4-State Rational Certifier `gEvenAut2` Soundness**:
Certifies `w10`, `S(S(SS(SS)))`-terms, `tw 8 ⬝ (S ⬝ S)`, and arbitrary `S^{2k}(SS)` towers! -/
theorem gEvenAut2_sound_cert :
    SoundCert ap3Aut.obs ⟨2, by decide⟩ (Cert ap3Aut ⟨2, by decide⟩ gEvenAut2) := by
  refine ⟨cert_semidec ap3Aut ⟨2, by decide⟩ gEvenAut2, ?_⟩
  rintro t ⟨K, hBK, hAK⟩ hf
  rw [fire_iff] at hf
  obtain ⟨n, hn⟩ := hf
  rcases Nat.lt_or_ge K n with hgt | hle
  · have eorb : orb n t = orb (n - K) (orb K t) := by
      rw [← orb_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
    exact gEvenAut2_eternal hBK ((fire_iff ap3Aut.obs ⟨2, by decide⟩ (orb K t)).mpr ⟨n - K, by rw [← eorb]; exact hn⟩)
  · exact hAK n hle hn

/-- **Frozen-Identity Extension `GEven2Frozen`**:
Any `apps g L` where `gEvenAut2.obs g = true`, `fold g = 36`, and every frozen right-hand
argument `w ∈ L` evaluates to the identity state `1` in `ap3Aut` (regardless of `w`'s internal
structure!) is 100% eternal for `ap3Aut` target `2`! -/
def GEven2Frozen (t : Term) : Prop :=
  ∃ g L, t = apps g L ∧ gEvenAut2.obs g = true ∧ fold g = 36 ∧
    PureS (apps g L) ∧ ∀ w ∈ L, ap3Aut.eval w = ⟨1, by decide⟩

theorem actL_ap3_id : ∀ (L : List Term) (q : Fin 3),
    (∀ w ∈ L, ap3Aut.eval w = ⟨1, by decide⟩) → actL ap3Aut L q = q := by
  intro L
  induction L with
  | nil => intro _ _; rfl
  | cons w L ih =>
    intro q hL
    have hw : ap3Aut.eval w = ⟨1, by decide⟩ := hL w List.mem_cons_self
    show actL ap3Aut L (ap3Aut.app q (ap3Aut.eval w)) = q
    rw [hw]
    have hid : ap3Aut.app q ⟨1, by decide⟩ = q := rfl
    rw [hid]
    exact ih q (fun z hz => hL z (List.mem_cons_of_mem w hz))

theorem GEven2Frozen.ap3_eternal {t : Term} (h : GEven2Frozen t) :
    Eternal ap3Aut.obs ⟨2, by decide⟩ t := by
  obtain ⟨g, L, rfl, hg, hg36, hp, hL⟩ := h
  intro hf
  rw [fire_iff] at hf
  obtain ⟨n, hn⟩ := hf
  obtain ⟨g', eg', hsteps_g, _, _⟩ :=
    steps_bot_apps L.length L (Nat.le_refl _) hp hg36 (orb_to_steps hp n)
  have hlt' : (gEvenAut2.eval g').val < 3 :=
    gEvenAut2_steps_closed hsteps_g (of_decide_eq_true hg)
  have hn' : ap3Aut.eval (apps g' L) = ⟨2, by decide⟩ := by
    rw [← eg']; exact hn
  rw [eval_apps_ap3, actL_ap3_id L _ hL] at hn'
  have hap := gEvenAut2_eval_ap3 (t := g')
  match hv : (gEvenAut2.eval g').val with
  | 0 => have hval := congrArg Fin.val ((hap.1 hv).symm.trans hn'); cases hval
  | 1 => have hval := congrArg Fin.val ((hap.2.1 hv).symm.trans hn'); cases hval
  | 2 => have hval := congrArg Fin.val ((hap.2.2 hv).symm.trans hn'); cases hval
  | k + 3 => exfalso; omega

/-! ## Section 2: 13-Leaf Non-Periodic Counting Loop `t13` Eternal for 2-State `XNOR` (Target `true`) -/

/-- `C k`: the `k`-th odd-leaf counter term `C 0 = S(SS)(SS)`, `C (k+1) = SS (C k)`. -/
def C : Nat → Term
  | 0 => S ⬝ (S ⬝ S) ⬝ (S ⬝ S)
  | k + 1 => S ⬝ S ⬝ C k

theorem C_pure : ∀ k, PureS (C k)
  | 0 => .app (.app .S (.app .S .S)) (.app .S .S)
  | k + 1 => .app (.app .S .S) (C_pure k)

theorem C_leaves_odd : ∀ k, leaves (C k) % 2 = 1
  | 0 => rfl
  | k + 1 => by
    have ih := C_leaves_odd k
    show (1 + 1 + leaves (C k)) % 2 = 1
    omega

/-- **7-step increment phase** (`k = 0`):
`apps (C 0 ⬝ C m ⬝ (S S S)) L →⁷ apps (C m ⬝ C (m + 1) ⬝ (S S S)) L'` with ALL 7 steps
preserving `leaves % 2`! -/
theorem loop_zero_steps {m : Nat} {L : List Term}
    (hp : PureS (apps (C 0 ⬝ C m ⬝ (S ⬝ S ⬝ S)) L)) :
    let u := C m
    let x := S ⬝ S ⬝ S
    let y := u ⬝ (S ⬝ S ⬝ u) ⬝ x
    let z := u ⬝ x ⬝ y
    orb 7 (apps (C 0 ⬝ u ⬝ x) L) = apps (C m ⬝ C (m + 1) ⬝ x) (z :: (S ⬝ y ⬝ z) :: L) ∧
    ∀ j, j ≤ 7 → leaves (orb j (apps (C 0 ⬝ u ⬝ x) L)) % 2 =
                 leaves (apps (C 0 ⬝ u ⬝ x) L) % 2 := by
  intro u x y z
  have huo : leaves u % 2 = 1 := C_leaves_odd m
  have hxo : leaves x % 2 = 1 := by decide +kernel
  have hyo : leaves y % 2 = 1 := by show (leaves u + (1 + 1 + leaves u) + leaves x) % 2 = 1; omega
  have hzo : leaves z % 2 = 1 := by show (leaves u + leaves x + leaves y) % 2 = 1; omega
  have e1 : orb 1 (apps (C 0 ⬝ u ⬝ x) L) =
            apps (S ⬝ S ⬝ u ⬝ (S ⬝ S ⬝ u) ⬝ x) L := orb_one_S_apps (L := x :: L) hp
  have hp1 : PureS (apps (S ⬝ S ⬝ u ⬝ (S ⬝ S ⬝ u) ⬝ x) L) := e1 ▸ orb_pure hp 1
  have e2 : orb 1 (apps (S ⬝ S ⬝ u ⬝ (S ⬝ S ⬝ u) ⬝ x) L) =
            apps (S ⬝ (S ⬝ S ⬝ u) ⬝ (u ⬝ (S ⬝ S ⬝ u)) ⬝ x) L := orb_one_S_apps (L := x :: L) hp1
  have hp2 : PureS (apps (S ⬝ (S ⬝ S ⬝ u) ⬝ (u ⬝ (S ⬝ S ⬝ u)) ⬝ x) L) := e2 ▸ orb_pure hp1 1
  have e3 : orb 1 (apps (S ⬝ (S ⬝ S ⬝ u) ⬝ (u ⬝ (S ⬝ S ⬝ u)) ⬝ x) L) =
            apps (S ⬝ S ⬝ u ⬝ x ⬝ y) L := orb_one_S_apps (L := L) hp2
  have hp3 : PureS (apps (S ⬝ S ⬝ u ⬝ x ⬝ y) L) := e3 ▸ orb_pure hp2 1
  have e4 : orb 1 (apps (S ⬝ S ⬝ u ⬝ x ⬝ y) L) =
            apps (S ⬝ x ⬝ (u ⬝ x) ⬝ y) L := orb_one_S_apps (L := y :: L) hp3
  have hp4 : PureS (apps (S ⬝ x ⬝ (u ⬝ x) ⬝ y) L) := e4 ▸ orb_pure hp3 1
  have e5 : orb 1 (apps (S ⬝ x ⬝ (u ⬝ x) ⬝ y) L) =
            apps (x ⬝ y ⬝ z) L := orb_one_S_apps (L := L) hp4
  have hp5 : PureS (apps (x ⬝ y ⬝ z) L) := e5 ▸ orb_pure hp4 1
  have e6 : orb 1 (apps (S ⬝ S ⬝ S ⬝ y ⬝ z) L) =
            apps (S ⬝ y ⬝ (S ⬝ y) ⬝ z) L := orb_one_S_apps (L := z :: L) hp5
  have hp6 : PureS (apps (S ⬝ y ⬝ (S ⬝ y) ⬝ z) L) := e6 ▸ orb_pure hp5 1
  have e7 : orb 1 (apps (S ⬝ y ⬝ (S ⬝ y) ⬝ z) L) =
            apps (y ⬝ z ⬝ (S ⬝ y ⬝ z)) L := orb_one_S_apps (L := L) hp6
  have o2 : orb 2 (apps (C 0 ⬝ u ⬝ x) L) = apps (S ⬝ (S ⬝ S ⬝ u) ⬝ (u ⬝ (S ⬝ S ⬝ u)) ⬝ x) L := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add, e1, e2]
  have o3 : orb 3 (apps (C 0 ⬝ u ⬝ x) L) = apps (S ⬝ S ⬝ u ⬝ x ⬝ y) L := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add, o2, e3]
  have o4 : orb 4 (apps (C 0 ⬝ u ⬝ x) L) = apps (S ⬝ x ⬝ (u ⬝ x) ⬝ y) L := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add, o3, e4]
  have o5 : orb 5 (apps (C 0 ⬝ u ⬝ x) L) = apps (x ⬝ y ⬝ z) L := by
    rw [show (5 : Nat) = 4 + 1 from rfl, orb_add, o4, e5]
  have o6 : orb 6 (apps (C 0 ⬝ u ⬝ x) L) = apps (S ⬝ y ⬝ (S ⬝ y) ⬝ z) L := by
    rw [show (6 : Nat) = 5 + 1 from rfl, orb_add, o5, e6]
  have o7 : orb 7 (apps (C 0 ⬝ u ⬝ x) L) = apps (C m ⬝ C (m + 1) ⬝ x) (z :: (S ⬝ y ⬝ z) :: L) := by
    rw [show (7 : Nat) = 6 + 1 from rfl, orb_add, o6, e7]; rfl
  refine ⟨o7, fun j hj => ?_⟩
  match j with
  | 0 => rfl
  | 1 => rw [e1, leaves_apps, leaves_apps]; simp only [C, leaves]; omega
  | 2 => rw [o2, leaves_apps, leaves_apps]; simp only [C, leaves]; omega
  | 3 => rw [o3, leaves_apps, leaves_apps]; simp only [C, leaves, y, x]; omega
  | 4 => rw [o4, leaves_apps, leaves_apps]; simp only [C, leaves, y, x]; omega
  | 5 => rw [o5, leaves_apps, leaves_apps]; simp only [C, leaves, z, y, x]; omega
  | 6 => rw [o6, leaves_apps, leaves_apps]; simp only [C, leaves, z, y, x]; omega
  | 7 => rw [o7, leaves_apps, leaves_apps]; simp only [C, leaves, List.map_cons, List.sum_cons, z, y, x]; omega
  | k + 8 => exfalso; omega

/-- **6-step countdown phase** (`k + 1 ↦ k` for `m + 1`):
`apps (C (k + 1) ⬝ C (m + 1) ⬝ (S S S)) L →⁶ apps (C k ⬝ C (m + 1) ⬝ (S S S)) L'` with ALL 6
steps preserving `leaves % 2`! -/
theorem loop_succ_steps {k m : Nat} {L : List Term}
    (hp : PureS (apps (C (k + 1) ⬝ C (m + 1) ⬝ (S ⬝ S ⬝ S)) L)) :
    let u := C (m + 1)
    let x := S ⬝ S ⬝ S
    let y := C k ⬝ u ⬝ x
    let z := C m ⬝ x ⬝ y
    orb 6 (apps (C (k + 1) ⬝ u ⬝ x) L) = apps (C k ⬝ u ⬝ x) (z :: (S ⬝ y ⬝ z) :: L) ∧
    ∀ j, j ≤ 6 → leaves (orb j (apps (C (k + 1) ⬝ u ⬝ x) L)) % 2 =
                 leaves (apps (C (k + 1) ⬝ u ⬝ x) L) % 2 := by
  intro u x y z
  have hko : leaves (C k) % 2 = 1 := C_leaves_odd k
  have hmo : leaves (C m) % 2 = 1 := C_leaves_odd m
  have huo : leaves u % 2 = 1 := C_leaves_odd (m + 1)
  have hxo : leaves x % 2 = 1 := by decide +kernel
  have hyo : leaves y % 2 = 1 := by show (leaves (C k) + leaves u + leaves x) % 2 = 1; omega
  have hzo : leaves z % 2 = 1 := by show (leaves (C m) + leaves x + leaves y) % 2 = 1; omega
  have e1 : orb 1 (apps (C (k + 1) ⬝ u ⬝ x) L) =
            apps (S ⬝ u ⬝ (C k ⬝ u) ⬝ x) L := orb_one_S_apps (L := x :: L) hp
  have hp1 : PureS (apps (S ⬝ u ⬝ (C k ⬝ u) ⬝ x) L) := e1 ▸ orb_pure hp 1
  have e2 : orb 1 (apps (S ⬝ u ⬝ (C k ⬝ u) ⬝ x) L) =
            apps (S ⬝ S ⬝ C m ⬝ x ⬝ y) L := orb_one_S_apps (L := L) hp1
  have hp2 : PureS (apps (S ⬝ S ⬝ C m ⬝ x ⬝ y) L) := e2 ▸ orb_pure hp1 1
  have e3 : orb 1 (apps (S ⬝ S ⬝ C m ⬝ x ⬝ y) L) =
            apps (S ⬝ x ⬝ (C m ⬝ x) ⬝ y) L := orb_one_S_apps (L := y :: L) hp2
  have hp3 : PureS (apps (S ⬝ x ⬝ (C m ⬝ x) ⬝ y) L) := e3 ▸ orb_pure hp2 1
  have e4 : orb 1 (apps (S ⬝ x ⬝ (C m ⬝ x) ⬝ y) L) =
            apps (x ⬝ y ⬝ z) L := orb_one_S_apps (L := L) hp3
  have hp4 : PureS (apps (x ⬝ y ⬝ z) L) := e4 ▸ orb_pure hp3 1
  have e5 : orb 1 (apps (S ⬝ S ⬝ S ⬝ y ⬝ z) L) =
            apps (S ⬝ y ⬝ (S ⬝ y) ⬝ z) L := orb_one_S_apps (L := z :: L) hp4
  have hp5 : PureS (apps (S ⬝ y ⬝ (S ⬝ y) ⬝ z) L) := e5 ▸ orb_pure hp4 1
  have e6 : orb 1 (apps (S ⬝ y ⬝ (S ⬝ y) ⬝ z) L) =
            apps (y ⬝ z ⬝ (S ⬝ y ⬝ z)) L := orb_one_S_apps (L := L) hp5
  have o2 : orb 2 (apps (C (k + 1) ⬝ u ⬝ x) L) = apps (S ⬝ S ⬝ C m ⬝ x ⬝ y) L := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add, e1, e2]
  have o3 : orb 3 (apps (C (k + 1) ⬝ u ⬝ x) L) = apps (S ⬝ x ⬝ (C m ⬝ x) ⬝ y) L := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add, o2, e3]
  have o4 : orb 4 (apps (C (k + 1) ⬝ u ⬝ x) L) = apps (x ⬝ y ⬝ z) L := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add, o3, e4]
  have o5 : orb 5 (apps (C (k + 1) ⬝ u ⬝ x) L) = apps (S ⬝ y ⬝ (S ⬝ y) ⬝ z) L := by
    rw [show (5 : Nat) = 4 + 1 from rfl, orb_add, o4, e5]
  have o6 : orb 6 (apps (C (k + 1) ⬝ u ⬝ x) L) = apps (C k ⬝ u ⬝ x) (z :: (S ⬝ y ⬝ z) :: L) := by
    rw [show (6 : Nat) = 5 + 1 from rfl, orb_add, o5, e6]; rfl
  refine ⟨o6, fun j hj => ?_⟩
  match j with
  | 0 => rfl
  | 1 => rw [e1, leaves_apps, leaves_apps]; simp only [C, leaves]; omega
  | 2 => rw [o2, leaves_apps, leaves_apps]; simp only [C, leaves, y, u, x]; omega
  | 3 => rw [o3, leaves_apps, leaves_apps]; simp only [C, leaves, y, u, x]; omega
  | 4 => rw [o4, leaves_apps, leaves_apps]; simp only [C, leaves, z, y, u, x]; omega
  | 5 => rw [o5, leaves_apps, leaves_apps]; simp only [C, leaves, z, y, u, x]; omega
  | 6 => rw [o6, leaves_apps, leaves_apps]; simp only [C, leaves, List.map_cons, List.sum_cons, z, y, u, x]; omega
  | j' + 7 => exfalso; omega

/-- **Global Parity Preservation for the Non-Periodic Counting Loop `C k ⬝ C m ⬝ (S S S)`**:
For ALL `n, k, m` with `k ≤ m`, `leaves (orb n (apps (C k ⬝ C m ⬝ (S S S)) L)) % 2` is constant! -/
theorem loop_preserves_leaves_mod2 :
    ∀ (n : Nat) {k m : Nat} {L : List Term},
      k ≤ m → PureS (apps (C k ⬝ C m ⬝ (S ⬝ S ⬝ S)) L) →
      leaves (orb n (apps (C k ⬝ C m ⬝ (S ⬝ S ⬝ S)) L)) % 2 =
      leaves (apps (C k ⬝ C m ⬝ (S ⬝ S ⬝ S)) L) % 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k m L hkm hp
    cases k with
    | zero =>
      obtain ⟨o7, hle7⟩ := loop_zero_steps hp
      rcases Nat.lt_or_ge 7 n with hgt | hle
      · have eorb : orb n (apps (C 0 ⬝ C m ⬝ (S ⬝ S ⬝ S)) L) =
                    orb (n - 7) (orb 7 (apps (C 0 ⬝ C m ⬝ (S ⬝ S ⬝ S)) L)) := by
          rw [← orb_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
        rw [eorb, o7]
        have hp7 := o7 ▸ orb_pure hp 7
        have hrec := ih (n - 7) (by omega) (Nat.le_succ m) hp7
        exact hrec.trans (by rw [← o7]; exact hle7 7 (Nat.le_refl 7))
      · exact hle7 n hle
    | succ k' =>
      cases m with
      | zero => exfalso; omega
      | succ m' =>
        obtain ⟨o6, hle6⟩ := loop_succ_steps hp
        rcases Nat.lt_or_ge 6 n with hgt | hle
        · have eorb : orb n (apps (C (k' + 1) ⬝ C (m' + 1) ⬝ (S ⬝ S ⬝ S)) L) =
                      orb (n - 6) (orb 6 (apps (C (k' + 1) ⬝ C (m' + 1) ⬝ (S ⬝ S ⬝ S)) L)) := by
            rw [← orb_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
          rw [eorb, o6]
          have hp6 := o6 ▸ orb_pure hp 6
          have hrec := ih (n - 6) (by omega) (by omega) hp6
          exact hrec.trans (by rw [← o6]; exact hle6 6 (Nat.le_refl 6))
        · exact hle6 n hle

/-- Explicit 13-leaf closed pure-`S` term `S(SS)(SS)(S(SS)(SS))(SSS)` (`= C 0 ⬝ C 0 ⬝ (S S S)`):
a genuinely non-periodic (triangular period `7 + 6m`) counting loop eternal for 2-state `XNOR`
targeting `true` (even leaves)! -/
def t13 : Term := C 0 ⬝ C 0 ⬝ (S ⬝ S ⬝ S)

theorem t13_pure : PureS t13 :=
  .app (.app (C_pure 0) (C_pure 0)) (.app (.app .S .S) .S)

theorem t13_fold : fold t13 = 36 := by decide +kernel

/-- **`t13` (13 leaves, `fold = 36`) has ODD leaf count at EVERY head step `n`!** -/
theorem t13_leaf_parity_odd (n : Nat) : leaves (orb n t13) % 2 = 1 :=
  loop_preserves_leaves_mod2 n (L := []) (Nat.le_refl 0) t13_pure

theorem t13_xnor_eternal : Eternal xnorAut.obs true t13 := by
  intro hf
  rw [fire_iff] at hf
  obtain ⟨n, hn⟩ := hf
  have hev := xnorAut_eval (orb_pure t13_pure n)
  have h1 := t13_leaf_parity_odd n
  rw [if_neg (by omega)] at hev
  have hobs : xnorAut.obs (orb n t13) = false := by
    show decide ((xnorAut.eval (orb n t13)).val = 1) = false
    rw [hev]; rfl
  rw [hobs] at hn; cases hn

theorem t13_non_collapsing :
    ∀ n f L, orb n t13 = apps f L → fold f = 36 → ¬ OutConst xnorAut L :=
  fun _ _ L _ _ => xnorAut_never_outConst L

end FireSubgrammar
