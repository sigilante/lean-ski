import Ski.WeakBases
import Ski.HnfSound

/-!
# Decidability & Computational Power on the 3-Axis Cube Interior

This module fills in the intermediate vertices of the 3-axis conservation-law cube between
pure `S` and `λI`-complete `{S, B, C, I}` (extending `Ski.WeakBases` for the `SI`-series map).

## What is proved

### Part 1 — `{S, I}` (`PureSI`) HNF Structure, Applicative Fibonacci `S^k I`, and Breaking `C_4`
- **Rigorous Head-Divergence of `Ω` and `M ⬝ u`** (`div_M_of_steps_M`, `omega_no_whnf`):
  For any `u` with `Steps u M_term` and any spine `L`, `appsL (M_term ⬝ u) L` has no `Whnf`.
  In particular, `Ω := M_term ⬝ M_term` has no `Whnf` under head reduction (`¬ ∃ w, Eval Ω w`),
  and `iterSI 1 ⬝ I ⬝ M_term` has no `Whnf` (`iterSI_1_I_M_no_whnf`).
- **Applicative Fibonacci Recurrence** (`iterSI`, `fib`, `iterSI_steps_fib`):
  `iterSI k ⬝ a ⬝ b` (`S^k I ⬝ a ⬝ b`) head-reduces to `fib a b (k + 2)`, where
  `fib a b 0 = a`, `fib a b 1 = b`, `fib a b (n + 2) = fib a b n ⬝ fib a b (n + 1)`.
- **Breaking Pure `S`'s `C_4` Tower Collapse in `{S, I}`**:
  Whereas in pure `S` all `S^k S` collapse at `k = 4` (`HnfS.fold (S^k S) = 31` for `k ≥ 4`),
  in `{S, I}` the tower `iterSI k = S^k I` has **4 adjacent HNF separations** (`0 ≠ 1`,
  `4 ≠ 5`, `5 ≠ 6`, `6 ≠ 7`), refuting pure `S`'s `C_4` collapse:
  - Context `(I, M_term)`: `k = 0` hits `Whnf` (`iterSI_0_I_M_eval`), `k = 1` diverges (`iterSI_1_I_M_no_whnf`).
  - Context `(S, S ⬝ S)`: `k = 4` hits `Whnf` (`iterSI_4_S_SS_eval`), `k = 5` reduces to `PureS` `fib S (S ⬝ S) 7` with `HnfS.fold = 36` and diverges (`iterSI_5_S_SS_no_whnf`).
  - Context `(S, S)`: `k = 5` hits `Whnf` (`iterSI_5_S_S_eval`), `k = 6` reduces to `PureS` `fib S S 8` with `HnfS.fold = 36` and diverges (`iterSI_6_S_S_no_whnf`).
  - Context `(I, S)`: `k = 6` hits `Whnf` (`iterSI_6_I_S_eval`), `k = 7` weakly reduces to `fib S S 8` (`fold = 36`) and diverges via Church–Rosser (`iterSI_7_I_S_no_whnf`).
  - Bundled in `si_breaks_C4_tower_collapse`.

### Part 2 — Expressiveness & Exact Boundary of `{S, B, I}` / `{S, B, W, I}`
- **Positive Expressiveness inside `{S, B, I}` (NO `C`, NO `W`)**:
  - `succ_sbi := cS ⋄ cB` (`succ_sbi_spec`),
  - `add_sbi := cB ⋄ cS ⋄ (cB ⋄ cB)` (`add_sbi_spec`),
  - `mul_sbi := cB` (`mul_sbi_spec`),
  - **Turing's fixed-point combinator `Θ`** inside `{S, B, I}` (`A_sbi := cB ⋄ (cS ⋄ cI) ⋄ (cS ⋄ cI ⋄ cI)`,
    `Theta_sbi := A_sbi ⋄ A_sbi`, `Theta_sbi_spec : ∀ f, BSteps basisSBI (Theta_sbi ⋄ f) (f ⋄ (Theta_sbi ⋄ f))`).
- **Negative Obstructions on `{S, B, I}` and `{S, B, W, I}`**:
  - `no_pair_in_SBWI`: Even `{S, B, W, I}` cannot define Church / `λI`-pairing
    (`F ⋄ x ⋄ y ⋄ z =_{SBWI} z ⋄ x ⋄ y`), as a 2-line corollary of Law 3 (`evalM2_bconv`).
  - `no_W_in_SBI`: `{S, B, I}` cannot define `W` (`F ⋄ x ⋄ y →* (x ⋄ y) ⋄ y`), proved via the
    syntactic invariant `NoW_SBI` (`NoClosedRightOfX ∧ (2 ≤ varCount 0 ∨ YBeforeX ∨ DoubleYFreeOfX ∨ varCount 1 ≤ 1)`).

### Part 3 — Complete Finite-Model Separation of Intermediate Cube Vertices (`Fin 3` Scalpel)
- **3-Element Model `M_SB`** (`[[0,0,0],[0,0,0],[0,2,0]]`): validates `basisSB` (`{S, B}`) at `0`
  under full `BConv basisSB`, separating `{S, B}` from `W` and `T` (`no_W_in_SB`, `no_T_in_SB`).
- **3-Element Model `M_SBCWJ`** (`[[0,0,0],[0,0,0],[0,0,1]]`): validates ALL FIVE of
  `{S, B, C, W, J}` at `0` under full `BConv basisSBCWJ`, simultaneously separating `{S, B, C, W, J}`
  from `T` and `M` (`no_T_in_SBCWJ`, `no_M_in_SBCWJ`).
- Bundled in `cube_interior_summary`.
-/

namespace CubeInterior
open Term HnfS WeakBases

/-! ## Part 1: `{S, I}` (`PureSI`) HNF Structure, Applicative Fibonacci `S^k I`, and Breaking `C_4` -/

section Part1SI

/-- Apply a list of arguments on the right: `appsL t [a₁, ..., aₙ] = t ⬝ a₁ ⬝ ... ⬝ aₙ`. -/
def appsL : Term → List Term → Term
  | t, [] => t
  | t, a :: L => appsL (t ⬝ a) L

theorem appsL_step {t u : Term} (h : Step t u) : ∀ L, Step (appsL t L) (appsL u L)
  | [] => h
  | a :: L => appsL_step (.left a h) L

theorem appsL_steps {t u : Term} (h : Steps t u) (L : List Term) :
    Steps (appsL t L) (appsL u L) := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (appsL_step s L) ih

/-- If `Step t u` and `Eval t w`, then `Eval u w` with strictly fewer steps. -/
theorem steps_of_step_eval {t u w : Term} (hs : Step t u) (h : Steps t w) (hw : Whnf w) :
    Steps u w := by
  cases h with
  | refl _ => exact (Whnf.no_step hw hs).elim
  | step hs' rest =>
    rw [Step.det hs hs']
    exact rest

/-- Step-indexed head reduction to a `Whnf`, for clean well-founded divergence proofs. -/
inductive StepsN : Nat → Term → Term → Prop
  | refl (t : Term) : StepsN 0 t t
  | step {n : Nat} {t u v : Term} : Step t u → StepsN n u v → StepsN (n + 1) t v

theorem stepsN_of_steps {t u : Term} (h : Steps t u) : ∃ n, StepsN n t u := by
  induction h with
  | refl t => exact ⟨0, .refl t⟩
  | step s _ ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, .step s hn⟩

theorem stepsN_det_step {n : Nat} {t u w : Term} (hs : Step t u) (h : StepsN n t w) (hw : Whnf w) :
    ∃ m, m < n ∧ StepsN m u w := by
  cases h with
  | refl _ => exact (Whnf.no_step hw hs).elim
  | step hs' rest =>
    rw [Step.det hs hs']
    exact ⟨_, Nat.lt_succ_self _, rest⟩

theorem stepsN_det_steps {n : Nat} {t u w : Term} (hs : Steps t u) (h : StepsN n t w) (hw : Whnf w) :
    ∃ m, m ≤ n ∧ StepsN m u w := by
  induction hs generalizing n with
  | refl _ => exact ⟨n, Nat.le_refl _, h⟩
  | step s _ ih =>
    rcases stepsN_det_step s h hw with ⟨m, hm, hmw⟩
    rcases ih hmw with ⟨k, hk, hkw⟩
    exact ⟨k, Nat.le_trans hk (Nat.le_of_lt hm), hkw⟩

/-- **Head-Divergence of `M ⬝ u` (`Steps u M_term`)**:
For any `u` head-reducing to `M_term` and any spine `L`, `appsL (M_term ⬝ u) L` has no `Whnf`. -/
theorem div_M_of_steps_M_aux :
    ∀ n (u : Term) (L : List Term) (w : Term),
      Steps u M_term → Whnf w → ¬ StepsN n (appsL (M_term ⬝ u) L) w := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u L w hu hw hrun
    have h1 : Step (appsL (M_term ⬝ u) L) (appsL (I ⬝ u ⬝ (I ⬝ u)) L) :=
      appsL_step (.S I I u) L
    have h2 : Step (appsL (I ⬝ u ⬝ (I ⬝ u)) L) (appsL (u ⬝ (I ⬝ u)) L) :=
      appsL_step (.left (I ⬝ u) (.I u)) L
    have h3 : Steps (appsL (u ⬝ (I ⬝ u)) L) (appsL (M_term ⬝ (I ⬝ u)) L) :=
      appsL_steps (Steps.left (I ⬝ u) hu) L
    rcases stepsN_det_step h1 hrun hw with ⟨m1, hm1, hr1⟩
    rcases stepsN_det_step h2 hr1 hw with ⟨m2, hm2, hr2⟩
    rcases stepsN_det_steps h3 hr2 hw with ⟨m3, hm3, hr3⟩
    have hlt : m3 < n := by omega
    exact ih m3 hlt (I ⬝ u) L w (.step (.I u) hu) hw hr3

theorem div_M_of_steps_M (u : Term) (hu : Steps u M_term) (L : List Term) :
    ¬ ∃ w, Eval (appsL (M_term ⬝ u) L) w := by
  rintro ⟨w, hst, hw⟩
  rcases stepsN_of_steps hst with ⟨n, hn⟩
  exact div_M_of_steps_M_aux n u L w hu hw hn

/-- `Ω := M_term ⬝ M_term` has no `Whnf` under head reduction. -/
theorem omega_no_whnf : ¬ ∃ w, Eval omega_term w :=
  div_M_of_steps_M M_term (.refl M_term) []

/-- `iterSI k = S^k I`: `iterSI 0 = I`, `iterSI (k + 1) = S ⬝ iterSI k`. -/
def iterSI : Nat → Term
  | 0 => I
  | k + 1 => S ⬝ iterSI k

theorem pureSI_iterSI : ∀ k, PureSI (iterSI k)
  | 0 => trivial
  | k + 1 => ⟨trivial, pureSI_iterSI k⟩

/-- Applicative Fibonacci recurrence: `fib a b 0 = a`, `fib a b 1 = b`,
`fib a b (n + 2) = fib a b n ⬝ fib a b (n + 1)`. -/
def fib (a b : Term) : Nat → Term
  | 0 => a
  | 1 => b
  | n + 2 => fib a b n ⬝ fib a b (n + 1)

theorem fib_shift (a b : Term) : ∀ n, fib b (a ⬝ b) n = fib a b (n + 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp only [fib, fib_shift a b n, fib_shift a b (n + 1)]

/-- **Core `{S, I}` Tower Theorem**: `S^k I ⬝ a ⬝ b` head-reduces to `fib a b (k + 2)`. -/
theorem iterSI_steps_fib : ∀ k (a b : Term), Steps (iterSI k ⬝ a ⬝ b) (fib a b (k + 2))
  | 0, a, b => .step (.left b (.I a)) (.refl _)
  | k + 1, a, b => by
    have h1 : Step (S ⬝ iterSI k ⬝ a ⬝ b) (iterSI k ⬝ b ⬝ (a ⬝ b)) := .S (iterSI k) a b
    have h2 : Steps (iterSI k ⬝ b ⬝ (a ⬝ b)) (fib b (a ⬝ b) (k + 2)) :=
      iterSI_steps_fib k b (a ⬝ b)
    rw [fib_shift] at h2
    exact .step h1 h2

theorem pureS_fib {a b : Term} (ha : PureS a) (hb : PureS b) : ∀ n, PureS (fib a b n)
  | 0 => ha
  | 1 => hb
  | n + 2 => .app (pureS_fib ha hb n) (pureS_fib ha hb (n + 1))

theorem wstep_of_step {t u : Term} (h : Step t u) : WStep t u := by
  induction h with
  | S f g x => exact .S f g x
  | K x y => exact .K x y
  | I x => exact .I x
  | left x _ ih => exact .left x ih

theorem wsteps_of_steps {t u : Term} (h : Steps t u) : WSteps t u := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (wstep_of_step s) ih

theorem pureS_wstep {t u : Term} (ht : PureS t) (h : WStep t u) : PureS u := by
  induction h with
  | S _ _ _ =>
    cases ht with
    | app h1 hc =>
      cases h1 with
      | app h2 hb =>
        cases h2 with
        | app _ ha => exact .app (.app ha hc) (.app hb hc)
  | K _ _ => cases ht with | app h1 _ => cases h1 with | app h2 _ => cases h2
  | I _ => cases ht with | app h1 _ => cases h1
  | left _ _ ih => cases ht with | app hf ha => exact .app (ih hf) ha
  | right _ _ ih => cases ht with | app hf ha => exact .app hf (ih ha)

theorem pureS_wsteps {t u : Term} (ht : PureS t) (h : WSteps t u) : PureS u := by
  induction h with
  | refl _ => exact ht
  | step s _ ih => exact ih (pureS_wstep ht s)

/-- Any term weakly reducing to a `PureS` term with `fold = 36` has no `Whnf`. -/
theorem no_eval_of_wsteps_bot {t u : Term} (hw : WSteps t u) (hu : PureS u) (hbot : fold u = 36) :
    ¬ ∃ w, Eval t w := by
  rintro ⟨w, hst, hwhnf⟩
  have htw : WSteps t w := wsteps_of_steps hst
  rcases church_rosser htw hw with ⟨z, hwz, huz⟩
  have hzPure : PureS z := pureS_wsteps hu huz
  have hzBot : fold z = 36 := (HnfS.fold_wsteps huz hu).2.trans hbot
  have hwhnf_wsteps : ∀ {a b : Term}, Whnf a → WSteps a b → Whnf b := by
    intro a b ha hab
    induction hab with
    | refl _ => exact ha
    | step s _ ih =>
      apply ih
      cases ha with
      | S => cases s
      | K => cases s
      | I => cases s
      | S1 _ => cases s with | left _ s' => cases s' | right _ _ => exact .S1 _
      | K1 _ => cases s with | left _ s' => cases s' | right _ _ => exact .K1 _
      | S2 _ _ =>
        cases s with
        | left _ s' =>
          cases s' with
          | left _ s'' => cases s''
          | right _ _ => exact .S2 _ _
        | right _ _ => exact .S2 _ _
  have hzWhnf : Whnf z := hwhnf_wsteps hwhnf hwz
  have hzHnf : IsHnf z := by
    cases hzWhnf with
    | S => exact .inl rfl
    | S1 x => exact .inr (.inl ⟨x, rfl⟩)
    | S2 x y => exact .inr (.inr ⟨x, y, rfl⟩)
    | K => cases hzPure
    | K1 _ => cases hzPure with | app h1 _ => cases h1
    | I => cases hzPure
  exact HnfS.fold_hnf hzPure hzHnf hzBot

/-- Computable 1-step head reducer (for verifying concrete finite `Eval` witnesses). -/
def stepH? : Term → Option Term
  | .S => none
  | .K => none
  | .I => none
  | .app .I x => some x
  | .app (.app .K x) _ => some x
  | .app (.app (.app .S f) g) x => some (f ⬝ x ⬝ (g ⬝ x))
  | .app f x => match stepH? f with | some f' => some (f' ⬝ x) | none => none

theorem stepH?_sound : ∀ {t u : Term}, stepH? t = some u → Step t u
  | .S, _, h => by cases h
  | .K, _, h => by cases h
  | .I, _, h => by cases h
  | .app .I x, u, h => by simp [stepH?] at h; subst h; exact .I x
  | .app .S x, u, h => by simp [stepH?] at h
  | .app .K x, u, h => by simp [stepH?] at h
  | .app (.app .K x) y, u, h => by simp [stepH?] at h; subst h; exact .K x y
  | .app (.app .S x) y, u, h => by simp [stepH?] at h
  | .app (.app .I x) y, u, h => by simp [stepH?] at h; subst h; exact .left y (.I x)
  | .app (.app (.app .S f) g) x, u, h => by simp [stepH?] at h; subst h; exact .S f g x
  | .app (.app (.app .K f) g) x, u, h => by simp [stepH?] at h; subst h; exact .left x (.K f g)
  | .app (.app (.app .I f) g) x, u, h => by simp [stepH?] at h; subst h; exact .left x (.left g (.I f))
  | .app (.app (.app (.app a b) c) d) x, u, h => by
    simp only [stepH?] at h
    cases hs : stepH? (a ⬝ b ⬝ c ⬝ d) with
    | none => rw [hs] at h; cases h
    | some f' =>
      rw [hs] at h; injection h with hu; subst hu
      exact .left x (stepH?_sound hs)

def isWhnfB : Term → Bool
  | .S | .K | .I | .app .S _ | .app .K _ | .app (.app .S _) _ => true
  | _ => false

theorem whnf_of_isWhnfB : ∀ {t : Term}, isWhnfB t = true → Whnf t
  | .S, _ => .S
  | .K, _ => .K
  | .I, _ => .I
  | .app .S _, _ => .S1 _
  | .app .K _, _ => .K1 _
  | .app (.app .S _) _, _ => .S2 _ _
  | .app .I _, h => by cases h
  | .app (.app .K _) _, h => by cases h
  | .app (.app .I _) _, h => by cases h
  | .app (.app (.app _ _) _) _, h => by cases h

def runWhnfB : Nat → Term → Bool
  | 0, t => isWhnfB t
  | n + 1, t =>
    match stepH? t with
    | none => isWhnfB t
    | some u => runWhnfB n u

theorem eval_of_runWhnfB : ∀ n {t : Term}, runWhnfB n t = true → ∃ w, Eval t w
  | 0, t, h => ⟨t, .refl t, whnf_of_isWhnfB h⟩
  | n + 1, t, h => by
    simp only [runWhnfB] at h
    cases hs : stepH? t with
    | none =>
      rw [hs] at h
      exact ⟨t, .refl t, whnf_of_isWhnfB h⟩
    | some u =>
      rw [hs] at h
      rcases eval_of_runWhnfB n h with ⟨w, hst, hw⟩
      exact ⟨w, .step (stepH?_sound hs) hst, hw⟩

-- Context 1: `(I, M_term)` separates `k = 0` from `k = 1`
theorem iterSI_0_I_M_eval : ∃ w, Eval (iterSI 0 ⬝ I ⬝ M_term) w :=
  eval_of_runWhnfB 5 (by decide)

theorem iterSI_1_I_M_no_whnf : ¬ ∃ w, Eval (iterSI 1 ⬝ I ⬝ M_term) w := by
  intro ⟨w, hst, hw⟩
  have h1 : Step (iterSI 1 ⬝ I ⬝ M_term) (I ⬝ M_term ⬝ (I ⬝ M_term)) := .S I I M_term
  have h2 : Step (I ⬝ M_term ⬝ (I ⬝ M_term)) (M_term ⬝ (I ⬝ M_term)) := .left (I ⬝ M_term) (.I M_term)
  have hst1 := steps_of_step_eval h1 hst hw
  have hst2 := steps_of_step_eval h2 hst1 hw
  exact div_M_of_steps_M (I ⬝ M_term) (.step (.I M_term) (.refl M_term)) [] ⟨w, hst2, hw⟩

-- Context 2: `(S, S ⬝ S)` separates `k = 4` (WHNF) from `k = 5` (fold = 36)
theorem iterSI_4_S_SS_eval : ∃ w, Eval (iterSI 4 ⬝ S ⬝ (S ⬝ S)) w :=
  eval_of_runWhnfB 10 (by decide)

theorem iterSI_5_S_SS_no_whnf : ¬ ∃ w, Eval (iterSI 5 ⬝ S ⬝ (S ⬝ S)) w :=
  no_eval_of_wsteps_bot
    (wsteps_of_steps (iterSI_steps_fib 5 S (S ⬝ S)))
    (pureS_fib .S (.app .S .S) 7)
    (by decide)

-- Context 3: `(S, S)` separates `k = 5` (WHNF) from `k = 6` (fold = 36)
theorem iterSI_5_S_S_eval : ∃ w, Eval (iterSI 5 ⬝ S ⬝ S) w :=
  eval_of_runWhnfB 12 (by decide)

theorem iterSI_6_S_S_no_whnf : ¬ ∃ w, Eval (iterSI 6 ⬝ S ⬝ S) w :=
  no_eval_of_wsteps_bot
    (wsteps_of_steps (iterSI_steps_fib 6 S S))
    (pureS_fib .S .S 8)
    (by decide)

-- Context 4: `(I, S)` separates `k = 6` (WHNF) from `k = 7` (weakly reduces to `fib S S 8`)
theorem fib_wsteps_congr {a a' b b' : Term} (ha : WSteps a a') (hb : WSteps b b') :
    ∀ n, WSteps (fib a b n) (fib a' b' n)
  | 0 => ha
  | 1 => hb
  | n + 2 =>
    (WSteps.left _ (fib_wsteps_congr ha hb n)).trans
      (WSteps.right _ (fib_wsteps_congr ha hb (n + 1)))

theorem iterSI_6_I_S_eval : ∃ w, Eval (iterSI 6 ⬝ I ⬝ S) w :=
  eval_of_runWhnfB 15 (by decide)

theorem iterSI_7_I_S_no_whnf : ¬ ∃ w, Eval (iterSI 7 ⬝ I ⬝ S) w := by
  have h1 : WSteps (iterSI 7 ⬝ I ⬝ S) (fib I S 9) :=
    wsteps_of_steps (iterSI_steps_fib 7 I S)
  have h2 : fib I S 9 = fib S (I ⬝ S) 8 := (fib_shift I S 8).symm
  have h3 : WSteps (fib S (I ⬝ S) 8) (fib S S 8) :=
    fib_wsteps_congr (.refl S) (.step (.I S) (.refl S)) 8
  rw [h2] at h1
  exact no_eval_of_wsteps_bot (h1.trans h3) (pureS_fib .S .S 8) (by decide)

/-- **Breaking Pure `S`'s `C_4` Tower Collapse in `{S, I}`**:
Unlike pure `S` (where `S^k S` collapses at `k = 4`), in `{S, I}` the tower `S^k I` has
explicit HNF-separating contexts between adjacent levels `0 ≠ 1`, `4 ≠ 5`, `5 ≠ 6`, and `6 ≠ 7`. -/
theorem si_breaks_C4_tower_collapse :
    ((∃ w, Eval (iterSI 0 ⬝ I ⬝ M_term) w) ∧ ¬ ∃ w, Eval (iterSI 1 ⬝ I ⬝ M_term) w) ∧
    ((∃ w, Eval (iterSI 4 ⬝ S ⬝ (S ⬝ S)) w) ∧ ¬ ∃ w, Eval (iterSI 5 ⬝ S ⬝ (S ⬝ S)) w) ∧
    ((∃ w, Eval (iterSI 5 ⬝ S ⬝ S) w) ∧ ¬ ∃ w, Eval (iterSI 6 ⬝ S ⬝ S) w) ∧
    ((∃ w, Eval (iterSI 6 ⬝ I ⬝ S) w) ∧ ¬ ∃ w, Eval (iterSI 7 ⬝ I ⬝ S) w) :=
  ⟨⟨iterSI_0_I_M_eval, iterSI_1_I_M_no_whnf⟩,
   ⟨iterSI_4_S_SS_eval, iterSI_5_S_SS_no_whnf⟩,
   ⟨iterSI_5_S_S_eval, iterSI_6_S_S_no_whnf⟩,
   ⟨iterSI_6_I_S_eval, iterSI_7_I_S_no_whnf⟩⟩

end Part1SI

/-! ## Part 2: Expressiveness & Exact Boundary of `{S, B, I}` / `{S, B, W, I}` -/

section Part2SBI

def succ_sbi : BTerm := cS ⋄ cB
def add_sbi : BTerm := cB ⋄ cS ⋄ (cB ⋄ cB)
def mul_sbi : BTerm := cB
def A_sbi : BTerm := cB ⋄ (cS ⋄ cI) ⋄ (cS ⋄ cI ⋄ cI)
def Theta_sbi : BTerm := A_sbi ⋄ A_sbi

theorem succ_sbi_inBasis : InBasis basisSBI succ_sbi := ⟨rfl, rfl⟩
theorem add_sbi_inBasis : InBasis basisSBI add_sbi := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
theorem mul_sbi_inBasis : InBasis basisSBI mul_sbi := rfl
theorem Theta_sbi_inBasis : InBasis basisSBI Theta_sbi :=
  let hA : InBasis basisSBI A_sbi := ⟨⟨rfl, ⟨rfl, rfl⟩⟩, ⟨⟨rfl, rfl⟩, rfl⟩⟩
  ⟨hA, hA⟩

theorem iterApp_add (m n : Nat) (f x : BTerm) :
    iterApp m f (iterApp n f x) = iterApp (m + n) f x := by
  induction m with
  | zero => simp [iterApp]
  | succ k ih =>
    simp only [iterApp, ih]
    have : k + 1 + n = k + n + 1 := by omega
    rw [this]; rfl

theorem succ_sbi_spec (n : Nat) (f x : BTerm) :
    BSteps basisSBI (succ_sbi ⋄ churchSBI n ⋄ f ⋄ x) (iterApp (n + 2) f x) :=
  churchSBI_spec (n + 1) f x

theorem add_sbi_spec (m n : Nat) (f x : BTerm) :
    BSteps basisSBI (add_sbi ⋄ churchSBI m ⋄ churchSBI n ⋄ f ⋄ x) (iterApp (m + n + 2) f x) := by
  have h1 : BSteps basisSBI (add_sbi ⋄ churchSBI m ⋄ churchSBI n ⋄ f ⋄ x)
      ((cB ⋄ (churchSBI m ⋄ f) ⋄ (churchSBI n ⋄ f)) ⋄ x) :=
    BSteps.appL x
      ((BSteps.appL f (BSteps.appL (churchSBI n) (BSteps.single (.B cS (cB ⋄ cB) (churchSBI m) rfl)))).trans
        ((BSteps.single (.S (cB ⋄ cB ⋄ churchSBI m) (churchSBI n) f rfl)).trans
          (BSteps.appL (churchSBI n ⋄ f) (BSteps.single (.B cB (churchSBI m) f rfl)))))
  have h2 : BSteps basisSBI ((cB ⋄ (churchSBI m ⋄ f) ⋄ (churchSBI n ⋄ f)) ⋄ x)
      (churchSBI m ⋄ f ⋄ (churchSBI n ⋄ f ⋄ x)) :=
    .step (.B (churchSBI m ⋄ f) (churchSBI n ⋄ f) x rfl) (.refl _)
  have h3 : BSteps basisSBI (churchSBI m ⋄ f ⋄ (churchSBI n ⋄ f ⋄ x))
      (iterApp (m + 1) f (churchSBI n ⋄ f ⋄ x)) :=
    churchSBI_spec m f (churchSBI n ⋄ f ⋄ x)
  have h4 : ∀ k (u v : BTerm), BSteps basisSBI u v →
      BSteps basisSBI (iterApp k f u) (iterApp k f v) := by
    intro k u v huv
    induction k with
    | zero => exact huv
    | succ j ih => exact BSteps.appR f ih
  have h5 : BSteps basisSBI (iterApp (m + 1) f (churchSBI n ⋄ f ⋄ x))
      (iterApp (m + 1) f (iterApp (n + 1) f x)) :=
    h4 (m + 1) _ _ (churchSBI_spec n f x)
  rw [iterApp_add] at h5
  have hadd : m + 1 + (n + 1) = m + n + 2 := by omega
  rw [hadd] at h5
  exact h1.trans (h2.trans (h3.trans h5))

theorem iterApp_churchSBI (m n : Nat) (f x : BTerm) :
    BSteps basisSBI (iterApp m (churchSBI n ⋄ f) x) (iterApp (m * (n + 1)) f x) := by
  induction m with
  | zero => simp [iterApp]; exact .refl x
  | succ k ih =>
    simp only [iterApp]
    have h1 : BSteps basisSBI (churchSBI n ⋄ f ⋄ iterApp k (churchSBI n ⋄ f) x)
        (iterApp (n + 1) f (iterApp k (churchSBI n ⋄ f) x)) :=
      churchSBI_spec n f _
    have h2 : ∀ j (u v : BTerm), BSteps basisSBI u v →
        BSteps basisSBI (iterApp j f u) (iterApp j f v) := by
      intro j u v huv
      induction j with
      | zero => exact huv
      | succ r ihr => exact BSteps.appR f ihr
    have h3 := h1.trans (h2 (n + 1) _ _ ih)
    rw [iterApp_add] at h3
    have hmul : n + 1 + k * (n + 1) = (k + 1) * (n + 1) := by
      rw [Nat.succ_mul]; omega
    rw [hmul] at h3
    exact h3

theorem mul_sbi_spec (m n : Nat) (f x : BTerm) :
    BSteps basisSBI (mul_sbi ⋄ churchSBI m ⋄ churchSBI n ⋄ f ⋄ x)
      (iterApp ((m + 1) * (n + 1)) f x) :=
  (BSteps.single (.appL x (.B (churchSBI m) (churchSBI n) f rfl))).trans
    ((churchSBI_spec m (churchSBI n ⋄ f) x).trans (iterApp_churchSBI (m + 1) n f x))

/-- **Turing's Fixed-Point Combinator `Θ` inside `{S, B, I}` (NO `C`, NO `W`)**:
`Theta_sbi ⋄ f →* f ⋄ (Theta_sbi ⋄ f)` in 6 forward `BStep basisSBI` steps. -/
theorem Theta_sbi_spec (f : BTerm) :
    BSteps basisSBI (Theta_sbi ⋄ f) (f ⋄ (Theta_sbi ⋄ f)) :=
  .step (.appL f (.B (cS ⋄ cI) (cS ⋄ cI ⋄ cI) A_sbi rfl))
    (.step (.S cI (cS ⋄ cI ⋄ cI ⋄ A_sbi) f rfl)
      (.step (.appL ((cS ⋄ cI ⋄ cI ⋄ A_sbi) ⋄ f) (.I f rfl))
        (.step (.appR f (.appL f (.S cI cI A_sbi rfl)))
          (.step (.appR f (.appL f (.appL (cI ⋄ A_sbi) (.I A_sbi rfl))))
            (.step (.appR f (.appL f (.appR A_sbi (.I A_sbi rfl)))) (.refl _))))))

/-- Even `{S, B, W, I}` cannot define Church / `λI`-pairing (`F ⋄ x ⋄ y ⋄ z = z ⋄ x ⋄ y`). -/
theorem no_pair_in_SBWI (F : BTerm) :
    ¬ BConv basisSBWI (F ⋄ vx ⋄ vy ⋄ vz) (vz ⋄ vx ⋄ vy) := by
  intro h
  have heq := evalM2_bconv rfl rfl rfl (fun n => match n with | 2 => 1 | _ => 0) h
  simp [evalM2] at heq

/-! ### Syntactic Proof that `{S, B, I}` Cannot Define `W` (`F ⋄ x ⋄ y →* (x ⋄ y) ⋄ y`) -/

/-- `NoClosedRightOfX t`: in every subterm `f ⋄ g` of `t`, if `x` (`var 0`) occurs in `f`,
then `x` or `y` (`var 1`) occurs in `g`. -/
def NoClosedRightOfX : BTerm → Prop
  | .comb _ => True
  | .var _ => True
  | .app f g =>
    NoClosedRightOfX f ∧ NoClosedRightOfX g ∧
      (1 ≤ varCount 0 f → 1 ≤ varCount 0 g ∨ 1 ≤ varCount 1 g)

theorem noClosedRightOfX_of_var0_zero : ∀ {t : BTerm}, varCount 0 t = 0 → NoClosedRightOfX t
  | .comb _, _ => trivial
  | .var _, _ => trivial
  | .app _ _, h => by
    simp only [varCount] at h
    exact ⟨noClosedRightOfX_of_var0_zero (by omega), noClosedRightOfX_of_var0_zero (by omega),
      fun h0 => by omega⟩

theorem noClosedRightOfX_bstep {t u : BTerm} (ht : NoClosedRightOfX t) (h : BStep basisSBI t u) :
    NoClosedRightOfX u := by
  induction h with
  | S a b c _ =>
    obtain ⟨⟨⟨_, ha, _⟩, hb, hab⟩, hc, habc⟩ := ht
    have hca : 1 ≤ varCount 0 a → 1 ≤ varCount 0 c ∨ 1 ≤ varCount 1 c := fun h0 =>
      habc (by simp only [varCount]; omega)
    have hcb : 1 ≤ varCount 0 b → 1 ≤ varCount 0 c ∨ 1 ≤ varCount 1 c := fun h0 =>
      habc (by simp only [varCount]; omega)
    have hba : 1 ≤ varCount 0 a → 1 ≤ varCount 0 b ∨ 1 ≤ varCount 1 b := fun h0 =>
      hab (by simp only [varCount]; omega)
    refine ⟨⟨ha, hc, hca⟩, ⟨hb, hc, hcb⟩, fun hac => ?_⟩
    simp only [varCount] at hac ⊢
    rcases Nat.eq_zero_or_pos (varCount 0 c) with h0c | h0c
    · have h0a : 1 ≤ varCount 0 a := by omega
      rcases hba h0a with h0b | h1b
      · exact .inl (by omega)
      · exact .inr (by omega)
    · exact .inl (by omega)
  | B a b c _ =>
    obtain ⟨⟨⟨_, ha, _⟩, hb, hab⟩, hc, habc⟩ := ht
    have hcb : 1 ≤ varCount 0 b → 1 ≤ varCount 0 c ∨ 1 ≤ varCount 1 c := fun h0 =>
      habc (by simp only [varCount]; omega)
    have hba : 1 ≤ varCount 0 a → 1 ≤ varCount 0 b ∨ 1 ≤ varCount 1 b := fun h0 =>
      hab (by simp only [varCount]; omega)
    refine ⟨ha, ⟨hb, hc, hcb⟩, fun h0a => ?_⟩
    simp only [varCount]
    rcases hba h0a with h0b | h1b
    · exact .inl (by omega)
    · exact .inr (by omega)
  | C _ _ _ hc => cases hc
  | W _ _ hw => cases hw
  | T _ _ hT => cases hT
  | I _ _ => exact ht.2.1
  | J _ _ _ _ hj => cases hj
  | @appL f f' _ s ih =>
    exact ⟨ih ht.1, ht.2.1, fun h0 => by
      have hz : ∀ {p q : BTerm}, BStep basisSBI p q → varCount 0 p = 0 → varCount 0 q = 0 := by
        intro p q hs
        induction hs with
        | S _ _ _ _ => intro h; simp only [varCount] at h ⊢; omega
        | B _ _ _ _ => intro h; simp only [varCount] at h ⊢; omega
        | C _ _ _ hc => cases hc
        | W _ _ hw => cases hw
        | T _ _ hT => cases hT
        | I _ _ => intro h; simp only [varCount] at h ⊢; omega
        | J _ _ _ _ hj => cases hj
        | appL _ _ ih' => intro h; simp only [varCount] at h ⊢; have := ih' (by omega); omega
        | appR _ _ ih' => intro h; simp only [varCount] at h ⊢; have := ih' (by omega); omega
      apply ht.2.2
      rcases Nat.eq_zero_or_pos (varCount 0 f) with h0f | h0f
      · have := hz s h0f; omega
      · omega⟩
  | appR _ s ih =>
    refine ⟨ht.1, ih ht.2.1, fun h0 => ?_⟩
    rcases ht.2.2 h0 with h0g | h1g
    · exact .inl (Nat.le_trans h0g (varCount_mono_step 0 s))
    · exact .inr (Nat.le_trans h1g (varCount_mono_step 1 s))

/-- `YBeforeX t`: some subterm `f ⋄ g` of `t` has `y` in `f` and `x` in `g`. -/
def YBeforeX : BTerm → Prop
  | .comb _ => False
  | .var _ => False
  | .app f g => YBeforeX f ∨ YBeforeX g ∨ (1 ≤ varCount 1 f ∧ 1 ≤ varCount 0 g)

/-- `DoubleYFreeOfX t`: some subterm `u` of `t` has `varCount 0 u = 0` and `2 ≤ varCount 1 u`. -/
def DoubleYFreeOfX : BTerm → Prop
  | .comb _ => False
  | .var _ => False
  | .app f g =>
    (varCount 0 (f ⋄ g) = 0 ∧ 2 ≤ varCount 1 (f ⋄ g)) ∨ DoubleYFreeOfX f ∨ DoubleYFreeOfX g

theorem yBeforeX_bstep {t u : BTerm} (ht : YBeforeX t) (h : BStep basisSBI t u) :
    2 ≤ varCount 0 u ∨ YBeforeX u := by
  induction h with
  | S a b c _ =>
    rcases Nat.eq_zero_or_pos (varCount 0 c) with h0c | h0c
    · rcases ht with h1 | h2 | ⟨h1ab, h0c'⟩
      · rcases h1 with h1a | h1b | ⟨h1a', h0b⟩
        · rcases h1a with hS | ha | ⟨h1S, _⟩
          · exact hS.elim
          · exact .inr (.inl (.inl ha))
          · exact absurd h1S (by decide)
        · exact .inr (.inr (.inl (.inl h1b)))
        · exact .inr (.inr (.inr ⟨by simp only [varCount] at h1a' ⊢; omega, by simp only [varCount]; omega⟩))
      · exact .inr (.inl (.inr (.inl h2)))
      · exfalso; omega
    · exact .inl (by simp only [varCount]; omega)
  | B a b c _ =>
    rcases ht with h1 | h2 | ⟨h1ab, h0c⟩
    · rcases h1 with h1a | h1b | ⟨h1a', h0b⟩
      · rcases h1a with hB | ha | ⟨h1B, _⟩
        · exact hB.elim
        · exact .inr (.inl ha)
        · exact absurd h1B (by decide)
      · exact .inr (.inr (.inl (.inl h1b)))
      · exact .inr (.inr (.inr ⟨by simp only [varCount] at h1a' ⊢; omega, by simp only [varCount]; omega⟩))
    · exact .inr (.inr (.inl (.inr (.inl h2))))
    · simp only [varCount] at h1ab
      rcases Nat.eq_zero_or_pos (varCount 1 a) with h1a | h1a
      · exact .inr (.inr (.inl (.inr (.inr ⟨by omega, h0c⟩))))
      · exact .inr (.inr (.inr ⟨h1a, by simp only [varCount]; omega⟩))
  | C _ _ _ hc => cases hc
  | W _ _ hw => cases hw
  | T _ _ hT => cases hT
  | I _ _ =>
    rcases ht with hI | hx | ⟨h1I, _⟩
    · exact hI.elim
    · exact .inr hx
    · exact absurd h1I (by decide)
  | J _ _ _ _ hj => cases hj
  | appL g s ih =>
    rcases ht with hf | hg | ⟨h1f, h0g⟩
    · rcases ih hf with h2 | hy
      · exact .inl (by simp only [varCount]; omega)
      · exact .inr (.inl hy)
    · exact .inr (.inr (.inl hg))
    · exact .inr (.inr (.inr ⟨Nat.le_trans h1f (varCount_mono_step 1 s), h0g⟩))
  | appR f s ih =>
    rcases ht with hf | hg | ⟨h1f, h0g⟩
    · exact .inr (.inl hf)
    · rcases ih hg with h2 | hy
      · exact .inl (by simp only [varCount]; omega)
      · exact .inr (.inr (.inl hy))
    · exact .inr (.inr (.inr ⟨h1f, Nat.le_trans h0g (varCount_mono_step 0 s)⟩))

theorem doubleYFreeOfX_bstep {t u : BTerm} (ht : DoubleYFreeOfX t) (h : BStep basisSBI t u) :
    2 ≤ varCount 0 u ∨ YBeforeX u ∨ DoubleYFreeOfX u := by
  have hz0 : ∀ {p q : BTerm}, BStep basisSBI p q → varCount 0 p = 0 → varCount 0 q = 0 := by
    intro p q hs
    induction hs with
    | S _ _ _ _ => intro h; simp only [varCount] at h ⊢; omega
    | B _ _ _ _ => intro h; simp only [varCount] at h ⊢; omega
    | C _ _ _ hc => cases hc
    | W _ _ hw => cases hw
    | T _ _ ht => cases ht
    | I _ _ => intro h; simp only [varCount] at h ⊢; omega
    | J _ _ _ _ hj => cases hj
    | appL _ _ ih => intro h; simp only [varCount] at h ⊢; have := ih (by omega); omega
    | appR _ _ ih => intro h; simp only [varCount] at h ⊢; have := ih (by omega); omega
  induction h with
  | S a b c _ =>
    rcases Nat.eq_zero_or_pos (varCount 0 c) with h0c | h0c
    · rcases ht with ⟨h0, h1⟩ | hL | hR
      · exact .inr (.inr (.inl ⟨by simp only [varCount] at h0 ⊢; omega, by simp only [varCount] at h1 ⊢; omega⟩))
      · rcases hL with ⟨h0ab, h1ab⟩ | hSa | hb
        · exact .inr (.inr (.inl ⟨by simp only [varCount] at h0ab ⊢; omega, by simp only [varCount] at h1ab ⊢; omega⟩))
        · rcases hSa with ⟨h0a, h1a⟩ | hS | ha
          · exact .inr (.inr (.inr (.inl (.inl ⟨by simp only [varCount] at h0a ⊢; omega, by simp only [varCount] at h1a ⊢; omega⟩))))
          · exact hS.elim
          · exact .inr (.inr (.inr (.inl (.inr (.inl ha)))))
        · exact .inr (.inr (.inr (.inr (.inr (.inl hb)))))
      · exact .inr (.inr (.inr (.inl (.inr (.inr hR)))))
    · exact .inl (by simp only [varCount]; omega)
  | B a b c _ =>
    rcases ht with ⟨h0, h1⟩ | hL | hR
    · exact .inr (.inr (.inl ⟨by simp only [varCount] at h0 ⊢; omega, by simp only [varCount] at h1 ⊢; omega⟩))
    · rcases hL with ⟨h0ab, h1ab⟩ | hBa | hb
      · rcases Nat.eq_zero_or_pos (varCount 0 c) with h0c | h0c
        · exact .inr (.inr (.inl ⟨by simp only [varCount] at h0ab ⊢; omega, by simp only [varCount] at h1ab ⊢; omega⟩))
        · simp only [varCount] at h1ab
          rcases Nat.eq_zero_or_pos (varCount 1 a) with h1a | h1a
          · exact .inr (.inl (.inr (.inl (.inr (.inr ⟨by omega, h0c⟩)))))
          · exact .inr (.inl (.inr (.inr ⟨h1a, by simp only [varCount]; omega⟩)))
      · rcases hBa with ⟨h0a, h1a⟩ | hB | ha
        · rcases Nat.eq_zero_or_pos (varCount 0 (b ⋄ c)) with h0bc | h0bc
          · exact .inr (.inr (.inl ⟨by simp only [varCount] at h0a h0bc ⊢; omega, by simp only [varCount] at h1a ⊢; omega⟩))
          · exact .inr (.inl (.inr (.inr ⟨by simp only [varCount] at h1a ⊢; omega, h0bc⟩)))
        · exact hB.elim
        · exact .inr (.inr (.inr (.inl ha)))
      · exact .inr (.inr (.inr (.inr (.inr (.inl hb)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr hR)))))
  | C _ _ _ hc => cases hc
  | W _ _ hw => cases hw
  | T _ _ hT => cases hT
  | I x _ =>
    rcases ht with ⟨h0, h1⟩ | hI | hx
    · cases x with
      | comb _ => simp [varCount] at h1
      | var n => simp only [varCount] at h1; cases hb : Nat.beq n 1 <;> rw [hb] at h1 <;> simp at h1
      | app _ _ => exact .inr (.inr (.inl ⟨by simp only [varCount] at h0 ⊢; omega, by simp only [varCount] at h1 ⊢; omega⟩))
    · exact hI.elim
    · exact .inr (.inr hx)
  | J _ _ _ _ hj => cases hj
  | appL g s ih =>
    rcases ht with ⟨h0, h1⟩ | hf | hg
    · exact .inr (.inr (.inl ⟨by simp only [varCount] at h0 ⊢; have := hz0 s (by omega); omega,
        by have := varCount_mono_step 1 s; simp only [varCount] at h1 ⊢; omega⟩))
    · rcases ih hf with h2 | hy | hd
      · exact .inl (by simp only [varCount]; omega)
      · exact .inr (.inl (.inl hy))
      · exact .inr (.inr (.inr (.inl hd)))
    · exact .inr (.inr (.inr (.inr hg)))
  | appR f s ih =>
    rcases ht with ⟨h0, h1⟩ | hf | hg
    · exact .inr (.inr (.inl ⟨by simp only [varCount] at h0 ⊢; have := hz0 s (by omega); omega,
        by have := varCount_mono_step 1 s; simp only [varCount] at h1 ⊢; omega⟩))
    · exact .inr (.inr (.inr (.inl hf)))
    · rcases ih hg with h2 | hy | hd
      · exact .inl (by simp only [varCount]; omega)
      · exact .inr (.inl (.inr (.inl hy)))
      · exact .inr (.inr (.inr (.inr hd)))

/-- Combined `{S, B, I}` invariant blocking `W` (`(x ⋄ y) ⋄ y`). -/
def NoW_SBI (t : BTerm) : Prop :=
  NoClosedRightOfX t ∧ (2 ≤ varCount 0 t ∨ YBeforeX t ∨ DoubleYFreeOfX t ∨ varCount 1 t ≤ 1)

theorem noW_SBI_step {t u : BTerm} (ht : NoW_SBI t) (h : BStep basisSBI t u) : NoW_SBI u := by
  refine ⟨noClosedRightOfX_bstep ht.1 h, ?_⟩
  rcases ht.2 with h2 | hy | hd | h1
  · exact .inl (Nat.le_trans h2 (varCount_mono_step 0 h))
  · rcases yBeforeX_bstep hy h with h2' | hy'
    · exact .inl h2'
    · exact .inr (.inl hy')
  · rcases doubleYFreeOfX_bstep hd h with h2' | hy' | hd'
    · exact .inl h2'
    · exact .inr (.inl hy')
    · exact .inr (.inr (.inl hd'))
  · -- `varCount 1 t ≤ 1`: induct on `h` to see where `varCount 1` can increase!
    have hnc := ht.1
    clear ht
    induction h with
    | S a b c _ =>
      rcases Nat.eq_zero_or_pos (varCount 1 c) with h1c | h1c
      · exact .inr (.inr (.inr (by simp only [varCount] at h1 ⊢; omega)))
      · have h1a : varCount 1 a = 0 := by simp only [varCount] at h1; omega
        have h1b : varCount 1 b = 0 := by simp only [varCount] at h1; omega
        rcases Nat.eq_zero_or_pos (varCount 0 c) with h0c | h0c
        · rcases Nat.eq_zero_or_pos (varCount 0 a) with h0a | h0a
          · rcases Nat.eq_zero_or_pos (varCount 0 b) with h0b | h0b
            · exact .inr (.inr (.inl (.inl ⟨by simp only [varCount]; omega, by simp only [varCount]; omega⟩)))
            · exact .inr (.inl (.inr (.inr ⟨by simp only [varCount]; omega, by simp only [varCount]; omega⟩)))
          · have h0b := hnc.1.2.2 (by simp only [varCount]; omega)
            rcases h0b with h0b | h1b'
            · exact .inl (by simp only [varCount]; omega)
            · exfalso; omega
        · exact .inl (by simp only [varCount]; omega)
    | B _ _ _ _ => exact .inr (.inr (.inr (by simp only [varCount] at h1 ⊢; omega)))
    | C _ _ _ hc => cases hc
    | W _ _ hw => cases hw
    | T _ _ ht => cases ht
    | I _ _ => exact .inr (.inr (.inr (by simp only [varCount] at h1 ⊢; omega)))
    | J _ _ _ _ hj => cases hj
    | @appL f f' g s ih =>
      rcases ih (by simp only [varCount] at h1; omega) hnc.1 with h2 | hy | hd | h1'
      · exact .inl (by simp only [varCount]; omega)
      · exact .inr (.inl (.inl hy))
      · exact .inr (.inr (.inl (.inr (.inl hd))))
      · have hz1 : ∀ {p q : BTerm}, BStep basisSBI p q → varCount 1 p = 0 → varCount 1 q = 0 := by
          intro p q hs
          induction hs with
          | S _ _ _ _ => intro h; simp only [varCount] at h ⊢; omega
          | B _ _ _ _ => intro h; simp only [varCount] at h ⊢; omega
          | C _ _ _ hc => cases hc
          | W _ _ hw => cases hw
          | T _ _ hT => cases hT
          | I _ _ => intro h; simp only [varCount] at h ⊢; omega
          | J _ _ _ _ hj => cases hj
          | appL _ _ ih' => intro h; simp only [varCount] at h ⊢; have := ih' (by omega); omega
          | appR _ _ ih' => intro h; simp only [varCount] at h ⊢; have := ih' (by omega); omega
        rcases Nat.eq_zero_or_pos (varCount 1 g) with h1g | h1g
        · exact .inr (.inr (.inr (by simp only [varCount]; omega)))
        · have h1f0 : varCount 1 f = 0 := by simp only [varCount] at h1; omega
          have h1f'0 := hz1 s h1f0
          exact .inr (.inr (.inr (by simp only [varCount] at h1 ⊢; omega)))
    | @appR f g g' s ih =>
      rcases ih (by simp only [varCount] at h1; omega) hnc.2.1 with h2 | hy | hd | h1'
      · exact .inl (by simp only [varCount]; omega)
      · exact .inr (.inl (.inr (.inl hy)))
      · exact .inr (.inr (.inl (.inr (.inr hd))))
      · have hz1 : ∀ {p q : BTerm}, BStep basisSBI p q → varCount 1 p = 0 → varCount 1 q = 0 := by
          intro p q hs
          induction hs with
          | S _ _ _ _ => intro h; simp only [varCount] at h ⊢; omega
          | B _ _ _ _ => intro h; simp only [varCount] at h ⊢; omega
          | C _ _ _ hc => cases hc
          | W _ _ hw => cases hw
          | T _ _ hT => cases hT
          | I _ _ => intro h; simp only [varCount] at h ⊢; omega
          | J _ _ _ _ hj => cases hj
          | appL _ _ ih' => intro h; simp only [varCount] at h ⊢; have := ih' (by omega); omega
          | appR _ _ ih' => intro h; simp only [varCount] at h ⊢; have := ih' (by omega); omega
        rcases Nat.eq_zero_or_pos (varCount 1 f) with h1f | h1f
        · exact .inr (.inr (.inr (by simp only [varCount]; omega)))
        · have h1g0 : varCount 1 g = 0 := by simp only [varCount] at h1; omega
          have h1g'0 := hz1 s h1g0
          exact .inr (.inr (.inr (by simp only [varCount] at h1 ⊢; omega)))

theorem noW_SBI_bsteps {t u : BTerm} (ht : NoW_SBI t) (h : BSteps basisSBI t u) : NoW_SBI u := by
  induction h with
  | refl _ => exact ht
  | step s _ ih => exact ih (noW_SBI_step ht s)

/-- **`{S, B, I}` Cannot Define `W`**: no closed `{S, B, I}` term `F` satisfies
`F ⋄ x ⋄ y →* (x ⋄ y) ⋄ y`. -/
theorem no_W_in_SBI (F : BTerm) (hF : InBasis basisSBI F) :
    ¬ BSteps basisSBI (F ⋄ vx ⋄ vy) ((vx ⋄ vy) ⋄ vy) := by
  intro h
  have hF0 : varCount 0 F = 0 := varCount_of_inBasis 0 hF
  have hF1 : varCount 1 F = 0 := varCount_of_inBasis 1 hF
  have hstart : NoW_SBI (F ⋄ vx ⋄ vy) :=
    ⟨⟨⟨noClosedRightOfX_of_var0_zero hF0, trivial, fun h0 => by omega⟩,
      trivial, fun _ => .inr (by simp [varCount])⟩,
     .inr (.inr (.inr (by simp [varCount, hF1])))⟩
  have hend := noW_SBI_bsteps hstart h
  rcases hend.2 with h2 | hy | hd | h1
  · simp [varCount] at h2
  · simp [YBeforeX, varCount] at hy
  · simp [DoubleYFreeOfX, varCount] at hd
  · simp [varCount] at h1

end Part2SBI

/-! ## Part 3: Finite-Model Separation of Intermediate Cube Vertices (`Fin 3` Scalpel) -/

section Part3Models

def basisSB    : Basis | .S | .B => true | _ => false
def basisSBCWJ : Basis | .S | .B | .C | .W | .J => true | _ => false

/-! ### 3.1 3-Element Model `M_SB`: `[[0,0,0],[0,0,0],[0,2,0]]` -/

def appMSB : Fin 3 → Fin 3 → Fin 3
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨2, by omega⟩
  | _, _ => ⟨0, by omega⟩

theorem appMSB_S (x y z : Fin 3) :
    appMSB (appMSB (appMSB ⟨0, by omega⟩ x) y) z = appMSB (appMSB x z) (appMSB y z) := by
  revert x y z; decide

theorem appMSB_B (x y z : Fin 3) :
    appMSB (appMSB (appMSB ⟨0, by omega⟩ x) y) z = appMSB x (appMSB y z) := by
  revert x y z; decide

def evalMSB (ρ : Nat → Fin 3) : BTerm → Fin 3
  | .comb _ => ⟨0, by omega⟩
  | .var n => ρ n
  | .app f a => appMSB (evalMSB ρ f) (evalMSB ρ a)

theorem evalMSB_closed (ρ : Nat → Fin 3) :
    ∀ {t : BTerm}, InBasis basisSB t → evalMSB ρ t = ⟨0, by omega⟩
  | .comb _, _ => rfl
  | .var _, h => h.elim
  | .app _ _, ⟨hf, ha⟩ => by simp [evalMSB, evalMSB_closed ρ hf, evalMSB_closed ρ ha, appMSB]

theorem evalMSB_bstep (ρ : Nat → Fin 3) {t u : BTerm} (h : BStep basisSB t u) :
    evalMSB ρ t = evalMSB ρ u := by
  induction h with
  | S x y z _ => exact appMSB_S (evalMSB ρ x) (evalMSB ρ y) (evalMSB ρ z)
  | B x y z _ => exact appMSB_B (evalMSB ρ x) (evalMSB ρ y) (evalMSB ρ z)
  | C _ _ _ hc => cases hc
  | W _ _ hw => cases hw
  | T _ _ ht => cases ht
  | I _ hi => cases hi
  | J _ _ _ _ hj => cases hj
  | appL _ _ ih => simp only [evalMSB, ih]
  | appR _ _ ih => simp only [evalMSB, ih]

theorem evalMSB_bconv (ρ : Nat → Fin 3) {t u : BTerm} (h : BConv basisSB t u) :
    evalMSB ρ t = evalMSB ρ u := by
  induction h with
  | step s => exact evalMSB_bstep ρ s
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private def env21 : Nat → Fin 3
  | 0 => ⟨2, by omega⟩
  | 1 => ⟨1, by omega⟩
  | _ => ⟨0, by omega⟩

private def env12 : Nat → Fin 3
  | 0 => ⟨1, by omega⟩
  | 1 => ⟨2, by omega⟩
  | _ => ⟨0, by omega⟩

theorem no_W_in_SB (F : BTerm) (hF : InBasis basisSB F) :
    ¬ BConv basisSB (F ⋄ vx ⋄ vy) ((vx ⋄ vy) ⋄ vy) := by
  intro h
  have heq := evalMSB_bconv env21 h
  simp only [evalMSB, evalMSB_closed env21 hF, env21] at heq
  exact absurd heq (by decide)

theorem no_T_in_SB (F : BTerm) (hF : InBasis basisSB F) :
    ¬ BConv basisSB (F ⋄ vx ⋄ vy) (vy ⋄ vx) := by
  intro h
  have heq := evalMSB_bconv env12 h
  simp only [evalMSB, evalMSB_closed env12 hF, env12] at heq
  exact absurd heq (by decide)

/-! ### 3.2 3-Element Model `M_SBCWJ`: `[[0,0,0],[0,0,0],[0,0,1]]` -/

def appMSBCWJ : Fin 3 → Fin 3 → Fin 3
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨1, by omega⟩
  | _, _ => ⟨0, by omega⟩

theorem appMSBCWJ_S (x y z : Fin 3) :
    appMSBCWJ (appMSBCWJ (appMSBCWJ ⟨0, by omega⟩ x) y) z =
      appMSBCWJ (appMSBCWJ x z) (appMSBCWJ y z) := by
  revert x y z; decide

theorem appMSBCWJ_B (x y z : Fin 3) :
    appMSBCWJ (appMSBCWJ (appMSBCWJ ⟨0, by omega⟩ x) y) z =
      appMSBCWJ x (appMSBCWJ y z) := by
  revert x y z; decide

theorem appMSBCWJ_C (x y z : Fin 3) :
    appMSBCWJ (appMSBCWJ (appMSBCWJ ⟨0, by omega⟩ x) y) z =
      appMSBCWJ (appMSBCWJ x z) y := by
  revert x y z; decide

theorem appMSBCWJ_W (x y : Fin 3) :
    appMSBCWJ (appMSBCWJ ⟨0, by omega⟩ x) y = appMSBCWJ (appMSBCWJ x y) y := by
  revert x y; decide

theorem appMSBCWJ_J (x y z w : Fin 3) :
    appMSBCWJ (appMSBCWJ (appMSBCWJ (appMSBCWJ ⟨0, by omega⟩ x) y) z) w =
      appMSBCWJ (appMSBCWJ x y) (appMSBCWJ (appMSBCWJ x w) z) := by
  revert x y z w; decide

def evalMSBCWJ (ρ : Nat → Fin 3) : BTerm → Fin 3
  | .comb _ => ⟨0, by omega⟩
  | .var n => ρ n
  | .app f a => appMSBCWJ (evalMSBCWJ ρ f) (evalMSBCWJ ρ a)

theorem evalMSBCWJ_closed (ρ : Nat → Fin 3) :
    ∀ {t : BTerm}, InBasis basisSBCWJ t → evalMSBCWJ ρ t = ⟨0, by omega⟩
  | .comb _, _ => rfl
  | .var _, h => h.elim
  | .app _ _, ⟨hf, ha⟩ => by
    simp [evalMSBCWJ, evalMSBCWJ_closed ρ hf, evalMSBCWJ_closed ρ ha, appMSBCWJ]

theorem evalMSBCWJ_bstep (ρ : Nat → Fin 3) {t u : BTerm} (h : BStep basisSBCWJ t u) :
    evalMSBCWJ ρ t = evalMSBCWJ ρ u := by
  induction h with
  | S x y z _ => exact appMSBCWJ_S (evalMSBCWJ ρ x) (evalMSBCWJ ρ y) (evalMSBCWJ ρ z)
  | B x y z _ => exact appMSBCWJ_B (evalMSBCWJ ρ x) (evalMSBCWJ ρ y) (evalMSBCWJ ρ z)
  | C x y z _ => exact appMSBCWJ_C (evalMSBCWJ ρ x) (evalMSBCWJ ρ y) (evalMSBCWJ ρ z)
  | W x y _ => exact appMSBCWJ_W (evalMSBCWJ ρ x) (evalMSBCWJ ρ y)
  | T _ _ ht => cases ht
  | I _ hi => cases hi
  | J x y z w _ =>
    exact appMSBCWJ_J (evalMSBCWJ ρ x) (evalMSBCWJ ρ y) (evalMSBCWJ ρ z) (evalMSBCWJ ρ w)
  | appL _ _ ih => simp only [evalMSBCWJ, ih]
  | appR _ _ ih => simp only [evalMSBCWJ, ih]

theorem evalMSBCWJ_bconv (ρ : Nat → Fin 3) {t u : BTerm} (h : BConv basisSBCWJ t u) :
    evalMSBCWJ ρ t = evalMSBCWJ ρ u := by
  induction h with
  | step s => exact evalMSBCWJ_bstep ρ s
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private def env22 : Nat → Fin 3
  | _ => ⟨2, by omega⟩

/-- Even ALL FIVE of `{S, B, C, W, J}` together (without `I`) cannot define `T`. -/
theorem no_T_in_SBCWJ (F : BTerm) (hF : InBasis basisSBCWJ F) :
    ¬ BConv basisSBCWJ (F ⋄ vx ⋄ vy) (vy ⋄ vx) := by
  intro h
  have heq := evalMSBCWJ_bconv env22 h
  simp only [evalMSBCWJ, evalMSBCWJ_closed env22 hF, env22] at heq
  exact absurd heq (by decide)

/-- Even ALL FIVE of `{S, B, C, W, J}` together (without `I`) cannot define `M` (`F ⋄ x = x ⋄ x`). -/
theorem no_M_in_SBCWJ (F : BTerm) (hF : InBasis basisSBCWJ F) :
    ¬ BConv basisSBCWJ (F ⋄ vx) (vx ⋄ vx) := by
  intro h
  have heq := evalMSBCWJ_bconv env22 h
  simp only [evalMSBCWJ, evalMSBCWJ_closed env22 hF, env22] at heq
  exact absurd heq (by decide)

/-- **Cube-Interior Summary Theorem** (representative headline from each part):
1. `{S, I}` separates `S^6 I` (WHNF) from `S^7 I` (no WHNF) under `(I, S)`,
2. `{S, B, I}` defines Turing's fixed-point combinator `Θ`,
3. `{S, B, I}` cannot define `W`,
4. `{S, B, W, I}` cannot define Church/`λI`-pairing,
5. `{S, B, C, W, J}` without `I` cannot define `T`. -/
theorem cube_interior_summary :
    ((∃ w, Eval (iterSI 6 ⬝ I ⬝ S) w) ∧ ¬ ∃ w, Eval (iterSI 7 ⬝ I ⬝ S) w) ∧
    (InBasis basisSBI Theta_sbi ∧ ∀ f, BSteps basisSBI (Theta_sbi ⋄ f) (f ⋄ (Theta_sbi ⋄ f))) ∧
    (∀ F, InBasis basisSBI F → ¬ BSteps basisSBI (F ⋄ vx ⋄ vy) ((vx ⋄ vy) ⋄ vy)) ∧
    (∀ F, ¬ BConv basisSBWI (F ⋄ vx ⋄ vy ⋄ vz) (vz ⋄ vx ⋄ vy)) ∧
    (∀ F, InBasis basisSBCWJ F → ¬ BConv basisSBCWJ (F ⋄ vx ⋄ vy) (vy ⋄ vx)) :=
  ⟨⟨iterSI_6_I_S_eval, iterSI_7_I_S_no_whnf⟩,
   ⟨Theta_sbi_inBasis, Theta_sbi_spec⟩,
   no_W_in_SBI,
   no_pair_in_SBWI,
   no_T_in_SBCWJ⟩

end Part3Models

end CubeInterior
