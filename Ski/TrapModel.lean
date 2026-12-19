import Ski.ClosureGrammar
open Term HnfS

/-!
# Goal Q: `no_installer` by a finite trap model

Notes: `notes/P3-ORBIT-ALGEBRA.md`; search files `notes/checks/p3/trap/` (Z3, size 7, `trap7_g3`).

A seven-element applicative structure `A : Fin 7 → Fin 7 → Fin 7` with `S ↦ 0`, `K, I ↦ 1`.
Every pure term has value `0`.  The set `Reach = {1, 4}` contains the value of `Inst ⬝ nn u ⬝ R`
and is closed under the one-step relation `H` (a table), which contains every root `S`-redex
step and is closed under left application.  So every head run from `Inst ⬝ nn u ⬝ R` stays in
`Reach`.  The value of `R ⬝ W` is `3`, a sink (`A 3 c = 3`), and `3 ∉ Reach`.

**Proved here** (`Inst` pure; `u`, `R` atoms other than `S`; `e` pure; `rest`, `n` any):
* `no_installer`: no head run `Inst ⬝ nn u ⬝ R ↠ R ⬝ hl (mus (ba e (nn u)) 0) R ⬝ rest`.
No `ChainOK`, no `R ≠ u`.  All table facts are checked by `decide` (kernel), not `native_decide`.
-/

namespace TrapModel
open ParityStack (Hd)
open SameCopy (ba nn)
open MuPair (mus)
open FirstReader (hl)
open ParityReader (hdS)

/-- The table, row `x` gives `A x ·`. -/
def tbl : List (List (Fin 7)) :=
  [[0, 2, 4, 3, 5, 6, 6],
   [3, 1, 2, 3, 4, 5, 6],
   [3, 4, 2, 3, 4, 5, 6],
   [3, 3, 3, 3, 3, 3, 3],
   [3, 1, 2, 3, 4, 5, 6],
   [3, 3, 6, 3, 4, 5, 6],
   [3, 3, 6, 3, 5, 5, 6]]

def A (x y : Fin 7) : Fin 7 := (tbl.getD x.val []).getD y.val 3

/-- The one-step relation, as pairs. -/
def Hl : List (Fin 7 × Fin 7) :=
  [(0, 0), (1, 1), (1, 4), (2, 2), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6),
   (4, 4), (5, 4), (5, 5), (6, 2), (6, 6)]

def H (a b : Fin 7) : Bool := Hl.contains (a, b)

def Reach (a : Fin 7) : Bool := a == 1 || a == 4

/-- The value of a term. -/
def iv : Term → Fin 7
  | .S => 0
  | .K => 1
  | .I => 1
  | .app f x => A (iv f) (iv x)

theorem h_redex : ∀ x y z : Fin 7, H (A (A (A 0 x) y) z) (A (A x z) (A y z)) = true := by decide
theorem h_cong : ∀ a b c : Fin 7, H a b = true → H (A a c) (A b c) = true := by decide
theorem reach_h : ∀ a b : Fin 7, Reach a = true → H a b = true → Reach b = true := by decide
theorem sink : ∀ c : Fin 7, A 3 c = 3 := by decide

theorem iv_pure {t : Term} (h : PureS t) : iv t = 0 := by
  induction h with
  | S => rfl
  | app _ _ ih1 ih2 => simp only [iv, ih1, ih2]; decide

theorem iv_atom {u : Term} (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) : iv u = 1 := by
  cases u with
  | S => exact (hS rfl).elim
  | K => rfl
  | I => rfl
  | app f x => exact (hu f x rfl).elim

/-- **One head step is an `H` step.** -/
theorem step_h {t t' : Term} (hh : hdS t = true) (hs : step? t = some t') : H (iv t) (iv t') = true := by
  induction t generalizing t' with
  | S => simp [step?] at hs
  | K => simp [hdS] at hh
  | I => simp [hdS] at hh
  | app f x ihf _ =>
    rcases ReloadFix.step_cases hh hs with ⟨y, z, x', e, rfl⟩ | ⟨f0, x0, f', e, rfl, hf, h1⟩
    · rw [e]; exact h_redex _ _ _
    · injection e with e1 e2
      subst e1; subst e2
      exact h_cong _ _ _ (ihf hf h1)

/-- **Head runs stay in `Reach`.** -/
theorem hd_reach {n : Nat} {t t' : Term} (h : Hd n t t') (hr : Reach (iv t) = true) : Reach (iv t') = true := by
  induction h with
  | refl _ => exact hr
  | step h1 h2 _ ih => exact ih (reach_h _ _ hr (step_h h2 h1))

/-- The value of `R ⬝ W`, for pure `e` and atoms `u`, `R` other than `S`. -/
theorem iv_RW (e u R : Term) (he : iv e = 0) (hu : iv u = 1) (hR : iv R = 1) :
    A (iv R) (iv (hl (mus (ba e (nn u)) 0) R)) = 3 := by
  simp only [hl, mus, ba, nn, RaceRound.U, SteeredLoop.J, Launch.T3, iv, he, hu, hR]
  decide

/-- **No installer**, without `ChainOK`: for pure `Inst` and `e`, atoms `u`, `R` other than `S`,
and any `rest`, no head run takes `Inst ⬝ nn u ⬝ R` to `R ⬝ hl (mus (ba e (nn u)) 0) R ⬝ rest`. -/
theorem no_installer {n : Nat} {Inst u e R rest : Term} (hP : PureS Inst) (he : PureS e)
    (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) (hR : ∀ f x, R ≠ f ⬝ x) (hRS : R ≠ S) :
    ¬ Hd n (Inst ⬝ nn u ⬝ R) (R ⬝ hl (mus (ba e (nn u)) 0) R ⬝ rest) := by
  intro h
  have h1 : Reach (iv (Inst ⬝ nn u ⬝ R)) = true := by
    simp only [iv, nn, iv_pure hP, iv_atom hu hS, iv_atom hR hRS]; decide
  have h2 := hd_reach h h1
  simp only [iv] at h2
  rw [iv_RW e u R (iv_pure he) (iv_atom hu hS) (iv_atom hR hRS), sink] at h2
  exact absurd h2 (by decide)

/-- The machine's case `e = S`. -/
theorem no_installer_S {n : Nat} {Inst u R rest : Term} (hP : PureS Inst)
    (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) (hR : ∀ f x, R ≠ f ⬝ x) (hRS : R ≠ S) :
    ¬ Hd n (Inst ⬝ nn u ⬝ R) (R ⬝ hl (mus (ba S (nn u)) 0) R ⬝ rest) :=
  no_installer hP .S hu hS hR hRS

end TrapModel
