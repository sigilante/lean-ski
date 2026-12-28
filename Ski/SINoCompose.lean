import Ski.WeakBases

/-!
# A model of `{S, I}` with `S = I`: exactly one Church numeral

A model of `{S, I}` conversion in which `S` and `I` are the same element.

The carrier `V` has *words* `w l` (lists of naturals) and *letters* `a n`.
A word applied to anything returns its argument; a letter applied to a letter returns the
argument; a letter applied to a word prepends itself: `a n · w l = w (n :: l)`.
`S` and `I` are both the empty word.  The `S` law then reads `(x·y)·z = (x·z)·(y·z)`
(`app_S`), and every term closed over `{S, I}` denotes the empty word (`eval_closed`).

Consequences, all for **conversion** `BConv basisSI`:
in the model `(p·q)·r = q·r` (`app_app`), so if `P Q R = t` for any terms then `t` has the
value of `Q R` (`last_arg`).  So a term closed over `{S, I}` defines the Church
numeral `c_n` iff `n = 1` (`church_iff`), and no term `F` satisfies the rule of
`B`, `C`, `W`, `T`, `K` or `J`.

The value is coarse: `S I f x ↠ x (f x)`, and `x (f x)` has the value of `f x`.
-/

namespace SINoCompose
open WeakBases

/-- Words and letters. -/
inductive V
  | w (l : List Nat)
  | a (n : Nat)
  deriving DecidableEq

/-- Application: words act as the identity; a letter fixes letters and prepends to words. -/
def app : V → V → V
  | .w _, d => d
  | .a _, .a m => .a m
  | .a n, .w l => .w (n :: l)

/-- With `S` the empty word, `S x y z = (x·y)·z`; the `S` law is right self-distributivity. -/
theorem app_S (x y z : V) : app (app x y) z = app (app x z) (app y z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- Evaluation: every combinator is the empty word. -/
def eval (ρ : Nat → V) : BTerm → V
  | .comb _ => .w []
  | .var n => ρ n
  | .app f t => app (eval ρ f) (eval ρ t)

theorem eval_closed (ρ : Nat → V) : ∀ {t : BTerm}, InBasis basisSI t → eval ρ t = .w []
  | .comb _, _ => rfl
  | .var _, h => h.elim
  | .app _ _, ⟨hf, ha⟩ => by
    simp only [eval, eval_closed ρ hf, eval_closed ρ ha, app]

/-- A term closed over `{S, I}` acts as the identity. -/
theorem eval_closed_app (ρ : Nat → V) {F : BTerm} (hF : InBasis basisSI F) (t : BTerm) :
    eval ρ (F ⋄ t) = eval ρ t := by
  simp only [eval, eval_closed ρ hF, app]

theorem eval_bstep (ρ : Nat → V) {t u : BTerm} (h : BStep basisSI t u) :
    eval ρ t = eval ρ u := by
  induction h with
  | S x y z _ => exact app_S (eval ρ x) (eval ρ y) (eval ρ z)
  | B _ _ _ hb => cases hb
  | C _ _ _ hc => cases hc
  | W _ _ hw => cases hw
  | T _ _ ht => cases ht
  | I x _ => rfl
  | J _ _ _ _ hj => cases hj
  | appL _ _ ih => simp only [eval, ih]
  | appR _ _ ih => simp only [eval, ih]

/-- `{S, I}` conversion preserves the value. -/
theorem eval_bconv (ρ : Nat → V) {t u : BTerm} (h : BConv basisSI t u) :
    eval ρ t = eval ρ u := by
  induction h with
  | step s => exact eval_bstep ρ s
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The environment: variable `0` is the letter `0`, variable `1` the letter `1`,
every other variable the empty word. -/
def env : Nat → V
  | 0 => .a 0
  | 1 => .a 1
  | _ => .w []

/-- **The head is forgotten.**  In the model, `(p·q)·r = q·r`. -/
theorem app_app (p q r : V) : app (app p q) r = app q r := by
  cases p <;> cases q <;> cases r <;> rfl

/-- **The value of `P Q R`.**  If `P Q R = t` in `{S, I}`, for any terms `P`, `Q`, `R`, then
`t` has the value of `Q R`, in every environment. -/
theorem last_arg {P Q R t : BTerm} (h : BConv basisSI (P ⋄ Q ⋄ R) t) (ρ : Nat → V) :
    eval ρ t = eval ρ (Q ⋄ R) := by
  rw [← eval_bconv ρ h]
  exact app_app (eval ρ P) (eval ρ Q) (eval ρ R)

/-- Environment for `c_n`: `f` (variable `0`) is the letter `0`, everything else the empty word. -/
def envC : Nat → V
  | 0 => .a 0
  | _ => .w []

theorem eval_iterApp (n : Nat) : eval envC (iterApp n vx vy) = .w (List.replicate n 0) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [iterApp, eval, ih, envC, app, List.replicate]

/-- **Exactly one Church numeral.**  Some term closed over `{S, I}` satisfies
`F f x = fⁿ x` by conversion iff `n = 1`. -/
theorem church_iff (n : Nat) :
    (∃ F, InBasis basisSI F ∧ BConv basisSI (F ⋄ vx ⋄ vy) (iterApp n vx vy)) ↔ n = 1 := by
  constructor
  · rintro ⟨F, hF, h⟩
    have h1 : eval envC (iterApp n vx vy) = .w [0] := last_arg h envC
    rw [eval_iterApp] at h1
    have h2 : (List.replicate n 0).length = 1 := by
      rw [V.w.inj h1]; rfl
    simpa using h2
  · rintro rfl
    exact ⟨cI, rfl, .step (.appL vy (.I vx rfl))⟩

/-- `{S, I}` does not define `B`, even by conversion; `F` is any term. -/
theorem no_B (F : BTerm) :
    ¬ BConv basisSI (F ⋄ vx ⋄ vy ⋄ vz) (vx ⋄ (vy ⋄ vz)) := by
  intro h
  have := last_arg h env
  simp [eval, env, app] at this

theorem no_C (F : BTerm) :
    ¬ BConv basisSI (F ⋄ vx ⋄ vy ⋄ vz) ((vx ⋄ vz) ⋄ vy) := by
  intro h
  have := last_arg h env
  simp [eval, env, app] at this

theorem no_W (F : BTerm) :
    ¬ BConv basisSI (F ⋄ vx ⋄ vy) ((vx ⋄ vy) ⋄ vy) := by
  intro h
  have := last_arg h envC
  simp [eval, envC, app] at this

theorem no_T (F : BTerm) :
    ¬ BConv basisSI (F ⋄ vx ⋄ vy) (vy ⋄ vx) := by
  intro h
  have := last_arg h envC
  simp [eval, envC, app] at this

theorem no_K (F : BTerm) :
    ¬ BConv basisSI (F ⋄ vx ⋄ vy) vx := by
  intro h
  have := last_arg h envC
  simp [eval, envC, app] at this

/-- Environment for `J`: `x`, `y`, `z` are letters, `w` the empty word. -/
def envJ : Nat → V
  | 0 => .a 0
  | 1 => .a 1
  | 2 => .a 2
  | _ => .w []

theorem no_J (F : BTerm) :
    ¬ BConv basisSI (F ⋄ vx ⋄ vy ⋄ vz ⋄ vw) ((vx ⋄ vy) ⋄ ((vx ⋄ vw) ⋄ vz)) := by
  intro h
  have := last_arg h envJ
  simp [eval, envJ, app] at this

end SINoCompose
