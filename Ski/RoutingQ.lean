import Ski.SpecBound
open Term

/-!
# RoutingQ: the routing question (Goal F), step 0 and the linear invariants

THE QUESTION.  Atoms `σ = x 1`, `su = x 2`, `A = x 3`, `B = x 4`.  Is there a pure-S `b` (it may hold `x 0`) such
that the head run of `b σ su A B` reaches a term with `A` at the head and first argument `B`?  Answered NO in the open
form (`σ`, `su` variables) by `RoutingLaw.routing_law_trun`, a corollary of `Horizon.horizon_ne`; with `σ`, `su`
closed terms that the unit may fire (the form `UnitProtocol.Spec` needs) it is OPEN.  This module fixes the
statement and adds invariants.

STEP 0 (the hypotheses are needed).
* `ce_SS`: `S S su A B` reaches `A B (su A B)` in 2 steps: for the prefix `f = S S` the routing succeeds.
* `ce_closed`: `S S S A B` reaches `A B (S A B)` in 2 steps: a closed prefix routes.
So a law must use that the prefix is `b σ` followed by `su`, with `σ`, `su` atoms that no step can drop.

THE LINEAR INVARIANTS.  The map `a · b = b + ε (a − b)` with `ε³ = 0` satisfies `s a b c = a c (b c)` for every
value of `s`, so the value of a term in it is invariant under `S`-steps anywhere.  Its three coefficients are:
* `c0 t`: the rightmost leaf of `t` (as a code);
* `c1 (f a) = c1 a + [c0 f] − [c0 a]`: the rightmost leaves of the left siblings along the right spine, minus one
  copy of the rightmost leaf for each;
* `c2 (f a) = c2 a + c1 f − c1 a`.
`inv_step`, `inv_run`: `c0`, `c1`, `c2` are invariant under head steps (proved for `StallLaw.tstep`; the
computation is the same for a step in any position, which is not stated here).
* `c1_nonneg`: at a leaf other than the rightmost one, `c1` is `≥ 0`.
* **`prefix_not_SSM`**: for every `b` and `M`, no head run of the prefix `b σ su` reaches `S S M`.
  (`c1` at the leaf `S` is `0` for `b σ su` and `≥ 1` for `S S M`.)  This is the route
  `S S M A B → S A (M A) B → A B (M A B)` closed at the level of the PREFIX, by an invariant of conversion.

WHAT THE INVARIANTS DO NOT DO.  They do not separate `b σ su A B` from `S S M A B` as whole terms when the
rightmost leaf of `M` is `su` (by hand: `c0 = B`, `c1 = A − B`, `c2 = su − A` for both), and `S S M A B` does
reach `A B (M A B)`.  So no invariant of this linear family can prove the routing law; an invariant that sees the
fourth item from the right (`σ`, the coefficient of `ε³`) would be needed, and in this family the S law forces
`ε³ = 0`.
-/

namespace RoutingQ
open StallLaw (Tm trun tstep thdS)

local infixl:100 " ⋆ " => Tm.app

def sg : Tm := .x 1
def su : Tm := .x 2
def A : Tm := .x 3
def B : Tm := .x 4

theorem ce_SS : trun 2 (.S ⋆ .S ⋆ su ⋆ A ⋆ B) = some (A ⋆ B ⋆ (su ⋆ A ⋆ B)) := rfl
theorem ce_closed : trun 2 (.S ⋆ .S ⋆ .S ⋆ A ⋆ B) = some (A ⋆ B ⋆ (.S ⋆ A ⋆ B)) := rfl

/-- The code of the rightmost leaf. -/
def c0 : Tm → Nat
  | .S => 0
  | .K => 1
  | .I => 2
  | .x i => i + 3
  | .app _ a => c0 a

def dl (m n : Nat) : Int := if m = n then 1 else 0

def c1 : Tm → Nat → Int
  | .app f a, n => c1 a n + dl (c0 f) n - dl (c0 a) n
  | _, _ => 0

def c2 : Tm → Nat → Int
  | .app f a, n => c2 a n + c1 f n - c1 a n
  | _, _ => 0

/-- **The three coefficients are invariant under a head step.** -/
theorem inv_step : ∀ {t t' : Tm}, tstep t = some t' →
    c0 t' = c0 t ∧ (∀ n, c1 t' n = c1 t n) ∧ (∀ n, c2 t' n = c2 t n)
  | .app f x, t', h => by
    rw [MultiCounter.tstep_app] at h
    cases hf : tstep f with
    | some f' =>
      rw [hf] at h; simp only [Option.some.injEq] at h; subst h
      obtain ⟨e0, e1, _⟩ := inv_step hf
      refine ⟨rfl, fun n => ?_, fun n => ?_⟩
      · show c1 x n + dl (c0 f') n - dl (c0 x) n = c1 x n + dl (c0 f) n - dl (c0 x) n
        rw [e0]
      · show c2 x n + c1 f' n - c1 x n = c2 x n + c1 f n - c1 x n
        rw [e1 n]
    | none =>
      rw [hf] at h
      match f, h with
      | .app (.app .S a) b, h =>
        simp only [Option.some.injEq] at h; subst h
        refine ⟨rfl, fun n => ?_, fun n => ?_⟩
        · show c1 x n + dl (c0 b) n - dl (c0 x) n + dl (c0 x) n - dl (c0 x) n =
            c1 x n + dl (c0 b) n - dl (c0 x) n
          omega
        · show c2 x n + c1 b n - c1 x n + (c1 x n + dl (c0 a) n - dl (c0 x) n) -
              (c1 x n + dl (c0 b) n - dl (c0 x) n) =
            c2 x n + (c1 b n + dl (c0 a) n - dl (c0 b) n) - c1 x n
          omega
      | .S, h | .K, h | .I, h | .x _, h => simp at h
      | .app .S _, h | .app .K _, h | .app .I _, h | .app (.x _) _, h => simp at h
      | .app (.app .K _) _, h | .app (.app .I _) _, h | .app (.app (.x _) _) _, h => simp at h
      | .app (.app (.app _ _) _) _, h => simp at h
  | .S, _, h | .K, _, h | .I, _, h | .x _, _, h => by simp [tstep] at h

theorem inv_run : ∀ {m : Nat} {t u : Tm}, trun m t = some u →
    c0 u = c0 t ∧ (∀ n, c1 u n = c1 t n) ∧ (∀ n, c2 u n = c2 t n)
  | 0, t, u, h => by simp only [trun, Option.some.injEq] at h; subst h; exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  | m + 1, t, u, h => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        obtain ⟨a0, a1, a2⟩ := inv_step h1
        obtain ⟨b0, b1, b2⟩ := inv_run h
        exact ⟨b0.trans a0, fun n => (b1 n).trans (a1 n), fun n => (b2 n).trans (a2 n)⟩

theorem dl_nonneg (m n : Nat) : 0 ≤ dl m n := by
  unfold dl; split <;> omega

/-- At a leaf other than the rightmost one, `c1` is nonnegative. -/
theorem c1_nonneg (n : Nat) : ∀ t : Tm, c0 t ≠ n → 0 ≤ c1 t n
  | .app f a, h => by
    have h' : c0 a ≠ n := h
    have ih := c1_nonneg n a h'
    have e : dl (c0 a) n = 0 := by unfold dl; rw [if_neg h']
    have := dl_nonneg (c0 f) n
    show 0 ≤ c1 a n + dl (c0 f) n - dl (c0 a) n
    omega
  | .S, _ | .K, _ | .I, _ | .x _, _ => Int.le_refl 0

/-- **The prefix `b σ su` never becomes `S S M`**, for every `b` and `M`. -/
theorem prefix_not_SSM (b M : Tm) (m : Nat) : trun m (b ⋆ sg ⋆ su) ≠ some (.S ⋆ .S ⋆ M) := by
  intro h
  obtain ⟨e0, e1, _⟩ := inv_run h
  have hM : c0 M = 5 := e0
  have h1 := e1 0
  have l : c1 (b ⋆ sg ⋆ su) 0 = 0 := by
    show c1 su 0 + dl (c0 (b ⋆ sg)) 0 - dl (c0 su) 0 = 0
    rfl
  have r : c1 (Tm.S ⋆ Tm.S ⋆ M) 0 = c1 M 0 + 1 - dl (c0 M) 0 := rfl
  have nn := c1_nonneg 0 M (by rw [hM]; decide)
  have d0 : dl (c0 M) 0 = 0 := by rw [hM]; rfl
  rw [l] at h1
  rw [r, d0] at h1
  omega

end RoutingQ
