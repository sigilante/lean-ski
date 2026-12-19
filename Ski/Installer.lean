import Ski.ReloadFamily
import Ski.ReloadKeep
open Term HnfS

/-!
# Goal Q, stage 6: the installer, attempted by hand: where the construction stops

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal Q, stage 6); evidence `notes/checks/p3/family/`.

**The requirement** (`ReloadFamily`, header): a closed pure-`S` term `Inst` with, for all `u` and `R`,
`Inst ⬝ nn u ⬝ R ↠ R ⬝ hl (mus (ba e (nn u)) 0) R ⬝ …` for a fixed closed `e`.  `target`: unfolded,
the first argument is `W = S ⬝ (T3 ⬝ Y) ⬝ R` with `Y = S ⬝ (S ⬝ (J e ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S ⬝ nn u))`.
`W` holds the handed `nn u` under five constant wraps (`S S`, `S`, `S (S M₀)`, `T3`, `S`) and then `R`.

**Proved here** (all terms in free places; no `Inst` is built):
* `keep_prefix`: a head run from `f ⬝ x` to `g ⬝ x` never touches `x`: it is a run from `f` to `g`.
* `two_wrap` (**the two-wrap law**): if a run from `P ⬝ L` reaches the redex `S ⬝ a ⬝ K₂ ⬝ (K₁ ⬝ L)` (about to
  wrap the last argument a second time) then `K₂ = L`, or `K₂ = y ⬝ a` with `L` on `a`'s right spine.  So
  the second wrapper of a last argument always contains that argument: two wraps in a row of the last
  argument by terms not containing it are impossible.
* `no_S_rewrap`: instance: `S ⬝ (K ⬝ nn u)` (e.g. `J (nn u) = S ⬝ (S ⬝ S ⬝ nn u)`) is never built as the last
  argument from `P ⬝ nn u`, for any `P`.
* `orig_R`, `orig_R_run`: if `W` is made from the ORIGINAL `R` (the redex `S ⬝ a ⬝ (S ⬝ (T3 ⬝ Y)) ⬝ R` reached
  from `P ⬝ nn u ⬝ R`), then `a = T3 ⬝ Y`, and 5 steps later the head is `R` with first argument `Y ⬝ R`,
  not `W`: the first R-headed term reached has first argument `Y ⬝ R`, not `W` (whether `R ⬝ W ⬝ …` is reached later is not proved).

**Where the hand construction stops (hand argument, not a theorem here).**  `W = V ⬝ R` is a new
application, so some step is `S ⬝ a ⬝ V ⬝ R'` with `R'` an occurrence of `R`.  The part of the term to the left
of an occurrence of `R` runs alone until that occurrence is used (`keep_prefix`), so by `two_wrap` and
`ReloadFix.hd_two` what it hands over is rigid: from the last argument `L` before `R`, the chain
`V₀ = L`, `V₁ = K ⬝ L`, `V_k = V_{k-2} ⬝ V_{k-1}` (receiver `V_{m-1}`, second argument `V_m`).  Every later
occurrence of `R` has such a chain element as its left part.  Tracing the wraps of `nn u`, `J (nn u)` would
need `S S (nn u)` as the last argument left of an occurrence of `R` with `S` handed beside it; the only such
left part is `nn u ⬝ (S ⬝ S ⬝ nn u)`, whose remaining part `nn u = S ⬝ S ⬝ u` hands `u` (free) instead.  So by hand
no `Inst` exists for free `u`; the general invariant (over all occurrences of `R`, including junk run later)
is NOT proved.  Pipelines that wrap a non-last value (`S (S (S p K₂)) K₁ v ↠ p (K₁ v) (K₂ (K₁ v)) (v (K₁ v))`)
work, but leave junk between the value and `R`, and that junk cannot be moved behind `R` (same rigidity).
No endless run.  Nothing about universality.
-/

namespace Installer
open ParityReader ParityStack
open SteeredLoop (J)
open SameCopy (ba nn)
open MuPair (mus)
open FirstReader (hl)
open Launch (T3)
open ReloadKeep (Rt last hd_last hd_two_last)
open TransferLoop (sz sz_pos)

/-- **The requirement, unfolded** (`e`, `u`, `R` free). -/
theorem target (e u R : Term) : hl (mus (ba e (nn u)) 0) R =
    S ⬝ (T3 ⬝ (S ⬝ (S ⬝ (J e ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ u))))) ⬝ R := rfl

theorem rt_sz {a b : Term} (h : Rt a b) : sz a ≤ sz b := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | app c _ ih => simp only [sz]; omega

/-- A wrapped term is larger. -/
theorem sz_wrap (z x : Term) : ¬ sz (z ⬝ x) ≤ sz x := fun h => by
  have := sz_pos z
  simp only [sz] at h
  omega

theorem hd_zero {a b : Term} (h : Hd 0 a b) : a = b := by cases h; rfl

/-- **A run that keeps the last argument** is a run of the part before it. -/
theorem keep_prefix : ∀ {n : Nat} {f g x : Term}, Hd n (f ⬝ x) (g ⬝ x) → Hd n f g
  | 0, _, _, _, h => by
    have e := hd_zero h
    injection e with e1
    rw [e1]; exact .refl _
  | n + 1, f, g, x, .step h1 h2 h3 => by
    rcases ReloadFix.step_cases h2 h1 with ⟨y, z, x', ht, rfl⟩ | ⟨f0, x0, f', ht, rfl, hf, hs⟩
    · cases ht
      exact absurd (rt_sz (hd_last h3)) (sz_wrap z x)
    · cases ht
      exact .step hs hf (keep_prefix h3)

/-- **The two-wrap law.** -/
theorem two_wrap : ∀ {n : Nat} {P L a K₁ K₂ : Term}, Hd n (P ⬝ L) (S ⬝ a ⬝ K₂ ⬝ (K₁ ⬝ L)) →
    K₂ = L ∨ ∃ y, K₂ = y ⬝ a ∧ Rt L a
  | 0, P, L, a, K₁, K₂, h => by
    have e := hd_zero h
    injection e with _ e2
    exact absurd (Nat.le_of_eq (congrArg sz e2).symm) (sz_wrap K₁ L)
  | n + 1, P, L, a, K₁, K₂, .step h1 h2 h3 => by
    rcases ReloadFix.step_cases h2 h1 with ⟨y, z, x', ht, rfl⟩ | ⟨f0, x0, f', ht, rfl, hf, hs⟩
    · cases ht
      have hz : z = K₁ := by
        have hr : Rt (z ⬝ L) (K₁ ⬝ L) := hd_last h3
        cases hr with
        | refl => rfl
        | app _ h' =>
          exact absurd (rt_sz h') (sz_wrap z L)
      subst hz
      have h4 : Hd n (y ⬝ L) (S ⬝ a ⬝ K₂) := keep_prefix h3
      cases n with
      | zero =>
        have e := hd_zero h4
        injection e with _ e2
        exact Or.inl e2.symm
      | succ m =>
        obtain ⟨y', hy, _⟩ := ReloadFix.hd_two h4
        exact Or.inr ⟨y', hy, hd_two_last h4⟩
    · cases ht
      exact two_wrap h3

/-- `S ⬝ (K ⬝ nn u)` is never built as the last argument (e.g. `J (nn u)` with `K = S ⬝ S`). -/
theorem no_S_rewrap {n : Nat} {P a Kw u : Term} : ¬ Hd n (P ⬝ nn u) (S ⬝ a ⬝ S ⬝ (Kw ⬝ nn u)) := fun h => by
  rcases two_wrap h with e | ⟨y, e, _⟩ <;> cases e

/-- If `W` is made from the original `R`, the receiver is `T3 ⬝ Y`. -/
theorem orig_R {n : Nat} {P u a Y R : Term} (h : Hd n (P ⬝ nn u ⬝ R) (S ⬝ a ⬝ (S ⬝ (T3 ⬝ Y)) ⬝ R)) :
    a = T3 ⬝ Y := by
  have h1 : Hd n (P ⬝ nn u) (S ⬝ a ⬝ (S ⬝ (T3 ⬝ Y))) := keep_prefix h
  cases n with
  | zero =>
    have e := hd_zero h1
    injection e with _ e2
    injection e2 with e3
    cases e3
  | succ m =>
    obtain ⟨y, hy, _⟩ := ReloadFix.hd_two h1
    injection hy with _ e
    exact e.symm

/-- … and then `R` comes to the head with first argument `Y ⬝ R`, `W` second. -/
theorem orig_R_run (Y R : Term) : Hd 5 (S ⬝ (T3 ⬝ Y) ⬝ (S ⬝ (T3 ⬝ Y)) ⬝ R)
    (R ⬝ (Y ⬝ R) ⬝ hl Y R ⬝ (Y ⬝ R ⬝ (R ⬝ (Y ⬝ R)) ⬝ hl Y R)) := .of_runH rfl

end Installer
