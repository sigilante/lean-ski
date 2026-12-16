import Ski.ProtectedTower
open Term HnfS

/-!
# FreeInput: a comparison round in which the input travels as a free item (Goal E, Design A, the opening)

`ProtectedTower` shows that an input held only under handles and inside leads is never extended.  The made
count is not protected, because it travels as the item `S T`.  This module gives the round of `SlotLaw` in a
format where the INPUT travels the same way: as the item `su = S U`, an argument that is handed on.

PROVED (`S`-only head steps `Hd`; `T`, `x`, `su`, `P` any terms unless a hypothesis says otherwise).
* `start3` (3 steps): `S (S (S T)) x su` comes to `T` on `[su (x su), x su (su (x su))]`: the tower `T` is fired
  on `su (x su)`.  For `su = S U` this entry is the handle `S U (x su)`: input `U`, slot `x su`.
* `free_round` (hypotheses `1 ≤ k`, `k < n`): `∃ Q l, ∀ r`, from `S (S (S (tw S k))) x (S (tw P n))` (then `r`),
  after exactly `3 + (if k = 1 then 16 else 34 k - 21)` steps, `x ⬝ S (tw P n) ⬝ xv Q` is at the head: the
  continuation `x` receives the input item `S (tw P n)` again, whole, and then the junk term.
* `free_exit` (hypotheses `1 ≤ k`, `n ≤ k`): from the start `S (S (S (tw S k))) x (S (tw M n))`, whose input base is the exit program `M` itself (not `P`), the exit `M` is at the head after
  `3 + (if n = k then 10 k + 2 else 10 n + 5)` steps.
* `free_not_jok`: the start of `free_round` over the marker `K` is NOT `jok`: the input item is the
  argument of `S (S (S T)) x`.  So `ProtectedTower.no_taller` does not apply to this format.
  `grow` (1 step): `S a T3 (S U)` comes to `a (S U) (un U)`, the tower one unit taller next to the item; that this
  state arises in the format is not proved (see THE RESTART).

NOT BUILT (the two holes that remain; no law is proved about them).
* THE UNIT: a closed context `u[·]` with `u[x] ⬝ c ⬝ su` reaching `S (S (S T')) (x c') su`, where `c`, `c'` carry
  the made counts `k`, `k + 1` and `T' = tw S (k + 1)`.  With `c = S T`, `c' = S T'` this asks for the two wraps
  `S c'` (in function position) and `x c'` of one item `c'`; `S S x c'` gives `S c' (x c')`, which fires
  `T'` on the continuation `x c' su` and puts the handle second (`swapped`, 3 steps).  That no context gives the
  right order is NOT proved, for this carrier or any other.
* THE RESTART: from the exit of `free_exit` to the next start with the input item grown by `grow` and the
  count reset.
Nothing here is a loop.  Nothing about universality.
-/

namespace FreeInput
open PausedCounter (un tw)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open SlotLaw (xv)
open ProtectedTower (jok wr)

/-- Three steps: the tower `T` is fired on `su (x su)`. -/
theorem start3 (T x su : Term) :
    Hd 3 (S ⬝ (S ⬝ (S ⬝ T)) ⬝ x ⬝ su) (on T [su ⬝ (x ⬝ su), x ⬝ su ⬝ (su ⬝ (x ⬝ su))]) := .of_runH rfl

/-- The near miss for the unit: from one count item `c = S T`, `S S x c` gives the two wraps in the wrong
places: after 3 steps `T` is fired on the continuation `x c su`, and the handle `su (x c su)` comes second. -/
theorem swapped (T x su : Term) :
    Hd 3 (S ⬝ S ⬝ x ⬝ (S ⬝ T) ⬝ su) (on T [x ⬝ (S ⬝ T) ⬝ su, su ⬝ (x ⬝ (S ⬝ T) ⬝ su)]) := .of_runH rfl

/-- **The round with a free input item**: the continuation `x` gets the input item back, whole. -/
theorem free_round (P x : Term) {k n : Nat} (hk : 1 ≤ k) (hn : k < n) : ∃ Q l, ∀ r,
    Hd (3 + (if k = 1 then 16 else 34 * k - 21)) (on (S ⬝ (S ⬝ (S ⬝ tw S k)) ⬝ x ⬝ (S ⬝ tw P n)) r)
      (on (x ⬝ (S ⬝ tw P n) ⬝ xv Q) (l ++ r)) := by
  obtain ⟨Q, l, h⟩ := SlotLaw.slot_law P (x ⬝ (S ⬝ tw P n))
    (x ⬝ (S ⬝ tw P n) ⬝ (S ⬝ tw P n ⬝ (x ⬝ (S ⬝ tw P n)))) hk hn
  refine ⟨Q, S ⬝ tw P (n - 2) ⬝ (x ⬝ (S ⬝ tw P n) ⬝ xv Q) :: xv Q ⬝ (x ⬝ (S ⬝ tw P n) ⬝ xv Q) :: l, fun r => ?_⟩
  have a1 := over (start3 (tw S k) x (S ⬝ tw P n)) r
  exact a1.trans (h r)

/-- **The exit with a free input item.** -/
theorem free_exit (M x : Term) {k n : Nat} (hk : 1 ≤ k) (hn : n ≤ k) : ∃ l, ∀ r,
    Hd (3 + (if n = k then 10 * k + 2 else 10 * n + 5)) (on (S ⬝ (S ⬝ (S ⬝ tw S k)) ⬝ x ⬝ (S ⬝ tw M n)) r)
      (on M (l ++ r)) := by
  obtain ⟨l, h⟩ := SlotLaw.exit_law M (x ⬝ (S ⬝ tw M n))
    (x ⬝ (S ⬝ tw M n) ⬝ (S ⬝ tw M n ⬝ (x ⬝ (S ⬝ tw M n)))) hk hn
  refine ⟨l, fun r => ?_⟩
  have a1 := over (start3 (tw S k) x (S ⬝ tw M n)) r
  exact a1.trans (h r)

/-- One more unit on a free input item. -/
theorem grow (a U : Term) : Hd 1 (S ⬝ a ⬝ Launch.T3 ⬝ (S ⬝ U)) (a ⬝ (S ⬝ U) ⬝ un U) := .of_runH rfl

/-- The start of `free_round` over the marker `K` is not protected: `ProtectedTower` does not apply. -/
theorem free_not_jok (T x : Term) (n : Nat) : jok (S ⬝ (S ⬝ (S ⬝ T)) ⬝ x ⬝ (S ⬝ tw K n)) = false := by
  have hw : wr (S ⬝ tw K n) = true := by
    show ((decide (S = S) || decide (S = ProtectedTower.T3)) && wr (tw K n)) = true
    rw [ProtectedTower.wr_tw n]; rfl
  show (jok (S ⬝ (S ⬝ (S ⬝ T)) ⬝ x) && jok (S ⬝ tw K n) &&
    (!wr (S ⬝ tw K n) || decide (S ⬝ (S ⬝ (S ⬝ T)) ⬝ x = S) || decide (S ⬝ (S ⬝ (S ⬝ T)) ⬝ x = ProtectedTower.T3))) = false
  rw [hw]
  have e1 : decide (S ⬝ (S ⬝ (S ⬝ T)) ⬝ x = S) = false := decide_eq_false (fun e => by cases e)
  have e2 : decide (S ⬝ (S ⬝ (S ⬝ T)) ⬝ x = ProtectedTower.T3) = false := decide_eq_false (fun e => by
    have e' : S ⬝ (S ⬝ (S ⬝ T)) ⬝ x = S ⬝ (S ⬝ (S ⬝ S)) := e
    injection e' with a _
    cases a)
  rw [e1, e2]; simp

end FreeInput
