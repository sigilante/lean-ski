import Ski.MoveParts
open Term HnfS

/-!
# MoveLoop: the move with units that carry the writer (the input drives); the `un`-format input is NOT reached

Notes: `notes/UNIV-P4-FEEDBACK.md` §262–§265 (the task: "decrement and test A, increment B"; the Poet's ideas 2 and 4).
No script, no search: every run here is a hand design checked by the kernel (`.of_runH rfl`) and closed by induction.

THE FORMAT CHANGE (said plainly).  The input is NOT a tower of `un`-units.  A unit CARRIES THE WRITER `A`:
`wu A P = S (S P) A` (= `RaceRound.U A P`, `wu_eq_U`; compare `un P = S cc (S P)`).  The input `wt A M n` is `n` such
units over the exit `M`, so it holds at least `n` copies of `A` (one per unit).
PRIOR CONTENT (after review): `round` is `RaceRound.U_rule`; `move` for the writer `J e` is `SelfCount.add`; `round_un`
is `PausedCounter.add_rule` (`ut M n` is `prog M` of `n` adds).  New here: the general writer, `move_at`, the exact
`4 n` and made tower of `move_un`, `mt_kt`, `relay`.  The made tower `mt A T k` is `k` layers `A ·` over `T`.
There is no visitor and no handle: the input's top unit is at the head and the made tower is its first entry.

PROVED (pure head steps `Hd`, all terms `A`, `M`, `T`, `P`, all lists):
* `round`: `wu A P` on `[T, l…]` comes in exactly 2 steps to `P` on `[A T, T (A T), l…]`: one unit off, one layer on,
  the made tower at entry 1 again, one junk entry inserted at entry 2 (behind the made tower).
* `move_from`, `move`: the input of `n` units on `[T, l…]` comes in exactly `2 n` steps to `M` on `[mt A T n, l'…]`
  (some `l'`): `M` at the head, the made tower of `n` layers its first entry.  `move_at`: after exactly `2 j` steps the
  remainder `wt A M m` (input `m + j`) is at the head on `[mt A T j, …]`: every round's head and first entry (the entries behind
  are existential).
* `mt_kt`: with `A = S cc` the made tower is `KeepWalk.kt T n` (the join loop's layers `S cc ·`).
* THE `un`-MADE VARIANT: units `uu P = wu S (wu T3 P)` (two writers per unit, `S` then `T3`): `round_un` (exactly 4
  steps, `P` on `[un T, S T (un T), T (S T), l…]`), `move_un_from`, `move_un`: `n` units on `[T, l…]`, exactly `4 n`
  steps, `M` on `[tw T n, l'…]`: the made tower is `PausedCounter.tw T n`, a tower of the unbaked units of the take.
* `relay` (the Poet's idea 2, checked): `S S h' (X q) J w` comes in 2 steps to `X` on `[q, J, h' (X q) J, w]`
  (by hand: his `[S S, …]` holds only for `q = S S`).  Not used.

WHAT THIS IS NOT.  The input format is not the made format (`wu A ·` against `A ·`; `uu ·` against `un ·`): no theorem
here feeds the made tower to a move, and `mt A T n` is not in general an input `wt A M n` (degenerate exception:
`A = S (S P)` gives `A T = wu T P`, a unit whose writer is `T`).  Reading: not a closed register; two such moves do not
make a counter machine.  Making them equal needs a layer `A` with `A T` behaving as `wu A T`, i.e. a self-reproducing writer; none is
given.  The move with the `un`-format input (a visitor that rebuilds itself after each take) is NOT reached: no
theorem here is about it.  "`M` at the head" is an arrival only for `M` whose head is not `S` (e.g. a mark); for other
`M` it is the form of the term at that step.  Junk: `l'` is existential (by hand: `n` or `2 n` entries are added behind
the made tower; their terms are in `round`/`round_un`; no theorem states the length).  Nothing about machines or universality.
-/

namespace MoveLoop
open PausedCounter (un tw)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open KeepWalk (cc kt)
open Launch (T3)

/-- A unit that carries the writer `A`, over the rest `P`. -/
def wu (A P : Term) : Term := S ⬝ (S ⬝ P) ⬝ A
theorem wu_eq_U (A P : Term) : wu A P = RaceRound.U A P := rfl
/-- The input: `n` units carrying `A` over the exit `M`. -/
def wt (A M : Term) : Nat → Term
  | 0 => M
  | n + 1 => wu A (wt A M n)
/-- The made tower: `k` layers `A ·` over `T`. -/
def mt (A T : Term) : Nat → Term
  | 0 => T
  | k + 1 => A ⬝ mt A T k

/-- ONE ROUND: one unit off the input, one layer on the made tower, exactly 2 steps. -/
theorem round (A P T : Term) (l : List Term) :
    Hd 2 (on (wu A P) (T :: l)) (on P (A ⬝ T :: T ⬝ (A ⬝ T) :: l)) :=
  over (t := wu A P ⬝ T) (l := [A ⬝ T, T ⬝ (A ⬝ T)]) (.of_runH rfl) l

/-- THE MOVE, from a made tower of `k` layers: exactly `2 n` steps to `M` on the made tower of `k + n` layers. -/
theorem move_from (A M T : Term) (n : Nat) : ∀ (k : Nat) (l : List Term), ∃ l',
    Hd (2 * n) (on (wt A M n) (mt A T k :: l)) (on M (mt A T (k + n) :: l')) := by
  induction n with
  | zero => intro k l; exact ⟨l, .refl _⟩
  | succ n ih =>
    intro k l
    obtain ⟨l', h⟩ := ih (k + 1) (mt A T k ⬝ (A ⬝ mt A T k) :: l)
    rw [Nat.add_right_comm] at h
    exact ⟨l', ((round A (wt A M n) (mt A T k) l).trans h).cast (Nat.add_comm 2 (2 * n))⟩

/-- THE MOVE: the input of `n` units on `[T, l…]`: exactly `2 n` steps to `M` on `[mt A T n, l'…]`. -/
theorem move (A M T : Term) (n : Nat) (l : List Term) : ∃ l',
    Hd (2 * n) (on (wt A M n) (T :: l)) (on M (mt A T n :: l')) := by
  have h := move_from A M T n 0 l
  rw [Nat.zero_add] at h
  exact h

/-- `j` units over the input of `m` units is the input of `m + j` units. -/
theorem wt_add (A M : Term) (m : Nat) : ∀ j, wt A (wt A M m) j = wt A M (m + j)
  | 0 => rfl
  | j + 1 => congrArg (wu A) (wt_add A M m j)

/-- EVERY ROUND: after exactly `2 j` steps the remainder of `m` units is at the head, the made tower of `j` layers first. -/
theorem move_at (A M T : Term) (m j : Nat) (l : List Term) : ∃ l',
    Hd (2 * j) (on (wt A M (m + j)) (T :: l)) (on (wt A M m) (mt A T j :: l')) := by
  rw [← wt_add]; exact move A (wt A M m) T j l

/-- With the writer `S cc` the made tower is the join loop's keeper tower. -/
theorem mt_kt (T : Term) : ∀ n, mt (S ⬝ cc) T n = kt T n
  | 0 => rfl
  | n + 1 => congrArg (S ⬝ cc ⬝ ·) (mt_kt T n)

/-- A unit with two writers, `S` then `T3`: it writes one unbaked unit `un T = T3 (S T)`. -/
def uu (P : Term) : Term := wu S (wu T3 P)
/-- The input: `n` such units over `M`. -/
def ut (M : Term) : Nat → Term
  | 0 => M
  | n + 1 => uu (ut M n)

/-- ONE ROUND, `un`-made: exactly 4 steps, the made tower gets the unit `un T`. -/
theorem round_un (P T : Term) (l : List Term) :
    Hd 4 (on (uu P) (T :: l)) (on P (un T :: S ⬝ T ⬝ un T :: T ⬝ (S ⬝ T) :: l)) :=
  over (t := uu P ⬝ T) (l := [un T, S ⬝ T ⬝ un T, T ⬝ (S ⬝ T)]) (.of_runH rfl) l

/-- THE MOVE, `un`-made, from a made tower of `k` units. -/
theorem move_un_from (M T : Term) (n : Nat) : ∀ (k : Nat) (l : List Term), ∃ l',
    Hd (4 * n) (on (ut M n) (tw T k :: l)) (on M (tw T (k + n) :: l')) := by
  induction n with
  | zero => intro k l; exact ⟨l, .refl _⟩
  | succ n ih =>
    intro k l
    obtain ⟨l', h⟩ := ih (k + 1) (S ⬝ tw T k ⬝ un (tw T k) :: tw T k ⬝ (S ⬝ tw T k) :: l)
    rw [Nat.add_right_comm] at h
    exact ⟨l', ((round_un (ut M n) (tw T k) l).trans h).cast (Nat.add_comm 4 (4 * n))⟩

/-- THE MOVE, `un`-made: `n` units on `[T, l…]`: exactly `4 n` steps to `M` on `[tw T n, l'…]`. -/
theorem move_un (M T : Term) (n : Nat) (l : List Term) : ∃ l',
    Hd (4 * n) (on (ut M n) (T :: l)) (on M (tw T n :: l')) := by
  have h := move_un_from M T n 0 l
  rw [Nat.zero_add] at h
  exact h

/-- The Poet's relay (idea 2), checked: 2 steps to `X` on `[q, J, h' (X q) J, w]`. -/
theorem relay (h' X q J w : Term) :
    Hd 2 (S ⬝ S ⬝ h' ⬝ (X ⬝ q) ⬝ J ⬝ w) (X ⬝ q ⬝ J ⬝ (h' ⬝ (X ⬝ q) ⬝ J) ⬝ w) := .of_runH rfl

end MoveLoop
