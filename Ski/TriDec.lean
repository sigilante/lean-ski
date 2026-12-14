import Ski.WriteCompare
open Term HnfS

/-!
# Triangular decrement (UNIV-P4-FEEDBACK §280): NOT REACHED; three exact partial facts and one failed design pinned

No script.  No enumeration.  All runs below are single hand-designed runs checked by the kernel (`.of_runH rfl`) or proved by
induction from such runs.

THE TARGET (not reached).  A loop from a fixed start whose round `k` compares a made tower of `k` layers with the input of `n`
units over `M`, writes one layer and starts round `k + 1` while `k ≤ n`, and brings `M` to the head in the first round with
`k > n`.  `WriteCompare.round_le` proves one round; the missing piece is a fixed made bottom `E` that, on its arrival, reaches the
waiting term `tw E (k + 1) ⬝ tw M n`, which stands at stack place `4 k - 2`.  This module does NOT supply that piece.

PROVED (all terms symbolic; exact head steps, `Hd`).
* `round_one_full`: round `k = 1` of WriteCompare written out IN FULL (every stack item, not an existential tail): from
  `sg cc (S (un E)) (un P)` after exactly 15 steps `E` is at the head on
  `[S P (S E (un P)), un P (S P (S E (un P))), un (un E) (un P), x, y, w]` (three junk items `x y w`, nothing else).  With
  `P = tw M (n - 1)` the start is `WriteCompare.rs E M 1 n`; the third item is the waiting term.  So at `k = 1` the waiting term
  is ENTRY 3, one place beyond where a closed `E` can first arrive (`FirstArrival`: entry 1 or 2).
* `write_layer`, `unroll`: A HANDLE TOWER OVER THE INPUT.  `lt N g k`: `lt N g 0 = N`, `lt N g (j + 1) = S (lt N g j) (g (lt N g j))`.
  A layer is written whole in one step from the tower by the fixed text `S S g` (`write_layer`: `S S g Y → S Y (g Y)`).
  Fired on any `u`, the tower of `k` layers comes in EXACTLY `k` steps to the input `N` fired on `u` with the `k` items
  `g (lt N g j) u`, `j = 0, …, k - 1`, in that order, as its next entries, and nothing inserted between them
  (`unroll`; whatever followed `u` follows the last item).  Item `j` holds the tower of `j` layers (and so the input).
* `sg_item` (the FAILED DESIGN below): `un P sg i0 i1` comes in exactly 7 steps to `P` on `[i0, sg i0, a, b, i1]`.

FAILED DESIGN (hand, then pinned by `sg_item`).  Idea: lay the count out as stack items with `unroll` (drift 0 while laying out),
then let each input unit consume ONE item, so that the input and the item list are compared in lockstep and the entry after the
last item (the continuation) is reached exactly when the items run out.  With the visitor `u = sg` the first input unit does make
the first item `i0` the next visitor of the input rest `P` (`sg_item`), but the end term shows the second item `i1` at place 4,
behind `sg i0` and two junk items made by the unit's firing (`a = S (S P sg) i0`, `b = S P sg (sg (S P sg)) i0` by the hand
trace; the theorem keeps them existential).  The next unit fires `i0 = g (lt N g 0) sg`, a program on the entries
`[N, sg, h', sg i0, J', a, b, i1]`, whose first arrival can only be entry 1 or 2 (`FirstArrival`): `i1` is out of its reach.  The
design does not close for the same reason the compare does not: every unit firing inserts its junk behind the slot it hands on.

WHAT THIS IS NOT.  No loop, no continuation, no exit decided by a made count, no triangular decrement, no step total.  `unroll`
is a walk with no compare: it does not read the input.  `round_one_full` is one instance (`k = 1`); `round_le` is the general
round and is not strengthened here.  No claim that the target is impossible.  Nothing about machines or universality.
AFTER REVIEW (§282; this block corrects the prose above where they differ).  `round_one_full` matches
`WriteCompare.rs E M 1 n` only for `1 ≤ n` (`P = tw M (n - 1)`); the waiting term is then `tw E 2 ⬝ tw M n`.  Places:
"entry 3" counts from 1, "place 4 k - 2" counts from 0 (the same place for `k = 1`).  `FirstArrival` limits only the
FIRST arrival: neither the waiting term nor `i1` is shown to be out of reach, and the compare is not shown not to
close.  "Failed design" is a hand judgement; `sg_item` pins only the term after 7 steps.  REVIEW, kernel `rfl` in a
separate file (not in this module): with `E = S` and `n ≥ 2` the round-1 waiting term IS at the head 21 steps after the
start `rs S M 1 n` (entry 1, the handle, is fired on the bare entry 3 and the input rest calls it as its visitor).
That starts round 2's compare but not its write (its slot is `S Q e3`, not `tw S 3 ⬝ U`), and by one computed run
(`n = 4`, 40 steps) it does not iterate: at `k = 2` the slot stands at place 6 and a fixed fetch reaches place 2.
-/

namespace TriDec
open PausedCounter (un sg)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)

/-- The handle tower over the input `N`: `lt N g (j + 1) = S (lt N g j) (g (lt N g j))`. -/
def lt (N g : Term) : Nat → Term
  | 0 => N
  | j + 1 => S ⬝ lt N g j ⬝ (g ⬝ lt N g j)

/-- The items the tower of `k` layers lays out on `u`: `g (lt N g j) u` for `j < k`, in increasing order. -/
def items (N g u : Term) (k : Nat) : List Term := (List.range k).map (fun j => g ⬝ lt N g j ⬝ u)

/-- A layer is written whole in one step: `S S g Y → S Y (g Y)`. -/
theorem write_layer (g Y : Term) : Hd 1 (S ⬝ S ⬝ g ⬝ Y) (S ⬝ Y ⬝ (g ⬝ Y)) := .of_runH rfl

/-- **Unroll**: the tower of `k` layers on `u` comes in exactly `k` steps to `N u` followed by the `k` items in order. -/
theorem unroll (N g u : Term) : ∀ k, Hd k (lt N g k ⬝ u) (on (N ⬝ u) (items N g u k))
  | 0 => .refl _
  | k + 1 => by
    have h1 : Hd 1 (lt N g (k + 1) ⬝ u) (on (lt N g k ⬝ u) [g ⬝ lt N g k ⬝ u]) := .of_runH rfl
    have h2 := over (unroll N g u k) [g ⬝ lt N g k ⬝ u]
    have e : items N g u k ++ [g ⬝ lt N g k ⬝ u] = items N g u (k + 1) := by
      unfold items; rw [List.range_succ, List.map_append]; rfl
    rw [e] at h2
    exact (h1.trans h2).cast (by omega)

/-- **Round 1 in full**: after 15 steps `E` on `[handle, second entry, the waiting term, three junk items]`. -/
theorem round_one_full (E P : Term) : ∃ x y w, Hd 15 (sg ⬝ KeepWalk.cc ⬝ (S ⬝ un E) ⬝ un P)
    (on E [S ⬝ P ⬝ (S ⬝ E ⬝ un P), un P ⬝ (S ⬝ P ⬝ (S ⬝ E ⬝ un P)), un (un E) ⬝ un P, x, y, w]) := ⟨_, _, _, .of_runH rfl⟩

/-- **The failed design**: with visitor `sg`, one input unit makes `i0` the next visitor; `i1` is at place 4. -/
theorem sg_item (P i0 i1 : Term) : ∃ a b, Hd 7 (un P ⬝ sg ⬝ i0 ⬝ i1) (on P [i0, sg ⬝ i0, a, b, i1]) := ⟨_, _, .of_runH rfl⟩

end TriDec
