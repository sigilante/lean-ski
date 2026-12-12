import Ski.MoveParts
open Term HnfS

/-!
# MoveStep: the move instruction is NOT reached; what the take gives the visitor, and three failed designs pinned at a stated step (none of them is a round)

Notes: `notes/UNIV-P4-FEEDBACK.md` §262–§274 (the task: one unit off an `un`-input, one layer on a made tower, from a
start of fixed size).  No script, no search, no `#eval`: every run below is a hand design whose end term was written
before the kernel checked it (`.of_runH rfl`); all held at the first check.

NOT REACHED.  No theorem here states a round, a loop, a start term, a made tower or a halt.

PROVED (pure head steps `Hd`, all terms in the places of the letters):
* `junk_take`: the junk of a take is itself the NEXT take: `tj (un P) x w` comes in 5 steps to `x` on
  `[h1, S P (x h1), x (x h1), J, w]`, `h1 = S (un P) x`: the visitor of that take is `x h1`, the take's own visitor
  applied to the handle it was given; the second argument `w` is the SAME as before (so nothing written can reach it).
* `layer_probe` (a probe suggested in discussion, checked): a layer `S cc T` fired on `q`, `r` comes in 4 steps to `q` on
  `[T q, r, T q (q (T q)) r]`.  (The handle side is `MoveParts.take_unit`: `q` on `[S P q, a q, J, r]` in 5 steps.)
* `relay_take`: the visitor `S S B` (any `B`) fires the new handle at once on the entry `a (S S B)`: from the take,
  12 steps to `a (S S B)` on `[S P (a X), X (a X), J, B h1 (a X), J1, w]`: two units taken, the second visitor is the
  STORED slot applied to the first visitor; nothing written.
* `d_call`: `D = S (S S) (S S)` on `[e1, e2, e3]` comes in 5 steps to `e2` on `[e1 (S S e1) e2, …]`: an entry-2 visitor.
* `self_copy` (FAILED DESIGN T1/self-copy): visitor `D` with the stored slot `D` (the steady state of a fixed visitor:
  the take hands it `[h1, D D, J, z]`).  `D D` gives `D` a bare copy of itself (call 2 on `[D, X1, …]`), but the
  same entry-2 run then fires `X1 = h1 (S S h1) (D D)`: the take's visitor is `S S h1` (holding the OLD handle), which
  fires the new handle at once.  22 steps, TWO units taken, nothing written, and the state is `D` on `[S S h1, …]`,
  not the start shape `D` on `[h, D D, …]`.
* `bottom_cc` (FAILED DESIGN T1 on the walk, `w1`): bottom `B = S (S S)`, walk visitor `V = S S h` (the join walk's
  visitor with the text `S`), kept `Y = S cc T`: from `B` on `[V, Y, J0, r…]` (`walk_rem`'s end), 19 steps: the visitor
  comes up first (3), fires the kept tower on `J0` (2), the layer brings `J0` up (4, `layer_probe`), the take (5), the
  bottom again with the SAME `V` (3), the visitor fires the new handle (2): the end is the new handle at the head on
  `[a (B V), …]`: a second take starts on the stored slot; the kept `Y` is the fifth entry; no walk restarted, nothing
  written.

THE OBSTRUCTION FOUND (by hand, NOT a theorem).  After a take the visitor `y` is at the head on `[S P y, a y, J, w]`
and holds no bare copy of itself; the program is bare only after the stored entry `a y` is fired (`a` on `[y, …]`).
For a FIXED visitor (`a = y`) `y` runs twice, on `[h, y y, J, w]` and on `[y, t1, …]`; by `StallLaw.uniform` and
`FirstArrival` both runs bring up the same entry (1 or 2) on the same template.  Entry 1: the handle is fired in call 1,
before any bare copy exists, so the next visitor is built from `h`, `y y`, `J`, `w` (it holds `y y`: visitors grow).
Entry 2: call 2 brings up `t1`; for the handle to be fired on `y` (or on `c y`, `c` closed) the template must have
entry 1 (or `c` applied to it) as its first item while entry 2 arrives.  Hand regress: entry 1 bare at spine place 3
after entry 2 was consumed needs an earlier such place (items to the right of entry 2 at its consumption are original
entries only), so this seems impossible; it is not proved.  `self_copy` is the instance where the template's first item
is `e1 (S S e1) e2` and the take's visitor becomes `S S h1`.

WHAT THIS IS NOT.  No move, no round, no invariant closed, no start, no made tower, no halt, no step count per round.
Nothing about machines or universality.  `bottom_cc` and `self_copy` stop at the stated terms; that later steps do not
recover a round is not proved.  The obstruction paragraph is a hand reading.

FAILED DESIGNS.  `self_copy` (fixed self-copying visitor), `bottom_cc` (walk bottom, visitor first at both visits),
`relay_take` (relay visitor: drains, does not write).  Earlier ones: `MoveParts.ss_drain`, `MoveParts.sh_visitor`.
AFTER REVIEW (§276; this block corrects the prose above where they differ).  The theorems state END TERMS only.
"Two units taken", "nothing written", "no walk restarted", "drains", "nothing written can reach it" are READINGS:
no statement holds a tower; the original handle often survives in pending copies (`self_copy`: `h1 h2 (D v)` and
`h1 (D D) X1`; `relay_take`: entries 4 and 5); "a second take starts" needs `take_unit` applied afterwards;
`junk_take` starts with the junk already at the head; `relay_take` too says nothing after its end term.  THE
OBSTRUCTION above is weaker than written: the right source is `FirstArrival.first_arrival` (n = 1) with
`StallLaw.lift`, not `uniform`; "visitors grow" does not follow and growth is not fatal in itself; the entry-2
regress is unproved.  What the hand argument excludes at most: a CONSTANT closed visitor of period 1, with no copy of
itself in `w` or the entries behind, that brings entry 1 up first.  OPEN: a visitor `c h` carrying the current handle;
a fixed program `c` with a growing data entry; a bare copy of the visitor carried in `w` and renewed by `S`'s third
argument; a self-applicative visitor `u u`; period > 1; the entry-2 branch.
-/

namespace MoveStep
open PausedCounter (un)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open KeepWalk (cc kt)
open MoveParts (nh tj)

/-- The junk of a take is the next take: its visitor is `x h1`, its second argument the old `w`. -/
theorem junk_take (P x w : Term) :
    Hd 5 (tj (un P) x w)
      (on x [nh (un P) x, nh P (x ⬝ nh (un P) x), x ⬝ (x ⬝ nh (un P) x),
        tj P (x ⬝ nh (un P) x) (x ⬝ (x ⬝ nh (un P) x)), w]) := .of_runH rfl

/-- The probe: a layer fired on `q`, `r` brings `q` up on `[T q, r, J]` in 4 steps. -/
theorem layer_probe (T q r : Term) :
    Hd 4 (S ⬝ cc ⬝ T ⬝ q ⬝ r) (on q [T ⬝ q, r, T ⬝ q ⬝ (q ⬝ (T ⬝ q)) ⬝ r]) := .of_runH rfl

/-- FAILED (relay visitor `S S B`): from the take, 12 steps, two units taken, the second visitor is `a (S S B)`. -/
theorem relay_take (P a B w : Term) :
    let X := S ⬝ S ⬝ B
    let h1 := nh (un P) X
    Hd 12 (S ⬝ un (un P) ⬝ a ⬝ X ⬝ w)
      (on (a ⬝ X) [nh P (a ⬝ X), X ⬝ (a ⬝ X), tj P (a ⬝ X) (X ⬝ (a ⬝ X)), B ⬝ h1 ⬝ (a ⬝ X),
        tj (un P) X (a ⬝ X), w]) := by
  intro X h1; exact .of_runH rfl

/-- An entry-2 visitor. -/
def D : Term := S ⬝ (S ⬝ S) ⬝ (S ⬝ S)

/-- `D` brings entry 2 up in 5 steps, first on `e1 (S S e1) e2`. -/
theorem d_call (e1 e2 e3 : Term) :
    Hd 5 (D ⬝ e1 ⬝ e2 ⬝ e3) (on e2 [e1 ⬝ (S ⬝ S ⬝ e1) ⬝ e2, e1 ⬝ e2 ⬝ (e1 ⬝ (S ⬝ S ⬝ e1) ⬝ e2), e3]) := .of_runH rfl

/-- FAILED (fixed self-copying visitor `D`, stored slot `D`): 22 steps, two units taken, nothing written, and the
state is not the start shape. -/
theorem self_copy (P J z : Term) :
    let h1 := nh (un (un P)) D
    let X1 := h1 ⬝ (S ⬝ S ⬝ h1) ⬝ (D ⬝ D)
    let X2 := D ⬝ (S ⬝ S ⬝ D) ⬝ X1
    let v := S ⬝ S ⬝ h1
    let h2 := nh (un P) v
    Hd 22 (on D [h1, D ⬝ D, J, z])
      (on D [v, nh P (D ⬝ v), v ⬝ (D ⬝ v), tj P (D ⬝ v) (v ⬝ (D ⬝ v)), h1 ⬝ h2 ⬝ (D ⬝ v),
        tj (un P) v (D ⬝ v), D ⬝ D, X2, D ⬝ X1 ⬝ X2, h1 ⬝ (D ⬝ D) ⬝ X1, J, z]) := by
  intro h1 X1 X2 v h2; exact .of_runH rfl

/-- FAILED (walk bottom `S (S S)`, visitor `S S h`, kept layer `S cc T`): 19 steps from the bottom's first visit to
the new handle at the head on the stored slot `a (B V)`: a second take starts, no walk, nothing written. -/
theorem bottom_cc (P a h T : Term) (r : List Term) :
    let B := S ⬝ (S ⬝ S)
    let V := S ⬝ S ⬝ h
    let Y := S ⬝ cc ⬝ T
    let J0 := S ⬝ un (un P) ⬝ a ⬝ (B ⬝ V) ⬝ Y
    let h' := nh (un P) (B ⬝ V)
    let A := a ⬝ (B ⬝ V)
    Hd 19 (on B (V :: Y :: J0 :: r))
      (on h' (A :: h ⬝ h' ⬝ A :: h' ⬝ (V ⬝ h') ⬝ A :: tj (un P) (B ⬝ V) A :: Y :: T ⬝ J0 ::
        h ⬝ Y ⬝ J0 :: T ⬝ J0 ⬝ (J0 ⬝ (T ⬝ J0)) ⬝ (h ⬝ Y ⬝ J0) :: Y ⬝ (V ⬝ Y) ⬝ J0 :: r)) := by
  intro B V Y J0 h' A
  exact over (l := []) (.of_runH rfl) r

end MoveStep
