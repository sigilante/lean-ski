import Ski.UpDown
import Ski.JoinLoop
import Ski.MoveParts
open Term HnfS

/-!
# SlotParts: PARTS AND PINNED DEAD ENDS (agent D)

Notes: `notes/UNIV-P4-FEEDBACK.md` §296 (PART 3, agent D).  Integrated from agent D's kernel-checked drafts
(`DCheck.lean`, namespace `PartD`; `DCheck2.lean`, namespace `PartD2`).  No script, no search, no enumeration; every
theorem is ONE hand-chosen run checked by the kernel (`.of_runH rfl`), symbolic in every variable.  Statements are
unchanged from the drafts.  No other module uses these theorems.

PROVED (pure head steps `Hd`; all terms arbitrary; any further arguments `r` behind).
* DEAD END 1, pinned (`pile_resume`, 6 steps).  With `Y = S (un P) a` and `J = S (x V) Y`: `Y ⬝ J ⬝ w` comes to `x` on
  `[V, S P J, Y (S P J), a J, S P J (J (S P J)) (a J), w, …]`: a pending item of the join walk with slot `S`, fired by
  the handle, resumes the walk at level `x`, and the OLD handle `Y` is re-fired as the third entry.
* DEAD END 2, pinned (`kt_refire`, 9 steps).  With `h = S (un P) a`: the keeper layer `S cc x ⬝ h ⬝ w` comes to `x` on
  `[h, S P (x h), …]` (six entries named): the rest gets the OLD handle first.
* A FINISHING SEQUENCE (`finish`, 6 steps; `α T U b b2 = S (S (S (S (un T) b)) (S U)) b2`): `S (S (α T U b b2)) Q U` comes
  to `un T` on `[S U (Q U), …]` (five entries named), for all `T`, `U`, `Q`, `b`, `b2`.
* A SHORTER FINISHING SEQUENCE (`finish5`, 5 steps): `S (S (S S) (S (un T))) (S U) a'` comes to `un T` on
  `[S U a', a' (S U a'), a' (S (un T) a') (S U a'), …]`, for all `T`, `U`, `a'`: the made tower `un T` on the handle
  input `S U a'` (the format of `SlotLaw`).

WHAT THIS IS NOT.  "Dead end" is agent D's judgement about two designs; the theorems pin one run each and exclude
nothing.  The finishing sequences reach a round start from a configuration that no theorem here or elsewhere shows to be
reachable; no slot reaching `[S (S S) (S T'), S U, a']` is given (the open problem as D states it, §296).  D's hand
remarks on the board (no lockstep in the join walk; what stands side by side at places 2, 3) are not theorems.  Not a
loop.  Nothing about machines or universality.
Credit: PART 3, agent D (notes §296).
AFTER REVIEW (§301).  That `J` is a pending item of the join walk is by hand.  "Here or elsewhere" above means: in
the four modules Rebase, SlotLaw, SlotRound, SlotParts.
-/

namespace SlotParts
open PausedCounter (un tw)
open ParityStack (Hd)
open SteeredLoop (on)
open KeepWalk (cc kt)

/-- DEAD END 1 (the join walk's pile with slot `W = S`).  With the visitor's slot `S` and the kept entry a handle
`Y = S (un P) a`, (by hand, not stated here) every pending item of the walk (`MoveParts.walk_rem` with `h := S`) is a reader visitor `S (x V) Y`.
Fired by the handle, it resumes the WALK at level `x` (not the bottom) with the new handle second, and the OLD handle
re-fired as the third entry: `x` on `[V, S P J, Y (S P J), …]`. -/
theorem pile_resume (x V P a w : Term) (r : List Term) :
    let Y := S ⬝ un P ⬝ a
    let J := S ⬝ (x ⬝ V) ⬝ Y
    Hd 6 (on (Y ⬝ J ⬝ w) r)
      (on x (V :: S ⬝ P ⬝ J :: Y ⬝ (S ⬝ P ⬝ J) :: a ⬝ J :: S ⬝ P ⬝ J ⬝ (J ⬝ (S ⬝ P ⬝ J)) ⬝ (a ⬝ J) :: w :: r)) := by
  intro Y J
  exact SameCopy.over (l := []) (.of_runH rfl) r

/-- DEAD END 2 (a keeper tower as the compare tower).  A keeper layer `S cc x` fired on a handle `h = S (un P) a`:
after 9 steps the rest `x` has the OLD handle `h` as its first entry and the new handle `S P (x h)` second: the next
layer fires `h` again (a take from the same input rest), not the new handle.  No lockstep. -/
theorem kt_refire (x P a w : Term) (r : List Term) :
    let h := S ⬝ un P ⬝ a
    Hd 9 (on (S ⬝ cc ⬝ x ⬝ h ⬝ w) r)
      (on x (h :: S ⬝ P ⬝ (x ⬝ h) :: a ⬝ (x ⬝ h) :: S ⬝ P ⬝ (x ⬝ h) ⬝ (x ⬝ h ⬝ (S ⬝ P ⬝ (x ⬝ h))) ⬝ (a ⬝ (x ⬝ h)) ::
        w :: x ⬝ h ⬝ (h ⬝ (x ⬝ h)) ⬝ w :: r)) := by
  intro h
  exact SameCopy.over (l := []) (.of_runH rfl) r

/-- REUSABLE (the finishing sequence for a slot).  For ANY `T`, `U`, `Q`, `b`, `b2`: the configuration
`[S α, Q, U]` with `α = S (S (S (S (un T) b)) (S U)) b2` comes in 6 steps to `un T` on the handle `S U (Q U)`:
the next round start "made tower `un T` on the handle input with slot `Q U`" (C's format), junk behind. -/
def α (T U b b2 : Term) : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ un T ⬝ b)) ⬝ (S ⬝ U)) ⬝ b2
theorem finish (T U Q b b2 : Term) (r : List Term) :
    Hd 6 (on (S ⬝ (S ⬝ α T U b b2) ⬝ Q ⬝ U) r)
      (on (un T) (S ⬝ U ⬝ (Q ⬝ U) :: b ⬝ (S ⬝ U ⬝ (Q ⬝ U)) :: Q ⬝ U ⬝ (S ⬝ U ⬝ (Q ⬝ U)) :: b2 ⬝ (Q ⬝ U) ::
        U ⬝ (Q ⬝ U) :: r)) :=
  SameCopy.over (l := []) (.of_runH rfl) r


/-- The 5-step finishing sequence: `[S (S S) (S T'), S U, a']` with `T' = un T` comes to `un T` on `S U a'`
(made tower `un T` on the handle input with slot `a'`), for ALL `T`, `U`, `a'`. -/
theorem finish5 (T U a' : Term) (r : List Term) :
    Hd 5 (on (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ un T)) ⬝ (S ⬝ U) ⬝ a') r)
      (on (un T) (S ⬝ U ⬝ a' :: a' ⬝ (S ⬝ U ⬝ a') :: a' ⬝ (S ⬝ un T ⬝ a') ⬝ (S ⬝ U ⬝ a') :: r)) :=
  SameCopy.over (l := []) (.of_runH rfl) r

end SlotParts
