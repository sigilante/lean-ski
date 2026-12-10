import Ski.ReaderCompare
open Term HnfS

/-!
# MoveParts: the take and the join walk with the remainder in the visitor; the move instruction is NOT reached

Notes: `notes/UNIV-P4-FEEDBACK.md` §262 (the task: "decrement and test A, increment B").  No script (no design closed;
the failed designs below are stated exactly and checked by the kernel instead).

PROVED (pure head steps `Hd`, all terms; the walk for every notion of run `Sy σ S R`, so for the marked run with calls):
* `take_unit`: a remainder handle `S (un P) a` fired on `x` with `w` comes in 5 steps to `x` on
  `[S P x, a x, J, w]` (`nh`, `tj`): the visitor is handed the new handle first.  `take_empty`: `S M a x w` is `M` on
  `[x, a x, w]` after 1 step.
* `walk_rem`: the join walk (`JoinLoop.walk_gen`) with the remainder `h` in the visitor's read-only slot, `V = S σ h`, kept
  `Y`, over ANY bottom `B`: `k + 1` layers, exactly `k + 1` calls and `6 (k + 1)` steps, to `B` on `[V, Y, h (B V) Y, …]`.
  `last_layer`: the exact 5 steps of the last layer.
* `junk_unit`, `junk_empty`: that last junk `h (B V) Y`, once at the head on any `r`: input not empty, 5 steps to `B` on
  `[V, S P (B V), a (B V), J, Y, r…]` (the take's visitor is `B V`; the new tower `Y` stands at place 4); input empty,
  1 step to `M` on `[B V, a (B V), Y, r…]`.
THE WALL (a reading by hand, NOT a theorem): with `W = h` the bottom `B` is at the head twice with the same first entry
`V`: after the walk on `[V, Y, J0, …]` (it must bring `J0` to the head) and after the take on `[V, h', a (B V), …]` (it must
start the next walk and NOT fire `h'` nor bring the third entry up).  A bottom that brings its third entry up does it
again at the second visit (`a (B V)` = the previous `B V'` on `B V`, which then brings the take's junk up: a second take);
a bottom that fires its second entry fires `h'`.  The other cases of a bottom were not excluded.
FAILED DESIGNS, exact (kernel-checked):
* `ss_drain`: bottom `S S`, kept `Y = S cc T`: from `B` on `[V, Y, J0, r…]`, 13 steps to the NEW handle at the head on
  `[a (B V), …]`: a second take follows the first with no walk and no write.
* `sh_visitor`: `W = S h`: the junk `S h (B V) Y` fires the remainder on the kept `Y`; for `Y` a tower that is `Y` walked
  with a HANDLE as visitor (6 steps), i.e. `ReaderCompare`'s compare, which uses up one input unit per layer.
WHAT THIS IS NOT.  No loop, no round, no halt from a fixed start, no made tower, no arrival accounting: the move instruction is
NOT reached.  `B`, `a`, `T`, `Y` are arbitrary; nothing is said after the stated terms; "at the head" means something only
for heads other than `S`.  Nothing about machines or universality.
-/
namespace MoveParts
open PausedCounter (un Sy)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open KeepWalk (cc kt)

/-- The new handle after a take on the visitor `x`. -/
def nh (P x : Term) : Term := S ⬝ P ⬝ x
/-- The junk of a take: `nh P x (x (nh P x)) w`. -/
def tj (P x w : Term) : Term := S ⬝ P ⬝ x ⬝ (x ⬝ (S ⬝ P ⬝ x)) ⬝ w

/-- TAKE, unit: the handle `S (un P) a` fired on `x` with `w`: 5 steps to `x` on `[S P x, a x, J, w]`. -/
theorem take_unit (P a x w : Term) : Hd 5 (S ⬝ un P ⬝ a ⬝ x ⬝ w) (on x [nh P x, a ⬝ x, tj P x (a ⬝ x), w]) := .of_runH rfl
/-- TAKE, empty: the handle `S M a` fired on `x` with `w`: 1 step to `M` on `[x, a x, w]`. -/
theorem take_empty (M a x w : Term) : Hd 1 (S ⬝ M ⬝ a ⬝ x ⬝ w) (on M [x, a ⬝ x, w]) := .of_runH rfl

/-- The last layer on the visitor `S σ h`, kept `Y`: 5 steps to `σ` on `[B V, h (B V), Y]`. -/
theorem last_layer (σ h B Y : Term) : Hd 5 (kt B 1 ⬝ (S ⬝ σ ⬝ h) ⬝ Y)
    (on σ [B ⬝ (S ⬝ σ ⬝ h), h ⬝ (B ⬝ (S ⬝ σ ⬝ h)), Y, B ⬝ (S ⬝ σ ⬝ h) ⬝ (S ⬝ σ ⬝ h ⬝ (B ⬝ (S ⬝ σ ⬝ h))) ⬝ Y]) := .of_runH rfl

section
variable {σ : Term} {R : Nat → Nat → Term → Term → Prop}
/-- THE WALK WITH THE REMAINDER IN THE VISITOR: `k + 1` layers over any bottom `B`, visitor `V = S σ h`, kept `Y`:
exactly `k + 1` calls and `6 (k + 1)` steps to `B` on `[V, Y, h (B V) Y, …]`: the last call's junk is the remainder
fired on `B V` with `Y`. -/
theorem walk_rem (s : Sy σ S R) (B h Y : Term) (k : Nat) : ∃ l,
    R (k + 1) (6 * (k + 1)) (kt B (k + 1) ⬝ (S ⬝ σ ⬝ h) ⬝ Y)
      (on B ((S ⬝ σ ⬝ h) :: Y :: (h ⬝ (B ⬝ (S ⬝ σ ⬝ h)) ⬝ Y) :: l)) := by
  obtain ⟨l1, h1⟩ := JoinLoop.walk_gen s B h Y k 1
  rw [show 1 + k = k + 1 by omega] at h1
  have h2 := last_layer σ h B Y
  have h3 : Hd 1 (on S [B ⬝ (S ⬝ σ ⬝ h), h ⬝ (B ⬝ (S ⬝ σ ⬝ h)), Y])
      (on B [S ⬝ σ ⬝ h, Y, h ⬝ (B ⬝ (S ⬝ σ ⬝ h)) ⬝ Y]) := .of_runH rfl
  refine ⟨_ ++ l1, s.to (s.tr h1 (s.over (s.tr (s.hd h2)
    (s.tr (s.call _) (s.hd (over h3 [B ⬝ (S ⬝ σ ⬝ h) ⬝ (S ⬝ σ ⬝ h ⬝ (B ⬝ (S ⬝ σ ⬝ h))) ⬝ Y])))) l1)) (by omega) (by omega)⟩
end

/-- THE LAST JUNK, input not empty: `S (un P) a (B V) Y` on `r`: 5 steps to `B V` on `[S P (B V), a (B V), J, Y, r…]`:
the bottom is the visitor of the take, and meets the new handle first and the kept `Y` at place 3. -/
theorem junk_unit (P a B V Y : Term) (r : List Term) : Hd 5 (on (S ⬝ un P ⬝ a ⬝ (B ⬝ V) ⬝ Y) r)
    (on B (V :: nh P (B ⬝ V) :: a ⬝ (B ⬝ V) :: tj P (B ⬝ V) (a ⬝ (B ⬝ V)) :: Y :: r)) :=
  over (take_unit P a (B ⬝ V) Y) r
/-- THE LAST JUNK, input empty: `S M a (B V) Y` on `r`: 1 step to `M` on `[B V, a (B V), Y, r…]`. -/
theorem junk_empty (M a B V Y : Term) (r : List Term) : Hd 1 (on (S ⬝ M ⬝ a ⬝ (B ⬝ V) ⬝ Y) r)
    (on M (B ⬝ V :: a ⬝ (B ⬝ V) :: Y :: r)) := over (take_empty M a (B ⬝ V) Y) r

/-- FAILED DESIGN (bottom `S S`, kept `Y = S cc T`): from the bottom on `[V, Y, J0, r…]` with `J0 = h (B V) Y`,
`h = S (un P) a`, after 13 steps the NEW handle is fired on `a (B V)`: a second take with no walk and no write. -/
theorem ss_drain (P a V T : Term) (r : List Term) :
    let B := S ⬝ S
    let Y := S ⬝ cc ⬝ T
    let J0 := S ⬝ un P ⬝ a ⬝ (B ⬝ V) ⬝ Y
    let h' := nh P (B ⬝ V)
    Hd 13 (on B (V :: Y :: J0 :: r))
      (on h' (a ⬝ (B ⬝ V) :: V ⬝ h' ⬝ (a ⬝ (B ⬝ V)) :: tj P (B ⬝ V) (a ⬝ (B ⬝ V)) :: Y :: T ⬝ J0 :: V ⬝ Y ⬝ J0 ::
        T ⬝ J0 ⬝ (J0 ⬝ (T ⬝ J0)) ⬝ (V ⬝ Y ⬝ J0) :: r)) := by
  intro B Y J0 h'
  exact over (l := []) (.of_runH rfl) r

/-- FAILED DESIGN (`W = S h`): the junk `S h (B V) Y` at the head fires the remainder on the KEPT `Y`; for a tower `Y`
that is a walk of `Y` with the new handle as visitor (5 + 1 steps to `Y` on `[S P Y, a Y, J, B V Y, r…]`). -/
theorem sh_visitor (P a B V Y : Term) (r : List Term) : Hd 6 (on (S ⬝ (S ⬝ un P ⬝ a) ⬝ (B ⬝ V) ⬝ Y) r)
    (on Y (nh P Y :: a ⬝ Y :: tj P Y (a ⬝ Y) :: B ⬝ V ⬝ Y :: r)) := over (l := []) (.of_runH rfl) r

end MoveParts
