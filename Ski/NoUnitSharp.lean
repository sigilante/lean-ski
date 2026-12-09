import Ski.UnitShapes
import Ski.UnitMaker
open Term HnfS

/-!
# `no_unit` is sharp: a unit with the way back in `Y` AND in `Q` occurs in the run of `X K I` (UNIV-P4-FEEDBACK §212, §216)

`UnitShapes.no_unit`: in the head run of `X K I` (`X` over `S`, no further arguments, up to the first term headed by a mark) no subterm `S (T3 Y) (S Q)` has the way back `K` in `Y` and `Q` FREE of `K`.

HERE: the hypothesis "`Q` free of the way back" cannot be dropped.  With `X = pb`, the builder of `UnitMaker`, the run of `pb K I` reaches after 12 steps the term `nu K` on arguments, and `nu K = S (T3 (S K)) (S (gw K))` has the shape `S (T3 Y) (S Q)` with `Y = S K` and `Q = gw K`, and the way back `K` is in `Y` and ALSO in `Q` (`no_unit_sharp`).  This is `UnitMaker.build_fires` with `W := K`, `e := I`; `build_fires` holds for all terms.
8 steps later the unit has called the mark on its handle: the FIRST arrival of a mark in that run is `K` at step 20, on the handle `hw K`, which holds the unit `nu K` (`sharp_arrival`, from `UnitMaker.build_run`).

Within the setting of `no_unit` (the same form of start, the same phase: before any mark is at the head) the hypothesis "`Q` free of `K`" is shown to be NEEDED: a unit occurs that meets every other hypothesis of `no_unit` and differs from the excluded class only in that its rest `Q` also holds the way back.  Nothing here says that this is the nearest such statement in any defined sense; the hypothesis "`K` in `Y`" is not tested here; only the one witness `X = pb` is given.

WHAT THIS IS NOT.
* The unit is made from the FIRST entry `K` alone.  The second entry `I` (the counter, in the order (A, H) = (K, I)) plays no part in it: `nu K` holds no `I`.  So it is NOT a unit over the counter.
* Nothing is said for the other assignment of the roles (`UnitShapes.no_unit_rev`).
* Nothing is said after the arrival of the mark at step 20.
-/

namespace NoUnitSharp
open MonoRank GrowthWall PausedCounter UnitMaker
open ParityStack (Hd)
open SteeredLoop (on)
open Launch (T3)

/-- **`no_unit` IS SHARP.**  `pb` is over `S`.  The head run of `pb K I` reaches, after exactly 12 steps, a term `v` that is `nu K` on arguments; every term before `v` has head `S` (that is `Hd`), and `v` itself has head `S` too, so no mark has been at the head.  `nu K` is `S (T3 Y) (S Q)` with `Y = S K` and `Q = gw K`; `K` occurs in `Y` and ALSO in `Q` (`Q` is not free of `K`); and this unit-shaped term occurs in `v`.  By `UnitShapes.no_unit` that is impossible when `Q` is free of `K`. -/
theorem no_unit_sharp : PureS pb ∧
    (∃ v l, Hd 12 (pb ⬝ K ⬝ I) v ∧ v = on (nu K) ((S ⬝ S ⬝ nu K) :: l) ∧ ParityReader.hdS v = true ∧ Occ (S ⬝ (T3 ⬝ (S ⬝ K)) ⬝ (S ⬝ gw K)) v) ∧
    nu K = S ⬝ (T3 ⬝ (S ⬝ K)) ⬝ (S ⬝ gw K) ∧ Occ K (S ⬝ K) ∧ Occ K (gw K) ∧ ¬ KF (gw K) := by
  have hg : Occ K (gw K) := .right (.right (.right .refl))
  obtain ⟨l, h⟩ := build_fires K I
  exact ⟨pb_pure, ⟨_, l, h, rfl, (ReturnBase.hdS_eq _ _).trans rfl, occ_base _ (nu K)⟩, rfl, .right .refl, hg, fun hk => hk hg⟩
/-- **The first arrival of a mark in that run**: after exactly 20 steps `K` is at the head, on the handle `hw K`, which holds the unit `nu K`.  (`Hd` passes only terms with head `S`, so this is the first term whose head is a mark.) -/
theorem sharp_arrival : (∃ l, Hd 20 (pb ⬝ K ⬝ I) (on K (hw K :: l))) ∧ Occ (nu K) (hw K) :=
  ⟨build_run K I, .right (.right .refl)⟩
/-- The unit holds no `I`: the second entry plays no part in it. -/
theorem unit_no_I : ¬ Occ I (nu K) := by
  unfold nu uz gw T3
  intro h
  repeat (first | cases h | (rename_i h; cases h))
end NoUnitSharp
