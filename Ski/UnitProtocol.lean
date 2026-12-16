import Ski.FreeInput
open Term HnfS

/-!
# UnitProtocol: the unit of a driver tower reduced to one routing spec (Goal E)

NOT a unit and NOT a loop: a CONDITIONAL theorem.  The unit is `S S b` (`b` holds the next unit), the count
travels as the plain item `σ = S T`, the input as the item `su = S U`.

PROVED (`S`-only head steps `Hd`).
* `entry1` (7 steps): `S S b σ su` with `σ = S (un T0)` comes to `b` at the head on
  `[σ, su, S T0 a, su a, …]`, `a = b σ su`: the count fires the slot `a` on the handle `S T0 a` (a handle on `T0`,
  the count tower with its outer unit unwrapped) and on `su a` (a handle on the input with slot `a`).
* `fire1` (1 step): `S T0 a z ν` comes to `T0 z (a z)` on `ν`: `SlotLaw`'s start when `z` is the input handle.
* `entry2` (7 steps): `xv Q ⬝ (S (un P0) s) ⬝ ν` comes to `ν` at the head: the transparent junk term hands the
  input rest to `ν`, which is fired as its visitor.
* **`round_of_spec`**: let `σ = S (tw S (k + 1))`, `su = S (tw P n)`, `1 ≤ k < n`, `3 ≤ n`, and let `ν` be any
  term.  IF `b` satisfies the routing spec `Spec b σ su ν`: for all `A`, `B`, `r`, the term `b σ su A B` on `r`
  reaches `A B ν` on `l ++ r` for some `l` (it hands its fourth argument the fifth, with `ν` behind),
  THEN `S S b σ su` reaches `ν` at the head.  On the way `tw S k` is compared with the input by
  `SlotLaw.slot_law` with slot `b σ su`; `b` is entered twice, once on the two handles and once on the junk.
  With `ν = x σ⁺ su` (`x` the next unit, `σ⁺` the next count) this is one round of a driver tower.
  Step counts are NOT exported (the spec's are existential).

NOT PROVED.  No `b` satisfying `Spec` is given: not for `ν = x (S (tw S (k + 2))) su`, not for any `ν`.  By hand
(`notes/P3-E-endless-search.md`, third pass; NOT proved) the state `S S M A B` of the natural route
`S S M A B → S A (M A) B → A B (M A B)` is a step result only if `M = β S` (`UnitLaw.twin_pair`, given that `B` is
last), and the regress from there is a hand argument.  `SpecBound.needs_copy` proves only that `B` must be copied
first.  LATER (`Ski/FifthArg.lean`): `no_spec`: `Spec` is FALSE whenever `b σ` and `su` hold no `I` and are not
chains (it fails at `A = K`, `B = I`); `no_round_spec`: so `round_of_spec` is vacuous for `b`, `P` without `I`.
A unit that routes only at the two pairs `A`, `B` used below is not excluded by that.  `round_of_spec` uses `Spec`
at two instances only.
With `K` a `b` is easy (`K` drops and reorders); that is not proved here either.  Nothing about universality.
-/

namespace UnitProtocol
open PausedCounter (un tw)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open SlotLaw (xv)

theorem entry1 (b T0 su : Term) : ∃ j,
    Hd 7 (S ⬝ S ⬝ b ⬝ (S ⬝ un T0) ⬝ su)
      (on b [S ⬝ un T0, su, S ⬝ T0 ⬝ (b ⬝ (S ⬝ un T0) ⬝ su), su ⬝ (b ⬝ (S ⬝ un T0) ⬝ su), j]) :=
  ⟨_, .of_runH rfl⟩

theorem fire1 (T a z ν : Term) : Hd 1 (S ⬝ T ⬝ a ⬝ z ⬝ ν) (on (T ⬝ z ⬝ (a ⬝ z)) [ν]) := .of_runH rfl

theorem entry2 (Q P0 s ν : Term) : ∃ j1 j2 j3 j4,
    Hd 7 (xv Q ⬝ (S ⬝ un P0 ⬝ s) ⬝ ν) (on ν [j1, j2, j3, j4]) :=
  ⟨_, _, _, _, .of_runH rfl⟩

/-- The routing spec for `b`: it hands its fourth argument the fifth, with `ν` behind; the rest is kept. -/
def Spec (b σ su ν : Term) : Prop :=
  ∀ A B r, ∃ c l, Hd c (on (b ⬝ σ ⬝ su ⬝ A ⬝ B) r) (on (A ⬝ B ⬝ ν) (l ++ r))

/-- **A unit round from the routing spec** (conditional). -/
theorem round_of_spec (b P ν : Term) {k n : Nat} (hk : 1 ≤ k) (hn : k < n) (h3 : 3 ≤ n)
    (spec : Spec b (S ⬝ tw S (k + 1)) (S ⬝ tw P n) ν) :
    ∃ c l, Hd c (S ⬝ S ⬝ b ⬝ (S ⬝ tw S (k + 1)) ⬝ (S ⬝ tw P n)) (on ν l) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  let σ := S ⬝ tw S (k + 1)
  let su := S ⬝ tw P (m + 3)
  let a := b ⬝ σ ⬝ su
  obtain ⟨j, h1⟩ := entry1 b (tw S k) su
  obtain ⟨c2, l2, h2⟩ := spec (S ⬝ tw S k ⬝ a) (su ⬝ a) [j]
  have h3' := over (fire1 (tw S k) a (su ⬝ a) ν) (l2 ++ [j])
  obtain ⟨Q, l4, h4⟩ := SlotLaw.slot_law P a (a ⬝ (su ⬝ a)) hk hn
  have h4' := h4 ([ν] ++ (l2 ++ [j]))
  obtain ⟨c5, l5, h5⟩ := spec (xv Q) (S ⬝ tw P (m + 3 - 2) ⬝ (a ⬝ xv Q))
    (xv Q ⬝ (a ⬝ xv Q) :: (l4 ++ ([ν] ++ (l2 ++ [j]))))
  obtain ⟨j1, j2, j3, j4, h6⟩ := entry2 Q (tw P m) (a ⬝ xv Q) ν
  have h6' := over h6 (l5 ++ (xv Q ⬝ (a ⬝ xv Q) :: (l4 ++ ([ν] ++ (l2 ++ [j])))))
  exact ⟨_, _, ((((h1.trans h2).trans h3').trans h4').trans h5).trans h6'⟩

end UnitProtocol
