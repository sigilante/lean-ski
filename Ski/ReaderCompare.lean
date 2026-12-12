import Ski.JoinText
open Term HnfS

/-!
# The reader is the unbaked unit: the compare of a reader tower with a unit tower (UNIV-P4-FEEDBACK §257, §258)

Script: `notes/checks/univ/fb253a_usearch.py` (the one bounded enumeration of the allowance, for the write unit `U`; log
`logs/fb253a_usearch.log`).  No other script.  Notes: `notes/UNIV-P4-FEEDBACK.md` §258 (the lead).

THE IDENTITY (`rd_eq_un`, `rt_eq`, by `rfl`).  The join loop's reader `rd A = S cc (S A)` with `cc = S (S S)` is LITERALLY the
unbaked unit `un A = T3 (S A)` of `PausedCounter` (`T3 = S (S (S S)) = S cc`).  So a tower of readers `rt E k` is the unit tower
`tw E k`, and the suggested compare of a reader tower with a unit tower is `PausedCounter.cancel` with the made bottom `E` as the
exit and the input bottom `M`.  This module adds the EXACT handles (cancel has them existential), the place of a kept entry, and
the one-step rules in the suggested form.  (`rd` is not the join loop's LAYER: the layer is `S cc x = T3 x`.)
THE RULES, all terms, exact head steps (`Hd`: every term before the last has head `S`).
* `r1_take`: `rd A Q z` comes in 4 steps to `Q` on `[S A Q, z, …]`, for ANY `Q`.
* `r1_unit`: `rd A (un P) z`: 9 steps to `A` on `[h, un P h, z, …]`, `h = S P (S A (un P))`.
* `r1_handle`: `rd A (S (un P) a) z`: 10 steps to `A` on `[h, Q h, …]`, `Q = S (un P) a`, `h = S P (S A Q)`.
* `r1_bottom`: `rd A M z`: 4 steps to `M` on `[S A M, z, …]`.  `r1_bottom_handle`: `rd A (S M a) z`: 5 steps to `M` on
  `[S A (S M a), a (S A (S M a)), z, …]`.
THE HANDLE CHAIN `hh E M j b m` (after `j` layers, `b` made and `m` input units left): `hh 0 b m = tw M m` (the input itself),
`hh (j + 1) b m = S (tw M m) (S (tw E b) (hh j (b + 1) (m + 1)))`.
THE COMPARE (`walk`, `compare_le`, `compare_gt`), all `E`, `M`, `z`, all further arguments.
* `1 ≤ k ≤ n`: `tw E k (tw M n) z` comes after EXACTLY `10 k - 1` steps to `E` on `[hh k 0 (n - k), hh (k - 1) 1 (n - k + 1)
  (hh k 0 (n - k)), …]`: the first argument is `S (tw M (n - k)) (S E (hh (k - 1) 1 (n - k + 1)))`, a counter of count `n - k`
  on `M` with one handle (`hh_num`).
* `n < k`: after EXACTLY `10 n + 4` steps `M` is at the head on `[S (tw E (k - n - 1)) (hh n (k - n) 0), …]`, a counter of
  count `k - n - 1` on `E` with one handle (`gt_num`).  (`k = 0`: the term is `E (tw M n) z` itself.)
  The suggested numbers (§258): (1, 1) 9 steps and (2, 1) 14 steps are right; "9 k" is right only for `k = 1` (it is `10 k - 1`),
  "9 n + 5" is wrong (it is `10 n + 4`); these are `cancel`'s numbers.
* THE KEPT ENTRY DRIFTS (`walk_keep`, `compare_keep`): the entry `z` behind the input stands, when `E` arrives after `k = j + 1`
  layers, exactly `4 j` places behind `E`'s first two entries (stack place `4 k - 2`, counting from 0): FOUR places per layer
  after the first.  That no copy of it stands at a fixed place is NOT proved (a reading; sampled for small k only).
* `rd_not_made` (`WriteLaw.layer_spine`): `rd T` is the result of a positive number of head steps only if `T = cc`.
WHAT THIS IS NOT.  No loop, no round, no writer: Part 2 of the task after §258 (a loop that writes a reader layer and compares each round) is
NOT reached.  The only bounded enumeration (pure-`S` `U` up to 11 leaves with `U T Q z ⇒ Q X z …`, `X h ⇒ T h …`) found no
hit (6382 of the 23714 terms stopped at the cap, undecided).  `E` and `M` are arbitrary: "comes to the head" says something
only when their heads are not `S`; nothing is said after the arrival.  No marks and no calls here: pure `Hd` statements.  What
stands behind the stated entries is not described except where a list length is stated.
-/

namespace ReaderCompare
open PausedCounter (un tw Num)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)

/-- **The reader IS the unbaked unit.** -/
theorem rd_eq_un (A : Term) : JoinLoop.rd A = un A := rfl

/-- The reader tower: `k` readers over the made bottom `E`. -/
def rt (E : Term) : Nat → Term
  | 0 => E
  | k + 1 => JoinLoop.rd (rt E k)
/-- The reader tower is the unit tower. -/
theorem rt_eq (E : Term) : ∀ k, rt E k = tw E k
  | 0 => rfl
  | k + 1 => by show JoinLoop.rd (rt E k) = un (tw E k); rw [rt_eq E k]; rfl

/-- The handle chain: after `j` layers, `b` made and `m` input units left. -/
def hh (E M : Term) : Nat → Nat → Nat → Term
  | 0, _, m => tw M m
  | j + 1, b, m => S ⬝ tw M m ⬝ (S ⬝ tw E b ⬝ hh E M j (b + 1) (m + 1))
theorem r1_take (A Q z : Term) : ∃ l, Hd 4 (JoinLoop.rd A ⬝ Q ⬝ z) (on Q ((S ⬝ A ⬝ Q) :: z :: l)) := ⟨[_], .of_runH rfl⟩
theorem r1_unit (A P z : Term) : ∃ l, Hd 9 (JoinLoop.rd A ⬝ un P ⬝ z)
    (on A ((S ⬝ P ⬝ (S ⬝ A ⬝ un P)) :: (un P ⬝ (S ⬝ P ⬝ (S ⬝ A ⬝ un P))) :: z :: l)) := ⟨[_, _], .of_runH rfl⟩
theorem r1_handle (A P a z : Term) : ∃ l, Hd 10 (JoinLoop.rd A ⬝ (S ⬝ un P ⬝ a) ⬝ z)
    (on A ((S ⬝ P ⬝ (S ⬝ A ⬝ (S ⬝ un P ⬝ a))) :: (S ⬝ un P ⬝ a ⬝ (S ⬝ P ⬝ (S ⬝ A ⬝ (S ⬝ un P ⬝ a)))) :: l)) := ⟨[_, _, _, _], .of_runH rfl⟩
theorem r1_bottom (A M z : Term) : ∃ l, Hd 4 (JoinLoop.rd A ⬝ M ⬝ z) (on M ((S ⬝ A ⬝ M) :: z :: l)) := ⟨[_], .of_runH rfl⟩
theorem r1_bottom_handle (A M a z : Term) : ∃ l, Hd 5 (JoinLoop.rd A ⬝ (S ⬝ M ⬝ a) ⬝ z)
    (on M ((S ⬝ A ⬝ (S ⬝ M ⬝ a)) :: (a ⬝ (S ⬝ A ⬝ (S ⬝ M ⬝ a))) :: z :: l)) := ⟨[_], .of_runH rfl⟩


/-- The lockstep walk: `j + 1` layers of each, `10 j + 9` steps. -/
theorem walk (E M : Term) : ∀ (j b m : Nat) (z : Term), ∃ l,
    Hd (10 * j + 9) (tw E (b + j + 1) ⬝ tw M (m + j + 1) ⬝ z)
      (on (tw E b) (hh E M (j + 1) b m :: (hh E M j (b + 1) (m + 1) ⬝ hh E M (j + 1) b m) :: l))
  | 0, b, m, z => by
    obtain ⟨l, h⟩ := r1_unit (tw E b) (tw M m) z
    exact ⟨_, h⟩
  | j + 1, b, m, z => by
    obtain ⟨l1, h1⟩ := walk E M j (b + 1) (m + 1) z
    obtain ⟨l2, h2⟩ := r1_handle (tw E b) (tw M m) (S ⬝ tw E (b + 1) ⬝ hh E M j (b + 2) (m + 2)) (hh E M j (b + 1 + 1) (m + 1 + 1) ⬝ hh E M (j + 1) (b + 1) (m + 1))
    have e1 : b + (j + 1) + 1 = b + 1 + j + 1 := by omega
    have e2 : m + (j + 1) + 1 = m + 1 + j + 1 := by omega
    rw [e1, e2]
    refine ⟨l2 ++ l1, (h1.trans (over h2 l1)).cast (by omega)⟩

/-- **THE COMPARE, made ≤ input.** -/
theorem compare_le (E M z : Term) {k n : Nat} (hk : 1 ≤ k) (hn : k ≤ n) : ∃ l, ∀ r,
    Hd (10 * k - 1) (on (tw E k ⬝ tw M n ⬝ z) r)
      (on E (hh E M k 0 (n - k) :: (hh E M (k - 1) 1 (n - k + 1) ⬝ hh E M k 0 (n - k)) :: (l ++ r))) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + j + 1 := ⟨n - (j + 1), by omega⟩
  obtain ⟨l, h⟩ := walk E M j 0 m z
  rw [show 0 + j + 1 = j + 1 by omega] at h
  rw [show m + j + 1 - (j + 1) = m by omega, show j + 1 - 1 = j by omega, show 10 * (j + 1) - 1 = 10 * j + 9 by omega,
    show m + 1 = m + 1 from rfl]
  exact ⟨l, fun r => over h r⟩

/-- **THE COMPARE, made > input.** -/
theorem compare_gt (E M z : Term) {k n : Nat} (hn : n < k) : ∃ l, ∀ r,
    Hd (10 * n + 4) (on (tw E k ⬝ tw M n ⬝ z) r)
      (on M ((S ⬝ tw E (k - n - 1) ⬝ hh E M n (k - n) 0) :: (l ++ r))) := by
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 + n := ⟨k - n - 1, by omega⟩
  rw [show b + 1 + n - n - 1 = b by omega, show b + 1 + n - n = b + 1 by omega]
  cases n with
  | zero =>
    obtain ⟨l, h⟩ := r1_bottom (tw E b) M z
    exact ⟨z :: l, fun r => over h r⟩
  | succ j =>
    obtain ⟨l1, h1⟩ := walk E M j (b + 1) 0 z
    obtain ⟨l2, h2⟩ := r1_bottom_handle (tw E b) M (S ⬝ tw E (b + 1) ⬝ hh E M j (b + 1 + 1) (0 + 1)) (hh E M j (b + 1 + 1) (0 + 1) ⬝ hh E M (j + 1) (b + 1) 0)
    rw [Nat.zero_add] at h1
    rw [show b + 1 + (j + 1) = b + 1 + j + 1 by omega]
    exact ⟨_, fun r => over ((h1.trans (over h2 l1)).cast (by omega)) r⟩


/-- Every unit tower is a counter (`PausedCounter.Num`) of its height with no handle. -/
theorem tw_num (M : Term) : ∀ m, Num M m 0 (tw M m)
  | 0 => .zero
  | m + 1 => .unit (tw_num M m)
/-- The handle that `E` receives is a counter of count `m` on `M` with one handle. -/
theorem hh_num (E M : Term) (j b m : Nat) : Num M m 1 (hh E M (j + 1) b m) := .hand _ (tw_num M m)
/-- The term that `M` receives is a counter of count `b` on `E` with one handle. -/
theorem gt_num (E x : Term) (b : Nat) : Num E b 1 (S ⬝ tw E b ⬝ x) := .hand _ (tw_num E b)

/-- The reader `rd T` is the result of a positive number of head steps only if `T = cc` (`WriteLaw.layer_spine`). -/
theorem rd_not_made {n : Nat} {t T : Term} (hT : T ≠ KeepWalk.cc) : ¬ Hd (n + 1) t (JoinLoop.rd T) :=
  fun h => hT (WriteLaw.layer_spine h).symm


/-! ## Where a kept entry goes: four places per layer -/

theorem r1_unit_full (A P z : Term) : ∃ x y, Hd 9 (JoinLoop.rd A ⬝ un P ⬝ z)
    (on A [S ⬝ P ⬝ (S ⬝ A ⬝ un P), un P ⬝ (S ⬝ P ⬝ (S ⬝ A ⬝ un P)), z, x, y]) := ⟨_, _, .of_runH rfl⟩
theorem r1_handle_full (A P a w : Term) : ∃ x₁ x₂ x₃, Hd 10 (JoinLoop.rd A ⬝ (S ⬝ un P ⬝ a) ⬝ w)
    (on A [S ⬝ P ⬝ (S ⬝ A ⬝ (S ⬝ un P ⬝ a)), S ⬝ un P ⬝ a ⬝ (S ⬝ P ⬝ (S ⬝ A ⬝ (S ⬝ un P ⬝ a))), x₁, x₂, w, x₃]) :=
  ⟨_, _, _, .of_runH rfl⟩

/-- The entry `z` behind the input: after `j + 1` layers it stands `4 j` places behind the first two entries. -/
theorem walk_keep (E M : Term) : ∀ (j b m : Nat) (z : Term), ∃ l₁ l₂, l₁.length = 4 * j ∧
    Hd (10 * j + 9) (tw E (b + j + 1) ⬝ tw M (m + j + 1) ⬝ z)
      (on (tw E b) (hh E M (j + 1) b m :: (hh E M j (b + 1) (m + 1) ⬝ hh E M (j + 1) b m) :: (l₁ ++ z :: l₂)))
  | 0, b, m, z => by
    obtain ⟨x, y, h⟩ := r1_unit_full (tw E b) (tw M m) z
    exact ⟨[], [x, y], rfl, h⟩
  | j + 1, b, m, z => by
    obtain ⟨l₁, l₂, hl, h1⟩ := walk_keep E M j (b + 1) (m + 1) z
    obtain ⟨x₁, x₂, x₃, h2⟩ := r1_handle_full (tw E b) (tw M m) (S ⬝ tw E (b + 1) ⬝ hh E M j (b + 2) (m + 2))
      (hh E M j (b + 1 + 1) (m + 1 + 1) ⬝ hh E M (j + 1) (b + 1) (m + 1))
    have e1 : b + (j + 1) + 1 = b + 1 + j + 1 := by omega
    have e2 : m + (j + 1) + 1 = m + 1 + j + 1 := by omega
    rw [e1, e2]
    refine ⟨[x₁, x₂, hh E M j (b + 1 + 1) (m + 1 + 1) ⬝ hh E M (j + 1) (b + 1) (m + 1), x₃] ++ l₁, l₂,
      by simp [hl]; omega, ?_⟩
    have h3 := (h1.trans (over (l := []) h2 (l₁ ++ z :: l₂))).cast (show 10 * j + 9 + 10 = 10 * (j + 1) + 9 by omega)
    exact h3


/-- **THE COMPARE with the kept entry**, made `j + 1` ≤ input `m + j + 1`: `E` at the head after `10 j + 9` steps; the entry `z`
that stood behind the input stands `4 j` places behind `E`'s first two entries. -/
theorem compare_keep (E M z : Term) (j m : Nat) : ∃ l₁ l₂, l₁.length = 4 * j ∧ ∀ r,
    Hd (10 * j + 9) (on (tw E (j + 1) ⬝ tw M (m + j + 1) ⬝ z) r)
      (on E (hh E M (j + 1) 0 m :: (hh E M j 1 (m + 1) ⬝ hh E M (j + 1) 0 m) :: (l₁ ++ z :: (l₂ ++ r)))) := by
  obtain ⟨l₁, l₂, hl, h⟩ := walk_keep E M j 0 m z
  rw [show 0 + j + 1 = j + 1 by omega] at h
  refine ⟨l₁, l₂, hl, fun r => ?_⟩
  have h2 := over h r
  have e : ∀ (a b : Term), (a :: b :: (l₁ ++ z :: l₂)) ++ r = a :: b :: (l₁ ++ z :: (l₂ ++ r)) := by intro a b; simp
  rw [e] at h2
  exact h2

end ReaderCompare
