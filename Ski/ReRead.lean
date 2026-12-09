import Ski.UpThenDown
open Term HnfS

/-!
# The mark-free countdown from two marks, and the re-read loop (UNIV-P4-FEEDBACK §234)

Script for (1b): `notes/checks/univ/fb244_reread.py` (registered prediction, held at the first run, n = 1..6, five passes).
Built on `UpThenDown` (`mt`, `dv`, `walk_run`, `bottom_run`, `ud_walk`); the text is `sg = S S S`, `K` marks it.

(1a) THE MARK-FREE COUNTDOWN.  Start `K (mt M n (dv K M n)) d`, `dv K M n = S K (mt M n)`: the tower `mt M n` (`n` layers
`S sg ·` on the bottom `M`) applied to the visitor that holds the mark once and the same tower.
* `countdown2`: for every `M`, `d`, `n`: exactly `n + 1` calls, then `M` at the head after exactly `6 n + 2` steps, first
  argument `dv K M n`.  `countdown2_at`: for `i ≤ n`, after exactly `i` calls and `6 i` steps the mark is at the head on
  `mt M (n - i) (dv K M n)`.  `countdown2_all`, `countdown2_at_all`: for `M` whose head is neither `S` nor the mark, no marked
  run has more calls or steps, and every arrival of the mark has `q ≤ n` calls and exactly `6 q` steps (numbers only).
  `countdown2_pure`, `countdown2_pure_at`: the pure run (`sg` for the mark) at the same steps: `M` at the head with first argument
  `dv sg M n`; `sg` on `mt M (n - i) (dv sg M n)`.  `countdown2_marks`: for `M`, `d` mark-free the start holds the mark exactly
  TWICE for every `n` (head, visitor) and `mt M n` holds none.
(1b) THE RE-READ LOOP.  `T = mt sg n`: the bottom is an UNMARKED copy of the text.  Visitors `vs K T 0 = S K T = dv K sg n`
(`vs_zero`), `vs K T (k + 1) = sg (vs K T k)`.  Start `K (T (vs K T 0)) d`.  Steps before pass `k`: `st n 0 = 0`,
`st n (k + 1) = st n k + n (6 + 2 k) + 5 + 2 k`, closed form `st n k = k ((n + 1) k + 5 n + 4)` (`st_eq`).
* `reread` (`n ≥ 1`): for every `d`, pass `k` and `i ≤ n`: after exactly `k (n + 1) + i` calls and `st n k + i (6 + 2 k)` steps
  the mark is at the head on `mt sg (n - i) (vs K T k)`.  `reread_pass`: from the arrival on `T (vs K T k)`, WHATEVER stands
  second, exactly `n + 1` calls and `n (6 + 2 k) + 5 + 2 k` steps to the arrival on `T (vs K T (k + 1))` with second argument
  `T (T (vs K T (k + 1)))`.  `reread_all`: every arrival of the mark has these numbers for one pair `(k, i)`, `i ≤ n`, and for no
  other (`rr_cover`, `rr_unique`), so pass `k` makes exactly `n + 1` calls.  `reread_endless`: a marked run with `q + 1` calls
  for every `q`.  `reread_never`: no marked run from the start ends at a term whose head is neither `S` nor the mark.
  `reread_pure`: the pure run at the same steps, `sg` at the head on `mt sg (n - i) (vs sg T k)` (head and first argument only).
  `reread_marks`: for `d` mark-free the start holds the mark exactly TWICE for every `n`, `T` none, every `vs K T k` once.
* `n = 0` is EXCLUDED from these by the hypothesis `1 ≤ n`.  What `n = 0` does (`reread_zero`): one call and 5 steps, then the
  mark is on `[d, sg d]`: the second pass reads `d`, so (a reading, not a theorem) the loop depends on `d`.

WHAT THIS IS NOT.
* Nothing is moved, decremented or built except the visitor's wrapper (`vs (k + 1) = sg (vs k)`); the tower `T` read in every
  pass is the same term.  The pass number shows only in the visitor's depth and in the steps (`6 + 2 k` per layer).
* (1b) has no exit.  (1a) has an exit, but its tower is in the start: it is a countdown of a mark-free INPUT, not of a count
  made in the run.
* The list behind the first argument is not described (in (1a) and (1b) the second argument is stated only where the
  theorem says so: `reread_pass`, `reread_zero`).
* Which copy of the mark each call uses is not stated.  The start holds the mark twice, but the layer heads and the
  re-read bottom are unmarked copies of the text `sg` itself: `2 n` of them in `countdown2`'s start (`n` in each of the two
  copies of `mt M n`, for `M`, `d` without `sg`), `2 (n + 1)` in the re-read's (the bottom too) (`ReReadText.old_counts`).
  In both runs a layer head `sg` comes to the head, unmarked, at every layer walked (in (1b) the bottom `sg` at the end of
  every pass), and that is not counted as a call.  `ReReadText` removes them as copies of the TEXT (the `sg` layer heads stay): it proves the same runs, with the same arrivals and steps, for the text
  `tx = S S (S S)`, which occurs in neither tower (the layers and the bottom keep `sg`, which is then not the text).  Note also
  that `StackStop.stops` already has one mark for every `k`, with a text (`rx I`) that holds the exit atom `I`.
* For the pure run only the head and the first argument at the given steps are stated; the marked run is not shown to map
  into it here.
* Nothing about machines or universality.
-/

namespace ReRead
open PausedCounter (sg Sy sy_marks sy_pure)
open ParityReader (hdS hdK)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open SelfStop (Run)
open UpThenDown (mt dv walk_run bottom_run ud_walk)

/-! ## (1a) The mark-free countdown from two marks -/

theorem mt_add (M : Term) (j : Nat) : ∀ i, mt M (j + i) = mt (mt M j) i
  | 0 => rfl
  | i + 1 => by show S ⬝ sg ⬝ mt M (j + i) = S ⬝ sg ⬝ mt (mt M j) i; rw [mt_add M j i]

section
variable {σ : Term} {R : Nat → Nat → Term → Term → Prop}

/-- Arrival `i ≤ n` of the walk: after `i` calls and `6 i` steps the text is on `mt M (n - i) V`, `V = S σ w`. -/
theorem cd_at (s : Sy σ sg R) (M w d : Term) {n i : Nat} (hi : i ≤ n) :
    ∃ z l, R i (6 * i) (σ ⬝ (mt M n ⬝ (S ⬝ σ ⬝ w)) ⬝ d) (on (σ ⬝ (mt M (n - i) ⬝ (S ⬝ σ ⬝ w)) ⬝ z) l) := by
  have e : mt M n = mt (mt M (n - i)) i := by rw [← mt_add, Nat.sub_add_cancel hi]
  rw [e]
  exact ud_walk s (mt M (n - i)) w i d

/-- The end: `n + 1` calls, `6 n + 2` steps, then `M` at the head with first argument `V = S σ w`. -/
theorem cd_end (s : Sy σ sg R) (M w d : Term) (n : Nat) :
    ∃ l, R (n + 1) (6 * n + 2) (σ ⬝ (mt M n ⬝ (S ⬝ σ ⬝ w)) ⬝ d) (on M ((S ⬝ σ ⬝ w) :: l)) := by
  obtain ⟨B', l, h⟩ := ud_walk s M w n d
  obtain ⟨l', h1⟩ := bottom_run M (S ⬝ σ ⬝ w) B'
  exact ⟨_, s.to (s.tr h (s.tr (s.call ((M ⬝ (S ⬝ σ ⬝ w)) :: B' :: l)) (s.hd (over h1 l)))) (by omega) (by omega)⟩
end

/-- **THE MARK-FREE COUNTDOWN FROM TWO MARKS.**  `K` marks the text `sg = S S S`.  For every bottom `M`, every `d`, every `n`
and all further arguments: the run of `K (mt M n (dv K M n))` on `d` makes exactly `n + 1` calls and then `M` is at the head
after exactly `6 n + 2` steps, with first argument `dv K M n = S K (mt M n)`. -/
theorem countdown2 (M d : Term) (n : Nat) : ∃ l, ∀ r, Run sg (n + 1) (6 * n + 2) (on (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) r)
    (on M (dv K M n :: (l ++ r))) :=
  let ⟨l, h⟩ := cd_end (sy_marks sg) M (mt M n) d n
  ⟨l, fun r => (sy_marks sg).over (l := dv K M n :: l) h r⟩

/-- **Arrival `i ≤ n`**: after exactly `i` calls and `6 i` steps the mark is at the head on `mt M (n - i) (dv K M n)`. -/
theorem countdown2_at (M d : Term) {n i : Nat} (hi : i ≤ n) : ∃ z l, ∀ r, Run sg i (6 * i) (on (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) r)
    (on (K ⬝ (mt M (n - i) ⬝ dv K M n) ⬝ z) (l ++ r)) :=
  let ⟨z, l, h⟩ := cd_at (sy_marks sg) M (mt M n) d hi
  ⟨z, l, fun r => (sy_marks sg).over h r⟩

/-- The same run with the text `sg` itself for the mark: the same steps, the same end. -/
theorem countdown2_pure (M d : Term) (n : Nat) : ∃ l, ∀ r, Hd (6 * n + 2) (on (sg ⬝ (mt M n ⬝ dv sg M n) ⬝ d) r)
    (on M (dv sg M n :: (l ++ r))) :=
  let ⟨l, h⟩ := cd_end (sy_pure sg) M (mt M n) d n
  ⟨l, fun r => over (l := dv sg M n :: l) h r⟩

/-- Arrival `i ≤ n` of the pure run: `sg` at the head on `mt M (n - i) (dv sg M n)` after `6 i` steps. -/
theorem countdown2_pure_at (M d : Term) {n i : Nat} (hi : i ≤ n) : ∃ z l, ∀ r, Hd (6 * i) (on (sg ⬝ (mt M n ⬝ dv sg M n) ⬝ d) r)
    (on (sg ⬝ (mt M (n - i) ⬝ dv sg M n) ⬝ z) (l ++ r)) :=
  let ⟨z, l, h⟩ := cd_at (sy_pure sg) M (mt M n) d hi
  ⟨z, l, fun r => over h r⟩

/-- For a bottom whose head is neither `S` nor the mark: no marked run has more calls or steps. -/
theorem countdown2_all {M : Term} (hs : hdS M = false) (hk : hdK M = false) (d : Term) (n : Nat) {q m : Nat} {v : Term}
    (h : Run sg q m (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) v) : q ≤ n + 1 ∧ m ≤ 6 * n + 2 := by
  obtain ⟨l, h1⟩ := countdown2 M d n
  exact (h1 []).stuck ((ReturnBase.hdS_eq _ _).trans hs) ((ReturnBase.hdK_eq _ _).trans hk) h

/-- **Every arrival is one of these**: for such a bottom, a marked run that ends with the mark at the head has `q ≤ n` calls
and exactly `6 q` steps. -/
theorem countdown2_at_all {M : Term} (hs : hdS M = false) (hkM : hdK M = false) (d : Term) (n : Nat) {q m : Nat} {v : Term}
    (h : Run sg q m (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) v) (hk : hdK v = true) : q ≤ n ∧ m = 6 * q := by
  have hq : q ≤ n := Nat.le_of_succ_le_succ (countdown2_all hs hkM d n (h.next hk)).1
  refine ⟨hq, ?_⟩
  obtain ⟨z, l, h2⟩ := countdown2_at M d hq
  exact Nat.le_antisymm (h.le ((h2 []).next ((ReturnBase.hdK_eq _ _).trans rfl)) (Nat.lt_succ_self q))
    ((h2 []).le (h.next hk) (Nat.lt_succ_self q))

theorem mt_nK {M : Term} (hM : Race.nK M = 0) : ∀ j, Race.nK (mt M j) = 0
  | 0 => hM
  | j + 1 => by show 0 + (0 + (0 + 0 + 0)) + Race.nK (mt M j) = 0; rw [mt_nK hM j]

/-- **Two marks, for every `n`**: for `M`, `d` mark-free, the start holds the mark exactly twice (the head and the visitor)
and the tower `mt M n` holds none. -/
theorem countdown2_marks {M d : Term} (hM : Race.nK M = 0) (hd : Race.nK d = 0) (n : Nat) :
    Race.nK (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) = 2 ∧ Race.nK (mt M n) = 0 := by
  refine ⟨?_, mt_nK hM n⟩
  show 1 + (Race.nK (mt M n) + (0 + 1 + Race.nK (mt M n))) + Race.nK d = 2
  rw [mt_nK hM n, hd]

/-! ## (1b) The re-read loop -/

/-- The visitor of pass `k`: `S σ T` wrapped in `k` copies of the text. -/
def vs (σ T : Term) : Nat → Term
  | 0 => S ⬝ σ ⬝ T
  | k + 1 => sg ⬝ vs σ T k
theorem vs_zero (n : Nat) : vs K (mt sg n) 0 = dv K sg n := rfl

/-- Unwrapping: `vs σ T k a b` comes in `2 k + 1` steps to `σ a (T a)`. -/
theorem unwrap (σ T : Term) : ∀ k a b, ∃ l, Hd (2 * k + 1) (vs σ T k ⬝ a ⬝ b) (on (σ ⬝ a ⬝ (T ⬝ a)) l)
  | 0, a, b => ⟨[b], .of_runH rfl⟩
  | k + 1, a, b => by
    obtain ⟨l, h⟩ := unwrap σ T k a (S ⬝ vs σ T k ⬝ a)
    have h0 : Hd 2 (sg ⬝ vs σ T k ⬝ a ⬝ b) (on (vs σ T k ⬝ a ⬝ (S ⬝ vs σ T k ⬝ a)) [b]) := .of_runH rfl
    have h2 := h0.trans (over h [b])
    rw [show 2 + (2 * k + 1) = 2 * (k + 1) + 1 by omega] at h2
    exact ⟨_, h2⟩

/-- One layer down in pass `k`: the text on `[S sg x (vs k), B]` comes in `6 + 2 k` steps to `σ` on `[x (vs k), T (x (vs k))]`. -/
theorem step_run (σ T x B : Term) (k : Nat) : ∃ l, Hd (6 + 2 * k) (sg ⬝ (S ⬝ sg ⬝ x ⬝ vs σ T k) ⬝ B)
    (on (σ ⬝ (x ⬝ vs σ T k) ⬝ (T ⬝ (x ⬝ vs σ T k))) l) := by
  have h0 : Hd 5 (sg ⬝ (S ⬝ sg ⬝ x ⬝ vs σ T k) ⬝ B)
      (on (vs σ T k ⬝ (x ⬝ vs σ T k) ⬝ (S ⬝ vs σ T k ⬝ (x ⬝ vs σ T k))) [B, S ⬝ (S ⬝ sg ⬝ x ⬝ vs σ T k) ⬝ B]) := .of_runH rfl
  obtain ⟨l, h⟩ := unwrap σ T k (x ⬝ vs σ T k) (S ⬝ vs σ T k ⬝ (x ⬝ vs σ T k))
  have h2 := h0.trans (over h _)
  rw [show 5 + (2 * k + 1) = 6 + 2 * k by omega] at h2
  exact ⟨_, h2⟩

/-- The re-read bottom in pass `k`: the text on `[sg (vs k), B]` comes in `5 + 2 k` steps to `σ` on `[B, T B]`. -/
theorem reread_run (σ T B : Term) (k : Nat) : ∃ l, Hd (5 + 2 * k) (sg ⬝ (sg ⬝ vs σ T k) ⬝ B) (on (σ ⬝ B ⬝ (T ⬝ B)) l) := by
  have h0 : Hd 4 (sg ⬝ (sg ⬝ vs σ T k) ⬝ B) (on (vs σ T k ⬝ B ⬝ (S ⬝ vs σ T k ⬝ B)) [S ⬝ (sg ⬝ vs σ T k) ⬝ B]) := .of_runH rfl
  obtain ⟨l, h⟩ := unwrap σ T k B (S ⬝ vs σ T k ⬝ B)
  have h2 := h0.trans (over h _)
  rw [show 4 + (2 * k + 1) = 5 + 2 * k by omega] at h2
  exact ⟨_, h2⟩

/-- The steps before pass `k`. -/
def st (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => st n k + (n * (6 + 2 * k) + (5 + 2 * k))

theorem st_step (n k : Nat) : k * ((n + 1) * k + 5 * n + 4) + (n * (6 + 2 * k) + (5 + 2 * k)) = (k + 1) * ((n + 1) * (k + 1) + 5 * n + 4) := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  have h1 : k * (n * k) = n * (k * k) := Nat.mul_left_comm k n k
  have h2 : k * n = n * k := Nat.mul_comm k n
  have h3 : k * (5 * n) = 5 * (n * k) := by rw [Nat.mul_left_comm, Nat.mul_comm k n]
  have h4 : n * (2 * k) = 2 * (n * k) := Nat.mul_left_comm n 2 k
  have h5 : k * (n * 1) = n * k := by rw [Nat.mul_one, Nat.mul_comm]
  omega
/-- **Closed form of the steps before pass `k`**: `st n k = k ((n + 1) k + 5 n + 4)`. -/
theorem st_eq (n : Nat) : ∀ k, st n k = k * ((n + 1) * k + 5 * n + 4)
  | 0 => (Nat.zero_mul _).symm
  | k + 1 => by
    show st n k + (n * (6 + 2 * k) + (5 + 2 * k)) = _
    rw [st_eq n k]; exact st_step n k

section
variable {σ : Term} {R : Nat → Nat → Term → Term → Prop}

/-- The walk of pass `k`: from the text on `[mt sg (m + i) (vs k), B]`, after `i` calls and `i (6 + 2 k)` steps, on `[mt sg m (vs k), B']`. -/
theorem rr_walk (s : Sy σ sg R) (T : Term) (k : Nat) : ∀ i m B, ∃ B' l,
    R i (i * (6 + 2 * k)) (σ ⬝ (mt sg (m + i) ⬝ vs σ T k) ⬝ B) (on (σ ⬝ (mt sg m ⬝ vs σ T k) ⬝ B') l)
  | 0, m, B => ⟨B, [], s.to (s.hd (.refl _)) rfl (Nat.zero_mul _).symm⟩
  | i + 1, m, B => by
    obtain ⟨l, h1⟩ := step_run σ T (mt sg (m + i)) B k
    obtain ⟨B', l', h2⟩ := rr_walk s T k i m (T ⬝ (mt sg (m + i) ⬝ vs σ T k))
    refine ⟨B', l' ++ l, s.to (s.tr (s.call [mt sg (m + (i + 1)) ⬝ vs σ T k, B]) (s.tr (s.hd h1) (s.over h2 l))) (by omega) ?_⟩
    rw [Nat.add_mul i 1 (6 + 2 * k), Nat.one_mul]; omega

/-- One whole pass (`n ≥ 1`): from the text on `[T (vs k), B]`, `T = mt sg n`, after exactly `n + 1` calls and
`n (6 + 2 k) + 5 + 2 k` steps the text is on `[T (vs (k + 1)), T (T (vs (k + 1)))]`. -/
theorem rr_pass (s : Sy σ sg R) {n : Nat} (hn : 1 ≤ n) (k : Nat) (B : Term) : ∃ l,
    R (n + 1) (n * (6 + 2 * k) + (5 + 2 * k)) (σ ⬝ (mt sg n ⬝ vs σ (mt sg n) k) ⬝ B)
      (on (σ ⬝ (mt sg n ⬝ vs σ (mt sg n) (k + 1)) ⬝ (mt sg n ⬝ (mt sg n ⬝ vs σ (mt sg n) (k + 1)))) l) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨B', l0, h0⟩ := rr_walk s (mt sg (m + 1)) k m 1 B
  rw [Nat.add_comm 1 m] at h0
  obtain ⟨l1, h1⟩ := step_run σ (mt sg (m + 1)) sg B' k
  obtain ⟨l2, h2⟩ := reread_run σ (mt sg (m + 1)) (mt sg (m + 1) ⬝ (sg ⬝ vs σ (mt sg (m + 1)) k)) k
  have hA := s.tr h0 (s.tr (s.call ((mt sg 1 ⬝ vs σ (mt sg (m + 1)) k) :: B' :: l0)) (s.hd (over h1 l0)))
  have hB := s.tr hA (s.tr (s.call ((sg ⬝ vs σ (mt sg (m + 1)) k) :: (mt sg (m + 1) ⬝ (sg ⬝ vs σ (mt sg (m + 1)) k)) :: (l1 ++ l0)))
    (s.hd (over h2 (l1 ++ l0))))
  refine ⟨_, s.to hB (by omega) ?_⟩
  rw [Nat.add_mul m 1 (6 + 2 * k), Nat.one_mul]; omega

/-- The first arrival of pass `k`: after `k (n + 1)` calls and `st n k` steps, on `T (vs k)`. -/
theorem rr_top (s : Sy σ sg R) {n : Nat} (hn : 1 ≤ n) (d : Term) : ∀ k, ∃ z l,
    R (k * (n + 1)) (st n k) (σ ⬝ (mt sg n ⬝ vs σ (mt sg n) 0) ⬝ d) (on (σ ⬝ (mt sg n ⬝ vs σ (mt sg n) k) ⬝ z) l)
  | 0 => ⟨d, [], s.to (s.hd (.refl _)) (Nat.zero_mul _).symm rfl⟩
  | k + 1 => by
    obtain ⟨z, l, h0⟩ := rr_top s hn d k
    obtain ⟨l', h1⟩ := rr_pass s hn k z
    exact ⟨_, _, s.to (s.tr h0 (s.over h1 l)) (by rw [Nat.add_mul k 1 (n + 1), Nat.one_mul]) rfl⟩

/-- Every arrival: pass `k`, place `i ≤ n`, after `k (n + 1) + i` calls and `st n k + i (6 + 2 k)` steps, on `mt sg (n - i) (vs k)`. -/
theorem rr_at (s : Sy σ sg R) {n : Nat} (hn : 1 ≤ n) (d : Term) (k : Nat) {i : Nat} (hi : i ≤ n) : ∃ z l,
    R (k * (n + 1) + i) (st n k + i * (6 + 2 * k)) (σ ⬝ (mt sg n ⬝ vs σ (mt sg n) 0) ⬝ d)
      (on (σ ⬝ (mt sg (n - i) ⬝ vs σ (mt sg n) k) ⬝ z) l) := by
  obtain ⟨z, l, h0⟩ := rr_top s hn d k
  obtain ⟨B', l', h1⟩ := rr_walk s (mt sg n) k i (n - i) z
  rw [Nat.sub_add_cancel hi] at h1
  exact ⟨B', _, s.tr h0 (s.over h1 l)⟩
end

/-- **THE RE-READ LOOP.**  `K` marks the text `sg`; `T = mt sg n`, `n ≥ 1`, is a tower of `n` layers `S sg ·` over an
unmarked copy of the text; `vs K T 0 = dv K sg n = S K T`, `vs K T (k + 1) = sg (vs K T k)`.  For every `d`, every pass `k`
and every `i ≤ n`, under any further arguments: in the run of `K (T (vs K T 0)) d` the mark is at the head after exactly
`k (n + 1) + i` calls and exactly `st n k + i (6 + 2 k)` steps, on `mt sg (n - i) (vs K T k)`. -/
theorem reread (d : Term) {n : Nat} (hn : 1 ≤ n) (k : Nat) {i : Nat} (hi : i ≤ n) : ∃ z l, ∀ r,
    Run sg (k * (n + 1) + i) (st n k + i * (6 + 2 * k)) (on (K ⬝ (mt sg n ⬝ vs K (mt sg n) 0) ⬝ d) r)
      (on (K ⬝ (mt sg (n - i) ⬝ vs K (mt sg n) k) ⬝ z) (l ++ r)) :=
  let ⟨z, l, h⟩ := rr_at (sy_marks sg) hn d k hi
  ⟨z, l, fun r => (sy_marks sg).over h r⟩

/-- **One pass**: from the arrival on `T (vs K T k)`, whatever stands behind it, exactly `n + 1` calls and `n (6 + 2 k) + 5 + 2 k`
steps to the arrival on `T (vs K T (k + 1))`. -/
theorem reread_pass {n : Nat} (hn : 1 ≤ n) (k : Nat) (B : Term) : ∃ l, ∀ r,
    Run sg (n + 1) (n * (6 + 2 * k) + (5 + 2 * k)) (on (K ⬝ (mt sg n ⬝ vs K (mt sg n) k) ⬝ B) r)
      (on (K ⬝ (mt sg n ⬝ vs K (mt sg n) (k + 1)) ⬝ (mt sg n ⬝ (mt sg n ⬝ vs K (mt sg n) (k + 1)))) (l ++ r)) :=
  let ⟨l, h⟩ := rr_pass (sy_marks sg) hn k B
  ⟨l, fun r => (sy_marks sg).over h r⟩

/-- The same with `sg` itself for the mark everywhere: at the same steps, `sg` at the head on `mt sg (n - i) (vs sg T k)`. -/
theorem reread_pure (d : Term) {n : Nat} (hn : 1 ≤ n) (k : Nat) {i : Nat} (hi : i ≤ n) : ∃ z l, ∀ r,
    Hd (st n k + i * (6 + 2 * k)) (on (sg ⬝ (mt sg n ⬝ vs sg (mt sg n) 0) ⬝ d) r)
      (on (sg ⬝ (mt sg (n - i) ⬝ vs sg (mt sg n) k) ⬝ z) (l ++ r)) :=
  let ⟨z, l, h⟩ := rr_at (sy_pure sg) hn d k hi
  ⟨z, l, fun r => over h r⟩

/-- `n = 0` (the tower is the bare text): one call and 5 steps, then the mark is on `[d, sg d]`: the next pass reads `d`. -/
theorem reread_zero (d : Term) : ∃ l, ∀ r, Run sg 1 5 (on (K ⬝ (mt sg 0 ⬝ vs K (mt sg 0) 0) ⬝ d) r) (on (K ⬝ d ⬝ (sg ⬝ d)) (l ++ r)) := by
  obtain ⟨l, h⟩ := reread_run K sg d 0
  have s := sy_marks sg
  exact ⟨l, fun r => s.over (s.to (s.tr (s.call [sg ⬝ vs K sg 0, d]) (s.hd h)) (by omega) (by omega)) r⟩

/-- Every number of calls is `k (n + 1) + i` for some `i ≤ n`. -/
theorem rr_cover (n : Nat) : ∀ q, ∃ k i, i ≤ n ∧ q = k * (n + 1) + i
  | 0 => ⟨0, 0, Nat.zero_le _, by rw [Nat.zero_mul]⟩
  | q + 1 => by
    obtain ⟨k, i, hi, e⟩ := rr_cover n q
    rcases Nat.lt_or_ge i n with h | h
    · exact ⟨k, i + 1, h, by omega⟩
    · exact ⟨k + 1, 0, Nat.zero_le _, by rw [Nat.add_mul k 1 (n + 1), Nat.one_mul]; omega⟩

/-- **The pass and the place are determined by the number of calls.** -/
theorem rr_unique {n k k' i i' : Nat} (hi : i ≤ n) (hi' : i' ≤ n) (e : k * (n + 1) + i = k' * (n + 1) + i') : k = k' ∧ i = i' := by
  have key : ∀ {a b j j' : Nat}, j ≤ n → a < b → a * (n + 1) + j = b * (n + 1) + j' → False := by
    intro a b j j' hj hab e
    have h1 := Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt hab)
    rw [Nat.succ_mul] at h1
    omega
  rcases Nat.lt_or_ge k k' with h | h
  · exact (key hi h e).elim
  · rcases Nat.lt_or_ge k' k with h' | h'
    · exact (key hi' h' e.symm).elim
    · obtain rfl := Nat.le_antisymm h' h
      exact ⟨rfl, Nat.add_left_cancel e⟩

/-- **The loop does not end**: a marked run with `q + 1` calls, for every `q`. -/
theorem reread_endless (d : Term) {n : Nat} (hn : 1 ≤ n) (q : Nat) : ∃ m v, Run sg (q + 1) m (K ⬝ (mt sg n ⬝ vs K (mt sg n) 0) ⬝ d) v := by
  obtain ⟨k, i, hi, e⟩ := rr_cover n q
  obtain ⟨z, l, h⟩ := reread d hn k hi
  rw [← e] at h
  exact ⟨_, _, (h []).next ((ReturnBase.hdK_eq _ _).trans rfl)⟩

/-- No marked run from the start ends at a term whose head is neither `S` nor the mark. -/
theorem reread_never (d : Term) {n : Nat} (hn : 1 ≤ n) {q m : Nat} {v : Term} (h : Run sg q m (K ⬝ (mt sg n ⬝ vs K (mt sg n) 0) ⬝ d) v) :
    hdS v = true ∨ hdK v = true := by
  cases hs : hdS v with
  | true => exact .inl rfl
  | false =>
    cases hk : hdK v with
    | true => exact .inr rfl
    | false =>
      obtain ⟨m', v', h1⟩ := reread_endless d hn q
      exact absurd (h.stuck hs hk h1).1 (Nat.not_succ_le_self q)

/-- **These are all the arrivals**: a marked run from the start that ends with the mark at the head has `k (n + 1) + i` calls
and `st n k + i (6 + 2 k)` steps for one pass `k` and one place `i ≤ n`, and for no other pair. -/
theorem reread_all (d : Term) {n : Nat} (hn : 1 ≤ n) {q m : Nat} {v : Term} (h : Run sg q m (K ⬝ (mt sg n ⬝ vs K (mt sg n) 0) ⬝ d) v)
    (hk : hdK v = true) : ∃ k i, i ≤ n ∧ q = k * (n + 1) + i ∧ m = st n k + i * (6 + 2 * k) ∧
      ∀ k' i', i' ≤ n → q = k' * (n + 1) + i' → k' = k ∧ i' = i := by
  obtain ⟨k, i, hi, e⟩ := rr_cover n q
  obtain ⟨z, l, h2⟩ := reread d hn k hi
  have h2' := h2 []
  rw [← e] at h2'
  refine ⟨k, i, hi, e, Nat.le_antisymm (h.le (h2'.next ((ReturnBase.hdK_eq _ _).trans rfl)) (Nat.lt_succ_self _))
    (h2'.le (h.next hk) (Nat.lt_succ_self _)), fun k' i' hi' e' => rr_unique hi' hi (e'.symm.trans e)⟩

theorem vs_nK {T : Term} (hT : Race.nK T = 0) : ∀ k, Race.nK (vs K T k) = 1
  | 0 => by show 0 + 1 + Race.nK T = 1; rw [hT]
  | k + 1 => by show 0 + 0 + 0 + Race.nK (vs K T k) = 1; rw [vs_nK hT k]
/-- **Two marks, for every `n`**: for `d` mark-free the start holds the mark exactly twice (head and visitor), the tower `T`
none, and every visitor `vs K T k` exactly once. -/
theorem reread_marks {d : Term} (hd : Race.nK d = 0) (n : Nat) :
    Race.nK (K ⬝ (mt sg n ⬝ vs K (mt sg n) 0) ⬝ d) = 2 ∧ Race.nK (mt sg n) = 0 ∧ ∀ k, Race.nK (vs K (mt sg n) k) = 1 := by
  have hT : Race.nK (mt sg n) = 0 := mt_nK rfl n
  refine ⟨?_, hT, vs_nK hT⟩
  show 1 + (Race.nK (mt sg n) + Race.nK (vs K (mt sg n) 0)) + Race.nK d = 2
  rw [hT, vs_nK hT 0, hd]

end ReRead
