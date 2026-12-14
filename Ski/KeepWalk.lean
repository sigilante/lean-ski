import Ski.ReRead
open Term HnfS

/-!
# The keeper walk: a register read while a second one is handed on untouched (UNIV-P4-FEEDBACK §241, write round)

Script: `notes/checks/univ/fb248a_keepwalk.py` (registered prediction, held at the first run, n = 0..6, three choices of `B`).

THE TERMS.  Layer head `cc = S (S S)` (3 leaves, no mark); keeper tower `kt M j`: `j` layers `S cc ·` on the bottom `M` (4 leaves a
layer, no mark).  The VISITOR IS THE BARE MARK: the start is `K (kt M n K) B`.  Text `sg = S S S`.
THE RULE (`keep_run`, all terms, 6 steps): the text on `[S cc x σ, B]` comes to `σ` on `[x σ, B]`.  Hand: `sg A B → A B (S A B)`
(2); `S cc x σ B → cc σ (x σ) B` (1); `S (S S) σ (x σ) → S S (x σ) (σ (x σ)) → S (σ (x σ)) (x σ (σ (x σ)))` (2); applied to `B`:
`σ (x σ) B (x σ (σ (x σ)) B)` (1).  `B` stands as the THIRD argument of the last redex: copied; the SECOND ENTRY of the next call is `B` itself.  (Behind the named arguments the run does make nodes on copies of `B`: each layer leaves `x σ (σ (x σ)) B` and the text's `S (S cc x σ) B`, the bottom `S (M σ) B`; these are not stated by the top-level theorems, whose list behind is existential.)
`keep_bottom`: the text on `[M σ, B]` comes in 2 steps to `M` on `[σ, B, S (M σ) B]`.
THE THEOREMS (marked run `Run sg`, `K` the mark).
* `keep_at`: for `i ≤ n`, after exactly `i` calls and `6 i` steps the mark is at the head on `[kt M (n - i) K, B]`, the SAME `B`.
* `keep`: exactly `n + 1` calls, then `M` at the head after exactly `6 n + 2` steps, on `[K, B, …]`: the bottom receives a copy of
  the mark AND the kept term, as its first two arguments.  `keep_all`, `keep_at_all`: for `M` whose head is neither `S` nor the mark, no
  marked run has more calls or steps, and every arrival has `q ≤ n` calls and exactly `6 q` steps.  `keep_pure`, `keep_pure_at`:
  the pure run (`sg` for the mark) at the same steps.  `keep_marks`: for `M`, `B` mark-free the start holds the mark exactly TWICE
  for every `n` (head, visitor), the tower none, the start has `4 n + 2 + sz M + sz B` leaves.
* THE HAND-OVER (`two_turn`, `two_phase`).  With the bottom `M = sg` and `B = mt M' (m + 1)` (`UpThenDown`'s tower): after `n + 1`
  calls and `6 n + 4` steps the mark is on `[mt M' (m + 1), S K (mt M' (m + 1))]` (`two_turn`): the kept tower is now the FIRST
  entry, and the second is the countdown visitor of `ReRead.countdown2` built on it; then that tower is read down: in all exactly
  `n + m + 3` calls, and `M'` at the head after exactly `6 n + 6 m + 12` steps with first argument `S K (mt M' (m + 1))`.  The start
  holds the mark twice (for `M'` mark-free); the visitor `S K (mt M' (m + 1))` is made in the run.
WHAT THIS IS NOT.
* NOT A WRITE.  The second entry is not changed and no count moves (but see above: nodes on copies of `B` are made behind).  The keeper walk reads a mark-free register from two marks (as
  `ReRead.countdown2` does) while carrying a second term as the second entry unchanged; `countdown2` replaces its second entry at
  the first call.  In the gate law's words (`GateLaw`): [a reading, not a theorem] `B` is the second entry at every arrival (in between it passes through the third place of a redex), the read tower's suffixes stand
  only as first/second arguments of `S` and as functions.
* The hand-over does NOT close a bounce: after it the second tower's copy in the visitor `S K ·` stands as the second argument of
  an `S` (gated: never an entry again) and the walk's second entries are `mt M' (m + 1)` applied to the read position, so no kept
  entry is left after the second phase, and the first tower is spent.
* Which copy of the mark each call uses is not stated.  The list behind is not described beyond the second entry.  For the pure
  run only the stated forms are claimed; the marked run is not shown to map into it here.  Nothing about machines or universality.
-/

namespace KeepWalk
open PausedCounter (sg Sy sy_marks sy_pure)
open ParityReader (hdS hdK)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open SelfStop (Run)
open UpThenDown (mt walk_run bottom_run ud_walk)
open TransferLoop (sz)

/-- The keeper layer head `S (S S)`: no mark. -/
def cc : Term := S ⬝ (S ⬝ S)
/-- The keeper tower: `j` layers `S cc ·` on the bottom `M`. -/
def kt (M : Term) : Nat → Term
  | 0 => M
  | j + 1 => S ⬝ cc ⬝ kt M j

/-- One layer: the text on `[S cc x σ, B]` comes in 6 steps to `σ` on `[x σ, B]`: the second entry is handed on as it is. -/
theorem keep_run (σ x B : Term) : ∃ l, Hd 6 (sg ⬝ (S ⬝ cc ⬝ x ⬝ σ) ⬝ B) (on (σ ⬝ (x ⬝ σ) ⬝ B) l) := ⟨[_, _], .of_runH rfl⟩
/-- The bottom: the text on `[M σ, B]` comes in 2 steps to `M` on `[σ, B, S (M σ) B]`. -/
theorem keep_bottom (σ M B : Term) : Hd 2 (sg ⬝ (M ⬝ σ) ⬝ B) (on M [σ, B, S ⬝ (M ⬝ σ) ⬝ B]) := .of_runH rfl

section
variable {σ : Term} {R : Nat → Nat → Term → Term → Prop}
/-- Walk: from the text on `[kt M (m + i) σ, B]`, after `i` calls and `6 i` steps the text is on `[kt M m σ, B]`, the same `B`. -/
theorem kw_at (s : Sy σ sg R) (M B : Term) : ∀ i m, ∃ l, R i (6 * i) (σ ⬝ (kt M (m + i) ⬝ σ) ⬝ B) (on (σ ⬝ (kt M m ⬝ σ) ⬝ B) l)
  | 0, m => ⟨[], s.to (s.hd (.refl _)) rfl rfl⟩
  | i + 1, m => by
    obtain ⟨l1, h1⟩ := keep_run σ (kt M (m + i)) B
    obtain ⟨l2, h2⟩ := kw_at s M B i m
    have hA : R (1 + 0) (0 + 6) (σ ⬝ (kt M (m + (i + 1)) ⬝ σ) ⬝ B) (on (σ ⬝ (kt M (m + i) ⬝ σ) ⬝ B) l1) :=
      s.tr (s.call [kt M (m + (i + 1)) ⬝ σ, B]) (s.hd h1)
    exact ⟨l2 ++ l1, s.to (s.tr hA (s.over h2 l1)) (by omega) (by omega)⟩
/-- The end: `n + 1` calls, `6 n + 2` steps, then `M` at the head on `[σ, B, …]`. -/
theorem kw_end (s : Sy σ sg R) (M B : Term) (n : Nat) :
    ∃ l, R (n + 1) (6 * n + 2) (σ ⬝ (kt M n ⬝ σ) ⬝ B) (on M (σ :: B :: l)) := by
  obtain ⟨l, h⟩ := kw_at s M B n 0
  rw [Nat.zero_add] at h
  have h1 := keep_bottom σ M B
  exact ⟨[S ⬝ (M ⬝ σ) ⬝ B] ++ l, s.to (s.tr h (s.tr (s.call ((M ⬝ σ) :: B :: l)) (s.hd (over h1 l)))) (by omega) (by omega)⟩
end

/-- **THE KEEPER WALK.**  `K` marks the text `sg`; the visitor is the bare mark.  For every bottom `M`, every `B`, every `n`, all
further arguments: from `K (kt M n K) B`, after exactly `i ≤ n` calls and `6 i` steps the mark is at the head on
`[kt M (n - i) K, B]`: the SAME `B` second. -/
theorem keep_at (M B : Term) {n i : Nat} (hi : i ≤ n) : ∃ l, ∀ r, Run sg i (6 * i) (on (K ⬝ (kt M n ⬝ K) ⬝ B) r)
    (on (K ⬝ (kt M (n - i) ⬝ K) ⬝ B) (l ++ r)) := by
  obtain ⟨l, h⟩ := kw_at (sy_marks sg) M B i (n - i)
  rw [Nat.sub_add_cancel hi] at h
  exact ⟨l, fun r => (sy_marks sg).over h r⟩
/-- **The end of the keeper walk**: exactly `n + 1` calls, then `M` at the head after exactly `6 n + 2` steps, on `[K, B, …]`. -/
theorem keep (M B : Term) (n : Nat) : ∃ l, ∀ r, Run sg (n + 1) (6 * n + 2) (on (K ⬝ (kt M n ⬝ K) ⬝ B) r) (on M (K :: B :: (l ++ r))) :=
  let ⟨l, h⟩ := kw_end (sy_marks sg) M B n
  ⟨l, fun r => (sy_marks sg).over (l := K :: B :: l) h r⟩
/-- The pure run (`sg` for the mark): the same steps, `M` at the head on `[sg, B, …]`. -/
theorem keep_pure (M B : Term) (n : Nat) : ∃ l, ∀ r, Hd (6 * n + 2) (on (sg ⬝ (kt M n ⬝ sg) ⬝ B) r) (on M (sg :: B :: (l ++ r))) :=
  let ⟨l, h⟩ := kw_end (sy_pure sg) M B n
  ⟨l, fun r => over (l := sg :: B :: l) h r⟩
/-- The pure run at arrival `i ≤ n`: `sg` at the head on `[kt M (n - i) sg, B]` after `6 i` steps. -/
theorem keep_pure_at (M B : Term) {n i : Nat} (hi : i ≤ n) : ∃ l, ∀ r, Hd (6 * i) (on (sg ⬝ (kt M n ⬝ sg) ⬝ B) r)
    (on (sg ⬝ (kt M (n - i) ⬝ sg) ⬝ B) (l ++ r)) := by
  obtain ⟨l, h⟩ := kw_at (sy_pure sg) M B i (n - i)
  rw [Nat.sub_add_cancel hi] at h
  exact ⟨l, fun r => over h r⟩
/-- For a bottom whose head is neither `S` nor the mark: no marked run from the start has more calls or steps. -/
theorem keep_all {M : Term} (hs : hdS M = false) (hk : hdK M = false) (B : Term) (n : Nat) {q m : Nat} {v : Term}
    (h : Run sg q m (K ⬝ (kt M n ⬝ K) ⬝ B) v) : q ≤ n + 1 ∧ m ≤ 6 * n + 2 := by
  obtain ⟨l, h1⟩ := keep M B n
  exact (h1 []).stuck ((ReturnBase.hdS_eq _ _).trans hs) ((ReturnBase.hdK_eq _ _).trans hk) h
/-- **Every arrival is one of these**: for such a bottom, a marked run that ends with the mark at the head has `q ≤ n` calls and
exactly `6 q` steps (and by `keep_at` its first two arguments are `kt M (n - q) K` and `B`). -/
theorem keep_at_all {M : Term} (hs : hdS M = false) (hkM : hdK M = false) (B : Term) (n : Nat) {q m : Nat} {v : Term}
    (h : Run sg q m (K ⬝ (kt M n ⬝ K) ⬝ B) v) (hk : hdK v = true) : q ≤ n ∧ m = 6 * q := by
  have hq : q ≤ n := Nat.le_of_succ_le_succ (keep_all hs hkM B n (h.next hk)).1
  refine ⟨hq, ?_⟩
  obtain ⟨l, h2⟩ := keep_at M B hq
  exact Nat.le_antisymm (h.le ((h2 []).next ((ReturnBase.hdK_eq _ _).trans rfl)) (Nat.lt_succ_self q))
    ((h2 []).le (h.next hk) (Nat.lt_succ_self q))

theorem kt_nK {M : Term} (hM : Race.nK M = 0) : ∀ j, Race.nK (kt M j) = 0
  | 0 => hM
  | j + 1 => by show 0 + (0 + (0 + 0)) + Race.nK (kt M j) = 0; rw [kt_nK hM j]
theorem kt_size (M : Term) : ∀ j, sz (kt M j) = 4 * j + sz M
  | 0 => by show sz M = _; omega
  | j + 1 => by
    show 1 + (1 + (1 + 1)) + sz (kt M j) = _
    rw [kt_size M j]; omega
/-- **Two marks, for every `n`**: for `M`, `B` mark-free the start holds the mark exactly twice (the head, the visitor), the
tower none; `cc` has 3 leaves, a layer 4, the start `4 n + 2 + sz M + sz B`. -/
theorem keep_marks {M B : Term} (hM : Race.nK M = 0) (hB : Race.nK B = 0) (n : Nat) :
    Race.nK (K ⬝ (kt M n ⬝ K) ⬝ B) = 2 ∧ Race.nK (kt M n) = 0 ∧ sz cc = 3 ∧ sz (K ⬝ (kt M n ⬝ K) ⬝ B) = 4 * n + 2 + sz M + sz B := by
  refine ⟨?_, kt_nK hM n, rfl, ?_⟩
  · show 1 + (Race.nK (kt M n) + 1) + Race.nK B = 2
    rw [kt_nK hM n, hB]
  · show 1 + (sz (kt M n) + 1) + sz B = _
    rw [kt_size M n]; omega

/-! ## The turn: the keeper becomes the next register read -/

/-- With the bottom `sg`, the call on `[sg σ, B]` comes in 4 steps to `σ` on `[B, S σ B]`. -/
theorem turn_run (σ B : Term) : ∃ l, Hd 4 (sg ⬝ (sg ⬝ σ) ⬝ B) (on (σ ⬝ B ⬝ (S ⬝ σ ⬝ B)) l) := ⟨[_], .of_runH rfl⟩
/-- The call on `[T, S σ T]`, `T = S sg x`, comes in 6 steps to `σ` on `[x V, T (x V)]`, `V = S σ T`. -/
theorem first_read (σ x : Term) : ∃ l, Hd 6 (sg ⬝ (S ⬝ sg ⬝ x) ⬝ (S ⬝ σ ⬝ (S ⬝ sg ⬝ x)))
    (on (σ ⬝ (x ⬝ (S ⬝ σ ⬝ (S ⬝ sg ⬝ x))) ⬝ (S ⬝ sg ⬝ x ⬝ (x ⬝ (S ⬝ σ ⬝ (S ⬝ sg ⬝ x))))) l) := ⟨[_, _], .of_runH rfl⟩

section
variable {σ : Term} {R : Nat → Nat → Term → Term → Prop}
theorem two_end (s : Sy σ sg R) (M' : Term) (n m : Nat) :
    ∃ l, R (n + m + 3) (6 * n + 6 * m + 12) (σ ⬝ (kt sg n ⬝ σ) ⬝ mt M' (m + 1)) (on M' ((S ⬝ σ ⬝ mt M' (m + 1)) :: l)) := by
  obtain ⟨l0, h0⟩ := kw_at s sg (mt M' (m + 1)) n 0
  rw [Nat.zero_add] at h0
  obtain ⟨l1, h1⟩ := turn_run σ (mt M' (m + 1))
  obtain ⟨l2, h2⟩ := first_read σ (mt M' m)
  obtain ⟨B', l3, h3⟩ := ud_walk s M' (mt M' (m + 1)) m (mt M' (m + 1) ⬝ (mt M' m ⬝ (S ⬝ σ ⬝ mt M' (m + 1))))
  obtain ⟨l4, h4⟩ := bottom_run M' (S ⬝ σ ⬝ mt M' (m + 1)) B'
  have hA := s.tr h0 (s.tr (s.call ((sg ⬝ σ) :: mt M' (m + 1) :: l0)) (s.hd (over h1 l0)))
  have hB := s.tr hA (s.tr (s.call (mt M' (m + 1) :: (S ⬝ σ ⬝ mt M' (m + 1)) :: (l1 ++ l0))) (s.hd (over h2 (l1 ++ l0))))
  have hC := s.tr hB (s.over h3 (l2 ++ (l1 ++ l0)))
  have hD := s.tr hC (s.tr (s.call ((M' ⬝ (S ⬝ σ ⬝ mt M' (m + 1))) :: B' :: (l3 ++ (l2 ++ (l1 ++ l0))))) (s.hd (over h4 (l3 ++ (l2 ++ (l1 ++ l0))))))
  exact ⟨_, s.to hD (by omega) (by omega)⟩
end

/-- **THE KEEPER HANDED ON.**  With the bottom `sg`: from `K (kt sg n K) (mt M' (m + 1))` the keeper walk reads the first tower
(`n + 1` calls), the call on its bottom hands the kept tower on (`K` on `[mt M' (m + 1), S K (mt M' (m + 1))]`), and that tower is
read down by the countdown visitor `S K (mt M' (m + 1))`: exactly `n + m + 3` calls, then `M'` at the head after exactly
`6 n + 6 m + 12` steps, first argument `S K (mt M' (m + 1))`. -/
theorem two_phase (M' : Term) (n m : Nat) : ∃ l, ∀ r, Run sg (n + m + 3) (6 * n + 6 * m + 12) (on (K ⬝ (kt sg n ⬝ K) ⬝ mt M' (m + 1)) r)
    (on M' ((S ⬝ K ⬝ mt M' (m + 1)) :: (l ++ r))) :=
  let ⟨l, h⟩ := two_end (sy_marks sg) M' n m
  ⟨l, fun r => (sy_marks sg).over (l := (S ⬝ K ⬝ mt M' (m + 1)) :: l) h r⟩
/-- The arrival at the hand-over: after `n + 1` calls and `6 n + 4` steps the mark is at the head on `[mt M' (m + 1), S K (mt M' (m + 1))]`. -/
theorem two_turn (M' : Term) (n m : Nat) : ∃ l, ∀ r, Run sg (n + 1) (6 * n + 4) (on (K ⬝ (kt sg n ⬝ K) ⬝ mt M' (m + 1)) r)
    (on (K ⬝ mt M' (m + 1) ⬝ (S ⬝ K ⬝ mt M' (m + 1))) (l ++ r)) := by
  have s := sy_marks sg
  obtain ⟨l0, h0⟩ := kw_at s sg (mt M' (m + 1)) n 0
  rw [Nat.zero_add] at h0
  obtain ⟨l1, h1⟩ := turn_run K (mt M' (m + 1))
  have hA := s.tr h0 (s.tr (s.call ((sg ⬝ K) :: mt M' (m + 1) :: l0)) (s.hd (over h1 l0)))
  exact ⟨_, fun r => s.over (s.to hA (by omega) (by omega)) r⟩
end KeepWalk
