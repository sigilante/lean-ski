import Ski.UpDown
open Term HnfS

/-!
# Up, then down, then the exit (UNIV-P4-FEEDBACK §227–§231)

Script: `notes/checks/univ/fb243_upthendown.py` (registered prediction, held at the first run, n = 0..10).

THE TERMS, for a name `σ` of the text; the text is `sg = S S S` (3 leaves, `PausedCounter.sg`).
* input unit `uu σ P = S (S (σ P)) (S sg)`: 7 leaves besides `P`, the name once, APPLIED to the rest `P`;
* input bottom (turn-around) `eb σ = S sg (S σ)`: 6 leaves, the name once;
* input `inp σ n`: `n` units on `eb σ`;
* made tower `mt M j`: `j` layers `S sg ·` on the exit `M` (no name in a layer);
* down visitor `dv σ M n = S σ (mt M n)`.
THE RULES (all terms, exact steps): `sg A B` is `A B (S A B)` in 2 steps.  `up_run`: the text on `[uu σ P, w]`
comes in 4 steps to `σ` on `[P, S sg w]`: one unit used up, one layer made.  `turn_run`: the text on
`[eb σ, S sg x]` comes in 9 steps to `σ` on `[x V, (S sg x) (x V)]`, `V = S σ (S sg x)`.  `walk_run`: the text on
`[S sg x V, B]`, `V = S σ w`, comes in 6 steps to `σ` on `[x V, w (x V)]`.  `bottom_run`: the text on `[M V, B]`
comes in 2 steps to `M` with first argument `V`.
THE THEOREMS (marked run: `K` marks the text, `Run sg`).  `exit`: `K (inp K n) M d` makes exactly `2 n + 1` calls and then `M` is
at the head after exactly `10 n + 5` steps, first argument `dv K M n`.  `exit_at_up`: call `j + 1` (`j ≤ n`) after `j` calls and `4 j`
steps on `[inp K (n - j), mt M j]`.  `exit_at_down`: call `n + 2 + i` (`i < n`) after `n + 1 + i` calls and `4 n + 9 + 6 i` steps on
`[mt M (n - 1 - i) V, mt M n (mt M (n - 1 - i) V)]`, `V = dv K M n`.  `exit_all`, `exit_at_all`: for `M` with head neither `S` nor `K`,
no marked run has more calls or steps, and every arrival of the mark has the call/step numbers above.  `exit_pure`: same steps and end
with `sg` for the mark.  `start_marks`: the start holds the mark `n + 2` times (`M`, `d` mark-free).  `mt_not_start`: `mt I n`, `n ≥ 1`,
is not a subterm of the start (`d` over `S`).
WHAT THIS IS NOT.  Form (I) only: the count is not compared with the input; the input is used up (one unit per call) and the made tower
is a copy of the count (all layers are alike), walked down once; the first `n` calls each use up one unit and make one layer, call `n + 1` is on the input's bottom and takes the top layer, calls up to `2 n` each take one more, and call `2 n + 1`, on `M V`, brings `M` to the head.  Which copy of the mark each call uses is not stated.  The list behind the first argument is not described.  For the pure run only the end is
stated; the marked run is not shown to map into it here.  Nothing about machines or universality.
-/

namespace UpThenDown
open PausedCounter (sg Sy sy_marks sy_pure)
open ParityReader (hdS hdK)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open SelfStop (Run er)
open TransferLoop (sz)

/-- The input unit on `P`: the name applied to the rest, and the half layer `S sg`. -/
def uu (σ P : Term) : Term := S ⬝ (S ⬝ (σ ⬝ P)) ⬝ (S ⬝ sg)
/-- The input bottom: it fires the made tower with the down visitor. -/
def eb (σ : Term) : Term := S ⬝ sg ⬝ (S ⬝ σ)
/-- The input: `n` units on `eb σ`. -/
def inp (σ : Term) : Nat → Term
  | 0 => eb σ
  | j + 1 => uu σ (inp σ j)
/-- The made tower: `j` layers `S sg ·` on `M`. -/
def mt (M : Term) : Nat → Term
  | 0 => M
  | j + 1 => S ⬝ sg ⬝ mt M j
/-- The down visitor: the name and the whole made tower. -/
def dv (σ M : Term) (n : Nat) : Term := S ⬝ σ ⬝ mt M n

/-! ## The rules -/

theorem up_run (σ P w : Term) : ∃ l, Hd 4 (sg ⬝ uu σ P ⬝ w) (on (σ ⬝ P ⬝ (S ⬝ sg ⬝ w)) l) := ⟨[_, _], .of_runH rfl⟩
theorem turn_run (σ x : Term) : ∃ l, Hd 9 (sg ⬝ eb σ ⬝ (S ⬝ sg ⬝ x))
    (on (σ ⬝ (x ⬝ (S ⬝ σ ⬝ (S ⬝ sg ⬝ x))) ⬝ (S ⬝ sg ⬝ x ⬝ (x ⬝ (S ⬝ σ ⬝ (S ⬝ sg ⬝ x))))) l) := ⟨[_, _, _], .of_runH rfl⟩
theorem zero_run (σ M : Term) : ∃ l, Hd 5 (sg ⬝ eb σ ⬝ M) (on M ((S ⬝ σ ⬝ M) :: l)) := ⟨[_, _], .of_runH rfl⟩
theorem walk_run (σ w x B : Term) : ∃ l, Hd 6 (sg ⬝ (S ⬝ sg ⬝ x ⬝ (S ⬝ σ ⬝ w)) ⬝ B)
    (on (σ ⬝ (x ⬝ (S ⬝ σ ⬝ w)) ⬝ (w ⬝ (x ⬝ (S ⬝ σ ⬝ w)))) l) := ⟨[_, _, _], .of_runH rfl⟩
theorem bottom_run (M V B : Term) : ∃ l, Hd 2 (sg ⬝ (M ⬝ V) ⬝ B) (on M (V :: l)) := ⟨[_, _], .of_runH rfl⟩

/-! ## The run, for the marked run and for the pure run -/

section
variable {σ : Term} {R : Nat → Nat → Term → Term → Prop}

/-- UP: after `j` calls and `4 j` steps the text is on `[inp σ k, mt M j]`. -/
theorem ud_up (s : Sy σ sg R) (M d : Term) : ∀ j k, ∃ l, R j (4 * j) (σ ⬝ inp σ (k + j) ⬝ M ⬝ d) (on (σ ⬝ inp σ k ⬝ mt M j) l)
  | 0, k => ⟨[d], s.to (s.hd (.refl _)) rfl rfl⟩
  | j + 1, k => by
    obtain ⟨l, h0⟩ := ud_up s M d j (k + 1)
    rw [show k + 1 + j = k + (j + 1) by omega] at h0
    obtain ⟨l', h1⟩ := up_run σ (inp σ k) (mt M j)
    exact ⟨l' ++ l, s.to (s.tr h0 (s.tr (s.call (inp σ (k + 1) :: mt M j :: l)) (s.hd (over h1 l)))) (by omega) (by omega)⟩

/-- DOWN (exact form of every arrival): from the text on `[mt M (m + i + 1) V, B]`, after `i + 1` calls and `6 (i + 1)` steps the
text is on `[mt M m V, w (mt M m V)]`, `V = S σ w`. -/
theorem ud_walk1 (s : Sy σ sg R) (M w : Term) : ∀ i m B, ∃ l, R (i + 1) (6 * (i + 1)) (σ ⬝ (mt M (m + i + 1) ⬝ (S ⬝ σ ⬝ w)) ⬝ B)
    (on (σ ⬝ (mt M m ⬝ (S ⬝ σ ⬝ w)) ⬝ (w ⬝ (mt M m ⬝ (S ⬝ σ ⬝ w)))) l)
  | 0, m, B => by
    obtain ⟨l, h1⟩ := walk_run σ w (mt M m) B
    exact ⟨l, s.to (s.tr (s.call [mt M (m + 1) ⬝ (S ⬝ σ ⬝ w), B]) (s.hd h1)) rfl (by omega)⟩
  | i + 1, m, B => by
    obtain ⟨l, h0⟩ := ud_walk1 s M w i (m + 1) B
    rw [show m + 1 + i + 1 = m + (i + 1) + 1 by omega] at h0
    obtain ⟨l', h1⟩ := walk_run σ w (mt M m) (w ⬝ (mt M (m + 1) ⬝ (S ⬝ σ ⬝ w)))
    exact ⟨l' ++ l, s.to (s.tr h0 (s.tr (s.call (mt M (m + 1) ⬝ (S ⬝ σ ⬝ w) :: w ⬝ (mt M (m + 1) ⬝ (S ⬝ σ ⬝ w)) :: l))
      (s.hd (over h1 l)))) (by omega) (by omega)⟩

/-- DOWN to the bottom: from the text on `[mt M m V, B]`, after `m` calls and `6 m` steps the text is on `[M V, B']`. -/
theorem ud_walk (s : Sy σ sg R) (M w : Term) : ∀ m B, ∃ B' l, R m (6 * m) (σ ⬝ (mt M m ⬝ (S ⬝ σ ⬝ w)) ⬝ B) (on (σ ⬝ (M ⬝ (S ⬝ σ ⬝ w)) ⬝ B') l)
  | 0, B => ⟨B, [], s.to (s.hd (.refl _)) rfl rfl⟩
  | m + 1, B => by
    obtain ⟨l, h1⟩ := walk_run σ w (mt M m) B
    obtain ⟨B', l', h2⟩ := ud_walk s M w m (w ⬝ (mt M m ⬝ (S ⬝ σ ⬝ w)))
    exact ⟨B', l' ++ l, s.to (s.tr (s.call [mt M (m + 1) ⬝ (S ⬝ σ ⬝ w), B]) (s.tr (s.hd h1) (s.over h2 l))) (by omega) (by omega)⟩

/-- THE WHOLE RUN: `2 n + 1` calls, `10 n + 5` steps, then `M` at the head with first argument `dv σ M n`. -/
theorem ud_exit (s : Sy σ sg R) (M d : Term) : ∀ n, ∃ l, R (2 * n + 1) (10 * n + 5) (σ ⬝ inp σ n ⬝ M ⬝ d) (on M (dv σ M n :: l))
  | 0 => by
    obtain ⟨l, h1⟩ := zero_run σ M
    exact ⟨l ++ [d], s.to (s.tr (s.call [eb σ, M, d]) (s.hd (over h1 [d]))) rfl rfl⟩
  | m + 1 => by
    obtain ⟨l0, h0⟩ := ud_up s M d (m + 1) 0
    rw [Nat.zero_add] at h0
    obtain ⟨l1, h1⟩ := turn_run σ (mt M m)
    obtain ⟨B', l2, h2⟩ := ud_walk s M (mt M (m + 1)) m (mt M (m + 1) ⬝ (mt M m ⬝ (S ⬝ σ ⬝ mt M (m + 1))))
    obtain ⟨l3, h3⟩ := bottom_run M (S ⬝ σ ⬝ mt M (m + 1)) B'
    have hA := s.tr h0 (s.tr (s.call (eb σ :: mt M (m + 1) :: l0)) (s.hd (over h1 l0)))
    have hB := s.tr hA (s.over h2 (l1 ++ l0))
    have hC := s.tr hB (s.tr (s.call ((M ⬝ (S ⬝ σ ⬝ mt M (m + 1))) :: B' :: (l2 ++ (l1 ++ l0)))) (s.hd (over h3 (l2 ++ (l1 ++ l0)))))
    exact ⟨_, s.to hC (by omega) (by omega)⟩
end

/-! ## The theorems -/

/-- **UP, THEN DOWN, THEN THE EXIT.**  `K` marks the text `sg = S S S`.  For every exit `M`, every `d`, every `n` and all further
arguments: in the run of `K (inp K n) M d` the text is called exactly `2 n + 1` times and then `M` is at the head, after exactly
`10 n + 5` steps, with first argument `dv K M n = S K (mt M n)`: the down visitor, which holds the made tower of `n` layers. -/
theorem exit (M d : Term) (n : Nat) : ∃ l, ∀ r, Run sg (2 * n + 1) (10 * n + 5) (on (K ⬝ inp K n ⬝ M ⬝ d) r) (on M (dv K M n :: (l ++ r))) :=
  let ⟨l, h⟩ := ud_exit (sy_marks sg) M d n
  ⟨l, fun r => (sy_marks sg).over (l := dv K M n :: l) h r⟩

/-- **UP: call `j + 1`, `j ≤ n`**, comes after `j` calls and exactly `4 j` steps, on `[inp K (n - j), mt M j]`: the input has
lost `j` units, the made tower has `j` layers. -/
theorem exit_at_up (M d : Term) {n j : Nat} (hj : j ≤ n) : ∃ l, ∀ r, Run sg j (4 * j) (on (K ⬝ inp K n ⬝ M ⬝ d) r)
    (on (K ⬝ inp K (n - j) ⬝ mt M j) (l ++ r)) := by
  obtain ⟨l, h⟩ := ud_up (sy_marks sg) M d j (n - j)
  rw [show n - j + j = n by omega] at h
  exact ⟨l, fun r => (sy_marks sg).over h r⟩

/-- **DOWN: call `n + 2 + i`, `i < n`**, comes after `n + 1 + i` calls and exactly `4 n + 9 + 6 i` steps, on
`[mt M (n - 1 - i) V, mt M n (mt M (n - 1 - i) V)]`, `V = dv K M n`: one layer lower at every call. -/
theorem exit_at_down (M d : Term) {n i : Nat} (hi : i < n) : ∃ l, ∀ r, Run sg (n + 1 + i) (4 * n + 9 + 6 * i) (on (K ⬝ inp K n ⬝ M ⬝ d) r)
    (on (K ⬝ (mt M (n - 1 - i) ⬝ dv K M n) ⬝ (mt M n ⬝ (mt M (n - 1 - i) ⬝ dv K M n))) (l ++ r)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have s := sy_marks sg
  obtain ⟨l0, h0⟩ := ud_up s M d (m + 1) 0
  rw [Nat.zero_add] at h0
  obtain ⟨l1, h1⟩ := turn_run K (mt M m)
  have hA := s.tr h0 (s.tr (s.call (eb K :: mt M (m + 1) :: l0)) (s.hd (over h1 l0)))
  cases i with
  | zero =>
    rw [show m + 1 - 1 - 0 = m by omega]
    exact ⟨_, fun r => s.over (s.to hA (by omega) (by omega)) r⟩
  | succ i =>
    obtain ⟨j, hj⟩ : ∃ j, m = j + i + 1 := ⟨m - 1 - i, by omega⟩
    subst hj
    obtain ⟨l2, h2⟩ := ud_walk1 s M (mt M (j + i + 1 + 1)) i j (mt M (j + i + 1 + 1) ⬝ (mt M (j + i + 1) ⬝ (S ⬝ K ⬝ mt M (j + i + 1 + 1))))
    have hB := s.tr hA (s.over h2 (l1 ++ l0))
    rw [show j + i + 1 + 1 - 1 - (i + 1) = j by omega]
    exact ⟨_, fun r => s.over (s.to hB (by omega) (by omega)) r⟩

/-- The same run with the text `sg` itself for the mark everywhere: the same number of steps, the same end. -/
theorem exit_pure (M d : Term) (n : Nat) : ∃ l, ∀ r, Hd (10 * n + 5) (on (sg ⬝ inp sg n ⬝ M ⬝ d) r) (on M (dv sg M n :: (l ++ r))) :=
  let ⟨l, h⟩ := ud_exit (sy_pure sg) M d n
  ⟨l, fun r => over (l := dv sg M n :: l) h r⟩

/-- With an exit whose head is neither `S` nor the mark (e.g. `I`), these are all the calls and all the steps. -/
theorem exit_all {M : Term} (hs : hdS M = false) (hk : hdK M = false) (d : Term) (n : Nat) {q m : Nat} {v : Term}
    (h : Run sg q m (K ⬝ inp K n ⬝ M ⬝ d) v) : q ≤ 2 * n + 1 ∧ m ≤ 10 * n + 5 := by
  obtain ⟨l, h1⟩ := exit M d n
  exact (h1 []).stuck ((ReturnBase.hdS_eq _ _).trans hs) ((ReturnBase.hdK_eq _ _).trans hk) h

/-- **Every arrival of the mark is one of these**: for an exit whose head is neither `S` nor the mark, a marked run from the start
that ends with the mark at the head has `q ≤ 2 n` calls, and exactly `4 q` steps if `q ≤ n`, exactly `4 n + 9 + 6 (q - n - 1)` if `q > n`. -/
theorem exit_at_all {M : Term} (hs : hdS M = false) (hkM : hdK M = false) (d : Term) (n : Nat) {q m : Nat} {v : Term}
    (h : Run sg q m (K ⬝ inp K n ⬝ M ⬝ d) v) (hk : hdK v = true) :
    q ≤ 2 * n ∧ (q ≤ n → m = 4 * q) ∧ (n < q → m = 4 * n + 9 + 6 * (q - n - 1)) := by
  have hq : q ≤ 2 * n := Nat.le_of_succ_le_succ (exit_all hs hkM d n (h.next hk)).1
  refine ⟨hq, fun hqn => ?_, fun hqn => ?_⟩
  · obtain ⟨l, h2⟩ := exit_at_up M d hqn
    exact Nat.le_antisymm (h.le ((h2 []).next ((ReturnBase.hdK_eq _ _).trans rfl)) (Nat.lt_succ_self q)) ((h2 []).le (h.next hk) (Nat.lt_succ_self q))
  · have hi : q - n - 1 < n := by omega
    obtain ⟨l, h2⟩ := exit_at_down M d hi
    have h2' := h2 []
    rw [show n + 1 + (q - n - 1) = q by omega] at h2'
    exact Nat.le_antisymm (h.le (h2'.next ((ReturnBase.hdK_eq _ _).trans rfl)) (Nat.lt_succ_self q)) (h2'.le (h.next hk) (Nat.lt_succ_self q))

/-! ## Sizes, marks, and the made tower is not in the start -/

theorem sg_pure : PureS sg := .app (.app .S .S) .S
theorem mt_pure {M : Term} (hM : PureS M) : ∀ j, PureS (mt M j)
  | 0 => hM
  | j + 1 => .app (.app .S sg_pure) (mt_pure hM j)
theorem inp_marks : ∀ n, Race.nK (inp K n) = n + 1
  | 0 => rfl
  | n + 1 => by
    show 0 + (0 + (1 + Race.nK (inp K n))) + (0 + (0 + 0 + 0)) = _
    rw [inp_marks n]; omega
theorem inp_size : ∀ n, sz (inp K n) = 7 * n + 6
  | 0 => rfl
  | n + 1 => by
    show 1 + (1 + (1 + sz (inp K n))) + (1 + 3) = _
    rw [inp_size n]; omega
theorem mt_size (M : Term) : ∀ j, sz (mt M j) = 4 * j + sz M
  | 0 => by show sz M = _; omega
  | j + 1 => by
    show 1 + 3 + sz (mt M j) = _
    rw [mt_size M j]; omega
/-- The start holds the mark exactly `n + 2` times (at the head, once in each unit, once in the bottom), for `M`, `d` over `S` or `I`. -/
theorem start_marks {M d : Term} (hM : Race.nK M = 0) (hd : Race.nK d = 0) (n : Nat) : Race.nK (K ⬝ inp K n ⬝ M ⬝ d) = n + 2 := by
  show 1 + Race.nK (inp K n) + Race.nK M + Race.nK d = _
  rw [inp_marks n, hM, hd]; omega
theorem start_size (d : Term) (n : Nat) : sz (K ⬝ inp K n ⬝ I ⬝ d) = 7 * n + 8 + sz d := by
  show 1 + sz (inp K n) + 1 + sz d = _
  rw [inp_size n]; omega

def nI : Term → Nat
  | .I => 1
  | .app f a => nI f + nI a
  | _ => 0
theorem nI_occ {s : Term} : ∀ {t : Term}, MonoRank.Occ s t → nI s ≤ nI t := by
  intro t h
  induction h with
  | refl => exact Nat.le_refl _
  | left _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)
  | right _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
theorem nI_pure {t : Term} (h : PureS t) : nI t = 0 := by
  induction h with
  | S => rfl
  | app _ _ ih1 ih2 => show nI _ + nI _ = 0; rw [ih1, ih2]
theorem inp_nI : ∀ n, nI (inp K n) = 0
  | 0 => rfl
  | n + 1 => by show 0 + (0 + (0 + nI (inp K n))) + (0 + (0 + 0 + 0)) = 0; rw [inp_nI n]
theorem mt_nI : ∀ j, nI (mt I j) = 1
  | 0 => rfl
  | j + 1 => by show 0 + (0 + 0 + 0) + nI (mt I j) = 1; rw [mt_nI j]
/-- **The made tower is made in the run**: for `n ≥ 1` the tower `mt I n` is not a subterm of the start `K (inp K n) I d`, `d` over `S`. -/
theorem mt_not_start {d : Term} (hd : PureS d) (n : Nat) (hn : 1 ≤ n) : ¬ MonoRank.Occ (mt I n) (K ⬝ inp K n ⬝ I ⬝ d) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro ho
  rcases UpDown.occ_app_inv ho with e | h1 | h1
  · cases e
  · rcases UpDown.occ_app_inv h1 with e | h2 | h2
    · cases e
    · have := nI_occ h2
      rw [mt_nI] at this
      exact absurd this (by show ¬ 1 ≤ 0 + nI (inp K (m + 1)); rw [inp_nI]; omega)
    · cases h2
  · have := nI_occ h1
    rw [mt_nI, nI_pure hd] at this
    exact absurd this (by omega)
end UpThenDown

