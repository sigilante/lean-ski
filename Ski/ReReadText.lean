import Ski.ReRead2
open Term HnfS

/-!
# The text need not be the layer head (UNIV-P4-FEEDBACK §236, Part 1)

Script: `notes/checks/univ/fb246_othertext.py` (registered prediction, held: n = 1..6, five passes, same arrivals and steps
as fb244, `tx` not a subterm of the start).  The review of `ReRead` (§236) found that there the layer heads and the bottom are
unmarked copies of the text `sg` itself.  Here the text is `tx = S S (S S)` (4 leaves); the towers are unchanged (`mt`, layers
`S sg ·`, bottom `M` resp. `sg`, visitor wrappers `sg`), so `sg` is no longer the text.

THE ONE HYPOTHESIS ON THE TEXT.  `Txt C`: for all `A`, `B`, in exactly 2 head steps `C A B` is `A B` followed by further
arguments (`∃ l, Hd 2 (C ⬝ A ⬝ B) (on A (B :: l))`).  Nothing else about `C` is used: the layer heads, bottoms and wrappers act
by `sg`'s own rule, computed.  `txt_sg`, `txt_tx`: both texts satisfy it (`sg A B → A B (S A B)`, `tx A B → S A (S S A) B →
A B (S S A B)`).  Every run lemma (`g_walk`, `g_cd_at`, `g_cd_end`, `g_rr_walk`, `g_rr_pass`, `g_rr_top`, `g_rr_at`) is proved
once for `Sy σ C R` and every theorem `*_gen` once for every `C` with `Txt C`; `countdown2_sg`, `reread_sg` re-derive
`ReRead.countdown2`, `ReRead.reread` (same statements) from them.

(a) TEXT `tx`, THE COUNTDOWN.  `countdown2'`: `Run tx` from `K (mt M n (dv K M n)) d`: exactly `n + 1` calls, then `M` at the head
after exactly `6 n + 2` steps, first argument `dv K M n`.  `countdown2_at'`: arrival `i ≤ n` after `i` calls and `6 i` steps on
`mt M (n - i) (dv K M n)`.  `countdown2_all'`, `countdown2_at_all'`: for `M` with head neither `S` nor the mark, no run is longer
and every arrival has `q ≤ n` calls and exactly `6 q` steps.  `countdown2_pure'`, `countdown2_pure_at'`: the pure run from
`tx (mt M n (dv tx M n)) d`, `tx` at the head where the mark was, at the same steps.
(b) TEXT `tx`, THE RE-READ (`n ≥ 1`, `T = mt sg n`).  `reread'`, `reread_pass'`, `reread_all'`, `reread_endless'`, `reread_never'`,
`reread_pure'`, `reread_zero'`: the statements of `ReRead` with `Run tx` for `Run sg` (and `tx` for `sg` as the pure run's head
and in its visitor `vs tx T 0 = S tx T`; the wrappers `vs (k + 1) = sg (vs k)` stay `sg`).
(c) THE COUNTS.  `nO p t` counts the subterm positions of `t` equal to `p`; `nO_eq_zero_iff`: `nO p t = 0 ↔ ¬ Occ p t`.
`nO_tx_mt`: `nO tx (mt M n) = nO tx M`; `tx_not_mt`, `tx_not_mt_sg`: `tx` is not a subterm of `mt M n` when not of `M`, nor of
`mt sg n`.  `counts'` (for `M`, `d` holding neither the mark nor `tx`), `reread_counts'` (`M = sg`): the marked start holds the
mark exactly twice and `tx` nowhere; the pure start `tx (mt M n (S tx (mt M n))) d` holds `tx` exactly twice (head and visitor,
the mark's two places) and the mark nowhere; the tower holds neither.  `old_counts`, `old_counts_I`: the review's numbers for
the OLD text, proved: `countdown2`'s start holds `sg` exactly `2 n` times (`M`, `d` without `sg`; e.g. `M = I`, `d = S`), the
re-read's start `2 (n + 1)` times.

WHAT THIS IS NOT.
* The towers still hold `n` (resp. `n + 1`) copies of the 3-leaf term `sg` each, twice in the start (`nO_sg_mt`); they are no
  longer copies of the text, but they are fixed pure-S code that comes to the head at every layer walked.  What is removed is
  only that this code is the text.
* Nothing new is moved, decremented or built; the arrivals and steps are those of `ReRead`, read with another text.
* `nO` counts positions of one given term; it says nothing about other terms that behave like the text.
* The list behind the first argument is not described; which copy of the mark each call uses is not stated; for the pure run
  only the head and first argument at the given steps are stated; nothing about machines or universality.


AFTER REVIEW.
* Every theorem was checked against the statement given for it above.  The headline theorems depend on `propext` and
  `Quot.sound` only.  The claim "same statements" was checked for all thirteen: each `*_gen` theorem instantiated at `sg`
  has exactly the type of the matching `ReRead` theorem (`countdown2`, `_at`, `_pure`, `_pure_at`, `_all`, `_at_all`,
  `reread`, `_pass`, `_pure`, `_endless`, `_never`, `_all`, `_zero`), and the check is by `rfl` on the theorems.
* What `Txt C` says: within two head steps the text only passes control, `C A B` becoming `A B` followed by further
  arguments.  So the text does none of the run's work.  Every layer, the re-read bottom and every wrapper acts by the rule of
  `sg`, and the wrappers `sg ⬝ vs k` are built in the run.  The title's claim is true as stated: the text need not be the
  layer head.  It is not a claim that the run is driven by the text.  The code that drives it, `sg`, is in the start
  unmarked at `2 n` positions (countdown, `M`, `d` without `sg`) and `2 (n + 1)` positions (re-read, `d` without `sg`), as
  `old_counts` proves for the marked starts.
* "Head neither `S` nor the mark" (`countdown2_all'`, `countdown2_at_all'`): on the atoms `S`, `K`, `I` this means the head
  of `M` is `I`.  The hypothesis has the witness `M = I`.
* `counts'` and `reread_counts'` count the positions equal to the one term `tx`.  `old_counts` assumes `M` holds no `sg`
  for both conjuncts, although the second conjunct (the re-read start) does not use that assumption.
* This module covers `ReRead` only.  The increment of `ReRead2` still has `sg` as its text and as its layer heads.
-/

namespace ReReadText
open PausedCounter (sg Sy sy_marks sy_pure)
open ParityReader (hdS hdK)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open SelfStop (Run)
open UpThenDown (mt dv)
open ReRead (vs unwrap st rr_cover rr_unique mt_add)

/-- The other text: `S S (S S)`, 4 leaves. -/
def tx : Term := S ⬝ S ⬝ (S ⬝ S)

/-- THE ONLY HYPOTHESIS ON A TEXT `C`: in exactly 2 head steps `C A B` is `A B` followed by further arguments. -/
def Txt (C : Term) : Prop := ∀ A B, ∃ l, Hd 2 (C ⬝ A ⬝ B) (on A (B :: l))

theorem txt_sg : Txt sg := fun A B => ⟨[S ⬝ A ⬝ B], .of_runH rfl⟩
theorem txt_tx : Txt tx := fun A B => ⟨[S ⬝ S ⬝ A ⬝ B], .of_runH rfl⟩

/-! ## The rules, for any text -/

section
variable {C : Term} (hC : Txt C)
include hC

/-- A layer `S sg x` on `V = S σ w`: the text on `[S sg x V, B]` comes in 6 steps to `σ` on `[x V, w (x V)]`. -/
theorem walk_run (σ w x B : Term) : ∃ l, Hd 6 (C ⬝ (S ⬝ sg ⬝ x ⬝ (S ⬝ σ ⬝ w)) ⬝ B)
    (on (σ ⬝ (x ⬝ (S ⬝ σ ⬝ w)) ⬝ (w ⬝ (x ⬝ (S ⬝ σ ⬝ w)))) l) := by
  obtain ⟨l, h⟩ := hC (S ⬝ sg ⬝ x ⬝ (S ⬝ σ ⬝ w)) B
  have h2 : Hd 4 (S ⬝ sg ⬝ x ⬝ (S ⬝ σ ⬝ w) ⬝ B)
      (on (σ ⬝ (x ⬝ (S ⬝ σ ⬝ w)) ⬝ (w ⬝ (x ⬝ (S ⬝ σ ⬝ w)))) [S ⬝ (S ⬝ σ ⬝ w) ⬝ (x ⬝ (S ⬝ σ ⬝ w)), B]) := .of_runH rfl
  exact ⟨_, h.trans (over h2 l)⟩

/-- The bottom: the text on `[M V, B]` comes in 2 steps to `M` with first argument `V`. -/
theorem bottom_run (M V B : Term) : ∃ l, Hd 2 (C ⬝ (M ⬝ V) ⬝ B) (on M (V :: l)) :=
  let ⟨l, h⟩ := hC (M ⬝ V) B; ⟨B :: l, h⟩

/-- One layer down in pass `k`: the text on `[S sg x (vs k), B]` comes in `6 + 2 k` steps to `σ` on `[x (vs k), T (x (vs k))]`. -/
theorem step_run (σ T x B : Term) (k : Nat) : ∃ l, Hd (6 + 2 * k) (C ⬝ (S ⬝ sg ⬝ x ⬝ vs σ T k) ⬝ B)
    (on (σ ⬝ (x ⬝ vs σ T k) ⬝ (T ⬝ (x ⬝ vs σ T k))) l) := by
  obtain ⟨l0, h0⟩ := hC (S ⬝ sg ⬝ x ⬝ vs σ T k) B
  have h1 : Hd 3 (S ⬝ sg ⬝ x ⬝ vs σ T k ⬝ B)
      (on (vs σ T k ⬝ (x ⬝ vs σ T k) ⬝ (S ⬝ vs σ T k ⬝ (x ⬝ vs σ T k))) [B]) := .of_runH rfl
  obtain ⟨l, h⟩ := unwrap σ T k (x ⬝ vs σ T k) (S ⬝ vs σ T k ⬝ (x ⬝ vs σ T k))
  have h2 := h0.trans ((over h1 l0).trans (over h ([B] ++ l0)))
  rw [show 2 + (3 + (2 * k + 1)) = 6 + 2 * k by omega] at h2
  exact ⟨_, h2⟩

/-- The re-read bottom in pass `k`: the text on `[sg (vs k), B]` comes in `5 + 2 k` steps to `σ` on `[B, T B]`. -/
theorem reread_run (σ T B : Term) (k : Nat) : ∃ l, Hd (5 + 2 * k) (C ⬝ (sg ⬝ vs σ T k) ⬝ B) (on (σ ⬝ B ⬝ (T ⬝ B)) l) := by
  obtain ⟨l0, h0⟩ := hC (sg ⬝ vs σ T k) B
  have h1 : Hd 2 (sg ⬝ vs σ T k ⬝ B) (on (vs σ T k ⬝ B ⬝ (S ⬝ vs σ T k ⬝ B)) []) := .of_runH rfl
  obtain ⟨l, h⟩ := unwrap σ T k B (S ⬝ vs σ T k ⬝ B)
  have h2 := h0.trans ((over h1 l0).trans (over h ([] ++ l0)))
  rw [show 2 + (2 + (2 * k + 1)) = 5 + 2 * k by omega] at h2
  exact ⟨_, h2⟩
end

/-! ## The runs, for any text, for the marked run and for the pure run -/

section
variable {C σ : Term} {R : Nat → Nat → Term → Term → Prop} (hC : Txt C)
include hC

/-- Down to the bottom: from the text on `[mt M m V, B]`, after `m` calls and `6 m` steps on `[M V, B']`. -/
theorem g_walk (s : Sy σ C R) (M w : Term) : ∀ m B, ∃ B' l, R m (6 * m) (σ ⬝ (mt M m ⬝ (S ⬝ σ ⬝ w)) ⬝ B) (on (σ ⬝ (M ⬝ (S ⬝ σ ⬝ w)) ⬝ B') l)
  | 0, B => ⟨B, [], s.to (s.hd (.refl _)) rfl rfl⟩
  | m + 1, B => by
    obtain ⟨l, h1⟩ := walk_run hC σ w (mt M m) B
    obtain ⟨B', l', h2⟩ := g_walk s M w m (w ⬝ (mt M m ⬝ (S ⬝ σ ⬝ w)))
    exact ⟨B', l' ++ l, s.to (s.tr (s.call [mt M (m + 1) ⬝ (S ⬝ σ ⬝ w), B]) (s.tr (s.hd h1) (s.over h2 l))) (by omega) (by omega)⟩

/-- Arrival `i ≤ n`: after `i` calls and `6 i` steps the text is on `mt M (n - i) V`, `V = S σ w`. -/
theorem g_cd_at (s : Sy σ C R) (M w d : Term) {n i : Nat} (hi : i ≤ n) :
    ∃ z l, R i (6 * i) (σ ⬝ (mt M n ⬝ (S ⬝ σ ⬝ w)) ⬝ d) (on (σ ⬝ (mt M (n - i) ⬝ (S ⬝ σ ⬝ w)) ⬝ z) l) := by
  have e : mt M n = mt (mt M (n - i)) i := by rw [← mt_add, Nat.sub_add_cancel hi]
  rw [e]
  exact g_walk hC s (mt M (n - i)) w i d

/-- The end: `n + 1` calls, `6 n + 2` steps, then `M` at the head with first argument `S σ w`. -/
theorem g_cd_end (s : Sy σ C R) (M w d : Term) (n : Nat) :
    ∃ l, R (n + 1) (6 * n + 2) (σ ⬝ (mt M n ⬝ (S ⬝ σ ⬝ w)) ⬝ d) (on M ((S ⬝ σ ⬝ w) :: l)) := by
  obtain ⟨B', l, h⟩ := g_walk hC s M w n d
  obtain ⟨l', h1⟩ := bottom_run hC M (S ⬝ σ ⬝ w) B'
  exact ⟨_, s.to (s.tr h (s.tr (s.call ((M ⬝ (S ⬝ σ ⬝ w)) :: B' :: l)) (s.hd (over h1 l)))) (by omega) (by omega)⟩

/-- The walk of pass `k`. -/
theorem g_rr_walk (s : Sy σ C R) (T : Term) (k : Nat) : ∀ i m B, ∃ B' l,
    R i (i * (6 + 2 * k)) (σ ⬝ (mt sg (m + i) ⬝ vs σ T k) ⬝ B) (on (σ ⬝ (mt sg m ⬝ vs σ T k) ⬝ B') l)
  | 0, m, B => ⟨B, [], s.to (s.hd (.refl _)) rfl (Nat.zero_mul _).symm⟩
  | i + 1, m, B => by
    obtain ⟨l, h1⟩ := step_run hC σ T (mt sg (m + i)) B k
    obtain ⟨B', l', h2⟩ := g_rr_walk s T k i m (T ⬝ (mt sg (m + i) ⬝ vs σ T k))
    refine ⟨B', l' ++ l, s.to (s.tr (s.call [mt sg (m + (i + 1)) ⬝ vs σ T k, B]) (s.tr (s.hd h1) (s.over h2 l))) (by omega) ?_⟩
    rw [Nat.add_mul i 1 (6 + 2 * k), Nat.one_mul]; omega

/-- One whole pass (`n ≥ 1`). -/
theorem g_rr_pass (s : Sy σ C R) {n : Nat} (hn : 1 ≤ n) (k : Nat) (B : Term) : ∃ l,
    R (n + 1) (n * (6 + 2 * k) + (5 + 2 * k)) (σ ⬝ (mt sg n ⬝ vs σ (mt sg n) k) ⬝ B)
      (on (σ ⬝ (mt sg n ⬝ vs σ (mt sg n) (k + 1)) ⬝ (mt sg n ⬝ (mt sg n ⬝ vs σ (mt sg n) (k + 1)))) l) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨B', l0, h0⟩ := g_rr_walk hC s (mt sg (m + 1)) k m 1 B
  rw [Nat.add_comm 1 m] at h0
  obtain ⟨l1, h1⟩ := step_run hC σ (mt sg (m + 1)) sg B' k
  obtain ⟨l2, h2⟩ := reread_run hC σ (mt sg (m + 1)) (mt sg (m + 1) ⬝ (sg ⬝ vs σ (mt sg (m + 1)) k)) k
  have hA := s.tr h0 (s.tr (s.call ((mt sg 1 ⬝ vs σ (mt sg (m + 1)) k) :: B' :: l0)) (s.hd (over h1 l0)))
  have hB := s.tr hA (s.tr (s.call ((sg ⬝ vs σ (mt sg (m + 1)) k) :: (mt sg (m + 1) ⬝ (sg ⬝ vs σ (mt sg (m + 1)) k)) :: (l1 ++ l0)))
    (s.hd (over h2 (l1 ++ l0))))
  refine ⟨_, s.to hB (by omega) ?_⟩
  rw [Nat.add_mul m 1 (6 + 2 * k), Nat.one_mul]; omega

/-- The first arrival of pass `k`. -/
theorem g_rr_top (s : Sy σ C R) {n : Nat} (hn : 1 ≤ n) (d : Term) : ∀ k, ∃ z l,
    R (k * (n + 1)) (st n k) (σ ⬝ (mt sg n ⬝ vs σ (mt sg n) 0) ⬝ d) (on (σ ⬝ (mt sg n ⬝ vs σ (mt sg n) k) ⬝ z) l)
  | 0 => ⟨d, [], s.to (s.hd (.refl _)) (Nat.zero_mul _).symm rfl⟩
  | k + 1 => by
    obtain ⟨z, l, h0⟩ := g_rr_top s hn d k
    obtain ⟨l', h1⟩ := g_rr_pass hC s hn k z
    exact ⟨_, _, s.to (s.tr h0 (s.over h1 l)) (by rw [Nat.add_mul k 1 (n + 1), Nat.one_mul]) rfl⟩

/-- Every arrival: pass `k`, place `i ≤ n`. -/
theorem g_rr_at (s : Sy σ C R) {n : Nat} (hn : 1 ≤ n) (d : Term) (k : Nat) {i : Nat} (hi : i ≤ n) : ∃ z l,
    R (k * (n + 1) + i) (st n k + i * (6 + 2 * k)) (σ ⬝ (mt sg n ⬝ vs σ (mt sg n) 0) ⬝ d)
      (on (σ ⬝ (mt sg (n - i) ⬝ vs σ (mt sg n) k) ⬝ z) l) := by
  obtain ⟨z, l, h0⟩ := g_rr_top hC s hn d k
  obtain ⟨B', l', h1⟩ := g_rr_walk hC s (mt sg n) k i (n - i) z
  rw [Nat.sub_add_cancel hi] at h1
  exact ⟨B', _, s.tr h0 (s.over h1 l)⟩
end


/-! ## The theorems, once for every text `C` with `Txt C` -/

section
variable {C : Term} (hC : Txt C)
include hC

/-- The mark-free countdown from two marks, text `C`. -/
theorem countdown2_gen (M d : Term) (n : Nat) : ∃ l, ∀ r, Run C (n + 1) (6 * n + 2) (on (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) r)
    (on M (dv K M n :: (l ++ r))) :=
  let ⟨l, h⟩ := g_cd_end hC (sy_marks C) M (mt M n) d n
  ⟨l, fun r => (sy_marks C).over (l := dv K M n :: l) h r⟩

theorem countdown2_at_gen (M d : Term) {n i : Nat} (hi : i ≤ n) : ∃ z l, ∀ r, Run C i (6 * i) (on (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) r)
    (on (K ⬝ (mt M (n - i) ⬝ dv K M n) ⬝ z) (l ++ r)) :=
  let ⟨z, l, h⟩ := g_cd_at hC (sy_marks C) M (mt M n) d hi
  ⟨z, l, fun r => (sy_marks C).over h r⟩

theorem countdown2_pure_gen (M d : Term) (n : Nat) : ∃ l, ∀ r, Hd (6 * n + 2) (on (C ⬝ (mt M n ⬝ dv C M n) ⬝ d) r)
    (on M (dv C M n :: (l ++ r))) :=
  let ⟨l, h⟩ := g_cd_end hC (sy_pure C) M (mt M n) d n
  ⟨l, fun r => over (l := dv C M n :: l) h r⟩

theorem countdown2_pure_at_gen (M d : Term) {n i : Nat} (hi : i ≤ n) : ∃ z l, ∀ r, Hd (6 * i) (on (C ⬝ (mt M n ⬝ dv C M n) ⬝ d) r)
    (on (C ⬝ (mt M (n - i) ⬝ dv C M n) ⬝ z) (l ++ r)) :=
  let ⟨z, l, h⟩ := g_cd_at hC (sy_pure C) M (mt M n) d hi
  ⟨z, l, fun r => over h r⟩

theorem countdown2_all_gen {M : Term} (hs : hdS M = false) (hk : hdK M = false) (d : Term) (n : Nat) {q m : Nat} {v : Term}
    (h : Run C q m (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) v) : q ≤ n + 1 ∧ m ≤ 6 * n + 2 := by
  obtain ⟨l, h1⟩ := countdown2_gen hC M d n
  exact (h1 []).stuck ((ReturnBase.hdS_eq _ _).trans hs) ((ReturnBase.hdK_eq _ _).trans hk) h

theorem countdown2_at_all_gen {M : Term} (hs : hdS M = false) (hkM : hdK M = false) (d : Term) (n : Nat) {q m : Nat} {v : Term}
    (h : Run C q m (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) v) (hk : hdK v = true) : q ≤ n ∧ m = 6 * q := by
  have hq : q ≤ n := Nat.le_of_succ_le_succ (countdown2_all_gen hC hs hkM d n (h.next hk)).1
  refine ⟨hq, ?_⟩
  obtain ⟨z, l, h2⟩ := countdown2_at_gen hC M d hq
  exact Nat.le_antisymm (h.le ((h2 []).next ((ReturnBase.hdK_eq _ _).trans rfl)) (Nat.lt_succ_self q))
    ((h2 []).le (h.next hk) (Nat.lt_succ_self q))

/-- The re-read loop, text `C`. -/
theorem reread_gen (d : Term) {n : Nat} (hn : 1 ≤ n) (k : Nat) {i : Nat} (hi : i ≤ n) : ∃ z l, ∀ r,
    Run C (k * (n + 1) + i) (st n k + i * (6 + 2 * k)) (on (K ⬝ (mt sg n ⬝ vs K (mt sg n) 0) ⬝ d) r)
      (on (K ⬝ (mt sg (n - i) ⬝ vs K (mt sg n) k) ⬝ z) (l ++ r)) :=
  let ⟨z, l, h⟩ := g_rr_at hC (sy_marks C) hn d k hi
  ⟨z, l, fun r => (sy_marks C).over h r⟩

theorem reread_pass_gen {n : Nat} (hn : 1 ≤ n) (k : Nat) (B : Term) : ∃ l, ∀ r,
    Run C (n + 1) (n * (6 + 2 * k) + (5 + 2 * k)) (on (K ⬝ (mt sg n ⬝ vs K (mt sg n) k) ⬝ B) r)
      (on (K ⬝ (mt sg n ⬝ vs K (mt sg n) (k + 1)) ⬝ (mt sg n ⬝ (mt sg n ⬝ vs K (mt sg n) (k + 1)))) (l ++ r)) :=
  let ⟨l, h⟩ := g_rr_pass hC (sy_marks C) hn k B
  ⟨l, fun r => (sy_marks C).over h r⟩

theorem reread_pure_gen (d : Term) {n : Nat} (hn : 1 ≤ n) (k : Nat) {i : Nat} (hi : i ≤ n) : ∃ z l, ∀ r,
    Hd (st n k + i * (6 + 2 * k)) (on (C ⬝ (mt sg n ⬝ vs C (mt sg n) 0) ⬝ d) r)
      (on (C ⬝ (mt sg (n - i) ⬝ vs C (mt sg n) k) ⬝ z) (l ++ r)) :=
  let ⟨z, l, h⟩ := g_rr_at hC (sy_pure C) hn d k hi
  ⟨z, l, fun r => over h r⟩

theorem reread_endless_gen (d : Term) {n : Nat} (hn : 1 ≤ n) (q : Nat) : ∃ m v, Run C (q + 1) m (K ⬝ (mt sg n ⬝ vs K (mt sg n) 0) ⬝ d) v := by
  obtain ⟨k, i, hi, e⟩ := rr_cover n q
  obtain ⟨z, l, h⟩ := reread_gen hC d hn k hi
  rw [← e] at h
  exact ⟨_, _, (h []).next ((ReturnBase.hdK_eq _ _).trans rfl)⟩

theorem reread_never_gen (d : Term) {n : Nat} (hn : 1 ≤ n) {q m : Nat} {v : Term} (h : Run C q m (K ⬝ (mt sg n ⬝ vs K (mt sg n) 0) ⬝ d) v) :
    hdS v = true ∨ hdK v = true := by
  cases hs : hdS v with
  | true => exact .inl rfl
  | false =>
    cases hk : hdK v with
    | true => exact .inr rfl
    | false =>
      obtain ⟨m', v', h1⟩ := reread_endless_gen hC d hn q
      exact absurd (h.stuck hs hk h1).1 (Nat.not_succ_le_self q)

theorem reread_all_gen (d : Term) {n : Nat} (hn : 1 ≤ n) {q m : Nat} {v : Term} (h : Run C q m (K ⬝ (mt sg n ⬝ vs K (mt sg n) 0) ⬝ d) v)
    (hk : hdK v = true) : ∃ k i, i ≤ n ∧ q = k * (n + 1) + i ∧ m = st n k + i * (6 + 2 * k) ∧
      ∀ k' i', i' ≤ n → q = k' * (n + 1) + i' → k' = k ∧ i' = i := by
  obtain ⟨k, i, hi, e⟩ := rr_cover n q
  obtain ⟨z, l, h2⟩ := reread_gen hC d hn k hi
  have h2' := h2 []
  rw [← e] at h2'
  refine ⟨k, i, hi, e, Nat.le_antisymm (h.le (h2'.next ((ReturnBase.hdK_eq _ _).trans rfl)) (Nat.lt_succ_self _))
    (h2'.le (h.next hk) (Nat.lt_succ_self _)), fun k' i' hi' e' => rr_unique hi' hi (e'.symm.trans e)⟩

theorem reread_zero_gen (d : Term) : ∃ l, ∀ r, Run C 1 5 (on (K ⬝ (mt sg 0 ⬝ vs K (mt sg 0) 0) ⬝ d) r) (on (K ⬝ d ⬝ (sg ⬝ d)) (l ++ r)) := by
  obtain ⟨l, h⟩ := reread_run hC K sg d 0
  have s := sy_marks C
  exact ⟨l, fun r => s.over (s.to (s.tr (s.call [sg ⬝ vs K sg 0, d]) (s.hd h)) (by omega) (by omega)) r⟩
end

/-! ## The old text recovered: the generic theorems at `sg` give `ReRead`'s statements -/

theorem countdown2_sg (M d : Term) (n : Nat) : ∃ l, ∀ r, Run sg (n + 1) (6 * n + 2) (on (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) r)
    (on M (dv K M n :: (l ++ r))) := countdown2_gen txt_sg M d n
theorem reread_sg (d : Term) {n : Nat} (hn : 1 ≤ n) (k : Nat) {i : Nat} (hi : i ≤ n) : ∃ z l, ∀ r,
    Run sg (k * (n + 1) + i) (st n k + i * (6 + 2 * k)) (on (K ⬝ (mt sg n ⬝ vs K (mt sg n) 0) ⬝ d) r)
      (on (K ⬝ (mt sg (n - i) ⬝ vs K (mt sg n) k) ⬝ z) (l ++ r)) := reread_gen txt_sg d hn k hi

/-! ## (a) The countdown with the text `tx` -/

/-- **THE MARK-FREE COUNTDOWN, TEXT `tx = S S (S S)`.**  `K` marks `tx`; the layers `S sg ·` keep `sg`.  For every `M`, `d`,
`n` and all further arguments: exactly `n + 1` calls, then `M` at the head after exactly `6 n + 2` steps, first argument `dv K M n`. -/
theorem countdown2' (M d : Term) (n : Nat) : ∃ l, ∀ r, Run tx (n + 1) (6 * n + 2) (on (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) r)
    (on M (dv K M n :: (l ++ r))) := countdown2_gen txt_tx M d n
/-- Arrival `i ≤ n`, text `tx`: after exactly `i` calls and `6 i` steps the mark is at the head on `mt M (n - i) (dv K M n)`. -/
theorem countdown2_at' (M d : Term) {n i : Nat} (hi : i ≤ n) : ∃ z l, ∀ r, Run tx i (6 * i) (on (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) r)
    (on (K ⬝ (mt M (n - i) ⬝ dv K M n) ⬝ z) (l ++ r)) := countdown2_at_gen txt_tx M d hi
/-- The pure run, `tx` at the head in place of the mark (start `tx (mt M n (S tx (mt M n))) d`). -/
theorem countdown2_pure' (M d : Term) (n : Nat) : ∃ l, ∀ r, Hd (6 * n + 2) (on (tx ⬝ (mt M n ⬝ dv tx M n) ⬝ d) r)
    (on M (dv tx M n :: (l ++ r))) := countdown2_pure_gen txt_tx M d n
theorem countdown2_pure_at' (M d : Term) {n i : Nat} (hi : i ≤ n) : ∃ z l, ∀ r, Hd (6 * i) (on (tx ⬝ (mt M n ⬝ dv tx M n) ⬝ d) r)
    (on (tx ⬝ (mt M (n - i) ⬝ dv tx M n) ⬝ z) (l ++ r)) := countdown2_pure_at_gen txt_tx M d hi
/-- For `M` whose head is neither `S` nor the mark: no marked run (text `tx`) has more calls or steps. -/
theorem countdown2_all' {M : Term} (hs : hdS M = false) (hk : hdK M = false) (d : Term) (n : Nat) {q m : Nat} {v : Term}
    (h : Run tx q m (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) v) : q ≤ n + 1 ∧ m ≤ 6 * n + 2 := countdown2_all_gen txt_tx hs hk d n h
/-- **Every arrival** (text `tx`, such `M`): `q ≤ n` calls and exactly `6 q` steps. -/
theorem countdown2_at_all' {M : Term} (hs : hdS M = false) (hkM : hdK M = false) (d : Term) (n : Nat) {q m : Nat} {v : Term}
    (h : Run tx q m (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) v) (hk : hdK v = true) : q ≤ n ∧ m = 6 * q :=
  countdown2_at_all_gen txt_tx hs hkM d n h hk

/-! ## (b) The re-read with the text `tx` -/

/-- **THE RE-READ LOOP, TEXT `tx`.**  `T = mt sg n`, `n ≥ 1` (layers `S sg ·` over the bottom `sg`, which is no longer the text).
For every `d`, pass `k`, `i ≤ n`: after exactly `k (n + 1) + i` calls and `st n k + i (6 + 2 k)` steps the mark is at the head on
`mt sg (n - i) (vs K T k)`. -/
theorem reread' (d : Term) {n : Nat} (hn : 1 ≤ n) (k : Nat) {i : Nat} (hi : i ≤ n) : ∃ z l, ∀ r,
    Run tx (k * (n + 1) + i) (st n k + i * (6 + 2 * k)) (on (K ⬝ (mt sg n ⬝ vs K (mt sg n) 0) ⬝ d) r)
      (on (K ⬝ (mt sg (n - i) ⬝ vs K (mt sg n) k) ⬝ z) (l ++ r)) := reread_gen txt_tx d hn k hi
theorem reread_pass' {n : Nat} (hn : 1 ≤ n) (k : Nat) (B : Term) : ∃ l, ∀ r,
    Run tx (n + 1) (n * (6 + 2 * k) + (5 + 2 * k)) (on (K ⬝ (mt sg n ⬝ vs K (mt sg n) k) ⬝ B) r)
      (on (K ⬝ (mt sg n ⬝ vs K (mt sg n) (k + 1)) ⬝ (mt sg n ⬝ (mt sg n ⬝ vs K (mt sg n) (k + 1)))) (l ++ r)) :=
  reread_pass_gen txt_tx hn k B
/-- The pure run, `tx` for the mark: at the same steps `tx` at the head on `mt sg (n - i) (vs tx T k)`. -/
theorem reread_pure' (d : Term) {n : Nat} (hn : 1 ≤ n) (k : Nat) {i : Nat} (hi : i ≤ n) : ∃ z l, ∀ r,
    Hd (st n k + i * (6 + 2 * k)) (on (tx ⬝ (mt sg n ⬝ vs tx (mt sg n) 0) ⬝ d) r)
      (on (tx ⬝ (mt sg (n - i) ⬝ vs tx (mt sg n) k) ⬝ z) (l ++ r)) := reread_pure_gen txt_tx d hn k hi
theorem reread_endless' (d : Term) {n : Nat} (hn : 1 ≤ n) (q : Nat) : ∃ m v, Run tx (q + 1) m (K ⬝ (mt sg n ⬝ vs K (mt sg n) 0) ⬝ d) v :=
  reread_endless_gen txt_tx d hn q
theorem reread_never' (d : Term) {n : Nat} (hn : 1 ≤ n) {q m : Nat} {v : Term} (h : Run tx q m (K ⬝ (mt sg n ⬝ vs K (mt sg n) 0) ⬝ d) v) :
    hdS v = true ∨ hdK v = true := reread_never_gen txt_tx d hn h
/-- **These are all the arrivals** (text `tx`). -/
theorem reread_all' (d : Term) {n : Nat} (hn : 1 ≤ n) {q m : Nat} {v : Term} (h : Run tx q m (K ⬝ (mt sg n ⬝ vs K (mt sg n) 0) ⬝ d) v)
    (hk : hdK v = true) : ∃ k i, i ≤ n ∧ q = k * (n + 1) + i ∧ m = st n k + i * (6 + 2 * k) ∧
      ∀ k' i', i' ≤ n → q = k' * (n + 1) + i' → k' = k ∧ i' = i := reread_all_gen txt_tx d hn h hk
/-- `n = 0`, text `tx`: one call and 5 steps, then the mark is on `[d, sg d]`. -/
theorem reread_zero' (d : Term) : ∃ l, ∀ r, Run tx 1 5 (on (K ⬝ (mt sg 0 ⬝ vs K (mt sg 0) 0) ⬝ d) r) (on (K ⬝ d ⬝ (sg ⬝ d)) (l ++ r)) :=
  reread_zero_gen txt_tx d

/-! ## (c) The counts: marks, and occurrences of a text -/

open MonoRank (Occ)

/-- The number of places (subterm positions) at which `p` occurs in `t`. -/
def nO (p : Term) : Term → Nat
  | .app f a => (if f ⬝ a = p then 1 else 0) + (nO p f + nO p a)
  | t => if t = p then 1 else 0

theorem nO_app_ne {p f a : Term} (h : f ⬝ a ≠ p) : nO p (f ⬝ a) = nO p f + nO p a := by
  show (if f ⬝ a = p then 1 else 0) + _ = _
  rw [if_neg h, Nat.zero_add]
theorem ne_l {f a g b : Term} (h : f ≠ g) : f ⬝ a ≠ g ⬝ b := fun e => h (Term.app.inj e).1
theorem ne_r {f a g b : Term} (h : a ≠ b) : f ⬝ a ≠ g ⬝ b := fun e => h (Term.app.inj e).2

/-- An occurrence is counted. -/
theorem occ_pos {p : Term} : ∀ {t : Term}, Occ p t → 0 < nO p t := by
  intro t h
  induction h with
  | refl =>
    cases p with
    | app f a => show 0 < (if f ⬝ a = f ⬝ a then 1 else 0) + _; rw [if_pos rfl]; omega
    | S => show 0 < (if S = S then 1 else 0); rw [if_pos rfl]; omega
    | K => show 0 < (if K = K then 1 else 0); rw [if_pos rfl]; omega
    | I => show 0 < (if I = I then 1 else 0); rw [if_pos rfl]; omega
  | @left f g _ ih => show 0 < (if f ⬝ g = p then 1 else 0) + (nO p f + nO p g); omega
  | @right f g _ ih => show 0 < (if f ⬝ g = p then 1 else 0) + (nO p f + nO p g); omega

/-- No occurrence, count zero. -/
theorem nO_zero {p : Term} : ∀ {t : Term}, ¬ Occ p t → nO p t = 0
  | .app f a, h => by
    rw [nO_app_ne (fun e => h (e ▸ .refl)), nO_zero (fun o => h (.left o)), nO_zero (fun o => h (.right o))]
  | .S, h => by show (if S = p then 1 else 0) = 0; rw [if_neg (fun (e : S = p) => h (e ▸ .refl))]
  | .K, h => by show (if K = p then 1 else 0) = 0; rw [if_neg (fun (e : K = p) => h (e ▸ .refl))]
  | .I, h => by show (if I = p then 1 else 0) = 0; rw [if_neg (fun (e : I = p) => h (e ▸ .refl))]

/-- So `nO p t = 0` says exactly that `p` is not a subterm of `t`. -/
theorem nO_eq_zero_iff {p t : Term} : nO p t = 0 ↔ ¬ Occ p t :=
  ⟨fun h o => absurd (occ_pos o) (by rw [h]; exact Nat.lt_irrefl 0), nO_zero⟩

/-- **A layer holds no copy of `tx`**: `nO tx (mt M n) = nO tx M` for every `M` and `n`. -/
theorem nO_tx_mt (M : Term) : ∀ n, nO tx (mt M n) = nO tx M
  | 0 => rfl
  | n + 1 => by
    show nO tx (S ⬝ sg ⬝ mt M n) = _
    rw [nO_app_ne (fun e => by cases e), nO_tx_mt M n, show nO tx (S ⬝ sg) = 0 from rfl, Nat.zero_add]

/-- **`tx` is not in the tower**: not in `mt M n` when it is not in `M`; not in `mt sg n` (every `n`). -/
theorem tx_not_mt {M : Term} (hM : ¬ Occ tx M) (n : Nat) : ¬ Occ tx (mt M n) :=
  nO_eq_zero_iff.mp ((nO_tx_mt M n).trans (nO_eq_zero_iff.mpr hM))
theorem tx_not_mt_sg (n : Nat) : ¬ Occ tx (mt sg n) := tx_not_mt (nO_eq_zero_iff.mp rfl) n

/-- The count of `p = S S Q` in a start `σ (T (S σ T)) d`, `σ` neither `S` nor `S S`: twice `σ`'s, twice `T`'s, and `d`'s. -/
theorem nO_start {Q σ T d : Term} (h1 : σ ≠ S) (h2 : σ ≠ S ⬝ S) (h3 : S ⬝ σ ⬝ T ≠ Q) :
    nO (S ⬝ S ⬝ Q) (σ ⬝ (T ⬝ (S ⬝ σ ⬝ T)) ⬝ d) = 2 * nO (S ⬝ S ⬝ Q) σ + 2 * nO (S ⬝ S ⬝ Q) T + nO (S ⬝ S ⬝ Q) d := by
  have hS : nO (S ⬝ S ⬝ Q) S = 0 := nO_zero (fun o => by cases o)
  rw [nO_app_ne (f := σ ⬝ (T ⬝ (S ⬝ σ ⬝ T))) (a := d) (ne_l (ne_l h1)),
    nO_app_ne (f := σ) (a := T ⬝ (S ⬝ σ ⬝ T)) (ne_l h2),
    nO_app_ne (f := T) (a := S ⬝ σ ⬝ T) (ne_r h3),
    nO_app_ne (f := S ⬝ σ) (a := T) (ne_l (ne_r h1)),
    nO_app_ne (f := S) (a := σ) (ne_l (fun e => by cases e)), hS]
  omega

/-- **THE COUNTS, TEXT `tx`.**  For `M`, `d` holding neither the mark nor `tx`: the marked start `K (mt M n (dv K M n)) d`
holds the mark exactly twice and `tx` nowhere; the pure start `tx (mt M n (dv tx M n)) d` holds `tx` exactly twice and the mark
nowhere; the tower `mt M n` holds neither.  So the two copies of `tx` in the pure start are the head and the one in the visitor
`S tx (mt M n)`: the two places where the mark stands in the marked start. -/
theorem counts' {M d : Term} (hMk : Race.nK M = 0) (hdk : Race.nK d = 0) (hM : ¬ Occ tx M) (hd : ¬ Occ tx d) (n : Nat) :
    Race.nK (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) = 2 ∧ nO tx (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) = 0 ∧
    nO tx (tx ⬝ (mt M n ⬝ dv tx M n) ⬝ d) = 2 ∧ Race.nK (tx ⬝ (mt M n ⬝ dv tx M n) ⬝ d) = 0 ∧
    nO tx (mt M n) = 0 ∧ Race.nK (mt M n) = 0 := by
  have hT : nO tx (mt M n) = 0 := nO_zero (tx_not_mt hM n)
  have hTk : Race.nK (mt M n) = 0 := ReRead.mt_nK hMk n
  have hd0 : nO tx d = 0 := nO_zero hd
  refine ⟨(ReRead.countdown2_marks hMk hdk n).1, ?_, ?_, ?_, hT, hTk⟩
  · have e := nO_start (Q := S ⬝ S) (σ := K) (T := mt M n) (d := d) (fun e => by cases e) (fun e => by cases e)
      (ne_l (fun e => by cases e))
    refine e.trans ?_
    show 2 * 0 + 2 * nO tx (mt M n) + nO tx d = 0
    rw [hT, hd0]
  · have e := nO_start (Q := S ⬝ S) (σ := tx) (T := mt M n) (d := d) (fun e => by cases e) (fun e => by cases e)
      (ne_l (fun e => by cases e))
    refine e.trans ?_
    show 2 * 1 + 2 * nO tx (mt M n) + nO tx d = 2
    rw [hT, hd0]
  · show 0 + (Race.nK (mt M n) + (0 + 0 + Race.nK (mt M n))) + Race.nK d = 0
    rw [hTk, hdk]

/-- The re-read's starts (`M = sg`), text `tx`: for `d` holding neither, the marked start holds the mark twice and `tx`
nowhere; the pure start holds `tx` exactly twice; the tower `T = mt sg n` holds neither. -/
theorem reread_counts' {d : Term} (hdk : Race.nK d = 0) (hd : ¬ Occ tx d) (n : Nat) :
    Race.nK (K ⬝ (mt sg n ⬝ vs K (mt sg n) 0) ⬝ d) = 2 ∧ nO tx (K ⬝ (mt sg n ⬝ vs K (mt sg n) 0) ⬝ d) = 0 ∧
    nO tx (tx ⬝ (mt sg n ⬝ vs tx (mt sg n) 0) ⬝ d) = 2 ∧ Race.nK (tx ⬝ (mt sg n ⬝ vs tx (mt sg n) 0) ⬝ d) = 0 ∧
    nO tx (mt sg n) = 0 ∧ Race.nK (mt sg n) = 0 :=
  counts' rfl hdk (nO_eq_zero_iff.mp rfl) hd n

/-! ## The old text's counts (the review's numbers, proved) -/

/-- Every layer `S sg ·` holds `sg` once: `nO sg (mt M n) = n + nO sg M`. -/
theorem nO_sg_mt (M : Term) : ∀ n, nO sg (mt M n) = n + nO sg M
  | 0 => (Nat.zero_add _).symm
  | n + 1 => by
    show nO sg (S ⬝ sg ⬝ mt M n) = _
    rw [nO_app_ne (fun e => by cases e), nO_sg_mt M n, show nO sg (S ⬝ sg) = 1 from rfl]
    omega

/-- **The old text, unmarked, in the old starts.**  For `M`, `d` without `sg`: `countdown2`'s start `K (mt M n (dv K M n)) d`
holds `sg` exactly `2 n` times (the `n` layer heads of each of the two copies of the tower); the re-read's start
`K (mt sg n (vs K (mt sg n) 0)) d` holds `sg` exactly `2 (n + 1)` times (layer heads and the bottom, in each copy of `T`). -/
theorem old_counts {M d : Term} (hM : ¬ Occ sg M) (hd : ¬ Occ sg d) (n : Nat) :
    nO sg (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) = 2 * n ∧ nO sg (K ⬝ (mt sg n ⬝ vs K (mt sg n) 0) ⬝ d) = 2 * (n + 1) := by
  have h1 : nO sg (mt M n) = n := by rw [nO_sg_mt, nO_zero hM, Nat.add_zero]
  have h2 : nO sg (mt sg n) = n + 1 := by rw [nO_sg_mt]; rfl
  have hd0 : nO sg d = 0 := nO_zero hd
  constructor
  · refine (nO_start (Q := S) (σ := K) (T := mt M n) (d := d) (fun e => by cases e) (fun e => by cases e)
      (fun e => by cases e)).trans ?_
    show 2 * 0 + 2 * nO sg (mt M n) + nO sg d = _
    rw [h1, hd0]; omega
  · refine (nO_start (Q := S) (σ := K) (T := mt sg n) (d := d) (fun e => by cases e) (fun e => by cases e)
      (fun e => by cases e)).trans ?_
    show 2 * 0 + 2 * nO sg (mt sg n) + nO sg d = _
    rw [h2, hd0]; omega
/-- The review's instance: `M = I`, `d = S`. -/
theorem old_counts_I (n : Nat) : nO sg (K ⬝ (mt I n ⬝ dv K I n) ⬝ S) = 2 * n :=
  (old_counts (M := I) (d := S) (nO_eq_zero_iff.mp rfl) (nO_eq_zero_iff.mp rfl) n).1

end ReReadText
