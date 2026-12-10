import Ski.JoinLoop
open Term HnfS

/-!
# JoinText: the join loop for every text with the rule `C A B Y ⇒ A Y …`

Notes: `notes/UNIV-P4-FEEDBACK.md` §254 (review of `JoinLoop`), §255.  No script (Lean only).

THE TEXT CLASS.  `JoinLoop` uses of its text only one thing: on three entries it fires the first on the third.  Here that is
the ONE hypothesis, `Txt3 C n`: for all `A`, `B`, `Y`, in exactly `n` head steps `C A B Y` is `A Y` followed by further
arguments (`∃ l, Hd n (C ⬝ A ⬝ B ⬝ Y) (on A (Y :: l))`).  `txt3_S`: the atom `S` is such a text with `n = 1`.  The terms
`rd`, `wr`, `bo`, `tw`, `vi` and the rules `write_run`, `layer_run`, `bottom_run` are `JoinLoop`'s; every run lemma is proved
once for `Sy σ C R`, every theorem once for every `C` with `Txt3 C n`.

THE LOOP FOR EVERY SUCH TEXT (marked run `Run C` from `wr K (bo K)`; a layer costs `5 + n` steps; `st n k = (5 + n) nc k + 6 k`
(`st_eq`) steps before round `k`, `nc k = k (k - 1) / 2` calls).
* `round`: from `wr K (tw K k)`, exactly `k` calls and `(5 + n) k + 6` steps to `wr K (tw K (k + 1))`.
* `join_round`: after exactly `nc k` calls and `st n k` steps the writer is on `tw K k`.
* `join`: for `i < k`, after exactly `nc k + i` calls and `st n k + (5 + n) i + 10` steps the mark is at the head on
  `[tw K (k - 1 - i) V, tw K k (tw K (k - 1 - i) V), tw K (k + 1)]`, `V = vi K k`.
* `join_at`: EVERY arrival of the mark is one of these: the numbers (`q = nc k + i`, `i < k`, unique; the steps), AND THE TERM:
  the mark on exactly those three entries, then some list (by `run_det`: `Run C q n t v → Run C q n t w → v = w`).
* `join_endless`, `join_never`; `join_pure`, `join_round_pure`, `pure_endless`: the pure run from `wr C (bo C)`, `C` at the
  head at the same steps; `join_same` (`C` pure): every marked run maps into the pure run step for step.
* THE TEXT `S`: `round_S`, `join_round_S`, `join_S`, `join_pure_S`, `join_round_pure_S`, `join_at_S`, `join_endless_S`,
  `join_never_S`, `pure_endless_S`, `join_same_S` are `JoinLoop`'s statements verbatim, re-derived from the generic ones
  (`st_one : st 1 k = JoinLoop.st k`); `join_at_form_S`: the term at every arrival (the review's scratch `join_at_form`).

THE IDLE MARK (one mark).  `idle_first`: for ANY `σ0` in the writer's place, `wr σ0 (bo K)` comes with no call in exactly 6
steps to `wr K (tw K 1)`: round 0 reads no layer, and the writer of round 1 is made by `bottom_run` from the BOTTOM's mark.
`idle_round`, `idle_join`, `idle_at`, `idle_endless`, `idle_never`: from `wr σ0 (bo K)` the round boundaries `k ≥ 1` and every
arrival are those of the two-mark start, same calls, same steps, same three entries, and there are no others.  `idle_same`
(`C` pure): the start `wr C (bo K)` maps into the SAME pure run `wr C (bo C)`.  `idle_marks`: for a pure `C`, `wr C (bo K)`
holds the mark exactly once, in the register's bottom `bo K` (`wr C` holds none), against twice in `wr K (bo K)`.  So the
writer's mark of `JoinLoop` is idle: replacing it by any term changes no arrival.  Which copy of the bottom's mark fires at
each call is not stated.

NO OTHER TEXT WAS FOUND.  The only instance of `Txt3` here is `S`.  I looked for a pure-`S` term `C ≠ S` with `C A B Y ⇒ A Y …`
by hand (`S (S S) ·`, `S S (S S)`, `T3 = S (S (S S))`, `S c (S x)`, duplicate-then-fire shapes) and found none.  A partial
hand argument (NOT a theorem) says why it is hard: until `Y` is first the third argument of a head redex, the argument just
before `Y` on the head spine is `B` or was made from it as `q P` (its rightmost leaf is `B`); the redex that first takes `Y` is
`S P Q Y`, and either it is the start itself (`C = S`, `P = A`, `Q = B`) or `P` is the previous such argument (rightmost leaf
`B`), made by a step `S S q P → S P (q P)`.  Every route I followed from there to `A` at the head with first argument `Y` needs
`A`, or a term made with `A` as its last argument, at the end of a head spine, where only `B` or a term `q z` can stand.  The
case analysis after the first use of `Y` is not complete; neither existence nor non-existence of such a text is proved.  So
`JoinText` re-proves the loop for a class whose only known member is `S`; it does NOT answer the sceptic below.

THE SCEPTIC'S POINT (§254).  With the text the atom `S`, a call takes no step: it is one ordinary `S` step whose head `S`
descends from a marked leaf, and the marked statements add over the pure run only the classification of which head steps fire
a marked `S`.  `JoinText` gives the same loop, with the same arrivals and terms and `(5 + n)` steps per layer, for every text
with steps of its own and the rule `Txt3`; for such a text a call would be a real subroutine of `n` steps.  None is known.

WHAT THIS IS NOT.  The counts of a text's occurrences (`nO`) are not stated: for `S` they count every leaf `S`, and no other
text is known.  The list behind the first three entries is not described.  Nothing about machines, exits or universality.
-/

namespace JoinText
open PausedCounter (Sy sy_marks sy_pure)
open ParityReader (hdS hdK)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open SelfStop (Run)
open KeepWalk (cc kt)
open JoinLoop (rd wr bo tw vi nc write_run layer_run bottom_run nc_cover nc_unique)

/-! ## The text class -/

/-- **THE ONLY HYPOTHESIS ON A TEXT `C`**: on three entries, in exactly `n` head steps, `C` fires the first on the third
(further arguments behind are free). -/
def Txt3 (C : Term) (n : Nat) : Prop := ∀ A B Y, ∃ l, Hd n (C ⬝ A ⬝ B ⬝ Y) (on A (Y :: l))

/-- The atom `S` is such a text, with `n = 1`. -/
theorem txt3_S : Txt3 S 1 := fun _ B Y => ⟨[B ⬝ Y], .of_runH rfl⟩

/-- Steps before round `k`, for a text of `n` steps (a layer costs `5 + n` steps). -/
def st (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => st n k + ((5 + n) * k + 6)

theorem st_eq (n : Nat) : ∀ k, st n k = (5 + n) * nc k + 6 * k
  | 0 => rfl
  | k + 1 => by
    have ih := st_eq n k
    show st n k + ((5 + n) * k + 6) = (5 + n) * (nc k + k) + 6 * (k + 1)
    rw [ih, Nat.mul_add]; omega

theorem st_one : ∀ k, st 1 k = JoinLoop.st k
  | 0 => rfl
  | k + 1 => by
    show st 1 k + ((5 + 1) * k + 6) = JoinLoop.st k + (6 * k + 6)
    rw [st_one k]

theorem st_gt (n j : Nat) : j < st n (j + 1) := by rw [st_eq]; omega

/-! ## Determinism of the marked run -/

/-- **The marked run is deterministic**: the same number of calls and the same number of steps give the same term. -/
theorem run_det {C : Term} {q n t v : _} (h : Run C q n t v) : ∀ {n' w}, Run C q n' t w → n = n' → v = w := by
  induction h with
  | hd h => intro n' w h' e; cases h' with
    | hd e' => subst e; exact SelfStop.hd_same h e'
  | call h hk _ ih => intro n' w h' e; cases h' with
    | call e1 hk' h'' =>
      obtain rfl := Nat.le_antisymm (SelfStop.hd_le h e1 (SelfStop.hdK_S hk')) (SelfStop.hd_le e1 h (SelfStop.hdK_S hk))
      obtain rfl := SelfStop.hd_same h e1
      exact ih h'' (by omega)

theorem run_det' {C : Term} {q n t v w : _} (h : Run C q n t v) (h' : Run C q n t w) : v = w := run_det h h' rfl

/-! ## The runs, for every text, for the marked and for the pure run -/

section
variable {C σ : Term} {n : Nat} {R : Nat → Nat → Term → Term → Prop}

/-- A layer on the visitor `S σ W` with `Y` kept: one call and `5 + n` steps to the rest on `[S σ W, Y]`. -/
theorem layer_gen (hC : Txt3 C n) (s : Sy σ C R) (W x Y : Term) :
    ∃ l, R 1 (5 + n) (S ⬝ cc ⬝ x ⬝ (S ⬝ σ ⬝ W) ⬝ Y) (on (x ⬝ (S ⬝ σ ⬝ W) ⬝ Y) l) := by
  obtain ⟨l1, h1⟩ := layer_run σ W x Y
  obtain ⟨l2, h2⟩ := hC (x ⬝ (S ⬝ σ ⬝ W)) (W ⬝ (x ⬝ (S ⬝ σ ⬝ W))) Y
  have h3 := over h2 l1
  exact ⟨l2 ++ l1, s.to (s.tr (s.hd h1)
    (s.tr (s.call ((x ⬝ (S ⬝ σ ⬝ W)) :: (W ⬝ (x ⬝ (S ⬝ σ ⬝ W))) :: Y :: l1)) (s.hd h3))) rfl (by omega)⟩

theorem walk_gen (hC : Txt3 C n) (s : Sy σ C R) (M W Y : Term) : ∀ i m, ∃ l,
    R i ((5 + n) * i) (kt M (m + i) ⬝ (S ⬝ σ ⬝ W) ⬝ Y) (on (kt M m ⬝ (S ⬝ σ ⬝ W) ⬝ Y) l)
  | 0, m => ⟨[], s.to (s.hd (.refl _)) rfl (Nat.mul_zero _).symm⟩
  | i + 1, m => by
    obtain ⟨l1, h1⟩ := layer_gen hC s W (kt M (m + i)) Y
    obtain ⟨l2, h2⟩ := walk_gen hC s M W Y i m
    exact ⟨l2 ++ l1, s.to (s.tr h1 (s.over h2 l1)) (by omega) (by rw [Nat.mul_succ]; omega)⟩

theorem arrive_gen (hC : Txt3 C n) (s : Sy σ C R) (M W Y : Term) (i m : Nat) : ∃ l,
    R i ((5 + n) * i + 5) (kt M (m + 1 + i) ⬝ (S ⬝ σ ⬝ W) ⬝ Y)
      (on σ ((kt M m ⬝ (S ⬝ σ ⬝ W)) :: (W ⬝ (kt M m ⬝ (S ⬝ σ ⬝ W))) :: Y :: l)) := by
  obtain ⟨l1, h1⟩ := walk_gen hC s M W Y i (m + 1)
  obtain ⟨l2, h2⟩ := layer_run σ W (kt M m) Y
  exact ⟨l2 ++ l1, s.to (s.tr h1 (s.hd (over h2 l1))) (by omega) rfl⟩

/-- One round: from the writer on the tower of `k` layers, `k` calls and `(5 + n) k + 6` steps. -/
theorem round_gen (hC : Txt3 C n) (s : Sy σ C R) (k : Nat) :
    ∃ l, R k ((5 + n) * k + 6) (wr σ ⬝ tw σ k) (on (wr σ ⬝ tw σ (k + 1)) l) := by
  obtain ⟨l1, h1⟩ := write_run σ (tw σ k)
  obtain ⟨l2, h2⟩ := walk_gen hC s (bo σ) (tw σ k) (tw σ (k + 1)) k 0
  rw [Nat.zero_add] at h2
  have h3 := over (bottom_run σ (vi σ k) (tw σ (k + 1))) (l2 ++ l1)
  exact ⟨_, s.to (s.tr (s.hd h1) (s.tr (s.over h2 l1) (s.hd h3))) (by omega) (by omega)⟩
end

/-- Round 0 from the writer with ANY term `σ0` in the writer's place: no call, 6 steps, the writer `wr σ` (from the
bottom) on the tower of one layer. -/
theorem first_round (σ0 σ : Term) :
    Hd 6 (wr σ0 ⬝ bo σ) (on (wr σ ⬝ tw σ 1) [S ⬝ σ0 ⬝ bo σ ⬝ tw σ 1, S ⬝ σ0 ⬝ bo σ ⬝ (bo σ ⬝ (S ⬝ σ0 ⬝ bo σ)) ⬝ tw σ 1]) :=
  .of_runH rfl

section
variable {C σ : Term} {n : Nat} {R : Nat → Nat → Term → Term → Prop}

/-- Round boundaries `k + 1` from `wr σ0 (bo σ)`, for every `σ0`. -/
theorem lp_gen (hC : Txt3 C n) (s : Sy σ C R) (σ0 : Term) : ∀ k, ∃ l,
    R (nc (k + 1)) (st n (k + 1)) (wr σ0 ⬝ bo σ) (on (wr σ ⬝ tw σ (k + 1)) l)
  | 0 => ⟨_, s.to (s.hd (first_round σ0 σ)) rfl (by show 6 = 0 + ((5 + n) * 0 + 6); omega)⟩
  | k + 1 => by
    obtain ⟨l, h0⟩ := lp_gen hC s σ0 k
    obtain ⟨l', h1⟩ := round_gen hC s (k + 1)
    exact ⟨l' ++ l, s.to (s.tr h0 (s.over h1 l)) rfl rfl⟩

/-- Round boundaries from `wr σ (bo σ)`, every `k`. -/
theorem lp0_gen (hC : Txt3 C n) (s : Sy σ C R) : ∀ k, ∃ l, R (nc k) (st n k) (wr σ ⬝ bo σ) (on (wr σ ⬝ tw σ k) l)
  | 0 => ⟨[], s.hd (.refl _)⟩
  | k + 1 => lp_gen hC s σ k

/-- Arrival `i < k` of round `k` from `wr σ0 (bo σ)`, for every `σ0`. -/
theorem at_gen (hC : Txt3 C n) (s : Sy σ C R) (σ0 : Term) (k i : Nat) (hi : i < k) : ∃ l,
    R (nc k + i) (st n k + (5 + n) * i + 10) (wr σ0 ⬝ bo σ)
      (on σ ((tw σ (k - 1 - i) ⬝ vi σ k) :: (tw σ k ⬝ (tw σ (k - 1 - i) ⬝ vi σ k)) :: tw σ (k + 1) :: l)) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨l0, h0⟩ := lp_gen hC s σ0 k'
  obtain ⟨l1, h1⟩ := write_run σ (tw σ (k' + 1))
  obtain ⟨l2, h2⟩ := arrive_gen hC s (bo σ) (tw σ (k' + 1)) (tw σ (k' + 1 + 1)) i (k' + 1 - 1 - i)
  have e : k' + 1 - 1 - i + 1 + i = k' + 1 := by omega
  rw [e] at h2
  exact ⟨l2 ++ (l1 ++ l0), s.to (s.tr h0 (s.tr (s.hd (over h1 l0)) (s.over h2 (l1 ++ l0)))) (by omega) (by omega)⟩
end

/-! ## The loop for every text: marked run and pure run -/

section
variable {C : Term} {n : Nat} (hC : Txt3 C n)
include hC

/-- **ONE ROUND**, text `C`: from the writer on the tower of `k` layers, exactly `k` calls and `(5 + n) k + 6` steps to the
writer on the tower of `k + 1` layers. -/
theorem round (k : Nat) : ∃ l, ∀ r, Run C k ((5 + n) * k + 6) (on (wr K ⬝ tw K k) r) (on (wr K ⬝ tw K (k + 1)) (l ++ r)) :=
  let ⟨l, h⟩ := round_gen hC (sy_marks C) k
  ⟨l, fun r => (sy_marks C).over (l := l) (v := wr K ⬝ tw K (k + 1)) h r⟩

/-- **ROUND BOUNDARIES**, text `C`: after exactly `nc k` calls and `st n k` steps the writer is on `tw K k`. -/
theorem join_round (k : Nat) : ∃ l, ∀ r, Run C (nc k) (st n k) (on (wr K ⬝ bo K) r) (on (wr K ⬝ tw K k) (l ++ r)) :=
  let ⟨l, h⟩ := lp0_gen hC (sy_marks C) k
  ⟨l, fun r => (sy_marks C).over (l := l) (v := wr K ⬝ tw K k) h r⟩

/-- **THE JOINED LOOP**, text `C`: for `i < k`, after exactly `nc k + i` calls and `st n k + (5 + n) i + 10` steps the mark
is at the head on `[tw K (k - 1 - i) V, tw K k (tw K (k - 1 - i) V), tw K (k + 1)]`, `V = vi K k`. -/
theorem join (k i : Nat) (hi : i < k) : ∃ l, ∀ r, Run C (nc k + i) (st n k + (5 + n) * i + 10) (on (wr K ⬝ bo K) r)
    (on K ((tw K (k - 1 - i) ⬝ vi K k) :: (tw K k ⬝ (tw K (k - 1 - i) ⬝ vi K k)) :: tw K (k + 1) :: (l ++ r))) :=
  let ⟨l, h⟩ := at_gen hC (sy_marks C) K k i hi
  ⟨l, fun r => (sy_marks C).over
    (l := (tw K (k - 1 - i) ⬝ vi K k) :: (tw K k ⬝ (tw K (k - 1 - i) ⬝ vi K k)) :: tw K (k + 1) :: l) h r⟩

/-- The pure run from `wr C (bo C)` (the text where the marks were): the same steps, the same forms, `C` at the head. -/
theorem join_pure (k i : Nat) (hi : i < k) : ∃ l, ∀ r, Hd (st n k + (5 + n) * i + 10) (on (wr C ⬝ bo C) r)
    (on C ((tw C (k - 1 - i) ⬝ vi C k) :: (tw C k ⬝ (tw C (k - 1 - i) ⬝ vi C k)) :: tw C (k + 1) :: (l ++ r))) :=
  let ⟨l, h⟩ := at_gen hC (sy_pure C) C k i hi
  ⟨l, fun r => over (l := (tw C (k - 1 - i) ⬝ vi C k) :: (tw C k ⬝ (tw C (k - 1 - i) ⬝ vi C k)) :: tw C (k + 1) :: l) h r⟩

theorem join_round_pure (k : Nat) : ∃ l, ∀ r, Hd (st n k) (on (wr C ⬝ bo C) r) (on (wr C ⬝ tw C k) (l ++ r)) :=
  let ⟨l, h⟩ := lp0_gen hC (sy_pure C) k
  ⟨l, fun r => over (l := l) (v := wr C ⬝ tw C k) h r⟩

/-- **EVERY ARRIVAL**, text `C`: a marked run from the start with `q` calls that ends with the mark at the head has
`q = nc k + i` for a unique round `k` and place `i < k`, exactly `st n k + (5 + n) i + 10` steps, and its TERM is the one of
`join`: the mark on the three entries of `join`, then some list. -/
theorem join_at {q m : Nat} {v : Term} (h : Run C q m (wr K ⬝ bo K) v) (hk : hdK v = true) :
    ∃ k i, i < k ∧ q = nc k + i ∧ m = st n k + (5 + n) * i + 10 ∧
      (∀ k' i', i' < k' → q = nc k' + i' → k' = k ∧ i' = i) ∧
      ∃ l, v = on K ((tw K (k - 1 - i) ⬝ vi K k) :: (tw K k ⬝ (tw K (k - 1 - i) ⬝ vi K k)) :: tw K (k + 1) :: l) := by
  obtain ⟨k, i, hi, e⟩ := nc_cover q
  obtain ⟨l, h2⟩ := join hC k i hi
  have h2' := h2 []
  rw [← e] at h2'
  have em : m = st n k + (5 + n) * i + 10 :=
    Nat.le_antisymm (h.le (h2'.next ((ReturnBase.hdK_eq _ _).trans rfl)) (Nat.lt_succ_self _))
      (h2'.le (h.next hk) (Nat.lt_succ_self _))
  exact ⟨k, i, hi, e, em, fun k' i' hi' e' => nc_unique hi' hi (e'.symm.trans e), l ++ [], run_det h h2' em⟩

/-- A marked run with `q + 1` calls, for every `q`. -/
theorem join_endless (q : Nat) : ∃ m v, Run C (q + 1) m (wr K ⬝ bo K) v := by
  obtain ⟨k, i, hi, e⟩ := nc_cover q
  obtain ⟨l, h⟩ := join hC k i hi
  rw [e]
  exact ⟨_, _, (h []).next ((ReturnBase.hdK_eq _ _).trans rfl)⟩

/-- No marked run from the start ends at a term whose head is neither `S` nor the mark. -/
theorem join_never {q m : Nat} {v : Term} (h : Run C q m (wr K ⬝ bo K) v) : hdS v = true ∨ hdK v = true := by
  cases hs : hdS v with
  | true => exact .inl rfl
  | false =>
    cases hk : hdK v with
    | true => exact .inr rfl
    | false =>
      obtain ⟨m', v', h1⟩ := join_endless hC q
      exact absurd (h.stuck hs hk h1).1 (Nat.not_succ_le_self q)

/-- The pure run is endless. -/
theorem pure_endless : Race.Endless (wr C ⬝ bo C) := fun j => by
  obtain ⟨l, h⟩ := join_round_pure hC (j + 1)
  exact (h []).iter.2 j (st_gt n j)

omit hC in
/-- The marked run maps into the pure run step for step (`C` pure). -/
theorem join_same (hp : PureS C) (u : Term) {q m : Nat} {v : Term} (h : Run C q m (wr K ⬝ bo K) v) :
    Hd m (wr C ⬝ bo C) (SelfStop.er C u v) :=
  h.er u hp
end

/-! ## The idle mark: the start with ONE mark, at the register's bottom -/

section
variable {C : Term} {n : Nat} (hC : Txt3 C n)
include hC

omit hC in
/-- **Round 0 with one mark**: for ANY `σ0` in the writer's place, `wr σ0 (bo K)` comes with no call in 6 steps to the
writer `wr K` on the tower of one layer: the writer of round 1 is made from the BOTTOM's mark. -/
theorem idle_first (σ0 : Term) : ∃ l, ∀ r, Run C 0 6 (on (wr σ0 ⬝ bo K) r) (on (wr K ⬝ tw K 1) (l ++ r)) :=
  ⟨_, fun r => (sy_marks C).over (l := [_, _]) (v := wr K ⬝ tw K 1) ((sy_marks C).hd (first_round σ0 K)) r⟩

/-- Round boundaries `k + 1` from the one-mark start `wr σ0 (bo K)`: the same calls and steps as from `wr K (bo K)`. -/
theorem idle_round (σ0 : Term) (k : Nat) : ∃ l, ∀ r, Run C (nc (k + 1)) (st n (k + 1)) (on (wr σ0 ⬝ bo K) r)
    (on (wr K ⬝ tw K (k + 1)) (l ++ r)) :=
  let ⟨l, h⟩ := lp_gen hC (sy_marks C) σ0 k
  ⟨l, fun r => (sy_marks C).over (l := l) (v := wr K ⬝ tw K (k + 1)) h r⟩

/-- **THE LOOP FROM ONE MARK**: for every `σ0` in the writer's place (in particular the text `C` itself, unmarked), every
arrival of `join` happens from `wr σ0 (bo K)` after the same calls and steps, with the same three entries. -/
theorem idle_join (σ0 : Term) (k i : Nat) (hi : i < k) : ∃ l, ∀ r,
    Run C (nc k + i) (st n k + (5 + n) * i + 10) (on (wr σ0 ⬝ bo K) r)
    (on K ((tw K (k - 1 - i) ⬝ vi K k) :: (tw K k ⬝ (tw K (k - 1 - i) ⬝ vi K k)) :: tw K (k + 1) :: (l ++ r))) :=
  let ⟨l, h⟩ := at_gen hC (sy_marks C) σ0 k i hi
  ⟨l, fun r => (sy_marks C).over
    (l := (tw K (k - 1 - i) ⬝ vi K k) :: (tw K k ⬝ (tw K (k - 1 - i) ⬝ vi K k)) :: tw K (k + 1) :: l) h r⟩

/-- **Every arrival from one mark**: for every `σ0`, every arrival of the mark from
`wr σ0 (bo K)` is one of `idle_join`: numbers, uniqueness and term. -/
theorem idle_at (σ0 : Term) {q m : Nat} {v : Term} (h : Run C q m (wr σ0 ⬝ bo K) v) (hk : hdK v = true) :
    ∃ k i, i < k ∧ q = nc k + i ∧ m = st n k + (5 + n) * i + 10 ∧
      (∀ k' i', i' < k' → q = nc k' + i' → k' = k ∧ i' = i) ∧
      ∃ l, v = on K ((tw K (k - 1 - i) ⬝ vi K k) :: (tw K k ⬝ (tw K (k - 1 - i) ⬝ vi K k)) :: tw K (k + 1) :: l) := by
  obtain ⟨k, i, hi, e⟩ := nc_cover q
  obtain ⟨l, h2⟩ := idle_join hC σ0 k i hi
  have h2' := h2 []
  rw [← e] at h2'
  have em : m = st n k + (5 + n) * i + 10 :=
    Nat.le_antisymm (h.le (h2'.next ((ReturnBase.hdK_eq _ _).trans rfl)) (Nat.lt_succ_self _))
      (h2'.le (h.next hk) (Nat.lt_succ_self _))
  exact ⟨k, i, hi, e, em, fun k' i' hi' e' => nc_unique hi' hi (e'.symm.trans e), l ++ [], run_det h h2' em⟩

theorem idle_endless (σ0 : Term) (q : Nat) : ∃ m v, Run C (q + 1) m (wr σ0 ⬝ bo K) v := by
  obtain ⟨k, i, hi, e⟩ := nc_cover q
  obtain ⟨l, h⟩ := idle_join hC σ0 k i hi
  rw [e]
  exact ⟨_, _, (h []).next ((ReturnBase.hdK_eq _ _).trans rfl)⟩

theorem idle_never (σ0 : Term) {q m : Nat} {v : Term} (h : Run C q m (wr σ0 ⬝ bo K) v) : hdS v = true ∨ hdK v = true := by
  cases hs : hdS v with
  | true => exact .inl rfl
  | false =>
    cases hk : hdK v with
    | true => exact .inr rfl
    | false =>
      obtain ⟨m', v', h1⟩ := idle_endless hC σ0 q
      exact absurd (h.stuck hs hk h1).1 (Nat.not_succ_le_self q)

omit hC in
/-- The one-mark start with the text in the writer's place maps into the SAME pure run as the two-mark start. -/
theorem idle_same (hp : PureS C) (u : Term) {q m : Nat} {v : Term} (h : Run C q m (wr C ⬝ bo K) v) :
    Hd m (wr C ⬝ bo C) (SelfStop.er C u v) := by
  have h1 := h.er u hp
  have e : SelfStop.er C u (wr C ⬝ bo K) = wr C ⬝ bo C := by
    show SelfStop.er C u (wr C ⬝ bo K) = wr C ⬝ bo C
    rw [show SelfStop.er C u (wr C ⬝ bo K) = wr (SelfStop.er C u C) ⬝ bo C from rfl, SelfStop.er_pure u hp]
  rwa [e] at h1
end

/-! ## Marks -/

theorem nK_pure : ∀ {t : Term}, PureS t → Race.nK t = 0
  | _, .S => rfl
  | _, .app h1 h2 => by show Race.nK _ + Race.nK _ = 0; rw [nK_pure h1, nK_pure h2]

theorem nK_wr (σ : Term) : Race.nK (wr σ) = Race.nK σ := by
  show 0 + (0 + 0 + (0 + Race.nK σ)) + (0 + 0) = Race.nK σ
  omega

/-- **Where the marks are, one-mark start**: for a pure `C`, `wr C (bo K)` holds the mark exactly once, and that once is
in the register's bottom `bo K`: the writer `wr C` holds none, `bo K` holds one.  (The two-mark start `wr K (bo K)` holds
it twice: `JoinLoop.marks`.) -/
theorem idle_marks {C : Term} (hp : PureS C) :
    Race.nK (wr C ⬝ bo K) = 1 ∧ Race.nK (wr C) = 0 ∧ Race.nK (bo K) = 1 ∧ Race.nK (wr K ⬝ bo K) = 2 := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · show Race.nK (wr C) + 1 = 1; rw [nK_wr, nK_pure hp]
  · rw [nK_wr, nK_pure hp]

/-! ## The text `S`: `JoinLoop`'s statements re-derived verbatim -/

theorem round_S (k : Nat) : ∃ l, ∀ r, Run S k (6 * k + 6) (on (wr K ⬝ tw K k) r) (on (wr K ⬝ tw K (k + 1)) (l ++ r)) :=
  round txt3_S k
theorem join_round_S (k : Nat) : ∃ l, ∀ r, Run S (nc k) (JoinLoop.st k) (on (wr K ⬝ bo K) r) (on (wr K ⬝ tw K k) (l ++ r)) := by
  rw [← st_one]; exact join_round txt3_S k
theorem join_S (k i : Nat) (hi : i < k) : ∃ l, ∀ r, Run S (nc k + i) (JoinLoop.st k + 6 * i + 10) (on (wr K ⬝ bo K) r)
    (on K ((tw K (k - 1 - i) ⬝ vi K k) :: (tw K k ⬝ (tw K (k - 1 - i) ⬝ vi K k)) :: tw K (k + 1) :: (l ++ r))) := by
  rw [← st_one]; exact join txt3_S k i hi
theorem join_pure_S (k i : Nat) (hi : i < k) : ∃ l, ∀ r, Hd (JoinLoop.st k + 6 * i + 10) (on (wr S ⬝ bo S) r)
    (on S ((tw S (k - 1 - i) ⬝ vi S k) :: (tw S k ⬝ (tw S (k - 1 - i) ⬝ vi S k)) :: tw S (k + 1) :: (l ++ r))) := by
  rw [← st_one]; exact join_pure txt3_S k i hi
theorem join_round_pure_S (k : Nat) : ∃ l, ∀ r, Hd (JoinLoop.st k) (on (wr S ⬝ bo S) r) (on (wr S ⬝ tw S k) (l ++ r)) := by
  rw [← st_one]; exact join_round_pure txt3_S k
theorem join_at_S {q m : Nat} {v : Term} (h : Run S q m (wr K ⬝ bo K) v) (hk : hdK v = true) :
    ∃ k i, i < k ∧ q = nc k + i ∧ m = JoinLoop.st k + 6 * i + 10 ∧ ∀ k' i', i' < k' → q = nc k' + i' → k' = k ∧ i' = i := by
  obtain ⟨k, i, hi, e, em, u, _⟩ := join_at txt3_S h hk
  exact ⟨k, i, hi, e, by rw [em, st_one], u⟩
theorem join_endless_S (q : Nat) : ∃ m v, Run S (q + 1) m (wr K ⬝ bo K) v := join_endless txt3_S q
theorem join_never_S {q m : Nat} {v : Term} (h : Run S q m (wr K ⬝ bo K) v) : hdS v = true ∨ hdK v = true :=
  join_never txt3_S h
theorem pure_endless_S : Race.Endless (wr S ⬝ bo S) := pure_endless txt3_S
theorem join_same_S (u : Term) {q m : Nat} {v : Term} (h : Run S q m (wr K ⬝ bo K) v) : Hd m (wr S ⬝ bo S) (SelfStop.er S u v) :=
  join_same .S u h

/-- **The term at every arrival, text `S`** (the review's `join_at_form`, now in the library). -/
theorem join_at_form_S {q m : Nat} {v : Term} (h : Run S q m (wr K ⬝ bo K) v) (hk : hdK v = true) :
    ∃ k i l, i < k ∧ v = on K ((tw K (k - 1 - i) ⬝ vi K k) :: (tw K k ⬝ (tw K (k - 1 - i) ⬝ vi K k)) :: tw K (k + 1) :: l) := by
  obtain ⟨k, i, hi, _, _, _, l, e⟩ := join_at txt3_S h hk
  exact ⟨k, i, l, hi, e⟩

end JoinText
