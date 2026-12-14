import Ski.WalkWrite
import Ski.KeepWalk
open Term HnfS

/-!
# Join: a loop whose round `k` writes one layer and reads the tower of `k` layers with one call per layer

Script: `notes/checks/univ/fb251a_join.py` (registered prediction; arrivals, steps, entries, marks held for rounds 0..9; its
round-start check failed by a script error, see `fb251a_join_look.py` and the logs).  Notes: `notes/UNIV-P4-FEEDBACK.md` §252.

THE TEXT IS `S` (one leaf): `K` marks it; a call on `[P, Q, Y]` is the step `S P Q Y → P Y (Q Y)`.
THE TERMS, for a name `σ` of the text.  Layer head `cc = S (S S)` (`KeepWalk.cc`, no mark).  Reader `rd σ = S cc (S σ)`;
writer `wr σ = S (rd σ) (S cc)`; bottom `bo σ = S (wr σ)`; register `tw σ k = kt (bo σ) k`: `k` layers `S cc ·` on `bo σ`;
visitor of round `k`: `vi σ k = S σ (tw σ k)`.  START: `wr K (bo K)`, i.e. the writer on the tower of 0 layers.
THE RULES (all terms, exact head steps).
* `write_run`: `wr σ T` comes in 5 steps to `T` on `[S σ T, S cc T]`: the layer `S cc T` is written (the unit `S cc` stood whole
  in `wr`), and the OLD tower `T` is fired on the visitor `S σ T` (a copy of `T` made by `S`) with the NEW tower kept behind.
* `layer_run`, `text_run`, `layer_gen`: a layer `S cc x` on `[S σ W, Y]` comes in 5 steps to `σ` on `[x V, W (x V), Y]`
  (`V = S σ W`): a CALL; the text `S` then gives `x V Y` in one step: one call and 6 steps per layer, `Y` kept as the second
  entry.  `walk_gen`: `i` layers, `i` calls, `6 i` steps, for ANY bottom `M`, any `W`, `Y`.
* `bottom_run`: `bo σ v Y → wr σ Y (v Y)`: no call; the visitor is pushed behind and the writer is on the kept tower.
* `round_gen`, `round`: from `wr σ (tw σ k)`, exactly `k` calls and `6 k + 6` steps to `wr σ (tw σ (k + 1))`.
THE LOOP (marked run `Run S` from `wr K (bo K)`; `nc k = k (k - 1) / 2` (`nc_eq`), `st k = 3 k² + 3 k` (`st_eq`)).
* `join_round`: after exactly `nc k` calls and `st k` steps the writer is at the head on `tw K k`.
* `join`: for `i < k`, after exactly `nc k + i` calls and `st k + 6 i + 10` steps the mark is at the head on
  `[tw K (k - 1 - i) V, tw K k (tw K (k - 1 - i) V), tw K (k + 1)]`, `V = vi K k`: call `i` of round `k` is on the rest of the
  tower of `k` layers under its `i + 1` top layers, fired on `V`, with the tower of `k + 1` layers as the third entry.
* `join_at`: EVERY arrival of the mark is one of these: `q = nc k + i`, `i < k`, unique (`nc_unique`, `nc_cover`), and the run
  has exactly `st k + 6 i + 10` steps.  So round `k` has exactly `k` arrivals (round 0 has none).  The TERM at every arrival (determinism of `Run`) is
  `JoinText.join_at` / `JoinText.join_at_form_S`.
* `join_endless`, `join_never`; `join_pure`, `join_round_pure`, `pure_endless`: the same with `S` for the mark everywhere;
  `join_same`: every marked run maps into the pure run step for step.
* `marks`: the start holds the mark exactly twice and has 23 leaves; the layer `S cc` holds none; the tower `tw K k` holds it
  EXACTLY ONCE, in its bottom (inside `S K`), and has `4 k + 12` leaves; the visitor `vi K k` holds it twice.  `tw_not_start`:
  for `k ≥ 1` the tower is not a subterm of the start.

WHAT THIS IS NOT.
* NOT A MARK-FREE REGISTER: the bottom `bo K` holds the mark once (the order law's escape "registers that hold the mark").  The
  layers hold none and carry no passengers.  The bottom is the same term in every tower by the definition of `tw`; that its
  copies come from the start's by duplication is a description, not a theorem.
* The register stands in AT LEAST THREE PLACES per round: in round `k` the tower of `k` layers is read (fired on `V`), another
  copy sits inside the visitor `V = S K (tw K k)` (as the second argument of `S`: never written), a third is inside the kept
  tower `tw K (k + 1)`, which round `k` itself writes first (`write_run`), and the read tower also stands in every call's second
  entry (`tw K k` applied to the rest).  The tower READ in round `k` is the OLD one: round `k`
  writes `tw K (k + 1)` and reads `tw K k`.
* The calls are on the rest of the read tower applied to the visitor, NOT on the bare mark; the second entry of every call is
  junk (`tw K k` applied to that rest), and the text `S` pushes it behind the kept third entry.
* Round `k` makes exactly `k` calls: the bottom makes no call.  The count shows in the number of arrivals per round and the
  steps.  No exit; [a reading, no theorem:] no shorter tower is made (the walk's first entries are suffixes of the read tower applied to the visitor); nothing is said about the list behind the first three entries (it holds the junk of every
  call and the old visitors).  Which copy of the mark each call uses is not stated.  Nothing about machines or universality.
* ONE OF THE TWO MARKS IS IDLE (`JoinText.idle_join`, `idle_at`, `idle_marks`): the writer's mark (inside `rd K`) goes into the
  visitor of round 0, which reads no layer, and into junk; from `wr σ0 (bo K)` with ANY `σ0` in its place (e.g. the text
  unmarked) every arrival is the same, with the same calls, steps and entries.  The mark that does the work is the BOTTOM's:
  from round 1 on every writer `wr K` is made by `bottom_run` from `bo K` (which copy fires at each call is still not stated).
* COMPARED WITH `UpDown` (§254): the calls there, too, are on tower-rests applied to the visitor (no contrast).  The contrasts
  are: two marks (one of them idle) against three; a literal tower of mark-free layers holding one mark, against `c + 3` marks;
  `k` calls in round `k`.
* THE SCEPTIC'S POINT.  With the text the atom `S`, a call takes no step: it is one ordinary `S` step whose head `S` descends
  from a marked leaf.  Over the pure run (`join_pure`, `join_same`) the marked statements add only the classification "of the
  `6 k + 6` head steps of round `k`, exactly `k` fire a marked `S`".  The count belongs to a colouring, not to a subroutine.
  `JoinText` gives the same loop for every text `C` with `C A B Y ⇒ A Y …` in a fixed number `n` of steps (`Txt3 C n`); its
  only instance in the library is `S` (`n = 1`): no other pure-`S` text with that rule was found (`JoinText`'s header).
-/

namespace JoinLoop
open PausedCounter (Sy sy_marks sy_pure)
open ParityReader (hdS hdK)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open SelfStop (Run er)
open KeepWalk (cc kt)
open TransferLoop (sz)
open MonoRank (Occ)

/-- The reader `S cc (S σ)`. -/
def rd (σ : Term) : Term := S ⬝ cc ⬝ (S ⬝ σ)
/-- The writer `S (rd σ) (S cc)`. -/
def wr (σ : Term) : Term := S ⬝ rd σ ⬝ (S ⬝ cc)
/-- The bottom `S (wr σ)`. -/
def bo (σ : Term) : Term := S ⬝ wr σ
/-- The register: `k` layers `S cc ·` on the bottom. -/
def tw (σ : Term) (k : Nat) : Term := kt (bo σ) k
/-- The visitor of round `k`: `S σ (tw σ k)`. -/
def vi (σ : Term) (k : Nat) : Term := S ⬝ σ ⬝ tw σ k

/-- WRITE: `wr σ T` comes in 5 steps to `T` on `[S σ T, S cc T]`. -/
theorem write_run (σ T : Term) : ∃ l, Hd 5 (wr σ ⬝ T) (on T ((S ⬝ σ ⬝ T) :: (S ⬝ cc ⬝ T) :: l)) := ⟨[_], .of_runH rfl⟩
/-- A layer on the visitor `S σ W` and a kept `Y` comes in 5 steps to `σ` on `[x V, W (x V), Y]`. -/
theorem layer_run (σ W x Y : Term) : ∃ l, Hd 5 (S ⬝ cc ⬝ x ⬝ (S ⬝ σ ⬝ W) ⬝ Y)
    (on σ ((x ⬝ (S ⬝ σ ⬝ W)) :: (W ⬝ (x ⬝ (S ⬝ σ ⬝ W))) :: Y :: l)) := ⟨[_], .of_runH rfl⟩
/-- The text `S` on `[P, Q, Y]`: one step to `P` on `[Y, Q Y]`. -/
theorem text_run (P Q Y : Term) : Hd 1 (S ⬝ P ⬝ Q ⬝ Y) (on P [Y, Q ⬝ Y]) := .of_runH rfl
/-- The bottom: one step to the writer on the kept term. -/
theorem bottom_run (σ v Y : Term) : Hd 1 (bo σ ⬝ v ⬝ Y) (on (wr σ) [Y, v ⬝ Y]) := .of_runH rfl

/-- Calls before round `k`. -/
def nc : Nat → Nat
  | 0 => 0
  | k + 1 => nc k + k
/-- Steps before round `k`. -/
def st : Nat → Nat
  | 0 => 0
  | k + 1 => st k + (6 * k + 6)

section
variable {σ : Term} {R : Nat → Nat → Term → Term → Prop}

theorem layer_gen (s : Sy σ S R) (W x Y : Term) :
    ∃ l, R 1 6 (S ⬝ cc ⬝ x ⬝ (S ⬝ σ ⬝ W) ⬝ Y) (on (x ⬝ (S ⬝ σ ⬝ W) ⬝ Y) l) := by
  obtain ⟨l1, h1⟩ := layer_run σ W x Y
  have h2 := over (text_run (x ⬝ (S ⬝ σ ⬝ W)) (W ⬝ (x ⬝ (S ⬝ σ ⬝ W))) Y) l1
  exact ⟨(W ⬝ (x ⬝ (S ⬝ σ ⬝ W)) ⬝ Y) :: l1,
    s.to (s.tr (s.hd h1) (s.tr (s.call ((x ⬝ (S ⬝ σ ⬝ W)) :: (W ⬝ (x ⬝ (S ⬝ σ ⬝ W))) :: Y :: l1)) (s.hd h2))) rfl rfl⟩

theorem walk_gen (s : Sy σ S R) (M W Y : Term) : ∀ i m, ∃ l,
    R i (6 * i) (kt M (m + i) ⬝ (S ⬝ σ ⬝ W) ⬝ Y) (on (kt M m ⬝ (S ⬝ σ ⬝ W) ⬝ Y) l)
  | 0, m => ⟨[], s.hd (.refl _)⟩
  | i + 1, m => by
    obtain ⟨l1, h1⟩ := layer_gen s W (kt M (m + i)) Y
    obtain ⟨l2, h2⟩ := walk_gen s M W Y i m
    exact ⟨l2 ++ l1, s.to (s.tr h1 (s.over h2 l1)) (by omega) (by omega)⟩

theorem arrive_gen (s : Sy σ S R) (M W Y : Term) (i m : Nat) : ∃ l,
    R i (6 * i + 5) (kt M (m + 1 + i) ⬝ (S ⬝ σ ⬝ W) ⬝ Y)
      (on σ ((kt M m ⬝ (S ⬝ σ ⬝ W)) :: (W ⬝ (kt M m ⬝ (S ⬝ σ ⬝ W))) :: Y :: l)) := by
  obtain ⟨l1, h1⟩ := walk_gen s M W Y i (m + 1)
  obtain ⟨l2, h2⟩ := layer_run σ W (kt M m) Y
  exact ⟨l2 ++ l1, s.to (s.tr h1 (s.hd (over h2 l1))) (by omega) rfl⟩

theorem round_gen (s : Sy σ S R) (k : Nat) : ∃ l, R k (6 * k + 6) (wr σ ⬝ tw σ k) (on (wr σ ⬝ tw σ (k + 1)) l) := by
  obtain ⟨l1, h1⟩ := write_run σ (tw σ k)
  obtain ⟨l2, h2⟩ := walk_gen s (bo σ) (tw σ k) (tw σ (k + 1)) k 0
  rw [Nat.zero_add] at h2
  have h3 := over (bottom_run σ (vi σ k) (tw σ (k + 1))) (l2 ++ l1)
  exact ⟨_, s.to (s.tr (s.hd h1) (s.tr (s.over h2 l1) (s.hd h3))) (by omega) (by omega)⟩

theorem lp_gen (s : Sy σ S R) : ∀ n, ∃ l, R (nc n) (st n) (wr σ ⬝ bo σ) (on (wr σ ⬝ tw σ n) l)
  | 0 => ⟨[], s.hd (.refl _)⟩
  | n + 1 => by
    obtain ⟨l, h0⟩ := lp_gen s n
    obtain ⟨l', h1⟩ := round_gen s n
    exact ⟨l' ++ l, s.to (s.tr h0 (s.over h1 l)) rfl rfl⟩

theorem at_gen (s : Sy σ S R) (k i : Nat) (hi : i < k) : ∃ l, R (nc k + i) (st k + 6 * i + 10) (wr σ ⬝ bo σ)
    (on σ ((tw σ (k - 1 - i) ⬝ vi σ k) :: (tw σ k ⬝ (tw σ (k - 1 - i) ⬝ vi σ k)) :: tw σ (k + 1) :: l)) := by
  obtain ⟨l0, h0⟩ := lp_gen s k
  obtain ⟨l1, h1⟩ := write_run σ (tw σ k)
  obtain ⟨l2, h2⟩ := arrive_gen s (bo σ) (tw σ k) (tw σ (k + 1)) i (k - 1 - i)
  have e : k - 1 - i + 1 + i = k := by omega
  rw [e] at h2
  exact ⟨l2 ++ (l1 ++ l0), s.to (s.tr h0 (s.tr (s.hd (over h1 l0)) (s.over h2 (l1 ++ l0)))) (by omega) (by omega)⟩
end

/-! ## Counting -/

theorem nc_eq : ∀ k, 2 * nc k + k = k * k
  | 0 => rfl
  | k + 1 => by
    have ih := nc_eq k
    show 2 * (nc k + k) + (k + 1) = (k + 1) * (k + 1)
    have e : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    rw [e]; omega
theorem st_eq : ∀ k, st k = 3 * (k * k) + 3 * k
  | 0 => rfl
  | k + 1 => by
    have ih := st_eq k
    show st k + (6 * k + 6) = 3 * ((k + 1) * (k + 1)) + 3 * (k + 1)
    have e : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    rw [e]; omega
/-- Every number of calls is `nc k + i` for a round `k` and a place `i < k`. -/
theorem nc_cover : ∀ q, ∃ k i, i < k ∧ q = nc k + i
  | 0 => ⟨1, 0, Nat.zero_lt_one, rfl⟩
  | q + 1 => by
    obtain ⟨k, i, hi, e⟩ := nc_cover q
    rcases Nat.lt_or_ge (i + 1) k with h | h
    · exact ⟨k, i + 1, h, by omega⟩
    · exact ⟨k + 1, 0, Nat.succ_pos k, by show q + 1 = nc k + k + 0; omega⟩
theorem nc_jump (k : Nat) : ∀ j, nc k + k ≤ nc (k + 1 + j)
  | 0 => Nat.le_refl _
  | j + 1 => Nat.le_trans (nc_jump k j) (Nat.le_add_right _ _)
/-- The round and the place are determined by the number of calls. -/
theorem nc_unique {k k' i i' : Nat} (hi : i < k) (hi' : i' < k') (e : nc k + i = nc k' + i') : k = k' ∧ i = i' := by
  have key : ∀ {a b j j' : Nat}, j < a → a < b → nc a + j = nc b + j' → False := by
    intro a b j j' hj hab e
    obtain ⟨m, rfl⟩ : ∃ m, b = a + 1 + m := ⟨b - (a + 1), by omega⟩
    have := nc_jump a m
    omega
  rcases Nat.lt_or_ge k k' with h | h
  · exact (key hi h e).elim
  · rcases Nat.lt_or_ge k' k with h' | h'
    · exact (key hi' h' e.symm).elim
    · obtain rfl := Nat.le_antisymm h' h
      exact ⟨rfl, Nat.add_left_cancel e⟩

/-! ## The loop: marked run and pure run -/

/-- **ONE ROUND** (marked run): from the writer on the tower of `k` layers, exactly `k` calls and `6 k + 6` steps to the
writer on the tower of `k + 1` layers. -/
theorem round (k : Nat) : ∃ l, ∀ r, Run S k (6 * k + 6) (on (wr K ⬝ tw K k) r) (on (wr K ⬝ tw K (k + 1)) (l ++ r)) :=
  let ⟨l, h⟩ := round_gen (sy_marks S) k
  ⟨l, fun r => (sy_marks S).over (l := l) (v := wr K ⬝ tw K (k + 1)) h r⟩


/-- **ROUND BOUNDARIES.**  `K` marks the text `S`; the start is `wr K (bo K)` (= `wr K` on the tower of 0 layers).  For every
`k`, all further arguments: after exactly `nc k` calls and `st k = 3 k² + 3 k` steps the writer `wr K` is at the head on
the tower `tw K k` of `k` layers. -/
theorem join_round (k : Nat) : ∃ l, ∀ r, Run S (nc k) (st k) (on (wr K ⬝ bo K) r) (on (wr K ⬝ tw K k) (l ++ r)) :=
  let ⟨l, h⟩ := lp_gen (sy_marks S) k
  ⟨l, fun r => (sy_marks S).over (l := l) (v := wr K ⬝ tw K k) h r⟩

/-- **THE JOINED LOOP.**  For every round `k`, every place `i < k`, all further arguments: after exactly `nc k + i` calls and
exactly `st k + 6 i + 10` steps the mark is at the head on `[tw K (k - 1 - i) V, tw K k (tw K (k - 1 - i) V), tw K (k + 1)]`
with `V = vi K k = S K (tw K k)`: the call on layer `i` (from the top) of the tower of `k` layers, the tower of `k + 1`
layers kept as the third entry. -/
theorem join (k i : Nat) (hi : i < k) : ∃ l, ∀ r, Run S (nc k + i) (st k + 6 * i + 10) (on (wr K ⬝ bo K) r)
    (on K ((tw K (k - 1 - i) ⬝ vi K k) :: (tw K k ⬝ (tw K (k - 1 - i) ⬝ vi K k)) :: tw K (k + 1) :: (l ++ r))) :=
  let ⟨l, h⟩ := at_gen (sy_marks S) k i hi
  ⟨l, fun r => (sy_marks S).over (l := (tw K (k - 1 - i) ⬝ vi K k) :: (tw K k ⬝ (tw K (k - 1 - i) ⬝ vi K k)) :: tw K (k + 1) :: l) h r⟩

/-- The pure run (`S` for the mark everywhere): the same steps, the same forms. -/
theorem join_pure (k i : Nat) (hi : i < k) : ∃ l, ∀ r, Hd (st k + 6 * i + 10) (on (wr S ⬝ bo S) r)
    (on S ((tw S (k - 1 - i) ⬝ vi S k) :: (tw S k ⬝ (tw S (k - 1 - i) ⬝ vi S k)) :: tw S (k + 1) :: (l ++ r))) :=
  let ⟨l, h⟩ := at_gen (sy_pure S) k i hi
  ⟨l, fun r => over (l := (tw S (k - 1 - i) ⬝ vi S k) :: (tw S k ⬝ (tw S (k - 1 - i) ⬝ vi S k)) :: tw S (k + 1) :: l) h r⟩
theorem join_round_pure (k : Nat) : ∃ l, ∀ r, Hd (st k) (on (wr S ⬝ bo S) r) (on (wr S ⬝ tw S k) (l ++ r)) :=
  let ⟨l, h⟩ := lp_gen (sy_pure S) k
  ⟨l, fun r => over (l := l) (v := wr S ⬝ tw S k) h r⟩

/-- **Every arrival of the mark is one of `join`**: a marked run from the start with `q` calls that ends with the mark at
the head has `q = nc k + i` for a round `k` and a place `i < k`, these are the only ones, and it has exactly
`st k + 6 i + 10` steps. -/
theorem join_at {q m : Nat} {v : Term} (h : Run S q m (wr K ⬝ bo K) v) (hk : hdK v = true) :
    ∃ k i, i < k ∧ q = nc k + i ∧ m = st k + 6 * i + 10 ∧ ∀ k' i', i' < k' → q = nc k' + i' → k' = k ∧ i' = i := by
  obtain ⟨k, i, hi, e⟩ := nc_cover q
  obtain ⟨l, h2⟩ := join k i hi
  have h2' := h2 []
  rw [← e] at h2'
  refine ⟨k, i, hi, e, ?_, fun k' i' hi' e' => nc_unique hi' hi (e'.symm.trans e)⟩
  exact Nat.le_antisymm (h.le (h2'.next ((ReturnBase.hdK_eq _ _).trans rfl)) (Nat.lt_succ_self _))
    (h2'.le (h.next hk) (Nat.lt_succ_self _))

/-- A marked run with `q + 1` calls, for every `q`. -/
theorem join_endless (q : Nat) : ∃ m v, Run S (q + 1) m (wr K ⬝ bo K) v := by
  obtain ⟨k, i, hi, e⟩ := nc_cover q
  obtain ⟨l, h⟩ := join k i hi
  rw [e]
  exact ⟨_, _, (h []).next ((ReturnBase.hdK_eq _ _).trans rfl)⟩

/-- No marked run from the start ends at a term whose head is neither `S` nor the mark. -/
theorem join_never {q m : Nat} {v : Term} (h : Run S q m (wr K ⬝ bo K) v) : hdS v = true ∨ hdK v = true := by
  cases hs : hdS v with
  | true => exact .inl rfl
  | false =>
    cases hk : hdK v with
    | true => exact .inr rfl
    | false =>
      obtain ⟨m', v', h1⟩ := join_endless q
      exact absurd (h.stuck hs hk h1).1 (Nat.not_succ_le_self q)

theorem st_gt (j : Nat) : j < st (j + 1) := by rw [st_eq]; simp only [Nat.add_mul, Nat.mul_add]; omega

/-- The pure run is endless. -/
theorem pure_endless : Race.Endless (wr S ⬝ bo S) := fun j => by
  obtain ⟨l, h⟩ := join_round_pure (j + 1)
  exact (h []).iter.2 j (st_gt j)

/-- **The marked run maps into the pure run**, step for step. -/
theorem join_same (u : Term) {q m : Nat} {v : Term} (h : Run S q m (wr K ⬝ bo K) v) : Hd m (wr S ⬝ bo S) (er S u v) :=
  h.er u .S

/-! ## Marks, sizes, and the tower is made in the run -/

theorem cc_pure : PureS cc := .app .S (.app .S .S)
theorem tw_nK : ∀ k, Race.nK (tw K k) = 1
  | 0 => rfl
  | k + 1 => by show Race.nK (S ⬝ cc) + Race.nK (tw K k) = 1; rw [tw_nK k]; rfl
theorem tw_size : ∀ k, sz (tw K k) = 4 * k + 12
  | 0 => rfl
  | k + 1 => by show sz (S ⬝ cc) + sz (tw K k) = _; rw [tw_size k]; show 4 + (4 * k + 12) = _; omega

/-- **Where the marks are.**  The start holds the mark exactly twice; the layer `S cc` none; the tower of every height
exactly once (in its bottom `bo K = S (wr K)`, inside `S K`); the visitor `vi K k` exactly twice; the start has 23 leaves,
the tower of `k` layers `4 k + 12`. -/
theorem marks (k : Nat) : Race.nK (wr K ⬝ bo K) = 2 ∧ Race.nK (S ⬝ cc) = 0 ∧ Race.nK (tw K k) = 1 ∧
    Race.nK (vi K k) = 2 ∧ sz (wr K ⬝ bo K) = 23 ∧ sz (tw K k) = 4 * k + 12 :=
  ⟨rfl, rfl, tw_nK k, by show 0 + 1 + Race.nK (tw K k) = 2; rw [tw_nK k], rfl, tw_size k⟩

/-- **The tower is made in the run**: for `k ≥ 1`, `tw K k` is not a subterm of the start. -/
theorem tw_not_start {k : Nat} (hk : 1 ≤ k) : ¬ Occ (tw K k) (wr K ⬝ bo K) := by
  intro ho
  rcases UpDown.occ_app_inv ho with e | h1 | h1
  · have := congrArg sz e
    rw [tw_size, show sz (wr K ⬝ bo K) = 23 from rfl] at this
    omega
  · have := OrderLaw.sz_occ h1
    rw [tw_size, show sz (wr K) = 11 from rfl] at this
    omega
  · have := OrderLaw.sz_occ h1
    rw [tw_size, show sz (bo K) = 12 from rfl] at this
    omega

end JoinLoop
