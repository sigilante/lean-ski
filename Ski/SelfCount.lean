import Ski.Forget
open Term HnfS

/-!
# A number run on its own successor; which visitors climb two letters (UNIV-P4-FEEDBACK §101)

Notes: `notes/UNIV-P4-FEEDBACK.md` §100, §101; `notes/checks/univ/fb121_rebuild.py`.

**Setting.**  Plain head reduction; `Hd n t t'` (`ParityStack`): `n` head steps from `t` to `t'`, through terms with head `S`.
`J e = S (S S e)` is the first-taker of `SteeredLoop`, `e` any term; `nm e b k = J e (J e (⋯ b))` is the number `k` on the base `b`.

**Through a number to its base.**  The visitor arrives whole, at any base `b`, with more entries below it.
* `pass`: a visitor `J e' D` with any code and any rest takes `6 k` steps.
* `pass_SS`: the visitor `S S D` takes `5 k` steps, and `pass_code`: `J D` takes `8 k` steps if the letters have the code `S S`; in both `D`
  may be any term, so it is never run (take `D = K`: every head before the end is `S`).

**The loop.**  `q e = S (S (S S)) (J e)`.
* `turn`: `q e y s` leads in `4` steps to `y (J e y) s ⋯`: a number is run on its own successor.
* `count`: from `q e (q e) S` the state `q e (nm e (q e) k) ⋯` is reached at step `k (3 k + 1)`, for every `k` and `e`.  `nm_inj`: these numbers
  are different terms.  The new number is the old one, kept whole, with one more letter `J e` on it.  For pure `e` the term is pure S (`pure_start`), and it has `17` leaves for `e = S` (`seventeen`).
* `only_at`: `q e` is at the head, with anything on top, at no other steps.
* `rounds`: the bases `bs e i` (`q e` under `i` letters `U e M = S (S M) (J e)`) add `i + 1` in each round; `count` is `i = 0`.
* `endless`: the runs never end.
* `add`: `U eⁿ b y` leads in `2 n` steps to `b (nm e y n) ⋯`; `y` is never run.

**Two letters and a visitor.**  `L c (L c' N)` on the slot `B` and the visitor `g`, all terms with labelled leaves as in `SlotToll`.
`climb_never`: unless `g` is `S` or `S S`, no leaf that occurs neither in the letters nor in `g` ever comes to the head; so nothing that only `B`
or the entries below hold is ever run.  `only_two`: the case of an unknown in `B`.  `climb_S`, `climb_SS`: the visitor `S` gets `B g` to the
head in `9` steps for all codes, and `S S` in `12` if the outer code is `S S`.

**Related files.**  `q e` is the cell `ParityLoad.push (J e)` (`q_push`).  The loop is a relative of `SteeredLoop`: there a tape writes the letter
`J (h ·)` with an address in it, and the count is carried through itself to a base that holds the loop address; here there is
no tape, the letters are all `J e`, and the base `q e` does the work.  That the term `q S (q S) S` has no head normal form, and so runs for
ever, is already decided by the block table of `HnfS` (`block`); new here are the states it passes.  The pattern itself, a number run on
its successor so that `N (n, n)` leads to `N (n + 1, n + 1)`, is in the notes for paths through Böhm trees (`notes/LOCK1-FFALL.md`, T3.3,
Lemma F: terms of 8 to 10 leaves); there it goes on from child to child, here within one head run.  No other file of the library
was found to contain this term or its count.

**What this is not.**  The count steers itself through its own base: there is no exit, no second number and no decision.  These
numbers let a visitor that is itself such a number pass whole (`pass`), so the expectation is that a race does not compare them; that is
not a theorem here.  Nothing is said about universality.
-/

namespace SelfCount
open S10 ParityReader ParityStack SteeredLoop

/-! ## Numbers of first-takers -/

/-- The number `k` on the base `b`: `k` letters `J e`. -/
def nm (e b : Term) : Nat → Term
  | 0 => b
  | k + 1 => J e ⬝ nm e b k

theorem nm_shift (e b : Term) : ∀ k, nm e (J e ⬝ b) k = nm e b (k + 1)
  | 0 => rfl
  | k + 1 => congrArg (J e ⬝ ·) (nm_shift e b k)

theorem nm_add (e b : Term) (j : Nat) : ∀ k, nm e (nm e b j) k = nm e b (j + k)
  | 0 => rfl
  | k + 1 => congrArg (J e ⬝ ·) (nm_add e b j k)

theorem sz_nm (e b : Term) (k : Nat) : ∀ d, TransferLoop.sz (nm e b k) < TransferLoop.sz (nm e b (k + d + 1))
  | 0 => by
    show _ < TransferLoop.sz (J e) + TransferLoop.sz (nm e b k)
    have := TransferLoop.sz_pos (J e); omega
  | d + 1 => by
    have h := sz_nm e b k d
    show _ < TransferLoop.sz (J e) + TransferLoop.sz (nm e b (k + d + 1))
    omega

/-- Different numbers on one base are different terms. -/
theorem nm_inj (e b : Term) {j k : Nat} (h : nm e b j = nm e b k) : j = k := by
  rcases Nat.lt_trichotomy j k with l | l | l
  · have := sz_nm e b j (k - j - 1)
    rw [show j + (k - j - 1) + 1 = k by omega, h] at this
    exact absurd this (Nat.lt_irrefl _)
  · exact l
  · have := sz_nm e b k (j - k - 1)
    rw [show k + (j - k - 1) + 1 = j by omega, h] at this
    exact absurd this (Nat.lt_irrefl _)

/-- The letter law. -/
theorem letter (e M y : Term) : Hd 3 (J e ⬝ M ⬝ y) (y ⬝ (M ⬝ y) ⬝ (e ⬝ y ⬝ (M ⬝ y))) := .of_runH rfl

/-- **Through the number**, for a visitor that is itself a letter on any rest. -/
theorem pass (e b e' D : Term) : ∀ (k : Nat) (s : Term) (r : List Term),
    ∃ s' r', Hd (6 * k) (on (nm e b k ⬝ (J e' ⬝ D)) (s :: r)) (on (b ⬝ (J e' ⬝ D)) (s' :: r'))
  | 0, s, r => ⟨s, r, .refl _⟩
  | k + 1, s, r => by
    have h : ∃ x z w, Hd 6 (J e ⬝ nm e b k ⬝ (J e' ⬝ D)) (nm e b k ⬝ (J e' ⬝ D) ⬝ x ⬝ z ⬝ w) := ⟨_, _, _, .of_runH rfl⟩
    obtain ⟨x, z, w, h⟩ := h
    obtain ⟨s', r', h'⟩ := pass e b e' D k x (z :: w :: s :: r)
    exact ⟨s', r', ((h.apps (s :: r)).trans h').cast (by omega)⟩

/-- The visitor `S S D`; `D` is any term. -/
theorem pass_SS (e b D : Term) : ∀ (k : Nat) (r : List Term),
    ∃ r', Hd (5 * k) (on (nm e b k ⬝ (S ⬝ S ⬝ D)) r) (on (b ⬝ (S ⬝ S ⬝ D)) r')
  | 0, r => ⟨r, .refl _⟩
  | k + 1, r => by
    have h : ∃ x z, Hd 5 (J e ⬝ nm e b k ⬝ (S ⬝ S ⬝ D)) (nm e b k ⬝ (S ⬝ S ⬝ D) ⬝ x ⬝ z) := ⟨_, _, .of_runH rfl⟩
    obtain ⟨x, z, h⟩ := h
    obtain ⟨r', h'⟩ := pass_SS e b D k (x :: z :: r)
    exact ⟨r', ((h.apps r).trans h').cast (by omega)⟩

/-- The visitor `J D`, with `D` as its code, through letters with the code `S S`; `D` is any term. -/
theorem pass_code (b D : Term) : ∀ (k : Nat) (r : List Term),
    ∃ r', Hd (8 * k) (on (nm (S ⬝ S) b k ⬝ J D) r) (on (b ⬝ J D) r')
  | 0, r => ⟨r, .refl _⟩
  | k + 1, r => by
    have h : ∃ x z w, Hd 8 (J (S ⬝ S) ⬝ nm (S ⬝ S) b k ⬝ J D) (nm (S ⬝ S) b k ⬝ J D ⬝ x ⬝ z ⬝ w) := ⟨_, _, _, .of_runH rfl⟩
    obtain ⟨x, z, w, h⟩ := h
    obtain ⟨r', h'⟩ := pass_code b D k (x :: z :: w :: r)
    exact ⟨r', ((h.apps r).trans h').cast (by omega)⟩

/-! ## The loop -/

/-- The base that runs a number on its own successor. -/
def q (e : Term) : Term := S ⬝ (S ⬝ (S ⬝ S)) ⬝ J e

theorem q_push (e : Term) : q e = ParityLoad.push (J e) := rfl

/-- **The turn.** -/
theorem turn (e y s : Term) : Hd 4 (q e ⬝ y ⬝ s) (y ⬝ (J e ⬝ y) ⬝ s ⬝ (J e ⬝ y ⬝ (y ⬝ (J e ⬝ y)) ⬝ s)) := .of_runH rfl

/-- The letter that adds one to its visitor. -/
def U (e M : Term) : Term := S ⬝ (S ⬝ M) ⬝ J e

theorem U_rule (e M y : Term) : Hd 2 (U e M ⬝ y) (M ⬝ (J e ⬝ y) ⬝ (y ⬝ (J e ⬝ y))) := .of_runH rfl

/-- `n` letters `U e` on `b`. -/
def us (e b : Term) : Nat → Term
  | 0 => b
  | n + 1 => U e (us e b n)

/-- **Addition.** -/
theorem add (e b : Term) : ∀ (n : Nat) (y s : Term) (r : List Term),
    ∃ s' r', Hd (2 * n) (on (us e b n ⬝ y) (s :: r)) (on (b ⬝ nm e y n) (s' :: r'))
  | 0, _, s, r => ⟨s, r, .refl _⟩
  | n + 1, y, s, r => by
    obtain ⟨s', r', h⟩ := add e b n (J e ⬝ y) (y ⬝ (J e ⬝ y)) (s :: r)
    rw [nm_shift] at h
    exact ⟨s', r', (((U_rule e (us e b n) y).apps (s :: r)).trans h).cast (by omega)⟩

/-- The base that adds `i + 1` in each round. -/
def bs (e : Term) (i : Nat) : Term := us e (q e) i

/-- One round. -/
theorem round (e : Term) (i k : Nat) (s : Term) (r : List Term) : ∃ s' r',
    Hd (6 * k + 8 * i + 4) (on (bs e i ⬝ nm e (bs e i) k) (s :: r)) (on (bs e i ⬝ nm e (bs e i) (k + i + 1)) (s' :: r')) := by
  obtain ⟨s₁, r₁, h1⟩ := add e (q e) i (nm e (bs e i) k) s r
  rw [nm_add] at h1
  have h2 := (turn e (nm e (bs e i) (k + i)) s₁).apps r₁
  obtain ⟨s', r', h3⟩ := pass e (bs e i) e (nm e (bs e i) (k + i)) (k + i) s₁ (_ :: r₁)
  exact ⟨s', r', ((h1.trans h2).trans h3).cast (by omega)⟩

/-- **The rounds**: after `j` of them the number is `(i + 1) j`. -/
theorem rounds (e : Term) (i : Nat) (s : Term) (r : List Term) : ∀ j : Nat, ∃ s' r',
    Hd (j * (3 * ((i + 1) * j) + 5 * i + 1)) (on (bs e i ⬝ bs e i) (s :: r)) (on (bs e i ⬝ nm e (bs e i) ((i + 1) * j)) (s' :: r'))
  | 0 => ⟨s, r, Hd.cast (.refl _) (Nat.zero_mul _).symm⟩
  | j + 1 => by
    obtain ⟨s₁, r₁, h1⟩ := rounds e i s r j
    obtain ⟨s', r', h2⟩ := round e i ((i + 1) * j) s₁ r₁
    rw [show (i + 1) * j + i + 1 = (i + 1) * (j + 1) by rw [Nat.mul_succ]; omega] at h2
    refine ⟨s', r', (h1.trans h2).cast ?_⟩
    have a1 : (i + 1) * (j + 1) = (i + 1) * j + (i + 1) := Nat.mul_succ _ _
    have a2 : j * (3 * (i + 1)) = 3 * ((i + 1) * j) := by
      rw [Nat.mul_comm j, Nat.mul_assoc]
    rw [a1, Nat.add_mul j 1, show 3 * ((i + 1) * j + (i + 1)) + 5 * i + 1 = (3 * ((i + 1) * j) + 5 * i + 1) + 3 * (i + 1) by omega]
    generalize hX : 3 * ((i + 1) * j) + 5 * i + 1 = X
    rw [Nat.mul_add j X, a2]
    omega

/-- **The count**: from `q e (q e) S`, the number `k` at step `3 k² + k`. -/
theorem count (e : Term) (k : Nat) : ∃ s r, Hd (k * (3 * k + 1)) (q e ⬝ q e ⬝ S) (on (q e ⬝ nm e (q e) k) (s :: r)) := by
  obtain ⟨s, r, h⟩ := rounds e 0 S [] k
  rw [show (0 + 1) * k = k by omega] at h
  exact ⟨s, r, h⟩

/-- **The runs never end.** -/
theorem endless (e : Term) (i : Nat) (s : Term) (r : List Term) : Race.Endless (on (bs e i ⬝ bs e i) (s :: r)) := by
  intro j
  obtain ⟨s', r', h⟩ := rounds e i s r (j + 1)
  refine h.iter.2 j (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) ?_)
  exact Nat.le_mul_of_pos_right _ (by omega)

/-! ## No other arrivals -/

theorem spine_q (e y : Term) (r : List Term) : HnfSound.spine (on (q e ⬝ y) r) = S ⬝ (S ⬝ S) :: J e :: y :: r := HnfSound.spine_foldl _ r

/-- The first argument of the head is not `S (S S)`, the first argument of `q e`. -/
def Off (v : Term) : Prop := TransferLoop.arg1 v ≠ some (S ⬝ (S ⬝ S))

theorem off_not_q {v e y : Term} {r : List Term} (h : Off v) : v ≠ on (q e ⬝ y) r := by
  rintro rfl
  exact h (by rw [on, q, TransferLoop.arg1_foldl]; rfl)

theorem off_on {t x : Term} (h : Off (t ⬝ x)) (r : List Term) : Off (on (t ⬝ x) r) := by rw [Off, on, TransferLoop.arg1_foldl]; exact h

/-- In the six steps of a letter on a visitor that is a letter. -/
theorem off_letter (e M e' D : Term) (r : List Term) : ∀ j, j < 6 → ∃ v, _root_.iter j (on (J e ⬝ M ⬝ (J e' ⬝ D)) r) = some v ∧ Off v
  | 0, _ => ⟨_, rfl, off_on (by intro h; cases h) r⟩
  | 1, _ => ⟨_, ((Hd.of_runH rfl : Hd 1 (J e ⬝ M ⬝ (J e' ⬝ D)) _).apps r).iter.1, off_on (by intro h; cases h) r⟩
  | 2, _ => ⟨_, ((Hd.of_runH rfl : Hd 2 (J e ⬝ M ⬝ (J e' ⬝ D)) _).apps r).iter.1, off_on (by intro h; cases h) r⟩
  | 3, _ => ⟨_, ((Hd.of_runH rfl : Hd 3 (J e ⬝ M ⬝ (J e' ⬝ D)) _).apps r).iter.1, off_on (by intro h; cases h) r⟩
  | 4, _ => ⟨_, ((Hd.of_runH rfl : Hd 4 (J e ⬝ M ⬝ (J e' ⬝ D)) _).apps r).iter.1, off_on (by intro h; cases h) r⟩
  | 5, _ => ⟨_, ((Hd.of_runH rfl : Hd 5 (J e ⬝ M ⬝ (J e' ⬝ D)) _).apps r).iter.1, off_on (by intro h; cases h) r⟩
  | _ + 6, h => absurd h (by omega)

theorem off_pass (e b e' D : Term) : ∀ (k : Nat) (r : List Term) (j : Nat), j < 6 * k →
    ∃ v, _root_.iter j (on (nm e b k ⬝ (J e' ⬝ D)) r) = some v ∧ Off v
  | 0, _, _, h => absurd h (by omega)
  | k + 1, r, j, hj => by
    rcases Nat.lt_or_ge j 6 with h | h
    · exact off_letter e (nm e b k) e' D r j h
    · obtain ⟨i, rfl⟩ := Nat.le.dest h
      have h6 : ∃ x z w, Hd 6 (J e ⬝ nm e b k ⬝ (J e' ⬝ D)) (nm e b k ⬝ (J e' ⬝ D) ⬝ x ⬝ z ⬝ w) := ⟨_, _, _, .of_runH rfl⟩
      obtain ⟨x, z, w, h6⟩ := h6
      obtain ⟨v, hv, ho⟩ := off_pass e b e' D k (x :: z :: w :: r) i (by omega)
      refine ⟨v, ?_, ho⟩
      rw [iter_add, show _root_.iter 6 (on (nm e b (k + 1) ⬝ (J e' ⬝ D)) r) = _ from (h6.apps r).iter.1, Option.bind_some]
      exact hv

/-- Within a round. -/
theorem off_round (e : Term) (k : Nat) (s : Term) (r : List Term) (j : Nat) (h0 : 0 < j) (hj : j < 6 * k + 4) :
    ∃ v, _root_.iter j (on (q e ⬝ nm e (q e) k) (s :: r)) = some v ∧ Off v := by
  have at4 : ∀ j, 0 < j → j < 4 → ∃ t x, Hd j (q e ⬝ nm e (q e) k ⬝ s) (t ⬝ x) ∧ Off (t ⬝ x)
    | 1, _, _ => ⟨_, _, .of_runH rfl, by intro h; cases h⟩
    | 2, _, _ => ⟨_, _, .of_runH rfl, by intro h; cases h⟩
    | 3, _, _ => ⟨_, _, .of_runH rfl, fun h => by cases k <;> cases h⟩
    | 0, h, _ => absurd h (by omega)
    | _ + 4, _, h => absurd h (by omega)
  rcases Nat.lt_or_ge j 4 with h | h
  · obtain ⟨t, x, h1, ho⟩ := at4 j h0 h
    exact ⟨_, (h1.apps r).iter.1, off_on ho r⟩
  · obtain ⟨i, rfl⟩ := Nat.le.dest h
    obtain ⟨v, hv, ho⟩ := off_pass e (q e) e (nm e (q e) k) k (s :: _ :: r) i (by omega)
    refine ⟨v, ?_, ho⟩
    rw [iter_add, show _root_.iter 4 (on (q e ⬝ nm e (q e) k) (s :: r)) = _ from ((turn e _ s).apps r).iter.1, Option.bind_some]
    exact hv

theorem between : ∀ n : Nat, ∃ k j, n = k * (3 * k + 1) + j ∧ j < 6 * k + 4
  | 0 => ⟨0, 0, rfl, by omega⟩
  | n + 1 => by
    obtain ⟨k, j, rfl, hj⟩ := between n
    rcases Nat.lt_or_ge (j + 1) (6 * k + 4) with h | h
    · exact ⟨k, j + 1, rfl, h⟩
    · refine ⟨k + 1, 0, ?_, by omega⟩
      have e : k * (3 * (k + 1) + 1) = k * (3 * k + 1) + 3 * k := by
        rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by omega, Nat.mul_add, Nat.mul_comm k 3]
      rw [Nat.add_mul k 1, e]; omega

/-- **No other arrivals**: whenever `q e` is at the head in the run from `q e (q e) S`, the step is some `k (3 k + 1)` and the number `k` is on
top. -/
theorem only_at (e : Term) {n : Nat} {y : Term} {r : List Term} (h : _root_.iter n (q e ⬝ q e ⬝ S) = some (on (q e ⬝ y) r)) :
    ∃ k, n = k * (3 * k + 1) ∧ y = nm e (q e) k := by
  obtain ⟨k, j, rfl, hj⟩ := between n
  obtain ⟨s, r', hc⟩ := count e k
  rw [iter_add, hc.iter.1, Option.bind_some] at h
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · have h1 := congrArg HnfSound.spine (Option.some.inj h)
    rw [spine_q, spine_q] at h1
    injection h1 with _ h1; injection h1 with _ h1; injection h1 with h1 _
    exact ⟨k, rfl, h1.symm⟩
  · obtain ⟨v, hv, ho⟩ := off_round e k s r' j h0 hj
    rw [h] at hv; cases hv
    exact absurd rfl (off_not_q ho)

theorem pure_q {e : Term} (he : PureS e) : PureS (q e) := .app (.app .S (.app .S (.app .S .S))) (pure_J he)

theorem pure_start {e : Term} (he : PureS e) : PureS (q e ⬝ q e ⬝ S) := .app (.app (pure_q he) (pure_q he)) .S

theorem seventeen : TransferLoop.sz (q S ⬝ q S ⬝ S) = 17 := rfl

/-- The block table knows already that the term has no head normal form. -/
theorem block : fold (q S ⬝ q S ⬝ S) = 36 := by decide +kernel

/-! ## Two letters and a visitor -/

/-- The visitor `S` climbs, for all codes. -/
theorem climb_S (c c' N B : Term) : ∃ x y z w, Hd 9 (Race.L c (Race.L c' N) ⬝ B ⬝ S) (B ⬝ S ⬝ x ⬝ y ⬝ z ⬝ w) :=
  ⟨_, _, _, _, .of_runH rfl⟩

/-- The visitor `S S` climbs if the outer code is `S S`. -/
theorem climb_SS (c' N B : Term) : ∃ x y z w u, Hd 12 (Race.L (S ⬝ S) (Race.L c' N) ⬝ B ⬝ (S ⬝ S))
    (B ⬝ (S ⬝ S) ⬝ x ⬝ y ⬝ z ⬝ w ⬝ u) := ⟨_, _, _, _, _, .of_runH rfl⟩

open SlotToll Forget
local infixl:70 " ∙ " => LT.app

/-- `t` has no leaf `b`. -/
abbrev Fr (b : Lf) (t : LT) : Prop := has (is b) t = false
theorem fr_hd {b : Lf} : ∀ {t : LT}, Fr b t → hd t ≠ b
  | .leaf x, h => fun e => by
    have h' : is b x = false := h
    rw [show x = b from e, show is b b = true from decide_eq_true rfl] at h'; cases h'
  | .app f _, h => fr_hd (t := f) (by rw [Fr, has, Bool.or_eq_false_iff] at h; exact h.1)

theorem fr_app {b : Lf} {f x : LT} (hf : Fr b f) (hx : Fr b x) : Fr b (f ∙ x) := by rw [Fr, has, hf, hx]; rfl
theorem sig_or : ∀ t : LT, Sig t ∨ ¬ Sig t
  | .leaf (none, l) => .inl (.S l)
  | .leaf (some _, _) => .inr fun h => nomatch h
  | .app (.leaf (some _, _)) _ => .inr fun h => nomatch h
  | .app (.app _ _) _ => .inr fun h => nomatch h
  | .app (.leaf (none, l)) t => (sig_or t).imp (.app l) fun h h' => by cases h' with | app _ ht => exact h ht

theorem fr_of {b : Lf} : ∀ {t : LT}, b ∉ leaves t → Fr b t
  | .leaf _, h => is_false fun e => h (e ▸ List.mem_singleton.mpr rfl)
  | .app _ _, h => fr_app (fr_of fun hm => h (List.mem_append.mpr (.inl hm))) (fr_of fun hm => h (List.mem_append.mpr (.inr hm)))

/-- From `s` on, the leaf `b` never comes to the head. -/
def Nev (b : Lf) (s : St) : Prop := ∀ hs s', SlotToll.Run hs s s' → s'.1 ≠ b

theorem nev_step {b : Lf} {s s₁ : St} (h : stp s = some s₁) (hb : s.1 ≠ b) (hq : Nev b s₁) : Nev b s := by
  intro hs s' hr
  cases hr with
  | nil _ => exact hb
  | cons h1 h2 => rw [h] at h1; cases h1; exact hq _ _ h2

theorem nev_none {b : Lf} {s : St} (h : stp s = none) (hb : s.1 ≠ b) : Nev b s := by
  intro hs s' hr
  cases hr with
  | nil _ => exact hb
  | cons h1 _ => rw [h] at h1; cases h1

/-- No `b` above a dead part: `b` never comes to the head. -/
theorem dead_nev {b : Lf} {β : List LT} {hs : List Lf} {s s' : St} (h : SlotToll.Run hs s s') : ∀ W, s.2 = W ++ β → Dead β s → s.1 ≠ b →
    (∀ v ∈ W, Fr b v) → s'.1 ≠ b := by
  induction h with
  | nil _ => exact fun _ _ _ hb _ => hb
  | @cons s s₁ s₂ hs h1 h2 ih =>
    intro W e hd _ hf
    obtain ⟨l, x, y, z, r, rfl, rfl⟩ := stp_S h1
    obtain ⟨E, rfl, rfl⟩ := three_above (l := l) e hd
    have hx := hf x (by simp)
    have hy := hf y (by simp)
    have hz := hf z (by simp)
    refine ih (args x ++ z :: (y ∙ z) :: E) (by simp only [st, List.append_assoc, List.cons_append])
      (fun gs s' h => hd _ _ ((one l x y z _).trans h)) (fr_hd hx) ?_
    intro v hv
    simp only [List.mem_append, List.mem_cons] at hv
    rcases hv with hv | rfl | rfl | hv
    · exact has_args hx v hv
    · exact hz
    · exact fr_app hy hz
    · exact hf v (by simp [hv])

/-- Not a tower, and without `b`. -/
abbrev Nd (b : Lf) (t : LT) : Prop := ¬ Sig t ∧ Fr b t
theorem nd_r {b : Lf} {f x : LT} (hf : Fr b f) (hx : Nd b x) : Nd b (f ∙ x) := ⟨not_sig_app hx.1, fr_app hf hx.2⟩

/-- A term that is not a tower, on two more of them. -/
theorem nev_two {b : Lf} {t x y : LT} (ht : Nd b t) (hx : Nd b x) (hy : Nd b y) (β : List LT) : Nev b (st t (x :: y :: β)) := by
  have hd : Dead β (st t (x :: y :: β)) := fun hs s h => never_run h (args t) [x, y] (by simp [st])
    (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> first | exact hx.1 | exact hy.1)
    (.inr ⟨by simp, by have := ons_args t []; rw [List.append_nil] at this; show ¬ Sig (ons (.leaf (SlotToll.hd t)) _); rw [this]; exact ht.1⟩)
  intro hs s h
  refine dead_nev h (args t ++ [x, y]) (by simp [st]) hd (fr_hd ht.2) ?_
  intro v hv
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with hv | rfl | rfl
  · exact has_args ht.2 v hv
  · exact hx.2
  · exact hy.2

/-- `A` applied to one or more entries that are not towers. -/
inductive Aq (b : Lf) (A : LT) : LT → Prop
  | one {w : LT} : Nd b w → Aq b A (A ∙ w)
  | more {u w : LT} : Aq b A u → Nd b w → Aq b A (u ∙ w)
/-- `B` applied to one or more such entries, the first of them an `Aq` of `A`. -/
inductive Bq (b : Lf) (A B : LT) : LT → Prop
  | one {w : LT} : Aq b A w → Nd b w → Bq b A B (B ∙ w)
  | more {u w : LT} : Bq b A B u → Nd b w → Bq b A B (u ∙ w)

theorem Aq.good {b : Lf} {A u : LT} (hA : Fr b A) (h : Aq b A u) : Nd b u := by
  induction h with
  | one hw => exact nd_r hA hw
  | more _ hw ih => exact nd_r ih.2 hw

theorem Bq.good {b : Lf} {A B u : LT} (hB : Fr b B) (h : Bq b A B u) : Nd b u := by
  induction h with
  | one _ hw => exact nd_r hB hw
  | more _ hw ih => exact nd_r ih.2 hw

section
variable {b : Lf} {l₁ l₂ l₃ l₄ : Nat} {c c' N g : LT}

theorem ne_of {l : Nat} (h : is b (none, l) = false) : ((none, l) : Lf) ≠ b := fun e => by
  rw [e, show is b b = true from decide_eq_true rfl] at h; cases h

/-- The four steps of a letter without `b`. -/
theorem nev_letter {B : LT} {ρ : List LT} (h : Fr b (Lt l₁ l₂ l₃ l₄ c N)) (k : Nev b (after c N B g ρ)) :
    Nev b (st (Lt l₁ l₂ l₃ l₄ c N) (B :: g :: ρ)) := by
  simp only [Lt, Fr, has, Bool.or_eq_false_iff] at h
  obtain ⟨e1, ⟨e2, ⟨e3, e4⟩, _⟩, _⟩ := h
  exact nev_step (s₁ := st (.leaf (none, l₂) ∙ (.leaf (none, l₃) ∙ .leaf (none, l₄) ∙ c) ∙ N) (g :: (B ∙ g) :: ρ)) rfl (ne_of e1)
      (nev_step (s₁ := st (.leaf (none, l₃) ∙ .leaf (none, l₄) ∙ c) (g :: (N ∙ g) :: (B ∙ g) :: ρ)) rfl (ne_of e2)
      (nev_step (s₁ := st (.leaf (none, l₄)) (g :: (c ∙ g) :: (N ∙ g) :: (B ∙ g) :: ρ)) rfl (ne_of e3)
      (nev_step (s₁ := after c N B g ρ) rfl (ne_of e4) k)))

/-- The rest `L c' N g` on an entry that is not a tower. -/
theorem nev_A (hA : Fr b (Lt l₁ l₂ l₃ l₄ c' N ∙ g)) {w : LT} (hw : Nd b w) (β : List LT) : Nev b (st (Lt l₁ l₂ l₃ l₄ c' N ∙ g) (w :: β)) := by
  have hr := hA
  rw [Fr, has, Bool.or_eq_false_iff] at hr
  have hl := hr.1
  simp only [Lt, has, Bool.or_eq_false_iff] at hl
  rw [st_app]
  refine nev_letter hr.1 ?_
  have k1 : Nd b (N ∙ w) := nd_r hl.2.2 hw
  exact nev_two hw k1 (nd_r (fr_app (f := c') hl.2.1.2.2 hw.2) k1) _

theorem nev_Aq (hA : Fr b (Lt l₁ l₂ l₃ l₄ c' N ∙ g)) {u : LT} (h : Aq b (Lt l₁ l₂ l₃ l₄ c' N ∙ g) u) : ∀ β, Nev b (st u β) := by
  induction h with
  | one hw => intro β; rw [st_app]; exact nev_A hA hw β
  | more _ _ ih => intro β; rw [st_app]; exact ih _

/-- A tower on two terms `Aq`. -/
theorem nev_AA (hA : Fr b (Lt l₁ l₂ l₃ l₄ c' N ∙ g)) {t : LT} (ht : Sig t) : Fr b t → ∀ {u v : LT},
    Aq b (Lt l₁ l₂ l₃ l₄ c' N ∙ g) u → Aq b (Lt l₁ l₂ l₃ l₄ c' N ∙ g) v → ∀ β, Nev b (st t (u :: v :: β)) := by
  induction ht with
  | S l =>
    intro hf u v hu _ β
    cases β with
    | nil => exact nev_none rfl (fr_hd hf)
    | cons z β => exact nev_step (s₁ := st u (z :: (v ∙ z) :: β)) rfl (fr_hd hf) (nev_Aq hA hu _)
  | @app l t _ ih =>
    intro hf u v hu hv β
    have hf' : Fr b t := by rw [Fr, has, Bool.or_eq_false_iff] at hf; exact hf.2
    exact nev_step (s₁ := st t (v :: (u ∙ v) :: β)) rfl (fr_hd hf) (ih hf' hv (.more hu (hv.good hA)) β)

/-- The entry `c g (L c' N g)` with such arguments. -/
theorem nev_Bq (hc : Fr b c) (hA : Fr b (Lt l₁ l₂ l₃ l₄ c' N ∙ g)) (hg : Sig g) {u : LT}
    (h : Bq b (Lt l₁ l₂ l₃ l₄ c' N ∙ g) (c ∙ g ∙ (Lt l₁ l₂ l₃ l₄ c' N ∙ g)) u) : ∀ β, Nev b (st u β) := by
  have hfg : Fr b g := by rw [Fr, has, Bool.or_eq_false_iff] at hA; exact hA.2
  induction h with
  | @one w hw hwg =>
    intro β; rw [st_app, st_app]
    rcases sig_or (c ∙ g) with hs | hs
    · cases hs with
      | app l _ =>
        exact nev_step (s₁ := st g (w :: (Lt l₁ l₂ l₃ l₄ c' N ∙ g ∙ w) :: β)) rfl (fr_hd (t := .leaf (none, l)) hc)
          (nev_AA hA hg hfg hw (.one hwg) β)
    · exact nev_two ⟨hs, fr_app hc hfg⟩ ⟨half_not_sig _ _ _ _ _ _ _, hA⟩ hwg β
  | more _ _ ih => intro β; rw [st_app]; exact ih _

/-- A tower on one term `Aq` and one term `Bq`, in either order. -/
theorem nev_alt (hc : Fr b c) (hA : Fr b (Lt l₁ l₂ l₃ l₄ c' N ∙ g)) (hg : Sig g) {t : LT} (ht : Sig t) : Fr b t → ∀ {u v : LT},
    Aq b (Lt l₁ l₂ l₃ l₄ c' N ∙ g) u → Bq b (Lt l₁ l₂ l₃ l₄ c' N ∙ g) (c ∙ g ∙ (Lt l₁ l₂ l₃ l₄ c' N ∙ g)) v → ∀ β,
    Nev b (st t (u :: v :: β)) ∧ Nev b (st t (v :: u :: β)) := by
  have hfg : Fr b g := by rw [Fr, has, Bool.or_eq_false_iff] at hA; exact hA.2
  have hB : Fr b (c ∙ g ∙ (Lt l₁ l₂ l₃ l₄ c' N ∙ g)) := fr_app (fr_app hc hfg) hA
  induction ht with
  | S l =>
    intro hf u v hu hv β
    cases β with
    | nil => exact ⟨nev_none rfl (fr_hd hf), nev_none rfl (fr_hd hf)⟩
    | cons z β =>
      exact ⟨nev_step (s₁ := st u (z :: (v ∙ z) :: β)) rfl (fr_hd hf) (nev_Aq hA hu _),
        nev_step (s₁ := st v (z :: (u ∙ z) :: β)) rfl (fr_hd hf) (nev_Bq hc hA hg hv _)⟩
  | @app l t _ ih =>
    intro hf u v hu hv β
    have hf' : Fr b t := by rw [Fr, has, Bool.or_eq_false_iff] at hf; exact hf.2
    exact ⟨nev_step (s₁ := st t (v :: (u ∙ v) :: β)) rfl (fr_hd hf) (ih hf' (.more hu (hv.good hB)) hv β).2,
      nev_step (s₁ := st t (u :: (v ∙ u) :: β)) rfl (fr_hd hf) (ih hf' hu (.more hv (hu.good hA)) β).1⟩
end

/-- **Only `S` and `S S` climb.**  Two letters `L c (L c' N)` on the slot `B` and a visitor `g` that is neither `S` nor `S S`, all terms: a leaf
`b` whose label and symbol occur neither in the letters nor in `g` (so it is in `B` or below) never comes to the head. -/
theorem climb_never (k₁ k₂ k₃ k₄ l₁ l₂ l₃ l₄ : Nat) (c c' N B g : LT) (ρ : List LT) (h1 : ∀ l, g ≠ .leaf (none, l))
    (h2 : ∀ l l', g ≠ .leaf (none, l) ∙ .leaf (none, l')) {b : Lf}
    (hb : b ∉ leaves (Lt k₁ k₂ k₃ k₄ c (Lt l₁ l₂ l₃ l₄ c' N))) (hbg : b ∉ leaves g) {hs : List Lf} {s : St}
    (h : SlotToll.Run hs (st (Lt k₁ k₂ k₃ k₄ c (Lt l₁ l₂ l₃ l₄ c' N)) (B :: g :: ρ)) s) : s.1 ≠ b := by
  have hf := fr_of hb
  have hfg := fr_of hbg
  have hf' := hf
  rw [Lt] at hf'
  simp only [Fr, has, Bool.or_eq_false_iff] at hf'
  obtain ⟨_, ⟨_, _, hc⟩, hr⟩ := hf'
  have hA : Fr b (Lt l₁ l₂ l₃ l₄ c' N ∙ g) := fr_app hr hfg
  have nA : Nd b (Lt l₁ l₂ l₃ l₄ c' N ∙ g) := ⟨half_not_sig _ _ _ _ _ _ _, hA⟩
  have nC : Nd b (c ∙ g ∙ (Lt l₁ l₂ l₃ l₄ c' N ∙ g)) := nd_r (fr_app hc hfg) nA
  refine nev_letter hf ?_ _ _ h
  rcases sig_or g with hs | hs
  · cases hs with
    | S l => exact absurd rfl (h1 l)
    | @app l t ht =>
      cases ht with
      | S l' => exact absurd rfl (h2 l l')
      | @app l' t ht =>
        have f1 := hfg
        simp only [Fr, has, Bool.or_eq_false_iff] at f1
        refine nev_step (s₁ := st (.leaf (none, l') ∙ t) (_ :: (_ ∙ _) :: _)) rfl (ne_of f1.1) ?_
        refine nev_step (s₁ := st t (_ :: (_ ∙ _) :: _)) rfl (ne_of f1.2.1) ?_
        exact (nev_alt hc hA (.app l (.app l' ht)) ht f1.2.2 (.one nC) (.one (.one nC) (nd_r hA nC)) _).1
  · exact nev_two ⟨hs, hfg⟩ nA nC _

/-- With an unknown `m` in the slot that occurs neither in the letters nor in the visitor. -/
theorem only_two (k₁ k₂ k₃ k₄ l₁ l₂ l₃ l₄ m : Nat) (c c' N B g : LT) (ρ : List LT) (h1 : ∀ l, g ≠ .leaf (none, l))
    (h2 : ∀ l l', g ≠ .leaf (none, l) ∙ .leaf (none, l'))
    (hb : ∀ l, (some m, l) ∉ leaves (Lt k₁ k₂ k₃ k₄ c (Lt l₁ l₂ l₃ l₄ c' N))) (hbg : ∀ l, (some m, l) ∉ leaves g) :
    ¬ ∃ hs s, SlotToll.Run hs (st (Lt k₁ k₂ k₃ k₄ c (Lt l₁ l₂ l₃ l₄ c' N)) (B :: g :: ρ)) s ∧ s.1.1 = some m := by
  rintro ⟨hs, s, h, e⟩
  exact climb_never k₁ k₂ k₃ k₄ l₁ l₂ l₃ l₄ c c' N B g ρ h1 h2 (hb s.1.2) (hbg s.1.2) h (Prod.ext e rfl)

end SelfCount
