import Ski.CodedLetter
open Term HnfS

/-!
# A walk with stride `j` along a list of programs that stays whole: the exit tells the input modulo `j` (UNIV-P4-FEEDBACK §133)

Notes: `notes/UNIV-P4-FEEDBACK.md` §132, §133; `notes/checks/univ/fb163_halve.py`.

**In plain words.**  The input `a` is a list: `a` letters with the program as code, then a few letters with the exits as codes.  A round looks at the entry `j` places further on and calls it.  The walk leaves at the first entry that is not the program, and since the tail is as wide as
the stride, which exit this is depends on `a` modulo `j`.  This is walking a unary word `j` letters at a time.  For `j = 2` the number of strides is `a / 2` for `a ≥ 2`, but nothing is halved: the number in hand at the exit writes `a` letters for an even `a` and `a - 1` for an odd one, so as a value it is **the
input again, rounded down**.  The run does decide the parity: the pattern of the input is the same for every `a`.

**Setting.**  Plain head reduction; `Hd n t t'`: `n` head steps from `t` to `t'`; `on t r` is `t` applied to the list `r`.  From `OwnRacer` and `SelfStop`: the letter `wl N`, which writes a race letter; written words `Rac M n A`; the bottom `bot y` of the race; `lsL u cs`, a word of race letters on `u`
with the codes `cs`, any terms, the first outermost; `bsL u cs`, the base that races it.  From `CodedLetter`: `Nm b m s O`, a number by what it does: on a written visitor with one entry below, `O` writes `m` letters and comes to `b`, in `s` steps.

* **The programs** `Cj j`, pure S with `16 j + 22` leaves: `Cj (j + 1) O` goes to `Cj j (wl O) ⋯` in `6` steps (`Cj_succ`), and `Cj 1 = Cp`.  So `Cj j` puts `j` letters on its number and then starts the race as `SelfStop` does.
* **`round`**, for any codes: the program on a number `m`, whose base has `m + j + 1` letters `ds`, then a letter with the code `c`, then at least one more: `c` comes to the head on the next number, which writes `j` letters more.  `round_wrap`: that number is literally
  `wrap (wl (⋯ (wl O))) P`.  **The exits are codes**: a program that stands as the code of a letter gets the number itself as its first argument, while the bottom `u` gets it only inside other terms.
* **`divide`**: the input is `inp (Cj j) xs w a`: `a` letters with the program as code, then `j + 1` letters with the codes `xs`, on `w`.  For `a = j k + i`, `2 ≤ i ≤ j + 1`, the code at place `i` from the bottom of `xs` comes to the head after `k + 1` rounds, at step
  `Et j (k + 1)`, on a number that writes `j (k + 1)` letters; `Et j k = (59 + 27 j) k + (21 j + 13) k (k - 1) / 2`.  So for `a ≥ 2` the exit tells `a` modulo `j`.  `a = 1` (`one`) and `a = 0` (`none`) both end at the bottom `w`, after one round.
* **`j = 2`** (`Half p q e w a`, for all `p`, `q`, `e`, `w`), `58 a + 72` leaves besides them (`half_size`, `half_pure`):
  `half_even`: `a = 2 k`, `k ≥ 1`: **`q`** at step `113 k + 55 k (k - 1) / 2`;  `half_odd`: `a = 2 k + 1`, `k ≥ 1`: **`p`** at the same step, both on a number that writes `2 k` letters;
  `half_one`: `a = 1`: **`w`** at step `110`;  `half_zero`: `a = 0`: `w` at step `89`.
* **Verdicts** over S and one `K` per start (`half_SK`, `half_oneK`), `K` inert: the run stops iff `a ≥ 2` is even (`even_stops`), iff `a ≥ 3` is odd (`odd_stops`), iff `a ≤ 1` (`one_stops`).
* **Which copy serves which round.**  `called_letter`: round `k` (from `0`) calls **the code of the letter number `j k + j + 2` of the input**, counted from `1` at the outside; for `j = 2` (`half_letter`) this is letter `2 k + 4`.  `one_call`: with the label in one such letter only, the whole run up to
  the exit has **exactly one call** of it.  So every round runs another written copy of the program.  The copies in the other letters, for `j = 2` the first three and every second one after them, are not called before the exit: any terms may stand there.  After the exit they may be, since
  the number holds the whole list.
* `all_calls`, `calls_only`, `call_times`, `half_calls`: with the same label for all copies there are exactly `k + 1` calls, one at each step `Et j m`, `m ≤ k` (for `j = 2` and `a ≥ 2`: `a / 2` calls).  `SelfStop.Run.er` with `er_lab`: without the label this is the head run, with one term `u` for all exits.
* **What the number at the exit tells.**  As a term it determines `k` (`exit_inj`), and with fixed `p`, `q`, `e`, `w` also `a` (`half_inj`).  This is about terms and step counts, not about what a program can find out.  `blind`: run on a written visitor, the number brings the visitor's bottom `t` to the head on
  `S (rest) G`, where the rest is the letters of the input that are left.  At the exits for `j = 2` these are the same for every `k` of one parity; `k` enters only through `G`, the step and the entries below.  `forced`: without its wrapper the number, with its last two letters, writes all its letters on every term.

**What is new.**
* Not the sets: `even_is_divide` and `odd_is_evenodd` give two of them as the families of `Divide.divides_stops` with `k = 1` and of `EvenOdd.parity_stops`, shifted; `a ≤ 1` is a threshold.
* In `Divide` the rounds also step through the letters with stride `k + 1`, each served by the code of the next letter, and the number is used up.  So a count of rounds that is a quotient, and an end that depends on the remainder, are not new.  Here the list stays whole, a number grows, and each
  remainder calls a program of its own on it.
* `SelfStop.roundL` and `listed` already have any codes, and a code that gets the number.  New against them is the stride: `j` letters in each round, and so one exit for each remainder.

**What this is not.**  It is no halving of a number: the half is a count of rounds, and the number at the exit writes `j k` letters, not `k`.  No program here uses it, and nothing turns it into an input word again; whether a program can make a word of `k` letters from it is open.  The input is given, with a
copy of the program in each of its `a` letters, so the start pays for the rounds in advance, and more than it uses; every `a` reaches an exit.  This is one turn: after the exit nothing comes back.  The numbers act as described only on written visitors with an entry below; they are not literal words.
Not here: the same table on the base `S tau (S L)` and old numbers as codes (T5 and T6 of the script), which are tested only.  The race of two written words is in `CodedLetter` (`word_le`, `word_gt`).
Steps say when a term stands at the head, not that it does so for the first time, unless it is an atom.  Nothing is said about the Collatz map or about universality.
-/

namespace Halve
open S10 ParityStack SteeredLoop RaceRound OpenLetter OwnRacer
open SelfStop (bot TT Dp Cp Rac.up write1' hd_same hd_le lsL bsL retL unl unl_on Run er er_pure)
open CodedLetter (Nm)
open ParityReader (hdS hdK)
open HeadTypes (Hits)

/-! ## The race with a list of codes, and numbers with a free step count -/

/-- `SelfStop.baseL`, with the letters that are passed as a list `ds` of length `n + 2`. -/
theorem base_len (u t : Term) (cs ds : List Term) (n : Nat) (hd : ds.length = n + 2) {A : Term} (hA : Rac t (n + 2) A) (r : List Term) : ∃ G r',
    Hd (8 * (n + 2) + 6) (on (bsL u (ds ++ cs) ⬝ A) r) (on (lsL u cs ⬝ (t ⬝ (S ⬝ lsL u cs ⬝ G))) r') := by
  match ds, hd with
  | x :: y :: p, hd =>
    obtain rfl : p.length = n := by simp only [List.length_cons] at hd; omega
    exact SelfStop.baseL u t x y p cs hA r

/-- One letter. -/
theorem _root_.CodedLetter.Nm.letter {b : Term} {s m : Nat} {O : Term} (h : Nm b m s O) : Nm b (m + 1) (s + 13) (wl O) := fun ν M e r =>
  let ⟨e₂, r₂, h2⟩ := write1' O (S ⬝ (J ν ⬝ M)) (e :: r)
  let ⟨A, r', hA, h3⟩ := h O (S ⬝ (J ν ⬝ M)) e₂ r₂
  ⟨A, r', Rac.up hA, (h2.trans h3).cast (by omega)⟩
theorem _root_.CodedLetter.Nm.word {b : Term} {s m : Nat} {O : Term} (h : Nm b m s O) (j : Nat) : Nm b (m + j) (s + 13 * j) (word wl O j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.letter
/-- What the bottom of the race hands on: `y` in a wrapper.  `SelfStop.nx O P` is `wrap (wl O) P`, and `CodedLetter.nc c O P` is `wrap (wc c O) P`. -/
def wrap (y P : Term) : Term := S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ y) ⬝ P)
theorem _root_.CodedLetter.Nm.wrap {b : Term} {s m : Nat} {y : Term} (h : Nm b m s y) (P : Term) : Nm b m (s + 13) (wrap y P) := fun ν M e r => by
  have h1 : ∃ x1 x2 x3 x4 x5 x6 x7 x8, Hd 13 (Halve.wrap y P ⬝ (S ⬝ (J ν ⬝ M)) ⬝ e) (y ⬝ (S ⬝ (J ν ⬝ M)) ⬝ x1 ⬝ x2 ⬝ x3 ⬝ x4 ⬝ x5 ⬝ x6 ⬝ x7 ⬝ x8) :=
    ⟨_, _, _, _, _, _, _, _, .of_runH rfl⟩
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, h1⟩ := h1
  obtain ⟨A, r', hA, h2⟩ := h ν M x1 (x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: r)
  exact ⟨A, r', hA, ((h1.apps r).trans h2).cast (by omega)⟩

/-! ## The programs -/

/-- The program that adds `j` letters in each round. -/
def Cj : Nat → Term
  | 0 => U (S ⬝ S) (U S (U (S ⬝ (S ⬝ TT)) Dp))
  | j + 1 => U (S ⬝ S) (U S (U (S ⬝ (S ⬝ g)) (Cj j)))

theorem Cj_one : Cj 1 = Cp := rfl
/-- One prefix puts one letter on the number. -/
theorem Cj_succ (j : Nat) (O : Term) (r : List Term) : ∃ r', Hd 6 (on (Cj (j + 1) ⬝ O) r) (on (Cj j ⬝ wl O) r') :=
  ⟨(J O ⬝ wl O) :: (S ⬝ S ⬝ O ⬝ J O) :: (O ⬝ (S ⬝ S ⬝ O)) :: r, (((U_rule (S ⬝ S) (U S (U (S ⬝ (S ⬝ g)) (Cj j))) O).apps r).trans ((U_rule S (U (S ⬝ (S ⬝ g)) (Cj j)) (S ⬝ S ⬝ O)).apps ((O ⬝ (S ⬝ S ⬝ O)) :: r))).trans
    ((U_rule (S ⬝ (S ⬝ g)) (Cj j) (J O)).apps ((S ⬝ S ⬝ O ⬝ J O) :: (O ⬝ (S ⬝ S ⬝ O)) :: r))⟩
/-- `C₂ O` goes to `Cp (wl O)` in `6` steps. -/
theorem C2_rule (O : Term) (r : List Term) : ∃ r', Hd 6 (on (Cj 2 ⬝ O) r) (on (Cp ⬝ wl O) r') := Cj_succ 1 O r

theorem word_in (O : Term) : ∀ j, word wl (wl O) j = word wl O (j + 1)
  | 0 => rfl
  | j + 1 => congrArg wl (word_in O j)
theorem start_y' (y : Term) (r : List Term) : ∃ e r', Hd 21 (on (Cj 0 ⬝ y) r) (on (y ⬝ (S ⬝ (J y ⬝ bot y))) (e :: r')) := by
  have h : ∃ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10, Hd 21 (Cj 0 ⬝ y) (y ⬝ (S ⬝ (J y ⬝ bot y)) ⬝ x1 ⬝ x2 ⬝ x3 ⬝ x4 ⬝ x5 ⬝ x6 ⬝ x7 ⬝ x8 ⬝ x9 ⬝ x10) := ⟨_, _, _, _, _, _, _, _, _, _, .of_runH rfl⟩
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, h⟩ := h
  exact ⟨x1, x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: r, h.apps r⟩
theorem start : ∀ (j : Nat) (O : Term) (r : List Term), ∃ e r',
    Hd (6 * j + 21) (on (Cj j ⬝ O) r) (on (word wl O j ⬝ (S ⬝ (J (word wl O j) ⬝ bot (word wl O j)))) (e :: r'))
  | 0, O, r => start_y' O r
  | j + 1, O, r => by
    obtain ⟨r₁, h1⟩ := Cj_succ j O r
    obtain ⟨e, r', h2⟩ := start j (wl O) r₁
    rw [word_in] at h2
    exact ⟨e, r', (h1.trans h2).cast (by omega)⟩

/-! ## A round -/

/-- From the program on a number `m` to the end of the race: the letters `cs` of the racer are left. -/
theorem to_end (u : Term) (cs ds : List Term) {j m s : Nat} (hj : 1 ≤ j) (hd : ds.length = m + j + 1) {O : Term} (h : Nm (bsL u (ds ++ cs)) m s O) (r : List Term) : ∃ G r',
    Hd (s + 8 * m + 27 * j + 35) (on (Cj j ⬝ O) r) (on (lsL u cs ⬝ (bot (word wl O j) ⬝ (S ⬝ lsL u cs ⬝ G))) r') := by
  obtain ⟨e, r₁, h1⟩ := start j O r
  obtain ⟨A, r₂, hA, h2⟩ := h.word j (word wl O j) (bot (word wl O j)) e r₁
  obtain ⟨n, hn⟩ : ∃ n, m + j = n + 1 := ⟨m + j - 1, by omega⟩
  rw [hn] at hA
  obtain ⟨G, r', h3⟩ := base_len u (bot (word wl O j)) cs ds n (by omega) hA r₂
  exact ⟨G, r', ((h1.trans h2).trans h3).cast (by omega)⟩

/-- **A round, any codes**: if at least two letters are left, the code `c` of the outer one gets the next number, with `j` letters more, literally `wrap (wl (⋯ (wl O))) P` for some `P`.  It has the form `S S ⋯`, which `CodedLetter.call` needs. -/
theorem round_wrap (u c d : Term) (es ds : List Term) {j m s : Nat} (hj : 1 ≤ j) (hd : ds.length = m + j + 1) {O : Term} (h : Nm (bsL u (ds ++ c :: d :: es)) m s O) (r : List Term) :
    ∃ P r', Nm (bsL u (ds ++ c :: d :: es)) (m + j) (s + 13 * j + 13) (wrap (word wl O j) P) ∧ Hd (s + 8 * m + 27 * j + 59) (on (Cj j ⬝ O) r) (on (c ⬝ wrap (word wl O j) P) r') := by
  obtain ⟨G, r₁, h1⟩ := to_end u (c :: d :: es) ds hj hd h r
  obtain ⟨r', h2⟩ := retL c d (lsL u es) (word wl O j) G r₁
  exact ⟨_, r', (h.word j).wrap _, (h1.trans h2).cast (by omega)⟩
/-- The same with the next number unspecified. -/
theorem round (u c d : Term) (es ds : List Term) {j m s : Nat} (hj : 1 ≤ j) (hd : ds.length = m + j + 1) {O : Term} (h : Nm (bsL u (ds ++ c :: d :: es)) m s O) (r : List Term) :
    ∃ O' r', Nm (bsL u (ds ++ c :: d :: es)) (m + j) (s + 13 * j + 13) O' ∧ Hd (s + 8 * m + 27 * j + 59) (on (Cj j ⬝ O) r) (on (c ⬝ O') r') :=
  let ⟨_, r', h1, h2⟩ := round_wrap u c d es ds hj hd h r
  ⟨_, r', h1, h2⟩

/-! ## The loop -/

/-- The steps before round `k`. -/
def Et (j k : Nat) : Nat := (59 + 27 * j) * k + (21 * j + 13) * (k * (k - 1) / 2)
theorem Et_succ (j k : Nat) : Et j (k + 1) = Et j k + ((59 + 27 * j) + (21 * j + 13) * k) := by
  unfold Et; rw [tri, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
theorem Et_two (k : Nat) : Et 2 k = 113 * k + 55 * (k * (k - 1) / 2) := rfl

/-- The input `a`: `a` letters with the code `c`, then the letters with the codes `xs`, on `w`. -/
def inp (c : Term) (xs : List Term) (w : Term) (a : Nat) : Term := bsL w (List.replicate a c ++ xs)

/-- The step count of a round, in terms of the number of rounds before it. -/
theorem cost (j k : Nat) : (13 * j + 13) * k + 8 * (j * k) + 27 * j + 59 = (59 + 27 * j) + (21 * j + 13) * k := by
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]; omega
theorem cost' (j k : Nat) : (13 * j + 13) * (k + 1) = (13 * j + 13) * k + 13 * j + 13 := by rw [Nat.mul_add]; omega

theorem drops (c : Term) (a n : Nat) (xs : List Term) (h : n ≤ a) : List.replicate a c ++ xs = List.replicate n c ++ (List.replicate (a - n) c ++ xs) := by
  rw [← List.append_assoc, List.replicate_append_replicate, show n + (a - n) = a by omega]

/-- **The rounds that return** to the code `c`: `xs` has `j + 1` letters, and at least `j + 2` are left. -/
theorem again (c w : Term) (xs : List Term) {j k a : Nat} (hj : 1 ≤ j) (hx : xs.length = j + 1) (ha : j * (k + 1) + 2 ≤ a) {O : Term}
    (h : Nm (inp c xs w a) (j * k) ((13 * j + 13) * k) O) (r : List Term) : ∃ O' r', Nm (inp c xs w a) (j * (k + 1)) ((13 * j + 13) * (k + 1)) O' ∧
    Hd (59 + 27 * j + (21 * j + 13) * k) (on (Cj j ⬝ O) r) (on (c ⬝ O') r') := by
  have e1 : j * (k + 1) = j * k + j := Nat.mul_succ j k
  obtain ⟨b, hb⟩ : ∃ b, a - (j * k + j + 1) = b + 1 := ⟨a - (j * k + j + 2), by omega⟩
  obtain ⟨d, es, hde⟩ : ∃ d es, List.replicate b c ++ xs = d :: es := by
    cases b with
    | zero => match xs, hx with | d :: es, _ => exact ⟨d, es, rfl⟩
    | succ b => exact ⟨c, _, rfl⟩
  have hs : inp c xs w a = bsL w (List.replicate (j * k + j + 1) c ++ c :: d :: es) := by
    unfold inp; rw [drops c a (j * k + j + 1) xs (by omega), hb, ← hde]; rfl
  rw [hs] at h ⊢
  obtain ⟨O', r', h1, h2⟩ := round w c d es (List.replicate (j * k + j + 1) c) hj List.length_replicate h r
  rw [cost', e1]
  exact ⟨O', r', h1, h2.cast (cost j k)⟩

/-- **The loop**, general `j`: after `k` rounds the code `c = Cj j` is on a number that writes `j k` letters. -/
theorem loop (w : Term) (xs : List Term) {j a : Nat} (hj : 1 ≤ j) (hx : xs.length = j + 1) (r : List Term) : ∀ k, k = 0 ∨ j * k + 2 ≤ a → ∃ O r',
    Nm (inp (Cj j) xs w a) (j * k) ((13 * j + 13) * k) O ∧ Hd (Et j k) (on (Cj j ⬝ inp (Cj j) xs w a) r) (on (Cj j ⬝ O) r')
  | 0, _ => ⟨_, r, by rw [Nat.mul_zero, Nat.mul_zero]; exact .zero _, .cast (.refl _) (by unfold Et; simp)⟩
  | k + 1, hk => by
    have hk : j * (k + 1) + 2 ≤ a := hk.resolve_left (Nat.succ_ne_zero k)
    have e1 : j * (k + 1) = j * k + j := Nat.mul_succ j k
    have hk' : j * k + 2 ≤ a := by omega
    obtain ⟨O, r₁, hO, h1⟩ := loop w xs hj hx r k (.inr hk')
    obtain ⟨O', r', hO', h2⟩ := again (Cj j) w xs hj hx hk hO r₁
    exact ⟨O', r', hO', (h1.trans h2).cast (Et_succ j k).symm⟩

/-- The last round: `a = j k + i` with `i = es.length + 2` letters left, so `2 ≤ i ≤ j + 1`; the code `x` at place `i` from the bottom is called. -/
theorem out (c w x d : Term) (zs es : List Term) {j k : Nat} (hj : 1 ≤ j) (hx : (zs ++ x :: d :: es).length = j + 1) {O : Term}
    (h : Nm (inp c (zs ++ x :: d :: es) w (j * k + (es.length + 2))) (j * k) ((13 * j + 13) * k) O) (r : List Term) : ∃ O' r',
    Nm (inp c (zs ++ x :: d :: es) w (j * k + (es.length + 2))) (j * (k + 1)) ((13 * j + 13) * (k + 1)) O' ∧
    Hd (59 + 27 * j + (21 * j + 13) * k) (on (Cj j ⬝ O) r) (on (x ⬝ O') r') := by
  have hs : inp c (zs ++ x :: d :: es) w (j * k + (es.length + 2)) = bsL w ((List.replicate (j * k + (es.length + 2)) c ++ zs) ++ x :: d :: es) := by unfold inp; rw [List.append_assoc]
  rw [hs] at h ⊢
  simp only [List.length_append, List.length_cons] at hx
  obtain ⟨O', r', h1, h2⟩ := round w x d es (List.replicate (j * k + (es.length + 2)) c ++ zs) hj (by rw [List.length_append, List.length_replicate]; omega) h r
  rw [cost', Nat.mul_succ]
  exact ⟨O', r', h1, h2.cast (cost j k)⟩

/-- **DIVIDE BY `j`**: for `a = j k + i`, `2 ≤ i ≤ j + 1`, the code at place `i` from the bottom of `xs` comes to the head after `k + 1` rounds, on a number that writes `j (k + 1)` letters. -/
theorem divide (w x d : Term) (zs es : List Term) {j : Nat} (hj : 1 ≤ j) (hx : (zs ++ x :: d :: es).length = j + 1) (k : Nat) (r : List Term) : ∃ O' r',
    Nm (inp (Cj j) (zs ++ x :: d :: es) w (j * k + (es.length + 2))) (j * (k + 1)) ((13 * j + 13) * (k + 1)) O' ∧
    Hd (Et j (k + 1)) (on (Cj j ⬝ inp (Cj j) (zs ++ x :: d :: es) w (j * k + (es.length + 2))) r) (on (x ⬝ O') r') := by
  obtain ⟨O, r₁, hO, h1⟩ := loop w (zs ++ x :: d :: es) (a := j * k + (es.length + 2)) hj hx r k (.inr (by omega))
  obtain ⟨O', r', hO', h2⟩ := out (Cj j) w x d zs es hj hx hO r₁
  exact ⟨O', r', hO', (h1.trans h2).cast (Et_succ j k).symm⟩

/-- `a = 1`: one letter is left; the bottom `w` comes to the head, with the code `e` of the last letter on the next number as its first argument. -/
theorem one (w e : Term) (zs : List Term) {j : Nat} (hj : 1 ≤ j) (hx : zs.length = j) (c : Term) (r : List Term) : ∃ O' r', Nm (inp c (zs ++ [e]) w 1) j (13 * j + 13) O' ∧
    Hd (27 * j + 56) (on (Cj j ⬝ inp c (zs ++ [e]) w 1) r) (on (w ⬝ (e ⬝ O' ⬝ (S ⬝ w ⬝ O')) ⬝ (O' ⬝ (e ⬝ O' ⬝ (S ⬝ w ⬝ O')))) r') := by
  have hs : inp c (zs ++ [e]) w 1 = bsL w ((c :: zs) ++ [e]) := rfl
  rw [hs]
  have h0 := Nm.zero (bsL w ((c :: zs) ++ [e]))
  obtain ⟨G, r₁, h1⟩ := to_end w [e] (c :: zs) hj (by rw [List.length_cons]; omega) h0 r
  obtain ⟨r', h2⟩ := SelfStop.leave e w (word wl (bsL w ((c :: zs) ++ [e])) j) G r₁
  have hn := (h0.word j).wrap (S ⬝ l e w ⬝ G)
  rw [Nat.zero_add, Nat.zero_add] at hn
  exact ⟨_, r', hn, (h1.trans h2).cast (by omega)⟩
/-- `a = 0`: no letter is left. -/
theorem none (w : Term) (xs : List Term) {j : Nat} (hj : 1 ≤ j) (hx : xs.length = j + 1) (c : Term) (r : List Term) : ∃ X r',
    Hd (27 * j + 35) (on (Cj j ⬝ inp c xs w 0) r) (on (w ⬝ X) r') := by
  have hs : inp c xs w 0 = bsL w (xs ++ []) := by rw [List.append_nil]; rfl
  rw [hs]
  obtain ⟨G, r₁, h1⟩ := to_end w [] xs hj (by omega) (.zero _) r
  exact ⟨_, r₁, h1.cast (by omega)⟩

/-! ## Which copy of the program is called -/

theorem cut (x : Term) : ∀ (cs : List Term) (p : Nat), cs[p]? = some x → p + 2 ≤ cs.length → ∃ ds d es, cs = ds ++ x :: d :: es ∧ ds.length = p
  | [], _, h, _ => by cases h
  | [_], 0, _, h => absurd h (by simp)
  | _ :: d :: es, 0, h, _ => ⟨[], d, es, by cases h; rfl, rfl⟩
  | c :: cs, p + 1, h, hl => by
    obtain ⟨ds, d, es, e, hd⟩ := cut x cs p h (Nat.le_of_succ_le_succ hl)
    exact ⟨c :: ds, d, es, by rw [e]; rfl, congrArg Nat.succ hd⟩

/-- The round with the number `j k` on a word with any codes: it calls the code of the letter number `j k + j + 2`. -/
theorem serve (w : Term) (cs : List Term) {j k : Nat} (hj : 1 ≤ j) {x O : Term} (hO : Nm (bsL w cs) (j * k) ((13 * j + 13) * k) O) (hx : cs[j * k + j + 1]? = some x) (hl : j * k + j + 3 ≤ cs.length) (r : List Term) :
    ∃ O' r', Nm (bsL w cs) (j * (k + 1)) ((13 * j + 13) * (k + 1)) O' ∧ Hd (59 + 27 * j + (21 * j + 13) * k) (on (Cj j ⬝ O) r) (on (x ⬝ O') r') := by
  obtain ⟨ds, d, es, rfl, hd⟩ := cut x cs _ hx (by omega)
  obtain ⟨O', r', h1, h2⟩ := round w x d es ds hj hd hO r
  rw [cost', Nat.mul_succ]
  exact ⟨O', r', h1, h2.cast (cost j k)⟩

/-- **The copy that is called in round `k`** (from `0`) is the code of the letter number `j k + j + 2` of the word, counted from `1` at the outside.  The word has any codes `cs`; only those at the places of the rounds before have to be the program. -/
theorem called_letter (w : Term) (cs : List Term) {j : Nat} (hj : 1 ≤ j) (r : List Term) : ∀ (k : Nat) (x : Term), (∀ i, i < k → cs[j * i + j + 1]? = some (Cj j)) → cs[j * k + j + 1]? = some x → j * k + j + 3 ≤ cs.length →
    ∃ O r', Nm (bsL w cs) (j * (k + 1)) ((13 * j + 13) * (k + 1)) O ∧ Hd (Et j (k + 1)) (on (Cj j ⬝ bsL w cs) r) (on (x ⬝ O) r') := by
  intro k
  induction k with
  | zero =>
    intro x _ hx hl
    obtain ⟨O, r', h1, h2⟩ := serve w cs (k := 0) hj (by rw [Nat.mul_zero, Nat.mul_zero]; exact .zero _) hx hl r
    exact ⟨O, r', h1, h2.cast (by rw [Et_succ]; unfold Et; simp)⟩
  | succ k ih =>
    intro x hC hx hl
    have e1 : j * (k + 1) = j * k + j := Nat.mul_succ j k
    obtain ⟨O, r₁, hO, h1⟩ := ih (Cj j) (fun i hi => hC i (by omega)) (hC k (by omega)) (by omega)
    obtain ⟨O', r', hO', h2⟩ := serve w cs hj hO hx hl r₁
    exact ⟨O', r', hO', (h1.trans h2).cast (Et_succ j (k + 1)).symm⟩

/-- `j = 2`: round `k` (from `0`) calls the code of the letter number `2 k + 4`.  Every second letter is passed over: its code may be anything before the exit. -/
theorem half_letter (w x : Term) (cs : List Term) (k : Nat) (hC : ∀ i, i < k → cs[2 * i + 3]? = some (Cj 2)) (hx : cs[2 * k + 3]? = some x) (hl : 2 * k + 5 ≤ cs.length) (r : List Term) :
    ∃ O r', Nm (bsL w cs) (2 * (k + 1)) (39 * (k + 1)) O ∧ Hd (113 * (k + 1) + 55 * ((k + 1) * k / 2)) (on (Cj 2 ⬝ bsL w cs) r) (on (x ⬝ O) r') :=
  called_letter w cs (j := 2) (by omega) r k x hC hx hl

/-! ## HALVE, parity and the stop at one -/

/-- The start: the input `a` with the exits `p` (odd), `q` (even) and `w`. -/
def Half (p q e w : Term) (a : Nat) : Term := Cj 2 ⬝ inp (Cj 2) [p, q, e] w a

/-- **`a = 2 (k + 1)`**: `q` after `k + 1` rounds, on a number that writes `2 (k + 1)` letters. -/
theorem half_even (p q e w : Term) (k : Nat) (r : List Term) : ∃ O r', Nm (inp (Cj 2) [p, q, e] w (2 * (k + 1))) (2 * (k + 1)) (39 * (k + 1)) O ∧
    Hd (113 * (k + 1) + 55 * ((k + 1) * k / 2)) (on (Half p q e w (2 * (k + 1))) r) (on (q ⬝ O) r') := divide w q e [p] [] (j := 2) (by omega) rfl k r
/-- **`a = 2 (k + 1) + 1`**: `p`, at the same step. -/
theorem half_odd (p q e w : Term) (k : Nat) (r : List Term) : ∃ O r', Nm (inp (Cj 2) [p, q, e] w (2 * (k + 1) + 1)) (2 * (k + 1)) (39 * (k + 1)) O ∧
    Hd (113 * (k + 1) + 55 * ((k + 1) * k / 2)) (on (Half p q e w (2 * (k + 1) + 1)) r) (on (p ⬝ O) r') := divide w p q [] [e] (j := 2) (by omega) rfl k r
/-- **`a = 1`**: the stop `w`. -/
theorem half_one (p q e w : Term) (r : List Term) : ∃ O r', Nm (inp (Cj 2) [p, q, e] w 1) 2 39 O ∧
    Hd 110 (on (Half p q e w 1) r) (on (w ⬝ (e ⬝ O ⬝ (S ⬝ w ⬝ O)) ⬝ (O ⬝ (e ⬝ O ⬝ (S ⬝ w ⬝ O)))) r') := one w e [p, q] (j := 2) (by omega) rfl (Cj 2) r
/-- `a = 0`: `w` as well, at another step. -/
theorem half_zero (p q e w : Term) (r : List Term) : ∃ X r', Hd 89 (on (Half p q e w 0) r) (on (w ⬝ X) r') := none w [p, q, e] (j := 2) (by omega) rfl (Cj 2) r

/-! ### Size and pure S -/

theorem size_Cj : ∀ j, TransferLoop.sz (Cj j) = 16 * j + 22
  | 0 => rfl
  | j + 1 => by show 1 + (1 + (1 + (1 + (1 + (1 + TransferLoop.sz (Cj j)) + 7)) + 1)) + 2 = _; rw [size_Cj j]; omega
theorem size_lsL (c : Term) (u : Term) (xs : List Term) : ∀ a, TransferLoop.sz (lsL u (List.replicate a c ++ xs)) = (TransferLoop.sz c + 4) * a + TransferLoop.sz (lsL u xs)
  | 0 => by rw [Nat.mul_zero, Nat.zero_add]; rfl
  | a + 1 => by
    show 1 + (2 + TransferLoop.sz c) + (1 + TransferLoop.sz (lsL u (List.replicate a c ++ xs))) = _
    rw [size_lsL c u xs a, Nat.mul_succ]; omega
theorem half_size (p q e w : Term) (a : Nat) :
    TransferLoop.sz (Half p q e w a) = 58 * a + 72 + (TransferLoop.sz p + TransferLoop.sz q + TransferLoop.sz e + TransferLoop.sz w) := by
  show 54 + (1 + (1 + TransferLoop.sz (lsL w (List.replicate a (Cj 2) ++ [p, q, e]))) + 4) = _
  rw [size_lsL, size_Cj]
  show 54 + (1 + (1 + (58 * a + (1 + (2 + TransferLoop.sz p) + (1 + (1 + (2 + TransferLoop.sz q) + (1 + (1 + (2 + TransferLoop.sz e) + (1 + TransferLoop.sz w)))))))) + 4) = _
  omega

theorem sk_Cj (j : Nat) : PureS (Cj j) := by
  induction j with
  | zero => repeat constructor
  | succ j ih => exact SelfWrite.pure_U (.app .S .S) (SelfWrite.pure_U .S (SelfWrite.pure_U (.app .S (.app .S OwnRacer.pure_g)) ih))
theorem pure_lsL {u : Term} (hu : PureS u) : ∀ {cs : List Term}, (∀ c ∈ cs, PureS c) → PureS (lsL u cs)
  | [], _ => hu
  | c :: _, h => .app (.app .S (.app (.app .S .S) (h c (.head _)))) (.app .S (pure_lsL hu fun x hx => h x (.tail _ hx)))
theorem half_pure {p q e w : Term} (hp : PureS p) (hq : PureS q) (he : PureS e) (hw : PureS w) (a : Nat) : PureS (Half p q e w a) := by
  refine .app (sk_Cj 2) (.app (.app .S (.app .S (pure_lsL hw fun c hc => ?_))) (.app (.app .S .S) (.app .S .S)))
  rcases List.mem_append.mp hc with h | h
  · rw [List.eq_of_mem_replicate h]; exact sk_Cj 2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> assumption

/-! ### Verdicts over S and one marker -/

/-- Every input is `0`, `1`, `2 (k + 1)` or `2 (k + 1) + 1`. -/
theorem split (a : Nat) : a = 0 ∨ a = 1 ∨ (∃ k, a = 2 * (k + 1)) ∨ ∃ k, a = 2 * (k + 1) + 1 := by
  rcases Nat.lt_or_ge a 2 with h | h
  · rcases Nat.lt_or_ge a 1 with h' | h'
    · exact .inl (by omega)
    · exact .inr (.inl (by omega))
  · rcases Nat.mod_two_eq_zero_or_one a with h' | h'
    · exact .inr (.inr (.inl ⟨a / 2 - 1, by omega⟩))
    · exact .inr (.inr (.inr ⟨a / 2 - 1, by omega⟩))

/-- The exit that comes, and one argument. -/
theorem exits (p q e w : Term) (a : Nat) : ∃ n X r, Hd n (Half p q e w a) (on ((if a ≤ 1 then w else if a % 2 = 0 then q else p) ⬝ X) r) := by
  rcases split a with rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨X, r, h⟩ := half_zero p q e w []; exact ⟨_, X, r, h⟩
  · obtain ⟨O, r, _, h⟩ := half_one p q e w []; exact ⟨_, _, _ :: r, h⟩
  · obtain ⟨O, r, _, h⟩ := half_even p q e w k []
    rw [if_neg (by omega), if_pos (by omega)]; exact ⟨_, O, r, h⟩
  · obtain ⟨O, r, _, h⟩ := half_odd p q e w k []
    rw [if_neg (by omega), if_neg (by omega)]; exact ⟨_, O, r, h⟩

/-- A side that is never left, as in `EvenOdd`. -/
abbrev lp : Term := EvenOdd.lp

theorem hit {p q e w : Term} {a : Nat} (h : (if a ≤ 1 then w else if a % 2 = 0 then q else p) = K) : Hits (Half p q e w a) := by
  obtain ⟨n, X, r, e⟩ := exits p q e w a
  rw [h] at e
  exact ⟨_, _, e, ReturnBase.hdK_eq r (K ⬝ X)⟩
theorem endless {p q e w : Term} {a : Nat} (h : (if a ≤ 1 then w else if a % 2 = 0 then q else p) = lp) : Race.Endless (Half p q e w a) := by
  obtain ⟨n, X, r, e⟩ := exits p q e w a
  rw [h] at e
  exact .of_hd e (EvenOdd.lp_endless X r)
theorem verdict {P : Prop} [Decidable P] {p q e w : Term} {a : Nat} (h : (if a ≤ 1 then w else if a % 2 = 0 then q else p) = if P then K else lp) :
    (Hits (Half p q e w a) ↔ P) ∧ (Race.Stops (Half p q e w a) ↔ P) := by
  by_cases hP : P
  · rw [if_pos hP] at h
    have hh := hit (e := e) h
    exact ⟨⟨fun _ => hP, fun _ => hh⟩, ⟨fun _ => hP, fun _ => let ⟨N, v, e, hv⟩ := hh; ⟨N, v, e, .inl hv⟩⟩⟩
  · rw [if_neg hP] at h
    have hh := endless (e := e) h
    exact ⟨⟨fun h' => (TwoSides.not_hits hh h').elim, fun h' => (hP h').elim⟩, ⟨fun h' => (hh.not_stops h').elim, fun h' => (hP h').elim⟩⟩

/-- The starts are over S and `K` if the four parts are, and hold as many `K` as these. -/
theorem sk_lsL {u : Term} (hu : Race.SK u) : ∀ {cs : List Term}, (∀ c ∈ cs, Race.SK c) → Race.SK (lsL u cs)
  | [], _ => hu
  | c :: _, h => .app (.app .S (.app (.app .S .S) (h c (.head _)))) (.app .S (sk_lsL hu fun x hx => h x (.tail _ hx)))
theorem half_SK {p q e w : Term} (hp : Race.SK p) (hq : Race.SK q) (he : Race.SK e) (hw : Race.SK w) (a : Nat) : Race.SK (Half p q e w a) := by
  refine .app (.of_pure (sk_Cj 2)) (.app (.app .S (.app .S (sk_lsL hw fun c hc => ?_))) (.app (.app .S .S) (.app .S .S)))
  rcases List.mem_append.mp hc with h | h
  · rw [List.eq_of_mem_replicate h]; exact .of_pure (sk_Cj 2)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> assumption
theorem nK_half (p q e w : Term) : ∀ a, Race.nK (lsL w (List.replicate a (Cj 2) ++ [p, q, e])) = Race.nK p + Race.nK q + Race.nK e + Race.nK w
  | 0 => by
    show 0 + (0 + Race.nK p) + (0 + (0 + (0 + Race.nK q) + (0 + (0 + (0 + Race.nK e) + (0 + Race.nK w))))) = _; omega
  | a + 1 => by
    show 0 + (0 + 0) + (0 + Race.nK (lsL w (List.replicate a (Cj 2) ++ [p, q, e]))) = _
    rw [nK_half p q e w a]; omega
/-- **Exactly one `K`** in each start of the three families below. -/
theorem half_oneK (a : Nat) : Race.nK (Half lp K S lp a) = 1 ∧ Race.nK (Half K lp S lp a) = 1 ∧ Race.nK (Half lp lp S K a) = 1 := by
  have h : ∀ p q e w, Race.nK (Half p q e w a) = Race.nK p + Race.nK q + Race.nK e + Race.nK w := fun p q e w => by
    show 0 + (0 + (0 + Race.nK (lsL w (List.replicate a (Cj 2) ++ [p, q, e]))) + 0) = _; rw [nK_half]; omega
  exact ⟨h _ _ _ _, h _ _ _ _, h _ _ _ _⟩

/-- **Stops iff `a` is even and at least `2`**, `K` inert. -/
theorem even_stops (a : Nat) : Race.Stops (Half lp K S lp a) ↔ 2 ≤ a ∧ a % 2 = 0 := by
  refine (verdict ?_).2
  rcases Nat.lt_or_ge 1 a with h | h
  · rw [if_neg (Nat.not_le.mpr h)]
    rcases Nat.mod_two_eq_zero_or_one a with h' | h'
    · rw [if_pos h', if_pos ⟨h, h'⟩]
    · rw [if_neg (by omega), if_neg fun e => by have := e.2; omega]
  · rw [if_pos h, if_neg fun e => by have := e.1; omega]
/-- **Stops iff `a` is odd and at least `3`.** -/
theorem odd_stops (a : Nat) : Race.Stops (Half K lp S lp a) ↔ 2 ≤ a ∧ a % 2 = 1 := by
  refine (verdict ?_).2
  rcases Nat.lt_or_ge 1 a with h | h
  · rw [if_neg (Nat.not_le.mpr h)]
    rcases Nat.mod_two_eq_zero_or_one a with h' | h'
    · rw [if_pos h', if_neg fun e => by have := e.2; omega]
    · rw [if_neg (by omega), if_pos ⟨h, h'⟩]
  · rw [if_pos h, if_neg fun e => by have := e.1; omega]
/-- **Stops iff `a ≤ 1`.** -/
theorem one_stops (a : Nat) : Race.Stops (Half lp lp S K a) ↔ a ≤ 1 := by
  refine (verdict ?_).2
  rcases Nat.lt_or_ge 1 a with h | h
  · rw [if_neg (Nat.not_le.mpr h)]
    rcases Nat.mod_two_eq_zero_or_one a with h' | h'
    · rw [if_pos h', if_neg (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
  · rw [if_pos h, if_pos (by omega)]

/-- The even family is that of `Divide` with `k = 1`, shifted by one. -/
theorem even_is_divide (l : Nat) : Race.Stops (Half lp K S lp (l + 1)) ↔ Race.Stops (Divide.T 1 l) :=
  (even_stops (l + 1)).trans (.trans ⟨fun h => Nat.dvd_of_mod_eq_zero h.2, fun h => ⟨Nat.le_of_dvd (Nat.succ_pos l) h, Nat.mod_eq_zero_of_dvd h⟩⟩ (Divide.divides_stops 1 l).symm)
/-- The odd family is that of `EvenOdd`, shifted by two. -/
theorem odd_is_evenodd (n : Nat) : Race.Stops (Half K lp S lp (n + 2)) ↔ Race.Stops (EvenOdd.Fam n) :=
  (odd_stops (n + 2)).trans (.trans ⟨fun h => by have := h.2; omega, fun h => ⟨by omega, by omega⟩⟩ (EvenOdd.parity_stops n).symm)

/-! ## The calls of the program -/

/-- The start with the label for the program, in front and in the letters, and `I` for the codes of the last `j + 1` letters and for the bottom. -/
def lab (j a : Nat) : Term := K ⬝ inp K (List.replicate (j + 1) I) I a

/-- **The call number `k`** (from `0`). -/
theorem called_at {j a : Nat} (hj : 1 ≤ j) : ∀ k, k = 0 ∨ j * k + 2 ≤ a → ∃ O r, Nm (inp K (List.replicate (j + 1) I) I a) (j * k) ((13 * j + 13) * k) O ∧
    Run (Cj j) k (Et j k) (lab j a) (on (K ⬝ O) r)
  | 0, _ => ⟨_, [], by rw [Nat.mul_zero, Nat.mul_zero]; exact .zero _, by rw [show Et j 0 = 0 by unfold Et; simp]; exact .hd (.refl _)⟩
  | k + 1, hk => by
    have hk : j * (k + 1) + 2 ≤ a := hk.resolve_left (Nat.succ_ne_zero k)
    have e1 : j * (k + 1) = j * k + j := Nat.mul_succ j k
    have hk' : j * k + 2 ≤ a := by omega
    obtain ⟨O, r, hO, h⟩ := called_at hj k (.inr hk')
    obtain ⟨O', r', hO', e⟩ := again K I _ hj List.length_replicate hk hO r
    have h1 := h.next (ReturnBase.hdK_eq r (K ⬝ O))
    rw [unl_on] at h1
    rw [Et_succ]
    exact ⟨O', r', hO', h1.snoc e⟩

/-- The whole run for `a = j k + i`, `2 ≤ i ≤ j + 1`: `k + 1` calls, then an exit. -/
theorem all_calls {j i : Nat} (hj : 1 ≤ j) (h2 : 2 ≤ i) (hi : i ≤ j + 1) (k : Nat) : ∃ r, Run (Cj j) (k + 1) (Et j (k + 1)) (lab j (j * k + i)) (on I r) := by
  obtain ⟨O, r, hO, h⟩ := called_at (j := j) (a := j * k + i) hj k (.inr (by omega))
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
  have hl : List.replicate (j + 1) I = List.replicate (j + 1 - (n + 2)) I ++ I :: I :: List.replicate n I := by
    show _ = List.replicate (j + 1 - (n + 2)) I ++ List.replicate (n + 2) I
    rw [List.replicate_append_replicate, show j + 1 - (n + 2) + (n + 2) = j + 1 by omega]
  have hq : ∀ m, m = n → Nm (inp K (List.replicate (j + 1 - (n + 2)) I ++ I :: I :: List.replicate n I) I (j * k + (m + 2))) (j * k) ((13 * j + 13) * k) O := by
    rintro _ rfl; rw [← hl]; exact hO
  obtain ⟨O', r', _, e⟩ := out K I I I (List.replicate (j + 1 - (n + 2)) I) (List.replicate n I) hj (by rw [← hl, List.length_replicate]) (hq _ List.length_replicate) r
  have h1 := h.next (ReturnBase.hdK_eq r (K ⬝ O))
  rw [unl_on] at h1
  rw [Et_succ]
  exact ⟨O' :: r', h1.snoc e⟩

/-- **Exactly `k + 1` calls**, and no step after the exit. -/
theorem calls_only {j i k q n : Nat} (hj : 1 ≤ j) (h2 : 2 ≤ i) (hi : i ≤ j + 1) {v : Term} (h : Run (Cj j) q n (lab j (j * k + i)) v) : q ≤ k + 1 ∧ n ≤ Et j (k + 1) :=
  let ⟨r, e⟩ := all_calls hj h2 hi k
  e.stuck (ReturnBase.hdS_eq r I) (ReturnBase.hdK_eq r I) h
/-- **One call in each round**: the call number `m` (from `0`) is at step `Et j m`. -/
theorem call_times {j i k m q n : Nat} (hj : 1 ≤ j) (h2 : 2 ≤ i) (hm : m ≤ k) {v : Term} (h : Run (Cj j) q n (lab j (j * k + i)) v) :
    (q ≤ m → n ≤ Et j m) ∧ (m < q → Et j m ≤ n) := by
  have := Nat.mul_le_mul_left j hm
  obtain ⟨O, r, _, e⟩ := called_at (j := j) (a := j * k + i) hj m (.inr (by omega))
  exact ⟨fun hq => h.le (e.next (ReturnBase.hdK_eq r (K ⬝ O))) (by omega), fun hq => e.le h hq⟩

/-- `j = 2`: for `a = 2 k` and `a = 2 k + 1`, `k ≥ 1`, the program is called exactly `k` times, at the steps `113 m + 55 m (m - 1) / 2`, `m < k`. -/
theorem half_calls {a : Nat} (ha : 2 ≤ a) : (∃ r, Run (Cj 2) (a / 2) (Et 2 (a / 2)) (lab 2 a) (on I r)) ∧
    ∀ {q n : Nat} {v : Term}, Run (Cj 2) q n (lab 2 a) v → q ≤ a / 2 ∧ ∀ m, m < a / 2 → (q ≤ m → n ≤ Et 2 m) ∧ (m < q → Et 2 m ≤ n) := by
  obtain ⟨k, i, h2, hi, rfl⟩ : ∃ k i, 2 ≤ i ∧ i ≤ 2 + 1 ∧ a = 2 * k + i := ⟨a / 2 - 1, a % 2 + 2, by omega, by omega, by omega⟩
  rw [show (2 * k + i) / 2 = k + 1 by omega]
  exact ⟨all_calls (by omega) h2 hi k, fun h => ⟨(calls_only (by omega) h2 hi h).1, fun m hm => call_times (by omega) h2 (by omega) h⟩⟩

theorem er_lsL (u : Term) : ∀ cs : List Term, er C u (lsL I cs) = lsL u (cs.map (er C u))
  | [] => rfl
  | c :: cs => by show J (er C u c) ⬝ (S ⬝ er C u (lsL I cs)) = _; rw [er_lsL u cs]; rfl
theorem er_lab (u : Term) (j a : Nat) : er (Cj j) u (lab j a) = Cj j ⬝ inp (Cj j) (List.replicate (j + 1) u) u a := by
  show Cj j ⬝ (S ⬝ (S ⬝ er (Cj j) u (lsL I _)) ⬝ tau) = _
  rw [er_lsL, List.map_append, List.map_replicate, List.map_replicate]; rfl

/-- From the number `k`, `n` more copies, then the code `x`. -/
theorem seg (w : Term) (cs : List Term) {j : Nat} (hj : 1 ≤ j) (x : Term) : ∀ (n k : Nat) (O : Term) (r : List Term), Nm (bsL w cs) (j * k) ((13 * j + 13) * k) O → (∀ i, k ≤ i → i < k + n → cs[j * i + j + 1]? = some (Cj j)) →
    cs[j * (k + n) + j + 1]? = some x → j * (k + n) + j + 3 ≤ cs.length → ∃ s O' r', s + Et j k = Et j (k + n + 1) ∧ Nm (bsL w cs) (j * (k + n + 1)) ((13 * j + 13) * (k + n + 1)) O' ∧ Hd s (on (Cj j ⬝ O) r) (on (x ⬝ O') r')
  | 0, k, O, r, hO, _, hx, hl => by
    obtain ⟨O', r', h1, h2⟩ := serve w cs hj hO hx hl r
    exact ⟨_, O', r', by rw [Nat.add_zero, Et_succ]; omega, h1, h2⟩
  | n + 1, k, O, r, hO, hC, hx, hl => by
    have m1 : j * (k + (n + 1)) = j * k + j * n + j := by rw [Nat.mul_add, Nat.mul_succ]; omega
    obtain ⟨O₁, r₁, h1, e1⟩ := serve w cs hj hO (hC k (Nat.le_refl _) (by omega)) (by omega) r
    have ek : k + 1 + n = k + (n + 1) := by omega
    obtain ⟨s, O', r', hs, h2, e2⟩ := seg w cs hj x n (k + 1) O₁ r₁ h1 (fun i h h' => hC i (by omega) (by omega)) (by rw [ek]; exact hx) (by rw [ek]; exact hl)
    rw [ek] at hs h2
    exact ⟨_, O', r', by rw [← hs, Et_succ]; omega, h2, e1.trans e2⟩
/-- **One copy, one call**: the label `K` in the letter of round `k` only, the program in the letters of the other rounds before `k + n + 1`, `I` at that place: the whole run up to that exit has exactly one call, at step `Et j (k + 1)`.  `w` and the codes at the other places are arbitrary. -/
theorem one_call {j : Nat} (hj : 1 ≤ j) (w : Term) (cs : List Term) (k n : Nat) (hC : ∀ i, i < k + n + 1 → i ≠ k → cs[j * i + j + 1]? = some (Cj j)) (hK : cs[j * k + j + 1]? = some K)
    (hI : cs[j * (k + n + 1) + j + 1]? = some I) (hl : j * (k + n + 1) + j + 3 ≤ cs.length) :
    (∃ O r, Hd (Et j (k + 1)) (Cj j ⬝ bsL w cs) (on (K ⬝ O) r)) ∧ (∃ O r, Run (Cj j) 1 (Et j (k + n + 2)) (Cj j ⬝ bsL w cs) (on (I ⬝ O) r)) ∧
    ∀ {q m : Nat} {v : Term}, Run (Cj j) q m (Cj j ⬝ bsL w cs) v → q ≤ 1 := by
  have m1 : j * (k + n + 1) = j * k + j * n + j := by rw [Nat.mul_succ, Nat.mul_add]
  obtain ⟨O, r, hO, e1⟩ := called_letter w cs hj [] k K (fun i hi => hC i (by omega) (by omega)) hK (by omega)
  have ek : k + 1 + n = k + n + 1 := by omega
  obtain ⟨s, O', r', hs, _, e2⟩ := seg w cs hj I n (k + 1) O r hO (fun i h h' => hC i (by omega) (by omega)) (by rw [ek]; exact hI) (by rw [ek]; exact hl)
  have h1 := (Run.hd (C := Cj j) e1).next (ReturnBase.hdK_eq r (K ⬝ O))
  rw [unl_on] at h1
  have h2 := h1.snoc e2
  rw [Nat.add_comm _ s, hs, ek] at h2
  exact ⟨⟨O, r, e1⟩, ⟨O', r', h2⟩, fun h => (h2.stuck (ReturnBase.hdS_eq r' (I ⬝ O')) (ReturnBase.hdK_eq r' (I ⬝ O')) h).1⟩

/-! ## What the number at the exit tells

As a term it determines the input; a visitor of the written kind learns no more than which letters of the input are left. -/

/-- The bottom `t` of a written visitor comes to the head on `S (rest of the racer) G`. -/
theorem blind (u t c : Term) (ds cs : List Term) {s m : Nat} (h1 : 1 ≤ m) (hd : ds.length = m + 1) {O : Term} (h : Nm (bsL u (ds ++ c :: cs)) m s O) (ν e : Term) (r : List Term) :
    ∃ G x r', Hd (s + 8 * m + 17) (on (O ⬝ (S ⬝ (J ν ⬝ t))) (e :: r)) (on (t ⬝ (S ⬝ lsL u (c :: cs) ⬝ G) ⬝ x) r') := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨A, r₁, hA, e1⟩ := h ν t e r
  obtain ⟨G, r₂, e2⟩ := base_len u t (c :: cs) ds n (by omega) hA r₁
  have e3 := (l_rule c (lsL u cs) (t ⬝ (S ⬝ lsL u (c :: cs) ⬝ G))).apps r₂
  exact ⟨G, _, _ :: r₂, ((e1.trans e2).trans e3).cast (by omega)⟩

/-- The first argument of the head. -/
def sp : Term → Option Term
  | .app (.app f y) _ => sp (.app f y)
  | .app _ a => some a
  | _ => Option.none
theorem sp_on : ∀ (r : List Term) (f y a : Term), sp (f ⬝ y) = some a → sp (on (f ⬝ y) r) = some a
  | [], _, _, _, h => h
  | z :: r, f, y, a, h => sp_on r (f ⬝ y) z a h

/-- **Exit numbers determine `k`**, across all inputs and codes, and then also what is left of the racer. -/
theorem exit_inj {u u' c c' : Term} {ds cs ds' cs' : List Term} {k k' : Nat} (h1 : 1 ≤ k) (h1' : 1 ≤ k') (hd : ds.length = 2 * k + 1) (hd' : ds'.length = 2 * k' + 1) {O : Term}
    (h : Nm (bsL u (ds ++ c :: cs)) (2 * k) (39 * k) O) (h' : Nm (bsL u' (ds' ++ c' :: cs')) (2 * k') (39 * k') O) : k = k' ∧ lsL u (c :: cs) = lsL u' (c' :: cs') := by
  obtain ⟨G, x, r, e⟩ := blind u K c ds cs (by omega) hd h S S []
  obtain ⟨G', x', r', e'⟩ := blind u' K c' ds' cs' (by omega) hd' h' S S []
  have i1 := hd_le e e' (ReturnBase.hdS_eq r' _)
  have i2 := hd_le e' e (ReturnBase.hdS_eq r _)
  obtain rfl : k = k' := by omega
  refine ⟨rfl, ?_⟩
  have hh := hd_same e e'
  have s1 := sp_on (x :: r) K (S ⬝ lsL u (c :: cs) ⬝ G) _ rfl
  have s2 := sp_on (x' :: r') K (S ⬝ lsL u' (c' :: cs') ⬝ G') _ rfl
  have s3 := s1.symm.trans ((congrArg sp hh).trans s2)
  injection s3 with s3
  injection s3 with s3 _
  injection s3

/-- For `Half` with fixed `p q e w`: the number at the exit determines `a`. -/
theorem half_inj {p q e w O : Term} {k k' i i' : Nat} (hi : i ≤ 1) (hi' : i' ≤ 1) (h1 : 1 ≤ k) (h1' : 1 ≤ k') (h : Nm (inp (Cj 2) [p, q, e] w (2 * k + i)) (2 * k) (39 * k) O)
    (h' : Nm (inp (Cj 2) [p, q, e] w (2 * k' + i')) (2 * k') (39 * k') O) : 2 * k + i = 2 * k' + i' := by
  have sh : ∀ {k i : Nat}, i ≤ 1 → ∃ ds c cs, List.replicate (2 * k + i) (Cj 2) ++ [p, q, e] = ds ++ c :: cs ∧ ds.length = 2 * k + 1 ∧ TransferLoop.sz (lsL w (c :: cs)) =
      TransferLoop.sz (lsL w [q, e]) + i * (TransferLoop.sz p + 4) := by
    intro k i hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact ⟨List.replicate (2 * k) (Cj 2) ++ [p], q, [e], by simp, by simp, by omega⟩
    · refine ⟨List.replicate (2 * k + 1) (Cj 2), p, [q, e], rfl, by simp, ?_⟩
      show 1 + (2 + TransferLoop.sz p) + (1 + TransferLoop.sz (lsL w [q, e])) = _
      omega
  obtain ⟨ds, c, cs, e1, l1, s1⟩ := sh (k := k) hi
  obtain ⟨ds', c', cs', e2, l2, s2⟩ := sh (k := k') hi'
  unfold inp at h h'
  rw [e1] at h; rw [e2] at h'
  obtain ⟨rfl, hl⟩ := exit_inj h1 h1' l1 l2 h h'
  rw [hl, s2] at s1
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rcases (by omega : i' = 0 ∨ i' = 1) with rfl | rfl <;> omega

/-- **Inside the wrapper there is no choice of the visitor**: the number with its last two letters writes all its letters on EVERY term `A`, not only on written visitors. -/
theorem forced {b O : Term} {s m : Nat} (h : Nm b m s O) (A : Term) (r : List Term) : ∃ B r', Rac A (m + 2) B ∧ Hd (s + 26) (on (word wl O 2 ⬝ A) r) (on (b ⬝ B) r') := by
  obtain ⟨x, r₁, e1⟩ := write1' (wl O) A r
  obtain ⟨y, r₂, e2⟩ := write1' O (S ⬝ (J (wl O) ⬝ A)) (x :: r₁)
  obtain ⟨B, r', hB, e3⟩ := h O (S ⬝ (J (wl O) ⬝ A)) y r₂
  exact ⟨B, r', Rac.up hB, ((e1.trans e2).trans e3).cast (by omega)⟩

end Halve
