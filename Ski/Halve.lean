import Ski.SelfStop
open Term HnfS

/-!
# Halving by search: a loop that divides its input by `j`, with an exit for each remainder and one for the input `1` (UNIV-P4-FEEDBACK §133)

Notes: `notes/UNIV-P4-FEEDBACK.md` §132, §133; `notes/checks/univ/fb163_halve.py`.

**Setting.**  Plain head reduction; `Hd n t t'`: `n` head steps from `t` to `t'`; `on t r` is `t` applied to the list `r`.  From `OwnRacer` and `SelfStop`: the letter `wl N`, which writes a race letter; written words `Rac M n A`; the bottom `bot y` of the race.
`lc u cs` is a word of race letters on `u` with the codes `cs`, any terms, the first outermost; `bc cs u` is the base that races it (`bc_same`: with one code this is `bs`).  `NumS b s m O`: on a written visitor with one entry below, `O` writes `m` letters and
comes to `b`, in `s` steps (`num_iff`: `SelfStop.Num` is the case `s = 26 m`).

* **The programs** `Cj j`, pure S with `16 j + 22` leaves: `Cj (j + 1) O` goes to `Cj j (wl O) ⋯` in `6` steps (`Cj_succ`), and `Cj 1 = Cp`.  So `Cj j` puts `j` letters on its number and then starts the race as `SelfStop` does.
* **`round`**, for any codes: the program on a number `m`, whose base has `m + j + 1` letters `ds`, then a letter with the code `c`, then at least one more: `c` comes to the head on the next number, which writes `j` letters more.  **The exits are codes**: a program that
  stands as the code of a letter gets the number itself as its first argument, while the bottom `u` gets it only inside other terms.
* **`divide`**: the input is `inp (Cj j) xs w a`: `a` letters with the program as code, then `j + 1` letters with the codes `xs`, on `w`.  For `a = j k + i`, `2 ≤ i ≤ j + 1`, the code at place `i` from the bottom of `xs` comes to the head after `k + 1` rounds, at step
  `Et j (k + 1)`, on a number that writes `j (k + 1)` letters; `Et j k = (59 + 27 j) k + (21 j + 13) k (k - 1) / 2`.  So the exit tells `a` modulo `j`.
* **HALVE** (`j = 2`, `Half p q e w a`, for all `p`, `q`, `e`, `w`), `58 a + 72` leaves besides them (`half_size`, `half_pure`):
  `half_even`: `a = 2 k`, `k ≥ 1`: **`q`** at step `113 k + 55 k (k - 1) / 2`;  `half_odd`: `a = 2 k + 1`, `k ≥ 1`: **`p`** at the same step, both on a number that writes `2 k` letters;
  `half_one`: `a = 1`: **`w`** at step `110`;  `half_zero`: `a = 0`: `w` at step `89`.
* **Verdicts** over S and one `K` per start, `K` inert: the run stops iff `a ≥ 2` is even (`even_stops`), iff `a ≥ 3` is odd (`odd_stops`), iff `a ≤ 1` (`one_stops`).
* **The calls.**  `called_letter`: round `k` (from `0`) calls **the code of the letter number `j k + j + 2` of the input**, counted from `1` at the outside.  The other codes may be anything, apart from those called in the rounds before.  So every round runs another written
  copy of the program, no copy is called twice, and for `j = 2` (`half_letter`) the copies in the first three letters and in every second letter after them are never called.  `all_calls`, `calls_only`, `call_times`, `half_calls`: in a labelled run, with the label `K` for the program
  and `I` for the last codes and the bottom, there are exactly `k + 1` calls, one at each step `Et j m`, `m ≤ k` (for `j = 2`: `a / 2` calls).  The label does not tell the copies apart; `called_letter` does.  `Run.er`: without the label this is the head run, step for step,
  with one term `u` for all exits.
* **A written word against a written word** (`words_le`, `words_gt`): the base `S tau A`, a closed prefix on a written word `A` with `a` letters on `s`, run on a written word with `b` letters on `t`, any codes: `t` at step `8 b + 5` if `1 ≤ b ≤ a`, `s` at step `8 a + 9` if
  `1 ≤ a < b`.

**What is new.**  Not the sets: parity is `Divide.divides_stops` with `k = 1`, and `EvenOdd.parity_stops`; `a ≤ 1` is a threshold.  In `Divide` a given number is used up letter by letter by a front that is kept; in `EvenOdd` the number is a tower whose letters change sides.  Here the run counts
up by itself until twice the count meets the input, so it ends with a count of about `a / 2` in hand, given to a program that depends on the parity, and `a = 1` has an exit of its own.  Against `SelfStop`: any codes, `j` letters in each round, exits that get the number.

**What this is not.**  The half is a count of rounds: the number at the exit has `k` groups of `j` letters and **writes `j k` letters, not `k`**.  No program here uses it, and nothing turns it into an input word again.  The input is given, with a copy of the program in each of its `a` letters, so
the start pays for the rounds in advance; every `a` reaches an exit.  This is one turn: after the exit nothing comes back.  The numbers act as described only on written visitors with an entry below; they are not literal words.  `a = 0` and `a = 1` end at the same `w`.
Steps say when a term stands at the head, not that it does so for the first time, unless it is an atom.  Nothing is said about the Collatz map or about universality.
-/

namespace Halve
open S10 ParityStack SteeredLoop RaceRound OpenLetter OwnRacer
open SelfStop (bot TT Dp Cp start_y later' Rac.up write1' hd_same hd_le hdK_S unl_on)
open ParityReader (hdS hdK)
open HeadTypes (Hits)

/-! ## Race words with any codes -/

/-- Race letters with the codes `cs`, the first outermost, on `u`. -/
def lc (u : Term) : List Term → Term
  | [] => u
  | c :: cs => l c (lc u cs)
/-- The base with such a word. -/
def bc (cs : List Term) (u : Term) : Term := S ⬝ (S ⬝ lc u cs) ⬝ tau

theorem lc_same (c u : Term) : ∀ a, lc u (List.replicate a c) = ls c u a
  | 0 => rfl
  | a + 1 => congrArg (l c) (lc_same c u a)
theorem bc_same (c u : Term) (a : Nat) : bc (List.replicate a c) u = bs c u a := by unfold bc bs; rw [lc_same]

/-- The race of the letters `ds` against as many written letters; the bottom `t` gets what is left. -/
theorem laterL (u t : Term) (cs : List Term) : ∀ (n : Nat) (ds : List Term), ds.length = n + 1 → ∀ {M : Term}, Rac t (n + 1) M → ∀ (X : Term) (r : List Term), ∃ G r',
    Hd (8 * (n + 1)) (on (lc u (ds ++ cs) ⬝ (M ⬝ X)) r) (on (lc u cs ⬝ (t ⬝ (S ⬝ lc u cs ⬝ G))) r')
  | 0, [d], _, _, .succ ν .zero, X, r => later' d (lc u cs) ν t X r
  | n + 1, d :: ds, hd, _, .succ ν hM, X, r =>
    let ⟨G₁, r₁, h1⟩ := later' d (lc u (ds ++ cs)) ν _ X r
    let ⟨G₂, r', h2⟩ := laterL u t cs n ds (Nat.succ.inj hd) hM _ r₁
    ⟨G₂, r', (h1.trans h2).cast (by omega)⟩

/-- The base on a written word with `n + 2` letters on `t`; the letters `cs` of the racer are left. -/
theorem baseL (u t : Term) (cs : List Term) (n : Nat) (ds : List Term) (hd : ds.length = n + 2) {A : Term} (hA : Rac t (n + 2) A) (r : List Term) : ∃ G r',
    Hd (8 * (n + 2) + 6) (on (bc (ds ++ cs) u ⬝ A) r) (on (lc u cs ⬝ (t ⬝ (S ⬝ lc u cs ⬝ G))) r') := by
  match ds, hd with
  | d :: ds, hd =>
    cases hA with
    | @succ _ M ν hM =>
      have h1 : Hd 2 (bc (d :: ds ++ cs) u ⬝ (S ⬝ (J ν ⬝ M))) (l d (lc u (ds ++ cs)) ⬝ (tau ⬝ (S ⬝ (J ν ⬝ M))) ⬝ (S ⬝ (J ν ⬝ M) ⬝ (tau ⬝ (S ⬝ (J ν ⬝ M))))) := .of_runH rfl
      obtain ⟨X₁, r₁, h2⟩ := OwnRacer.first d (lc u (ds ++ cs)) ν M ((S ⬝ (J ν ⬝ M) ⬝ (tau ⬝ (S ⬝ (J ν ⬝ M)))) :: r)
      obtain ⟨G, r', h3⟩ := laterL u t cs n ds (Nat.succ.inj hd) hM X₁ r₁
      exact ⟨G, r', (((h1.apps r).trans h2).trans h3).cast (by omega)⟩

/-- **The way back with two codes**: the code `c` of the outer letter gets the number; `d` plays no part. -/
theorem ret (c d N y G : Term) (r : List Term) : ∃ r',
    Hd 24 (on (l c (l d N) ⬝ (bot y ⬝ (S ⬝ l c (l d N) ⬝ G))) r) (on (c ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ y) ⬝ (S ⬝ l c (l d N) ⬝ G)))) r') := by
  have h : ∃ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12, Hd 24 (l c (l d N) ⬝ (bot y ⬝ (S ⬝ l c (l d N) ⬝ G)))
    (c ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ y) ⬝ (S ⬝ l c (l d N) ⬝ G))) ⬝ x1 ⬝ x2 ⬝ x3 ⬝ x4 ⬝ x5 ⬝ x6 ⬝ x7 ⬝ x8 ⬝ x9 ⬝ x10 ⬝ x11 ⬝ x12) := ⟨_, _, _, _, _, _, _, _, _, _, _, _, .of_runH rfl⟩
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, h⟩ := h
  exact ⟨x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: r, h.apps r⟩

/-! ## Numbers with a free step count -/

/-- `O` is a number that writes `m` letters on a written visitor with one entry below and calls `b`, in `s` steps. -/
def NumS (b : Term) (s m : Nat) (O : Term) : Prop := ∀ (ν M e : Term) (r : List Term), ∃ A r', Rac M (m + 1) A ∧
  Hd s (on (O ⬝ (S ⬝ (J ν ⬝ M))) (e :: r)) (on (b ⬝ A) r')

theorem num_iff {b O : Term} {m : Nat} : SelfStop.Num b m O ↔ NumS b (26 * m) m O := Iff.rfl
theorem NumS.zero (b : Term) : NumS b 0 0 b := fun ν _ e r => ⟨_, e :: r, .succ ν .zero, .refl _⟩
/-- One letter. -/
theorem NumS.letter {b : Term} {s m : Nat} {O : Term} (h : NumS b s m O) : NumS b (s + 13) (m + 1) (wl O) := fun ν M e r =>
  let ⟨e₂, r₂, h2⟩ := write1' O (S ⬝ (J ν ⬝ M)) (e :: r)
  let ⟨A, r', hA, h3⟩ := h O (S ⬝ (J ν ⬝ M)) e₂ r₂
  ⟨A, r', Rac.up hA, (h2.trans h3).cast (by omega)⟩
theorem NumS.word {b : Term} {s m : Nat} {O : Term} (h : NumS b s m O) : ∀ j, NumS b (s + 13 * j) (m + j) (word wl O j)
  | 0 => h
  | j + 1 => NumS.letter (NumS.word h j)
/-- What the bottom of the race hands on: `y` in a wrapper. -/
def wrap (y P : Term) : Term := S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ y) ⬝ P)
theorem NumS.wrap {b : Term} {s m : Nat} {y : Term} (h : NumS b s m y) (P : Term) : NumS b (s + 13) m (wrap y P) := fun ν M e r => by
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
theorem to_end (u : Term) (cs ds : List Term) {j m s : Nat} (hj : 1 ≤ j) (hd : ds.length = m + j + 1) {O : Term} (h : NumS (bc (ds ++ cs) u) s m O) (r : List Term) : ∃ G r',
    Hd (s + 8 * m + 27 * j + 35) (on (Cj j ⬝ O) r) (on (lc u cs ⬝ (bot (word wl O j) ⬝ (S ⬝ lc u cs ⬝ G))) r') := by
  obtain ⟨e, r₁, h1⟩ := start j O r
  obtain ⟨A, r₂, hA, h2⟩ := h.word j (word wl O j) (bot (word wl O j)) e r₁
  obtain ⟨n, hn⟩ : ∃ n, m + j = n + 1 := ⟨m + j - 1, by omega⟩
  rw [hn] at hA
  obtain ⟨G, r', h3⟩ := baseL u (bot (word wl O j)) cs n ds (by omega) hA r₂
  exact ⟨G, r', ((h1.trans h2).trans h3).cast (by omega)⟩

/-- **A round, any codes**: if at least two letters are left, the code of the outer one gets the next number, with `j` letters more. -/
theorem round (u c d : Term) (es ds : List Term) {j m s : Nat} (hj : 1 ≤ j) (hd : ds.length = m + j + 1) {O : Term} (h : NumS (bc (ds ++ c :: d :: es) u) s m O) (r : List Term) :
    ∃ O' r', NumS (bc (ds ++ c :: d :: es) u) (s + 13 * j + 13) (m + j) O' ∧ Hd (s + 8 * m + 27 * j + 59) (on (Cj j ⬝ O) r) (on (c ⬝ O') r') := by
  obtain ⟨G, r₁, h1⟩ := to_end u (c :: d :: es) ds hj hd h r
  obtain ⟨r', h2⟩ := ret c d (lc u es) (word wl O j) G r₁
  exact ⟨wrap (word wl O j) _, r', (h.word j).wrap _, (h1.trans h2).cast (by omega)⟩

/-! ## The loop -/

/-- The steps before round `k`. -/
def Et (j k : Nat) : Nat := (59 + 27 * j) * k + (21 * j + 13) * (k * (k - 1) / 2)
theorem Et_succ (j k : Nat) : Et j (k + 1) = Et j k + ((59 + 27 * j) + (21 * j + 13) * k) := by
  unfold Et; rw [tri, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
theorem Et_two (k : Nat) : Et 2 k = 113 * k + 55 * (k * (k - 1) / 2) := rfl

/-- The input `a`: `a` letters with the code `c`, then the letters with the codes `xs`, on `w`. -/
def inp (c : Term) (xs : List Term) (w : Term) (a : Nat) : Term := bc (List.replicate a c ++ xs) w

/-- The step count of a round, in terms of the number of rounds before it. -/
theorem cost (j k : Nat) : (13 * j + 13) * k + 8 * (j * k) + 27 * j + 59 = (59 + 27 * j) + (21 * j + 13) * k := by
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]; omega
theorem cost' (j k : Nat) : (13 * j + 13) * (k + 1) = (13 * j + 13) * k + 13 * j + 13 := by rw [Nat.mul_add]; omega

theorem drops (c : Term) (a n : Nat) (xs : List Term) (h : n ≤ a) : List.replicate a c ++ xs = List.replicate n c ++ (List.replicate (a - n) c ++ xs) := by
  rw [← List.append_assoc, List.replicate_append_replicate, show n + (a - n) = a by omega]

/-- **The rounds that return** to the code `c`: `xs` has `j + 1` letters, and at least `j + 2` are left. -/
theorem again (c w : Term) (xs : List Term) {j k a : Nat} (hj : 1 ≤ j) (hx : xs.length = j + 1) (ha : j * (k + 1) + 2 ≤ a) {O : Term}
    (h : NumS (inp c xs w a) ((13 * j + 13) * k) (j * k) O) (r : List Term) : ∃ O' r', NumS (inp c xs w a) ((13 * j + 13) * (k + 1)) (j * (k + 1)) O' ∧
    Hd (59 + 27 * j + (21 * j + 13) * k) (on (Cj j ⬝ O) r) (on (c ⬝ O') r') := by
  have e1 : j * (k + 1) = j * k + j := Nat.mul_succ j k
  obtain ⟨b, hb⟩ : ∃ b, a - (j * k + j + 1) = b + 1 := ⟨a - (j * k + j + 2), by omega⟩
  obtain ⟨d, es, hde⟩ : ∃ d es, List.replicate b c ++ xs = d :: es := by
    cases b with
    | zero => match xs, hx with | d :: es, _ => exact ⟨d, es, rfl⟩
    | succ b => exact ⟨c, _, rfl⟩
  have hs : inp c xs w a = bc (List.replicate (j * k + j + 1) c ++ c :: d :: es) w := by
    unfold inp; rw [drops c a (j * k + j + 1) xs (by omega), hb, ← hde]; rfl
  rw [hs] at h ⊢
  obtain ⟨O', r', h1, h2⟩ := round w c d es (List.replicate (j * k + j + 1) c) hj List.length_replicate h r
  rw [cost', e1]
  exact ⟨O', r', h1, h2.cast (cost j k)⟩

/-- **The loop**, general `j`: after `k` rounds the code `c = Cj j` is on a number that writes `j k` letters. -/
theorem loop (w : Term) (xs : List Term) {j a : Nat} (hj : 1 ≤ j) (hx : xs.length = j + 1) (r : List Term) : ∀ k, k = 0 ∨ j * k + 2 ≤ a → ∃ O r',
    NumS (inp (Cj j) xs w a) ((13 * j + 13) * k) (j * k) O ∧ Hd (Et j k) (on (Cj j ⬝ inp (Cj j) xs w a) r) (on (Cj j ⬝ O) r')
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
    (h : NumS (inp c (zs ++ x :: d :: es) w (j * k + (es.length + 2))) ((13 * j + 13) * k) (j * k) O) (r : List Term) : ∃ O' r',
    NumS (inp c (zs ++ x :: d :: es) w (j * k + (es.length + 2))) ((13 * j + 13) * (k + 1)) (j * (k + 1)) O' ∧
    Hd (59 + 27 * j + (21 * j + 13) * k) (on (Cj j ⬝ O) r) (on (x ⬝ O') r') := by
  have hs : inp c (zs ++ x :: d :: es) w (j * k + (es.length + 2)) = bc ((List.replicate (j * k + (es.length + 2)) c ++ zs) ++ x :: d :: es) w := by unfold inp; rw [List.append_assoc]
  rw [hs] at h ⊢
  simp only [List.length_append, List.length_cons] at hx
  obtain ⟨O', r', h1, h2⟩ := round w x d es (List.replicate (j * k + (es.length + 2)) c ++ zs) hj (by rw [List.length_append, List.length_replicate]; omega) h r
  rw [cost', Nat.mul_succ]
  exact ⟨O', r', h1, h2.cast (cost j k)⟩

/-- **DIVIDE BY `j`**: for `a = j k + i`, `2 ≤ i ≤ j + 1`, the code at place `i` from the bottom of `xs` comes to the head after `k + 1` rounds, on a number that writes `j (k + 1)` letters. -/
theorem divide (w x d : Term) (zs es : List Term) {j : Nat} (hj : 1 ≤ j) (hx : (zs ++ x :: d :: es).length = j + 1) (k : Nat) (r : List Term) : ∃ O' r',
    NumS (inp (Cj j) (zs ++ x :: d :: es) w (j * k + (es.length + 2))) ((13 * j + 13) * (k + 1)) (j * (k + 1)) O' ∧
    Hd (Et j (k + 1)) (on (Cj j ⬝ inp (Cj j) (zs ++ x :: d :: es) w (j * k + (es.length + 2))) r) (on (x ⬝ O') r') := by
  obtain ⟨O, r₁, hO, h1⟩ := loop w (zs ++ x :: d :: es) (a := j * k + (es.length + 2)) hj hx r k (.inr (by omega))
  obtain ⟨O', r', hO', h2⟩ := out (Cj j) w x d zs es hj hx hO r₁
  exact ⟨O', r', hO', (h1.trans h2).cast (Et_succ j k).symm⟩

/-- `a = 1`: one letter is left; the bottom `w` comes to the head, with the code `e` of the last letter on the next number as its first argument. -/
theorem one (w e : Term) (zs : List Term) {j : Nat} (hj : 1 ≤ j) (hx : zs.length = j) (c : Term) (r : List Term) : ∃ O' r', NumS (inp c (zs ++ [e]) w 1) (13 * j + 13) j O' ∧
    Hd (27 * j + 56) (on (Cj j ⬝ inp c (zs ++ [e]) w 1) r) (on (w ⬝ (e ⬝ O' ⬝ (S ⬝ w ⬝ O')) ⬝ (O' ⬝ (e ⬝ O' ⬝ (S ⬝ w ⬝ O')))) r') := by
  have hs : inp c (zs ++ [e]) w 1 = bc ((c :: zs) ++ [e]) w := rfl
  rw [hs]
  have h0 := NumS.zero (bc ((c :: zs) ++ [e]) w)
  obtain ⟨G, r₁, h1⟩ := to_end w [e] (c :: zs) hj (by rw [List.length_cons]; omega) h0 r
  obtain ⟨r', h2⟩ := SelfStop.leave e w (word wl (bc ((c :: zs) ++ [e]) w) j) G r₁
  have hn := (h0.word j).wrap (S ⬝ l e w ⬝ G)
  rw [Nat.zero_add, Nat.zero_add] at hn
  exact ⟨_, r', hn, (h1.trans h2).cast (by omega)⟩
/-- `a = 0`: no letter is left. -/
theorem none (w : Term) (xs : List Term) {j : Nat} (hj : 1 ≤ j) (hx : xs.length = j + 1) (c : Term) (r : List Term) : ∃ X r',
    Hd (27 * j + 35) (on (Cj j ⬝ inp c xs w 0) r) (on (w ⬝ X) r') := by
  have hs : inp c xs w 0 = bc (xs ++ []) w := by rw [List.append_nil]; rfl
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

/-- **The copy that is called in round `k`** (from `0`) is the code of the letter number `j k + j + 2` of the word, counted from `1` at the outside.  The word has any codes `cs`; only those at the places of the rounds before have to be the program.  So no copy is
called twice, and the codes at the other places may be anything. -/
theorem called_letter (w : Term) (cs : List Term) {j : Nat} (hj : 1 ≤ j) (r : List Term) : ∀ (k : Nat) (x : Term), (∀ i, i < k → cs[j * i + j + 1]? = some (Cj j)) → cs[j * k + j + 1]? = some x → j * k + j + 3 ≤ cs.length →
    ∃ O r', NumS (bc cs w) ((13 * j + 13) * (k + 1)) (j * (k + 1)) O ∧ Hd (Et j (k + 1)) (on (Cj j ⬝ bc cs w) r) (on (x ⬝ O) r') := by
  have step : ∀ (k : Nat) (x O : Term) (r : List Term), NumS (bc cs w) ((13 * j + 13) * k) (j * k) O → cs[j * k + j + 1]? = some x → j * k + j + 3 ≤ cs.length →
      ∃ O' r', NumS (bc cs w) ((13 * j + 13) * (k + 1)) (j * (k + 1)) O' ∧ Hd (59 + 27 * j + (21 * j + 13) * k) (on (Cj j ⬝ O) r) (on (x ⬝ O') r') := by
    intro k x O r hO hx hl
    obtain ⟨ds, d, es, rfl, hd⟩ := cut x cs _ hx (by omega)
    obtain ⟨O', r', h1, h2⟩ := round w x d es ds hj hd hO r
    rw [cost', Nat.mul_succ]
    exact ⟨O', r', h1, h2.cast (cost j k)⟩
  intro k
  induction k with
  | zero =>
    intro x _ hx hl
    obtain ⟨O, r', h1, h2⟩ := step 0 x _ r (by rw [Nat.mul_zero, Nat.mul_zero]; exact .zero _) hx hl
    exact ⟨O, r', h1, h2.cast (by rw [Et_succ]; unfold Et; simp)⟩
  | succ k ih =>
    intro x hC hx hl
    have e1 : j * (k + 1) = j * k + j := Nat.mul_succ j k
    obtain ⟨O, r₁, hO, h1⟩ := ih (Cj j) (fun i hi => hC i (by omega)) (hC k (by omega)) (by omega)
    obtain ⟨O', r', hO', h2⟩ := step (k + 1) x O r₁ hO hx hl
    exact ⟨O', r', hO', (h1.trans h2).cast (Et_succ j (k + 1)).symm⟩

/-- `j = 2`: round `k` (from `0`) calls the code of the letter number `2 k + 4`.  Every second letter is passed over: its code may be anything. -/
theorem half_letter (w x : Term) (cs : List Term) (k : Nat) (hC : ∀ i, i < k → cs[2 * i + 3]? = some (Cj 2)) (hx : cs[2 * k + 3]? = some x) (hl : 2 * k + 5 ≤ cs.length) (r : List Term) :
    ∃ O r', NumS (bc cs w) (39 * (k + 1)) (2 * (k + 1)) O ∧ Hd (113 * (k + 1) + 55 * ((k + 1) * k / 2)) (on (Cj 2 ⬝ bc cs w) r) (on (x ⬝ O) r') :=
  called_letter w cs (j := 2) (by omega) r k x hC hx hl

/-! ## HALVE, parity and the stop at one -/

/-- The start: the input `a` with the exits `p` (odd), `q` (even) and `w`. -/
def Half (p q e w : Term) (a : Nat) : Term := Cj 2 ⬝ inp (Cj 2) [p, q, e] w a

/-- **`a = 2 (k + 1)`**: `q` after `k + 1` rounds, on a number that writes `2 (k + 1)` letters. -/
theorem half_even (p q e w : Term) (k : Nat) (r : List Term) : ∃ O r', NumS (inp (Cj 2) [p, q, e] w (2 * (k + 1))) (39 * (k + 1)) (2 * (k + 1)) O ∧
    Hd (113 * (k + 1) + 55 * ((k + 1) * k / 2)) (on (Half p q e w (2 * (k + 1))) r) (on (q ⬝ O) r') := divide w q e [p] [] (j := 2) (by omega) rfl k r
/-- **`a = 2 (k + 1) + 1`**: `p`, at the same step. -/
theorem half_odd (p q e w : Term) (k : Nat) (r : List Term) : ∃ O r', NumS (inp (Cj 2) [p, q, e] w (2 * (k + 1) + 1)) (39 * (k + 1)) (2 * (k + 1)) O ∧
    Hd (113 * (k + 1) + 55 * ((k + 1) * k / 2)) (on (Half p q e w (2 * (k + 1) + 1)) r) (on (p ⬝ O) r') := divide w p q [] [e] (j := 2) (by omega) rfl k r
/-- **`a = 1`**: the stop `w`. -/
theorem half_one (p q e w : Term) (r : List Term) : ∃ O r', NumS (inp (Cj 2) [p, q, e] w 1) 39 2 O ∧
    Hd 110 (on (Half p q e w 1) r) (on (w ⬝ (e ⬝ O ⬝ (S ⬝ w ⬝ O)) ⬝ (O ⬝ (e ⬝ O ⬝ (S ⬝ w ⬝ O)))) r') := one w e [p, q] (j := 2) (by omega) rfl (Cj 2) r
/-- `a = 0`: `w` as well, at another step. -/
theorem half_zero (p q e w : Term) (r : List Term) : ∃ X r', Hd 89 (on (Half p q e w 0) r) (on (w ⬝ X) r') := none w [p, q, e] (j := 2) (by omega) rfl (Cj 2) r

/-! ### Size and pure S -/

theorem size_Cj : ∀ j, TransferLoop.sz (Cj j) = 16 * j + 22
  | 0 => rfl
  | j + 1 => by show 1 + (1 + (1 + (1 + (1 + (1 + TransferLoop.sz (Cj j)) + 7)) + 1)) + 2 = _; rw [size_Cj j]; omega
theorem size_lc (c : Term) (u : Term) (xs : List Term) : ∀ a, TransferLoop.sz (lc u (List.replicate a c ++ xs)) = (TransferLoop.sz c + 4) * a + TransferLoop.sz (lc u xs)
  | 0 => by rw [Nat.mul_zero, Nat.zero_add]; rfl
  | a + 1 => by
    show 1 + (2 + TransferLoop.sz c) + (1 + TransferLoop.sz (lc u (List.replicate a c ++ xs))) = _
    rw [size_lc c u xs a, Nat.mul_succ]; omega
theorem half_size (p q e w : Term) (a : Nat) :
    TransferLoop.sz (Half p q e w a) = 58 * a + 72 + (TransferLoop.sz p + TransferLoop.sz q + TransferLoop.sz e + TransferLoop.sz w) := by
  show 54 + (1 + (1 + TransferLoop.sz (lc w (List.replicate a (Cj 2) ++ [p, q, e]))) + 4) = _
  rw [size_lc, size_Cj]
  show 54 + (1 + (1 + (58 * a + (1 + (2 + TransferLoop.sz p) + (1 + (1 + (2 + TransferLoop.sz q) + (1 + (1 + (2 + TransferLoop.sz e) + (1 + TransferLoop.sz w)))))))) + 4) = _
  omega

theorem sk_Cj (j : Nat) : PureS (Cj j) := by
  induction j with
  | zero => repeat constructor
  | succ j ih => exact SelfWrite.pure_U (.app .S .S) (SelfWrite.pure_U .S (SelfWrite.pure_U (.app .S (.app .S OwnRacer.pure_g)) ih))
theorem pure_lc {u : Term} (hu : PureS u) : ∀ {cs : List Term}, (∀ c ∈ cs, PureS c) → PureS (lc u cs)
  | [], _ => hu
  | c :: _, h => .app (.app .S (.app (.app .S .S) (h c (.head _)))) (.app .S (pure_lc hu fun x hx => h x (.tail _ hx)))
theorem half_pure {p q e w : Term} (hp : PureS p) (hq : PureS q) (he : PureS e) (hw : PureS w) (a : Nat) : PureS (Half p q e w a) := by
  refine .app (sk_Cj 2) (.app (.app .S (.app .S (pure_lc hw fun c hc => ?_))) (.app (.app .S .S) (.app .S .S)))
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

/-! ## The calls of the program -/

/-- The label `K` at the head is replaced by the program `C`. -/
def unl (C : Term) : Term → Term
  | .K => C
  | .app f x => unl C f ⬝ x
  | t => t
theorem unl_on (C : Term) : ∀ (r : List Term) (t : Term), unl C (on t r) = on (unl C t) r
  | [], _ => rfl
  | x :: r, t => unl_on C r (t ⬝ x)

/-- A run with `n` S-steps in which the label came to the head, and was replaced by `C`, `q` times. -/
inductive Run (C : Term) : Nat → Nat → Term → Term → Prop
  | hd {n t v} : Hd n t v → Run C 0 n t v
  | call {q n m t v w} : Hd n t v → hdK v = true → Run C q m (unl C v) w → Run C (q + 1) (n + m) t w

variable {C : Term}
theorem Run.snoc {q n t v} (h : Run C q n t v) : ∀ {m w}, Hd m v w → Run C q (n + m) t w := by
  induction h with
  | hd h => exact fun h' => .hd (h.trans h')
  | call h hk _ ih => intro m w h'; have := Run.call h hk (ih h'); rwa [← Nat.add_assoc] at this
theorem Run.next {q n t v} (h : Run C q n t v) (hk : hdK v = true) : Run C (q + 1) n t (unl C v) := by
  induction h with
  | hd h => exact .call h hk (.hd (.refl _))
  | call h hk' _ ih => exact .call h hk' (ih hk)
/-- A run with fewer calls is not longer. -/
theorem Run.le {q n t v} (h : Run C q n t v) : ∀ {q' n' v'}, Run C q' n' t v' → q < q' → n ≤ n' := by
  induction h with
  | hd h =>
    intro q' n' v' h' hq
    cases h' with
    | hd => omega
    | call e hk _ => exact Nat.le_trans (hd_le h e (hdK_S hk)) (Nat.le_add_right _ _)
  | call h hk _ ih =>
    intro q' n' v' h' hq
    cases h' with
    | hd => omega
    | call e hk' h' =>
      obtain rfl := Nat.le_antisymm (hd_le h e (hdK_S hk')) (hd_le e h (hdK_S hk))
      obtain rfl := hd_same h e
      exact Nat.add_le_add_left (ih h' (by omega)) _
/-- Nothing goes on once an atom other than the label is at the head. -/
theorem Run.stuck {q n t v} (h : Run C q n t v) (hs : hdS v = false) (hk : hdK v = false) : ∀ {q' n' v'}, Run C q' n' t v' → q' ≤ q ∧ n' ≤ n := by
  induction h with
  | hd h =>
    intro q' n' v' h'
    cases h' with
    | hd e => exact ⟨Nat.le_refl _, hd_le e h hs⟩
    | call e hk' _ =>
      obtain rfl := Nat.le_antisymm (hd_le h e (hdK_S hk')) (hd_le e h hs)
      obtain rfl := hd_same h e
      rw [hk] at hk'; cases hk'
  | call h hk₁ _ ih =>
    intro q' n' v' h'
    cases h' with
    | hd e => exact ⟨Nat.zero_le _, Nat.le_trans (hd_le e h (hdK_S hk₁)) (Nat.le_add_right _ _)⟩
    | call e hk' h' =>
      obtain rfl := Nat.le_antisymm (hd_le h e (hdK_S hk')) (hd_le e h (hdK_S hk₁))
      obtain rfl := hd_same h e
      exact ⟨Nat.succ_le_succ (ih hs hk h').1, Nat.add_le_add_left (ih hs hk h').2 _⟩

/-- The start with the label for the program, in front and in the letters, and `I` for the codes of the last `j + 1` letters and for the bottom. -/
def lab (j a : Nat) : Term := K ⬝ inp K (List.replicate (j + 1) I) I a

/-- **The call number `k`** (from `0`). -/
theorem called_at {j a : Nat} (hj : 1 ≤ j) : ∀ k, k = 0 ∨ j * k + 2 ≤ a → ∃ O r, NumS (inp K (List.replicate (j + 1) I) I a) ((13 * j + 13) * k) (j * k) O ∧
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
  have hq : ∀ m, m = n → NumS (inp K (List.replicate (j + 1 - (n + 2)) I ++ I :: I :: List.replicate n I) I (j * k + (m + 2))) ((13 * j + 13) * k) (j * k) O := by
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

/-- The program for the label, `u` for `I`. -/
def er (C u : Term) : Term → Term
  | .S => S
  | .K => C
  | .I => u
  | .app f x => er C u f ⬝ er C u x
theorem er_unl (u : Term) (hC : er C u C = C) : ∀ {v : Term}, hdK v = true → er C u (unl C v) = er C u v
  | .K, _ => hC
  | .app f x, h => congrArg (· ⬝ er C u x) (er_unl u hC (v := f) h)
theorem er_hdS (u : Term) : ∀ {v : Term}, hdS v = true → hdS (er C u v) = true
  | .S, _ => rfl
  | .app f _, h => er_hdS u (v := f) h
theorem er_step (u : Term) : ∀ {t v : Term}, step? t = some v → hdS t = true → step? (er C u t) = some (er C u v)
  | .app f x, v, h, hs => by
    unfold step? at h
    cases hf : step? f with
    | some f' =>
      rw [hf] at h; cases h
      show step? (er C u f ⬝ er C u x) = _
      unfold step?
      rw [er_step u hf hs]; rfl
    | none =>
      rw [hf] at h
      match f, hs, h with
      | .app (.app .S y) z, _, h => cases h; rfl
      | .app (.app (.app _ _) _) _, _, h => cases h
      | .app .S _, _, h => cases h
      | .S, _, h => cases h
theorem er_hd (u : Term) {n : Nat} {t v : Term} (h : Hd n t v) : Hd n (er C u t) (er C u v) := by
  induction h with
  | refl => exact .refl _
  | step h1 h2 _ ih => exact .step (er_step u h1 h2) (er_hdS u h2) ih
theorem er_pure (u : Term) : ∀ {t : Term}, PureS t → er C u t = t
  | _, .S => rfl
  | _, .app h1 h2 => by show er C u _ ⬝ er C u _ = _; rw [er_pure u h1, er_pure u h2]
/-- **Erasing the label gives the head run, step for step**; a call takes no step. -/
theorem Run.er (u : Term) (hC : PureS C) {q n t v} (h : Run C q n t v) : Hd n (er C u t) (er C u v) := by
  induction h with
  | hd h => exact er_hd u h
  | call h hk _ ih => rw [er_unl u (er_pure u hC) hk] at ih; exact (er_hd u h).trans ih
theorem er_lc (u : Term) : ∀ cs : List Term, er C u (lc I cs) = lc u (cs.map (er C u))
  | [] => rfl
  | c :: cs => by show J (er C u c) ⬝ (S ⬝ er C u (lc I cs)) = _; rw [er_lc u cs]; rfl
theorem er_lab (u : Term) (j a : Nat) : er (Cj j) u (lab j a) = Cj j ⬝ inp (Cj j) (List.replicate (j + 1) u) u a := by
  show Cj j ⬝ (S ⬝ (S ⬝ er (Cj j) u (lc I _)) ⬝ tau) = _
  rw [er_lc, List.map_append, List.map_replicate, List.map_replicate]; rfl

/-! ## A written word against a written word -/

/-- The race of two written words; `x` is any term. -/
theorem words {s t : Term} : ∀ {b : Nat} {M : Term}, Rac t b M → ∀ {a : Nat} {M' : Term}, Rac s a M' → ∀ (x : Term) (r : List Term),
    (b ≤ a → ∃ r', Hd (8 * b) (on (M ⬝ x ⬝ (M' ⬝ (M ⬝ x))) r) (on t r')) ∧ (a < b → ∃ r', Hd (8 * a + 4) (on (M ⬝ x ⬝ (M' ⬝ (M ⬝ x))) r) (on s r'))
  | _, _, .zero, _, _, _, x, r => ⟨fun _ => ⟨_ :: _ :: r, .refl _⟩, fun h => absurd h (Nat.not_lt_zero _)⟩
  | _, _, .succ (M := M) ν hM, _, _, .zero, x, r => ⟨fun h => absurd h (Nat.not_succ_le_zero _), fun _ => by
      have h : ∃ y z y' z', Hd 4 (S ⬝ (J ν ⬝ M) ⬝ x ⬝ (s ⬝ (S ⬝ (J ν ⬝ M) ⬝ x))) (s ⬝ y ⬝ z ⬝ y' ⬝ z') := ⟨_, _, _, _, .of_runH rfl⟩
      obtain ⟨y, z, y', z', h⟩ := h
      exact ⟨y :: z :: y' :: z' :: r, h.apps r⟩⟩
  | _, _, .succ (n := b) (M := M) ν hM, _, _, .succ (n := a) (M := M') μ hM', x, r => by
      have h : ∃ v y z y' z', Hd 8 (S ⬝ (J ν ⬝ M) ⬝ x ⬝ (S ⬝ (J μ ⬝ M') ⬝ (S ⬝ (J ν ⬝ M) ⬝ x))) (M ⬝ v ⬝ (M' ⬝ (M ⬝ v)) ⬝ y ⬝ z ⬝ y' ⬝ z') := ⟨_, _, _, _, _, .of_runH rfl⟩
      obtain ⟨v, y, z, y', z', h⟩ := h
      obtain ⟨h1, h2⟩ := words hM hM' v (y :: z :: y' :: z' :: r)
      exact ⟨fun hb => let ⟨r', e⟩ := h1 (by omega); ⟨r', ((h.apps r).trans e).cast (by omega)⟩,
        fun hb => let ⟨r', e⟩ := h2 (by omega); ⟨r', ((h.apps r).trans e).cast (by omega)⟩⟩

/-- The first letters, on the base `S tau A`, a closed prefix on the word `A`. -/
theorem words_first (μ ν M' M : Term) (r : List Term) : ∃ x r', Hd 13 (on (S ⬝ tau ⬝ (S ⬝ (J μ ⬝ M')) ⬝ (S ⬝ (J ν ⬝ M))) r) (on (M ⬝ x ⬝ (M' ⬝ (M ⬝ x))) r') := by
  have h : ∃ x a b c d e, Hd 13 (S ⬝ tau ⬝ (S ⬝ (J μ ⬝ M')) ⬝ (S ⬝ (J ν ⬝ M))) (M ⬝ x ⬝ (M' ⬝ (M ⬝ x)) ⬝ a ⬝ b ⬝ c ⬝ d ⬝ e) := ⟨_, _, _, _, _, _, .of_runH rfl⟩
  obtain ⟨x, a, b, c, d, e, h⟩ := h
  exact ⟨x, a :: b :: c :: d :: e :: r, h.apps r⟩

/-- **WORD AGAINST WORD, `1 ≤ b ≤ a`**: the bottom `t` of the visitor. -/
theorem words_le {s t A B : Term} {a b : Nat} (h1 : 1 ≤ b) (h : b ≤ a) (hA : Rac s a A) (hB : Rac t b B) (r : List Term) : ∃ r', Hd (8 * b + 5) (on (S ⬝ tau ⬝ A ⬝ B) r) (on t r') := by
  cases hB with
  | zero => exact absurd h1 (by omega)
  | succ ν hM =>
    cases hA with
    | zero => exact absurd (Nat.le_trans h1 h) (by omega)
    | succ μ hM' =>
      obtain ⟨x, r₁, e1⟩ := words_first μ ν _ _ r
      obtain ⟨r', e2⟩ := (words hM hM' x r₁).1 (by omega)
      exact ⟨r', (e1.trans e2).cast (by omega)⟩
/-- **WORD AGAINST WORD, `1 ≤ a < b`**: the bottom `s` of the word in the base. -/
theorem words_gt {s t A B : Term} {a b : Nat} (h1 : 1 ≤ a) (h : a < b) (hA : Rac s a A) (hB : Rac t b B) (r : List Term) : ∃ r', Hd (8 * a + 9) (on (S ⬝ tau ⬝ A ⬝ B) r) (on s r') := by
  cases hB with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ ν hM =>
    cases hA with
    | zero => exact absurd h1 (by omega)
    | succ μ hM' =>
      obtain ⟨x, r₁, e1⟩ := words_first μ ν _ _ r
      obtain ⟨r', e2⟩ := (words hM hM' x r₁).2 (by omega)
      exact ⟨r', (e1.trans e2).cast (by omega)⟩

end Halve
