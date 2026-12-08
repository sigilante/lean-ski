import Ski.OneUnknown
open Term HnfS

/-!
# A growing number selects the next program from a list that stays whole; a loop that counts up and leaves by itself (UNIV-P4-FEEDBACK §132)

Notes: `notes/UNIV-P4-FEEDBACK.md` §132; `notes/checks/univ/fb162_selfstop.py`.

**Setting.**  Plain head reduction; `Hd n t t'`: `n` head steps from `t` to `t'`; `on t r` is `t` applied to the list `r`.  From `OwnRacer`: the letter `wl N`, which writes a race letter; written words `Rac M n A` (`n` letters `S (J ν ·)` on `M`);
the base `bs c u a`, which holds the racer `ls c u a` with `a` letters of code `c` on the exit `u`.  The program is `Cp`, pure S with `38` leaves.  The start is `Cp (bs Cp u a)`, with `42 a + 44` leaves besides `u` (`start_size`).

* **The list** (`roundL`, `listed`).  Let every letter of the racer have a code of its own.  The round with the number `m` ends with a call of **the code of letter `m + 3`**, counted from outside, from `1`, on the number `m + 1`, and the whole list is in the
  base again.  All other codes and the exit `u` are arbitrary.  With the program in the letters `3, …, i + 2` these serve the rounds `1, …, i`, and the code of letter `i + 3`, any term, is called at step `17 (i + 1)² + 69 (i + 1)`.
* **Each copy serves one round** (`idle`, `one_call`, `one_only`).  In the loop below, with the bound `a = k + 3`, the copies called are the one in front and those in the letters `3, …, a - 1`, each exactly once, in this order.
  The copies in the letters `1`, `2` and `a` are never called: any terms may stand there, and the exit comes at the same step.
* `Num b m O`: **the number `m` on the base `b`, by what it does and how fast**: on a written visitor with one entry below, `O` writes `m` letters and comes to `b`, in exactly `26 m` steps.  The speed is part of the definition: the literal number
  `wl b` of `OwnRacer`, with `13` steps for a letter, is no `Num` below the bound (`lit_not_num`).  `Num.zero`: `b` is the number `0`.  `Num.next`: `nx O P`, for any `P`, is one larger than `O`.
  `num_inj`: on the base `bs c u a` the index `m` is determined by the term as long as `m + 1 < a`.
* `start`: `Cp O` goes to `wl O (S (J y (bot y))) ⋯` in `27` steps, `y = wl O`, for every `O`: the new number runs on a visitor that holds it twice (`start_y`).
* **`round`**: for `m + 4 ≤ a`, from `Cp` on a number `m` the code `c` of the racer comes to the head on a number `m + 1`, on the same base, in `86 + 34 m` steps.  `round_nx`: the next number is literally `nx O P` for some `P`.  With `c = Cp` this is a loop (`loop`).  The program comes
  back as a code of the racer.  The base, with all its copies, is whole in every round, but no copy is used a second time.
* **`decides`**: the decision of a round, for every number `m` and every bound `a`: the code of the racer is called if and only if `m + 4 ≤ a`; otherwise `u` comes to the head (`leaves`; steps: `last`, `decide_exit`, `decide_zero`).
* **`stops`**: for `a = k + 3`, **`u` comes to the head at step `17 k² + 103 k + 83`**, in the round with the number `k`, after `k` rounds that returned.  What `u` gets is explicit: first the program on the next number, `Cp O' (S u O')` with `O'` a
  number `k + 1`, then `O'` applied to that.  `again`: if `u` runs its first argument, `u` is at the head again `62 + 34 (k + 1)` steps later.
* `stops_zero`, `stops_one`, `stops_two`: for `a = 0, 1, 2` the exit comes in the first round, at steps `42`, `54`, `62`.
* `fam_stops`: with `K` as `u`, a family over S with exactly one `K` (`fam_SK`, `fam_oneK`) that stops for every `a`, `K` being inert; `fam_at`: `K` at exactly step `at' a`.  `pure_start`: pure S for a pure `u`.
* **The calls of the program** (`called_at`, `calls_only`, `call_times`).  Here the code in the base is the label `K` and the exit is the atom `I`.  `Run C q n t T`: a run with `n` S-steps in which a label came to the head `q` times; each time it is
  replaced by `C`, here `Cp`, which takes no step.  For `a = k + 3` the program is called exactly `k + 1` times, once in each round, the `i`-th time (from `0`) at step `17 i² + 69 i`, and then `I` comes to the head.
  Here all copies have the same label, so these theorems do not tell the copies apart; `one_call` does.
  `Run.er`, `er_lab`: with `Cp` for the label and any `u` for `I` this is the head run of the start, step for step.

**What is new.**  In one run the number grows, is raced against a second number in every round, and the verdict changes from "return" to "leave", with no separate supply of rounds; and a growing number selects the next program from a list that stays whole.
* `RaceRound.loop` runs a race in every round with code that is used again, but the number raced, and so the verdict, never changes.
* `Divide.rounds` has rounds that end by themselves, with copies of the program in the letters as here, but they use up a number that is given.  `Race.reach`: one tape comes back with `m - 1, …, 1` letters and then leaves by itself.
* `OpenLetter.loop` is closed and endless and notices its zero in every cycle; its number is the same in every cycle.
* `OwnRacer.rounds` counts up and races.  Its copies of the program are nested and are peeled off, and the exit needs at least as many of them as the bound.  **Here too the same `38`-leaf text serves every round, but each round runs another written copy**: the
  number `m` selects letter `m + 3` of the racer.  Each copy is called at most once, so there are at most as many rounds as copies.  Unlike in `OwnRacer.rounds`, the copies are not used up: they are selected by the race.

**What this is not.**  It is not a loop in the strong sense, in which a bounded amount of code is used again for an unbounded number of rounds while the number grows: the start pays for every round in advance, with `42` leaves for each unit of `a`.
"A loop that stops by itself after a number of rounds set by a second number" holds in the weak sense only: the same text, not the same copy.  Whether a version with a bounded number of copies exists is open here.
The numbers are not literal words: `nx O P` only acts as `wl O`, and only on written visitors with an entry below; the terms get large.
The exit comes at `m = a - 3`, when one race letter is left, not at `a ≤ m`.  The run leaves for every `a`: what depends on `a` is when, not whether.  That it stops is said only with the inert marker `K` as the exit; no pure S term is shown here to stop.
The exit `u` gets the number, but no `u` is given here that uses it.  There is no choice by parity, no halving.
Nothing is said about universality.
-/

namespace SelfStop
open S10 ParityStack SteeredLoop RaceRound OpenLetter OwnRacer
open ParityReader (hdS hdK)

/-! ## The program -/

def TT : Term := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)
/-- The bottom that is raced. -/
def bot (y : Term) : Term := S ⬝ (S ⬝ TT) ⬝ J y
def Dp : Term := S ⬝ (S ⬝ (S ⬝ S) ⬝ S)
/-- The program. -/
def Cp : Term := U (S ⬝ S) (U S (U (S ⬝ (S ⬝ g)) (U (S ⬝ S) (U S (U (S ⬝ (S ⬝ TT)) Dp)))))
/-- The next number: it acts as `wl O` on written visitors. -/
def nx (O P : Term) : Term := S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ wl O) ⬝ P)

theorem start_y (y : Term) (r : List Term) : ∃ r', Hd 21 (on (U (S ⬝ S) (U S (U (S ⬝ (S ⬝ TT)) Dp)) ⬝ y) r) (on (y ⬝ (S ⬝ (J y ⬝ bot y))) r') := by
  have h : ∃ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10, Hd 21 (U (S ⬝ S) (U S (U (S ⬝ (S ⬝ TT)) Dp)) ⬝ y) (y ⬝ (S ⬝ (J y ⬝ bot y)) ⬝ x1 ⬝ x2 ⬝ x3 ⬝ x4 ⬝ x5 ⬝ x6 ⬝ x7 ⬝ x8 ⬝ x9 ⬝ x10) := ⟨_, _, _, _, _, _, _, _, _, _, .of_runH rfl⟩
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, h⟩ := h
  exact ⟨x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: r, h.apps r⟩

/-- The program adds a letter and runs the new number on a visitor that holds it. -/
theorem start (O : Term) (r : List Term) : ∃ r', Hd 27 (on (Cp ⬝ O) r) (on (wl O ⬝ (S ⬝ (J (wl O) ⬝ bot (wl O)))) r') :=
  let h1 := (U_rule (S ⬝ S) (U S (U (S ⬝ (S ⬝ g)) (U (S ⬝ S) (U S (U (S ⬝ (S ⬝ TT)) Dp))))) O).apps r
  let h2 := (U_rule S (U (S ⬝ (S ⬝ g)) (U (S ⬝ S) (U S (U (S ⬝ (S ⬝ TT)) Dp)))) (S ⬝ S ⬝ O)).apps ((O ⬝ (S ⬝ S ⬝ O)) :: r)
  let h3 := (U_rule (S ⬝ (S ⬝ g)) (U (S ⬝ S) (U S (U (S ⬝ (S ⬝ TT)) Dp))) (J O)).apps ((S ⬝ S ⬝ O ⬝ J O) :: (O ⬝ (S ⬝ S ⬝ O)) :: r)
  let ⟨r', h4⟩ := start_y (wl O) ((J O ⬝ wl O) :: (S ⬝ S ⬝ O ⬝ J O) :: (O ⬝ (S ⬝ S ⬝ O)) :: r)
  ⟨r', ((h1.trans h2).trans h3).trans h4⟩

/-- Two letters of the race, with the new junk explicit. -/
theorem later' (c N ν M X : Term) (r : List Term) : ∃ G r', Hd 8 (on (l c N ⬝ (S ⬝ (J ν ⬝ M) ⬝ X)) r) (on (N ⬝ (M ⬝ (S ⬝ N ⬝ G))) r') := by
  have h : ∃ G a b c' d, Hd 8 (l c N ⬝ (S ⬝ (J ν ⬝ M) ⬝ X)) (N ⬝ (M ⬝ (S ⬝ N ⬝ G)) ⬝ a ⬝ b ⬝ c' ⬝ d) := ⟨_, _, _, _, _, .of_runH rfl⟩
  obtain ⟨G, a, b, c', d, h⟩ := h
  exact ⟨G, a :: b :: c' :: d :: r, h.apps r⟩

/-- `n + 1` letters of the race; the bottom `t` gets `S (ls c u i) G`. -/
theorem laterP (c u t : Term) (i : Nat) : ∀ (n : Nat) {M : Term}, Rac t (n + 1) M → ∀ (X : Term) (r : List Term), ∃ G r',
    Hd (8 * (n + 1)) (on (ls c u (i + (n + 1)) ⬝ (M ⬝ X)) r) (on (ls c u i ⬝ (t ⬝ (S ⬝ ls c u i ⬝ G))) r')
  | 0, _, .succ ν .zero, X, r => later' c (ls c u i) ν t X r
  | n + 1, _, .succ ν hM, X, r =>
    let ⟨G₁, r₁, h1⟩ := later' c (ls c u (i + (n + 1))) ν _ X r
    let ⟨G₂, r', h2⟩ := laterP c u t i n hM _ r₁
    ⟨G₂, r', (h1.trans h2).cast (by omega)⟩

/-- The base on a written word with `n + 2` letters on `t`, and `i` letters more in the racer. -/
theorem baseP (c u t : Term) (i n : Nat) {A : Term} (hA : Rac t (n + 2) A) (r : List Term) : ∃ G r',
    Hd (8 * (n + 2) + 6) (on (bs c u (i + (n + 2)) ⬝ A) r) (on (ls c u i ⬝ (t ⬝ (S ⬝ ls c u i ⬝ G))) r') := by
  cases hA with
  | succ ν hM =>
    obtain ⟨X₁, r₁, h2⟩ := OwnRacer.first c (ls c u (i + (n + 1))) ν _ ((S ⬝ (J ν ⬝ _) ⬝ (tau ⬝ (S ⬝ (J ν ⬝ _)))) :: r)
    obtain ⟨G, r', h3⟩ := laterP c u t i n hM X₁ r₁
    exact ⟨G, r', ((((bs_rule c u (i + (n + 1) + 1) _).apps r).trans h2).trans h3).cast (by omega)⟩

/-- **The way back**: two letters are left in the racer; its code gets the next number. -/
theorem ret (c N y G : Term) (r : List Term) : ∃ r',
    Hd 24 (on (l c (l c N) ⬝ (bot y ⬝ (S ⬝ l c (l c N) ⬝ G))) r) (on (c ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ y) ⬝ (S ⬝ l c (l c N) ⬝ G)))) r') := by
  have h : ∃ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12, Hd 24 (l c (l c N) ⬝ (bot y ⬝ (S ⬝ l c (l c N) ⬝ G)))
    (c ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ y) ⬝ (S ⬝ l c (l c N) ⬝ G))) ⬝ x1 ⬝ x2 ⬝ x3 ⬝ x4 ⬝ x5 ⬝ x6 ⬝ x7 ⬝ x8 ⬝ x9 ⬝ x10 ⬝ x11 ⬝ x12) := ⟨_, _, _, _, _, _, _, _, _, _, _, _, .of_runH rfl⟩
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, h⟩ := h
  exact ⟨x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: r, h.apps r⟩

/-- **The exit**: one letter is left.  With `O' = S S (S (S S y) (S (l c u) G))`, the next number, `u` gets `c O' (S u O')`, the program on it, and `O'` applied to that. -/
theorem leave (c u y G : Term) (r : List Term) : ∃ r', Hd 21 (on (l c u ⬝ (bot y ⬝ (S ⬝ l c u ⬝ G))) r)
    (on (u ⬝ (c ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ y) ⬝ (S ⬝ l c u ⬝ G))) ⬝ (S ⬝ u ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ y) ⬝ (S ⬝ l c u ⬝ G))))) ⬝
      (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ y) ⬝ (S ⬝ l c u ⬝ G)) ⬝ (c ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ y) ⬝ (S ⬝ l c u ⬝ G))) ⬝ (S ⬝ u ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ y) ⬝ (S ⬝ l c u ⬝ G))))))) r') := by
  have h : ∃ x1 x2 x3 x4 x5 x6 x7 x8, Hd 21 (l c u ⬝ (bot y ⬝ (S ⬝ l c u ⬝ G)))
    (u ⬝ (c ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ y) ⬝ (S ⬝ l c u ⬝ G))) ⬝ (S ⬝ u ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ y) ⬝ (S ⬝ l c u ⬝ G))))) ⬝
      (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ y) ⬝ (S ⬝ l c u ⬝ G)) ⬝ (c ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ y) ⬝ (S ⬝ l c u ⬝ G))) ⬝ (S ⬝ u ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ y) ⬝ (S ⬝ l c u ⬝ G)))))) ⬝
      x1 ⬝ x2 ⬝ x3 ⬝ x4 ⬝ x5 ⬝ x6 ⬝ x7 ⬝ x8) := ⟨_, _, _, _, _, _, _, _, .of_runH rfl⟩
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, h⟩ := h
  exact ⟨x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: r, h.apps r⟩

/-! ## Runs are determined -/

theorem hd_same {n : Nat} {t v w : Term} (h : Hd n t v) (h' : Hd n t w) : v = w := by
  have := h.iter.1.symm.trans h'.iter.1
  injection this
/-- A run that ends where the head is not `S` is the longest. -/
theorem hd_le {n m : Nat} {t v w : Term} (h : Hd n t v) (h' : Hd m t w) (hs : hdS w = false) : n ≤ m := by
  induction h generalizing m with
  | refl => exact Nat.zero_le _
  | step h1 h2 _ ih =>
    cases h' with
    | refl => rw [h2] at hs; cases hs
    | step h3 _ h4 => rw [h1] at h3; cases h3; exact Nat.succ_le_succ (ih h4)

/-! ## Numbers -/

/-- `O` is the number `m` on the base `b`: on a written visitor it writes `m` letters and calls `b`, in `26 m` steps. -/
def Num (b : Term) (m : Nat) (O : Term) : Prop := ∀ (ν M s : Term) (r : List Term), ∃ A r', Rac M (m + 1) A ∧
  Hd (26 * m) (on (O ⬝ (S ⬝ (J ν ⬝ M))) (s :: r)) (on (b ⬝ A) r')

theorem Num.zero (b : Term) : Num b 0 b := fun ν _ s r => ⟨_, s :: r, .succ ν .zero, .refl _⟩

theorem Rac.up {t : Term} {ν : Term} : ∀ {n : Nat} {A : Term}, Rac (S ⬝ (J ν ⬝ t)) n A → Rac t (n + 1) A
  | _, _, .zero => .succ ν .zero
  | _, _, .succ μ h => .succ μ (Rac.up h)

/-- One letter, with an entry below. -/
theorem write1' (N A : Term) (r : List Term) : ∃ s r', Hd 13 (on (wl N ⬝ A) r) (on (N ⬝ (S ⬝ (J N ⬝ A))) (s :: r')) := by
  have h : ∃ a b c d e f, Hd 13 (wl N ⬝ A) (N ⬝ (S ⬝ (J N ⬝ A)) ⬝ a ⬝ b ⬝ c ⬝ d ⬝ e ⬝ f) := ⟨_, _, _, _, _, _, .of_runH rfl⟩
  obtain ⟨a, b, c, d, e, f, h⟩ := h
  exact ⟨a, b :: c :: d :: e :: f :: r, h.apps r⟩

theorem acts (y P ν M s : Term) (r : List Term) : ∃ r', Hd 13 (on (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ y) ⬝ P) ⬝ (S ⬝ (J ν ⬝ M))) (s :: r)) (on (y ⬝ (S ⬝ (J ν ⬝ M))) r') := by
  have h : ∃ x1 x2 x3 x4 x5 x6 x7 x8, Hd 13 (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ y) ⬝ P) ⬝ (S ⬝ (J ν ⬝ M)) ⬝ s) (y ⬝ (S ⬝ (J ν ⬝ M)) ⬝ x1 ⬝ x2 ⬝ x3 ⬝ x4 ⬝ x5 ⬝ x6 ⬝ x7 ⬝ x8) :=
    ⟨_, _, _, _, _, _, _, _, .of_runH rfl⟩
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, h⟩ := h
  exact ⟨x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: r, h.apps r⟩

/-- **The next number is one larger.** -/
theorem Num.next {b : Term} {m : Nat} {O : Term} (h : Num b m O) (P : Term) : Num b (m + 1) (nx O P) := fun ν M s r =>
  let ⟨r₁, h1⟩ := acts (wl O) P ν M s r
  let ⟨s₂, r₂, h2⟩ := write1' O (S ⬝ (J ν ⬝ M)) r₁
  let ⟨A, r', hA, h3⟩ := h O (S ⬝ (J ν ⬝ M)) s₂ r₂
  ⟨A, r', Rac.up hA, ((h1.trans h2).trans h3).cast (by omega)⟩

/-- On the base `bs c u a` a number below the bound has one index: the bottom of the visitor comes to the head at a step that depends on it. -/
theorem num_inj {c u O : Term} {a m m' : Nat} (h : m + 1 < a) (h' : m' + 1 < a) (hO : Num (bs c u a) m O) (hO' : Num (bs c u a) m' O) : m = m' := by
  have key : ∀ {m : Nat}, m + 1 < a → Num (bs c u a) m O → ∃ r', Hd (34 * m + 17) (on (O ⬝ (S ⬝ (J S ⬝ K))) [S]) (on K r') := fun {m} h hO => by
    obtain ⟨A, r₁, hA, e1⟩ := hO S K S []
    obtain ⟨s, r', e2⟩ := base_gt c u K (by omega) h hA r₁
    exact ⟨s :: r', (e1.trans e2).cast (by omega)⟩
  obtain ⟨r₁, e1⟩ := key h hO
  obtain ⟨r₂, e2⟩ := key h' hO'
  have i1 := hd_le e1 e2 (ReturnBase.hdS_eq r₂ K)
  have i2 := hd_le e2 e1 (ReturnBase.hdS_eq r₁ K)
  omega

/-! ## Rounds -/

/-- From the program on the number `m` to the end of the race: `i` letters of the racer are left.  The code `c` in the base is arbitrary. -/
theorem to_end (c u : Term) (i m : Nat) {O : Term} (h : Num (bs c u (i + (m + 2))) m O) (r : List Term) : ∃ G r',
    Hd (62 + 34 * m) (on (Cp ⬝ O) r) (on (ls c u i ⬝ (bot (wl O) ⬝ (S ⬝ ls c u i ⬝ G))) r') := by
  obtain ⟨r₁, h1⟩ := start O r
  obtain ⟨s₂, r₂, h2⟩ := write1' O (S ⬝ (J (wl O) ⬝ bot (wl O))) r₁
  obtain ⟨A, r₃, hA, h3⟩ := h O (S ⬝ (J (wl O) ⬝ bot (wl O))) s₂ r₂
  obtain ⟨G, r', h4⟩ := baseP c u (bot (wl O)) i m (Rac.up hA) r₃
  exact ⟨G, r', (((h1.trans h2).trans h3).trans h4).cast (by omega)⟩

/-- **A round**, with the next number explicit: `nx O P`. -/
theorem round_nx (c u : Term) {a m : Nat} (ha : m + 4 ≤ a) {O : Term} (h : Num (bs c u a) m O) (r : List Term) : ∃ P r', Hd (86 + 34 * m) (on (Cp ⬝ O) r) (on (c ⬝ nx O P) r') := by
  obtain ⟨i, rfl⟩ : ∃ i, a = (i + 2) + (m + 2) := ⟨a - (m + 4), by omega⟩
  obtain ⟨G, r₁, h1⟩ := to_end c u (i + 2) m h r
  obtain ⟨r', h2⟩ := ret c (ls c u i) (wl O) G r₁
  exact ⟨_, r', (h1.trans h2).cast (by omega)⟩
/-- **A round**: number `m`, bound `a ≥ m + 4`; the code `c` of the racer on the number `m + 1`, the same base. -/
theorem round (c u : Term) {a m : Nat} (ha : m + 4 ≤ a) {O : Term} (h : Num (bs c u a) m O) (r : List Term) : ∃ O' r', Num (bs c u a) (m + 1) O' ∧
    Hd (86 + 34 * m) (on (Cp ⬝ O) r) (on (c ⬝ O') r') :=
  let ⟨P, r', e⟩ := round_nx c u ha h r
  ⟨nx O P, r', h.next P, e⟩

/-- **The last round**, `a = m + 3`: the exit `u`, with the program on the number `m + 1` as its first argument. -/
theorem last (c u : Term) (m : Nat) {O : Term} (h : Num (bs c u (m + 3)) m O) (r : List Term) : ∃ O' r', Num (bs c u (m + 3)) (m + 1) O' ∧
    Hd (83 + 34 * m) (on (Cp ⬝ O) r) (on (u ⬝ (c ⬝ O' ⬝ (S ⬝ u ⬝ O')) ⬝ (O' ⬝ (c ⬝ O' ⬝ (S ⬝ u ⬝ O')))) r') := by
  rw [show m + 3 = 1 + (m + 2) by omega] at h ⊢
  obtain ⟨G, r₁, h1⟩ := to_end c u 1 m h r
  obtain ⟨r', h2⟩ := leave c u (wl O) G r₁
  exact ⟨nx O _, r', h.next _, (h1.trans h2).cast (by omega)⟩

/-- The exit if no letter of the racer is left over, and the racer has a letter. -/
theorem decide_exit (c u : Term) {a m : Nat} (h1 : 1 ≤ a) (ha : a ≤ m + 2) {O : Term} (h : Num (bs c u a) m O) (r : List Term) : ∃ r',
    Hd (46 + 26 * m + 8 * a) (on (Cp ⬝ O) r) (on u r') := by
  obtain ⟨r₁, e1⟩ := start O r
  obtain ⟨s₂, r₂, e2⟩ := write1' O (S ⬝ (J (wl O) ⬝ bot (wl O))) r₁
  obtain ⟨A, r₃, hA, e3⟩ := h O (S ⬝ (J (wl O) ⬝ bot (wl O))) s₂ r₂
  obtain ⟨M, X, r', _, e4⟩ := base_le c u _ h1 ha (Rac.up hA) r₃
  exact ⟨_ :: r', (((e1.trans e2).trans e3).trans e4).cast (by omega)⟩
/-- The exit if the racer is empty. -/
theorem decide_zero (c u : Term) {m : Nat} {O : Term} (h : Num (bs c u 0) m O) (r : List Term) : ∃ r', Hd (42 + 26 * m) (on (Cp ⬝ O) r) (on u r') := by
  obtain ⟨r₁, e1⟩ := start O r
  obtain ⟨s₂, r₂, e2⟩ := write1' O (S ⬝ (J (wl O) ⬝ bot (wl O))) r₁
  obtain ⟨A, r₃, _, e3⟩ := h O (S ⬝ (J (wl O) ⬝ bot (wl O))) s₂ r₂
  exact ⟨_ :: _ :: r₃, (((e1.trans e2).trans e3).trans ((bs_rule c u 0 A).apps r₃)).cast (by omega)⟩
/-- For `a ≤ m + 3` the round leaves. -/
theorem leaves (c u : Term) {a m : Nat} (ha : a ≤ m + 3) {O : Term} (h : Num (bs c u a) m O) (r : List Term) : ∃ n r', Hd n (on (Cp ⬝ O) r) (on u r') := by
  rcases Nat.eq_zero_or_pos a with rfl | h1
  · obtain ⟨r', e⟩ := decide_zero c u h r; exact ⟨_, r', e⟩
  · rcases Nat.lt_or_ge (m + 2) a with h2 | h2
    · obtain rfl : a = m + 3 := by omega
      obtain ⟨_, r', _, e⟩ := last c u m h r; exact ⟨_, _ :: _ :: r', e⟩
    · obtain ⟨r', e⟩ := decide_exit c u h1 h2 h r; exact ⟨_, r', e⟩
/-- **The decision of a round, for every number and every bound**: the code of the racer, here the mark `K`, is called if and only if `m + 4 ≤ a`; otherwise the exit, here `I`, comes to the head. -/
theorem decides {a m : Nat} {O : Term} (h : Num (bs K I a) m O) (r : List Term) : HeadTypes.Hits (on (Cp ⬝ O) r) ↔ m + 4 ≤ a := by
  constructor
  · rintro ⟨n, v, e, hv⟩
    apply Nat.le_of_not_lt
    intro hl
    obtain ⟨n', r', e'⟩ := leaves K I (by omega) h r
    have hs : hdS v = false := Bool.eq_false_iff.mpr fun hs => by rw [ParityReader.hdK_of_hdS hs] at hv; cases hv
    obtain rfl := Nat.le_antisymm (hd_le e e' (ReturnBase.hdS_eq r' I)) (hd_le e' e hs)
    obtain rfl := hd_same e e'
    rw [ReturnBase.hdK_eq r' I] at hv; cases hv
  · intro ha
    obtain ⟨P, r', e⟩ := round_nx K I ha h r
    exact ⟨_, _, e, ReturnBase.hdK_eq r' (K ⬝ nx O P)⟩

/-- `26` steps for a letter are part of `Num`: the literal number `wl b` of `OwnRacer`, with `13` steps, is no `Num` below the bound. -/
theorem lit_not_num (c u : Term) {a m : Nat} (h : m + 1 < a) (h2 : 2 < a) : ¬ Num (bs c u a) m (wl (bs c u a)) := fun hO => by
  obtain ⟨A, r₁, hA, e1⟩ := hO S K S []
  obtain ⟨s, r', e2⟩ := base_gt c u K (by omega) h hA r₁
  obtain ⟨s1, r2, f1⟩ := write1' (bs c u a) (S ⬝ (J S ⬝ K)) [S]
  obtain ⟨s3, r3, f2⟩ := base_gt c u K (a := a) (n := 2) (by omega) h2 (.succ (bs c u a) (.succ S .zero)) (s1 :: r2)
  have i1 := hd_le (e1.trans e2) (f1.trans f2) (ReturnBase.hdS_eq (s3 :: r3) K)
  have i2 := hd_le (f1.trans f2) (e1.trans e2) (ReturnBase.hdS_eq (s :: r') K)
  omega

theorem sq (k : Nat) : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega

/-- **The loop**: the program on the number `k` after `k` rounds. -/
theorem loop (u : Term) (a : Nat) (r : List Term) : ∀ k, k + 3 ≤ a → ∃ O r', Num (bs Cp u a) k O ∧ Hd (17 * (k * k) + 69 * k) (on (Cp ⬝ bs Cp u a) r) (on (Cp ⬝ O) r')
  | 0, _ => ⟨_, r, .zero _, .refl _⟩
  | k + 1, hk => by
    obtain ⟨O, r₁, hO, h1⟩ := loop u a r k (by omega)
    obtain ⟨O', r', hO', h2⟩ := round Cp u (by omega) hO r₁
    refine ⟨O', r', hO', (h1.trans h2).cast ?_⟩
    have := sq k
    omega

/-- **The loop leaves by itself**: `k` rounds that return and one that leaves for the bound `k + 3`, `u` arbitrary.  The text of the program is the same in every round, the copy is not (`one_call`).  `u` gets the program on the number `k + 1`. -/
theorem stops (u : Term) (k : Nat) (r : List Term) : ∃ O' r', Num (bs Cp u (k + 3)) (k + 1) O' ∧
    Hd (17 * (k * k) + 103 * k + 83) (on (Cp ⬝ bs Cp u (k + 3)) r) (on (u ⬝ (Cp ⬝ O' ⬝ (S ⬝ u ⬝ O')) ⬝ (O' ⬝ (Cp ⬝ O' ⬝ (S ⬝ u ⬝ O')))) r') := by
  obtain ⟨O, r₁, hO, h1⟩ := loop u (k + 3) r k (by omega)
  obtain ⟨O', r', hO', h2⟩ := last Cp u k hO r₁
  exact ⟨O', r', hO', (h1.trans h2).cast (by omega)⟩

/-- What the first argument of `u` does: one more race, and `u` again. -/
theorem again (u : Term) (k : Nat) {O' : Term} (h : Num (bs Cp u (k + 3)) (k + 1) O') (r : List Term) : ∃ r', Hd (62 + 34 * (k + 1)) (on (Cp ⬝ O' ⬝ (S ⬝ u ⬝ O')) r) (on u r') := by
  rw [show k + 3 = 0 + (k + 1 + 2) by omega] at h
  obtain ⟨G, r', e⟩ := to_end Cp u 0 (k + 1) h ((S ⬝ u ⬝ O') :: r)
  exact ⟨_ :: r', e⟩

theorem to_base (b : Term) (r : List Term) : ∃ A r', Rac (bot (wl b)) 2 A ∧ Hd 40 (on (Cp ⬝ b) r) (on (b ⬝ A) r') :=
  let ⟨_, h1⟩ := start b r
  let ⟨s, r₂, h2⟩ := write1' b (S ⬝ (J (wl b) ⬝ bot (wl b))) _
  ⟨_, s :: r₂, .succ _ (.succ _ .zero), h1.trans h2⟩
theorem stops_zero (u : Term) (r : List Term) : ∃ r', Hd 42 (on (Cp ⬝ bs Cp u 0) r) (on u r') :=
  let ⟨A, r₁, _, h⟩ := to_base (bs Cp u 0) r
  ⟨_ :: _ :: r₁, h.trans ((bs_rule Cp u 0 A).apps r₁)⟩
theorem stops_one (u : Term) (r : List Term) : ∃ r', Hd 54 (on (Cp ⬝ bs Cp u 1) r) (on u r') :=
  let ⟨_, r₁, hA, h⟩ := to_base (bs Cp u 1) r
  let ⟨_, _, _, _, h2⟩ := base_le Cp u _ (a := 1) (by omega) (by omega) hA r₁
  ⟨_ :: _, h.trans h2⟩
theorem stops_two (u : Term) (r : List Term) : ∃ r', Hd 62 (on (Cp ⬝ bs Cp u 2) r) (on u r') :=
  let ⟨_, _, h⟩ := to_end Cp u 0 0 (.zero (bs Cp u 2)) r
  ⟨_ :: _, h⟩

/-! ## Size, pure S, and the family over S and `K` -/

theorem pure_Cp : PureS Cp := by repeat constructor
theorem size : TransferLoop.sz Cp = 38 := rfl
theorem sz_ls (u : Term) : ∀ a, TransferLoop.sz (ls Cp u a) = 42 * a + TransferLoop.sz u
  | 0 => (Nat.zero_add _).symm
  | a + 1 => by show 41 + (1 + TransferLoop.sz (ls Cp u a)) = _; rw [sz_ls u a]; omega
theorem start_size (u : Term) (a : Nat) : TransferLoop.sz (Cp ⬝ bs Cp u a) = 42 * a + 44 + TransferLoop.sz u := by
  show 38 + (1 + (1 + TransferLoop.sz (ls Cp u a)) + 4) = _; rw [sz_ls]; omega

theorem pure_ls {u : Term} (hu : PureS u) : ∀ a, PureS (ls Cp u a)
  | 0 => hu
  | a + 1 => .app (.app .S (.app (.app .S .S) pure_Cp)) (.app .S (pure_ls hu a))
theorem pure_start {u : Term} (hu : PureS u) (a : Nat) : PureS (Cp ⬝ bs Cp u a) := .app pure_Cp (.app (.app .S (.app .S (pure_ls hu a))) (.app (.app .S .S) (.app .S .S)))

/-- The start with the marker `K` as the exit. -/
def Fam (a : Nat) : Term := Cp ⬝ bs Cp K a
theorem sk_ls : ∀ a, Race.SK (ls Cp K a)
  | 0 => .K
  | a + 1 => .app (.app .S (.app (.app .S .S) (.of_pure pure_Cp))) (.app .S (sk_ls a))
theorem fam_SK (a : Nat) : Race.SK (Fam a) := .app (.of_pure pure_Cp) (.app (.app .S (.app .S (sk_ls a))) (.app (.app .S .S) (.app .S .S)))

theorem oneK_ls : ∀ a, Race.nK (ls Cp K a) = 1
  | 0 => rfl
  | a + 1 => by have := oneK_ls a; show 0 + (0 + Race.nK (ls Cp K a)) = 1; omega
/-- Exactly one `K`. -/
theorem fam_oneK (a : Nat) : Race.nK (Fam a) = 1 := by show 0 + (0 + (0 + Race.nK (ls Cp K a)) + 0) = 1; rw [oneK_ls]

/-- The step at which the exit comes. -/
def at' : Nat → Nat
  | 0 => 42
  | 1 => 54
  | 2 => 62
  | k + 3 => 17 * (k * k) + 103 * k + 83
theorem exits (u : Term) (r : List Term) : ∀ a, ∃ r', Hd (at' a) (on (Cp ⬝ bs Cp u a) r) (on u r')
  | 0 => stops_zero u r
  | 1 => stops_one u r
  | 2 => stops_two u r
  | k + 3 => let ⟨_, _, _, h⟩ := stops u k r; ⟨_ :: _ :: _, h⟩
/-- `K` comes to the head at step `at' a` and at no other. -/
theorem fam_at (a n : Nat) : (∃ v, Hd n (Fam a) v ∧ hdK v = true) ↔ n = at' a := by
  obtain ⟨r', h⟩ := exits K [] a
  constructor
  · rintro ⟨v, e, hv⟩
    have hs : hdS v = false := Bool.eq_false_iff.mpr fun hs => by rw [ParityReader.hdK_of_hdS hs] at hv; cases hv
    exact Nat.le_antisymm (hd_le e h (ReturnBase.hdS_eq r' K)) (hd_le h e hs)
  · rintro rfl
    exact ⟨_, h, ReturnBase.hdK_eq r' K⟩
/-- **The run stops for every `a`**, with `K` inert. -/
theorem fam_stops (a : Nat) : Race.Stops (Fam a) := let ⟨r', h⟩ := exits K [] a; ⟨_, _, h, .inl (ReturnBase.hdK_eq r' K)⟩

/-! ## The calls of the program -/

/-- The label `K` at the head is replaced by the program `C`. -/
def unl (C : Term) : Term → Term
  | .K => C
  | .app f x => unl C f ⬝ x
  | t => t
theorem unl_on (C : Term) : ∀ (r : List Term) (t : Term), unl C (on t r) = on (unl C t) r
  | [], _ => rfl
  | x :: r, t => unl_on C r (t ⬝ x)

theorem hdK_S {v : Term} (h : hdK v = true) : hdS v = false := Bool.eq_false_iff.mpr fun hs => by rw [ParityReader.hdK_of_hdS hs] at h; cases h
/-- A run with `n` S-steps in which the label came to the head, and was replaced by `C`, `q` times. -/
inductive Run (C : Term) : Nat → Nat → Term → Term → Prop
  | hd {n t v} : Hd n t v → Run C 0 n t v
  | call {q n m t v w} : Hd n t v → hdK v = true → Run C q m (unl C v) w → Run C (q + 1) (n + m) t w

section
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
end

/-- The start with the label in the place of the program, in front and in the base, and `I` as the exit. -/
def lab (a : Nat) : Term := K ⬝ bs K I a

/-- **The `i`-th call** (from `0`), at step `17 i² + 69 i`, on a number `i`. -/
theorem called_at (a : Nat) : ∀ i, i + 3 ≤ a → ∃ O r, Num (bs K I a) i O ∧ Run Cp i (17 * (i * i) + 69 * i) (lab a) (on (K ⬝ O) r)
  | 0, _ => ⟨_, [], .zero _, .hd (.refl _)⟩
  | i + 1, hi => by
    obtain ⟨O, r, hO, h⟩ := called_at a i (by omega)
    obtain ⟨O', r', hO', e⟩ := round K I (by omega) hO r
    have h1 := h.next (ReturnBase.hdK_eq r (K ⬝ O))
    rw [unl_on] at h1
    refine ⟨O', r', hO', ?_⟩
    have := h1.snoc e
    rwa [show 17 * (i * i) + 69 * i + (86 + 34 * i) = 17 * ((i + 1) * (i + 1)) + 69 * (i + 1) by have := sq i; omega] at this

/-- The whole run: `k + 1` calls, then the exit. -/
theorem all_calls (k : Nat) : ∃ r, Run Cp (k + 1) (17 * (k * k) + 103 * k + 83) (lab (k + 3)) (on I r) := by
  obtain ⟨O, r, hO, h⟩ := called_at (k + 3) k (by omega)
  obtain ⟨O', r', _, e⟩ := last K I k hO r
  have h1 := h.next (ReturnBase.hdK_eq r (K ⬝ O))
  rw [unl_on] at h1
  have := h1.snoc e
  rw [show 17 * (k * k) + 69 * k + (83 + 34 * k) = 17 * (k * k) + 103 * k + 83 by omega] at this
  exact ⟨_ :: _ :: r', this⟩

/-- **No more than `k + 1` calls**, and no step after the exit. -/
theorem calls_only {k q n : Nat} {v : Term} (h : Run Cp q n (lab (k + 3)) v) : q ≤ k + 1 ∧ n ≤ 17 * (k * k) + 103 * k + 83 :=
  let ⟨r, e⟩ := all_calls k
  e.stuck (ReturnBase.hdS_eq r I) (ReturnBase.hdK_eq r I) h

/-- **One call in each round**: a run with at most `i` calls has not gone beyond step `17 i² + 69 i`, and one with more than `i` calls has reached it. -/
theorem call_times {k i q n : Nat} (hi : i ≤ k) {v : Term} (h : Run Cp q n (lab (k + 3)) v) : (q ≤ i → n ≤ 17 * (i * i) + 69 * i) ∧ (i < q → 17 * (i * i) + 69 * i ≤ n) := by
  obtain ⟨O, r, _, e⟩ := called_at (k + 3) i (by omega)
  exact ⟨fun hq => h.le (e.next (ReturnBase.hdK_eq r (K ⬝ O))) (by omega), fun hq => e.le h hq⟩

/-! ### Without the label -/

section
variable {C : Term}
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
end
theorem er_ls (u : Term) : ∀ a, er Cp u (ls K I a) = ls Cp u a
  | 0 => rfl
  | a + 1 => by show J Cp ⬝ (S ⬝ er Cp u (ls K I a)) = _; rw [er_ls u a]; rfl
theorem er_lab (u : Term) (a : Nat) : er Cp u (lab a) = Cp ⬝ bs Cp u a := by show Cp ⬝ (S ⬝ (S ⬝ er Cp u (ls K I a)) ⬝ tau) = _; rw [er_ls]; rfl

/-! ## Which copy serves which round

The same loop with a code of its own in every letter of the racer, outermost first. -/

def lsL (u : Term) : List Term → Term
  | [] => u
  | c :: cs => l c (lsL u cs)
def bsL (u : Term) (cs : List Term) : Term := S ⬝ (S ⬝ lsL u cs) ⬝ tau
theorem lsL_rep (c u : Term) : ∀ a, lsL u (List.replicate a c) = ls c u a
  | 0 => rfl
  | a + 1 => congrArg (l c) (lsL_rep c u a)
/-- With the same code everywhere this is the base of the loop. -/
theorem bsL_rep (c u : Term) (a : Nat) : bsL u (List.replicate a c) = bs c u a := congrArg (fun x => S ⬝ (S ⬝ x) ⬝ tau) (lsL_rep c u a)

theorem laterL (u t : Term) (cs : List Term) : ∀ (p : List Term) (c : Term) {M : Term}, Rac t (p.length + 1) M → ∀ (X : Term) (r : List Term), ∃ G r',
    Hd (8 * (p.length + 1)) (on (lsL u (c :: p ++ cs) ⬝ (M ⬝ X)) r) (on (lsL u cs ⬝ (t ⬝ (S ⬝ lsL u cs ⬝ G))) r')
  | [], c, _, .succ ν .zero, X, r => later' c (lsL u cs) ν t X r
  | c' :: p, c, _, .succ ν hM, X, r =>
    let ⟨_, r₁, h1⟩ := later' c (lsL u (c' :: p ++ cs)) ν _ X r
    let ⟨G₂, r', h2⟩ := laterL u t cs p c' hM _ r₁
    ⟨G₂, r', (h1.trans h2).cast (by simp only [List.length_cons]; omega)⟩
theorem baseL (u t x y : Term) (p cs : List Term) {A : Term} (hA : Rac t (p.length + 2) A) (r : List Term) : ∃ G r',
    Hd (8 * (p.length + 2) + 6) (on (bsL u (x :: y :: p ++ cs) ⬝ A) r) (on (lsL u cs ⬝ (t ⬝ (S ⬝ lsL u cs ⬝ G))) r') := by
  cases hA with
  | succ ν hM =>
    obtain ⟨X₁, r₁, h2⟩ := OwnRacer.first x (lsL u (y :: p ++ cs)) ν _ ((S ⬝ (J ν ⬝ _) ⬝ (tau ⬝ (S ⬝ (J ν ⬝ _)))) :: r)
    obtain ⟨G, r', h3⟩ := laterL u t cs p y hM X₁ r₁
    have h0 : ∀ A, Hd 2 (bsL u (x :: y :: p ++ cs) ⬝ A) (lsL u (x :: y :: p ++ cs) ⬝ (tau ⬝ A) ⬝ (A ⬝ (tau ⬝ A))) := fun _ => .of_runH rfl
    exact ⟨G, r', ((((h0 _).apps r).trans h2).trans h3).cast (by omega)⟩
/-- The way back with two codes: the outer one is called. -/
theorem retL (d e N y G : Term) (r : List Term) : ∃ r',
    Hd 24 (on (l d (l e N) ⬝ (bot y ⬝ (S ⬝ l d (l e N) ⬝ G))) r) (on (d ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ y) ⬝ (S ⬝ l d (l e N) ⬝ G)))) r') := by
  have h : ∃ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12, Hd 24 (l d (l e N) ⬝ (bot y ⬝ (S ⬝ l d (l e N) ⬝ G)))
    (d ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ y) ⬝ (S ⬝ l d (l e N) ⬝ G))) ⬝ x1 ⬝ x2 ⬝ x3 ⬝ x4 ⬝ x5 ⬝ x6 ⬝ x7 ⬝ x8 ⬝ x9 ⬝ x10 ⬝ x11 ⬝ x12) := ⟨_, _, _, _, _, _, _, _, _, _, _, _, .of_runH rfl⟩
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, h⟩ := h
  exact ⟨x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: r, h.apps r⟩
theorem to_endL (u x y : Term) (p cs : List Term) {O : Term} (h : Num (bsL u (x :: y :: p ++ cs)) p.length O) (r : List Term) : ∃ G r',
    Hd (62 + 34 * p.length) (on (Cp ⬝ O) r) (on (lsL u cs ⬝ (bot (wl O) ⬝ (S ⬝ lsL u cs ⬝ G))) r') := by
  obtain ⟨r₁, h1⟩ := start O r
  obtain ⟨s₂, r₂, h2⟩ := write1' O (S ⬝ (J (wl O) ⬝ bot (wl O))) r₁
  obtain ⟨A, r₃, hA, h3⟩ := h O (S ⬝ (J (wl O) ⬝ bot (wl O))) s₂ r₂
  obtain ⟨G, r', h4⟩ := baseL u (bot (wl O)) x y p cs (Rac.up hA) r₃
  exact ⟨G, r', (((h1.trans h2).trans h3).trans h4).cast (by omega)⟩

/-- **The number selects the next program**: the round with the number `m = p.length` calls the code `d` of letter `m + 3`, counted from outside, from `1`.  All other codes and `u` are arbitrary, and the whole list is in the base of the next number. -/
theorem roundL (u x y d e : Term) (p cs : List Term) {O : Term} (h : Num (bsL u (x :: y :: p ++ d :: e :: cs)) p.length O) (r : List Term) :
    ∃ O' r', Num (bsL u (x :: y :: p ++ d :: e :: cs)) (p.length + 1) O' ∧ Hd (86 + 34 * p.length) (on (Cp ⬝ O) r) (on (d ⬝ O') r') := by
  obtain ⟨G, r₁, h1⟩ := to_endL u x y p (d :: e :: cs) h r
  obtain ⟨r', h2⟩ := retL d e (lsL u cs) (wl O) G r₁
  exact ⟨nx O _, r', h.next _, (h1.trans h2).cast (by omega)⟩
/-- The last round: one letter is left; its code `e` is not called. -/
theorem lastL (u x y e : Term) (p : List Term) {O : Term} (h : Num (bsL u (x :: y :: p ++ [e])) p.length O) (r : List Term) :
    ∃ r', Hd (83 + 34 * p.length) (on (Cp ⬝ O) r) (on u r') := by
  obtain ⟨G, r₁, h1⟩ := to_endL u x y p [e] h r
  obtain ⟨r', h2⟩ := leave e u (wl O) G r₁
  exact ⟨_ :: _ :: r', (h1.trans h2).cast (by omega)⟩

/-- `n` rounds served by `n` copies of the program in a row, the letters `p.length + 3, …`. -/
theorem rowL (u x y d e : Term) (cs : List Term) : ∀ (n : Nat) (p : List Term) {O : Term}, Num (bsL u (x :: y :: p ++ (List.replicate n Cp ++ d :: e :: cs))) p.length O → ∀ r, ∃ O' s r',
    Num (bsL u (x :: y :: p ++ (List.replicate n Cp ++ d :: e :: cs))) (p.length + n + 1) O' ∧
    s + (17 * (p.length * p.length) + 69 * p.length) = 17 * ((p.length + n + 1) * (p.length + n + 1)) + 69 * (p.length + n + 1) ∧ Hd s (on (Cp ⬝ O) r) (on (d ⬝ O') r')
  | 0, p, O, h, r => by
    obtain ⟨O', r', hO', e1⟩ := roundL u x y d e p cs h r
    refine ⟨O', _, r', hO', ?_, e1⟩
    have := sq p.length
    show _ = 17 * ((p.length + 1) * (p.length + 1)) + 69 * (p.length + 1)
    omega
  | n + 1, p, O, h, r => by
    obtain ⟨e', cs', hc⟩ : ∃ e' cs', List.replicate n Cp ++ d :: e :: cs = e' :: cs' := by
      cases n with
      | zero => exact ⟨_, _, rfl⟩
      | succ n => exact ⟨_, _, rfl⟩
    have el : x :: y :: p ++ (List.replicate (n + 1) Cp ++ d :: e :: cs) = x :: y :: (p ++ [Cp]) ++ (List.replicate n Cp ++ d :: e :: cs) := by
      show x :: y :: (p ++ (Cp :: (List.replicate n Cp ++ d :: e :: cs))) = x :: y :: ((p ++ [Cp]) ++ _)
      rw [List.append_assoc]; rfl
    have e0 : x :: y :: p ++ (List.replicate (n + 1) Cp ++ d :: e :: cs) = x :: y :: p ++ Cp :: e' :: cs' := by rw [← hc]; rfl
    have hl : (p ++ [Cp]).length = p.length + 1 := by rw [List.length_append]; rfl
    obtain ⟨O₁, r₁, h1, e1⟩ := roundL u x y Cp e' p cs' (by rw [← e0]; exact h) r
    rw [← e0, el, ← hl] at h1
    obtain ⟨O', s, r', h2, hs, e2⟩ := rowL u x y d e cs n (p ++ [Cp]) h1 r₁
    rw [hl] at h2 hs
    rw [el]
    refine ⟨O', _, r', by rwa [show p.length + (n + 1) + 1 = p.length + 1 + n + 1 by omega], ?_, e1.trans e2⟩
    have := sq p.length
    rw [show p.length + (n + 1) + 1 = p.length + 1 + n + 1 by omega]
    omega

/-- **The list**: the copies of the program in the letters `3, …, i + 2` serve the rounds `1, …, i`, each once, and then the code `d` of letter `i + 3` is called on the number `i + 1`.  `x`, `y`, `d`, `e`, the codes after them and `u` are arbitrary. -/
theorem listed (u x y d e : Term) (cs : List Term) (i : Nat) (r : List Term) : ∃ O r', Num (bsL u (x :: y :: List.replicate i Cp ++ d :: e :: cs)) (i + 1) O ∧
    Hd (17 * ((i + 1) * (i + 1)) + 69 * (i + 1)) (on (Cp ⬝ bsL u (x :: y :: List.replicate i Cp ++ d :: e :: cs)) r) (on (d ⬝ O) r') := by
  obtain ⟨O, s, r', hO, hs, e1⟩ := rowL u x y d e cs i [] (.zero _) r
  simp only [List.length_nil, Nat.zero_add] at hO hs
  exact ⟨O, r', hO, e1.cast (by omega)⟩

/-- The same up to the exit: `k` copies in a row and one letter more, from the number `p.length`. -/
theorem outL (u x y e : Term) : ∀ (n : Nat) (p : List Term) {O : Term}, Num (bsL u (x :: y :: p ++ (List.replicate n Cp ++ [e]))) p.length O → ∀ r, ∃ s r',
    s + (17 * (p.length * p.length) + 69 * p.length) = 17 * ((p.length + n) * (p.length + n)) + 103 * (p.length + n) + 83 ∧ Hd s (on (Cp ⬝ O) r) (on u r')
  | 0, p, O, h, r => by
    obtain ⟨r', e1⟩ := lastL u x y e p h r
    refine ⟨_, r', ?_, e1⟩
    show _ = 17 * (p.length * p.length) + 103 * p.length + 83
    omega
  | n + 1, p, O, h, r => by
    obtain ⟨e', cs', hc⟩ : ∃ e' cs', List.replicate n Cp ++ [e] = e' :: cs' := by
      cases n with
      | zero => exact ⟨_, _, rfl⟩
      | succ n => exact ⟨_, _, rfl⟩
    have el : x :: y :: p ++ (List.replicate (n + 1) Cp ++ [e]) = x :: y :: (p ++ [Cp]) ++ (List.replicate n Cp ++ [e]) := by
      show x :: y :: (p ++ (Cp :: (List.replicate n Cp ++ [e]))) = x :: y :: ((p ++ [Cp]) ++ _)
      rw [List.append_assoc]; rfl
    have e0 : x :: y :: p ++ (List.replicate (n + 1) Cp ++ [e]) = x :: y :: p ++ Cp :: e' :: cs' := by rw [← hc]; rfl
    have hl : (p ++ [Cp]).length = p.length + 1 := by rw [List.length_append]; rfl
    obtain ⟨O₁, r₁, h1, e1⟩ := roundL u x y Cp e' p cs' (by rw [← e0]; exact h) r
    rw [← e0, el, ← hl] at h1
    obtain ⟨s, r', hs, e2⟩ := outL u x y e n (p ++ [Cp]) h1 r₁
    rw [hl] at hs
    refine ⟨_, r', ?_, e1.trans e2⟩
    have := sq p.length
    rw [show p.length + (n + 1) = p.length + 1 + n by omega]
    omega

/-- **Letters `1`, `2` and `a` are never called**: the codes `x`, `y` and `e` there are arbitrary, and the exit comes at the same step (`a = k + 3`). -/
theorem idle (u x y e : Term) (k : Nat) (r : List Term) : ∃ r', Hd (17 * (k * k) + 103 * k + 83) (on (Cp ⬝ bsL u (x :: y :: List.replicate k Cp ++ [e])) r) (on u r') := by
  obtain ⟨s, r', hs, e1⟩ := outL u x y e k [] (.zero _) r
  simp only [List.length_nil, Nat.zero_add] at hs
  exact ⟨r', e1.cast (by omega)⟩

/-- The start with the label `K` in letter `i + 3` only, for the bound `i + n + 4`; the other letters that serve a round hold the program itself.  `x`, `y`, `e` are the codes of letters `1`, `2` and the last. -/
def one (x y e : Term) (i n : Nat) : Term := Cp ⬝ bsL I (x :: y :: List.replicate i Cp ++ K :: (List.replicate n Cp ++ [e]))
/-- **Each other copy is called exactly once.**  With the label in letter `i + 3` the whole run has one call, at step `17 (i + 1)² + 69 (i + 1)`, on the number `i + 1`; then it goes on to the exit. -/
theorem one_call (x y e : Term) (i n : Nat) : (∃ O r, Num (bsL I (x :: y :: List.replicate i Cp ++ K :: (List.replicate n Cp ++ [e]))) (i + 1) O ∧
      Hd (17 * ((i + 1) * (i + 1)) + 69 * (i + 1)) (one x y e i n) (on (K ⬝ O) r)) ∧
    ∃ r, Run Cp 1 (17 * ((i + n + 1) * (i + n + 1)) + 103 * (i + n + 1) + 83) (one x y e i n) (on I r) := by
  obtain ⟨e', cs', hc⟩ : ∃ e' cs', List.replicate n Cp ++ [e] = e' :: cs' := by
    cases n with
    | zero => exact ⟨_, _, rfl⟩
    | succ n => exact ⟨_, _, rfl⟩
  obtain ⟨O, r, hO, e1⟩ : ∃ O r, Num (bsL I (x :: y :: List.replicate i Cp ++ K :: (List.replicate n Cp ++ [e]))) (i + 1) O ∧
      Hd (17 * ((i + 1) * (i + 1)) + 69 * (i + 1)) (one x y e i n) (on (K ⬝ O) r) := by
    unfold one; rw [hc]; exact listed I x y K e' cs' i []
  refine ⟨⟨O, r, hO, e1⟩, ?_⟩
  have hl : (List.replicate i Cp ++ [K]).length = i + 1 := by rw [List.length_append, List.length_replicate]; rfl
  have el : x :: y :: List.replicate i Cp ++ K :: (List.replicate n Cp ++ [e]) = x :: y :: (List.replicate i Cp ++ [K]) ++ (List.replicate n Cp ++ [e]) := by
    show x :: y :: (List.replicate i Cp ++ K :: _) = x :: y :: ((List.replicate i Cp ++ [K]) ++ _)
    rw [List.append_assoc]; rfl
  rw [el, ← hl] at hO
  obtain ⟨s, r', hs, e2⟩ := outL I x y e n _ hO r
  rw [hl, show i + 1 + n = i + n + 1 by omega] at hs
  have h1 := (Run.hd (C := Cp) e1).next (ReturnBase.hdK_eq r (K ⬝ O))
  rw [unl_on] at h1
  have := h1.snoc e2
  rw [Nat.add_comm _ s, hs] at this
  exact ⟨r', this⟩
/-- So no run has more than one call of that copy. -/
theorem one_only {x y e : Term} {i n q m : Nat} {v : Term} (h : Run Cp q m (one x y e i n) v) : q ≤ 1 :=
  let ⟨r, e1⟩ := (one_call x y e i n).2
  (e1.stuck (ReturnBase.hdS_eq r I) (ReturnBase.hdK_eq r I) h).1

end SelfStop
