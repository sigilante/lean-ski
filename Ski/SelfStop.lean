import Ski.OneUnknown
open Term HnfS

/-!
# One fixed program that counts up, races its number in every round, and stops by itself (UNIV-P4-FEEDBACK §132)

Notes: `notes/UNIV-P4-FEEDBACK.md` §132; `notes/checks/univ/fb162_selfstop.py`.

**Setting.**  Plain head reduction; `Hd n t t'`: `n` head steps from `t` to `t'`; `on t r` is `t` applied to the list `r`.  From `OwnRacer`: the letter `wl N`, which writes a race letter; written words `Rac M n A` (`n` letters `S (J ν ·)` on `M`);
the base `bs c u a`, which holds the racer `ls c u a` with `a` letters of code `c` on the exit `u`.  The program is `Cp`, pure S with `38` leaves.  The start is `Cp (bs Cp u a)`, with `42 a + 44` leaves besides `u` (`start_size`).

* `Num b m O`: **the number `m` on the base `b`, by what it does**: on a written visitor with one entry below, `O` writes `m` letters and comes to `b`, in `26 m` steps.  `Num.zero`: `b` is the number `0`.  `Num.next`: `nx O P`, for any `P`, is one larger than `O`.
  `num_inj`: on the base `bs c u a` the index `m` is determined by the term as long as `m + 1 < a`.
* `start`: `Cp O` goes to `wl O (S (J y (bot y))) ⋯` in `27` steps, `y = wl O`, for every `O`: the new number runs on a visitor that holds it twice (`start_y`).
* **`round`**: for `m + 4 ≤ a`, from `Cp` on a number `m` the code `c` of the racer comes to the head on a number `m + 1`, on the same base, in `86 + 34 m` steps.  With `c = Cp` this is a loop (`loop`).  So the program comes back as the code of the
  racer, which the base supplies afresh in every round; no round uses it up (compare `RightRank.price`, which is about a number that is not run).
* **`stops`**: for `a = k + 3`, **`u` comes to the head at step `17 k² + 103 k + 83`**, in the round with the number `k`, after `k` rounds that returned.  What `u` gets is explicit: first the program on the next number, `Cp O' (S u O')` with `O'` a
  number `k + 1`, then `O'` applied to that.  `again`: if `u` runs its first argument, `u` is at the head again `62 + 34 (k + 1)` steps later.
* `stops_zero`, `stops_one`, `stops_two`: for `a = 0, 1, 2` the exit comes in the first round, at steps `42`, `54`, `62`.
* `fam_stops`: with `K` as `u`, a family over S and `K` (`fam_SK`) that stops for every `a`, `K` being inert; `fam_at`: `K` at exactly step `at' a`.  `pure_start`: pure S for a pure `u`.
* **The calls of the program** (`called_at`, `calls_only`, `call_times`).  Here the code in the base is the label `K` and the exit is the atom `I`.  `Run q n t T`: a run with `n` S-steps in which a label came to the head `q` times; each time it is
  replaced by `Cp`, which takes no step.  For `a = k + 3` the program is called exactly `k + 1` times, once in each round, the `i`-th time (from `0`) at step `17 i² + 69 i`, and then `I` comes to the head.
  `Run.er`: with `Cp` for the label and any `u` for `I` this is the head run of the start, step for step.

**What is new.**  `RaceRound.loop` sets up and runs a race in every round, and the number raced never changes, so it runs for ever or leaves in the first round.  `Divide` has rounds that return and end by themselves, but they use up a number that is given.
`OwnRacer.rounds` counts up, with its rounds written out in the program.  Here one fixed program makes the next number in every round, compares it with a second number, and leaves when the comparison changes.

**What this is not.**  The bound `a` is given in the term, with the program written `a` times in the base and once in front.  The numbers are not literal words: `nx O P` only acts as `wl O`, and only on written visitors with an entry below; the terms get large.
The exit comes at `m = a - 3`, when one race letter is left, not at `a ≤ m`.  The run stops for every `a`: what depends on `a` is when, not whether.  The exit `u` gets the number, but no `u` is given here that uses it.  There is no choice by parity, no halving.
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

/-- **A round**: number `m`, bound `a ≥ m + 4`; the code `c` of the racer on the number `m + 1`, the same base. -/
theorem round (c u : Term) {a m : Nat} (ha : m + 4 ≤ a) {O : Term} (h : Num (bs c u a) m O) (r : List Term) : ∃ O' r', Num (bs c u a) (m + 1) O' ∧
    Hd (86 + 34 * m) (on (Cp ⬝ O) r) (on (c ⬝ O') r') := by
  obtain ⟨i, rfl⟩ : ∃ i, a = (i + 2) + (m + 2) := ⟨a - (m + 4), by omega⟩
  obtain ⟨G, r₁, h1⟩ := to_end c u (i + 2) m h r
  obtain ⟨r', h2⟩ := ret c (ls c u i) (wl O) G r₁
  exact ⟨nx O _, r', h.next _, (h1.trans h2).cast (by omega)⟩

/-- **The last round**, `a = m + 3`: the exit `u`, with the program on the number `m + 1` as its first argument. -/
theorem last (c u : Term) (m : Nat) {O : Term} (h : Num (bs c u (m + 3)) m O) (r : List Term) : ∃ O' r', Num (bs c u (m + 3)) (m + 1) O' ∧
    Hd (83 + 34 * m) (on (Cp ⬝ O) r) (on (u ⬝ (c ⬝ O' ⬝ (S ⬝ u ⬝ O')) ⬝ (O' ⬝ (c ⬝ O' ⬝ (S ⬝ u ⬝ O')))) r') := by
  rw [show m + 3 = 1 + (m + 2) by omega] at h ⊢
  obtain ⟨G, r₁, h1⟩ := to_end c u 1 m h r
  obtain ⟨r', h2⟩ := leave c u (wl O) G r₁
  exact ⟨nx O _, r', h.next _, (h1.trans h2).cast (by omega)⟩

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

/-- **The loop stops by itself**: one fixed program, `k` rounds that return and one that leaves for the bound `k + 3`, `u` arbitrary.  `u` gets the program on the number `k + 1`. -/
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

/-- The label `K` at the head is replaced by the program. -/
def unl : Term → Term
  | .K => Cp
  | .app f x => unl f ⬝ x
  | t => t
theorem unl_on : ∀ (r : List Term) (t : Term), unl (on t r) = on (unl t) r
  | [], _ => rfl
  | x :: r, t => unl_on r (t ⬝ x)

/-- A run with `n` S-steps in which the label came to the head, and was replaced, `q` times. -/
inductive Run : Nat → Nat → Term → Term → Prop
  | hd {n t v} : Hd n t v → Run 0 n t v
  | call {q n m t v w} : Hd n t v → hdK v = true → Run q m (unl v) w → Run (q + 1) (n + m) t w

theorem hdK_S {v : Term} (h : hdK v = true) : hdS v = false := Bool.eq_false_iff.mpr fun hs => by rw [ParityReader.hdK_of_hdS hs] at h; cases h
theorem Run.snoc {q n t v} (h : Run q n t v) : ∀ {m w}, Run 0 m v w → Run q (n + m) t w := by
  induction h with
  | hd h => exact fun h' => by cases h' with | hd h' => exact .hd (h.trans h')
  | call h hk _ ih => intro m w h'; have := Run.call h hk (ih h'); rwa [← Nat.add_assoc] at this
theorem Run.next {q n t v} (h : Run q n t v) (hk : hdK v = true) : Run (q + 1) n t (unl v) := by
  induction h with
  | hd h => exact .call h hk (.hd (.refl _))
  | call h hk' _ ih => exact .call h hk' (ih hk)

/-- A run with fewer calls is not longer. -/
theorem Run.le {q n t v} (h : Run q n t v) : ∀ {q' n' v'}, Run q' n' t v' → q < q' → n ≤ n' := by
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
theorem Run.stuck {q n t v} (h : Run q n t v) (hs : hdS v = false) (hk : hdK v = false) : ∀ {q' n' v'}, Run q' n' t v' → q' ≤ q ∧ n' ≤ n := by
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

/-- The start with the label in the place of the program, in front and in the base, and `I` as the exit. -/
def lab (a : Nat) : Term := K ⬝ bs K I a

/-- **The `i`-th call** (from `0`), at step `17 i² + 69 i`, on a number `i`. -/
theorem called_at (a : Nat) : ∀ i, i + 3 ≤ a → ∃ O r, Num (bs K I a) i O ∧ Run i (17 * (i * i) + 69 * i) (lab a) (on (K ⬝ O) r)
  | 0, _ => ⟨_, [], .zero _, .hd (.refl _)⟩
  | i + 1, hi => by
    obtain ⟨O, r, hO, h⟩ := called_at a i (by omega)
    obtain ⟨O', r', hO', e⟩ := round K I (by omega) hO r
    have h1 := h.next (ReturnBase.hdK_eq r (K ⬝ O))
    rw [unl_on] at h1
    refine ⟨O', r', hO', ?_⟩
    have := h1.snoc (.hd e)
    rwa [show 17 * (i * i) + 69 * i + (86 + 34 * i) = 17 * ((i + 1) * (i + 1)) + 69 * (i + 1) by have := sq i; omega] at this

/-- The whole run: `k + 1` calls, then the exit. -/
theorem all_calls (k : Nat) : ∃ r, Run (k + 1) (17 * (k * k) + 103 * k + 83) (lab (k + 3)) (on I r) := by
  obtain ⟨O, r, hO, h⟩ := called_at (k + 3) k (by omega)
  obtain ⟨O', r', _, e⟩ := last K I k hO r
  have h1 := h.next (ReturnBase.hdK_eq r (K ⬝ O))
  rw [unl_on] at h1
  have := h1.snoc (.hd e)
  rw [show 17 * (k * k) + 69 * k + (83 + 34 * k) = 17 * (k * k) + 103 * k + 83 by omega] at this
  exact ⟨_ :: _ :: r', this⟩

/-- **No more than `k + 1` calls**, and no step after the exit. -/
theorem calls_only {k q n : Nat} {v : Term} (h : Run q n (lab (k + 3)) v) : q ≤ k + 1 ∧ n ≤ 17 * (k * k) + 103 * k + 83 :=
  let ⟨r, e⟩ := all_calls k
  e.stuck (ReturnBase.hdS_eq r I) (ReturnBase.hdK_eq r I) h

/-- **One call in each round**: a run with at most `i` calls has not gone beyond step `17 i² + 69 i`, and one with more than `i` calls has reached it. -/
theorem call_times {k i q n : Nat} (hi : i ≤ k) {v : Term} (h : Run q n (lab (k + 3)) v) : (q ≤ i → n ≤ 17 * (i * i) + 69 * i) ∧ (i < q → 17 * (i * i) + 69 * i ≤ n) := by
  obtain ⟨O, r, _, e⟩ := called_at (k + 3) i (by omega)
  exact ⟨fun hq => h.le (e.next (ReturnBase.hdK_eq r (K ⬝ O))) (by omega), fun hq => e.le h hq⟩

/-! ### Without the label -/

/-- The program for the label, `u` for `I`. -/
def er (u : Term) : Term → Term
  | .S => S
  | .K => Cp
  | .I => u
  | .app f x => er u f ⬝ er u x
theorem er_unl (u : Term) : ∀ {v : Term}, hdK v = true → er u (unl v) = er u v
  | .K, _ => rfl
  | .app f x, h => congrArg (· ⬝ er u x) (er_unl u (v := f) h)
theorem er_hdS (u : Term) : ∀ {v : Term}, hdS v = true → hdS (er u v) = true
  | .S, _ => rfl
  | .app f _, h => er_hdS u (v := f) h
theorem er_step (u : Term) : ∀ {t v : Term}, step? t = some v → hdS t = true → step? (er u t) = some (er u v)
  | .app f x, v, h, hs => by
    unfold step? at h
    cases hf : step? f with
    | some f' =>
      rw [hf] at h; cases h
      show step? (er u f ⬝ er u x) = _
      unfold step?
      rw [er_step u hf hs]; rfl
    | none =>
      rw [hf] at h
      match f, hs, h with
      | .app (.app .S y) z, _, h => cases h; rfl
      | .app (.app (.app _ _) _) _, _, h => cases h
      | .app .S _, _, h => cases h
      | .S, _, h => cases h
/-- **Erasing the label gives the head run, step for step**; a call takes no step. -/
theorem Run.er (u : Term) {q n t v} (h : Run q n t v) : Hd n (er u t) (er u v) := by
  have key : ∀ {n t v}, Hd n t v → Hd n (SelfStop.er u t) (SelfStop.er u v) := fun h => by
    induction h with
    | refl => exact .refl _
    | step h1 h2 _ ih => exact .step (er_step u h1 h2) (er_hdS u h2) ih
  induction h with
  | hd h => exact key h
  | call h hk _ ih => rw [er_unl u hk] at ih; exact (key h).trans ih
theorem er_ls (u : Term) : ∀ a, er u (ls K I a) = ls Cp u a
  | 0 => rfl
  | a + 1 => by show J Cp ⬝ (S ⬝ er u (ls K I a)) = _; rw [er_ls u a]; rfl
theorem er_lab (u : Term) (a : Nat) : er u (lab a) = Cp ⬝ bs Cp u a := by show Cp ⬝ (S ⬝ (S ⬝ er u (ls K I a)) ⬝ tau) = _; rw [er_ls]; rfl

end SelfStop
