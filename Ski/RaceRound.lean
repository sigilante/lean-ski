import Ski.SelfCount
open Term HnfS

/-!
# A count that keeps a second item; a loop with a race in every round (UNIV-P4-FEEDBACK §112, §113)

Notes: `notes/UNIV-P4-FEEDBACK.md` §112, §113; `notes/checks/univ/fb135_state.py`, `fb136_raceround.py`.

**Setting.**  Plain head reduction; `Hd n t t'`: `n` head steps from `t` to `t'`.  `J e = S (S S e)`; `nm e b k` is the count `k`, that is `k`
letters `J e` on the base `b`; `on t r` is `t` applied to the list `r`.  All parts that are written as variables are arbitrary terms.

**STATE.**  `t e = S (S S S (S S e))`, the state is the count `k` on the base `t e y`, and `y` is the kept item.
* `state_turn`: `t e y z` leads in `5` steps to `z (J e z) ⋯`.
* `state_loop`: from `t e y (J e (t e y))` the state `t e y (nm e (t e y) (k + 1)) ⋯` is reached at step `k (3 k + 8)`, for every `k`, `e`, `y`.
  `state_loop_S` is the instance of §112: `t S = S (S S S (S S S))`, with the further argument `S`.

**RACE-ROUND.**  `l c N = J c (S N)`, `ls c b n` is `n` letters `l c` on `b`; `U A M = S (S M) A`; `q e = S (S (S S)) (J e)` (`SelfCount`).
* `write`: the writer `wr c B n` on `x` leads in `4 n` steps to `B (ls c x n) ⋯`; `item_rule`: the kept item `item` on `z` writes
  `V = ls c (q e z) n` on the whole of `z` and calls `S S g` on the number `C` and `V`, in `4 n + 2` steps.
* `race_gt`, `race_le`: `ls c u a` against `ls d w n`.  For `a > n` the base `w` comes to the head after `8 n + 3` steps; for
  `1 ≤ a ≤ n` the base `u` after `8 a - 1` steps, with `S (ls d w (n - a)) X` on top.
* `round`: with `a > n`, from `S S h y (nm e (S S h y) k)` to the same with `k + 1` in `12 n + 13 + 6 k` steps; `loop`: the count `k` at step
  `k (3 k + 12 n + 10)` from the count `0`.  `c, e, g, h, u` are arbitrary.  `loop_endless`.
* `round_race`: the same round with the race inside it: at step `4 n + 6` the term is `ls c u a (ls c (q e z) n) ⋯`, `z` the count, and the next round begins
  `8 n + 7 + 6 k` steps later (for `n = 0` one side of the race has no letters).  `to_race`, `back`: for any term `z` in the place of the count, the race, and after it
  `z (J e z) ⋯`; the way from there to the next home is for counts only.
* `start_once`: `loop` starts from `home home`, in which the item, so `a` and `n`, is written twice; `S (S S h) (S S h) item` leads there in one step, with the item
  written once.
* `exit_le`, `exit_zero`: with `1 ≤ a ≤ n`, `u` comes to the head at step `4 n + 8 a + 5`, and the top entry still contains the whole of `z`, in the base
  of `ls c (q e z) (n - a)`; with `a = 0` at step `4 n + 6`, with `V` itself on top.
* `spend_le`, `spend_gt`: `S S g C z` with `z = ls d (β D) m`: the exit `u` at step `8 a + 1` if `1 ≤ a ≤ m`, the exit `β D ⋯` at step `8 m + 5` if `a > m`.

**What this is not.**  The verdict of a RACE-ROUND (`a > n` or not) is fixed by the kept item `y`, which no round changes: it is the same in
every round.  So there is no loop here that stops by itself: for `a > n` it runs for ever, for `a ≤ n` it leaves in the first round.  SPEND uses
up the count it reads.  The verdict does not depend on `z` at all (here the verdict is the race outcome, `a > n` or not): `back` and `exit_le` hold for EVERY term `z` in the place of the count.

**What is kept.**  For `a > n` the next round has the same home, with the same item, and the count one larger.  What is left of the racer `ls c u a`
is somewhere in the entries below, which the theorems do not describe (`∃ s r'`): nothing says that the difference `a - n` is kept or can be used.  For `1 ≤ a ≤ n`
the entry on top, `S (ls c (q e z) (n - a)) X`, contains `n - a` and `z` as subterms; no theorem says that `u` can get them out.  Nothing is said about universality.
-/

namespace RaceRound
open S10 ParityReader ParityStack SteeredLoop SelfCount

/-! ## STATE -/

/-- The program that runs a count on its successor and has a kept item as its first argument. -/
def t (e : Term) : Term := S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ e))

/-- **TURN**, for any code `e`. -/
theorem state_turn (e y z : Term) : Hd 5 (t e ⬝ y ⬝ z) (z ⬝ (J e ⬝ z) ⬝ (e ⬝ z ⬝ (J e ⬝ z)) ⬝ (y ⬝ z)) := .of_runH rfl

/-- One round of STATE. -/
theorem state_round (e y : Term) (k : Nat) (r : List Term) : ∃ r',
    Hd (6 * k + 5) (on (t e ⬝ y ⬝ nm e (t e ⬝ y) k) r) (on (t e ⬝ y ⬝ nm e (t e ⬝ y) (k + 1)) r') := by
  obtain ⟨s', r', h⟩ := pass e (t e ⬝ y) e (nm e (t e ⬝ y) k) k (e ⬝ nm e (t e ⬝ y) k ⬝ (J e ⬝ nm e (t e ⬝ y) k))
    ((y ⬝ nm e (t e ⬝ y) k) :: r)
  exact ⟨s' :: r', (((state_turn e y _).apps r).trans h).cast (by omega)⟩

/-- **The loop of STATE**: the kept item `y` is the same term in every round, the count grows by one, and `y` is any term. -/
theorem state_loop (e y : Term) (r : List Term) : ∀ k : Nat, ∃ r',
    Hd (k * (3 * k + 8)) (on (t e ⬝ y ⬝ (J e ⬝ (t e ⬝ y))) r) (on (t e ⬝ y ⬝ nm e (t e ⬝ y) (k + 1)) r')
  | 0 => ⟨r, Hd.cast (.refl _) (Nat.zero_mul _).symm⟩
  | k + 1 => by
    obtain ⟨r₁, h1⟩ := state_loop e y r k
    obtain ⟨r', h2⟩ := state_round e y (k + 1) r₁
    refine ⟨r', (h1.trans h2).cast ?_⟩
    rw [show 3 * (k + 1) + 8 = (3 * k + 8) + 3 by omega, Nat.add_mul, Nat.mul_add k (3 * k + 8) 3]
    omega

/-- The instance of §112. -/
theorem state_loop_S (y : Term) (k : Nat) : ∃ r', Hd (k * (3 * k + 8))
    (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S)) ⬝ y ⬝ (J S ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S)) ⬝ y)) ⬝ S)
    (on (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S)) ⬝ y ⬝ nm S (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S)) ⬝ y) (k + 1)) r') := state_loop S y [S] k

/-! ## The letters of RACE-ROUND -/

/-- The race letter. -/
def l (c N : Term) : Term := J c ⬝ (S ⬝ N)

/-- `n` race letters on the base `b`. -/
def ls (c b : Term) : Nat → Term
  | 0 => b
  | n + 1 => l c (ls c b n)

theorem ls_shift (c b : Term) : ∀ n, ls c (l c b) n = ls c b (n + 1)
  | 0 => rfl
  | n + 1 => congrArg (l c) (ls_shift c b n)

/-- The letter that puts `A` on its visitor. -/
def U (A M : Term) : Term := S ⬝ (S ⬝ M) ⬝ A

theorem l_rule (c N v : Term) : Hd 3 (l c N ⬝ v) (v ⬝ (S ⬝ N ⬝ v) ⬝ (c ⬝ v ⬝ (S ⬝ N ⬝ v))) := .of_runH rfl
theorem U_rule (A M x : Term) : Hd 2 (U A M ⬝ x) (M ⬝ (A ⬝ x) ⬝ (x ⬝ (A ⬝ x))) := .of_runH rfl
theorem SS_rule (g C V : Term) : Hd 2 (S ⬝ S ⬝ g ⬝ C ⬝ V) (C ⬝ V ⬝ (g ⬝ C ⬝ V)) := .of_runH rfl

/-! ## The writer -/

/-- The writer of `n` race letters, with the base `B`. -/
def wr (c B : Term) : Nat → Term
  | 0 => B
  | n + 1 => U S (U (J c) (wr c B n))

/-- **The writer.** -/
theorem write (c B : Term) : ∀ (n : Nat) (x : Term) (r : List Term), ∃ r', Hd (4 * n) (on (wr c B n ⬝ x) r) (on (B ⬝ ls c x n) r')
  | 0, _, r => ⟨r, .refl _⟩
  | n + 1, x, r => by
    have h1 := (U_rule S (U (J c) (wr c B n)) x).apps r
    have h2 := (U_rule (J c) (wr c B n) (S ⬝ x)).apps ((x ⬝ (S ⬝ x)) :: r)
    obtain ⟨r', h3⟩ := write c B n (l c x) ((S ⬝ x ⬝ (J c ⬝ (S ⬝ x))) :: (x ⬝ (S ⬝ x)) :: r)
    rw [ls_shift] at h3
    exact ⟨r', ((h1.trans h2).trans h3).cast (by omega)⟩

/-- The kept item: the writer, with the racer `ls c u a` in its base. -/
def item (c e g u : Term) (a n : Nat) : Term := U (q e) (wr c (S ⬝ S ⬝ g ⬝ ls c u a) n)

/-- The item writes the number `n` on the whole of its visitor. -/
theorem item_rule (c e g u : Term) (a n : Nat) (z : Term) (r : List Term) : ∃ r',
    Hd (4 * n + 2) (on (item c e g u a n ⬝ z) r) (on (S ⬝ S ⬝ g ⬝ ls c u a ⬝ ls c (q e ⬝ z) n) r') := by
  obtain ⟨r', h⟩ := write c (S ⬝ S ⬝ g ⬝ ls c u a) n (q e ⬝ z) ((z ⬝ (q e ⬝ z)) :: r)
  exact ⟨r', (((U_rule (q e) _ z).apps r).trans h).cast (by omega)⟩

/-! ## The race -/

/-- The first two letters. -/
theorem first (c d N M : Term) (r : List Term) : ∃ X r', Hd 7 (on (l c N ⬝ l d M) r) (on (N ⬝ (S ⬝ M ⬝ X)) r') := by
  have h : ∃ X x y z, Hd 7 (l c N ⬝ l d M) (N ⬝ (S ⬝ M ⬝ X) ⬝ x ⬝ y ⬝ z) := ⟨_, _, _, _, .of_runH rfl⟩
  obtain ⟨X, x, y, z, h⟩ := h
  exact ⟨X, x :: y :: z :: r, h.apps r⟩

/-- Two letters later on. -/
theorem two (c d N M X : Term) (r : List Term) : ∃ X' r', Hd 8 (on (l c N ⬝ (S ⬝ l d M ⬝ X)) r) (on (N ⬝ (S ⬝ M ⬝ X')) r') := by
  have h : ∃ X' x y z w, Hd 8 (l c N ⬝ (S ⬝ l d M ⬝ X)) (N ⬝ (S ⬝ M ⬝ X') ⬝ x ⬝ y ⬝ z ⬝ w) := ⟨_, _, _, _, _, .of_runH rfl⟩
  obtain ⟨X', x, y, z, w, h⟩ := h
  exact ⟨X', x :: y :: z :: w :: r, h.apps r⟩

theorem later_le (c d u w : Term) (m : Nat) : ∀ (a : Nat) (X : Term) (r : List Term), ∃ X' r',
    Hd (8 * a) (on (ls c u a ⬝ (S ⬝ ls d w (m + a) ⬝ X)) r) (on (u ⬝ (S ⬝ ls d w m ⬝ X')) r')
  | 0, X, r => ⟨X, r, .refl _⟩
  | a + 1, X, r => by
    obtain ⟨X₁, r₁, h1⟩ := two c d (ls c u a) (ls d w (m + a)) X r
    obtain ⟨X', r', h2⟩ := later_le c d u w m a X₁ r₁
    exact ⟨X', r', (h1.trans h2).cast (by omega)⟩

theorem later_gt (c d u w : Term) (i : Nat) : ∀ (n : Nat) (X : Term) (r : List Term), ∃ s r',
    Hd (8 * n + 4) (on (ls c u (i + 1 + n) ⬝ (S ⬝ ls d w n ⬝ X)) r) (on w (s :: r'))
  | 0, X, r => by
    have h : ∃ s x y, Hd 4 (l c (ls c u i) ⬝ (S ⬝ w ⬝ X)) (w ⬝ s ⬝ x ⬝ y) := ⟨_, _, _, .of_runH rfl⟩
    obtain ⟨s, x, y, h⟩ := h
    exact ⟨s, x :: y :: r, h.apps r⟩
  | n + 1, X, r => by
    obtain ⟨X₁, r₁, h1⟩ := two c d (ls c u (i + 1 + n)) (ls d w n) X r
    obtain ⟨s, r', h2⟩ := later_gt c d u w i n X₁ r₁
    exact ⟨s, r', (h1.trans h2).cast (by omega)⟩

/-- **The race, `1 ≤ a ≤ n`**: the base of the first number comes to the head; on top is what is left of the second one. -/
theorem race_le (c d u w : Term) {a n : Nat} (h1 : 1 ≤ a) (h : a ≤ n) (r : List Term) : ∃ X r',
    Hd (8 * a - 1) (on (ls c u a ⬝ ls d w n) r) (on (u ⬝ (S ⬝ ls d w (n - a) ⬝ X)) r') := by
  obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + i + 1 := ⟨n - (i + 1), by omega⟩
  obtain ⟨X₁, r₁, h2⟩ := first c d (ls c u i) (ls d w (m + i)) r
  obtain ⟨X, r', h3⟩ := later_le c d u w m i X₁ r₁
  rw [show m + i + 1 - (i + 1) = m by omega]
  exact ⟨X, r', (h2.trans h3).cast (by omega)⟩

/-- **The race, `a > n`**: the base of the second number comes to the head, with at least one entry. -/
theorem race_gt (c d u w : Term) {a n : Nat} (h : n < a) (r : List Term) : ∃ s r',
    Hd (8 * n + 3) (on (ls c u a ⬝ ls d w n) r) (on w (s :: r')) := by
  cases n with
  | zero =>
    obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
    exact ⟨_, _ :: r, (l_rule c (ls c u i) w).apps r⟩
  | succ n =>
    obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 + n + 1 := ⟨a - n - 2, by omega⟩
    obtain ⟨X₁, r₁, h2⟩ := first c d (ls c u (i + 1 + n)) (ls d w n) r
    obtain ⟨s, r', h3⟩ := later_gt c d u w i n X₁ r₁
    exact ⟨s, r', (h2.trans h3).cast (by omega)⟩

/-! ## The round -/

/-- From the home `S S h` on the item and any `z` to the race. -/
theorem to_race (c e g h u : Term) (a n : Nat) (z : Term) (r : List Term) : ∃ r',
    Hd (4 * n + 6) (on (S ⬝ S ⬝ h ⬝ item c e g u a n ⬝ z) r) (on (ls c u a ⬝ ls c (q e ⬝ z) n) r') := by
  have h1 := (SS_rule h (item c e g u a n) z).apps r
  obtain ⟨r₁, h2⟩ := item_rule c e g u a n z ((h ⬝ item c e g u a n ⬝ z) :: r)
  have h3 := (SS_rule g (ls c u a) (ls c (q e ⬝ z) n)).apps r₁
  exact ⟨_ :: r₁, ((h1.trans h2).trans h3).cast (by omega)⟩

/-- The home with its kept item; it is the base of the count. -/
def home (c e g h u : Term) (a n : Nat) : Term := S ⬝ S ⬝ h ⬝ item c e g u a n

/-- For `a > n` and any `z`, the race leads to `z` on its own successor. -/
theorem back (c e g h u : Term) {a n : Nat} (ha : n < a) (z : Term) (r : List Term) : ∃ s r',
    Hd (12 * n + 13) (on (home c e g h u a n ⬝ z) r) (on (z ⬝ (J e ⬝ z)) (s :: r')) := by
  obtain ⟨r₁, h1⟩ := to_race c e g h u a n z r
  obtain ⟨s, r₂, h2⟩ := race_gt c c u (q e ⬝ z) ha r₁
  exact ⟨s, _ :: r₂, ((h1.trans h2).trans ((turn e z s).apps r₂)).cast (by omega)⟩

/-- **One round with its race**, `a > n`: from the home to the race of `a` letters against `n`, the second number written on the count; and from there to
the same home with the same item, and the count one larger. -/
theorem round_race (c e g h u : Term) {a n : Nat} (ha : n < a) (k : Nat) (r : List Term) : ∃ r₁ r',
    Hd (4 * n + 6) (on (home c e g h u a n ⬝ nm e (home c e g h u a n) k) r) (on (ls c u a ⬝ ls c (q e ⬝ nm e (home c e g h u a n) k) n) r₁) ∧
    Hd (8 * n + 7 + 6 * k) (on (ls c u a ⬝ ls c (q e ⬝ nm e (home c e g h u a n) k) n) r₁) (on (home c e g h u a n ⬝ nm e (home c e g h u a n) (k + 1)) r') := by
  obtain ⟨r₁, h1⟩ := to_race c e g h u a n (nm e (home c e g h u a n) k) r
  obtain ⟨s, r₂, h2⟩ := race_gt c c u (q e ⬝ nm e (home c e g h u a n) k) ha r₁
  have h3 : ∃ s' r₃, Hd (8 * n + 7) (on (ls c u a ⬝ ls c (q e ⬝ nm e (home c e g h u a n) k) n) r₁)
      (on (nm e (home c e g h u a n) k ⬝ (J e ⬝ nm e (home c e g h u a n) k)) (s' :: r₃)) :=
    ⟨s, _ :: r₂, (h2.trans ((turn e _ s).apps r₂)).cast (by omega)⟩
  obtain ⟨s₃, r₃, h3⟩ := h3
  obtain ⟨s', r', h4⟩ := pass e (home c e g h u a n) e (nm e (home c e g h u a n) k) k s₃ r₃
  exact ⟨r₁, s' :: r', h1, h3.trans h4⟩

/-- **One round of RACE-ROUND**, `a > n`: the same home with the same item, and the count one larger. -/
theorem round (c e g h u : Term) {a n : Nat} (ha : n < a) (k : Nat) (r : List Term) : ∃ r',
    Hd (12 * n + 13 + 6 * k) (on (home c e g h u a n ⬝ nm e (home c e g h u a n) k) r)
      (on (home c e g h u a n ⬝ nm e (home c e g h u a n) (k + 1)) r') := by
  obtain ⟨_, r', h1, h2⟩ := round_race c e g h u ha k r
  exact ⟨r', (h1.trans h2).cast (by omega)⟩

/-- A start in which the item, so `a` and `n`, is written once. -/
theorem start_once (c e g h u : Term) (a n : Nat) (r : List Term) :
    Hd 1 (on (S ⬝ (S ⬝ S ⬝ h) ⬝ (S ⬝ S ⬝ h) ⬝ item c e g u a n) r) (on (home c e g h u a n ⬝ home c e g h u a n) r) :=
  Hd.apps (.of_runH rfl : Hd 1 (S ⬝ (S ⬝ S ⬝ h) ⬝ (S ⬝ S ⬝ h) ⬝ item c e g u a n) (home c e g h u a n ⬝ home c e g h u a n)) r

/-- **The loop of RACE-ROUND**, `a > n`. -/
theorem loop (c e g h u : Term) {a n : Nat} (ha : n < a) (r : List Term) : ∀ k : Nat, ∃ r',
    Hd (k * (3 * k + 12 * n + 10)) (on (home c e g h u a n ⬝ home c e g h u a n) r)
      (on (home c e g h u a n ⬝ nm e (home c e g h u a n) k) r')
  | 0 => ⟨r, Hd.cast (.refl _) (Nat.zero_mul _).symm⟩
  | k + 1 => by
    obtain ⟨r₁, h1⟩ := loop c e g h u ha r k
    obtain ⟨r', h2⟩ := round c e g h u ha k r₁
    refine ⟨r', (h1.trans h2).cast ?_⟩
    rw [show 3 * (k + 1) + 12 * n + 10 = (3 * k + 12 * n + 10) + 3 by omega, Nat.add_mul, Nat.mul_add k (3 * k + 12 * n + 10) 3]
    omega

/-- For `a > n` it runs for ever. -/
theorem loop_endless (c e g h u : Term) {a n : Nat} (ha : n < a) (r : List Term) :
    Race.Endless (on (home c e g h u a n ⬝ home c e g h u a n) r) := by
  intro j
  obtain ⟨r', h⟩ := loop c e g h u ha r (j + 1)
  exact h.iter.2 j (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_mul_of_pos_right _ (by omega)))

/-- **The exit, `1 ≤ a ≤ n`**, for any `z`: the top entry holds the whole of `z`, under `q e` in the base of the number `n - a`. -/
theorem exit_le (c e g h u : Term) {a n : Nat} (h1 : 1 ≤ a) (ha : a ≤ n) (z : Term) (r : List Term) : ∃ X r',
    Hd (4 * n + 8 * a + 5) (on (home c e g h u a n ⬝ z) r) (on (u ⬝ (S ⬝ ls c (q e ⬝ z) (n - a) ⬝ X)) r') := by
  obtain ⟨r₁, h2⟩ := to_race c e g h u a n z r
  obtain ⟨X, r', h3⟩ := race_le c c u (q e ⬝ z) h1 ha r₁
  exact ⟨X, r', (h2.trans h3).cast (by omega)⟩

/-- The exit for `a = 0`. -/
theorem exit_zero (c e g h u : Term) (n : Nat) (z : Term) (r : List Term) : ∃ r',
    Hd (4 * n + 6) (on (home c e g h u 0 n ⬝ z) r) (on (u ⬝ ls c (q e ⬝ z) n) r') := to_race c e g h u 0 n z r

/-! ## SPEND -/

/-- **SPEND, `1 ≤ a ≤ m`.** -/
theorem spend_le (c d g u β D : Term) {a m : Nat} (h1 : 1 ≤ a) (h : a ≤ m) (r : List Term) : ∃ X r',
    Hd (8 * a + 1) (on (S ⬝ S ⬝ g ⬝ ls c u a ⬝ ls d (β ⬝ D) m) r) (on (u ⬝ (S ⬝ ls d (β ⬝ D) (m - a) ⬝ X)) r') := by
  obtain ⟨X, r', h2⟩ := race_le c d u (β ⬝ D) h1 h ((g ⬝ ls c u a ⬝ ls d (β ⬝ D) m) :: r)
  exact ⟨X, r', (((SS_rule g _ _).apps r).trans h2).cast (by omega)⟩

/-- **SPEND, `a > m`**: the older state `D` comes back whole. -/
theorem spend_gt (c d g u β D : Term) {a m : Nat} (h : m < a) (r : List Term) : ∃ s r',
    Hd (8 * m + 5) (on (S ⬝ S ⬝ g ⬝ ls c u a ⬝ ls d (β ⬝ D) m) r) (on (β ⬝ D) (s :: r')) := by
  obtain ⟨s, r', h2⟩ := race_gt c d u (β ⬝ D) h ((g ⬝ ls c u a ⬝ ls d (β ⬝ D) m) :: r)
  exact ⟨s, r', (((SS_rule g _ _).apps r).trans h2).cast (by omega)⟩

end RaceRound
