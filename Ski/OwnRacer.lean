import Ski.TwoSides
open Term HnfS

/-!
# A number that writes its own racer, a comparison that keeps the number, and a letter with two modes (UNIV-P4-FEEDBACK §129–§132)

Notes: `notes/UNIV-P4-FEEDBACK.md` §129–§132; `notes/checks/univ/fb158_racer.py`, `fb159_twomode.py`, `fb160_raceloop.py`.

**Setting.**  Plain head reduction; `Hd n t t'`: `n` head steps from `t` to `t'`; `on t r` is `t` applied to the list `r`.  `J e = S (S S e)`, `ls c u a` is `a` race letters `l c N = J c (S N)` on `u`
(`RaceRound`), `g` is the opener of `OpenLetter`.  `word F b n` is `n` letters `F` on `b`.  Parts written as variables are arbitrary terms.

* **WRITE** (`write1`, `write`): `wl N = S (S g) (J N)`, `10` leaves besides `N`.  `wl N A` goes to `N (S (J N A)) ⋯` in `13` steps.  So `word wl b n` on `A` goes to `b (wrote wl b n A) ⋯` in `13 n` steps, where
  `wrote` puts one letter `S (J N ·)` on `A` for each letter that is read, with the rest `N` of the number as its code.
* **What is written is a racer** (`Rac t n M`: `M` is `n` letters `S (J ν ·)` on `t`, with any codes).  The base is `bs c u a = S (S (ls c u a)) tau`, `tau = S S (S S)`.  `base_le`, `base_gt`: run on a written word with `n ≥ 1`
  letters on `t`, it comes to `u` if `1 ≤ a ≤ n` and to `t` if `n < a`.
* **COMPARE** (`compare_lt`, `compare_ge`), for `E = word wl (bs c u a) m`, `m ≥ 1`, and every `t`: for `m < a`, `E t` comes to `t` at step `21 m + 9`; for `1 ≤ a ≤ m` it comes to `u` at step `13 m + 8 a + 6`, with what is left
  of the written word on top.  `keeps`: with `t = f E` the number `E` is whole and literal after the comparison.  `compare_zero`: for `m = 0 < a` it is `t` at step `7`; `compare_none`: for `a = 0` it is `u` at step `13 m + 2`.
* **A bounded loop in which the number and the verdict change** (`G_rule`, `rounds`, `stops_at`, `runs_out`): `G f E` goes to `wl E (f (wl E)) ⋯` in `10` steps.  `gk f K` is `K` programs `G`, one in the other, on `f`.  On the base it
  counts `1, 2, 3, …`, and compares each number with `a`.  If `K ≥ a ≥ 1`, it comes to `u` in round `a`, after `a - 1` rounds that went the other way, at step `21 a (a + 1) / 2 + 19 a - 3`; the argument of `u` holds the
  number `a` and the rest of the program, both whole.  If `K < a`, it comes to `f` on the number `K`, whole, at
  step `21 K (K + 1) / 2 + 19 K`.
* **A loop with a race in every round** (`race_round`, `race_exit`): `A (x j) E` with the loop program `A` of `BranchReturn`.  For `1 ≤ m < a` round `j` takes `21 m + 14 + j (21 m + 13)` steps and `E` comes back literally; for `1 ≤ a ≤ m`
  `u` comes to the head at step `13 m + 8 a + 11` from `A A E`.
* **The verdict** (`cmp_hits`, `cmp_stops`): the terms `Cmp m a = A A (word wl (bs S K a) m)` have exactly one `K` (`cmp_SK`, `cmp_oneK`) and `10 m + 5 a + 17` leaves.  With `K` an inert marker, the run of `Cmp m a` stops if and only if
  `a ≤ m`, for all `m` and `a`, `0` included; otherwise it is endless.  This is not new, neither as a set (`Race.marker_iff`) nor in the way the run decides: the kept item of `RaceRound` is a number that writes its own racer, one race letter for each letter read, with the bound in its base; it is whole again and
  raced again in every round, and that loop has the same verdict (`old_iff`).  New is the letter: a program can put `wl` on a number it does not know (`G_rule`), and the code of each letter written is the rest of the number, literally.
  The letters of `RaceRound`, `U S (U (J c) N)`, have fixed terms to the right of `N`.
* **A letter with two modes**: `lam N = J (wl N) N`; the code is the writer on the rest, so `N` stands in the letter twice.
  `pass`: a visitor `J e M` is handed to the base whole, in `6` steps for each letter.  This includes a longer number of the same kind (`pass_self`).
  `lam_write`: a visitor `S (J ν M)` gets one race letter more for each letter that is read, in `20` steps, literally.
  `lam_le`, `lam_gt`: with the base `bs c u a`, what is written then races as the number `m + 1`: `u` at step `20 m + 8 a + 6` if `1 ≤ a ≤ m + 1`, `M` at step `28 m + 17` if `m + 1 < a`.
* **A base that tells the modes apart** (`two_pass`, `two_race`): `two ρ h = J ρ h` hands a first-taker `J e M` to `h` in `6` steps, and a written word `S (J ν M)` to `ρ` in `7`.  `Ln_lt`, `Ln_ge`: with `ρ = bs c u a` and `h = G f`, the program
  `G f` on the whole number `z` of `m` letters `lam` comes to `f (wl z)` if `m + 1 < a`, and to `u` if `1 ≤ a ≤ m + 1`.

**What this is not.**  There is no endless loop here in which the number changes: in `race_round` the number, and so the verdict, is the same in every round, and in `rounds` the number of rounds is bounded by the `K` that is written out in the program.
`Ski/SelfStop.lean` has rounds that are selected by the number from a list of copies in the base, which stays whole; there too each copy serves at most one round.  `RightRank.price` does not say that such rounds must be written out: it is about arguments `S^k(N)` with `N` inert, and here the number is run in every round.  For
an inert number and letters `wl` a bound of the same kind is claimed in §132 of the notes, without a written proof.  The letters `lam` are given: no program here makes `lam z`, or a term that acts like it in both modes, from a number `z`; `Ln_lt` ends with a letter `wl` on `z`, not `lam`.
(`Ski/OneUnknown.lean`: the literal `lam N` cannot be made from an inert `N`.)  `Rac` says nothing about the codes of the letters.  Steps say when a term
stands at the head, not that it does so for the first time, unless the term is an atom.  Nothing is said about universality.
-/

namespace OwnRacer
open S10 ParityStack SteeredLoop RaceRound OpenLetter BranchReturn
open Travel (cc)
open ParityReader (hdK)
open HeadTypes (Hits)

/-! ## WRITE -/

/-- The letter that writes: its code is the rest of the number. -/
def wl (N : Term) : Term := S ⬝ (S ⬝ g) ⬝ J N

/-- `n` letters `F` on `b`. -/
def word (F : Term → Term) (b : Term) : Nat → Term
  | 0 => b
  | n + 1 => F (word F b n)

/-- What `n` letters that write make of `A`: for each letter read, one letter `S (J N ·)` with the rest `N` as its code. -/
def wrote (F : Term → Term) (b : Term) : Nat → Term → Term
  | 0, B => B
  | n + 1, B => wrote F b n (S ⬝ (J (word F b n) ⬝ B))

/-- **WRITE**, one letter, for all terms. -/
theorem write1 (N A : Term) (r : List Term) : ∃ r', Hd 13 (on (wl N ⬝ A) r) (on (N ⬝ (S ⬝ (J N ⬝ A))) r') := by
  have h : ∃ a b c d e f, Hd 13 (wl N ⬝ A) (N ⬝ (S ⬝ (J N ⬝ A)) ⬝ a ⬝ b ⬝ c ⬝ d ⬝ e ⬝ f) := ⟨_, _, _, _, _, _, .of_runH rfl⟩
  obtain ⟨a, b, c, d, e, f, h⟩ := h
  exact ⟨a :: b :: c :: d :: e :: f :: r, h.apps r⟩

/-- **WRITE**, the whole number. -/
theorem write (b : Term) : ∀ (n : Nat) (A : Term) (r : List Term), ∃ r', Hd (13 * n) (on (word wl b n ⬝ A) r) (on (b ⬝ wrote wl b n A) r')
  | 0, _, r => ⟨r, .refl _⟩
  | n + 1, B, r =>
    let ⟨r₁, h1⟩ := write1 (word wl b n) B r
    let ⟨r', h2⟩ := write b n (S ⬝ (J (word wl b n) ⬝ B)) r₁
    ⟨r', (h1.trans h2).cast (by omega)⟩

/-! ## The race of a written word -/

/-- `M` is `n` written letters, with any codes, on `t`. -/
inductive Rac (t : Term) : Nat → Term → Prop
  | zero : Rac t 0 t
  | succ {n : Nat} {M : Term} (ν : Term) : Rac t n M → Rac t (n + 1) (S ⬝ (J ν ⬝ M))

theorem Rac.wrote {t : Term} (F : Term → Term) (b : Term) : ∀ (n : Nat) {k : Nat} {M : Term}, Rac t k M → Rac t (k + n) (wrote F b n M)
  | 0, _, _, h => h
  | n + 1, k, _, h => by
    have := Rac.wrote F b n (.succ (word F b n) h)
    rwa [show k + 1 + n = k + (n + 1) by omega] at this

def tau : Term := S ⬝ S ⬝ (S ⬝ S)
/-- The base that races the number `a` on `u` against what it is run on. -/
def bs (c u : Term) (a : Nat) : Term := S ⬝ (S ⬝ ls c u a) ⬝ tau

theorem bs_rule (c u : Term) (a : Nat) (A : Term) : Hd 2 (bs c u a ⬝ A) (ls c u a ⬝ (tau ⬝ A) ⬝ (A ⬝ (tau ⬝ A))) := .of_runH rfl

/-- The first two letters. -/
theorem first (c N ν M : Term) (r : List Term) : ∃ X r', Hd 12 (on (l c N ⬝ (tau ⬝ (S ⬝ (J ν ⬝ M)))) r) (on (N ⬝ (M ⬝ X)) r') := by
  have h : ∃ X a b c' d e, Hd 12 (l c N ⬝ (tau ⬝ (S ⬝ (J ν ⬝ M)))) (N ⬝ (M ⬝ X) ⬝ a ⬝ b ⬝ c' ⬝ d ⬝ e) := ⟨_, _, _, _, _, _, .of_runH rfl⟩
  obtain ⟨X, a, b, c', d, e, h⟩ := h
  exact ⟨X, a :: b :: c' :: d :: e :: r, h.apps r⟩

/-- Two letters later on. -/
theorem later (c N ν M X : Term) (r : List Term) : ∃ X' r', Hd 8 (on (l c N ⬝ (S ⬝ (J ν ⬝ M) ⬝ X)) r) (on (N ⬝ (M ⬝ X')) r') := by
  have h : ∃ X' a b c' d, Hd 8 (l c N ⬝ (S ⬝ (J ν ⬝ M) ⬝ X)) (N ⬝ (M ⬝ X') ⬝ a ⬝ b ⬝ c' ⬝ d) := ⟨_, _, _, _, _, .of_runH rfl⟩
  obtain ⟨X', a, b, c', d, h⟩ := h
  exact ⟨X', a :: b :: c' :: d :: r, h.apps r⟩

theorem later_le (c u t : Term) (k : Nat) : ∀ (a : Nat) {M : Term}, Rac t (k + a) M → ∀ (X : Term) (r : List Term), ∃ M' X' r', Rac t k M' ∧
    Hd (8 * a) (on (ls c u a ⬝ (M ⬝ X)) r) (on (u ⬝ (M' ⬝ X')) r')
  | 0, M, hM, X, r => ⟨M, X, r, hM, .refl _⟩
  | a + 1, _, .succ ν hM, X, r =>
    let ⟨X₁, r₁, h1⟩ := later c (ls c u a) ν _ X r
    let ⟨M', X', r', h, h2⟩ := later_le c u t k a hM X₁ r₁
    ⟨M', X', r', h, (h1.trans h2).cast (by omega)⟩

theorem later_gt (c u t : Term) (i : Nat) : ∀ (n : Nat) {M : Term}, Rac t n M → ∀ (X : Term) (r : List Term), ∃ s r',
    Hd (8 * n + 3) (on (ls c u (i + 1 + n) ⬝ (M ⬝ X)) r) (on t (s :: r'))
  | 0, _, .zero, X, r => ⟨X, _ :: _ :: r, (l_rule c (ls c u i) (t ⬝ X)).apps r⟩
  | n + 1, _, .succ ν hM, X, r =>
    let ⟨X₁, r₁, h1⟩ := later c (ls c u (i + 1 + n)) ν _ X r
    let ⟨s, r', h2⟩ := later_gt c u t i n hM X₁ r₁
    ⟨s, r', (h1.trans h2).cast (by omega)⟩

/-- **The base on a written word, `1 ≤ a ≤ n`**: `u` comes to the head, with the last `n - a` letters on top. -/
theorem base_le (c u t : Term) {a n : Nat} (h1 : 1 ≤ a) (h : a ≤ n) {A : Term} (hA : Rac t n A) (r : List Term) : ∃ M X r', Rac t (n - a) M ∧
    Hd (8 * a + 6) (on (bs c u a ⬝ A) r) (on (u ⬝ (M ⬝ X)) r') := by
  obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + i + 1 := ⟨n - (i + 1), by omega⟩
  cases hA with
  | succ ν hM =>
    obtain ⟨X₁, r₁, h2⟩ := first c (ls c u i) ν _ ((S ⬝ (J ν ⬝ _) ⬝ (tau ⬝ (S ⬝ (J ν ⬝ _)))) :: r)
    obtain ⟨M, X, r', hM', h3⟩ := later_le c u t k i hM X₁ r₁
    rw [show k + i + 1 - (i + 1) = k by omega]
    exact ⟨M, X, r', hM', ((((bs_rule c u (i + 1) _).apps r).trans h2).trans h3).cast (by omega)⟩

/-- **The base on a written word, `1 ≤ n < a`**: the bottom `t` comes to the head. -/
theorem base_gt (c u t : Term) {a n : Nat} (h1 : 1 ≤ n) (h : n < a) {A : Term} (hA : Rac t n A) (r : List Term) : ∃ s r',
    Hd (8 * n + 9) (on (bs c u a ⬝ A) r) (on t (s :: r')) := by
  obtain ⟨n, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 + n + 1 := ⟨a - n - 2, by omega⟩
  cases hA with
  | succ ν hM =>
    obtain ⟨X₁, r₁, h2⟩ := first c (ls c u (i + 1 + n)) ν _ ((S ⬝ (J ν ⬝ _) ⬝ (tau ⬝ (S ⬝ (J ν ⬝ _)))) :: r)
    obtain ⟨s, r', h3⟩ := later_gt c u t i n hM X₁ r₁
    exact ⟨s, r', ((((bs_rule c u (i + 1 + n + 1) _).apps r).trans h2).trans h3).cast (by omega)⟩

/-! ## COMPARE -/

/-- The number `m` with the bound `a` and the exit `u` in its base. -/
def En (c u : Term) (a m : Nat) : Term := word wl (bs c u a) m

/-- **COMPARE, `1 ≤ m < a`**: the argument `t` comes to the head. -/
theorem compare_lt (c u : Term) {a m : Nat} (h1 : 1 ≤ m) (h : m < a) (t : Term) (r : List Term) : ∃ s r', Hd (21 * m + 9) (on (En c u a m ⬝ t) r) (on t (s :: r')) := by
  obtain ⟨r₁, h2⟩ := write (bs c u a) m t r
  have hA := Rac.wrote wl (bs c u a) m (.zero (t := t))
  rw [Nat.zero_add] at hA
  obtain ⟨s, r', h3⟩ := base_gt c u t h1 h hA r₁
  exact ⟨s, r', (h2.trans h3).cast (by omega)⟩

/-- **COMPARE, `1 ≤ a ≤ m`**: the exit `u` comes to the head, with what is left of the written word. -/
theorem compare_ge (c u : Term) {a m : Nat} (h1 : 1 ≤ a) (h : a ≤ m) (t : Term) (r : List Term) : ∃ M X r', Rac t (m - a) M ∧
    Hd (13 * m + 8 * a + 6) (on (En c u a m ⬝ t) r) (on (u ⬝ (M ⬝ X)) r') := by
  obtain ⟨r₁, h2⟩ := write (bs c u a) m t r
  have hA := Rac.wrote wl (bs c u a) m (.zero (t := t))
  rw [Nat.zero_add] at hA
  obtain ⟨M, X, r', hM, h3⟩ := base_le c u t h1 h hA r₁
  exact ⟨M, X, r', hM, (h2.trans h3).cast (by omega)⟩

/-- The number is kept: `f` gets it whole. -/
theorem keeps (c u f : Term) {a m : Nat} (h1 : 1 ≤ m) (h : m < a) (r : List Term) : ∃ r', Hd (21 * m + 9) (on (En c u a m ⬝ (f ⬝ En c u a m)) r) (on (f ⬝ En c u a m) r') :=
  let ⟨_, _, e⟩ := compare_lt c u h1 h (f ⬝ En c u a m) r
  ⟨_, e⟩

/-- `m = 0 < a`. -/
theorem compare_zero (c u : Term) {a : Nat} (h : 0 < a) (t : Term) (r : List Term) : ∃ s r', Hd 7 (on (En c u a 0 ⬝ t) r) (on t (s :: r')) := by
  obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
  have e : ∃ s x y z, Hd 7 (bs c u (i + 1) ⬝ t) (t ⬝ s ⬝ x ⬝ y ⬝ z) := ⟨_, _, _, _, .of_runH rfl⟩
  obtain ⟨s, x, y, z, e⟩ := e
  exact ⟨s, x :: y :: z :: r, e.apps r⟩

/-- `a = 0`: no race. -/
theorem compare_none (c u : Term) (m : Nat) (t : Term) (r : List Term) : ∃ r', Hd (13 * m + 2) (on (En c u 0 m ⬝ t) r) (on (u ⬝ (tau ⬝ wrote wl (bs c u 0) m t)) r') := by
  obtain ⟨r₁, h⟩ := write (bs c u 0) m t r
  exact ⟨_ :: r₁, (h.trans ((bs_rule c u 0 _).apps r₁)).cast (by omega)⟩

/-! ## A bounded loop: the number and the verdict change -/

/-- The program that adds a letter, runs the new number, and keeps it for `f`. -/
def G (f : Term) : Term := U (S ⬝ S) (U S (U (S ⬝ (S ⬝ g)) (S ⬝ (S ⬝ (S ⬝ S)) ⬝ f)))

theorem G_rule (f E : Term) (r : List Term) : ∃ r', Hd 10 (on (G f ⬝ E) r) (on (wl E ⬝ (f ⬝ wl E)) r') := by
  have h : ∃ a b c d, Hd 10 (G f ⬝ E) (wl E ⬝ (f ⬝ wl E) ⬝ a ⬝ b ⬝ c ⬝ d) := ⟨_, _, _, _, .of_runH rfl⟩
  obtain ⟨a, b, c, d, h⟩ := h
  exact ⟨a :: b :: c :: d :: r, h.apps r⟩

/-- `K` rounds written out, then `f`. -/
def gk (f : Term) : Nat → Term
  | 0 => f
  | k + 1 => G (gk f k)

/-- **The first `i` rounds**, `i < a`: they all go to `f`'s side, and the number after them is `i`, literally. -/
theorem rounds (c u f : Term) (a : Nat) : ∀ (i k : Nat), i < a → ∀ r, ∃ r',
    Hd (21 * (i * (i + 1) / 2) + 19 * i) (on (gk f (k + i) ⬝ En c u a 0) r) (on (gk f k ⬝ En c u a i) r')
  | 0, _, _, r => ⟨r, .refl _⟩
  | i + 1, k, h, r => by
    obtain ⟨r₁, h1⟩ := rounds c u f a i (k + 1) (by omega) r
    obtain ⟨r₂, h2⟩ := G_rule (gk f k) (En c u a i) r₁
    obtain ⟨r₃, h3⟩ := keeps c u (gk f k) (m := i + 1) (by omega) h r₂
    rw [show k + (i + 1) = k + 1 + i by omega]
    refine ⟨r₃, ((h1.trans h2).trans h3).cast ?_⟩
    have := Register.tri_up i
    omega

/-- **`K < a`**: the program runs out; `f` gets the number `K` whole. -/
theorem runs_out (c u f : Term) {a K : Nat} (h : K < a) (r : List Term) : ∃ r', Hd (21 * (K * (K + 1) / 2) + 19 * K) (on (gk f K ⬝ En c u a 0) r) (on (f ⬝ En c u a K) r') := by
  have := rounds c u f a K 0 h r
  rw [Nat.zero_add] at this
  exact this

/-- **`1 ≤ a ≤ K`**, `K = k + a`: the exit `u` comes to the head in round `a`.  Its argument holds the number `a` and the program for the `k` rounds that are left, both whole. -/
theorem stops_at (c u f : Term) {a k : Nat} (h1 : 1 ≤ a) (r : List Term) : ∃ X r',
    Hd (21 * (a * (a + 1) / 2) + 19 * a - 3) (on (gk f (k + a) ⬝ En c u a 0) r) (on (u ⬝ (gk f k ⬝ En c u a a ⬝ X)) r') := by
  obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
  obtain ⟨r₁, e1⟩ := rounds c u f (i + 1) i (k + 1) (by omega) r
  obtain ⟨r₂, e2⟩ := G_rule (gk f k) (En c u (i + 1) i) r₁
  obtain ⟨M, X, r₃, hM, e3⟩ := compare_ge c u (m := i + 1) h1 (Nat.le_refl _) (gk f k ⬝ En c u (i + 1) (i + 1)) r₂
  rw [Nat.sub_self] at hM
  cases hM
  rw [show k + (i + 1) = k + 1 + i by omega]
  refine ⟨X, r₃, ((e1.trans e2).trans e3).cast ?_⟩
  have := Register.tri_up i
  omega

/-! ## The endless loop with a race in every round -/

theorem back (c u : Term) {a m : Nat} (h1 : 1 ≤ m) (h : m < a) : TwoSides.Back (21 * m + 9) (En c u a m) := fun t w r =>
  let ⟨_, _, e⟩ := compare_lt c u h1 h t (w :: r)
  ⟨_, e⟩
theorem back_zero (c u : Term) {a : Nat} (h : 0 < a) : TwoSides.Back 7 (En c u a 0) := fun t w r =>
  let ⟨_, _, e⟩ := compare_zero c u h t (w :: r)
  ⟨_, e⟩

/-- **A round of the loop**, `1 ≤ m < a`: the number is literal in every round. -/
theorem race_round (c u : Term) {a m : Nat} (h1 : 1 ≤ m) (h : m < a) (j : Nat) (r : List Term) : ∃ r',
    Hd (21 * m + 14 + j * (21 * m + 13)) (on (A ⬝ x j ⬝ En c u a m) r) (on (A ⬝ x (j + 1) ⬝ En c u a m) r') :=
  let ⟨r', e⟩ := TwoSides.round_any (back c u h1 h) j r
  ⟨r', e.cast (by rw [show 21 * m + 9 + 4 = 21 * m + 13 by omega]; omega)⟩

/-- **The exit**, `1 ≤ a ≤ m`, in the first round. -/
theorem race_exit (c u : Term) {a m : Nat} (h1 : 1 ≤ a) (h : a ≤ m) (r : List Term) : ∃ r', Hd (13 * m + 8 * a + 11) (on (A ⬝ A ⬝ En c u a m) r) (on u r') :=
  let ⟨M, X, r', _, e⟩ := compare_ge c u h1 h (A ⬝ (cc ⬝ A) ⬝ En c u a m) ((A ⬝ En c u a m ⬝ (A ⬝ (cc ⬝ A) ⬝ En c u a m)) :: r)
  ⟨(M ⬝ X) :: r', (((A_rule A (En c u a m)).apps r).trans e).cast (by omega)⟩

theorem race_endless (c u : Term) {a m : Nat} (h : m < a) (j : Nat) (r : List Term) : Race.Endless (on (A ⬝ x j ⬝ En c u a m) r) := by
  cases m with
  | zero => exact TwoSides.endless_any (back_zero c u h) j r
  | succ m => exact TwoSides.endless_any (back c u (by omega) h) j r

/-- The family over `S` and one `K`. -/
def Cmp (m a : Nat) : Term := A ⬝ A ⬝ En S K a m

theorem cmp_yes {m a : Nat} (h : a ≤ m) : ∃ N v, Hd N (Cmp m a) v ∧ hdK v = true := by
  cases a with
  | zero =>
    obtain ⟨r', e⟩ := compare_none S K m (A ⬝ (cc ⬝ A) ⬝ En S K 0 m) [A ⬝ En S K 0 m ⬝ (A ⬝ (cc ⬝ A) ⬝ En S K 0 m)]
    exact ⟨_, _, (A_rule A (En S K 0 m)).trans e, ReturnBase.hdK_eq r' (K ⬝ _)⟩
  | succ a =>
    obtain ⟨r', e⟩ := race_exit S K (a := a + 1) (by omega) h []
    exact ⟨_, _, e, ReturnBase.hdK_eq r' K⟩
theorem cmp_no {m a : Nat} (h : m < a) : Race.Endless (Cmp m a) := race_endless S K h 0 []

/-- **`K` comes to the head iff `a ≤ m`.** -/
theorem cmp_hits (m a : Nat) : Hits (Cmp m a) ↔ a ≤ m :=
  ⟨fun h => (Nat.lt_or_ge m a).elim (fun h' => (TwoSides.not_hits (cmp_no h') h).elim) id, cmp_yes⟩
/-- **The run stops iff `a ≤ m`**, with `K` inert. -/
theorem cmp_stops (m a : Nat) : Race.Stops (Cmp m a) ↔ a ≤ m :=
  ⟨fun h => (Nat.lt_or_ge m a).elim (fun h' => ((cmp_no h').not_stops h).elim) id, fun h => let ⟨N, v, e, hv⟩ := cmp_yes h; ⟨N, v, e, .inl hv⟩⟩

theorem pure_g : PureS g := by repeat constructor
theorem sk_ls {u : Term} (hu : Race.SK u) : ∀ a, Race.SK (ls S u a)
  | 0 => hu
  | a + 1 => .app (.app .S (.app (.app .S .S) .S)) (.app .S (sk_ls hu a))
theorem sk_En (a : Nat) : ∀ m, Race.SK (En S K a m)
  | 0 => .app (.app .S (.app .S (sk_ls .K a))) (.app (.app .S .S) (.app .S .S))
  | m + 1 => .app (.app .S (.app .S (.of_pure pure_g))) (.app .S (.app (.app .S .S) (sk_En a m)))
theorem cmp_SK (m a : Nat) : Race.SK (Cmp m a) :=
  have hA : Race.SK A := .app (.app .S (.app .S .S)) (.app .S .S)
  .app (.app hA hA) (sk_En a m)

theorem nK_ls (u : Term) : ∀ a, Race.nK (ls S u a) = Race.nK u
  | 0 => rfl
  | a + 1 => by show 0 + (0 + Race.nK (ls S u a)) = _; rw [nK_ls u a]; omega
theorem nK_En (a : Nat) : ∀ m, Race.nK (En S K a m) = 1
  | 0 => by show 0 + (0 + Race.nK (ls S K a)) + 0 = 1; rw [nK_ls]; rfl
  | m + 1 => by show 0 + (0 + (0 + Race.nK (En S K a m))) = 1; rw [nK_En a m]
theorem cmp_oneK (m a : Nat) : Race.nK (Cmp m a) = 1 := by show 0 + Race.nK (En S K a m) = 1; rw [nK_En]

theorem sz_ls (u : Term) : ∀ a, TransferLoop.sz (ls S u a) = 5 * a + TransferLoop.sz u
  | 0 => (Nat.zero_add _).symm
  | a + 1 => by show 4 + (1 + TransferLoop.sz (ls S u a)) = _; rw [sz_ls u a]; omega
theorem sz_En (a : Nat) : ∀ m, TransferLoop.sz (En S K a m) = 10 * m + 5 * a + 7
  | 0 => by show 1 + (1 + TransferLoop.sz (ls S K a)) + 4 = _; rw [sz_ls]; show 1 + (1 + (5 * a + 1)) + 4 = _; omega
  | m + 1 => by show 1 + (1 + 5) + (1 + (2 + TransferLoop.sz (En S K a m))) = _; rw [sz_En a m]; omega
theorem cmp_size (m a : Nat) : TransferLoop.sz (Cmp m a) = 10 * m + 5 * a + 17 := by show 5 + 5 + TransferLoop.sz (En S K a m) = _; rw [sz_En]; omega

/-! ## A letter with two modes -/

/-- The code is the writer on the rest. -/
def lam (N : Term) : Term := J (wl N) ⬝ N

/-- **PASS**: a first-taker comes to the base whole. -/
theorem pass (b e M : Term) : ∀ (n : Nat) (r : List Term), ∃ r', Hd (6 * n) (on (word lam b n ⬝ (J e ⬝ M)) r) (on (b ⬝ (J e ⬝ M)) r')
  | 0, r => ⟨r, .refl _⟩
  | n + 1, r => by
    have h : ∃ x y z, Hd 6 (lam (word lam b n) ⬝ (J e ⬝ M)) (word lam b n ⬝ (J e ⬝ M) ⬝ x ⬝ y ⬝ z) := ⟨_, _, _, .of_runH rfl⟩
    obtain ⟨x, y, z, h⟩ := h
    obtain ⟨r', h2⟩ := pass b e M n (x :: y :: z :: r)
    exact ⟨r', ((h.apps r).trans h2).cast (by omega)⟩

/-- A number passes any number of the same kind with at least one letter; `k = n` is its own successor. -/
theorem pass_self (b : Term) (n k : Nat) (r : List Term) : ∃ r', Hd (6 * n) (on (word lam b n ⬝ word lam b (k + 1)) r) (on (b ⬝ word lam b (k + 1)) r') := pass b _ _ n r

theorem lam_write1 (N ν M : Term) (r : List Term) : ∃ r', Hd 20 (on (lam N ⬝ (S ⬝ (J ν ⬝ M))) r) (on (N ⬝ (S ⬝ (J N ⬝ (S ⬝ (J ν ⬝ M))))) r') := by
  have h : ∃ x y z w, Hd 7 (lam N ⬝ (S ⬝ (J ν ⬝ M))) (wl N ⬝ (S ⬝ (J ν ⬝ M)) ⬝ x ⬝ y ⬝ z ⬝ w) := ⟨_, _, _, _, .of_runH rfl⟩
  obtain ⟨x, y, z, w, h⟩ := h
  obtain ⟨r', h2⟩ := write1 N (S ⬝ (J ν ⬝ M)) (x :: y :: z :: w :: r)
  exact ⟨r', (h.apps r).trans h2⟩

/-- **WRITE**: a written word gets one letter more for each letter read. -/
theorem lam_write (b : Term) : ∀ (n : Nat) (ν M : Term) (r : List Term), ∃ r',
    Hd (20 * n) (on (word lam b n ⬝ (S ⬝ (J ν ⬝ M))) r) (on (b ⬝ wrote lam b n (S ⬝ (J ν ⬝ M))) r')
  | 0, _, _, r => ⟨r, .refl _⟩
  | n + 1, ν, M, r =>
    let ⟨r₁, h1⟩ := lam_write1 (word lam b n) ν M r
    let ⟨r', h2⟩ := lam_write b n (word lam b n) (S ⬝ (J ν ⬝ M)) r₁
    ⟨r', (h1.trans h2).cast (by omega)⟩

theorem lam_rac (b ν M : Term) (m : Nat) : Rac M (m + 1) (wrote lam b m (S ⬝ (J ν ⬝ M))) := by
  have := Rac.wrote lam b m (.succ ν (.zero (t := M)))
  rwa [show 0 + 1 + m = m + 1 by omega] at this

/-- What `m` letters write races as `m + 1`: **`1 ≤ a ≤ m + 1`**. -/
theorem lam_le (c u ν M : Term) {a m : Nat} (h1 : 1 ≤ a) (h : a ≤ m + 1) (r : List Term) : ∃ M' X r', Rac M (m + 1 - a) M' ∧
    Hd (20 * m + 8 * a + 6) (on (word lam (bs c u a) m ⬝ (S ⬝ (J ν ⬝ M))) r) (on (u ⬝ (M' ⬝ X)) r') := by
  obtain ⟨r₁, e1⟩ := lam_write (bs c u a) m ν M r
  obtain ⟨M', X, r', hM, e2⟩ := base_le c u M h1 h (lam_rac (bs c u a) ν M m) r₁
  exact ⟨M', X, r', hM, (e1.trans e2).cast (by omega)⟩
/-- **`m + 1 < a`**: the bottom of the visitor comes to the head. -/
theorem lam_gt (c u ν M : Term) {a m : Nat} (h : m + 1 < a) (r : List Term) : ∃ s r',
    Hd (28 * m + 17) (on (word lam (bs c u a) m ⬝ (S ⬝ (J ν ⬝ M))) r) (on M (s :: r')) := by
  obtain ⟨r₁, e1⟩ := lam_write (bs c u a) m ν M r
  obtain ⟨s, r', e2⟩ := base_gt c u M (by omega) h (lam_rac (bs c u a) ν M m) r₁
  exact ⟨s, r', (e1.trans e2).cast (by omega)⟩

/-! ## A base that tells the modes apart -/

/-- The base with the race `ρ` as its code and the program `h` as its rest. -/
def two (ρ h : Term) : Term := J ρ ⬝ h
/-- A first-taker, such as a whole number, comes to `h`. -/
theorem two_pass (ρ h e M : Term) (r : List Term) : ∃ r', Hd 6 (on (two ρ h ⬝ (J e ⬝ M)) r) (on (h ⬝ (J e ⬝ M)) r') := by
  have e : ∃ x y z, Hd 6 (two ρ h ⬝ (J e ⬝ M)) (h ⬝ (J e ⬝ M) ⬝ x ⬝ y ⬝ z) := ⟨_, _, _, .of_runH rfl⟩
  obtain ⟨x, y, z, e⟩ := e
  exact ⟨x :: y :: z :: r, e.apps r⟩
/-- A written word comes to `ρ`. -/
theorem two_race (ρ h ν M : Term) (r : List Term) : ∃ r', Hd 7 (on (two ρ h ⬝ (S ⬝ (J ν ⬝ M))) r) (on (ρ ⬝ (S ⬝ (J ν ⬝ M))) r') := by
  have e : ∃ x y z w, Hd 7 (two ρ h ⬝ (S ⬝ (J ν ⬝ M))) (ρ ⬝ (S ⬝ (J ν ⬝ M)) ⬝ x ⬝ y ⬝ z ⬝ w) := ⟨_, _, _, _, .of_runH rfl⟩
  obtain ⟨x, y, z, w, e⟩ := e
  exact ⟨x :: y :: z :: w :: r, e.apps r⟩

/-- The number `m` in letters `lam` on this base, with the race against `a` and the program `G f`. -/
def Ln (c u f : Term) (a m : Nat) : Term := word lam (two (bs c u a) (G f)) m

theorem Ln_start (c u f : Term) (a m : Nat) (r : List Term) : ∃ A r', Rac (f ⬝ wl (Ln c u f a m)) (m + 1) A ∧
    Hd (20 * m + 30) (on (G f ⬝ Ln c u f a m) r) (on (bs c u a ⬝ A) r') := by
  obtain ⟨r₁, e1⟩ := G_rule f (Ln c u f a m) r
  obtain ⟨r₂, e2⟩ := write1 (Ln c u f a m) (f ⬝ wl (Ln c u f a m)) r₁
  obtain ⟨r₃, e3⟩ := lam_write (two (bs c u a) (G f)) m (Ln c u f a m) (f ⬝ wl (Ln c u f a m)) r₂
  have hA := lam_rac (two (bs c u a) (G f)) (Ln c u f a m) (f ⬝ wl (Ln c u f a m)) m
  revert hA e3
  generalize wrote lam (two (bs c u a) (G f)) m (S ⬝ (J (Ln c u f a m) ⬝ (f ⬝ wl (Ln c u f a m)))) = A
  intro e3 hA
  cases hA with
  | succ ν hM =>
    obtain ⟨r', e4⟩ := two_race (bs c u a) (G f) ν _ r₃
    exact ⟨_, r', .succ ν hM, (((e1.trans e2).trans e3).trans e4).cast (by omega)⟩
/-- **The program `G f` on a whole number**, `m + 1 < a`: `f` gets the number with a letter `wl` more, whole. -/
theorem Ln_lt (c u f : Term) {a m : Nat} (h : m + 1 < a) (r : List Term) : ∃ r', Hd (28 * m + 47) (on (G f ⬝ Ln c u f a m) r) (on (f ⬝ wl (Ln c u f a m)) r') := by
  obtain ⟨A, r₁, hA, e1⟩ := Ln_start c u f a m r
  obtain ⟨s, r', e2⟩ := base_gt c u _ (by omega) h hA r₁
  exact ⟨s :: r', (e1.trans e2).cast (by omega)⟩
/-- **`1 ≤ a ≤ m + 1`**: the exit. -/
theorem Ln_ge (c u f : Term) {a m : Nat} (h1 : 1 ≤ a) (h : a ≤ m + 1) (r : List Term) : ∃ r', Hd (20 * m + 8 * a + 36) (on (G f ⬝ Ln c u f a m) r) (on u r') := by
  obtain ⟨A, r₁, hA, e1⟩ := Ln_start c u f a m r
  obtain ⟨M, X, r', _, e2⟩ := base_le c u _ h1 h hA r₁
  exact ⟨(M ⬝ X) :: r', (e1.trans e2).cast (by omega)⟩

/-! ## The older loop with the same verdict -/

/-- The loop of `RaceRound`, with `K` as the exit. -/
def Old (n a : Nat) : Term := home S S S S K a n ⬝ home S S S S K a n
/-- **The loop of `RaceRound` has the same verdict**: there, too, the number `n` writes its racer, is kept, and is raced in every round. -/
theorem old_iff (n a : Nat) : Hits (Old n a) ↔ a ≤ n := by
  constructor
  · intro h
    exact Nat.le_of_not_lt fun h' => TwoSides.not_hits (RaceRound.loop_endless S S S S K h' []) h
  · intro h
    cases a with
    | zero => obtain ⟨r', e⟩ := exit_zero S S S S K n (home S S S S K 0 n) []; exact ⟨_, _, e, ReturnBase.hdK_eq r' (K ⬝ _)⟩
    | succ a => obtain ⟨X, r', e⟩ := exit_le S S S S K (a := a + 1) (by omega) h (home S S S S K (a + 1) n) []; exact ⟨_, _, e, ReturnBase.hdK_eq r' (K ⬝ _)⟩

end OwnRacer
