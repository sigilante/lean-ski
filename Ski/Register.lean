import Ski.OneStack
open Term HnfS

/-!
# A number that runs on its own successor, and two numbers (UNIV-P4-FEEDBACK §123)

Notes: `notes/UNIV-P4-FEEDBACK.md` §123; `notes/checks/univ/fb148_register.py`.

**Setting.**  As in `Travel`: the code `cc = S S`, the writer `v`, `vh = S v`, the state `g (J cc M) ⋯`; `Rd n M M'` says that the state with the tape `M` goes to the state with
the tape `M'` in `n` steps, with any entries below; `M'` is literal.  `n` is a number of steps after which the state stands there, not necessarily the first.  Parts written as variables are arbitrary terms.

**Writers with a cost.**  `Wv k b`: on any `C`, and with any entries below, `b C` goes to the state with the tape `C` in `k` steps (`v`: 2).  `Wr k A`: the same for `A x C`, where `x` is dropped
(`vh`: 3, `drop`).  Dropped means that the next tape is `C`: `x` still lies below, where it never matters for whether `K` comes to the head (`forgotten`, from `OneStack.state_blind`).  A body is part of the cost: `Wv.body`, `Wr.body`: if the word `Bs` of symbols is used up in `n` steps, then `hw Bs` has the cost `2 j + 2 + n` and `pr Bs` one more, `j` the length of `Bs`.

* **The operation `O = vh`**, exactly (`O_rule`): `O x Y ⋯` goes to `Y X (Y u) ⋯` in 16 steps, with `X = S (J cc Y)` and `u = cc X (Y X)`.  So `O x Y ⇒ Y` is exact as long as `Y` comes to its next call of `O`
  before it takes `X`.  A program may use `X`: it gives the whole tape `Y` to any visitor `b` (`X_use`, 4 steps).  `O` also erases what stands to the right of `Y`: `O x a b ⇒ a` (`O_is_K`) and `v c N ⇒ c` (`const`),
  as tapes.  This is `K` at the end of a program; an erasure after which the run goes on with what stands further to the right is not given here, and not shown to be impossible.
* **Design 1.**  For any `A`, `F`: `num A F 0 = S (S F) (S A)`, `num A F (n + 1) = S A (num A F n)`.  The state `num n E` calls `A` once for each letter and then `F`, and `E` becomes both the next number
  and, with one letter more, the next register: `(N, E) ⇒ (E, S A E)`.
  - `to_letter` (14), `to_base` (15): the calls, for **all** `A`, `F`.  So before its call neither is run: `Hd` needs the head `S` before its last term, and `A = F = K` is allowed.
  - `letter_vh` (17), `base_vh` (18); `round_any`: `Rd (17 n + 18) (N n E) (E (p E))` for every `E`; `round_next`: `(N n, N (n + 1)) ⇒ (N (n + 1), N (n + 2))`.
  - `count`: **the closed pure S term `N 0 (N 0)`, 58 leaves, is at the state `N n (N (n + 1))` at step `5 + 18 n + 17 n (n - 1) / 2`, for every `n`**; `count_closed`.
  - **The calls.**  `Calls` is a certificate that the listed calls happen in this order: in round `n` there are `n` calls of `A` and then one of `F` (`calls_round`, `calls_count`).  The closed run has one more `F`
    before them, at step 2 (`start_base`).  `wd_not_periodic`: the word `wd`, `F, A F, A A F, …`, is not eventually periodic.  In the closed term `A` and `F` are the same term `vh`, so these are calls of places,
    not of different programs.  **That the run has exactly these reads, and that they are not eventually periodic, is proved with labels in `RegisterReads`.**
  - `letter_body`: a letter with a body `Bs` puts it on `N E` (17 + 2 j steps); `letter_Q`: the case of one operator `Q` (19).
* **Design 2, two numbers,** of different kinds: the first is `a m`, the kept one may be `Kn n = p ^ n (v)`, and neither is of the kind `N n = p ^ n (S p p)` of Design 1.  `a m = (S S) ^ m (be)`, `be = S (S S) (S S)`.  On the state `a R b` the register `b` does the writing.  `two_letter` (17), `two_base` (18): the calls of `b`, for all `b`.
  `two_round`: for every `b` with `Wv k b`, `(a m, a (m + 1), b) ⇒ (a (m + 1), a (m + 2), b)` in `(m + 1) (17 + k) + 1` steps; `b` is literally the same.  `two_count`: round `m` starts at
  `m (m + 1) / 2 (17 + k) + m`.  `Kn_cost`: the number `Kn n = p ^ n (v)` is such a `b`, with `k = 17 n + 2`.  `two_closed`: from the closed start `v (a 0 (a 1) (Kn n))`, 2 steps more.  `for_b`: 18 steps.

**What this is not.**  In Design 1 the law is `n ↦ n + 1` and nothing else.  **The result of a round does not depend on the number that is read** (`round_any`: `E (p E)` for every `n`); this number sets
only the length of the round, and the next one, `E`, is there from the start of the round.  What the run makes is one letter on the register.  In Design 2 one number grows by one and the other never changes; it too sets only the time.  No choice depends on a number: a round runs its
letters and then its base.  All these runs are endless; there is no stop signal.  `Calls`
does not give the reads of a run: its middle parts are arbitrary runs, and for `A = S F` one state has certificates that begin with either call (`two_words`).  Nothing is said about universality.
-/

namespace Register
open S10 ParityReader ParityStack SteeredLoop RaceRound OpenLetter Travel

/-! ## Writers with a cost -/

/-- `b` writes its argument as the next tape, in `k` steps. -/
def Wv (k : Nat) (b : Term) : Prop := ∀ (C : Term) (r : List Term), ∃ t' r', Hd k (on (b ⬝ C) r) (on (g ⬝ (J cc ⬝ C) ⬝ t') r')
/-- `A` drops its first argument and writes its second, in `k` steps. -/
def Wr (k : Nat) (A : Term) : Prop := ∀ (x C : Term) (r : List Term), ∃ t' r', Hd k (on (A ⬝ x ⬝ C) r) (on (g ⬝ (J cc ⬝ C) ⬝ t') r')

theorem Wv.cast {k k' : Nat} {b : Term} (h : Wv k b) (e : k = k') : Wv k' b := e ▸ h
theorem Wr.cast {k k' : Nat} {b : Term} (h : Wr k b) (e : k = k') : Wr k' b := e ▸ h

theorem Wv.v : Wv 2 v := fun C r => ⟨_, r, (Travel.write cc C).apps r⟩

theorem Wv.hat {k : Nat} {h : Term} (hh : Wv k h) : Wr (1 + k) (S ⬝ h) := fun x C r =>
  let ⟨t', r', h'⟩ := hh C ((x ⬝ C) :: r)
  ⟨t', r', ((half_rule h x C).apps r).trans h'⟩

/-- **The operation**: `vh` drops `x` and writes `Y`, in 3 steps. -/
theorem drop : Wr 3 vh := Wv.v.hat

/-- **The operation, exactly**: `Y` comes to the head on `X = S (J cc Y)` and `Y u`. -/
theorem O_rule (x Y : Term) (r : List Term) : ∃ r', Hd 16 (on (vh ⬝ x ⬝ Y) r) (on (Y ⬝ (S ⬝ (J cc ⬝ Y)) ⬝ (Y ⬝ uu cc Y)) r') :=
  let ⟨t, r₁, h⟩ := drop x Y r
  let ⟨r', h'⟩ := runs Y t r₁
  ⟨r', h.trans h'⟩

/-- What `vh` drops, and all that lies below, never matters for whether `K` comes to the head. -/
theorem forgotten (x x' Y : Term) (r r' : List Term) : HeadTypes.Hits (on (vh ⬝ x ⬝ Y) r) ↔ HeadTypes.Hits (on (vh ⬝ x' ⬝ Y) r') :=
  let ⟨_, _, h⟩ := drop x Y r
  let ⟨_, _, h'⟩ := drop x' Y r'
  (Forget.hits_hd h).trans ((OneStack.state_blind _ _ _ _ _ _).trans (Forget.hits_hd h').symm)

/-- `vh` erases what stands to the right of its second argument. -/
theorem O_is_K (x a b : Term) : Rd 16 (vh ⬝ x ⬝ a ⬝ b) a := .of fun X y r =>
  let ⟨t', r', h⟩ := drop x a (b :: X :: y :: r)
  ⟨t', r', h⟩

/-- A constant map: the last argument is gone. -/
theorem const (c N : Term) : Rd 15 (v ⬝ c ⬝ N) c := .of fun X y r =>
  let ⟨t', r', h⟩ := Wv.v c (N :: X :: y :: r)
  ⟨t', r', h⟩

/-- The further argument `X` of a state can be used: it gives the tape `Y` to any visitor `b`. -/
theorem X_use (Y a b : Term) : Hd 4 (S ⬝ (J cc ⬝ Y) ⬝ a ⬝ b) (b ⬝ (Y ⬝ b) ⬝ (cc ⬝ b ⬝ (Y ⬝ b)) ⬝ (a ⬝ b)) := .of_runH rfl

/-- A writer with a body that is used up. -/
theorem Wv.body {Bs : List Term} {n : Nat} (h : Runs Bs.reverse n) : Wv (2 * Bs.length + 2 + n) (hw Bs) := fun C r => by
  obtain ⟨t₁, r₁, h1⟩ := hw_run Bs C r
  rw [put_tp] at h1
  obtain ⟨t', r', h2⟩ := h.rd C t₁ r₁
  exact ⟨t', r', h1.trans h2⟩

theorem Wr.body {Bs : List Term} {n : Nat} (h : Runs Bs.reverse n) : Wr (2 * Bs.length + 3 + n) (pr Bs) := (Wv.body h).hat.cast (by omega)

/-! ## Design 1: the number runs on its own successor -/

/-- The numbers with the program `A` in each letter and `F` in the base. -/
def num (A F : Term) : Nat → Term
  | 0 => S ⬝ (S ⬝ F) ⬝ (S ⬝ A)
  | n + 1 => S ⬝ A ⬝ num A F n

/-- A letter calls `A`, for every `A`. -/
theorem to_letter (A N E t : Term) (r : List Term) : ∃ r₁, Hd 14 (on (g ⬝ (J cc ⬝ (S ⬝ A ⬝ N ⬝ E)) ⬝ t) r) (on (A ⬝ E ⬝ (N ⬝ E)) r₁) :=
  let ⟨r₁, h⟩ := runs (S ⬝ A ⬝ N ⬝ E) t r
  ⟨_ :: _ :: r₁, h.trans ((half_rule A N E).apps (_ :: _ :: r₁))⟩

/-- The base calls `F`, for all `A` and `F`. -/
theorem to_base (A F E t : Term) (r : List Term) : ∃ r₁,
    Hd 15 (on (g ⬝ (J cc ⬝ (num A F 0 ⬝ E)) ⬝ t) r) (on (F ⬝ (S ⬝ A ⬝ E) ⬝ (E ⬝ (S ⬝ A ⬝ E))) r₁) :=
  let ⟨r₁, h⟩ := runs (num A F 0 ⬝ E) t r
  ⟨_ :: _ :: r₁, h.trans ((show Hd 2 (num A F 0 ⬝ E) (F ⬝ (S ⬝ A ⬝ E) ⬝ (E ⬝ (S ⬝ A ⬝ E))) from .of_runH rfl).apps (_ :: _ :: r₁))⟩

/-- A run cut at the calls of `A` (`false`) and `F` (`true`): `Calls A F w n t T` is a run of `n` steps from `t` to `T` with the calls `w`. -/
inductive Calls (A F : Term) : List Bool → Nat → Term → Term → Prop
  | done (t : Term) : Calls A F [] 0 t t
  | letter {w : List Bool} {k n : Nat} {N E t t' T : Term} {r r₁ r' : List Term} :
      Hd 14 (on (g ⬝ (J cc ⬝ (S ⬝ A ⬝ N ⬝ E)) ⬝ t) r) (on (A ⬝ E ⬝ (N ⬝ E)) r₁) →
      Hd k (on (A ⬝ E ⬝ (N ⬝ E)) r₁) (on (g ⬝ (J cc ⬝ (N ⬝ E)) ⬝ t') r') →
      Calls A F w n (on (g ⬝ (J cc ⬝ (N ⬝ E)) ⬝ t') r') T →
      Calls A F (false :: w) (14 + k + n) (on (g ⬝ (J cc ⬝ (S ⬝ A ⬝ N ⬝ E)) ⬝ t) r) T
  | base {w : List Bool} {k n : Nat} {E t t' T : Term} {r r₁ r' : List Term} :
      Hd 15 (on (g ⬝ (J cc ⬝ (num A F 0 ⬝ E)) ⬝ t) r) (on (F ⬝ (S ⬝ A ⬝ E) ⬝ (E ⬝ (S ⬝ A ⬝ E))) r₁) →
      Hd k (on (F ⬝ (S ⬝ A ⬝ E) ⬝ (E ⬝ (S ⬝ A ⬝ E))) r₁) (on (g ⬝ (J cc ⬝ (E ⬝ (S ⬝ A ⬝ E))) ⬝ t') r') →
      Calls A F w n (on (g ⬝ (J cc ⬝ (E ⬝ (S ⬝ A ⬝ E))) ⬝ t') r') T →
      Calls A F (true :: w) (15 + k + n) (on (g ⬝ (J cc ⬝ (num A F 0 ⬝ E)) ⬝ t) r) T

theorem Calls.hd {A F : Term} {w : List Bool} {n : Nat} {t T : Term} (h : Calls A F w n t T) : Hd n t T := by
  induction h with
  | done t => exact .refl t
  | letter h1 h2 _ ih => exact (h1.trans h2).trans ih
  | base h1 h2 _ ih => exact (h1.trans h2).trans ih

theorem Calls.cast {A F : Term} {w : List Bool} {n m : Nat} {t T : Term} (h : Calls A F w n t T) (e : n = m) : Calls A F w m t T := e ▸ h

theorem Calls.trans {A F : Term} {w w' : List Bool} {n m : Nat} {a b c : Term} (h : Calls A F w n a b) (h' : Calls A F w' m b c) :
    Calls A F (w ++ w') (n + m) a c := by
  induction h with
  | done t => exact h'.cast (Nat.zero_add _).symm
  | letter h1 h2 _ ih => exact (Calls.letter h1 h2 (ih h')).cast (by omega)
  | base h1 h2 _ ih => exact (Calls.base h1 h2 (ih h')).cast (by omega)

/-- **One round**, for every register `E`: `n` calls of `A`, then one of `F`. -/
theorem calls_round {A F : Term} {a f : Nat} (hA : Wr a A) (hF : Wr f F) (E : Term) : ∀ (n : Nat) (t : Term) (r : List Term), ∃ t' r',
    Calls A F (List.replicate n false ++ [true]) (n * (14 + a) + (15 + f)) (on (g ⬝ (J cc ⬝ (num A F n ⬝ E)) ⬝ t) r)
      (on (g ⬝ (J cc ⬝ (E ⬝ (S ⬝ A ⬝ E))) ⬝ t') r')
  | 0, t, r =>
    let ⟨r₁, h1⟩ := to_base A F E t r
    let ⟨t', r', h2⟩ := hF (S ⬝ A ⬝ E) (E ⬝ (S ⬝ A ⬝ E)) r₁
    ⟨t', r', (Calls.base h1 h2 (.done _)).cast (by omega)⟩
  | n + 1, t, r =>
    let ⟨r₁, h1⟩ := to_letter A (num A F n) E t r
    let ⟨t₂, r₂, h2⟩ := hA E (num A F n ⬝ E) r₁
    let ⟨t', r', h3⟩ := calls_round hA hF E n t₂ r₂
    ⟨t', r', (Calls.letter h1 h2 h3).cast (by rw [Nat.succ_mul]; omega)⟩

/-- `Calls` alone does not fix the reads: for `A = S F` the base has the form of a letter, and one state has certificates that begin with either call. -/
theorem two_words (t : Term) : (∃ n T, Calls (S ⬝ vh) vh [true] n (on (g ⬝ (J cc ⬝ (num (S ⬝ vh) vh 0 ⬝ v)) ⬝ t) []) T) ∧
    ∃ n T, Calls (S ⬝ vh) vh [false] n (on (g ⬝ (J cc ⬝ (num (S ⬝ vh) vh 0 ⬝ v)) ⬝ t) []) T := by
  obtain ⟨r₁, h1⟩ := to_base (S ⬝ vh) vh v t []
  obtain ⟨t₂, r₂, h2⟩ := drop (S ⬝ (S ⬝ vh) ⬝ v) (v ⬝ (S ⬝ (S ⬝ vh) ⬝ v)) r₁
  refine ⟨⟨_, _, .base h1 h2 (.done _)⟩, ?_⟩
  obtain ⟨r₃, h3⟩ := to_letter (S ⬝ vh) (S ⬝ (S ⬝ vh)) v t []
  obtain ⟨t₄, r₄, h4⟩ := drop (S ⬝ (S ⬝ vh) ⬝ v) (v ⬝ (S ⬝ (S ⬝ vh) ⬝ v)) r₃
  obtain ⟨r₅, h5⟩ := runs (v ⬝ (S ⬝ (S ⬝ vh) ⬝ v)) t₄ r₄
  obtain ⟨t₆, r₆, h6⟩ := Wv.v (S ⬝ (S ⬝ vh) ⬝ v) (S ⬝ (J cc ⬝ (v ⬝ (S ⬝ (S ⬝ vh) ⬝ v))) :: (v ⬝ (S ⬝ (S ⬝ vh) ⬝ v)) ⬝ uu cc (v ⬝ (S ⬝ (S ⬝ vh) ⬝ v)) :: r₅)
  exact ⟨_, _, .letter h3 (((half_rule vh v (S ⬝ (S ⬝ vh) ⬝ v)).apps r₃).trans (h4.trans (h5.trans h6))) (.done _)⟩

/-- The calls of the rounds before round `n`. -/
def wd : Nat → List Bool
  | 0 => []
  | n + 1 => wd n ++ (List.replicate n false ++ [true])

/-- **The loop with its calls**, for all programs `A`, `F` that write: after the rounds `0, …, n - 1` the state is `num n (num (n + 1))`. -/
theorem calls_loop {A F : Term} {a f : Nat} (hA : Wr a A) (hF : Wr f F) (t : Term) (r : List Term) : ∀ n : Nat, ∃ t' r',
    Calls A F (wd n) (n * (15 + f) + n * (n - 1) / 2 * (14 + a)) (on (g ⬝ (J cc ⬝ (num A F 0 ⬝ num A F 1)) ⬝ t) r)
      (on (g ⬝ (J cc ⬝ (num A F n ⬝ num A F (n + 1))) ⬝ t') r')
  | 0 => ⟨t, r, (Calls.done _).cast (by omega)⟩
  | n + 1 =>
    let ⟨t₁, r₁, h1⟩ := calls_loop hA hF t r n
    let ⟨t', r', h2⟩ := calls_round hA hF (num A F (n + 1)) n t₁ r₁
    ⟨t', r', (h1.trans h2).cast (by rw [tri, Nat.add_mul (n * (n - 1) / 2) n, Nat.succ_mul]; omega)⟩

/-- The closed start: `F` is called at step 2. -/
theorem start_base (A F : Term) : Hd 2 (num A F 0 ⬝ num A F 0) (F ⬝ num A F 1 ⬝ (num A F 0 ⬝ num A F 1)) := .of_runH rfl

/-- The length of `wd n` is at least `n`. -/
theorem wd_long : ∀ n, n ≤ (wd n).length
  | 0 => Nat.zero_le _
  | n + 1 => by have := wd_long n; simp only [wd, List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega

/-- **The sequence of calls is not eventually periodic**: no preperiod `q` and period `p ≥ 1` fit all the words `wd n`. -/
theorem wd_not_periodic (q p : Nat) (hp : 1 ≤ p) : ∃ n i, q ≤ i ∧ i + p < (wd n).length ∧ (wd n)[i]? ≠ (wd n)[i + p]? := by
  have hl := wd_long (q + p)
  -- round `q + p` ends with a call of `F`; the next `q + p + 1` calls are of `A`
  have e : wd (q + p + 2) = (wd (q + p) ++ List.replicate (q + p) false) ++ (true :: (List.replicate (q + p + 1) false ++ [true])) := by
    simp only [wd, List.append_assoc, List.singleton_append]
  have hL : ((wd (q + p) ++ List.replicate (q + p) false)).length = (wd (q + p)).length + (q + p) := by
    rw [List.length_append, List.length_replicate]
  refine ⟨q + p + 2, (wd (q + p)).length + (q + p), by omega, ?_, ?_⟩
  · rw [e, List.length_append, hL, List.length_cons, List.length_append, List.length_replicate]; omega
  · obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [e, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hL, Nat.sub_self,
      show (wd (q + (p + 1))).length + (q + (p + 1)) + (p + 1) - ((wd (q + (p + 1))).length + (q + (p + 1))) = p + 1 from by omega,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_append_left (by rw [List.length_replicate]; omega),
      List.getElem?_replicate, if_pos (by omega)]
    exact fun h => by cases h

/-! ### The pure S numbers -/

def p : Term := S ⬝ vh
/-- `N 0 = S p p`, `N (n + 1) = p (N n)`. -/
def N (n : Nat) : Term := num vh vh n

theorem N_zero : N 0 = S ⬝ p ⬝ p := rfl
theorem N_succ (n : Nat) : N (n + 1) = p ⬝ N n := rfl

/-- The letter: `E` is passed on whole. -/
theorem letter_vh (M E : Term) : Rd 17 (p ⬝ M ⬝ E) (M ⬝ E) := fun t r =>
  let ⟨r₁, h1⟩ := to_letter vh M E t r
  let ⟨t', r', h2⟩ := drop E (M ⬝ E) r₁
  ⟨t', r', h1.trans h2⟩

/-- The base: `E` becomes the number, and `p E` the register. -/
theorem base_vh (E : Term) : Rd 18 (N 0 ⬝ E) (E ⬝ (p ⬝ E)) := fun t r =>
  let ⟨r₁, h1⟩ := to_base vh vh E t r
  let ⟨t', r', h2⟩ := drop (p ⬝ E) (E ⬝ (p ⬝ E)) r₁
  ⟨t', r', h1.trans h2⟩

theorem round_any (n : Nat) (E : Term) : Rd (17 * n + 18) (N n ⬝ E) (E ⬝ (p ⬝ E)) := fun t r =>
  let ⟨t', r', h⟩ := calls_round drop drop E n t r
  ⟨t', r', h.hd.cast (by omega)⟩

theorem round_two (n k : Nat) : Rd (17 * n + 18) (N n ⬝ N k) (N k ⬝ N (k + 1)) := round_any n (N k)
/-- **The round**: the number and the register are each one larger. -/
theorem round_next (n : Nat) : Rd (17 * n + 18) (N n ⬝ N (n + 1)) (N (n + 1) ⬝ N (n + 2)) := round_two n (n + 1)

/-- **The closed run with its calls**: `F` at step 2, then in round `n` the word `A ^ n F`. -/
theorem calls_count (n : Nat) : ∃ t r t' r', Hd 2 (N 0 ⬝ N 0) (vh ⬝ N 1 ⬝ (N 0 ⬝ N 1)) ∧
    Hd 3 (vh ⬝ N 1 ⬝ (N 0 ⬝ N 1)) (on (g ⬝ (J cc ⬝ (N 0 ⬝ N 1)) ⬝ t) r) ∧
    Calls vh vh (wd n) (18 * n + 17 * (n * (n - 1) / 2)) (on (g ⬝ (J cc ⬝ (N 0 ⬝ N 1)) ⬝ t) r) (on (g ⬝ (J cc ⬝ (N n ⬝ N (n + 1))) ⬝ t') r') :=
  let ⟨t, r, h1⟩ := drop (N 1) (N 0 ⬝ N 1) []
  let ⟨t', r', h2⟩ := calls_loop drop drop t r n
  ⟨t, r, t', r', start_base vh vh, h1, h2.cast (by omega)⟩

/-- **The closed run**: the state of round `n`, for every `n`. -/
theorem count (n : Nat) : ∃ t' r', Hd (5 + 18 * n + 17 * (n * (n - 1) / 2)) (N 0 ⬝ N 0) (on (g ⬝ (J cc ⬝ (N n ⬝ N (n + 1))) ⬝ t') r') :=
  let ⟨_, _, t', r', h1, h2, h3⟩ := calls_count n
  ⟨t', r', ((h1.trans h2).trans h3.hd).cast (by omega)⟩

theorem pure_vh : PureS vh := .app .S pure_v
theorem count_closed : PureS (N 0 ⬝ N 0) ∧ TransferLoop.sz (N 0 ⬝ N 0) = 58 ∧ Race.Endless (N 0 ⬝ N 0) := by
  have h0 : PureS (N 0) := .app (.app .S (.app .S pure_vh)) (.app .S pure_vh)
  refine ⟨.app h0 h0, rfl, fun j => ?_⟩
  obtain ⟨t', r', h⟩ := count (j + 1)
  exact h.iter.2 j (by omega)

/-! ### A body in each letter -/

/-- A letter with the program `pr Bs` puts the word `Bs` on `M E`. -/
theorem letter_body (Bs : List Term) (M E : Term) : Rd (17 + 2 * Bs.length) (S ⬝ pr Bs ⬝ M ⬝ E) (put Bs (M ⬝ E)) := fun t r =>
  let ⟨r₁, h1⟩ := to_letter (pr Bs) M E t r
  let ⟨t', r', h2⟩ := hw_run Bs (M ⬝ E) ((E ⬝ (M ⬝ E)) :: r₁)
  ⟨t', r', ((h1.trans ((half_rule (hw Bs) E (M ⬝ E)).apps r₁)).trans h2).cast (by omega)⟩

/-- The same for any operator `Q`. -/
theorem letter_Q (Q M E : Term) : Rd 19 (S ⬝ (S ⬝ U Q v) ⬝ M ⬝ E) (Q ⬝ (M ⬝ E)) := fun t r =>
  let ⟨r₁, h1⟩ := to_letter (S ⬝ U Q v) M E t r
  ⟨_, _ :: _ :: r₁, ((h1.trans ((half_rule (U Q v) E (M ⬝ E)).apps r₁)).trans ((U_rule Q v (M ⬝ E)).apps (_ :: r₁))).trans
    ((Travel.write cc (Q ⬝ (M ⬝ E))).apps (_ :: _ :: r₁))⟩

/-! ## Design 2: two numbers -/

def be : Term := S ⬝ (S ⬝ S) ⬝ (S ⬝ S)
def a : Nat → Term
  | 0 => be
  | m + 1 => S ⬝ S ⬝ a m

/-- A letter: `b` is called on the next tape, for every `b`. -/
theorem two_letter (a₀ a₁ b t : Term) (r : List Term) : ∃ r', Hd 17 (on (g ⬝ (J cc ⬝ (S ⬝ S ⬝ a₁ ⬝ (S ⬝ S ⬝ a₀) ⬝ b)) ⬝ t) r)
    (on (b ⬝ (a₁ ⬝ (S ⬝ S ⬝ a₀) ⬝ b)) r') :=
  let ⟨r₁, h⟩ := runs (S ⬝ S ⬝ a₁ ⬝ (S ⬝ S ⬝ a₀) ⬝ b) t r
  ⟨_ :: _ :: _ :: r₁, h.trans ((show Hd 4 (S ⬝ S ⬝ a₁ ⬝ (S ⬝ S ⬝ a₀) ⬝ b) (b ⬝ (a₁ ⬝ (S ⬝ S ⬝ a₀) ⬝ b) ⬝ (a₀ ⬝ b ⬝ (a₁ ⬝ (S ⬝ S ⬝ a₀) ⬝ b))) from .of_runH rfl).apps
    (_ :: _ :: r₁))⟩

/-- The base: the register `R` becomes the number and grows, and `b` is kept. -/
theorem two_base (R b t : Term) (r : List Term) : ∃ r', Hd 18 (on (g ⬝ (J cc ⬝ (be ⬝ R ⬝ b)) ⬝ t) r) (on (b ⬝ (R ⬝ (S ⬝ S ⬝ R) ⬝ b)) r') :=
  let ⟨r₁, h⟩ := runs (be ⬝ R ⬝ b) t r
  ⟨_ :: _ :: _ :: r₁, h.trans ((show Hd 5 (be ⬝ R ⬝ b) (b ⬝ (R ⬝ (S ⬝ S ⬝ R) ⬝ b) ⬝ (R ⬝ b ⬝ (R ⬝ (S ⬝ S ⬝ R) ⬝ b))) from .of_runH rfl).apps (_ :: _ :: r₁))⟩

/-- The letters of a round, for a register `S S a₀`. -/
theorem two_letters {k : Nat} {b : Term} (hb : Wv k b) (a₀ : Term) : ∀ m, Rd (m * (17 + k)) (a m ⬝ (S ⬝ S ⬝ a₀) ⬝ b) (be ⬝ (S ⬝ S ⬝ a₀) ⬝ b)
  | 0 => (Rd.refl _).cast (Nat.zero_mul _).symm
  | m + 1 => fun t r =>
    let ⟨r₁, h1⟩ := two_letter a₀ (a m) b t r
    let ⟨t₂, r₂, h2⟩ := hb _ r₁
    let ⟨t', r', h3⟩ := two_letters hb a₀ m t₂ r₂
    ⟨t', r', ((h1.trans h2).trans h3).cast (by rw [Nat.succ_mul]; omega)⟩

/-- **The round of two numbers**: the first grows by one, `b` is literally the same. -/
theorem two_round {k : Nat} {b : Term} (hb : Wv k b) (m : Nat) : Rd ((m + 1) * (17 + k) + 1) (a m ⬝ a (m + 1) ⬝ b) (a (m + 1) ⬝ a (m + 2) ⬝ b) := fun t r =>
  let ⟨t₁, r₁, h1⟩ := two_letters hb (a m) m t r
  let ⟨r₂, h2⟩ := two_base (a (m + 1)) b t₁ r₁
  let ⟨t', r', h3⟩ := hb _ r₂
  ⟨t', r', ((h1.trans h2).trans h3).cast (by rw [Nat.succ_mul]; omega)⟩

theorem tri_up (m : Nat) : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := by
  rw [Nat.mul_comm (m + 1), Nat.succ_mul (m + 1) (m + 1), Nat.succ_mul m (m + 1)]; omega

theorem two_count {k : Nat} {b : Term} (hb : Wv k b) : ∀ m, Rd (m * (m + 1) / 2 * (17 + k) + m) (a 0 ⬝ a 1 ⬝ b) (a m ⬝ a (m + 1) ⬝ b)
  | 0 => (Rd.refl _).cast (by omega)
  | m + 1 => ((two_count hb m).trans (two_round hb m)).cast (by rw [tri_up, Nat.add_mul (m * (m + 1) / 2)]; omega)

/-- The number `p ^ n (v)`: it counts to `n` and then writes. -/
def Kn : Nat → Term
  | 0 => v
  | n + 1 => p ⬝ Kn n

theorem Kn_cost : ∀ n, Wv (17 * n + 2) (Kn n)
  | 0 => Wv.v
  | n + 1 => fun C r =>
    let ⟨t₁, r₁, h1⟩ := drop C (Kn n ⬝ C) r
    let ⟨r₂, h2⟩ := runs (Kn n ⬝ C) t₁ r₁
    let ⟨t', r', h3⟩ := Kn_cost n C (_ :: _ :: r₂)
    ⟨t', r', ((((half_rule vh (Kn n) C).apps r).trans h1).trans (h2.trans h3)).cast (by omega)⟩

/-- Two numbers: round `m` with the kept number `n`. -/
theorem two_numbers (n m : Nat) : Rd (m * (m + 1) / 2 * (19 + 17 * n) + m) (a 0 ⬝ a 1 ⬝ Kn n) (a m ⬝ a (m + 1) ⬝ Kn n) :=
  (two_count (Kn_cost n) m).cast (by rw [show 17 + (17 * n + 2) = 19 + 17 * n from by omega])

/-- Design 2 from a closed start. -/
theorem two_closed (n m : Nat) : ∃ t' r', Hd (2 + (m * (m + 1) / 2 * (19 + 17 * n) + m)) (v ⬝ (a 0 ⬝ a 1 ⬝ Kn n)) (on (g ⬝ (J cc ⬝ (a m ⬝ a (m + 1) ⬝ Kn n)) ⬝ t') r') :=
  let ⟨t, r, h⟩ := Wv.v (a 0 ⬝ a 1 ⬝ Kn n) []
  let ⟨t', r', h'⟩ := two_numbers n m t r
  ⟨t', r', h.trans h'⟩

theorem two_endless {k : Nat} {b : Term} (hb : Wv k b) (t : Term) (r : List Term) : Race.Endless (on (g ⬝ (J cc ⬝ (a 0 ⬝ a 1 ⬝ b)) ⬝ t) r) := by
  intro j
  obtain ⟨t', r', h⟩ := two_count hb (j + 1) t r
  exact h.iter.2 j (by omega)

/-- `b` is run on `R b`, for all `R` and `b`. -/
theorem for_b (R b : Term) : Rd 18 (S ⬝ p ⬝ R ⬝ b) (b ⬝ (R ⬝ b)) := .of fun x y r =>
  let ⟨t', r', h⟩ := drop (R ⬝ b) (b ⬝ (R ⬝ b)) (x :: y :: r)
  ⟨t', r', ((show Hd 2 (S ⬝ p ⬝ R ⬝ b) (vh ⬝ (R ⬝ b) ⬝ (b ⬝ (R ⬝ b))) from .of_runH rfl).apps (x :: y :: r)).trans h⟩

end Register
