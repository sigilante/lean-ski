import Ski.EvenOdd
import Ski.OneStack
open Term HnfS

/-!
# A word is built while a word is read, and the program in the base comes back (UNIV-P4-FEEDBACK §125, §126)

Notes: `notes/UNIV-P4-FEEDBACK.md` §125, §126; `notes/checks/univ/fb152_goback.py`, `fb154_stop.py`.  Parts written as variables are arbitrary terms.

* **READ AND BUILD.**  A letter with the code `b` on the rest `N` is `let_ b N = S S b (S N)`; `rb b z n` is the word of `n` such letters on the base `z`.  `letter`: in 3 steps a letter on `A` goes to
  `N (b (S N) A) ⋯`: the letter is read, and `b (S N)` is put on `A`.  **`read_build`: `rb b z (n + 1) A` goes to `z A₀ (A₁ A₀) ⋯` in `3 (n + 1)` steps**, where `A₀ = built` is `A` with one new letter for each letter
  read, outermost `b (S z)`, and `A₁ = pre` is `A₀` without its outermost letter.  The new letters `b (S N) ·` are not of the kind that is read (`let_ b ·`), and each holds a leftover `S N`.
* **The transparent code `b = S S`** (`through`): the new word on `x` goes to `A x ⋯` in `2 n` steps.  This is about the first argument; `through_two` gives the second, which is a leftover.
* **GO BACK** (`go_back`): with `E = rb (S S) z n`, the term `E (f E)` goes to `z A₀ ⋯` in `3 n` steps, and `A₀ x` goes to `f E x ⋯` in `2 n`.  So the base `z` comes back with data that act as `f E` on a first argument,
  for every `z` and `f`.  The program `z` does not contain itself; it stands in the number.  `go_back_num`: the same for every number of the class `Num` below, in `k² + 2 k` and `2 k` steps.
* **A closed counter without `vh`**: `be = S (S Bc) S` with `Bc = B S d`, `d = S S (S S)`, 13 leaves.  `base_rule`: `be E` goes to `E (d (S E)) ⋯` in 8 steps, and `d (S E)` is the letter on `E`.
  The numbers of later rounds are not literally the words `rb`: `Num z k E` says what they are (`E = z` for `k = 0`; for `k + 1`, the letter on a number `k`, under `k` transparent layers).
  The term determines `k` (`num_inj`), and a number `k` has at least `k` leaves more than `z` (`sz_num`).  `Num.run`: such an `E` on `A` goes to `z A' ⋯` in `k² + 2 k` steps, with `A'` the term `A` under `k` transparent layers.
  **`round`: from `be E` with `Num be k E` to `be E'` with `Num be (k + 1) E'` in `k² + 2 k + 8` steps; `count`: the start `be be` is there at step `tm n` after `n` rounds, `6 tm n = n (2 n² + 3 n + 43)`
  (`tm_closed`); `counter_closed`: 26 leaves, pure S, endless.**
* **The reads, with labels** (`L`, `Run`): `zz` stands for the copy of `be` that is called and `ll` for the `S` in each letter; a label at the head is logged and replaced by its term, which takes no step.  `lcount`: the log
  after `n` rounds is `lw n`: in round `k` the base and then `k + 1` reads of `ll`, of which `k` belong to the letters of the number and one, the first, to the term `S E` that the base has just made.
  `reads_only`: there are no other reads.  `er_num`: the labelled numbers are those of `Num`.  `Run.er`, `er_start`: without the labels this is the head run of `be be`, step for step.
* **With `vh`** (`qq = S (S vh)`): `visit`: the state with the tape `qq M E ⋯` goes to the state with the tape `E (M E)` in 18 steps (`Register.for_b`, with further entries on the tape).  With `M = S N`
  the visitor `E` comes up with `S N E`, and `S N E a` goes to `N a (E a)`.  `literal`: `n` letters `qq` on `z`, run on `qq N'`, go to a tape `z (qq N') ⋯` in `36 n` steps, with `qq N'` literal.
* **A constant side** (`signal`): the state with the tape `v sig E` has `sig` at the head at step 28, for every `E`.  `E` still lies below; that it never matters there is `Register.const` with
  `OneStack.state_blind`.
* **The third argument** (`third_waits`): for every pure S term `k`, in `k I I r ⋯`, with `I` as an inert mark, nothing in the third place or below comes to the head before one of the first two arguments does; towers `k` included.
  (The theorem admits `I` in `k`; then the run is followed only to the first `I`, which may be one of `k`.)  If `k` **and both arguments** are no towers, nothing below them ever matters, also when they are run: `Travel.two_hits`.
  **It is not true that a program can use only two arguments**: `kS`: `S (S S S) m r` goes to `r (m r) (S r (m r))` in 3 steps.  `kS_T`: `S (T n) m r` calls `r (m r)` at step `n + 17` for odd `n`.
  `kS_rb`: `S (rb (S S) z n) m r` hands `r` to the base `z` as data, in `1 + 3 n` steps.
* **A branch on a number that came back.**  Let `A₀` be `T m` (`EvenOdd`) after it came through `n + 1` letters.  `B f h A₀` gives `A₀` two arguments, and the second is lost: `branch_blind`: the side `h` never matters
  (`literal_sees`, `through_blind`: on the literal `T 0` it does).  **But the parity still chooses, between `f` and the base: `came_odd`: for odd `m` it goes to `f A₀ ⋯` in `m + 2 n + 23` steps; `came_even`: for even `m`, zero
  included, to `z A₁ ⋯` in `m + 5 n + 24` steps, with `A₁` the term `f A₀` under `n` layers.**
  `keep_odd`, `keep_even` (§128): with `S (S S) (S S) h` for `B f h` the same holds with `h (S S h) A₀` for `f A₀`, in as many steps, so `h` is not spent.  The closed loops of §127 and §128 are not here.

**What is new here.**  A closed counter without `vh` whose program stands in the base of the number is not new: `SelfCount.count` has one with 17 leaves, literal numbers, and the number `k` at step `3 k² + k`.  `Register.round_next`
reads one literal number and keeps a second in a register, with `vh` and states.  New are `read_build` and `go_back` for arbitrary `A`, `f`, `z`, so a word that is built while another is read; a round on numbers that are not literal; and
the branch above.

**What this is not.**  The law of the counter is `n ↦ n + 1`, its run is endless, and no choice depends on the number.  The next number does not depend on the number that is read, except for its layers: the base has put the new letter
on `E` before `E` is read, and reading sets only the time and the number of layers.  One copy of `E` is used up; another stays inside the new number.  The new number acts as the letter on `E` on a first argument only, and it gets more
layers with every round.  In the branch on a number that came back, `T m` is given and not made by the run, and no loop is closed with it.  For a general `f` no loop is given either: what comes back is again a number only if `f E` is a
letter on `E`.
Nothing is said about universality.
-/

namespace ReturnBase
open S10 ParityStack SteeredLoop RaceRound OpenLetter Travel Register
open ParityReader (hdS hdK)
open EvenOdd (B)
open HeadTypes (Hits)

/-! ## Read and build -/

/-- The letter with the code `b` on the rest `N`. -/
def let_ (b N : Term) : Term := S ⬝ S ⬝ b ⬝ (S ⬝ N)
/-- `n` letters on the base `z`. -/
def rb (b z : Term) : Nat → Term
  | 0 => z
  | n + 1 => let_ b (rb b z n)

/-- The word that is built on `A` while `rb b z n` is read. -/
def built (b z : Term) : Nat → Term → Term
  | 0, A => A
  | n + 1, A => built b z n (b ⬝ (S ⬝ rb b z n) ⬝ A)
/-- `built (n + 1)` without its outermost letter. -/
def pre (b z : Term) : Nat → Term → Term
  | 0, A => A
  | n + 1, A => pre b z n (b ⬝ (S ⬝ rb b z (n + 1)) ⬝ A)

theorem built_succ (b z : Term) : ∀ n A, built b z (n + 1) A = b ⬝ (S ⬝ z) ⬝ pre b z n A
  | 0, _ => rfl
  | n + 1, A => built_succ b z n (b ⬝ (S ⬝ rb b z (n + 1)) ⬝ A)

/-- **One letter is read and one is put on `A`.** -/
theorem letter (b N A : Term) : Hd 3 (let_ b N ⬝ A) (N ⬝ (b ⬝ (S ⬝ N) ⬝ A) ⬝ (A ⬝ (b ⬝ (S ⬝ N) ⬝ A))) := .of_runH rfl

/-- **READ AND BUILD.** -/
theorem read_build (b z : Term) : ∀ (n : Nat) (A : Term) (r : List Term), ∃ r',
    Hd (3 * (n + 1)) (on (rb b z (n + 1) ⬝ A) r) (on (z ⬝ built b z (n + 1) A ⬝ (pre b z n A ⬝ built b z (n + 1) A)) r')
  | 0, A, r => ⟨r, (letter b z A).apps r⟩
  | n + 1, A, r =>
    let ⟨r', h⟩ := read_build b z n (b ⬝ (S ⬝ rb b z (n + 1)) ⬝ A) (A ⬝ (b ⬝ (S ⬝ rb b z (n + 1)) ⬝ A) :: r)
    ⟨r', (((letter b (rb b z (n + 1)) A).apps r).trans h).cast (by omega)⟩

/-- The same for every `n`, without the second entry. -/
theorem read_any (b z : Term) : ∀ (n : Nat) (A : Term) (r : List Term), ∃ r', Hd (3 * n) (on (rb b z n ⬝ A) r) (on (z ⬝ built b z n A) r')
  | 0, _, r => ⟨r, .refl _⟩
  | n + 1, A, r => let ⟨_, h⟩ := read_build b z n A r; ⟨_ :: _, h⟩

/-- A transparent layer passes its argument on. -/
theorem layer (P A x : Term) : Hd 2 (cc ⬝ P ⬝ A ⬝ x) (A ⬝ x ⬝ (P ⬝ A ⬝ x)) := .of_runH rfl

/-- **With the code `S S` the new word acts as `A` on its first argument.** -/
theorem through (z : Term) : ∀ (n : Nat) (A x : Term) (r : List Term), ∃ r', Hd (2 * n) (on (built cc z n A ⬝ x) r) (on (A ⬝ x) r')
  | 0, _, _, r => ⟨r, .refl _⟩
  | n + 1, A, x, r =>
    let ⟨r₁, h⟩ := through z n (cc ⬝ (S ⬝ rb cc z n) ⬝ A) x r
    ⟨_ :: r₁, (h.trans ((layer (S ⬝ rb cc z n) A x).apps r₁)).cast (by omega)⟩

/-- **GO BACK**: the base of `E` comes back, with data that act as `f E` on a first argument. -/
theorem go_back (z f : Term) (n : Nat) (r : List Term) : ∃ A₀,
    (∃ r', Hd (3 * n) (on (rb cc z n ⬝ (f ⬝ rb cc z n)) r) (on (z ⬝ A₀) r')) ∧
    ∀ x q, ∃ q', Hd (2 * n) (on (A₀ ⬝ x) q) (on (f ⬝ rb cc z n ⬝ x) q') :=
  ⟨_, read_any cc z n _ r, fun x q => through z n _ x q⟩

/-! ## The closed counter -/

theorem sq (k : Nat) : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by rw [Nat.succ_mul, Nat.mul_succ]; omega

def d : Term := cc ⬝ cc
def Bc : Term := B S d
/-- The base: the whole program of the counter. -/
def be : Term := S ⬝ (S ⬝ Bc) ⬝ S

theorem d_letter (E : Term) : d ⬝ (S ⬝ E) = let_ cc E := rfl

/-- The base puts a letter on `E` and runs `E` on the result. -/
theorem base_rule (E : Term) : ∃ x y z, Hd 8 (be ⬝ E) (E ⬝ let_ cc E ⬝ x ⬝ y ⬝ z) := ⟨_, _, _, .of_runH rfl⟩

/-- `A'` is `A` under `j` transparent layers. -/
inductive Wrap : Nat → Term → Term → Prop
  | zero (A : Term) : Wrap 0 A A
  | succ {j : Nat} {A A' : Term} (P : Term) : Wrap j (cc ⬝ P ⬝ A) A' → Wrap (j + 1) A A'

/-- The numbers of the counter on the base `z`. -/
inductive Num (z : Term) : Nat → Term → Prop
  | zero : Num z 0 z
  | succ {k : Nat} {E E' : Term} : Num z k E → Wrap k (let_ cc E) E' → Num z (k + 1) E'

theorem Wrap.run {j : Nat} {A A' : Term} (h : Wrap j A A') (x : Term) : ∀ r, ∃ r', Hd (2 * j) (on (A' ⬝ x) r) (on (A ⬝ x) r') := by
  induction h with
  | zero => exact fun r => ⟨r, .refl _⟩
  | @succ j A A' P _ ih =>
    intro r
    obtain ⟨r₁, h⟩ := ih r
    exact ⟨_ :: r₁, (h.trans ((layer P A x).apps r₁)).cast (by omega)⟩

/-- **A number on `A` calls its base on `A` under `k` layers.** -/
theorem Num.run {z : Term} {k : Nat} {E : Term} (h : Num z k E) : ∀ A r, ∃ A' r', Hd (k * k + 2 * k) (on (E ⬝ A) r) (on (z ⬝ A') r') ∧ Wrap k A A' := by
  induction h with
  | zero => exact fun A r => ⟨A, r, .refl _, .zero A⟩
  | @succ k E E' _ hw ih =>
    intro A r
    obtain ⟨r₁, h1⟩ := hw.run A r
    obtain ⟨A', r', h2, w⟩ := ih (cc ⬝ (S ⬝ E) ⬝ A) (A ⬝ (cc ⬝ (S ⬝ E) ⬝ A) :: r₁)
    refine ⟨A', r', ((h1.trans ((letter cc E A).apps r₁)).trans h2).cast ?_, .succ _ w⟩
    rw [sq]; omega

/-- The transparent layers (and letters) on the outside of a term. -/
def layers : Term → Nat
  | .app (.app (.app .S .S) _) A => layers A + 1
  | _ => 0

theorem layers_wrap {j : Nat} {A A' : Term} (h : Wrap j A A') : layers A' = layers A + j := by
  induction h with
  | zero => rfl
  | succ P _ ih => rw [ih]; show layers _ + 1 + _ = _; omega

theorem layers_num {z : Term} {k : Nat} {E : Term} (h : Num z (k + 1) E) : layers E = k + 1 := by
  cases h with
  | succ _ w => rw [layers_wrap w]; show 0 + 1 + _ = _; omega

theorem sz_wrap {j : Nat} {A A' : Term} (h : Wrap j A A') : TransferLoop.sz A ≤ TransferLoop.sz A' := by
  induction h with
  | zero => exact Nat.le_refl _
  | succ P _ ih => refine Nat.le_trans ?_ ih; show _ ≤ _ + TransferLoop.sz _; omega

/-- A number `k` has at least `k` leaves more than its base. -/
theorem sz_num {z : Term} {k : Nat} {E : Term} (h : Num z k E) : TransferLoop.sz z + k ≤ TransferLoop.sz E := by
  induction h with
  | zero => omega
  | succ _ w ih =>
    refine Nat.le_trans ?_ (sz_wrap w)
    show _ ≤ TransferLoop.sz (S ⬝ S ⬝ cc) + (1 + TransferLoop.sz _)
    omega

/-- **The term determines the number**, for every base. -/
theorem num_inj {z : Term} : ∀ {j k : Nat} {E : Term}, Num z j E → Num z k E → j = k
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, .zero, h => by have := sz_num h; omega
  | _ + 1, 0, _, h, .zero => by have := sz_num h; omega
  | _ + 1, _ + 1, _, h, h' => by rw [← layers_num h, ← layers_num h']

/-- **GO BACK for every number of the class.** -/
theorem go_back_num {z : Term} {k : Nat} {E : Term} (h : Num z k E) (f : Term) (r : List Term) : ∃ A₀ r',
    Hd (k * k + 2 * k) (on (E ⬝ (f ⬝ E)) r) (on (z ⬝ A₀) r') ∧ ∀ x q, ∃ q', Hd (2 * k) (on (A₀ ⬝ x) q) (on (f ⬝ E ⬝ x) q') := by
  obtain ⟨A', r', h1, w⟩ := h.run (f ⬝ E) r
  exact ⟨A', r', h1, fun x q => w.run x q⟩

/-- **One round.** -/
theorem round {k : Nat} {E : Term} (h : Num be k E) (r : List Term) : ∃ E' r', Num be (k + 1) E' ∧ Hd (k * k + 2 * k + 8) (on (be ⬝ E) r) (on (be ⬝ E') r') := by
  obtain ⟨x, y, z, h1⟩ := base_rule E
  obtain ⟨E', r', h2, w⟩ := h.run (let_ cc E) (x :: y :: z :: r)
  exact ⟨E', r', .succ h w, ((h1.apps r).trans h2).cast (by omega)⟩

/-- The steps of the first `n` rounds. -/
def tm : Nat → Nat
  | 0 => 0
  | n + 1 => tm n + (n * n + 2 * n + 8)

theorem tm_closed : ∀ n, 6 * tm n = n * (2 * (n * n) + 3 * n + 43)
  | 0 => rfl
  | n + 1 => by
    have h := tm_closed n
    have e1 : n * (2 * (n * n) + 3 * n + 43) = 2 * (n * (n * n)) + 3 * (n * n) + 43 * n := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm, Nat.mul_left_comm n 3, Nat.mul_comm n 43]
    have e2 : (n + 1) * (2 * ((n + 1) * (n + 1)) + 3 * (n + 1) + 43) = 2 * ((n + 1) * ((n + 1) * (n + 1))) + 3 * ((n + 1) * (n + 1)) + 43 * (n + 1) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm, Nat.mul_left_comm (n + 1) 3, Nat.mul_comm (n + 1) 43]
    have c : (n + 1) * (n * n + 2 * n + 1) = n * (n * n) + 3 * (n * n) + 3 * n + 1 := by
      rw [Nat.succ_mul, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm n 2]; omega
    rw [e2, sq, c]; rw [e1] at h; show 6 * (tm n + _) = _; omega

/-- **The closed run**: after `n` rounds the base is called on a number `n`. -/
theorem count : ∀ n, ∃ E r, Num be n E ∧ Hd (tm n) (be ⬝ be) (on (be ⬝ E) r)
  | 0 => ⟨be, [], .zero, .refl _⟩
  | n + 1 =>
    let ⟨_, r, hn, h⟩ := count n
    let ⟨E', r', hn', h'⟩ := round hn r
    ⟨E', r', hn', h.trans h'⟩

theorem tm_long : ∀ n, n ≤ tm n
  | 0 => Nat.le_refl _
  | n + 1 => by have := tm_long n; show _ ≤ tm n + _; omega

theorem counter_closed : PureS (be ⬝ be) ∧ TransferLoop.sz (be ⬝ be) = 26 ∧ Race.Endless (be ⬝ be) := by
  have hc : PureS cc := .app .S .S
  have h : PureS be := .app (.app .S (.app .S (.app (.app .S (.app (.app .S (.app .S hc)) .S)) (.app hc hc)))) .S
  refine ⟨.app h h, rfl, fun j => ?_⟩
  obtain ⟨_, _, _, h⟩ := count (j + 1)
  exact h.iter.2 j (tm_long (j + 1))

/-! ## The reads of the counter, with labels -/

/-- Terms over `S`, a labelled copy `zz` of `be` and a labelled copy `ll` of `S`. -/
inductive L | s | zz | ll | ap (x y : L)
local infixl:70 " ∙ " => L.ap
/-- A pure S term without labels. -/
def em : Term → L | .app x y => em x ∙ em y | _ => .s
/-- What `zz` stands for: `be` with the label `ll` on the `S` that goes into the letters. -/
def lbe : L := .s ∙ (.s ∙ em Bc) ∙ .ll
/-- The labels erased. -/
def er : L → Term | .s => S | .zz => be | .ll => S | x ∙ y => er x ⬝ er y

/-- The S-rule at the head. -/
def sH : L → Option L
  | .s ∙ x ∙ y ∙ z => some (x ∙ z ∙ (y ∙ z))
  | .ap g z => (sH g).map (· ∙ z)
  | _ => none
/-- A label at the head is logged (`true` for `zz`, `false` for `ll`) and replaced. -/
def dH : L → Option (Bool × L)
  | .zz => some (true, lbe)
  | .ll => some (false, .s)
  | .ap g z => (dH g).map fun q => (q.1, q.2 ∙ z)
  | .s => none

/-- `Run w n t T`: a run with `n` S-steps and the log `w`. -/
inductive Run : List Bool → Nat → L → L → Prop
  | refl (t : L) : Run [] 0 t t
  | st {w n t t₁ T} : sH t = some t₁ → Run w n t₁ T → Run w (n + 1) t T
  | rd {w n b t t₁ T} : dH t = some (b, t₁) → Run w n t₁ T → Run (b :: w) n t T

theorem excl : ∀ {t : L} {u : L} {q : Bool × L}, sH t = some u → dH t = some q → False := by
  intro t
  induction t with
  | s => intro _ _ h; cases h
  | zz => intro _ _ h; cases h
  | ll => intro _ _ h; cases h
  | ap g z ih _ =>
    intro u q h1 h2
    unfold sH at h1
    split at h1
    · rename_i e; cases e; simp [dH] at h2
    · rename_i g' z' _ e
      cases e
      simp only [dH] at h2
      cases hs : sH g with
      | none => simp [hs] at h1
      | some _ =>
        cases hd : dH g with
        | none => simp [hd] at h2
        | some _ => exact ih hs hd
    · cases h1

theorem Run.trans {w w' n m t u T} (h : Run w n t u) (h' : Run w' m u T) : Run (w ++ w') (n + m) t T := by
  induction h with
  | refl => rw [Nat.zero_add]; exact h'
  | st h1 _ ih => rw [Nat.succ_add]; exact .st h1 (ih h')
  | rd h1 _ ih => exact .rd h1 (ih h')
theorem Run.cast {w w' n m t T} (h : Run w n t T) (e : w = w') (e' : n = m) : Run w' m t T := e ▸ e' ▸ h

/-- Determinism: of two runs from one term, one extends the other. -/
theorem Run.det {w n t T} (h : Run w n t T) : ∀ {w' n' T'}, Run w' n' t T' → w <+: w' ∨ (w' <+: w ∧ n' ≤ n) := by
  induction h with
  | refl => exact fun _ => .inl (List.nil_prefix)
  | st h1 _ ih =>
    intro w' n' T' h'
    cases h' with
    | refl => exact .inr ⟨List.nil_prefix, Nat.zero_le _⟩
    | st h2 h' =>
      rw [h1] at h2; cases h2
      rcases ih h' with h | ⟨h, e⟩
      · exact .inl h
      · exact .inr ⟨h, Nat.succ_le_succ e⟩
    | rd h2 _ => exact (excl h1 h2).elim
  | rd h1 _ ih =>
    intro w' n' T' h'
    cases h' with
    | refl => exact .inr ⟨List.nil_prefix, Nat.zero_le _⟩
    | st h2 _ => exact (excl h2 h1).elim
    | rd h2 h' =>
      rw [h1] at h2; cases h2
      rcases ih h' with h | ⟨h, e⟩
      · exact .inl ((let ⟨x, hx⟩ := h; ⟨x, congrArg (List.cons _) hx⟩))
      · exact .inr ⟨(let ⟨x, hx⟩ := h; ⟨x, congrArg (List.cons _) hx⟩), e⟩

def ons (t : L) (r : List L) : L := r.foldl L.ap t

theorem sH_app {t u : L} (h : sH t = some u) (z : L) : sH (t ∙ z) = some (u ∙ z) := by
  unfold sH
  split
  · rename_i e; cases e; simp [sH] at h
  · rename_i e; cases e; rw [h]; rfl
  · rename_i h1 h2; exact (h2 _ _ rfl).elim

theorem Run.app {w n t T} (h : Run w n t T) (z : L) : Run w n (t ∙ z) (T ∙ z) := by
  induction h with
  | refl => exact .refl _
  | st h1 _ ih => exact .st (sH_app h1 z) ih
  | rd h1 _ ih => exact .rd (by simp only [dH, h1]; rfl) ih
theorem Run.apps {w n t T} (h : Run w n t T) : ∀ r, Run w n (ons t r) (ons T r)
  | [] => h
  | z :: r => (h.app z).apps r

/-- Letters, layers and numbers with labels. -/
def lD (N : L) : L := em d ∙ (.ll ∙ N)
inductive LWrap : Nat → L → L → Prop
  | zero (A : L) : LWrap 0 A A
  | succ {j : Nat} {A A' : L} (P : L) : LWrap j (em cc ∙ P ∙ A) A' → LWrap (j + 1) A A'
inductive LNum : Nat → L → Prop
  | zero : LNum 0 .zz
  | succ {k : Nat} {E E' : L} : LNum k E → LWrap k (lD E) E' → LNum (k + 1) E'

theorem llayer (P A x : L) : Run [] 2 (em cc ∙ P ∙ A ∙ x) (A ∙ x ∙ (P ∙ A ∙ x)) := .st rfl (.st rfl (.refl _))

/-- A letter: one read of `ll`. -/
theorem lletter (N A : L) : Run [false] 3 (lD N ∙ A) (N ∙ (em cc ∙ (.ll ∙ N) ∙ A) ∙ (A ∙ (em cc ∙ (.ll ∙ N) ∙ A))) :=
  .st rfl (.st rfl (.rd rfl (.st rfl (.refl _))))

/-- The base: one read of `zz`, and one of `ll` for the term `ll E` it has made. -/
theorem lbase (E : L) : ∃ x y z, Run [true, false] 8 (.zz ∙ E) (E ∙ lD E ∙ x ∙ y ∙ z) :=
  ⟨_, _, _, .rd rfl (.st rfl (.st rfl (.st rfl (.st rfl (.st rfl (.st rfl (.st rfl (.rd rfl (.st rfl (.refl _))))))))))⟩

theorem LWrap.run {j : Nat} {A A' : L} (h : LWrap j A A') (x : L) : ∀ r, ∃ r', Run [] (2 * j) (ons (A' ∙ x) r) (ons (A ∙ x) r') := by
  induction h with
  | zero => exact fun r => ⟨r, .refl _⟩
  | @succ j A A' P _ ih =>
    intro r
    obtain ⟨r₁, h⟩ := ih r
    exact ⟨_ :: r₁, (h.trans ((llayer P A x).apps r₁)).cast rfl (by omega)⟩

theorem LNum.run {k : Nat} {E : L} (h : LNum k E) : ∀ A r, ∃ A' r', Run (List.replicate k false) (k * k + 2 * k) (ons (E ∙ A) r) (ons (.zz ∙ A') r') ∧ LWrap k A A' := by
  induction h with
  | zero => exact fun A r => ⟨A, r, .refl _, .zero A⟩
  | @succ k E E' _ hw ih =>
    intro A r
    obtain ⟨r₁, h1⟩ := hw.run A r
    obtain ⟨A', r', h2, w⟩ := ih (em cc ∙ (.ll ∙ E) ∙ A) (A ∙ (em cc ∙ (.ll ∙ E) ∙ A) :: r₁)
    refine ⟨A', r', ((h1.trans ((lletter E A).apps r₁)).trans h2).cast rfl ?_, .succ _ w⟩
    rw [sq]; omega

theorem lround {k : Nat} {E : L} (h : LNum k E) (r : List L) : ∃ E' r', LNum (k + 1) E' ∧
    Run (true :: List.replicate (k + 1) false) (k * k + 2 * k + 8) (ons (.zz ∙ E) r) (ons (.zz ∙ E') r') := by
  obtain ⟨x, y, z, h1⟩ := lbase E
  obtain ⟨E', r', h2, w⟩ := h.run (lD E) (x :: y :: z :: r)
  exact ⟨E', r', .succ h w, ((h1.apps r).trans h2).cast rfl (by omega)⟩

/-- The reads of the first `n` rounds: in round `k` the base and `k + 1` times `ll`. -/
def lw : Nat → List Bool
  | 0 => []
  | n + 1 => lw n ++ true :: List.replicate (n + 1) false

/-- **The closed run with all its reads.** -/
theorem lcount : ∀ n, ∃ E r, LNum n E ∧ Run (lw n) (tm n) (.zz ∙ .zz) (ons (.zz ∙ E) r)
  | 0 => ⟨.zz, [], .zero, .refl _⟩
  | n + 1 =>
    let ⟨_, r, hn, h⟩ := lcount n
    let ⟨E', r', hn', h'⟩ := lround hn r
    ⟨E', r', hn', h.trans h'⟩

/-- **There are no other reads.** -/
theorem reads_only {w m T} (h : Run w m (.zz ∙ .zz) T) : ∃ n, w <+: lw n := by
  obtain ⟨_, _, _, h'⟩ := lcount (m + 1)
  rcases h.det h' with h | ⟨_, e⟩
  · exact ⟨_, h⟩
  · exact absurd e (by have := tm_long (m + 1); omega)

theorem er_start : er (.zz ∙ .zz) = be ⬝ be := rfl

theorem er_d : ∀ {t b u}, dH t = some (b, u) → er u = er t := by
  intro t
  induction t with
  | s => intro _ _ h; cases h
  | zz => intro _ _ h; cases h; rfl
  | ll => intro _ _ h; cases h; rfl
  | ap g z ih _ =>
    intro b u h
    simp only [dH] at h
    cases hd : dH g with
    | none => simp [hd] at h
    | some q => rw [hd] at h; cases h; show er q.2 ⬝ _ = er g ⬝ _; rw [ih (b := q.1) (u := q.2) hd]

theorem er_s : ∀ {t u}, sH t = some u → Hd 1 (er t) (er u) := by
  intro t
  induction t with
  | s => intro _ h; cases h
  | zz => intro _ h; cases h
  | ll => intro _ h; cases h
  | ap g z ih _ =>
    intro u h
    unfold sH at h
    split at h
    · rename_i e; cases e; cases h; exact .of_runH rfl
    · rename_i e; cases e
      cases hs : sH g with
      | none => simp [hs] at h
      | some g' => rw [hs] at h; cases h; exact (ih hs).apps [er z]
    · cases h

/-- **Erasing the labels gives the head run of the pure S term, step for step.** -/
theorem Run.er {w n t T} (h : Run w n t T) : Hd n (er t) (er T) := by
  induction h with
  | refl => exact .refl _
  | st h1 _ ih => exact ((er_s h1).trans ih).cast (by omega)
  | rd h1 _ ih => rw [← er_d h1]; exact ih

theorem er_wrap {j A A'} (h : LWrap j A A') : Wrap j (er A) (er A') := by
  induction h with
  | zero => exact .zero _
  | succ P _ ih => exact .succ (er P) ih
/-- The labelled numbers are the numbers of `Num`. -/
theorem er_num {k E} (h : LNum k E) : Num be k (er E) := by
  induction h with
  | zero => exact .zero
  | succ _ w ih => exact .succ ih (er_wrap w)

/-! ## With `vh`: a visitor that is called, and literal data -/

/-- The letter `S (S vh)`. -/
def qq : Term := S ⬝ p

/-- **The visitor `E` is called** on the rest `M E`; further entries of the tape are forgotten. -/
theorem visit (M E : Term) (s : List Term) : Rd 18 (on (qq ⬝ M ⬝ E) s) (E ⬝ (M ⬝ E)) := fun t r => by
  obtain ⟨r₁, h1⟩ := runs (on (qq ⬝ M ⬝ E) s) t r
  have h2 : Hd 2 (qq ⬝ M ⬝ E) (vh ⬝ (M ⬝ E) ⬝ (E ⬝ (M ⬝ E))) := .of_runH rfl
  obtain ⟨t', r', h3⟩ := drop (M ⬝ E) (E ⬝ (M ⬝ E)) (s ++ S ⬝ (J cc ⬝ on (qq ⬝ M ⬝ E) s) :: on (qq ⬝ M ⬝ E) s ⬝ uu cc (on (qq ⬝ M ⬝ E) s) :: r₁)
  have h4 := h2.apps (s ++ S ⬝ (J cc ⬝ on (qq ⬝ M ⬝ E) s) :: on (qq ⬝ M ⬝ E) s ⬝ uu cc (on (qq ⬝ M ⬝ E) s) :: r₁)
  rw [List.foldl_append] at h4
  exact ⟨t', r', h1.trans (h4.trans h3)⟩

/-- The rest that a called visitor gets passes the next visitor on. -/
theorem visit_next (N a a' : Term) : Hd 1 (S ⬝ N ⬝ a ⬝ a') (N ⬝ a' ⬝ (a ⬝ a')) := half_rule N a a'

/-- `n` letters `qq` on `z`. -/
def qn (z : Term) : Nat → Term
  | 0 => z
  | n + 1 => qq ⬝ qn z n

/-- **Data of the form `qq N'` reach the base literally.** -/
theorem literal (z N' : Term) : ∀ (n : Nat) (s : List Term), ∃ s', Rd (36 * n) (on (qn z n ⬝ (qq ⬝ N')) s) (on (z ⬝ (qq ⬝ N')) s')
  | 0, s => ⟨s, .refl _⟩
  | n + 1, s =>
    let ⟨s', h⟩ := literal z N' n [N' ⬝ (qn z n ⬝ (qq ⬝ N'))]
    ⟨s', (((visit (qn z n) (qq ⬝ N') s).trans (visit N' (qn z n ⬝ (qq ⬝ N')) [])).trans h).cast (by omega)⟩

/-- **A constant side**: the signal does not depend on `E`. -/
theorem signal (sig E t : Term) (r : List Term) : ∃ r', Hd 28 (on (g ⬝ (J cc ⬝ (v ⬝ sig ⬝ E)) ⬝ t) r) (on sig r') :=
  let ⟨t₁, r₁, h1⟩ := const sig E t r
  let ⟨r₂, h2⟩ := runs sig t₁ r₁
  ⟨_ :: _ :: r₂, h1.trans h2⟩

/-! ## The third argument waits -/

theorem nK_step {t u : Term} (h : Step t u) : Race.nK t = 0 → Race.nK u = 0 := by
  induction h with
  | S f g x => simp only [Race.nK]; omega
  | K x y => simp only [Race.nK]; omega
  | I x => simp only [Race.nK]; omega
  | left x _ ih => simp only [Race.nK]; intro h; have := ih (by omega); omega

theorem nK_head : ∀ {t : Term}, Race.nK t = 0 → hdK t = false
  | .S, _ => rfl
  | .K, h => nomatch h
  | .I, _ => rfl
  | .app f x, h => nK_head (t := f) (by simp only [Race.nK] at h; omega)

/-- Without `K` in the term, `K` does not come to the head. -/
theorem no_K {t : Term} (h : Race.nK t = 0) : ¬ Hits t := by
  rintro ⟨N, w, h1, h2⟩
  induction h1 with
  | refl => rw [nK_head h] at h2; cases h2
  | step hs _ _ ih => exact ih (nK_step (step?_sound hs) h) h2

theorem hdK_eq : ∀ (l : List Term) (t : Term), hdK (on t l) = hdK t
  | [], _ => rfl
  | a :: l, t => hdK_eq l (t ⬝ a)
theorem hdS_eq : ∀ (l : List Term) (t : Term), hdS (on t l) = hdS t
  | [], _ => rfl
  | a :: l, t => hdS_eq l (t ⬝ a)

theorem tower_em : ∀ t : Term, SlotToll.Tower t ∨ ¬ SlotToll.Tower t
  | .S => .inl .S
  | .K => .inr fun h => nomatch h
  | .I => .inr fun h => nomatch h
  | .app .S t => (tower_em t).elim (fun h => .inl (.app h)) fun h => .inr fun h' => by cases h' with | app h' => exact h h'
  | .app .K _ => .inr fun h => nomatch h
  | .app .I _ => .inr fun h => nomatch h
  | .app (.app _ _) _ => .inr fun h => nomatch h

/-- A tower on two terms with an inert head calls one of them. -/
theorem tower_waits {W : Term} (hW : SlotToll.Tower W) : ∀ {u w : Term}, hdS u = false → hdK u = false → hdS w = false → hdK w = false →
    ∀ r, ¬ Hits (on (W ⬝ u ⬝ w) r) := by
  induction hW with
  | S =>
    intro u w h1 h2 _ _ r
    cases r with
    | nil => exact Invisible.no_hit (.refl _) rfl rfl
    | cons b r =>
      exact Forget.not_hits ((half_rule u w b).apps r) ((hdK_eq r _).trans h2) ((hdS_eq r _).trans h1)
  | @app W _ ih =>
    intro u w h1 h2 h3 h4 r h
    exact ih h3 h4 (w := u ⬝ w) h1 h2 r ((Forget.hits_hd ((half_rule W u w).apps r)).1 h)

/-- **The third argument waits**: for every `k` without `K`, nothing below the two inert arguments `I`, `I` comes to the head before one of them. -/
theorem third_waits {k : Term} (hk : Race.nK k = 0) (r : List Term) : ¬ Hits (on (k ⬝ I ⬝ I) r) := by
  rcases tower_em k with h | h
  · exact tower_waits h rfl rfl rfl rfl r
  · have hI : ¬ SlotToll.Tower I := fun h => nomatch h
    exact fun h' => no_K (t := k ⬝ I ⬝ I) (by simp only [Race.nK]; omega) ((two_hits h hI hI r []).1 h')

/-! ## Where the third argument is reached -/

/-- **The program `S`, a tower, and `S S S`, which is run: the third argument comes up with two arguments.** -/
theorem kS (m r : Term) : Hd 3 (S ⬝ (S ⬝ S ⬝ S) ⬝ m ⬝ r) (r ⬝ (m ⬝ r) ⬝ (S ⬝ r ⬝ (m ⬝ r))) := .of_runH rfl

theorem on_app (t : Term) (l r : List Term) : on (on t l) r = on t (l ++ r) := List.foldl_append.symm

/-- The program `S` on an odd number of `EvenOdd`: the third argument is called. -/
theorem kS_T (m r : Term) (k : Nat) (s : List Term) : ∃ l,
    Hd (2 * k + 1 + 17) (on (S ⬝ EvenOdd.T (2 * k + 1) ⬝ m ⬝ r) s) (on (r ⬝ (m ⬝ r)) l) := by
  obtain ⟨t, s', h⟩ := EvenOdd.tower_run (2 * k + 1) r (m ⬝ r) s
  obtain ⟨l, e⟩ := EvenOdd.y_odd r (m ⬝ r) k
  rw [e] at h
  obtain ⟨l', h2⟩ := runs (on (r ⬝ (m ⬝ r)) l) t s'
  have h3 := ((half_rule (EvenOdd.T (2 * k + 1)) m r).apps s).trans (h.trans h2)
  rw [show ∀ a b : Term, on (on (r ⬝ (m ⬝ r)) l ⬝ a ⬝ b) l' = on (r ⬝ (m ⬝ r)) (l ++ a :: b :: l') from fun a b => EvenOdd.on_on _ l a (b :: l')] at h3
  exact ⟨_, h3.cast (by omega)⟩

/-- The program `S` on a number of this file: the third argument becomes the data of the base. -/
theorem kS_rb (z m r : Term) (n : Nat) (s : List Term) : ∃ s', Hd (1 + 3 * n) (on (S ⬝ rb cc z n ⬝ m ⬝ r) s) (on (z ⬝ built cc z n r) s') :=
  let ⟨s', h⟩ := read_any cc z n r ((m ⬝ r) :: s)
  ⟨s', ((half_rule _ m r).apps s).trans h⟩

/-! ## A branch on a number that came back -/

/-- **The second argument of a word that came through is a leftover**; the old second argument lies `n + 1` places further down. -/
theorem through_two (z : Term) : ∀ (n : Nat) (A x : Term) (r : List Term), ∃ l, l.length = n ∧
    Hd (2 * (n + 1)) (on (built cc z (n + 1) A ⬝ x) r) (on (A ⬝ x ⬝ (S ⬝ rb cc z n ⬝ A ⬝ x)) (l ++ r))
  | 0, A, x, r => ⟨[], rfl, (layer (S ⬝ z) A x).apps r⟩
  | n + 1, A, x, r => by
    obtain ⟨l, e, h⟩ := through_two z n (cc ⬝ (S ⬝ rb cc z (n + 1)) ⬝ A) x r
    exact ⟨_ :: l, by rw [List.length_cons, e], (h.trans ((layer (S ⬝ rb cc z (n + 1)) A x).apps (_ :: (l ++ r)))).cast (by omega)⟩

/-- `B f h` on `T m` that came through `n + 1` letters writes `y m` with the sides `f A₀` and a leftover; `h` is not in it. -/
theorem came_state (z f h : Term) (n m : Nat) (r : List Term) : ∃ t r', Hd (m + 2 * n + 10) (on (B f h ⬝ built cc z (n + 1) (EvenOdd.T m)) r)
    (on (g ⬝ (J cc ⬝ EvenOdd.y (f ⬝ built cc z (n + 1) (EvenOdd.T m)) (S ⬝ rb cc z n ⬝ EvenOdd.T m ⬝ (f ⬝ built cc z (n + 1) (EvenOdd.T m))) m) ⬝ t) r') := by
  obtain ⟨x, h1⟩ := EvenOdd.branch_rule f h (built cc z (n + 1) (EvenOdd.T m))
  obtain ⟨l, _, h2⟩ := through_two z n (EvenOdd.T m) (f ⬝ built cc z (n + 1) (EvenOdd.T m)) (_ :: x :: r)
  obtain ⟨t, s, h3⟩ := EvenOdd.tower_run m _ _ (l ++ _ :: x :: r)
  exact ⟨t, s, (((h1.apps r).trans h2).trans h3).cast (by omega)⟩

/-- **The side `h` is lost**: after one letter or more it never matters, for every `m`. -/
theorem branch_blind (z f h h' : Term) (n m : Nat) (r r' : List Term) :
    Hits (on (B f h ⬝ built cc z (n + 1) (EvenOdd.T m)) r) ↔ Hits (on (B f h' ⬝ built cc z (n + 1) (EvenOdd.T m)) r') := by
  obtain ⟨t, s, a⟩ := came_state z f h n m r
  obtain ⟨t', s', b⟩ := came_state z f h' n m r'
  exact (Forget.hits_hd a).trans ((OneStack.state_blind _ _ _ _ _ _).trans (Forget.hits_hd b).symm)

/-- On the literal number `h` does matter, -/
theorem literal_sees : Hits (B S K ⬝ EvenOdd.T 0) := ⟨21, _, .of_runH rfl, rfl⟩
/-- on the number that came through one letter it does not: to act alike on a first argument is not enough for `B`. -/
theorem through_blind : ¬ Hits (B S K ⬝ built cc S 1 (EvenOdd.T 0)) := fun h =>
  no_K (by decide) ((branch_blind S S K S 0 0 [] []).1 h)

theorem came (z f h : Term) (n m : Nat) (r : List Term) : ∃ r', Hd (m + 2 * n + 23) (on (B f h ⬝ built cc z (n + 1) (EvenOdd.T m)) r)
    (on (EvenOdd.y (f ⬝ built cc z (n + 1) (EvenOdd.T m)) (S ⬝ rb cc z n ⬝ EvenOdd.T m ⬝ (f ⬝ built cc z (n + 1) (EvenOdd.T m))) m) r') := by
  obtain ⟨t, s, h1⟩ := came_state z f h n m r
  obtain ⟨r', h2⟩ := runs (EvenOdd.y (f ⬝ built cc z (n + 1) (EvenOdd.T m)) (S ⬝ rb cc z n ⬝ EvenOdd.T m ⬝ (f ⬝ built cc z (n + 1) (EvenOdd.T m))) m) t s
  exact ⟨_ :: _ :: r', (h1.trans h2).cast (by omega)⟩

/-- **Odd: `f` is called on the number that came back.** -/
theorem came_odd (z f h : Term) (n k : Nat) (r : List Term) : ∃ r',
    Hd (2 * k + 1 + 2 * n + 23) (on (B f h ⬝ built cc z (n + 1) (EvenOdd.T (2 * k + 1))) r) (on (f ⬝ built cc z (n + 1) (EvenOdd.T (2 * k + 1))) r') := by
  obtain ⟨r', h1⟩ := came z f h n (2 * k + 1) r
  obtain ⟨l, e⟩ := EvenOdd.y_odd (f ⬝ built cc z (n + 1) (EvenOdd.T (2 * k + 1)))
    (S ⬝ rb cc z n ⬝ EvenOdd.T (2 * k + 1) ⬝ (f ⬝ built cc z (n + 1) (EvenOdd.T (2 * k + 1)))) k
  rw [e, on_app] at h1
  exact ⟨_ :: (l ++ r'), h1⟩

/-- **Even, zero included: the base `z` is called**, with `f` on the number as data. -/
theorem came_even (z f h : Term) (n k : Nat) (r : List Term) : ∃ r',
    Hd (2 * k + 5 * n + 24) (on (B f h ⬝ built cc z (n + 1) (EvenOdd.T (2 * k))) r) (on (z ⬝ built cc z n (f ⬝ built cc z (n + 1) (EvenOdd.T (2 * k)))) r') := by
  obtain ⟨r', h1⟩ := came z f h n (2 * k) r
  obtain ⟨l, e⟩ := EvenOdd.y_front (f ⬝ built cc z (n + 1) (EvenOdd.T (2 * k)))
    (S ⬝ rb cc z n ⬝ EvenOdd.T (2 * k) ⬝ (f ⬝ built cc z (n + 1) (EvenOdd.T (2 * k)))) 0 k
  rw [Nat.zero_add] at e
  rw [e, on_app] at h1
  obtain ⟨s, h2⟩ := kS_rb z (EvenOdd.T (2 * k)) (f ⬝ built cc z (n + 1) (EvenOdd.T (2 * k))) n (l ++ r')
  exact ⟨s, (h1.trans h2).cast (by omega)⟩

/-! ## The same with a program that is not spent

`A = S (S S) (S S)` puts `h (S S h)` in the place of the side `f`, so `h` is called on the number and is still there. -/

theorem keep_rule (h E : Term) : Hd 5 (S ⬝ cc ⬝ cc ⬝ h ⬝ E) (E ⬝ (h ⬝ (cc ⬝ h) ⬝ E) ⬝ (h ⬝ E ⬝ (h ⬝ (cc ⬝ h) ⬝ E))) := .of_runH rfl

theorem keep (z h : Term) (n m : Nat) (r : List Term) : ∃ r', Hd (m + 2 * n + 23) (on (S ⬝ cc ⬝ cc ⬝ h ⬝ built cc z (n + 1) (EvenOdd.T m)) r)
    (on (EvenOdd.y (h ⬝ (cc ⬝ h) ⬝ built cc z (n + 1) (EvenOdd.T m))
      (S ⬝ rb cc z n ⬝ EvenOdd.T m ⬝ (h ⬝ (cc ⬝ h) ⬝ built cc z (n + 1) (EvenOdd.T m))) m) r') := by
  obtain ⟨l, _, h2⟩ := through_two z n (EvenOdd.T m) (h ⬝ (cc ⬝ h) ⬝ built cc z (n + 1) (EvenOdd.T m)) (_ :: r)
  obtain ⟨t, s, h3⟩ := EvenOdd.tower_run m _ _ (l ++ _ :: r)
  obtain ⟨r', h4⟩ := runs _ t s
  exact ⟨_ :: _ :: r', (((((keep_rule h (built cc z (n + 1) (EvenOdd.T m))).apps r).trans h2).trans h3).trans h4).cast (by omega)⟩

/-- **Odd: `h` is called with itself and the number that came back.** -/
theorem keep_odd (z h : Term) (n k : Nat) (r : List Term) : ∃ r',
    Hd (2 * k + 1 + 2 * n + 23) (on (S ⬝ cc ⬝ cc ⬝ h ⬝ built cc z (n + 1) (EvenOdd.T (2 * k + 1))) r)
      (on (h ⬝ (cc ⬝ h) ⬝ built cc z (n + 1) (EvenOdd.T (2 * k + 1))) r') := by
  obtain ⟨r', h1⟩ := keep z h n (2 * k + 1) r
  obtain ⟨l, e⟩ := EvenOdd.y_odd (h ⬝ (cc ⬝ h) ⬝ built cc z (n + 1) (EvenOdd.T (2 * k + 1)))
    (S ⬝ rb cc z n ⬝ EvenOdd.T (2 * k + 1) ⬝ (h ⬝ (cc ⬝ h) ⬝ built cc z (n + 1) (EvenOdd.T (2 * k + 1)))) k
  rw [e, on_app] at h1
  exact ⟨_ :: (l ++ r'), h1⟩

/-- **Even, zero included: the base `z` is called**, with the same call of `h` as data, under `n` layers. -/
theorem keep_even (z h : Term) (n k : Nat) (r : List Term) : ∃ r',
    Hd (2 * k + 5 * n + 24) (on (S ⬝ cc ⬝ cc ⬝ h ⬝ built cc z (n + 1) (EvenOdd.T (2 * k))) r)
      (on (z ⬝ built cc z n (h ⬝ (cc ⬝ h) ⬝ built cc z (n + 1) (EvenOdd.T (2 * k)))) r') := by
  obtain ⟨r', h1⟩ := keep z h n (2 * k) r
  obtain ⟨l, e⟩ := EvenOdd.y_front (h ⬝ (cc ⬝ h) ⬝ built cc z (n + 1) (EvenOdd.T (2 * k)))
    (S ⬝ rb cc z n ⬝ EvenOdd.T (2 * k) ⬝ (h ⬝ (cc ⬝ h) ⬝ built cc z (n + 1) (EvenOdd.T (2 * k)))) 0 k
  rw [Nat.zero_add] at e
  rw [e, on_app] at h1
  obtain ⟨s, h2⟩ := kS_rb z (EvenOdd.T (2 * k)) (h ⬝ (cc ⬝ h) ⬝ built cc z (n + 1) (EvenOdd.T (2 * k))) n (l ++ r')
  exact ⟨s, (h1.trans h2).cast (by omega)⟩

end ReturnBase
