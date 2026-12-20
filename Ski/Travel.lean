import Ski.SelfWrite
import Ski.Invisible
open Term HnfS

/-!
# The writer travels in the rest: a round that returns, a tape of programs, pushes for ever (UNIV-P4-FEEDBACK §119, §120)

Notes: `notes/UNIV-P4-FEEDBACK.md` §119, §120; `notes/checks/univ/fb145_travel.py`, `fb146_push.py`.

**Setting.**  As in `OpenLetter`: plain head reduction, `Hd n t t'` for `n` head steps, `on t r` for `t` on the list `r`, `J e = S (S S e)`,
`U A M = S (S M) A`, the opener `g = S (S (S S)) S`.  The code is `cc = S S`.  The writer is `v = S (S g) (J cc)`, and `vh = S v`.  Parts written as variables are
arbitrary terms.

**The state** is `g (J cc Z) ⋯`, with `Z` the tape.  `Rd n Z Z'` says: from `g (J cc Z) t` with any `t` and any list below, the state `g (J cc Z') ⋯` is reached in `n` steps;
`Z'` is literal, only what lies below is not stated.  `write` (2 steps): `v Z` becomes `g (J cc Z) ⋯`.  `runs` (13 steps): the state `g (J cc Z) ⋯` runs the tape, `Z X (Z u) ⋯`, with
`X = S (J cc Z)` the whole state.  So a tape that ends in a writer makes the next state itself.

* **DEC** (`dec_round`): `Rd 18 (J d N v) (N v)`, for every `d` and `N`.  `dec`: the number `J d ^ (i + j) (b)` becomes `J d ^ j (b)` in `18 i` steps.  `dec_base`: the base `b` is
  at the head at step `18 m + 13`, with `v` on top.  `dec_closed`: a pure S start with `4 m + 24` leaves.
  This is a pop: `N` is a part of `J d N`, and the round only puts it on the writer again.  `d` is never read, and the number can only shrink.
* **A tape of programs.**  A symbol `a` on the rest `Z` is `sy a Z = a vh Z`.  The program `pr [B₁, …, B_j]` is `S (U (B₁ vh) (⋯ (U (B_j vh) v)))`.
  **`replace`: a symbol `pr Bs` on top is replaced by the word `Bs`, the last symbol on top, in `16 + 2 j` steps**, for every list `Bs` of terms and every rest.  `push_one`: `j = 1`; `erase`: `j = 0`.
* **A whole tape** (`Runs`, `Runs.rd`): the iteration, with the sum of the steps.  `double_run`: `D = pr [E, E]`, `E = pr []`: the tape `D ^ m` on any rest is used up in `52 m` steps;
  `double_base`: a base symbol `F` is at the head at step `52 m + 13`.  No doubled number is made: the two `E` are used up before the next `D` is read, so the tape never has more than `m + 1`
  symbols (by hand).
* **Every such tape runs empty** (`runs_empty`): `Prog` is the least class with `pr Bs` for every list `Bs` of its members; every tape of symbols from `Prog` with writer `vh` is used up, on any rest `Z`.
  The state is then `Z`, which runs next, so this does not mean that the machine stops.  The proof is by induction on `Prog`.  Beside it: a program is larger than each symbol that it writes
  (`smaller`), so none writes itself (`not_self`, which alone would not exclude longer cycles).
* **Other programs**, with exact steps from `g`: `rewrite` (`S S A` becomes `A`, 18), `sy_S` (17), and `push_state` (`S (S S)`, 19): the next state is `g (l cc L)`, a race letter on the
  whole old state `L`.  `pop`: `S S` runs the rest at once.  `letter`, `skip`, `replace_letter`: letters `S a N` on `vh`.
* **Pushes for ever** (`pushes`): from the tape `w Z 0 = S (S S) vh Z` the states `g (J cc (w Z k))` are reached at step `9 k² + 37 k`, and the push `g (l cc (J cc (w Z k)))` is `19 + 10 k` steps
  later (`push_at`), for every `k` and `Z`.  `push_round`: one whole round, from `w Z k` to the larger `w Z (k + 1)`, in `46 + 18 k` steps.  `pushes_endless`; `pushes_closed`: a pure S start with `28` leaves.
* **INSTALL** (`install`): any term `b` is planted beside a code `g X`, in 13 steps.
* **The two-entry law** (`two_dead`, `two_hits`): if `W`, `u₁`, `u₂` are no towers, the run of `W u₁ u₂` never touches what lies below; for a tower `W` it does (`tower_takes`).
  `W` may be any term; it need not be closed.
* **What `k X G` cannot write** (`no_letter`): `k` is a term without unknowns, `X` is an unknown, and `G` and the entries below are other unknowns.  In no state of the run does an entry hold
  a term `J E A` with `X` in `E`, none of the lower unknowns in `E`, and one of them in `A`.  So a letter with the state in its code, the number in its rest and nothing
  of the number in its code is not made while both are unknowns.  Codes such as `X G` are not excluded: there are programs `k` that make a letter `J (X G) A` with `G` in `A`
  (§118, `fb144_peek.py`).

**What this is not.**  In DEC and on the tapes of `Prog` the number is given at the start, and the machine only uses up what was written there: a tape may get longer for a while (`D` becomes two
symbols), but it always runs empty.  With the symbols `pr Bs` a round sees its top symbol and nothing else (`sy_S` and `push_state` hand the rest or the whole state
to a program): there is no branch that depends on a number, no state beside the tape, and no stop signal.  `pushes` makes ever
larger states, but the run has no end and no verdict that depends on `k`.  `no_letter` is about unknowns: a run that runs `X` or `G`, as DEC does, is not limited by it, and
it does not cover an `E` that holds an unknown from `G` down.  It is about entries of the stack, with bare unknowns `X` and `G`: an `X` with a known front, or a `G` that holds `X`, as in PEEK (§118),
is not covered.  `OneStack` shows that what lies below a state is never read, and treats a wider class of symbols, with a main loop.  Nothing is said about universality.
-/

namespace Travel
open S10 ParityReader ParityStack SteeredLoop RaceRound OpenLetter
open SelfCount (nm)
open SlotToll (Tower)
open HeadTypes (Hits)

/-! ## The joints -/

/-- The code. -/
def cc : Term := S ⬝ S
/-- The writer for the code `c`. -/
def wv (c : Term) : Term := S ⬝ (S ⬝ g) ⬝ J c
def v : Term := wv cc
def vh : Term := S ⬝ v

/-- The writer makes a state. -/
theorem write (c Z : Term) : Hd 2 (wv c ⬝ Z) (g ⬝ (J c ⬝ Z) ⬝ (Z ⬝ (J c ⬝ Z))) := .of_runH rfl
theorem hat (p Z : Term) : Hd 1 (vh ⬝ p ⬝ Z) (v ⬝ Z ⬝ (p ⬝ Z)) := .of_runH rfl
theorem J_rule (e N x : Term) : Hd 3 (J e ⬝ N ⬝ x) (x ⬝ (N ⬝ x) ⬝ (e ⬝ x ⬝ (N ⬝ x))) := .of_runH rfl

/-- The second argument that OPEN makes for the code `c` and the rest `Z`. -/
def uu (c Z : Term) : Term := c ⬝ (S ⬝ (J c ⬝ Z)) ⬝ (Z ⬝ (S ⬝ (J c ⬝ Z)))

/-- OPEN for any rest `Z`, not only `S N`. -/
theorem opens_any (c Z t : Term) : ∃ x y z, Hd 11 (g ⬝ (J c ⬝ Z) ⬝ t)
    (c ⬝ (S ⬝ (J c ⬝ Z)) ⬝ (Z ⬝ (S ⬝ (J c ⬝ Z))) ⬝ (Z ⬝ uu c Z) ⬝ (c ⬝ uu c Z ⬝ (Z ⬝ uu c Z)) ⬝ x ⬝ y ⬝ z) := ⟨_, _, _, .of_runH rfl⟩

/-- **The state runs its tape** `Z`, on the whole state. -/
theorem runs (Z t : Term) (r : List Term) : ∃ r',
    Hd 13 (on (g ⬝ (J cc ⬝ Z) ⬝ t) r) (on (Z ⬝ (S ⬝ (J cc ⬝ Z)) ⬝ (Z ⬝ uu cc Z)) r') := by
  have h : ∃ a b c d e, Hd 13 (g ⬝ (J cc ⬝ Z) ⬝ t) (Z ⬝ (S ⬝ (J cc ⬝ Z)) ⬝ (Z ⬝ uu cc Z) ⬝ a ⬝ b ⬝ c ⬝ d ⬝ e) := ⟨_, _, _, _, _, .of_runH rfl⟩
  obtain ⟨a, b, c, d, e, h⟩ := h
  exact ⟨a :: b :: c :: d :: e :: r, h.apps r⟩

/-- `n` steps from the state with the tape `Z` to the state with the tape `Z'`, whatever lies below. -/
def Rd (n : Nat) (Z Z' : Term) : Prop := ∀ (t : Term) (r : List Term), ∃ t' r', Hd n (on (g ⬝ (J cc ⬝ Z) ⬝ t) r) (on (g ⬝ (J cc ⬝ Z') ⬝ t') r')

theorem Rd.refl (Z : Term) : Rd 0 Z Z := fun t r => ⟨t, r, .refl _⟩
theorem Rd.trans {n m : Nat} {a b c : Term} (h : Rd n a b) (h' : Rd m b c) : Rd (n + m) a c := fun t r =>
  let ⟨t₁, r₁, h1⟩ := h t r
  let ⟨t₂, r₂, h2⟩ := h' t₁ r₁
  ⟨t₂, r₂, h1.trans h2⟩
theorem Rd.cast {n m : Nat} {a b : Term} (h : Rd n a b) (e : n = m) : Rd m a b := e ▸ h

/-- A round from what the tape does on two arguments. -/
theorem Rd.of {n : Nat} {Z Z' : Term} (h : ∀ x y r, ∃ t' r', Hd n (on (Z ⬝ x ⬝ y) r) (on (g ⬝ (J cc ⬝ Z') ⬝ t') r')) : Rd (13 + n) Z Z' := fun t r =>
  let ⟨r₁, h1⟩ := runs Z t r
  let ⟨t', r', h2⟩ := h _ _ r₁
  ⟨t', r', h1.trans h2⟩

/-! ## DEC -/

/-- **One round of DEC**: the next state has the same form, with one letter less.  A pop: the new number is a part of the old one. -/
theorem dec_round (d N : Term) : Rd 18 (J d ⬝ N ⬝ v) (N ⬝ v) := .of fun x y r =>
  ⟨_, _ :: x :: y :: r, ((J_rule d N v).apps (x :: y :: r)).trans ((write cc (N ⬝ v)).apps (_ :: x :: y :: r))⟩

theorem dec (d b : Term) (j : Nat) : ∀ i, Rd (18 * i) (nm d b (i + j) ⬝ v) (nm d b j ⬝ v)
  | 0 => by rw [Nat.zero_add]; exact .refl _
  | i + 1 => by rw [Nat.succ_add]; exact ((dec_round d _).trans (dec d b j i)).cast (by omega)

/-- **The base** is at the head at step `18 m + 13`, with the writer on top. -/
theorem dec_base (d b : Term) (m : Nat) (t : Term) (r : List Term) : ∃ r',
    Hd (18 * m + 13) (on (g ⬝ (J cc ⬝ (nm d b m ⬝ v)) ⬝ t) r) (on (b ⬝ v ⬝ (S ⬝ (J cc ⬝ (b ⬝ v)))) r') :=
  let ⟨t₁, r₁, h1⟩ := dec d b 0 m t r
  let ⟨r', h2⟩ := runs (b ⬝ v) t₁ r₁
  ⟨_ :: r', h1.trans h2⟩

theorem pure_J {e : Term} (h : PureS e) : PureS (J e) := .app .S (.app (.app .S .S) h)
theorem pure_v : PureS v := .app (.app .S (.app .S pure_g)) (pure_J (.app .S .S))
theorem pure_nm : ∀ m, PureS (nm S S m)
  | 0 => .S
  | m + 1 => .app (pure_J .S) (pure_nm m)
theorem sz_nm : ∀ m, TransferLoop.sz (nm S S m) = 4 * m + 1
  | 0 => rfl
  | m + 1 => by
    have h := sz_nm m
    show 4 + TransferLoop.sz (nm S S m) = _
    omega

/-- A pure S start for every `m`: letters `J S`, base `S`. -/
theorem dec_closed (m : Nat) : PureS (g ⬝ (J cc ⬝ (nm S S m ⬝ v)) ⬝ S) ∧ TransferLoop.sz (g ⬝ (J cc ⬝ (nm S S m ⬝ v)) ⬝ S) = 4 * m + 24 ∧
    ∃ r', Hd (18 * m + 13) (g ⬝ (J cc ⬝ (nm S S m ⬝ v)) ⬝ S) (on (S ⬝ v ⬝ (S ⬝ (J cc ⬝ (S ⬝ v)))) r') := by
  refine ⟨.app (.app pure_g (.app (pure_J (.app .S .S)) (.app (pure_nm m) pure_v))) .S, ?_, dec_base S S m S []⟩
  have h := sz_nm m
  show 5 + (5 + (TransferLoop.sz (nm S S m) + 12)) + 1 = _
  omega

/-! ## A tape of programs -/

/-- The symbol `a` on the rest `Z`. -/
def sy (a Z : Term) : Term := a ⬝ vh ⬝ Z

/-- The writer of a word of symbols. -/
def hw : List Term → Term
  | [] => v
  | B :: Bs => U (B ⬝ vh) (hw Bs)

/-- The program that replaces itself by the word `Bs`. -/
def pr (Bs : List Term) : Term := S ⬝ hw Bs

/-- The word `Bs` put on `Z`, the first symbol first, so that the last is on top. -/
def put : List Term → Term → Term
  | [], Z => Z
  | B :: Bs, Z => put Bs (sy B Z)

theorem hw_run : ∀ (Bs : List Term) (Z : Term) (r : List Term), ∃ t' r',
    Hd (2 * Bs.length + 2) (on (hw Bs ⬝ Z) r) (on (g ⬝ (J cc ⬝ put Bs Z) ⬝ t') r')
  | [], Z, r => ⟨_, r, (write cc Z).apps r⟩
  | B :: Bs, Z, r =>
    let ⟨t', r', h⟩ := hw_run Bs (sy B Z) ((Z ⬝ sy B Z) :: r)
    ⟨t', r', (((U_rule (B ⬝ vh) (hw Bs) Z).apps r).trans h).cast (by rw [List.length_cons]; omega)⟩

/-- **The top symbol is replaced by any word of symbols**, and the machine is back at the same cell. -/
theorem replace (Bs : List Term) (Z : Term) : Rd (16 + 2 * Bs.length) (sy (pr Bs) Z) (put Bs Z) :=
  Rd.cast (.of (n := 1 + (2 * Bs.length + 2)) fun x y r =>
    let ⟨t', r', h⟩ := hw_run Bs Z ((vh ⬝ Z) :: x :: y :: r)
    ⟨t', r', ((half_rule (hw Bs) vh Z).apps (x :: y :: r)).trans h⟩) (by omega)

/-- A chosen symbol `B` on the rest. -/
theorem push_one (B Z : Term) : Rd 18 (sy (pr [B]) Z) (sy B Z) := replace [B] Z
theorem erase (Z : Term) : Rd 16 (sy (pr []) Z) Z := replace [] Z

/-- A tape, top symbol first, on the rest `Z`. -/
def tp : List Term → Term → Term
  | [], Z => Z
  | A :: T, Z => sy A (tp T Z)

theorem tp_append : ∀ (T T' : List Term) (Z : Term), tp (T ++ T') Z = tp T (tp T' Z)
  | [], _, _ => rfl
  | A :: T, T', Z => by rw [List.cons_append, tp, tp, tp_append T T' Z]

theorem put_tp : ∀ (Bs : List Term) (Z : Term), put Bs Z = tp Bs.reverse Z
  | [], _ => rfl
  | B :: Bs, Z => by rw [put, put_tp Bs, List.reverse_cons, tp_append]; rfl

/-- `Runs T n`: the tape `T` of programs is used up in `n` steps. -/
inductive Runs : List Term → Nat → Prop
  | nil : Runs [] 0
  | cons {Bs T : List Term} {n : Nat} : Runs (Bs.reverse ++ T) n → Runs (pr Bs :: T) (16 + 2 * Bs.length + n)

/-- The run of a whole tape, on any rest. -/
theorem Runs.rd {T : List Term} {n : Nat} (h : Runs T n) (Z : Term) : Rd n (tp T Z) Z := by
  induction h with
  | nil => exact .refl Z
  | @cons Bs T n _ ih =>
    rw [tp_append, ← put_tp] at ih
    exact (replace Bs (tp T Z)).trans ih

theorem Runs.cast {T : List Term} {n m : Nat} (h : Runs T n) (e : n = m) : Runs T m := e ▸ h

/-- Then the base symbol `F` runs. -/
theorem Runs.base {T : List Term} {n : Nat} (h : Runs T n) (F Z t : Term) (r : List Term) : ∃ r',
    Hd (n + 13) (on (g ⬝ (J cc ⬝ tp T (sy F Z)) ⬝ t) r) (on (F ⬝ vh ⬝ Z) r') :=
  let ⟨t₁, r₁, h1⟩ := h.rd (sy F Z) t r
  let ⟨r', h2⟩ := runs (sy F Z) t₁ r₁
  ⟨_ :: _ :: r', h1.trans h2⟩

/-- The symbol that erases itself, and the symbol that becomes two of them.  The two are used up before the next `D` is read: no doubled tape is made from `D ^ m`. -/
def E : Term := pr []
def D : Term := pr [E, E]
theorem D_size : TransferLoop.sz E = 13 ∧ TransferLoop.sz D = 69 := ⟨rfl, rfl⟩

theorem double_run : ∀ m, Runs (List.replicate m D) (52 * m)
  | 0 => .nil
  | m + 1 => Runs.cast (.cons (Bs := [E, E]) (.cons (Bs := []) (.cons (Bs := []) (double_run m))))
      (by simp only [List.length_cons, List.length_nil]; omega)

theorem double_base (m : Nat) (F Z t : Term) (r : List Term) : ∃ r',
    Hd (52 * m + 13) (on (g ⬝ (J cc ⬝ tp (List.replicate m D) (sy F Z)) ⬝ t) r) (on (F ⬝ vh ⬝ Z) r') := (double_run m).base F Z t r

/-! ## Every tape of such programs runs empty -/

/-- The programs that write only programs of this kind. -/
inductive Prog : Term → Prop
  | mk {Bs : List Term} : (∀ B ∈ Bs, Prog B) → Prog (pr Bs)

theorem Prog.one {A : Term} (h : Prog A) : ∀ {T : List Term} {n : Nat}, Runs T n → ∃ m, Runs (A :: T) m := by
  induction h with
  | @mk Bs _ ih =>
    have key : ∀ Cs : List Term, (∀ C ∈ Cs, C ∈ Bs) → ∀ {T : List Term} {n : Nat}, Runs T n → ∃ m, Runs (Cs ++ T) m := by
      intro Cs
      induction Cs with
      | nil => exact fun _ _ n h => ⟨n, h⟩
      | cons C Cs jh =>
        intro hC T n h
        obtain ⟨m, hm⟩ := jh (fun C' h' => hC C' (List.mem_cons_of_mem _ h')) h
        exact ih C (hC C List.mem_cons_self) hm
    intro T n h
    obtain ⟨m, hm⟩ := key Bs.reverse (fun C h' => List.mem_reverse.mp h') h
    exact ⟨_, .cons hm⟩

/-- **Every tape of such symbols is used up**, on any rest `Z`, and the state is then `Z`, which runs next.  By induction on `Prog`. -/
theorem runs_empty : ∀ {T : List Term}, (∀ A ∈ T, Prog A) → ∃ n, Runs T n ∧ ∀ Z, Rd n (tp T Z) Z
  | [], _ => ⟨0, .nil, .refl⟩
  | A :: T, h => by
    obtain ⟨n, hn, _⟩ := runs_empty (T := T) fun B hB => h B (List.mem_cons_of_mem _ hB)
    obtain ⟨m, hm⟩ := (h A List.mem_cons_self).one hn
    exact ⟨m, hm, hm.rd⟩

/-- A program contains the symbols that it writes. -/
theorem smaller : ∀ {Bs : List Term} {B : Term}, B ∈ Bs → TransferLoop.sz B < TransferLoop.sz (pr Bs)
  | C :: Bs, B, h => by
    have e : TransferLoop.sz (pr (C :: Bs)) = 1 + (1 + (1 + TransferLoop.sz (hw Bs)) + (TransferLoop.sz C + 13)) := rfl
    have e' : TransferLoop.sz (pr Bs) = 1 + TransferLoop.sz (hw Bs) := rfl
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := smaller h; omega

/-- No program is in the word that it writes. -/
theorem not_self (Bs : List Term) : pr Bs ∉ Bs := fun h => Nat.lt_irrefl _ (smaller h)

/-! ## Other programs -/

/-- A symbol `S S A` becomes `A`. -/
theorem rewrite (A Z : Term) : Rd 18 (sy (S ⬝ S ⬝ A) Z) (sy A Z) := .of fun x y r => by
  have h : ∃ a b, Hd 5 (sy (S ⬝ S ⬝ A) Z ⬝ x ⬝ y) (g ⬝ (J cc ⬝ sy A Z) ⬝ a ⬝ b ⬝ x ⬝ y) := ⟨_, _, .of_runH rfl⟩
  obtain ⟨a, b, h⟩ := h
  exact ⟨a, b :: x :: y :: r, h.apps r⟩

/-- `S S` runs the rest at once, without a new round. -/
theorem pop (Z x : Term) : Hd 2 (sy (S ⬝ S) Z ⬝ x) (Z ⬝ x ⬝ (vh ⬝ Z ⬝ x)) := .of_runH rfl

theorem sy_S_run (Z x : Term) : ∃ a b, Hd 4 (sy S Z ⬝ x) (g ⬝ (J cc ⬝ (Z ⬝ x)) ⬝ a ⬝ b) := ⟨_, _, .of_runH rfl⟩

/-- `S` applies the rest to the whole state. -/
theorem sy_S (Z : Term) : Rd 17 (sy S Z) (Z ⬝ (S ⬝ (J cc ⬝ sy S Z))) := fun t r =>
  let ⟨r₁, h1⟩ := runs (sy S Z) t r
  let ⟨a, b, h2⟩ := sy_S_run Z (S ⬝ (J cc ⬝ sy S Z))
  ⟨a, b :: _ :: r₁, h1.trans (h2.apps (_ :: r₁))⟩

theorem push_run (Z x : Term) : ∃ a, Hd 6 (sy (S ⬝ (S ⬝ S)) Z ⬝ x) (g ⬝ (J cc ⬝ x) ⬝ (x ⬝ (J cc ⬝ x)) ⬝ a ⬝ (Z ⬝ (vh ⬝ Z) ⬝ x)) := ⟨_, .of_runH rfl⟩

/-- **PUSH of the state**: the next state is `g (l cc L)`, with `L = J cc (sy (S (S S)) Z)` the whole state before. -/
theorem push_state (Z : Term) : Rd 19 (sy (S ⬝ (S ⬝ S)) Z) (S ⬝ (J cc ⬝ sy (S ⬝ (S ⬝ S)) Z)) := fun t r =>
  let ⟨r₁, h1⟩ := runs (sy (S ⬝ (S ⬝ S)) Z) t r
  let ⟨a, h2⟩ := push_run Z (S ⬝ (J cc ⬝ sy (S ⬝ (S ⬝ S)) Z))
  ⟨_, a :: _ :: _ :: r₁, h1.trans (h2.apps (_ :: r₁))⟩

/-- The state after a push is the opener on a race letter. -/
theorem push_is_l (L : Term) : J cc ⬝ (S ⬝ L) = l cc L := rfl

/-- A letter `S a N` on `vh` is the symbol `a` on the rest `N vh`. -/
theorem letter (a N : Term) : Hd 1 (S ⬝ a ⬝ N ⬝ vh) (sy a (N ⬝ vh)) := .of_runH rfl

/-- `i` letters `S (S S)` on `N`. -/
def pops (N : Term) : Nat → Term
  | 0 => N
  | i + 1 => S ⬝ (S ⬝ S) ⬝ pops N i

/-- Letters `S (S S)` are skipped in three steps each, and then the next letter runs its program on the same state. -/
theorem skip (a N x : Term) : ∀ (i : Nat) (r : List Term), ∃ r', Hd (3 * i + 1) (on (pops (S ⬝ a ⬝ N) i ⬝ vh ⬝ x) r) (on (sy a (N ⬝ vh) ⬝ x) r')
  | 0, r => ⟨r, (letter a N).apps (x :: r)⟩
  | i + 1, r =>
    let ⟨r', h⟩ := skip a N x i ((vh ⬝ (pops (S ⬝ a ⬝ N) i ⬝ vh) ⬝ x) :: r)
    ⟨r', ((((letter (S ⬝ S) (pops (S ⬝ a ⬝ N) i)).apps (x :: r)).trans ((pop (pops (S ⬝ a ⬝ N) i ⬝ vh) x).apps r)).trans h).cast (by omega)⟩

/-- A letter with a program is replaced by the word, on the rest `N vh`. -/
theorem replace_letter (Bs : List Term) (N : Term) : Rd (17 + 2 * Bs.length) (S ⬝ pr Bs ⬝ N ⬝ vh) (put Bs (N ⬝ vh)) :=
  Rd.cast (.of (n := 1 + (1 + (2 * Bs.length + 2))) fun x y r =>
    let ⟨t', r', h⟩ := hw_run Bs (N ⬝ vh) ((vh ⬝ (N ⬝ vh)) :: x :: y :: r)
    ⟨t', r', ((letter (pr Bs) N).apps (x :: y :: r)).trans (((half_rule (hw Bs) vh (N ⬝ vh)).apps (x :: y :: r)).trans h)⟩) (by omega)

/-! ## Pushes for ever -/

/-- The tapes before the pushes. -/
def w (Z : Term) : Nat → Term
  | 0 => sy (S ⬝ (S ⬝ S)) Z
  | k + 1 => S ⬝ (J cc ⬝ w Z k) ⬝ uu cc (S ⬝ (J cc ⬝ w Z k))

/-- One level down, on a visitor `S (J cc b) u'`. -/
theorem down_half (N u b u' : Term) (r : List Term) : ∃ r',
    Hd 8 (on (S ⬝ (J cc ⬝ N) ⬝ u ⬝ (S ⬝ (J cc ⬝ b) ⬝ u')) r) (on (N ⬝ (S ⬝ (J cc ⬝ b) ⬝ u')) r') := by
  have h : ∃ x₁ x₂ x₃ x₄ x₅, Hd 8 (S ⬝ (J cc ⬝ N) ⬝ u ⬝ (S ⬝ (J cc ⬝ b) ⬝ u')) (N ⬝ (S ⬝ (J cc ⬝ b) ⬝ u') ⬝ x₁ ⬝ x₂ ⬝ x₃ ⬝ x₄ ⬝ x₅) := ⟨_, _, _, _, _, .of_runH rfl⟩
  obtain ⟨x₁, x₂, x₃, x₄, x₅, h⟩ := h
  exact ⟨x₁ :: x₂ :: x₃ :: x₄ :: x₅ :: r, h.apps r⟩

/-- One level down, on a visitor `S (J cc b)`. -/
theorem down_state (N u b : Term) (r : List Term) : ∃ r',
    Hd 10 (on (S ⬝ (J cc ⬝ N) ⬝ u ⬝ (S ⬝ (J cc ⬝ b))) r) (on (N ⬝ (S ⬝ (J cc ⬝ b))) r') := by
  have h : ∃ x₁ x₂ x₃ x₄ x₅, Hd 10 (S ⬝ (J cc ⬝ N) ⬝ u ⬝ (S ⬝ (J cc ⬝ b))) (N ⬝ (S ⬝ (J cc ⬝ b)) ⬝ x₁ ⬝ x₂ ⬝ x₃ ⬝ x₄ ⬝ x₅) := ⟨_, _, _, _, _, .of_runH rfl⟩
  obtain ⟨x₁, x₂, x₃, x₄, x₅, h⟩ := h
  exact ⟨x₁ :: x₂ :: x₃ :: x₄ :: x₅ :: r, h.apps r⟩

/-- All levels down, to the push. -/
theorem push_half (Z b u' : Term) : ∀ (k : Nat) (r : List Term), ∃ t' r',
    Hd (8 * k + 6) (on (w Z k ⬝ (S ⬝ (J cc ⬝ b) ⬝ u')) r) (on (g ⬝ (J cc ⬝ (S ⬝ (J cc ⬝ b) ⬝ u')) ⬝ t') r')
  | 0, r => let ⟨a, h⟩ := push_run Z (S ⬝ (J cc ⬝ b) ⬝ u'); ⟨_, a :: _ :: r, h.apps r⟩
  | k + 1, r =>
    let ⟨r₁, h1⟩ := down_half (w Z k) (uu cc (S ⬝ (J cc ⬝ w Z k))) b u' r
    let ⟨t', r', h2⟩ := push_half Z b u' k r₁
    ⟨t', r', (h1.trans h2).cast (by omega)⟩

theorem push_whole (Z b : Term) : ∀ (k : Nat) (r : List Term), ∃ t' r',
    Hd (10 * k + 6) (on (w Z k ⬝ (S ⬝ (J cc ⬝ b))) r) (on (g ⬝ (J cc ⬝ (S ⬝ (J cc ⬝ b))) ⬝ t') r')
  | 0, r => let ⟨a, h⟩ := push_run Z (S ⬝ (J cc ⬝ b)); ⟨_, a :: _ :: r, h.apps r⟩
  | k + 1, r =>
    let ⟨r₁, h1⟩ := down_state (w Z k) (uu cc (S ⬝ (J cc ⬝ w Z k))) b r
    let ⟨t', r', h2⟩ := push_whole Z b k r₁
    ⟨t', r', (h1.trans h2).cast (by omega)⟩

/-- **The push of the whole state**, for every `k`: `19 + 10 k` steps. -/
theorem push_at (Z : Term) (k : Nat) : Rd (19 + 10 * k) (w Z k) (S ⬝ (J cc ⬝ w Z k)) := fun t r =>
  let ⟨r₁, h1⟩ := runs (w Z k) t r
  let ⟨t', r', h2⟩ := push_whole Z (w Z k) k (_ :: r₁)
  ⟨t', r', (h1.trans h2).cast (by omega)⟩

/-- From the pushed state to the next tape: `27 + 8 k` steps. -/
theorem push_next (Z : Term) (k : Nat) : Rd (27 + 8 * k) (S ⬝ (J cc ⬝ w Z k)) (w Z (k + 1)) := fun t r =>
  let ⟨r₁, h1⟩ := runs (S ⬝ (J cc ⬝ w Z k)) t r
  let ⟨r₂, h2⟩ := down_half (w Z k) (S ⬝ (J cc ⬝ (S ⬝ (J cc ⬝ w Z k)))) (w Z k) (uu cc (S ⬝ (J cc ⬝ w Z k))) r₁
  let ⟨t', r', h3⟩ := push_half Z (w Z k) (uu cc (S ⬝ (J cc ⬝ w Z k))) k r₂
  ⟨t', r', ((h1.trans h2).trans h3).cast (by omega)⟩

/-- One round: the run makes the next, larger tape of the family and returns. -/
theorem push_round (Z : Term) (k : Nat) : Rd (46 + 18 * k) (w Z k) (w Z (k + 1)) := ((push_at Z k).trans (push_next Z k)).cast (by omega)

/-- **Pushes for ever**: the state with the tape `w Z k` is reached at step `9 k² + 37 k`. -/
theorem pushes (Z : Term) : ∀ k : Nat, Rd (9 * (k * k) + 37 * k) (w Z 0) (w Z k)
  | 0 => .refl _
  | k + 1 => (((pushes Z k).trans (push_at Z k)).trans (push_next Z k)).cast (by
      rw [Nat.mul_add (k + 1) k 1, Nat.add_mul k 1 k]; omega)

theorem pushes_endless (Z t : Term) (r : List Term) : Race.Endless (on (g ⬝ (J cc ⬝ w Z 0) ⬝ t) r) := by
  intro j
  obtain ⟨t', r', h⟩ := pushes Z (j + 1) t r
  exact h.iter.2 j (by omega)

theorem pushes_closed : PureS (g ⬝ (J cc ⬝ w S 0) ⬝ S) ∧ TransferLoop.sz (g ⬝ (J cc ⬝ w S 0) ⬝ S) = 28 ∧ Race.Endless (g ⬝ (J cc ⬝ w S 0) ⬝ S) :=
  ⟨.app (.app pure_g (.app (pure_J (.app .S .S)) (.app (.app (.app .S (.app .S .S)) (.app .S pure_v)) .S))) .S, rfl, pushes_endless S S []⟩

/-! ## INSTALL -/

/-- The term that plants `b` beside the code `g X`. -/
def ins (f b : Term) : Term := U g (U (S ⬝ S) (U S (U (S ⬝ (S ⬝ g)) (S ⬝ (S ⬝ S ⬝ f) ⬝ b))))

/-- **INSTALL**, for all `f`, `b`, `X`. -/
theorem install (f b X : Term) (r : List Term) : ∃ t' r', Hd 13 (on (ins f b ⬝ X) r) (on (g ⬝ (J (g ⬝ X) ⬝ (b ⬝ wv (g ⬝ X))) ⬝ t') r') := by
  have h : ∃ t a₁ a₂ a₃ a₄ a₅, Hd 13 (ins f b ⬝ X) (g ⬝ (J (g ⬝ X) ⬝ (b ⬝ wv (g ⬝ X))) ⬝ t ⬝ a₁ ⬝ a₂ ⬝ a₃ ⬝ a₄ ⬝ a₅) := ⟨_, _, _, _, _, _, .of_runH rfl⟩
  obtain ⟨t, a₁, a₂, a₃, a₄, a₅, h⟩ := h
  exact ⟨t, a₁ :: a₂ :: a₃ :: a₄ :: a₅ :: r, h.apps r⟩

/-! ## The two-entry law -/

section Labelled
open SlotToll Forget
open Invisible
local infixl:70 " ∙ " => LT.app

/-- **The two-entry law** on labelled terms: what lies below two arguments that are no towers is never touched, if the head term is no tower. -/
theorem two_dead {W u₁ u₂ : LT} (hW : ¬ Sig W) (h1 : ¬ Sig u₁) (h2 : ¬ Sig u₂) (β : List LT) : Dead β (st W (u₁ :: u₂ :: β)) := by
  intro hs s h
  refine never_run h (args W) [u₁, u₂] rfl ?_ (.inr ⟨Nat.le_refl _, ?_⟩)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · have e := ons_args W []
    rw [List.append_nil] at e
    exact fun h' => hW (by rw [show ons W [] = W from rfl] at e; exact e ▸ h')

/-- Now the identity (Invisible.Tower was merged into SlotToll.Tower); kept for name stability. -/
theorem tower_inv {t : Term} (h : SlotToll.Tower t) : SlotToll.Tower t := by
  induction h with
  | S => exact .S
  | app _ ih => exact .app ih

/-- The verdict does not depend on what lies below. -/
theorem two_hits {W u₁ u₂ : Term} (hW : ¬ Tower W) (h1 : ¬ Tower u₁) (h2 : ¬ Tower u₂) (r r' : List Term) :
    Hits (on (W ⬝ u₁ ⬝ u₂) r) ↔ Hits (on (W ⬝ u₁ ⬝ u₂) r') := by
  have e : ∀ r : List Term, tm (st (lb W ∙ lb u₁ ∙ lb u₂) (r.map lb)) = on (W ⬝ u₁ ⬝ u₂) r := fun r => by
    rw [tm_st, map_lb]; simp only [er, er_lb]
  have d : ∀ β, Dead β (st (lb W ∙ lb u₁ ∙ lb u₂) β) := fun β => by
    rw [st_app, st_app]; exact two_dead (not_sig_lb fun h => hW (tower_inv h)) (not_sig_lb fun h => h1 (tower_inv h)) (not_sig_lb fun h => h2 (tower_inv h)) β
  have key : ∀ r r' : List LT, (∃ m, Rch m (st (lb W ∙ lb u₁ ∙ lb u₂) r) 0) → ∃ m, Rch m (st (lb W ∙ lb u₁ ∙ lb u₂) r') 0 :=
    fun r r' ⟨m, h⟩ => ⟨m, swap d r r' h⟩
  rw [← e, ← e, hits_tm, hits_tm]
  exact ⟨key _ _, key _ _⟩

/-- A tower takes the entry below. -/
theorem tower_takes {W : Term} (h : Tower W) : ∀ u₁ u₂ b : Term, ∃ n x y, Hd n (W ⬝ u₁ ⬝ u₂ ⬝ b) (S ⬝ x ⬝ y ⬝ b) := by
  induction h with
  | S => exact fun u₁ u₂ b => ⟨0, u₁, u₂, .refl _⟩
  | @app W _ ih =>
    intro u₁ u₂ b
    obtain ⟨n, x, y, h⟩ := ih u₂ (u₁ ⬝ u₂) b
    exact ⟨1 + n, x, y, ((half_rule W u₁ u₂).apps [b]).trans h⟩

/-! ## What `k X G` cannot write -/

theorem sig_or : ∀ t : LT, Sig t ∨ ¬ Sig t
  | .leaf (none, l) => .inl (.S l)
  | .leaf (some _, _) => .inr fun h => by cases h
  | .app (.leaf (none, l)) t => (sig_or t).imp (.app l) fun h h' => h h'.arg
  | .app (.leaf (some _, _)) _ => .inr fun h => by cases h
  | .app (.app _ _) _ => .inr fun h => by cases h

/-- The unknown `X` is `some 0`; the lower unknowns, `G` among them, are `some (n + 1)`. -/
def isX (q : Lf) : Bool := match q.1 with | some 0 => true | _ => false
def low (q : Lf) : Bool := match q.1 with | some (_ + 1) => true | _ => false

/-- No unknowns. -/
def Cl (t : LT) : Prop := has isX t = false ∧ has low t = false

theorem Cl.app {f a : LT} : Cl (f ∙ a) ↔ Cl f ∧ Cl a := by
  simp only [Cl, has_app]; exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

/-- Words in `X` and terms `f X` with `f` without unknowns. -/
inductive Wd : LT → Prop
  | x {q : Lf} : isX q = true → Wd (.leaf q)
  | cx {f : LT} {q : Lf} : Cl f → isX q = true → Wd (f ∙ .leaf q)
  | app {f a : LT} : Wd f → Wd a → Wd (f ∙ a)

/-- The terms of the run. -/
inductive Dt : LT → Prop
  | cl {t : LT} : Cl t → Dt t
  | wd {t : LT} : Wd t → Dt t
  | lf {q : Lf} : low q = true → Dt (.leaf q)
  | app {f a : LT} : Dt f → Dt a → has low a = true → Dt (f ∙ a)

theorem x_low {q : Lf} (h : isX q = true) : low q = false := by
  rcases q with ⟨_ | _ | _, _⟩ <;> simp [isX, low] at h ⊢

theorem Wd.has {t : LT} (h : Wd t) : has isX t = true ∧ has low t = false := by
  induction h with
  | x h => exact ⟨h, x_low h⟩
  | cx hf h => exact ⟨by rw [SlotToll.has, SlotToll.has, h, Bool.or_true], has_app.mpr ⟨hf.2, x_low h⟩⟩
  | app _ _ h1 h2 => exact ⟨by rw [SlotToll.has, h1.1, Bool.true_or], has_app.mpr ⟨h1.2, h2.2⟩⟩

theorem Wd.not_cl {t : LT} (h : Wd t) (h' : Cl t) : False := by have := h.has.1; rw [h'.1] at this; cases this

theorem sig_cl {t : LT} (h : Sig t) : Cl t := by
  induction h with
  | S l => exact ⟨rfl, rfl⟩
  | app l _ ih => exact Cl.app.mpr ⟨⟨rfl, rfl⟩, ih⟩

theorem Wd.not_sig {t : LT} (h : Wd t) : ¬ Sig t := fun h' => h.not_cl (sig_cl h')

theorem Dt.inv {f a : LT} (h : Dt (f ∙ a)) : Dt f ∧ Dt a := by
  cases h with
  | cl h => exact ⟨.cl (Cl.app.mp h).1, .cl (Cl.app.mp h).2⟩
  | wd h =>
    cases h with
    | cx h1 h2 => exact ⟨.cl h1, .wd (.x h2)⟩
    | app h1 h2 => exact ⟨.wd h1, .wd h2⟩
  | app h1 h2 _ => exact ⟨h1, h2⟩

/-- The part at the head may be replaced by a part of the same kind. -/
theorem Dt.repl : ∀ (E : List LT) {R R' : LT}, (Cl R → Cl R') → (Wd R → Wd R') → Dt R' → Dt (ons R E) → Dt (ons R' E)
  | [], _, _, _, _, h, _ => h
  | e :: E, R, R', hc, hw, hd, h => by
    have he : Dt (R ∙ e) := by
      clear hc hw hd
      induction E generalizing R e with
      | nil => exact h
      | cons e' E ih => exact (ih (R := R ∙ e) (e := e') h).inv.1
    have hw' : Wd (R ∙ e) → Wd (R' ∙ e) := fun h => by
      cases h with
      | cx h1 h2 => exact .cx (hc h1) h2
      | app h1 h2 => exact .app (hw h1) h2
    have hc' : Cl (R ∙ e) → Cl (R' ∙ e) := fun h => Cl.app.mpr ⟨hc (Cl.app.mp h).1, (Cl.app.mp h).2⟩
    refine Dt.repl E hc' hw' ?_ h
    cases he with
    | cl h => exact .cl (hc' h)
    | wd h => exact .wd (hw' h)
    | app _ h2 h3 => exact .app hd h2 h3

/-- An entry that holds a lower unknown. -/
def Lw (t : LT) : Prop := Dt t ∧ has low t = true

theorem Dt.prefix : ∀ (E : List LT) {R : LT}, Dt (ons R E) → Dt R
  | [], _, h => h
  | _ :: E, _, h => (Dt.prefix E h).inv.1

theorem lows : ∀ (E : List LT) {R : LT}, has low R = true → Dt (ons R E) → ∀ e ∈ E, Lw e
  | [], _, _, _, _, h => absurd h List.not_mem_nil
  | a :: E, R, hR, h, e, he => by
    have h1 : Dt (R ∙ a) := Dt.prefix E h
    have ha : Lw a := by
      cases h1 with
      | cl h => have := (has_app.mp h.2).1; rw [hR] at this; cases this
      | wd h => have := (has_app.mp h.has.2).1; rw [hR] at this; cases this
      | app _ h2 h3 => exact ⟨h2, h3⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ha
    · exact lows E (R := R ∙ a) (by rw [SlotToll.has, hR, Bool.true_or]) h e he

/-- After a word the entries are words, and then entries that hold a lower unknown. -/
theorem parts : ∀ (E : List LT) {R : LT}, Wd R → Dt (ons R E) → ∃ us gs, E = us ++ gs ∧ (∀ u ∈ us, Wd u) ∧ ∀ e ∈ gs, Lw e
  | [], _, _, _ => ⟨[], [], rfl, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | a :: E, R, hR, h => by
    have h1 : Dt (R ∙ a) := Dt.prefix E h
    have hw : Wd (R ∙ a) → ∃ us gs, a :: E = us ++ gs ∧ (∀ u ∈ us, Wd u) ∧ ∀ e ∈ gs, Lw e := fun h2 => by
      obtain ⟨us, gs, rfl, h3, h4⟩ := parts E h2 h
      have ha : Wd a := by
        cases h2 with
        | cx h3 _ => exact (hR.not_cl h3).elim
        | app _ h2 => exact h2
      exact ⟨a :: us, gs, rfl, fun u hu => (List.mem_cons.mp hu).elim (fun e => e ▸ ha) (h3 u), h4⟩
    cases h1 with
    | cl h2 => exact (hR.not_cl (Cl.app.mp h2).1).elim
    | wd h2 => exact hw h2
    | app h2 h3 h4 =>
      refine ⟨[], a :: E, rfl, fun _ h => absurd h List.not_mem_nil, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨h3, h4⟩
      · exact lows E (R := R ∙ a) (by rw [SlotToll.has, h4, Bool.or_true]) h e he

theorem join_low : ∀ (gs : List LT) {R : LT}, Dt R → (∀ e ∈ gs, Lw e) → Dt (ons R gs)
  | [], _, h, _ => h
  | a :: gs, _, h, hg => join_low gs (.app h (hg a List.mem_cons_self).1 (hg a List.mem_cons_self).2) fun e he => hg e (List.mem_cons_of_mem _ he)

theorem join : ∀ (us : List LT) {gs : List LT} {R : LT}, Wd R → (∀ u ∈ us, Wd u) → (∀ e ∈ gs, Lw e) → Dt (ons R (us ++ gs))
  | [], _, _, h, _, hg => join_low _ (.wd h) hg
  | a :: us, _, _, h, hu, hg => join us (.app h (hu a List.mem_cons_self)) (fun e he => hu e (List.mem_cons_of_mem _ he)) hg

/-- **The invariant**: the state is a term of the class; or a tower stands on two words; or all that holds a lower unknown is out of reach. -/
inductive Inv : St → Prop
  | dt {q : Lf} {E : List LT} : Dt (ons (.leaf q) E) → Inv (q, E)
  | tw {T u₁ u₂ : LT} {us gs : List LT} : Sig T → Wd u₁ → Wd u₂ → (∀ u ∈ us, Wd u) → (∀ e ∈ gs, Lw e) → Inv (st T (u₁ :: u₂ :: (us ++ gs)))
  | dead {q : Lf} {E gs : List LT} : (∀ e ∈ E, has low e = false) → (∀ e ∈ gs, Lw e) → Dead gs (q, E ++ gs) → Inv (q, E ++ gs)

theorem inv_st {t : LT} {r : List LT} (h : Dt (ons t r)) : Inv (st t r) := .dt (by rw [ons_args]; exact h)

theorem Inv.step {s s' : St} (h : Inv s) (hs : stp s = some s') : Inv s' := by
  obtain ⟨l, x, y, z, r, rfl, rfl⟩ := stp_S hs
  generalize es : ((none, l), x :: y :: z :: r) = s at h
  cases h with
  | @dt q E h =>
    injection es with e1 e2; subst e1; subst e2
    have hR : Dt (.leaf (none, l) ∙ x ∙ y ∙ z) := Dt.prefix r h
    have fin : (Cl (.leaf (none, l) ∙ x ∙ y ∙ z) → Cl (x ∙ z ∙ (y ∙ z))) → (Wd (.leaf (none, l) ∙ x ∙ y ∙ z) → Wd (x ∙ z ∙ (y ∙ z))) →
        Dt (x ∙ z ∙ (y ∙ z)) → Inv (st x (z :: (y ∙ z) :: r)) := fun a b c => inv_st (t := x) (r := z :: (y ∙ z) :: r) (Dt.repl r a b c h)
    have nw : ∀ {q : Lf}, q.1 = none → ¬ Wd (.leaf q) := fun {q} hq h => by
      cases h with | x h => rcases q with ⟨_ | _, _⟩ <;> simp [isX] at h hq
    cases hR with
    | cl hc =>
      have hc' : Cl (x ∙ z ∙ (y ∙ z)) := by
        simp only [Cl.app] at hc ⊢; exact ⟨⟨hc.1.1.2, hc.2⟩, hc.1.2, hc.2⟩
      exact fin (fun _ => hc') (fun hw => (hw.not_cl hc).elim) (.cl hc')
    | wd hw =>
      have hn : ¬ Cl (.leaf (none, l) ∙ x ∙ y ∙ z) := hw.not_cl
      generalize ef : LT.leaf (none, l) ∙ x ∙ y = f at hw
      cases hw with
      | cx hf hq =>
        subst ef; simp only [Cl.app] at hf
        have hw' := Wd.app (.cx hf.1.2 hq) (.cx hf.2 hq)
        exact fin (fun h => (hn h).elim) (fun _ => hw') (.wd hw')
      | app hf hz =>
        have hwR : Wd (f ∙ z) := .app hf hz
        generalize eg : LT.leaf (none, l) ∙ x = g' at ef
        subst ef
        cases hf with
        | @cx _ q hg hq =>
          subst eg
          have hx : Cl x := (Cl.app.mp hg).2
          have hy : Wd (.leaf q ∙ z) := .app (.x hq) hz
          obtain ⟨us, gs, rfl, h3, h4⟩ := parts r hwR h
          rcases sig_or x with hsx | hsx
          · exact .tw hsx hz hy h3 h4
          · have d := two_dead hsx hz.not_sig hy.not_sig (us ++ gs)
            have d' : Dead gs (hd x, (args x ++ z :: (.leaf q ∙ z) :: us) ++ gs) := fun hs s' h => by
              rw [List.append_assoc] at h
              obtain ⟨W, hW⟩ := d hs s' h
              exact ⟨W ++ us, by rw [hW, List.append_assoc]⟩
            have e : st x (z :: (.leaf q ∙ z) :: (us ++ gs)) = (hd x, (args x ++ z :: (.leaf q ∙ z) :: us) ++ gs) := by
              rw [List.append_assoc]; rfl
            rw [e]
            refine .dead (fun e he => ?_) h4 d'
            rcases List.mem_append.mp he with he | he
            · exact has_args hx.2 e he
            · rcases List.mem_cons.mp he with rfl | he
              · exact hz.has.2
              · rcases List.mem_cons.mp he with rfl | he
                · exact hy.has.2
                · exact (h3 e he).has.2
        | app hg hy =>
          subst eg
          have hx : Wd x := by
            generalize e0 : LT.leaf (none, l) = t0 at hg
            cases hg with
            | cx _ h' => exact .x h'
            | app h' _ => subst e0; exact (nw rfl h').elim
          have hw' := Wd.app (.app hx hz) (.app hy hz)
          exact fin (fun h => (hn h).elim) (fun _ => hw') (.wd hw')
    | app hf hz hl =>
      have hxy := hf.inv
      have hc' : Dt (x ∙ z ∙ (y ∙ z)) := .app (.app hxy.1.inv.2 hz hl) (.app hxy.2 hz hl) (by rw [SlotToll.has, hl, Bool.or_true])
      refine fin (fun h => ?_) (fun h => ?_) hc'
      · have := (has_app.mp h.2).2; rw [hl] at this; cases this
      · have := (has_app.mp h.has.2).2; rw [hl] at this; cases this
  | @tw T u₁ u₂ us gs hT h1 h2 h3 h4 =>
    cases hT with
    | S l' =>
      injection es with e1 e2
      injection e2 with e3 e4; injection e4 with e5 e6
      subst e3; subst e5
      cases us with
      | nil =>
        cases gs with
        | nil => cases e6
        | cons a gs =>
          injection e6 with e7 e8; subst e7; subst e8
          obtain ⟨ha, hl⟩ := h4 z List.mem_cons_self
          exact inv_st (t := x) (r := z :: (y ∙ z) :: r) (join_low r (.app (.app (.wd h1) ha hl) (.app (.wd h2) ha hl)
            (by rw [SlotToll.has, hl, Bool.or_true])) fun e he => h4 e (List.mem_cons_of_mem _ he))
      | cons a us =>
        injection e6 with e7 e8; subst e7; subst e8
        have hz := h3 z List.mem_cons_self
        exact inv_st (t := x) (r := z :: (y ∙ z) :: (us ++ gs)) (join us (.app (.app h1 hz) (.app h2 hz))
          (fun e he => h3 e (List.mem_cons_of_mem _ he)) h4)
    | @app l' T' hT' =>
      injection es with e1 e2
      injection e2 with e3 e4; injection e4 with e5 e6; injection e6 with e7 e8
      subst e3; subst e5; subst e7; subst e8
      exact .tw hT' h2 (.app h1 h2) h3 h4
  | @dead q E gs h1 h2 h3 =>
    injection es with e1 e2; subst e1
    rw [← e2] at h3
    obtain ⟨E', rfl, rfl⟩ := three_above e2 h3
    have hm : ∀ e, e = x ∨ e = y ∨ e = z → has low e = false := by
      rintro e (rfl | rfl | rfl) <;> exact h1 _ (by simp)
    have e : st x (z :: (y ∙ z) :: (E' ++ gs)) = (hd x, (args x ++ z :: (y ∙ z) :: E') ++ gs) := by rw [List.append_assoc]; rfl
    have d : Dead gs (st x (z :: (y ∙ z) :: (E' ++ gs))) := fun _ _ h => h3 _ _ (.cons hs h)
    rw [e] at d ⊢
    refine .dead (fun e he => ?_) h2 d
    rcases List.mem_append.mp he with he | he
    · exact has_args (hm x (.inl rfl)) e he
    · rcases List.mem_cons.mp he with rfl | he
      · exact hm _ (.inr (.inr rfl))
      · rcases List.mem_cons.mp he with rfl | he
        · exact has_app.mpr ⟨hm y (.inr (.inl rfl)), hm z (.inr (.inr rfl))⟩
        · exact h1 e (by simp [he])

theorem Inv.run {hs : List Lf} {s s' : St} (h : Run hs s s') (hi : Inv s) : Inv s' := by
  induction h with
  | nil _ => exact hi
  | cons h1 _ ih => exact ih (hi.step h1)

/-- `In u t`: `u` is a subterm of `t`. -/
inductive In (u : LT) : LT → Prop
  | refl : In u u
  | left {f a : LT} : In u f → In u (f ∙ a)
  | right {f a : LT} : In u a → In u (f ∙ a)

theorem In.dt {u t : LT} (h : In u t) : Dt t → Dt u := by
  induction h with
  | refl => exact id
  | left _ ih => exact fun h => ih h.inv.1
  | right _ ih => exact fun h => ih h.inv.2

theorem In.low {u t : LT} (h : In u t) : has low t = false → has low u = false := by
  induction h with
  | refl => exact id
  | left _ ih => exact fun h => ih (has_app.mp h).1
  | right _ ih => exact fun h => ih (has_app.mp h).2

theorem Dt.args : ∀ (E : List LT) {R : LT}, Dt (ons R E) → ∀ e ∈ E, Dt e
  | [], _, _, _, h => absurd h List.not_mem_nil
  | _ :: E, _, h, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact (Dt.prefix E h).inv.2
    · exact Dt.args E h e he

/-- Every entry of such a state is a term of the class, or holds no lower unknown. -/
theorem Inv.entry {s : St} (h : Inv s) : ∀ e ∈ s.2, Dt e ∨ has low e = false := by
  cases h with
  | dt h => exact fun e he => .inl (Dt.args _ h e he)
  | @tw T u₁ u₂ us gs hT h1 h2 h3 h4 =>
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact .inr (has_args (sig_cl hT).2 e he)
    · simp only [List.mem_cons, List.mem_append] at he
      rcases he with rfl | rfl | he | he
      · exact .inl (.wd h1)
      · exact .inl (.wd h2)
      · exact .inl (.wd (h3 e he))
      · exact .inl (h4 e he).1
  | dead h1 h2 _ => exact fun e he => (List.mem_append.mp he).elim (fun h => .inr (h1 e h)) fun h => .inl (h2 e h).1

/-- The letter `J E`, labels arbitrary. -/
def Jl (l₁ l₂ l₃ : Nat) (E : LT) : LT := .leaf (none, l₁) ∙ (.leaf (none, l₂) ∙ .leaf (none, l₃) ∙ E)

/-- The class has no letter with `X` in its code, no lower unknown there, and one in its argument. -/
theorem Dt.no_letter {l₁ l₂ l₃ : Nat} {E A : LT} (h : Dt (Jl l₁ l₂ l₃ E ∙ A)) (hX : has isX E = true) (hE : has low E = false) : has low A = false := by
  have hf : Dt (Jl l₁ l₂ l₃ E) := h.inv.1
  have key : ¬ Wd (Jl l₁ l₂ l₃ E) := fun h => by
    cases h with | app h _ => cases h with | x h => simp [isX] at h
  cases hf with
  | cl h => have := (Cl.app.mp (Cl.app.mp h).2).2.1; rw [hX] at this; cases this
  | wd h => exact (key h).elim
  | app _ _ h =>
    have : has low E = true := by simpa [SlotToll.has, Travel.low] using h
    rw [hE] at this; cases this

/-- **What `k X G` cannot write.**  `k` has no unknowns; `X` is the unknown `0`; `G :: r` are any other unknowns.  In no state of the run does an entry hold
a letter `J E A` with `X` in `E`, a lower unknown in `A` and none in `E`. -/
theorem no_letter {k : LT} (hk : Cl k) {X G : Lf} (hX : isX X = true) (hG : low G = true) {r : List Lf} (hr : ∀ q ∈ r, low q = true)
    {hs : List Lf} {s : St} (h : Run hs (st k (.leaf X :: .leaf G :: r.map .leaf)) s) {e : LT} (he : e ∈ s.2) {l₁ l₂ l₃ : Nat} {E A : LT}
    (hin : In (Jl l₁ l₂ l₃ E ∙ A) e) (hE : has isX E = true) (hE' : has low E = false) : has low A = false := by
  have h0 : Inv (st k (.leaf X :: .leaf G :: r.map .leaf)) := inv_st (join_low _ (R := k ∙ .leaf X) (.wd (.cx hk hX)) fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨.lf hG, hG⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
      exact ⟨.lf (hr q hq), hr q hq⟩)
  rcases (h0.run h).entry e he with h1 | h1
  · exact (hin.dt h1).no_letter hE hE'
  · exact (has_app.mp (hin.low h1)).2

end Labelled
end Travel
