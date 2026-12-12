import Ski.FreeRound
import Ski.SlotLaw
import Ski.OpenLetter
import Ski.SelfStop
open Term HnfS

/-!
# WordReader: a fixed encoding of words over three letters, read to the bottom with a state bit

All runs are plain head runs (`ParityStack.Hd`), hand-built and pinned by `.of_runH rfl` with symbolic parameters.
PROVED: `fire` (a letter `jl e N = S (S S e) N` on the visitor `v = S S` with a passenger `α` behind brings the
letter's own code `e` to the head on `[v, N v, α, …]` in 5 steps); the letters `step_b`, `step_c`, `step_a`, `step_a0`,
`step_a1`; the bottom `exit0`, `exit1`; `run` (every word is read to its bottom in exactly `cost q ss` steps, with a
state of kind `fin q ss`); `fin_false`, `fin_spec`; `decides`, `decides_iff`, `decides_any` (with the bottom `Bot` and
the start state `one e₀`: the mark `K` comes to the head iff the word has no `c`, the mark `I` iff it has one, at
exact step counts; and at any time); `excl` (no start reaches both a `K`-headed and an `I`-headed term); `code_pure`
(the three codes are pure S); the end terms `become`, `push_thunk`, `push_end`, `push_state`, `fresh0`, `fresh_J`,
`fresh_S`, `fresh_rot`; and the facts about `S` applied to a state, `S_kind0`, `S_one_first`, `a_S_one`, `bot_S_one`,
`one_T`.

What is fixed and what is input.  The fixed part is the two-leaf visitor `v = S S`.  The input carries the rest:
each letter carries its own code (`b = S S`, `c = S (S S S)`, `a = S (S S)`), the bottom `Bot = S (S (S S K) I)`
carries both exit marks and the case, and the start state `one e₀` is supplied.  So the result is about a fixed
ENCODING of words (symbol ↦ `S (S S code)` over a fixed bottom); to decide a different language one changes the
encoding, not the visitor.  The letters are those of `OpenLetter.wd` (`jl e N` is `OpenLetter.wd N [e]`).

What is not new.  The language decided, "contains `c`", is already decided by `OpenLetter.search`, by early exit with
the mark's code at the head.  New here: a state bit is carried to the bottom of the word and read there, with a mark
exit (`K` or `I` at the head) and exact step counts for all words.  The letter `a` calls the state, but both of its
branches keep the kind: it affects only the step count (13 before the first `c`, 12 after), never the exit.

WHAT THIS IS NOT.  The automaton realised is the two-state reset automaton ("contains `c`"), not parity.  Whether a
letter code in this format can take a state of kind 0 to one of kind 1 (a flip) is OPEN: no such code is given here,
and none is excluded.  `S` applied to a state of either kind changes which probe it calls (`S_kind0`, `S_one_first`),
and a kind-1 state can be built from the rest alone (`one_T`); whether a code can deliver such a state is not
settled.  `code_pure` covers the three codes only (the bottom holds the marks `K`, `I`; `e₀` is arbitrary).  Nothing
is written on the word; no loop; no claim about universality.

AFTER REVIEW.  All results elaborate, with no sorry, under propext / Quot.sound only.  `fire`, `step_b/c/a/a0/a1`,
`exit0/1`, `run`, `fin_spec` and `decides` were checked, and the step counts were re-derived by hand.  `decides` was
checked independently on the words [], [b,a] and [a,c,b] (K at 7, K at 27, I at 34).  `decides` states two
implications.  The converse also holds, because head runs are deterministic and K- and I-headed terms take no step:
K at any time iff the word has no c, and I at any time iff it has one (`decides_iff`, `decides_any`).  The "reader"
is the two-leaf visitor S S.  The transitions are in the letters' codes, and the marks and the case are in the bottom,
so the theorem concerns a fixed encoding of words.  The letter a affects only the step count (13 before the first c,
12 after), never the exit.  The language decided is "contains c", which early exit already decides.  What is new is
that a carried bit is read to the bottom with a mark exit.  On flip (by hand, not in Lean), a constant applied to the rest calls its first
probe or the rest, so no such state is of kind 1.  The step "a new state is a constant applied to the rest" is
unproved, and fails as a classification: S (S S T) calls its second probe, and S applied to a state of either kind
flips the probe called.  Whether a code can deliver such a state is open.
-/

namespace WordReader
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)

/-- The visitor (the fixed part). -/
def v : Term := S ⬝ S

/-- A plain letter with the code `e` on the rest `N` (`OpenLetter.wd`'s letter). -/
def jl (e N : Term) : Term := S ⬝ (S ⬝ S ⬝ e) ⬝ N

/-- **FIRE / CASE** (5 steps): the letter on the visitor with the passenger `α` behind: the letter's OWN code at the
head on the visitor, the rest as a thunk `N v`, and the passenger. -/
theorem fire (e N α : Term) :
    Hd 5 (jl e N ⬝ v ⬝ α) (e ⬝ v ⬝ (N ⬝ v) ⬝ α ⬝ (N ⬝ v ⬝ (e ⬝ v ⬝ (N ⬝ v)) ⬝ α)) := .of_runH rfl

/-- The three symbols. -/
inductive Sym
  | b | c | a

/-- Their codes: fixed, pure S, 2, 4 and 3 leaves. -/
def code : Sym → Term
  | .b => S ⬝ S
  | .c => S ⬝ (S ⬝ S ⬝ S)
  | .a => S ⬝ (S ⬝ S)

/-- The word: letters on the bottom `B`, the first symbol on top. -/
def wd (B : Term) : List Sym → Term
  | [] => B
  | x :: xs => jl (code x) (wd B xs)

/-- The state of kind 1 (it calls its second entry). -/
def one (e₀ : Term) : Term := S ⬝ (S ⬝ S ⬝ e₀)

/-- `b` (7 steps, ANY state): the rest on the same state. -/
theorem step_b (N α : Term) : ∃ j₁ j₂, Hd 7 (jl (code .b) N ⬝ v ⬝ α) (on (N ⬝ v ⬝ α) [j₁, j₂]) :=
  ⟨_, _, .of_runH rfl⟩

/-- `c` (8 steps, ANY state): the rest on the fresh state `S S (N v)`; the old state is the second entry behind. -/
theorem step_c (N α : Term) : ∃ j₁ j₂, Hd 8 (jl (code .c) N ⬝ v ⬝ α) (on (N ⬝ v ⬝ (S ⬝ S ⬝ (N ⬝ v))) [j₁, α, j₂]) :=
  ⟨_, _, .of_runH rfl⟩

/-- `a`, the state is CALLED (10 steps, ANY state `α`): `α` at the head on `X` = "the rest on the fresh state" and
`Y` = "the rest on `α`". -/
theorem step_a (N α : Term) : ∃ j,
    Hd 10 (jl (code .a) N ⬝ v ⬝ α)
      (on α [N ⬝ v ⬝ (S ⬝ S ⬝ (N ⬝ v)) ⬝ α, N ⬝ v ⬝ α ⬝ (N ⬝ v ⬝ (S ⬝ S ⬝ (N ⬝ v)) ⬝ α), j]) := ⟨_, .of_runH rfl⟩

/-- `a` on a state of kind 0 (12 steps): the rest on the fresh state. -/
theorem step_a0 (N τ : Term) : ∃ j₁ j₂ j₃ j₄,
    Hd 12 (jl (code .a) N ⬝ v ⬝ (S ⬝ S ⬝ τ)) (on (N ⬝ v ⬝ (S ⬝ S ⬝ (N ⬝ v))) [j₁, j₂, j₃, j₄]) :=
  ⟨_, _, _, _, .of_runH rfl⟩

/-- `a` on the state of kind 1 (13 steps): the rest on the SAME state. -/
theorem step_a1 (N e₀ : Term) : ∃ j₁ j₂ j₃ j₄,
    Hd 13 (jl (code .a) N ⬝ v ⬝ one e₀) (on (N ⬝ v ⬝ one e₀) [j₁, j₂, j₃, j₄]) :=
  ⟨_, _, _, _, .of_runH rfl⟩

/-- The bottom: it calls the state on an `I`-marked and a `K`-marked entry. -/
def Bot : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ K) ⬝ I)

theorem exit0 (τ : Term) : ∃ l, Hd 6 (Bot ⬝ v ⬝ (S ⬝ S ⬝ τ)) (on I l) :=
  ⟨[_, _, _, _], .of_runH rfl⟩

theorem exit1 (e₀ : Term) : ∃ l, Hd 7 (Bot ⬝ v ⬝ one e₀) (on K l) :=
  ⟨[_, _, _, _, _], .of_runH rfl⟩

/-- The state invariant: kind 1 is the given state, kind 0 is any `S S τ`. -/
def St (e₀ : Term) : Bool → Term → Prop
  | true, α => α = one e₀
  | false, α => ∃ τ, α = S ⬝ S ⬝ τ

/-- The automaton: `c` resets to kind 0, `a` and `b` keep the kind. -/
def fin : Bool → List Sym → Bool
  | q, [] => q
  | q, .b :: s => fin q s
  | _, .c :: s => fin false s
  | q, .a :: s => fin q s

/-- Exact steps. -/
def cost : Bool → List Sym → Nat
  | _, [] => 0
  | q, .b :: s => 7 + cost q s
  | _, .c :: s => 8 + cost false s
  | true, .a :: s => 13 + cost true s
  | false, .a :: s => 12 + cost false s

/-- **THE WORD IS READ TO ITS BOTTOM, all words, any bottom `B`**: from a state of kind `q` the bottom is reached
after exactly `cost q ss` steps, on the visitor and a state of kind `fin q ss`. -/
theorem run (B e₀ : Term) : ∀ (ss : List Sym) (q : Bool) (α : Term), St e₀ q α → ∀ r : List Term, ∃ α' r',
    St e₀ (fin q ss) α' ∧ Hd (cost q ss) (on (wd B ss ⬝ v ⬝ α) r) (on (B ⬝ v ⬝ α') r')
  | [], q, α, h, r => ⟨α, r, h, .refl _⟩
  | .b :: s, q, α, h, r => by
    obtain ⟨j₁, j₂, h1⟩ := step_b (wd B s) α
    obtain ⟨α', r', hk, h2⟩ := run B e₀ s q α h ([j₁, j₂] ++ r)
    exact ⟨α', r', hk, (over h1 r).trans h2⟩
  | .c :: s, q, α, _, r => by
    obtain ⟨j₁, j₂, h1⟩ := step_c (wd B s) α
    obtain ⟨α', r', hk, h2⟩ := run B e₀ s false _ ⟨_, rfl⟩ ([j₁, α, j₂] ++ r)
    exact ⟨α', r', hk, (over h1 r).trans h2⟩
  | .a :: s, true, α, h, r => by
    cases (show α = one e₀ from h)
    obtain ⟨j₁, j₂, j₃, j₄, h1⟩ := step_a1 (wd B s) e₀
    obtain ⟨α', r', hk, h2⟩ := run B e₀ s true _ rfl ([j₁, j₂, j₃, j₄] ++ r)
    exact ⟨α', r', hk, (over h1 r).trans h2⟩
  | .a :: s, false, α, h, r => by
    obtain ⟨τ, rfl⟩ := h
    obtain ⟨j₁, j₂, j₃, j₄, h1⟩ := step_a0 (wd B s) τ
    obtain ⟨α', r', hk, h2⟩ := run B e₀ s false _ ⟨_, rfl⟩ ([j₁, j₂, j₃, j₄] ++ r)
    exact ⟨α', r', hk, (over h1 r).trans h2⟩

/-- Is there a `c`? -/
def hasC : List Sym → Bool
  | [] => false
  | .c :: _ => true
  | .b :: s => hasC s
  | .a :: s => hasC s

theorem fin_false : ∀ s, fin false s = false
  | [] => rfl
  | .b :: s => fin_false s
  | .c :: s => fin_false s
  | .a :: s => fin_false s

theorem fin_spec : ∀ s, fin true s = !hasC s
  | [] => rfl
  | .b :: s => fin_spec s
  | .c :: s => fin_false s
  | .a :: s => fin_spec s

/-- **THE DECISION, all words** (two implications; the converses are `decides_iff`): the visitor `v`, the bottom
`Bot`, the start state `one e₀` (any `e₀`), anything behind.  No `c` in the word: the mark `K` at the head after
exactly `cost true ss + 7` steps.  A `c` in the word: the mark `I` at the head after exactly `cost true ss + 6`
steps. -/
theorem decides (e₀ : Term) (ss : List Sym) (r : List Term) :
    (hasC ss = false → ∃ l, Hd (cost true ss + 7) (on (wd Bot ss ⬝ v ⬝ one e₀) r) (on K l)) ∧
    (hasC ss = true → ∃ l, Hd (cost true ss + 6) (on (wd Bot ss ⬝ v ⬝ one e₀) r) (on I l)) := by
  obtain ⟨α', r', hk, h1⟩ := run Bot e₀ ss true (one e₀) rfl r
  rw [fin_spec] at hk
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [hc] at hk
    cases (show α' = one e₀ from hk)
    obtain ⟨l, h2⟩ := exit1 e₀
    exact ⟨l ++ r', h1.trans (over h2 r')⟩
  · rw [hc] at hk
    obtain ⟨τ, rfl⟩ := (show ∃ τ, α' = S ⬝ S ⬝ τ from hk)
    obtain ⟨l, h2⟩ := exit0 τ
    exact ⟨l ++ r', h1.trans (over h2 r')⟩

/-- **Exclusion.**  No term reaches both a `K`-headed and an `I`-headed term by head runs, at any times (head runs
are determined, `SelfStop.hd_same`, and a term whose head is not `S` takes no step, `SelfStop.hd_le`). -/
theorem excl {a : Term} {n m : Nat} {l l' : List Term} (h1 : Hd n a (on K l)) (h2 : Hd m a (on I l')) : False := by
  have i1 := SelfStop.hd_le h2 h1 ((ReturnBase.hdS_eq l K).trans rfl)
  have i2 := SelfStop.hd_le h1 h2 ((ReturnBase.hdS_eq l' I).trans rfl)
  have e : n = m := by omega
  subst e
  have e2 := congrArg GrowthWall.hd (SelfStop.hd_same h1 h2)
  rw [GrowthWall.hd_on, GrowthWall.hd_on] at e2
  cases e2

/-- **The decision as an iff** (both directions, either outcome), for every word and every tail. -/
theorem decides_iff (e₀ : Term) (ss : List Sym) (r : List Term) :
    (hasC ss = false ↔ ∃ l, Hd (cost true ss + 7) (on (wd Bot ss ⬝ v ⬝ one e₀) r) (on K l)) ∧
    (hasC ss = true ↔ ∃ l, Hd (cost true ss + 6) (on (wd Bot ss ⬝ v ⬝ one e₀) r) (on I l)) := by
  obtain ⟨hK, hI⟩ := decides e₀ ss r
  refine ⟨⟨hK, fun ⟨l, h⟩ => ?_⟩, ⟨hI, fun ⟨l, h⟩ => ?_⟩⟩
  · cases hc : hasC ss
    · rfl
    · obtain ⟨l', h'⟩ := hI hc; exact (excl h h').elim
  · cases hc : hasC ss
    · obtain ⟨l', h'⟩ := hK hc; exact (excl h' h).elim
    · rfl

/-- **At any time**: `K` at the head after some number of steps iff the word has no `c`; `I` iff it has one. -/
theorem decides_any (e₀ : Term) (ss : List Sym) (r : List Term) :
    ((∃ n l, Hd n (on (wd Bot ss ⬝ v ⬝ one e₀) r) (on K l)) ↔ hasC ss = false) ∧
    ((∃ n l, Hd n (on (wd Bot ss ⬝ v ⬝ one e₀) r) (on I l)) ↔ hasC ss = true) := by
  obtain ⟨hK, hI⟩ := decides e₀ ss r
  refine ⟨⟨fun ⟨n, l, h⟩ => ?_, fun hc => let ⟨l, h⟩ := hK hc; ⟨_, l, h⟩⟩,
          ⟨fun ⟨n, l, h⟩ => ?_, fun hc => let ⟨l, h⟩ := hI hc; ⟨_, l, h⟩⟩⟩
  · cases hc : hasC ss
    · rfl
    · obtain ⟨l', h'⟩ := hI hc; exact (excl h h').elim
  · cases hc : hasC ss
    · obtain ⟨l', h'⟩ := hK hc; exact (excl h' h).elim
    · rfl

/-- The three codes are pure S.  (Only the codes: the bottom holds the marks `K`, `I`, and `e₀` is arbitrary.) -/
theorem code_pure : ∀ x : Sym, PureS (code x)
  | .b => .app .S .S
  | .c => .app .S (.app (.app .S .S) .S)
  | .a => .app .S (.app .S .S)

/-! ## End terms: replace, push -/

/-- **REPLACE** (9 steps, any `e'`): the code `S S e'` acts as the code `e'` on the same rest and passenger. -/
theorem become (e' N α : Term) : ∃ j,
    Hd 9 (jl (S ⬝ S ⬝ e') N ⬝ v ⬝ α)
      (on (e' ⬝ v ⬝ (N ⬝ v) ⬝ α ⬝ (N ⬝ v ⬝ (e' ⬝ v ⬝ (N ⬝ v)) ⬝ α)) [j]) := ⟨_, .of_runH rfl⟩

/-- `S S e' v T` on a passenger is the letter `e'` over `T` after its third step (2 steps). -/
theorem push_thunk (e' T α : Term) : Hd 2 (S ⬝ S ⬝ e' ⬝ v ⬝ T ⬝ α) (v ⬝ T ⬝ (e' ⬝ v ⬝ T) ⬝ α) := .of_runH rfl

/-- End term for the code `S (S (S (S S x)) p)`: after 10 steps `p (N v)` is at the head, its first entry is the
thunk `N v (p (N v))`, and the state `α` is at place 4. -/
theorem push_end (x p N α : Term) : ∃ j₁ j₂ j₃,
    Hd 10 (jl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ x)) ⬝ p)) N ⬝ v ⬝ α)
      (on (p ⬝ (N ⬝ v)) [N ⬝ v ⬝ (p ⬝ (N ⬝ v)), j₁, j₂, α, j₃]) := ⟨_, _, _, .of_runH rfl⟩

/-- End term for the code `S (S (S S x) p)`: after 9 steps the rest `N v` is at the head with `p (N v)` as its
passenger (the state place); the old state is at place 4. -/
theorem push_state (x p N α : Term) : ∃ j₁ j₂ j₃,
    Hd 9 (jl (S ⬝ (S ⬝ (S ⬝ S ⬝ x) ⬝ p)) N ⬝ v ⬝ α)
      (on (N ⬝ v ⬝ (p ⬝ (N ⬝ v))) [j₁, j₂, α, j₃]) := ⟨_, _, _, .of_runH rfl⟩

/-! ## States built from the rest (end terms) -/

/-- A fresh state `S S T` calls its first entry (2 steps). -/
theorem fresh0 (T p q : Term) : Hd 2 (S ⬝ S ⬝ T ⬝ p ⬝ q) (p ⬝ q ⬝ (T ⬝ p ⬝ q)) := .of_runH rfl

/-- The state `S (S S e) T` calls its first entry too, with the thunk `T p` as its first entry (3 steps). -/
theorem fresh_J (e T p q : Term) :
    Hd 3 (S ⬝ (S ⬝ S ⬝ e) ⬝ T ⬝ p ⬝ q) (p ⬝ (T ⬝ p) ⬝ (e ⬝ p ⬝ (T ⬝ p)) ⬝ q) := .of_runH rfl

/-- The state `S T` fires `T` on the second entry (1 step). -/
theorem fresh_S (T p q : Term) : Hd 1 (S ⬝ T ⬝ p ⬝ q) (T ⬝ q ⬝ (p ⬝ q)) := .of_runH rfl

/-- Two rotations leave the second probe third: `S (S (S κ)) T p q` ⇒ `κ` on `[p (T p), T p (p (T p)), q]`. -/
theorem fresh_rot (κ T p q : Term) :
    Hd 3 (S ⬝ (S ⬝ (S ⬝ κ)) ⬝ T ⬝ p ⬝ q) (κ ⬝ (p ⬝ (T ⬝ p)) ⬝ (T ⬝ p ⬝ (p ⬝ (T ⬝ p))) ⬝ q) := .of_runH rfl

/-! ## `S` applied to a state -/

/-- `S` applied to a state of kind 0 is a state of kind 1. -/
theorem S_kind0 (τ : Term) : S ⬝ (S ⬝ S ⬝ τ) = one τ := rfl

/-- `S` applied to the state of kind 1 calls its first probe (4 steps). -/
theorem S_one_first (e₀ p q : Term) :
    Hd 4 (S ⬝ one e₀ ⬝ p ⬝ q) (p ⬝ q ⬝ (q ⬝ (p ⬝ q)) ⬝ (e₀ ⬝ (p ⬝ q) ⬝ (q ⬝ (p ⬝ q)))) := .of_runH rfl

/-- On the state `S (one e₀)`, the letter `a` continues with the fresh state (14 steps). -/
theorem a_S_one (N e₀ : Term) : ∃ j₁ j₂ j₃ j₄ j₅,
    Hd 14 (jl (code .a) N ⬝ v ⬝ (S ⬝ one e₀)) (on (N ⬝ v ⬝ (S ⬝ S ⬝ (N ⬝ v))) [j₁, j₂, j₃, j₄, j₅]) :=
  ⟨_, _, _, _, _, .of_runH rfl⟩

/-- On the state `S (one e₀)`, the bottom brings `I` to the head (8 steps). -/
theorem bot_S_one (e₀ : Term) : ∃ l, Hd 8 (Bot ⬝ v ⬝ (S ⬝ one e₀)) (on I l) := ⟨[_, _, _, _, _], .of_runH rfl⟩

/-- The state `one T`, built from `T` alone, calls its second probe (3 steps). -/
theorem one_T (T p q : Term) : Hd 3 (one T ⬝ p ⬝ q) (q ⬝ (p ⬝ q) ⬝ (T ⬝ q ⬝ (p ⬝ q))) := .of_runH rfl

end WordReader
