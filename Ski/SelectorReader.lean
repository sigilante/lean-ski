import Ski.FreeRound
import Ski.SlotLaw
import Ski.OpenLetter
import Ski.WordReader
import Ski.PassiveNoGo
open Term HnfS

/-!
# SelectorReader: words as nests of one-hole contexts

An ENCODING theorem: a homomorphism from words to nests of one-hole contexts.  Each letter is one fixed context
around the rest of the word, and the rest stands in it ONCE: keep `Kp ⬝ □`, reset `R0 ⬝ □`, set `G1 ⬝ □`, flip
`S (S □) S`, and the tests `Tx (mk m) ⬝ □`, `Tx □ ⬝ mk m`; the end `fnl e` is a test that carries the marks `K` and
`I`.  The run-time state is a selector `sel d τ = S^d (S S τ)` standing directly behind the program, and its kind is
the parity of the depth `d`.  Head reduction of the term of a word, applied to any entry, puts `K` or `I` at the head
after an exact number of steps, according to a DFA with two LIVE states (`dfa_reads`, `dfa_iff`), plus an accepting
sink and a rejecting sink when tests are used (`dfa4_reads`).

## What is proved
* The flip (`flp`, `flp_step`, `flp_marked`): `S (S F) S α ⇒ F (S α)` in 2 steps, any rest `F`, any state `α`.
* Selectors (`Sel`, `sel`, `Sel_iff`, `sel_inj`, `Sel_fun`) and the probe law for all depths, with exact cost `d + 2`
  and exact junk (`probe`, `probe_Sel`, `jk_len`).
* The units and the test on any selector state (`kp_step`, `rst_step`, `set_step`, `set_keeps_old`, `ite_call`,
  `ite_sel`: exactly `d + 8` steps, on the same state).
* Program trees (`Prog`, `enc`, `fin`, `cost`): `run` for all trees with exact cost; `run_Sel`, `run_rst`, `run_set`;
  only the parity of the depth decides the leaf (`fin_par`); purity of the encoding for pure leaves (`enc_pure`).
* Words of acts (`Mp`, `Mp.of_ap`, `Act`, `cact`, `comp`, `fnl`, `sem`): `reads`, `reads0`, `reads1` (the mark of
  `sem` after exactly `cost` steps); size (`size_word`, `size_le`: at most 9 leaves per letter, 8 for the end;
  `ends_maps`); time (`cost_maps`: linear without tests; `cost_le`: quadratic with tests).
* Parity (`parity_flips`, `parity_size`: `3 m + 12` steps, `3 m + 14` leaves); flips and tests that continue
  (`ft_reads`, `hit_first`).
* Every two-state automaton (`runD`, `dW`, `dfa`): `dfa_reads`, `dfa_iff` (an iff on each mark, hence exclusive),
  `dfa_size` (at most `9 |w| + 17` leaves), `dfa_cost` (at most `12 |w| + 20` steps).  With tests: `dfa4_reads`
  (`sk`, `wordE`, `runE`): two live states plus an accepting and a rejecting sink.
* `flp_not_inv`: the flip start `S (S K) S α` is not an `Inv` start of `PassiveNoGo`'s class law when `α ≠ S`.
* The contrast (`flip2`, `flips2`, `fin_flip2`, `ends_flips`, `flips_size`): the applicative flip, a test whose
  branches are a reset and a set, holds the rest TWICE; `m` of them give `2^m` copies of the end.
* End terms (`cse`, `relay_set`, `applied_one`, `applied_zero`, `lazy_sel`, `sel_second`).

## What this is, and what it is not
* It is an encoding of words, not a fixed program reading a separate input: the program IS the word, and the
  automaton is compiled into the letter-to-context map and into the two marks at the end.
* Head reduction puts `K` or `I` at the head according to a DFA with two live states (plus an accept sink and a reject
  sink with tests: `dfa4_reads`).  Counting mod 3 is not covered by these theorems.
* Size is linear (at most 9 leaves per letter).  Time is linear without tests and quadratic in the worst case with
  tests: the depth grows by one per flip and is never normalised, and a test costs the depth (`d + 8` steps).
* There is one observable bit: the parity of the depth (`fin_par`).
* The flip is the 3-atom context `S (S □) S` with ONE copy of the rest; the applicative alternative `flip2` needs two
  (`ends_flips`).
* The rest must be STATIC TEXT inside the term.  Nothing here applies when the rest arrives as a run-time argument.
* No loop, no output, no second bit, no counter, no claim of universality.
* The word terms are not pure S: the end carries the marks `K` and `I` (`enc_pure` covers pure leaves only).

## Prior art in the library
* `EvenOdd`: the parity of a number, with a mark exit, read once at the end.
* `ParitySwitch`: keep, flip and clear on one bit, read by timing.
* `WordReader`: the reset automaton ("contains c") with a fixed visitor and a mark exit.  The flip in ITS format (a
  letter code read by the visitor) stays open: the flip here is in a different format (no visitor; the rest is text
  inside the context).
* `OpenLetter.search`: "contains c" by early exit.

## After review
All results elaborate with no `sorry` and with axioms propext / Quot.sound only.  The probe law was re-derived by hand
for depths 0 to 3; the head, first entry and junk agree with `pk`, `pa` and `jk`.  `run` was checked independently on
closed programs (flp (flp K) at 4 steps; rst (flp test) at 15; a test that exits, 15; a test that reads on, 33), with
every step count equal to `cost`.  `dfa_iff` was checked on "odd number of a's" (aba: I at 24; ab: K at 21; start 1,
ab: I at 29) and on "ends with a" (ba: K at 28; ab: I at 27).  Leaf counts were recounted by hand.  What is fixed:
four one-hole contexts (keep, reset, set, flip), two start prefixes, and the end test with two marks.  What is input:
the word, as nested contexts.  The automaton is compiled into the letter-to-context map and into the marks.  There is
no reader term.  The realised class is the DFAs with two live states.  With mid-word tests it extends to DFAs with two
live states plus an accepting and a rejecting sink (`dfa4_reads`).  Counting mod 3 is not realised by these
theorems.  The flip is the context `S (S □) S`, which holds the rest once.  It is not a term applied to a run-time
rest, and it does not bear on the open flip question of `WordReader`.  The start `S (S K) S α` is not an `Inv` start
for `α ≠ S` (`flp_not_inv`), so the class law of `PassiveNoGo` does not apply to it.  `hit_first` concerns the
specification only.  Depth is never normalised: tests cost depth + 8, so time is quadratic with tests and linear
without.  No loop, output, second bit, counter or universality.

Head reduction only.  `K`, `I` are inert marks.
-/
namespace SelectorReader
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)

/-! ## STAGE 1: the context flip and the probe law -/

/-- The flip letter: a one-hole context around the rest. -/
def flp (F : Term) : Term := S ⬝ (S ⬝ F) ⬝ S

/-- **THE CONTEXT FLIP** (2 steps, any rest, any state): the rest on `S α`; behind it the one junk entry
`α (S α)`. -/
theorem flp_step (F α : Term) : Hd 2 (flp F ⬝ α) (on (F ⬝ (S ⬝ α)) [α ⬝ (S ⬝ α)]) := .of_runH rfl

/-- The marked rest `K` is called on `S α`, from the context `S (S K) S`: the rest is static text inside the
context (see `flp_not_inv`). -/
theorem flp_marked (α : Term) : Hd 2 (S ⬝ (S ⬝ K) ⬝ S ⬝ α) (on (K ⬝ (S ⬝ α)) [α ⬝ (S ⬝ α)]) := flp_step K α

/-- Kinds, semantically generated: kind 0 is any `S S τ`; one `S` in front changes the kind. -/
inductive Sel : Bool → Term → Prop
  | base (τ : Term) : Sel false (S ⬝ S ⬝ τ)
  | wrap {q : Bool} {σ : Term} : Sel q σ → Sel (!q) (S ⬝ σ)

/-- The selector of depth `d` over the payload `τ`: `S^d (S S τ)`. -/
def sel : Nat → Term → Term
  | 0, τ => S ⬝ S ⬝ τ
  | d + 1, τ => S ⬝ sel d τ

def odd : Nat → Bool
  | 0 => false
  | n + 1 => !odd n

theorem sel_Sel : ∀ (d : Nat) (τ : Term), Sel (odd d) (sel d τ)
  | 0, τ => .base τ
  | d + 1, τ => .wrap (sel_Sel d τ)

theorem Sel_sel {q : Bool} {σ : Term} (h : Sel q σ) : ∃ d τ, σ = sel d τ ∧ odd d = q := by
  induction h with
  | base τ => exact ⟨0, τ, rfl, rfl⟩
  | wrap _ ih =>
    obtain ⟨d, τ, rfl, rfl⟩ := ih
    exact ⟨d + 1, τ, rfl, rfl⟩

/-- `Sel` is exactly "some depth of the parity `q`". -/
theorem Sel_iff (q : Bool) (σ : Term) : Sel q σ ↔ ∃ d τ, σ = sel d τ ∧ odd d = q :=
  ⟨Sel_sel, fun ⟨d, τ, e, eq⟩ => e ▸ eq ▸ sel_Sel d τ⟩

/-- Depth and payload are determined by the term. -/
theorem sel_inj : ∀ (d d' : Nat) (τ τ' : Term), sel d τ = sel d' τ' → d = d' ∧ τ = τ'
  | 0, 0, _, _, h => by injection h with _ h2; exact ⟨rfl, h2⟩
  | 0, d' + 1, _, _, h => by injection h with h1 _; cases h1
  | d + 1, 0, _, _, h => by injection h with h1 _; cases h1
  | d + 1, d' + 1, τ, τ', h => by
    injection h with _ h2
    obtain ⟨e1, e2⟩ := sel_inj d d' τ τ' h2
    exact ⟨congrArg (· + 1) e1, e2⟩

/-- A term has at most one kind. -/
theorem Sel_fun {q q' : Bool} {σ : Term} (h : Sel q σ) (h' : Sel q' σ) : q = q' := by
  obtain ⟨d, τ, rfl, rfl⟩ := Sel_sel h
  obtain ⟨d', τ', e, rfl⟩ := Sel_sel h'
  rw [(sel_inj d d' τ τ' e).1]

/-- What stands behind the selected probe (after its one live entry): the junk.  It gains one entry for every TWO
wraps (`jk_len`). -/
def jk : Nat → Term → Term → Term → List Term
  | 0, τ, P, Q => [τ ⬝ P ⬝ Q]
  | d + 1, τ, P, Q => bif odd d then (Q ⬝ (P ⬝ Q)) :: jk d τ Q (P ⬝ Q) else jk d τ Q (P ⬝ Q)

/-- The probe that is called, and its first entry. -/
def pk (q : Bool) (P Q : Term) : Term := bif q then Q else P
def pa (q : Bool) (P Q : Term) : Term := bif q then P ⬝ Q else Q

/-- One wrap is one step: `S σ P Q → σ Q (P Q)`. -/
theorem wrap_step (σ P Q : Term) : Hd 1 (S ⬝ σ ⬝ P ⬝ Q) (σ ⬝ Q ⬝ (P ⬝ Q)) := .of_runH rfl

theorem base_step (τ P Q : Term) : Hd 2 (S ⬝ S ⬝ τ ⬝ P ⬝ Q) (on P [Q, τ ⬝ P ⬝ Q]) := .of_runH rfl

/-- **THE PROBE LAW, all depths** (exactly `d + 2` steps, any payload, any probes, anything behind): the selector
of depth `d` on `P Q r`: even depth: `P` on `Q :: junk`; odd depth: `Q` on `(P Q) :: junk`. -/
theorem probe : ∀ (d : Nat) (τ P Q : Term) (r : List Term),
    Hd (d + 2) (on (sel d τ) (P :: Q :: r)) (on (pk (odd d) P Q) (pa (odd d) P Q :: (jk d τ P Q ++ r)))
  | 0, τ, P, Q, r => over (base_step τ P Q) r
  | d + 1, τ, P, Q, r => by
    have h1 : Hd 1 (on (sel (d + 1) τ) (P :: Q :: r)) (on (sel d τ) (Q :: (P ⬝ Q) :: r)) :=
      (wrap_step (sel d τ) P Q).apps r
    have h2 := probe d τ Q (P ⬝ Q) r
    have h3 := (h1.trans h2).cast (show 1 + (d + 2) = d + 1 + 2 by omega)
    show Hd (d + 1 + 2) _ (on (pk (!odd d) P Q) (pa (!odd d) P Q :: ((bif odd d then _ else _) ++ r)))
    cases h : odd d
    · rw [h] at h3; exact h3
    · rw [h] at h3; exact h3

/-- The probe law for `Sel` (semantic form): a kind 0 state reaches `P` on `Q :: r'`, a kind 1 state reaches `Q`
on `(P Q) :: r'`. -/
theorem probe_Sel {q : Bool} {σ : Term} (h : Sel q σ) (P Q : Term) (r : List Term) :
    ∃ n r', Hd n (on σ (P :: Q :: r)) (on (pk q P Q) (pa q P Q :: r')) := by
  obtain ⟨d, τ, rfl, rfl⟩ := Sel_sel h
  exact ⟨_, _, probe d τ P Q r⟩

theorem odd_mod : ∀ d, odd d = decide (d % 2 = 1)
  | 0 => rfl
  | d + 1 => by
    rw [odd, odd_mod d]
    rcases Nat.mod_two_eq_zero_or_one d with h | h
    · have : (d + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (d + 1) % 2 = 0 := by omega
      simp [h, this]

/-- The junk has `d / 2 + 1` entries. -/
theorem jk_len : ∀ (d : Nat) (τ P Q : Term), (jk d τ P Q).length = d / 2 + 1
  | 0, _, _, _ => rfl
  | d + 1, τ, P, Q => by
    show (bif odd d then _ else _ : List Term).length = _
    cases h : odd d
    · rw [odd_mod] at h
      have h' : d % 2 ≠ 1 := of_decide_eq_false h
      show (jk d τ Q (P ⬝ Q)).length = _
      rw [jk_len]; omega
    · rw [odd_mod] at h
      have h' : d % 2 = 1 := of_decide_eq_true h
      show (jk d τ Q (P ⬝ Q)).length + 1 = _
      rw [jk_len]; omega

/-- The probe law at depth 2, written out. -/
example (τ X Y : Term) :
    Hd 4 (S ⬝ (S ⬝ (S ⬝ S ⬝ τ)) ⬝ X ⬝ Y) (X ⬝ Y ⬝ (Y ⬝ (X ⬝ Y)) ⬝ (τ ⬝ (X ⬝ Y) ⬝ (Y ⬝ (X ⬝ Y)))) :=
  probe 2 τ X Y []

/-! ## STAGE 2: the interpreter with a flip -/

/-- RESET: the fresh state `S S F` of depth 0. -/
def R0 : Term := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)
/-- SET: the fresh state `S (S S F)` of depth 1. -/
def G1 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S)) ⬝ (S ⬝ S)
/-- IF: on an even depth the rest goes on, on an odd depth the term `b` (`ite_sel`). -/
def Tx (b : Term) : Term := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ b))
/-- KEEP: the rest on the same state (`kp_step`). -/
def Kp : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S

theorem kp_step (F α : Term) : ∃ j₁ j₂, Hd 6 (Kp ⬝ F ⬝ α) (on (F ⬝ α) [j₁, j₂]) := ⟨_, _, .of_runH rfl⟩

/-- RESET writes a fresh state of depth 0 whose payload is the rest. -/
theorem rst_step (F α : Term) : ∃ j, Hd 4 (R0 ⬝ F ⬝ α) (on (F ⬝ sel 0 F) [α, j]) := ⟨_, .of_runH rfl⟩

/-- SET writes a fresh state of depth 1 (one wrap) whose payload is the rest. -/
theorem set_step (F : Term) : ∃ j₁ j₂ j₃ j₄, Hd 11 (G1 ⬝ F) (on (F ⬝ sel 1 F) [j₁, j₂, j₃, j₄]) :=
  ⟨_, _, _, _, .of_runH rfl⟩

/-- IF, the call (ANY `α`). -/
theorem ite_call (b F α : Term) : ∃ j,
    Hd 6 (Tx b ⬝ F ⬝ α) (on α [F ⬝ α, b ⬝ α ⬝ (F ⬝ α), j]) := ⟨_, .of_runH rfl⟩

/-- **IF on ANY selector state** (exactly `d + 8` steps): even depth: the rest `F` goes on; odd depth: `b` goes on;
in both cases on the SAME state (same depth, same payload). -/
theorem ite_sel (b F τ : Term) (d : Nat) (r : List Term) : ∃ r',
    Hd (d + 8) (on (Tx b ⬝ F ⬝ sel d τ) r) (on (pk (odd d) F b ⬝ sel d τ) r') := by
  obtain ⟨j, h1⟩ := ite_call b F (sel d τ)
  have h2 := probe d τ (F ⬝ sel d τ) (b ⬝ sel d τ ⬝ (F ⬝ sel d τ)) (j :: r)
  have h3 := ((over h1 r).trans h2).cast (show 6 + (d + 2) = d + 8 by omega)
  cases h : odd d
  · rw [h] at h3; exact ⟨_, h3⟩
  · rw [h] at h3; exact ⟨(F ⬝ sel d τ) :: (pa true (F ⬝ sel d τ) (b ⬝ sel d τ ⬝ (F ⬝ sel d τ)) ::
      (jk d τ (F ⬝ sel d τ) (b ⬝ sel d τ ⬝ (F ⬝ sel d τ)) ++ j :: r)), h3⟩

inductive Prog
  | leaf (B : Term)
  | kp (P : Prog)
  | rst (P : Prog)
  | set (P : Prog)
  | flp (P : Prog)
  | ite (P₁ P₀ : Prog)

/-- The encoding: one fixed context per constructor.  `flp` is the only one that puts material BEHIND its hole. -/
def enc : Prog → Term
  | .leaf B => B
  | .kp P => Kp ⬝ enc P
  | .rst P => R0 ⬝ enc P
  | .set P => G1 ⬝ enc P
  | .flp P => flp (enc P)
  | .ite P₁ P₀ => Tx (enc P₁) ⬝ enc P₀

/-- The leaf that is reached and the DEPTH of the state there (the kind is its parity). -/
def fin : Prog → Nat → Term × Nat
  | .leaf B, d => (B, d)
  | .kp P, d => fin P d
  | .rst P, _ => fin P 0
  | .set P, _ => fin P 1
  | .flp P, d => fin P (d + 1)
  | .ite P₁ P₀, d => bif odd d then fin P₁ d else fin P₀ d

/-- Exact steps.  A test costs `d + 8`: the depth is the number of flips since the last reset (plus one after a
set). -/
def cost : Prog → Nat → Nat
  | .leaf _, _ => 0
  | .kp P, d => 6 + cost P d
  | .rst P, _ => 4 + cost P 0
  | .set P, _ => 11 + cost P 1
  | .flp P, d => 2 + cost P (d + 1)
  | .ite P₁ P₀, d => d + 8 + (bif odd d then cost P₁ d else cost P₀ d)

/-- **THE READER WITH A FLIP, all program trees**: from a state of depth `d`, any payload, anything behind: after
exactly `cost P d` steps the leaf `(fin P d).1` is at the head on a state of depth `(fin P d).2`. -/
theorem run : ∀ (P : Prog) (d : Nat) (τ : Term) (r : List Term), ∃ τ' r',
    Hd (cost P d) (on (enc P ⬝ sel d τ) r) (on ((fin P d).1 ⬝ sel (fin P d).2 τ') r')
  | .leaf _, _, τ, r => ⟨τ, r, .refl _⟩
  | .kp P, d, τ, r => by
    obtain ⟨j₁, j₂, h1⟩ := kp_step (enc P) (sel d τ)
    obtain ⟨τ', r', h2⟩ := run P d τ ([j₁, j₂] ++ r)
    exact ⟨τ', r', (over h1 r).trans h2⟩
  | .rst P, d, τ, r => by
    obtain ⟨j, h1⟩ := rst_step (enc P) (sel d τ)
    obtain ⟨τ', r', h2⟩ := run P 0 (enc P) ([sel d τ, j] ++ r)
    exact ⟨τ', r', (over h1 r).trans h2⟩
  | .set P, d, τ, r => by
    obtain ⟨j₁, j₂, j₃, j₄, h1⟩ := set_step (enc P)
    obtain ⟨τ', r', h2⟩ := run P 1 (enc P) ([j₁, j₂, j₃, j₄] ++ (sel d τ :: r))
    exact ⟨τ', r', (over h1 (sel d τ :: r)).trans h2⟩
  | .flp P, d, τ, r => by
    obtain ⟨τ', r', h2⟩ := run P (d + 1) τ ([sel d τ ⬝ (S ⬝ sel d τ)] ++ r)
    exact ⟨τ', r', (over (flp_step (enc P) (sel d τ)) r).trans h2⟩
  | .ite P₁ P₀, d, τ, r => by
    obtain ⟨r₁, h1⟩ := ite_sel (enc P₁) (enc P₀) τ d r
    show ∃ τ' r', Hd (d + 8 + (bif odd d then cost P₁ d else cost P₀ d)) _
      (on ((bif odd d then fin P₁ d else fin P₀ d).1 ⬝ sel (bif odd d then fin P₁ d else fin P₀ d).2 τ') r')
    cases h : odd d
    · rw [h] at h1
      obtain ⟨τ', r', h2⟩ := run P₀ d τ r₁
      exact ⟨τ', r', h1.trans h2⟩
    · rw [h] at h1
      obtain ⟨τ', r', h2⟩ := run P₁ d τ r₁
      exact ⟨τ', r', h1.trans h2⟩

/-- `run` for `Sel` states (the invariant in its semantic form). -/
theorem run_Sel (P : Prog) {q : Bool} {α : Term} (h : Sel q α) (r : List Term) : ∃ n B q' α' r',
    Sel q' α' ∧ Hd n (on (enc P ⬝ α) r) (on (B ⬝ α') r') := by
  obtain ⟨d, τ, rfl, rfl⟩ := Sel_sel h
  obtain ⟨τ', r', h1⟩ := run P d τ r
  exact ⟨_, _, _, _, r', sel_Sel _ τ', h1⟩

/-- Closed starts: under a `rst` ANY entry `x` will do as the first state; under a `set` nothing is needed. -/
theorem run_rst (P : Prog) (x : Term) (r : List Term) : ∃ τ' r',
    Hd (4 + cost P 0) (on (enc (.rst P) ⬝ x) r) (on ((fin P 0).1 ⬝ sel (fin P 0).2 τ') r') := by
  obtain ⟨j, h1⟩ := rst_step (enc P) x
  obtain ⟨τ', r', h2⟩ := run P 0 (enc P) ([x, j] ++ r)
  exact ⟨τ', r', (over h1 r).trans h2⟩

theorem run_set (P : Prog) (r : List Term) : ∃ τ' r',
    Hd (11 + cost P 1) (on (enc (.set P)) r) (on ((fin P 1).1 ⬝ sel (fin P 1).2 τ') r') := by
  obtain ⟨j₁, j₂, j₃, j₄, h1⟩ := set_step (enc P)
  obtain ⟨τ', r', h2⟩ := run P 1 (enc P) ([j₁, j₂, j₃, j₄] ++ r)
  exact ⟨τ', r', (over h1 r).trans h2⟩

/-- Only the parity of the depth decides which leaf is reached. -/
theorem fin_par : ∀ (P : Prog) (d d' : Nat), odd d = odd d' → (fin P d).1 = (fin P d').1
  | .leaf _, _, _, _ => rfl
  | .kp P, d, d', h => fin_par P d d' h
  | .rst _, _, _, _ => rfl
  | .set _, _, _, _ => rfl
  | .flp P, d, d', h => fin_par P (d + 1) (d' + 1) (congrArg (!·) h)
  | .ite P₁ P₀, d, d', h => by
    show (bif odd d then fin P₁ d else fin P₀ d).1 = (bif odd d' then fin P₁ d' else fin P₀ d').1
    rw [← h]
    cases odd d
    · exact fin_par P₀ d d' h
    · exact fin_par P₁ d d' h

/-- Purity of the encoding, for pure leaves. -/
def PureP : Prog → Prop
  | .leaf B => PureS B
  | .kp P => PureP P
  | .rst P => PureP P
  | .set P => PureP P
  | .flp P => PureP P
  | .ite P₁ P₀ => PureP P₁ ∧ PureP P₀

theorem enc_pure : ∀ P : Prog, PureP P → PureS (enc P)
  | .leaf _, h => h
  | .kp P, h => .app (.app (.app .S (.app .S (.app .S (.app .S .S)))) .S) (enc_pure P h)
  | .rst P, h => .app (.app (.app .S (.app .S (.app .S .S))) (.app .S .S)) (enc_pure P h)
  | .set P, h =>
    .app (.app (.app .S (.app .S (.app (.app .S (.app .S (.app .S .S))) .S))) (.app .S .S)) (enc_pure P h)
  | .flp P, h => .app (.app .S (.app .S (enc_pure P h))) .S
  | .ite P₁ P₀, h =>
    .app (.app (.app .S (.app .S .S)) (.app .S (.app (.app .S .S) (enc_pure P₁ h.1)))) (enc_pure P₀ h.2)

/-! ## Size: leaves of the term -/

def lv : Term → Nat
  | .app f x => lv f + lv x
  | _ => 1

/-- Copies of the end in the tree. -/
def ends : Prog → Nat
  | .leaf _ => 1
  | .kp P => ends P
  | .rst P => ends P
  | .set P => ends P
  | .flp P => ends P
  | .ite P₁ P₀ => ends P₁ + ends P₀

/-! ## Words: actions on one bit, and tests with a mark exit -/

def mk : Bool → Term
  | true => K
  | false => I

/-- The four maps of one bit. -/
inductive Mp
  | id | c0 | c1 | neg

def Mp.ap : Mp → Bool → Bool
  | .id, q => q
  | .c0, _ => false
  | .c1, _ => true
  | .neg, q => !q

/-- Every map of one bit is one of the four. -/
def Mp.of (f : Bool → Bool) : Mp :=
  match f false, f true with
  | false, false => .c0
  | false, true => .id
  | true, false => .neg
  | true, true => .c1

theorem Mp.of_ap (f : Bool → Bool) (q : Bool) : (Mp.of f).ap q = f q := by
  unfold Mp.of
  cases h0 : f false <;> cases h1 : f true <;> cases q <;> simp [Mp.ap, h0, h1]

/-- A letter: a map of the bit, or a TEST: `tst b m`: if the bit is `b`, exit with the mark `mk m`; else go on. -/
inductive Act
  | mp (m : Mp)
  | tst (b m : Bool)

/-- The context of a letter around the rest.  Each holds the rest ONCE. -/
def cact : Act → Prog → Prog
  | .mp .id, P => .kp P
  | .mp .c0, P => .rst P
  | .mp .c1, P => .set P
  | .mp .neg, P => .flp P
  | .tst true m, P => .ite (.leaf (mk m)) P
  | .tst false m, P => .ite P (.leaf (mk m))

/-- The program of a word: nested contexts around the end `E`. -/
def comp (E : Prog) : List Act → Prog
  | [] => E
  | a :: w => cact a (comp E w)

/-- The end: the bit `q` gives the mark `mk (e q)`. -/
def fnl (e : Bool → Bool) : Prog := .ite (.leaf (mk (e true))) (.leaf (mk (e false)))

/-- The automaton on the bit: the mark that is reached. -/
def sem (e : Bool → Bool) : List Act → Bool → Bool
  | [], q => e q
  | .mp m :: w, q => sem e w (m.ap q)
  | .tst b m :: w, q => bif q == b then m else sem e w q

theorem fin_comp (e : Bool → Bool) : ∀ (w : List Act) (d : Nat),
    (fin (comp (fnl e) w) d).1 = mk (sem e w (odd d))
  | [], d => by
    show (bif odd d then (mk (e true), d) else (mk (e false), d)).1 = mk (e (odd d))
    cases odd d <;> rfl
  | .mp .id :: w, d => fin_comp e w d
  | .mp .c0 :: w, _ => fin_comp e w 0
  | .mp .c1 :: w, _ => fin_comp e w 1
  | .mp .neg :: w, d => fin_comp e w (d + 1)
  | .tst true m :: w, d => by
    have ih := fin_comp e w d
    show (bif odd d then (mk m, d) else fin (comp (fnl e) w) d).1 = mk (bif odd d == true then m else sem e w (odd d))
    cases h : odd d
    · rw [h] at ih; exact ih
    · rfl
  | .tst false m :: w, d => by
    have ih := fin_comp e w d
    show (bif odd d then fin (comp (fnl e) w) d else (mk m, d)).1 = mk (bif odd d == false then m else sem e w (odd d))
    cases h : odd d
    · rfl
    · rw [h] at ih; exact ih

/-- **THE READER ON WORDS** (all words of maps and tests; any depth, payload, tail): after exactly
`cost (comp (fnl e) w) d` steps the mark `mk (sem e w (odd d))` is at the head. -/
theorem reads (e : Bool → Bool) (w : List Act) (d : Nat) (τ : Term) (r : List Term) : ∃ l,
    Hd (cost (comp (fnl e) w) d) (on (enc (comp (fnl e) w) ⬝ sel d τ) r) (on (mk (sem e w (odd d))) l) := by
  obtain ⟨τ', r', h⟩ := run (comp (fnl e) w) d τ r
  rw [fin_comp] at h
  exact ⟨_ :: r', h⟩

/-- Closed form: the word under a reset, applied to ANY entry `x`. -/
theorem reads0 (e : Bool → Bool) (w : List Act) (x : Term) (r : List Term) : ∃ l,
    Hd (4 + cost (comp (fnl e) w) 0) (on (enc (.rst (comp (fnl e) w)) ⬝ x) r) (on (mk (sem e w false)) l) := by
  obtain ⟨τ', r', h⟩ := run_rst (comp (fnl e) w) x r
  rw [fin_comp] at h
  exact ⟨_ :: r', h⟩

theorem reads1 (e : Bool → Bool) (w : List Act) (r : List Term) : ∃ l,
    Hd (11 + cost (comp (fnl e) w) 1) (on (enc (.set (comp (fnl e) w))) r) (on (mk (sem e w true)) l) := by
  obtain ⟨τ', r', h⟩ := run_set (comp (fnl e) w) r
  rw [fin_comp] at h
  exact ⟨_ :: r', h⟩

/-! ### Size is linear in the word -/

def asz : Act → Nat
  | .mp .id => 6
  | .mp .c0 => 6
  | .mp .c1 => 9
  | .mp .neg => 3
  | .tst _ _ => 7

def csz : List Act → Nat
  | [] => 0
  | a :: w => asz a + csz w

theorem lv_mk : ∀ m, lv (mk m) = 1
  | true => rfl
  | false => rfl

theorem lv_Kp : lv Kp = 6 := by decide
theorem lv_R0 : lv R0 = 6 := by decide
theorem lv_G1 : lv G1 = 9 := by decide

theorem lv_cact : ∀ (a : Act) (P : Prog), lv (enc (cact a P)) = asz a + lv (enc P)
  | .mp .id, P => by show lv Kp + lv (enc P) = 6 + lv (enc P); rw [lv_Kp]
  | .mp .c0, P => by show lv R0 + lv (enc P) = 6 + lv (enc P); rw [lv_R0]
  | .mp .c1, P => by show lv G1 + lv (enc P) = 9 + lv (enc P); rw [lv_G1]
  | .mp .neg, P => by
    show lv S + (lv S + lv (enc P)) + lv S = 3 + lv (enc P)
    show 1 + (1 + lv (enc P)) + 1 = 3 + lv (enc P)
    omega
  | .tst true m, P => by
    show lv S + (lv S + lv S) + (lv S + (lv S + lv S + lv (mk m))) + lv (enc P) = 7 + lv (enc P)
    rw [lv_mk]; rfl
  | .tst false m, P => by
    show lv S + (lv S + lv S) + (lv S + (lv S + lv S + lv (enc P))) + lv (mk m) = 7 + lv (enc P)
    rw [lv_mk]
    show 1 + (1 + 1) + (1 + (1 + 1 + lv (enc P))) + 1 = 7 + lv (enc P)
    omega

/-- **LINEAR SIZE, exact**: the term of a word has `csz w` leaves more than its end. -/
theorem size_word (E : Prog) : ∀ w : List Act, lv (enc (comp E w)) = csz w + lv (enc E)
  | [] => (Nat.zero_add _).symm
  | a :: w => by
    show lv (enc (cact a (comp E w))) = asz a + csz w + lv (enc E)
    rw [lv_cact, size_word E w, Nat.add_assoc]

theorem asz_le : ∀ a : Act, asz a ≤ 9
  | .mp .id => by decide
  | .mp .c0 => by decide
  | .mp .c1 => by decide
  | .mp .neg => by decide
  | .tst _ _ => by show 7 ≤ 9; decide

theorem csz_le : ∀ w : List Act, csz w ≤ 9 * w.length
  | [] => Nat.le_refl _
  | a :: w => by
    have h1 := asz_le a
    have h2 := csz_le w
    show asz a + csz w ≤ 9 * (w.length + 1)
    omega

/-- At most 9 leaves per letter, and 8 for the end. -/
theorem size_le (e : Bool → Bool) (w : List Act) : lv (enc (comp (fnl e) w)) ≤ 9 * w.length + 8 := by
  rw [size_word]
  have h := csz_le w
  have h2 : lv (enc (fnl e)) = 8 := by
    show lv S + (lv S + lv S) + (lv S + (lv S + lv S + lv (mk (e true)))) + lv (mk (e false)) = 8
    rw [lv_mk, lv_mk]; rfl
  omega

/-- A flip holds the rest ONCE: the tree of a word of maps has as many ends as its end (the applicative flip `flip2` has `2^m`: `ends_flips`). -/
theorem ends_maps (E : Prog) : ∀ ms : List Mp, ends (comp E (ms.map .mp)) = ends E
  | [] => rfl
  | .id :: ms => ends_maps E ms
  | .c0 :: ms => ends_maps E ms
  | .c1 :: ms => ends_maps E ms
  | .neg :: ms => ends_maps E ms

/-! ### Steps -/

theorem cost_fnl (e : Bool → Bool) (d : Nat) : cost (fnl e) d = d + 8 := by
  show d + 8 + (bif odd d then 0 else 0) = d + 8
  cases odd d <;> rfl

/-- Words of maps only: at most 12 steps per letter. -/
theorem cost_maps (e : Bool → Bool) : ∀ (ms : List Mp) (d : Nat),
    cost (comp (fnl e) (ms.map .mp)) d ≤ 12 * ms.length + d + 8
  | [], d => by rw [show cost (comp (fnl e) (([] : List Mp).map .mp)) d = cost (fnl e) d from rfl, cost_fnl]; simp
  | .id :: ms, d => by
    have h := cost_maps e ms d
    show 6 + cost (comp (fnl e) (ms.map .mp)) d ≤ 12 * (ms.length + 1) + d + 8
    omega
  | .c0 :: ms, d => by
    have h := cost_maps e ms 0
    show 4 + cost (comp (fnl e) (ms.map .mp)) 0 ≤ 12 * (ms.length + 1) + d + 8
    omega
  | .c1 :: ms, d => by
    have h := cost_maps e ms 1
    show 11 + cost (comp (fnl e) (ms.map .mp)) 1 ≤ 12 * (ms.length + 1) + d + 8
    omega
  | .neg :: ms, d => by
    have h := cost_maps e ms (d + 1)
    show 2 + cost (comp (fnl e) (ms.map .mp)) (d + 1) ≤ 12 * (ms.length + 1) + d + 8
    omega

theorem arith {A c n d d' : Nat} (hA : A ≤ d + 19) (hd : d' ≤ d + 1) (hc : c ≤ (n + 1) * (n + d' + 19)) :
    A + c ≤ (n + 1 + 1) * (n + 1 + d + 19) := by
  have h1 : (n + 1) * (n + d' + 19) ≤ (n + 1) * (n + 1 + d + 19) := Nat.mul_le_mul_left _ (by omega)
  have h2 : (n + 1 + 1) * (n + 1 + d + 19) = (n + 1) * (n + 1 + d + 19) + (n + 1 + d + 19) := Nat.succ_mul _ _
  omega

/-- All words (maps and tests): a QUADRATIC bound: a test costs the depth, and the depth can grow by one per
letter. -/
theorem cost_le (e : Bool → Bool) : ∀ (w : List Act) (d : Nat),
    cost (comp (fnl e) w) d ≤ (w.length + 1) * (w.length + d + 19)
  | [], d => by rw [show cost (comp (fnl e) []) d = cost (fnl e) d from rfl, cost_fnl]; simp
  | .mp .id :: w, d => arith (A := 6) (by omega) (Nat.le_succ d) (cost_le e w d)
  | .mp .c0 :: w, d => arith (A := 4) (by omega) (Nat.zero_le _) (cost_le e w 0)
  | .mp .c1 :: w, d => arith (A := 11) (by omega) (by omega) (cost_le e w 1)
  | .mp .neg :: w, d => arith (A := 2) (by omega) (Nat.le_refl _) (cost_le e w (d + 1))
  | .tst true m :: w, d => by
    have h := arith (A := d + 8) (by omega) (Nat.le_succ d) (cost_le e w d)
    show d + 8 + (bif odd d then 0 else cost (comp (fnl e) w) d) ≤ _
    cases odd d
    · exact h
    · exact Nat.le_trans (Nat.add_le_add_left (Nat.zero_le _) _) h
  | .tst false m :: w, d => by
    have h := arith (A := d + 8) (by omega) (Nat.le_succ d) (cost_le e w d)
    show d + 8 + (bif odd d then cost (comp (fnl e) w) d else 0) ≤ _
    cases odd d
    · exact Nat.le_trans (Nat.add_le_add_left (Nat.zero_le _) _) h
    · exact h

/-! ### Flips: parity, exact -/

theorem fin_flips (E : Prog) : ∀ (m d : Nat),
    fin (comp E ((List.replicate m Mp.neg).map .mp)) d = fin E (d + m)
  | 0, _ => rfl
  | m + 1, d => by
    show fin (comp E ((List.replicate m Mp.neg).map .mp)) (d + 1) = fin E (d + (m + 1))
    rw [fin_flips E m (d + 1), show d + 1 + m = d + (m + 1) by omega]

theorem cost_flips (E : Prog) : ∀ (m d : Nat),
    cost (comp E ((List.replicate m Mp.neg).map .mp)) d = 2 * m + cost E (d + m)
  | 0, d => by show cost E d = 2 * 0 + cost E (d + 0); simp
  | m + 1, d => by
    show 2 + cost (comp E ((List.replicate m Mp.neg).map .mp)) (d + 1) = 2 * (m + 1) + cost E (d + (m + 1))
    rw [cost_flips E m (d + 1), show d + 1 + m = d + (m + 1) by omega]
    omega

theorem sem_flips (e : Bool → Bool) : ∀ (m : Nat) (q : Bool),
    sem e ((List.replicate m Mp.neg).map .mp) q = e (q != odd m)
  | 0, q => by show e q = e (q != false); cases q <;> rfl
  | m + 1, q => by
    show sem e ((List.replicate m Mp.neg).map .mp) (!q) = e (q != !odd m)
    rw [sem_flips e m (!q)]
    cases q <;> cases odd m <;> rfl

/-- **PARITY BY `m` CONTEXT FLIPS, exact**: the closed term (under a reset, on any entry `x`) has `3 m + 14` leaves
(`parity_size`) and reaches the mark `K` iff `m` is odd, `I` iff `m` is even, after exactly `3 m + 12` steps. -/
theorem parity_flips (m : Nat) (x : Term) (r : List Term) : ∃ l,
    Hd (3 * m + 12) (on (enc (.rst (comp (fnl id) ((List.replicate m Mp.neg).map .mp))) ⬝ x) r) (on (mk (odd m)) l) := by
  obtain ⟨l, h⟩ := reads0 id ((List.replicate m Mp.neg).map .mp) x r
  rw [sem_flips, cost_flips, cost_fnl] at h
  have e : (false != odd m) = odd m := by cases odd m <;> rfl
  rw [show id (false != odd m) = odd m from e] at h
  exact ⟨l, h.cast (by omega)⟩

theorem csz_flips : ∀ m : Nat, csz ((List.replicate m Mp.neg).map .mp) = 3 * m
  | 0 => rfl
  | m + 1 => by
    show 3 + csz ((List.replicate m Mp.neg).map .mp) = 3 * (m + 1)
    rw [csz_flips m]; omega

theorem parity_size (m : Nat) :
    lv (enc (.rst (comp (fnl id) ((List.replicate m Mp.neg).map .mp)))) = 3 * m + 14 := by
  show lv R0 + lv (enc (comp (fnl id) ((List.replicate m Mp.neg).map .mp))) = 3 * m + 14
  rw [size_word, csz_flips, lv_R0]
  show 6 + (3 * m + 8) = 3 * m + 14
  omega

/-! ### Beyond parity: flips and a mid-word TEST that continues -/

inductive FT
  | f | t

/-- `f` flips; `t` tests: bit 1: exit with the mark `K`; bit 0: the reading goes on. -/
def ftA : FT → Act
  | .f => .mp .neg
  | .t => .tst true true

/-- The outcome: some test, or the end, sees the bit 1. -/
def hit : List FT → Bool → Bool
  | [], q => q
  | .f :: w, q => hit w (!q)
  | .t :: w, q => q || hit w q

theorem sem_ft : ∀ (w : List FT) (q : Bool), sem id (w.map ftA) q = hit w q
  | [], _ => rfl
  | .f :: w, q => sem_ft w (!q)
  | .t :: w, q => by
    show (bif q == true then true else sem id (w.map ftA) q) = (q || hit w q)
    rw [sem_ft w q]; cases q <;> rfl

/-- **ALL WORDS over {flip, test}**: the closed term on any `x`: the mark `K` iff some test letter, or the end, is
preceded by an odd number of flips; exact steps. -/
theorem ft_reads (w : List FT) (x : Term) (r : List Term) : ∃ l,
    Hd (4 + cost (comp (fnl id) (w.map ftA)) 0) (on (enc (.rst (comp (fnl id) (w.map ftA))) ⬝ x) r)
      (on (mk (hit w false)) l) := by
  obtain ⟨l, h⟩ := reads0 id (w.map ftA) x r
  rw [sem_ft] at h
  exact ⟨l, h⟩

theorem hit_flips (u : List FT) : ∀ (m : Nat) (q : Bool), hit (List.replicate m FT.f ++ u) q = hit u (q != odd m)
  | 0, q => by show hit u q = hit u (q != false); cases q <;> rfl
  | m + 1, q => by
    show hit (List.replicate m FT.f ++ u) (!q) = hit u (q != !odd m)
    rw [hit_flips u m (!q)]
    cases q <;> cases odd m <;> rfl

/-- The first test after `m` flips: odd `m`: the exit `K`; even `m`: the reading goes on with the rest `v` on the
bit 0.  A fact about the specification `hit`; on the term, a test that does not fire continues on the same state
by `ite_sel` and `run`. -/
theorem hit_first (m : Nat) (v : List FT) :
    hit (List.replicate m FT.f ++ FT.t :: v) false = (odd m || hit v (odd m)) := by
  rw [hit_flips]
  show ((false != odd m) || hit v (false != odd m)) = _
  cases odd m <;> rfl

/-! ## STAGE 3: every two-state automaton, as a letter-to-context encoding of words -/
/-! ## STAGE 3: every two-state automaton, as a letter-to-context encoding of words -/

section dfa
variable {σ : Type}

/-- The run of a two-state automaton with the transition table `δ`. -/
def runD (δ : σ → Bool → Bool) : List σ → Bool → Bool
  | [], q => q
  | a :: w, q => runD δ w (δ a q)

/-- The letter `a` ↦ the context of the map `δ a`. -/
def dW (δ : σ → Bool → Bool) (w : List σ) : List Act := w.map fun a => .mp (Mp.of (δ a))

/-- The closed term of a word: start state `q₀`, accepting states `acc`. -/
def dfa (δ : σ → Bool → Bool) (acc : Bool → Bool) (q₀ : Bool) (w : List σ) : Prog :=
  bif q₀ then .set (comp (fnl acc) (dW δ w)) else .rst (comp (fnl acc) (dW δ w))

theorem sem_dfa (δ : σ → Bool → Bool) (acc : Bool → Bool) : ∀ (w : List σ) (q : Bool),
    sem acc (dW δ w) q = acc (runD δ w q)
  | [], _ => rfl
  | a :: w, q => by
    show sem acc (dW δ w) ((Mp.of (δ a)).ap q) = acc (runD δ w (δ a q))
    rw [Mp.of_ap, sem_dfa δ acc w]

/-- **EVERY TWO-STATE AUTOMATON** (any alphabet, any transition table, any start, any accepting set): the term of
the word `w`, on any entry `x`, anything behind: after exactly `cost (dfa δ acc q₀ w) 0` steps the mark `K` is at the
head if `w` is accepted, the mark `I` if not. -/
theorem dfa_reads (δ : σ → Bool → Bool) (acc : Bool → Bool) (q₀ : Bool) (w : List σ) (x : Term) (r : List Term) :
    ∃ l, Hd (cost (dfa δ acc q₀ w) 0) (on (enc (dfa δ acc q₀ w) ⬝ x) r) (on (mk (acc (runD δ w q₀))) l) := by
  cases q₀
  · obtain ⟨l, h⟩ := reads0 acc (dW δ w) x r
    rw [sem_dfa] at h
    exact ⟨l, h⟩
  · obtain ⟨l, h⟩ := reads1 acc (dW δ w) (x :: r)
    rw [sem_dfa] at h
    exact ⟨l, h⟩

/-- The decision as an iff, at any time (head runs are determined: `WordReader.excl`). -/
theorem dfa_iff (δ : σ → Bool → Bool) (acc : Bool → Bool) (q₀ : Bool) (w : List σ) (x : Term) (r : List Term) :
    ((∃ n l, Hd n (on (enc (dfa δ acc q₀ w) ⬝ x) r) (on K l)) ↔ acc (runD δ w q₀) = true) ∧
    ((∃ n l, Hd n (on (enc (dfa δ acc q₀ w) ⬝ x) r) (on I l)) ↔ acc (runD δ w q₀) = false) := by
  obtain ⟨l0, h0⟩ := dfa_reads δ acc q₀ w x r
  refine ⟨⟨fun ⟨n, l, h⟩ => ?_, fun he => ?_⟩, ⟨fun ⟨n, l, h⟩ => ?_, fun he => ?_⟩⟩
  · cases he' : acc (runD δ w q₀)
    · rw [he'] at h0; exact (WordReader.excl h h0).elim
    · rfl
  · rw [he] at h0; exact ⟨_, l0, h0⟩
  · cases he' : acc (runD δ w q₀)
    · rfl
    · rw [he'] at h0; exact (WordReader.excl h0 h).elim
  · rw [he] at h0; exact ⟨_, l0, h0⟩

theorem dW_maps (δ : σ → Bool → Bool) (w : List σ) : dW δ w = (w.map fun a => Mp.of (δ a)).map .mp := by
  unfold dW; rw [List.map_map]; rfl

/-- LINEAR size and LINEAR time for automata (no tests): at most `9 |w| + 17` leaves, `12 |w| + 20` steps. -/
theorem dfa_size (δ : σ → Bool → Bool) (acc : Bool → Bool) (q₀ : Bool) (w : List σ) :
    lv (enc (dfa δ acc q₀ w)) ≤ 9 * w.length + 17 := by
  have h := size_le acc (dW δ w)
  have hl : (dW δ w).length = w.length := List.length_map _
  rw [hl] at h
  cases q₀
  · show lv R0 + lv (enc (comp (fnl acc) (dW δ w))) ≤ _
    rw [lv_R0]
    omega
  · show lv G1 + lv (enc (comp (fnl acc) (dW δ w))) ≤ _
    rw [lv_G1]
    omega

theorem dfa_cost (δ : σ → Bool → Bool) (acc : Bool → Bool) (q₀ : Bool) (w : List σ) :
    cost (dfa δ acc q₀ w) 0 ≤ 12 * w.length + 20 := by
  have hl : (w.map fun a => Mp.of (δ a)).length = w.length := List.length_map _
  cases q₀
  · have h := cost_maps acc (w.map fun a => Mp.of (δ a)) 0
    rw [hl, ← dW_maps] at h
    show 4 + cost (comp (fnl acc) (dW δ w)) 0 ≤ _
    omega
  · have h := cost_maps acc (w.map fun a => Mp.of (δ a)) 1
    rw [hl, ← dW_maps] at h
    show 11 + cost (comp (fnl acc) (dW δ w)) 1 ≤ _
    omega

end dfa

/-! ## Automata with two live states and two outcome sinks (with tests) -/

/-- A letter of such an automaton, as a short list of acts: a test for each live state that stops, then one map. -/
def sk (f : Bool → Sum Bool Bool) : List Act :=
  (match f false with | .inr m => [Act.tst false m] | .inl _ => []) ++
  ((match f true with | .inr m => [Act.tst true m] | .inl _ => []) ++
  [Act.mp (Mp.of (fun q => match f q with | .inl q' => q' | .inr _ => q))])

/-- The acts of a word: `δ a q = .inl q'` goes on in the live state `q'`; `δ a q = .inr m` stops with outcome `m`. -/
def wordE {σ : Type} (δ : σ → Bool → Sum Bool Bool) : List σ → List Act
  | [] => []
  | a :: w => sk (δ a) ++ wordE δ w

/-- The run of the automaton with two live states and two absorbing outcome sinks. -/
def runE {σ : Type} (δ : σ → Bool → Sum Bool Bool) (acc : Bool → Bool) : List σ → Bool → Bool
  | [], q => acc q
  | a :: w, q => match δ a q with
    | .inl q' => runE δ acc w q'
    | .inr m => m

theorem sem_tst (e : Bool → Bool) (b m : Bool) (v : List Act) (q : Bool) :
    sem e (.tst b m :: v) q = bif q == b then m else sem e v q := rfl

theorem sem_mp (e : Bool → Bool) (m : Mp) (v : List Act) (q : Bool) :
    sem e (.mp m :: v) q = sem e v (m.ap q) := rfl

theorem sk_sem (e : Bool → Bool) (f : Bool → Sum Bool Bool) (v : List Act) (q : Bool) :
    sem e (sk f ++ v) q = (match f q with | .inl q' => sem e v q' | .inr m => m) := by
  rcases h0 : f false with a0 | m0 <;> rcases h1 : f true with a1 | m1 <;> cases q <;>
    simp only [sk, h0, h1, List.nil_append, List.cons_append, sem_tst, sem_mp, Mp.of_ap] <;>
    rfl

theorem sem_wordE {σ : Type} (δ : σ → Bool → Sum Bool Bool) (acc : Bool → Bool) :
    ∀ (w : List σ) (q : Bool), sem acc (wordE δ w) q = runE δ acc w q
  | [], _ => rfl
  | a :: w, q => by
    show sem acc (sk (δ a) ++ wordE δ w) q = _
    rw [sk_sem]
    show _ = (match δ a q with | .inl q' => runE δ acc w q' | .inr m => m)
    cases δ a q with
    | inl q' => exact sem_wordE δ acc w q'
    | inr m => rfl

/-- **EVERY DFA WITH TWO LIVE STATES AND TWO OUTCOME SINKS**, from live state 0: the term of the word under a reset,
on any entry `x`, anything behind: after exactly `4 + cost` steps the mark `mk (runE δ acc w false)` is at the head. -/
theorem dfa4_reads {σ : Type} (δ : σ → Bool → Sum Bool Bool) (acc : Bool → Bool) (w : List σ) (x : Term)
    (r : List Term) : ∃ l, Hd (4 + cost (comp (fnl acc) (wordE δ w)) 0)
      (on (enc (.rst (comp (fnl acc) (wordE δ w))) ⬝ x) r) (on (mk (runE δ acc w false)) l) := by
  obtain ⟨l, h⟩ := reads0 acc (wordE δ w) x r
  rw [sem_wordE] at h
  exact ⟨l, h⟩

/-! ## The flip start and the class law of `PassiveNoGo` -/

open PassiveNoGo (Inv Cl Pre tK) in
/-- The start `S (S K) S α` is not an `Inv` start for `α ≠ S` (any `α`, `K`-free or not): the node `S (S K) ⬝ S`
is a `K`-containing part applied to the clean atom `S`, and `S` is not `α`-headed.  So the class law says nothing
about `flp_marked`. -/
theorem flp_not_inv {α : Term} (hS : α ≠ S) :
    ¬ Inv tK (Cl tK α) (S ⬝ (S ⬝ K) ⬝ S ⬝ α) := by
  intro h
  have h1 := h.1.2.2
  have hp : ¬ Pre α S := fun p => by
    rcases PassiveNoGo.pre_inv p with e | ⟨g', x, e, _⟩
    · exact hS e.symm
    · cases e
  have hS' : Cl tK α S := ⟨fun t => Bool.false_ne_true t, hp⟩
  exact h1 hS' rfl

/-! ## SET keeps the old state -/

/-- SET leaves the OLD state, whole, as the 5th entry behind the new state (after 4 junk entries that do not depend
on it). -/
theorem set_keeps_old (F α : Term) : ∃ j₁ j₂ j₃ j₄,
    Hd 11 (G1 ⬝ F ⬝ α) (on (F ⬝ (S ⬝ (S ⬝ S ⬝ F))) [j₁, j₂, j₃, j₄, α]) := by
  obtain ⟨j₁, j₂, j₃, j₄, h⟩ := set_step F
  exact ⟨j₁, j₂, j₃, j₄, over h [α]⟩

/-! ## The contrast: the applicative flip holds the rest twice -/

/-- The applicative flip: a test whose two branches are a reset and a set, each holding its own copy of the rest. -/
def flip2 (P : Prog) : Prog := .ite (.rst P) (.set P)

/-- `m` applicative flips around the end `E`. -/
def flips2 (E : Prog) : Nat → Prog
  | 0 => E
  | m + 1 => flip2 (flips2 E m)

/-- `flip2` is a flip of the bit: an odd depth goes on at depth 0, an even depth at depth 1. -/
theorem fin_flip2 (P : Prog) (d : Nat) : fin (flip2 P) d = bif odd d then fin P 0 else fin P 1 := rfl

/-- **`m` applicative flips: `2^m` copies of the end** (against `ends_maps`: the context flip keeps one). -/
theorem ends_flips (E : Prog) : ∀ m : Nat, ends (flips2 E m) = 2 ^ m * ends E
  | 0 => by show ends E = 2 ^ 0 * ends E; rw [Nat.pow_zero, Nat.one_mul]
  | m + 1 => by
    show ends (flips2 E m) + ends (flips2 E m) = _
    rw [ends_flips E m, Nat.pow_succ, Nat.mul_assoc, Nat.two_mul, Nat.mul_add]

theorem one_le_lv : ∀ t, 1 ≤ lv t
  | .app f _ => Nat.le_trans (one_le_lv f) (Nat.le_add_right _ _)
  | .S => Nat.le_refl _
  | .K => Nat.le_refl _
  | .I => Nat.le_refl _

/-- The term has at least as many leaves as the tree has ends. -/
theorem ends_le_lv : ∀ P : Prog, ends P ≤ lv (enc P)
  | .leaf B => one_le_lv B
  | .kp P => Nat.le_trans (ends_le_lv P) (Nat.le_add_left _ _)
  | .rst P => Nat.le_trans (ends_le_lv P) (Nat.le_add_left _ _)
  | .set P => Nat.le_trans (ends_le_lv P) (Nat.le_add_left _ _)
  | .flp P => by
    have h := ends_le_lv P
    show ends P ≤ 1 + (1 + lv (enc P)) + 1
    omega
  | .ite P₁ P₀ => by
    show ends P₁ + ends P₀ ≤ lv (Tx (enc P₁)) + lv (enc P₀)
    have h1 : lv (enc P₁) ≤ lv (Tx (enc P₁)) := by
      show lv (enc P₁) ≤ 1 + (1 + 1) + (1 + (1 + 1 + lv (enc P₁)))
      omega
    exact Nat.add_le_add (Nat.le_trans (ends_le_lv P₁) h1) (ends_le_lv P₀)

/-- The term of `m` applicative flips around the end `fnl e` has at least `2^m · 2` leaves. -/
theorem flips_size (e : Bool → Bool) (m : Nat) : 2 ^ m * 2 ≤ lv (enc (flips2 (fnl e) m)) := by
  have h := ends_le_lv (flips2 (fnl e) m)
  rw [ends_flips (fnl e) m] at h
  exact h

/-! ## End terms -/

/-- The case form `S (S S A) B` on `α`: `α` on `[B α, A α (B α)]` (3 steps). -/
theorem cse (A B α : Term) : Hd 3 (S ⬝ (S ⬝ S ⬝ A) ⬝ B ⬝ α) (α ⬝ (B ⬝ α) ⬝ (A ⬝ α ⬝ (B ⬝ α))) := .of_runH rfl

/-- The gadget inside SET: a fresh depth 0 state called on its own `S`-wrap and any `Q`: the rest on the depth 1
state `S (S S F)`, `Q` next (5 steps). -/
theorem relay_set (F Q : Term) : ∃ j₁ j₂,
    Hd 5 (S ⬝ S ⬝ F ⬝ (S ⬝ (S ⬝ S ⬝ F)) ⬝ Q) (on (F ⬝ (S ⬝ (S ⬝ S ⬝ F)) ⬝ Q) [j₁, j₂]) := ⟨_, _, .of_runH rfl⟩

/-- A depth 1 selector applied to `q`, `X`, `Y` calls its first new entry `X` (3 steps; `probe 1` with `Y` behind). -/
theorem applied_one (τ q X Y : Term) :
    Hd 3 (S ⬝ (S ⬝ S ⬝ τ) ⬝ q ⬝ X ⬝ Y) (X ⬝ (q ⬝ X) ⬝ (τ ⬝ X ⬝ (q ⬝ X)) ⬝ Y) := .of_runH rfl

/-- A depth 0 selector applied to `q`, `X`, `Y`: `q` on `X` and the junk `τ q X` (2 steps; `probe 0` with `Y`
behind). -/
theorem applied_zero (τ q X Y : Term) :
    Hd 2 (S ⬝ S ⬝ τ ⬝ q ⬝ X ⬝ Y) (q ⬝ X ⬝ (τ ⬝ q ⬝ X) ⬝ Y) := .of_runH rfl

/-- A lazy selector: `S (S x) F α`: `x` on `[F α, α (F α)]` (2 steps; `flp_step F` is `lazy_sel F S`). -/
theorem lazy_sel (x F α : Term) : Hd 2 (S ⬝ (S ⬝ x) ⬝ F ⬝ α) (x ⬝ (F ⬝ α) ⬝ (α ⬝ (F ⬝ α))) := .of_runH rfl

/-- The unit `S S`: the state is called on the second live entry `C` and on "the rest on me and `C`" (2 steps;
`probe 0` with payload `F`). -/
theorem sel_second (F α C : Term) : Hd 2 (S ⬝ S ⬝ F ⬝ α ⬝ C) (α ⬝ C ⬝ (F ⬝ α ⬝ C)) := .of_runH rfl

/-! ## Concrete checks (closed terms, the machine itself) -/


-- three flips: K after 3·3 + 12 = 21 steps
example : (ParityStack.runH 21 (enc (.rst (comp (fnl id) ((List.replicate 3 Mp.neg).map .mp))) ⬝ S)).map GrowthWall.hd
    = some K := rfl
-- two flips: I after 18 steps
example : (ParityStack.runH 18 (enc (.rst (comp (fnl id) ((List.replicate 2 Mp.neg).map .mp))) ⬝ S)).map GrowthWall.hd
    = some I := rfl
-- f f t f t f : the first test sees 0 and the reading goes on; the second test sees 1: exit K
example : hit [.f, .f, .t, .f, .t, .f] false = true := rfl
example : 4 + cost (comp (fnl id) ([FT.f, .f, .t, .f, .t, .f].map ftA)) 0 = 31 := rfl
example : (ParityStack.runH 31 (enc (.rst (comp (fnl id) ([FT.f, .f, .t, .f, .t, .f].map ftA))) ⬝ S)).map GrowthWall.hd
    = some K := rfl
-- f f t f f : both the test and the end see 0: I
example : 4 + cost (comp (fnl id) ([FT.f, .f, .t, .f, .f].map ftA)) 0 = 34 := rfl
example : (ParityStack.runH 34 (enc (.rst (comp (fnl id) ([FT.f, .f, .t, .f, .f].map ftA))) ⬝ S)).map GrowthWall.hd
    = some I := rfl


end SelectorReader
