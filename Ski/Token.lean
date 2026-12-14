import Ski.Adjacency
import Ski.SelfStop
import Ski.ForLoop
open Term

/-!
# Token: a token machine for S-terms with inert constants, and head reduction

THE SETTING.  Terms over `S`, with `K` and `I` as INERT CONSTANTS: no rule fires on `K` or on `I`.  This is NOT SKI
reduction: `K S K` stops at `K` on two arguments.  Head reduction `Hd` (`ParityStack.Hd`) fires the S rule at the
head only, `S a b c r₁ … r_m → a c (b c) r₁ … r_m`; the run stops at an inert constant, or at an `S` with fewer than
three arguments.  It is weak head reduction of the combinator `S`.  Every term is `x r₁ … r_k` with `x` a leaf
(`Leaf`: `S`, `K` or `I`); for one head step, the origin map `orig` sends a node of the reduct to its source in the
redex term (`a`, `b`, the two copies of `c` and the `r_j` to their places; the three new application nodes are not
mapped); `HdO n t u o` is a head run of `n` steps from `t` to `u` with `o` the origin in `t` of the head occurrence
of `u`, the composite of these maps.

THE MACHINE.  A token walks the static term `t`.  A state `St` is a position (a node of `t`, written as the path from
the node up to the root, `false` = function side; `node t pos` is the subterm there), a direction (`down`), a tape
over `p | address`, and a log of addresses.  Addresses `Ad`: `X o | Z1 o l | Y o l | Z2 o l l'`, `o` an S leaf (one
constructor per variable occurrence of the body of `S = λxyz. x z (y z)`).  The four application rules: going down
at an application, push `p` and enter the function part; going up from a function part, pop `p` and continue up, or
pop an address, push it on the log and enter the argument going down; going up from an argument, move the top of
the log onto the tape and enter the function part going down.  At an S leaf `o` going down, the table `sLeaf o`
rewrites the top of the tape by four link pairs `p p p ↔ X_o p p`, `X_o l ↔ p p Z1_o[l]`, `X_o p l ↔ p Y_o[l] p`,
`p Y_o[l] l' ↔ p p Z2_o[l, l']` (a line that reads a label fires only if the label's leaf is `o`), and the token
turns up.  Otherwise there is no step: at `K`, at `I`, at a non-existent node, going up at the root, on an empty tape
or log where one is read, or where the table has no line.  Start `init`: the root, down, empty tape and log.
`step` is this machine; `stepB` uses the label-blind table `sLeafB`; `stepN t N s` runs `N` steps.

THE THEOREM.
* `simulation`: for a leaf `x`, `k < 3` if `x = S`, and a node `o`: the head run of `t` ends at `x` on `k` arguments
  with its head occurrence originating at `o` (`HdO`) iff the token run from `init` reaches `(o, down, p^k, L)` for
  some log `L`, and `o` holds `x`.  That state is final (`leaf_final`); a final state is reached at most once
  (`halt_det`, `halt_max`).
* `arrival` (`K` or `I` on `k` arguments) and `stuck` (`S` on `k < 3` arguments): the same, without origins.
* `halt_shape`: every final state reached from `init` is down, at a node holding a leaf `x`, with tape `p^k`, and
  `k < 3` if `x = S`.  No other halting state is reachable (`complete`: it is the one of `simulation`).
* `divergence`: the head run has `n` steps for every `n` iff the token run has `N` steps for every `N`.
* `sound`: for every reduct `x r₁ … r_k` of the head run (`x` a leaf, `o` the origin of its head occurrence) the token
  passes through `(o, down, p^k, L)` for some `L`.
* `orig_leaf`: after one head step, every leaf occurrence of the reduct holds the same leaf at its origin.
* `blind_agrees`: on every state reached from `init`, the label-blind machine takes the same step (or both none);
  `blind_runs`: the two machines have the same runs from `init`.
* `halts_iff`, `halts_iff_end`: the token halts iff the head run reaches a term from which no head step applies; then
  the end term is `x r₁ … r_k`, `x` a leaf, `k < 3` if `x = S`, and the final state is `(o, down, p^k, L)` with `o`
  the origin of the end term's head occurrence.

PROOF SHAPE.  (1) `sim1`/`simN`: a one-step stuttering forward simulation from the token run on the reduct to the
token run on the redex term (each transition matched by one to six), through the relation `R`.  (2) Determinism:
`halt_max`, `halt_det`.  (3) `complete_aux`: induction on the length of the token run, with the strictness from the
three transitions the redex term spends at the contracted `S`.

SOURCES AND NOVELTY.  The machine and its application rules are the interaction abstract machine for the λ-calculus
(the λ-IAM of Accattoli, Dal Lago and Vanoni, 2020; after Danos and Regnier, and Mackie), applied to
`S = λxyz. x z (y z)` with the leaf's inner positions compiled into one table.  Their soundness theorem is for linear
head evaluation and observes the head variable.  Proved here: a direct, step-by-step simulation of head reduction of
S-terms that identifies the head OCCURRENCE (through origins).  No claim is made that the compiled table is new.

WHAT IS NOT PROVED.  Reversibility or injectivity of the machine on these terms; a closed formula for addresses (a
route rule); step counts or space bounds; the order of the visits in `sound`, or that they are the only visits; more
than two inert constants (the proofs inspect constants only as "not `S`, not an application"); anything about storage
classes, decidability or universality.  "The head run terminates or diverges" as a disjunction uses excluded middle
(termination is Σ₁) and is not stated here; `halts_iff`, `halts_iff_end` and `divergence` are constructive.

## Summary

Setting.  Terms `t ::= S | K | I | t t`, where `K` and `I` are inert constants (no rule fires on them).  A head step
is `S a b c r₁ … r_m → a c (b c) r₁ … r_m`; the head run of `t` is the sequence of head steps from `t`.  Every term is
`x r₁ … r_k` with `x` an atom; the run stops exactly when `x` is `K` or `I`, or `x = S` and `k < 3`.  A node of `t` is
a path in its syntax tree.  For one head step, the origin map sends each node of the reduct to its source in the redex
term (`a`, `b`, the two copies of `c` and the `r_j` to their places; the three new application nodes are unmapped);
the origin of the head occurrence of the `n`-th reduct is the composite of these maps.

Token machine.  States (node, direction, tape, log); tape letters are `p` and addresses; addresses are `X_o`,
`Z1_o[l]`, `Y_o[l]`, `Z2_o[l, l']` for an S-occurrence `o`.  Start: root, down, empty tape and log.  Rules: at an
application going down, push `p` and enter the function part; going up from a function part, pop `p` and continue
up, or pop an address, push it on the log and enter the argument going down; going up from an argument, pop the log
onto the tape and enter the function part going down.  At an S-occurrence `o` going down, the table
`p p p ↔ X_o p p`, `X_o l ↔ p p Z1_o[l]`, `X_o p l ↔ p Y_o[l] p`, `p Y_o[l] l' ↔ p p Z2_o[l, l']` rewrites the top
of the tape (labels must be `o`'s own) and the token turns up.  Otherwise there is no step.

Theorem (axioms `propext` and `Quot.sound` only).  Let `t` be a term.
 (1) Arrival.  Let `o` be an occurrence of an atom `x` in `t` and `k` a number, `k < 3` if `x = S`.  The head run of
     `t` ends at `x r₁ … r_k` with its head occurrence originating at `o` if and only if the token run of `t` reaches
     `(o, down, p^k, L)` for some log `L`.  That state is final.
 (2) No other halt.  Every final state reached from the start has this form: down, at an occurrence of an atom `x`,
     tape `p^k`, and `k < 3` if `x = S`.  In particular the label check never fails on a reachable state, and the
     label-blind table takes the same steps.
 (3) Divergence.  The head run of `t` is infinite if and only if the token run is infinite.
 Moreover, for every `n`, if the `n`-th reduct is `x r₁ … r_k` with head origin `o`, the token passes through
 `(o, down, p^k, L)` for some `L`.
Corollary.  The head run of `t` ends at `K` (resp. `I`) on `k` arguments iff the token halts at an occurrence of `K`
(resp. `I`) with tape `p^k`; it ends at `S` on `k < 3` arguments iff the token halts at an occurrence of `S` with tape
`p^k`.  The final state, when it exists, is unique.  (The case split "terminates or diverges" itself uses excluded
middle; (1)-(3) are constructive.)

Cautions.  `K` and `I` are inert: "weak head reduction of SKI terms" would be a false description (`K S K` has the
CL head normal form `S`; here the run stops at `K` on two arguments and the token halts at `K` with `p p`).  The
visits of "moreover" are not claimed to be ordered, counted, or the only ones.

Checks (section `Pins`).  Three head runs derived by hand, against the machine: `T1 = S S S (S K) K` (three steps,
`K` on two arguments, origin inside the first copy of `c = S K`), `T2 = S (S S) K S` (two steps, stuck at the second
`S` of `S S` on two arguments), `T3 = S (S S) S K K` (four steps; the head `K` is the second copy of `c = K` made by
the first step, not the other `K`; the final log holds a `Z2` address); and three runs of earlier constructions
(`Loop`, `Flip`, `Sel`).
-/

namespace Token
open ParityReader (hdS)
open ParityStack (Hd)
open SteeredLoop (on)
open GrowthWall (hd args)

/-- A node, as the path from the node UP to the root (head = last edge; `false` = function side). -/
abbrev Pos := List Bool

/-- Copy addresses: one constructor per variable occurrence of the body of S; `o` is the S leaf. -/
inductive Ad
  | X (o : Pos)
  | Z1 (o : Pos) (l : Ad)
  | Y (o : Pos) (l : Ad)
  | Z2 (o : Pos) (l l' : Ad)
  deriving DecidableEq

inductive Sym
  | p
  | l (x : Ad)
  deriving DecidableEq

structure St where
  pos : Pos
  down : Bool
  tape : List Sym
  log : List Ad
  deriving DecidableEq

def child : Bool → Term → Option Term
  | false, app f _ => some f
  | true, app _ x => some x
  | _, _ => none

/-- The subterm at a node (path given from the node up to the root). -/
def node (t : Term) : Pos → Option Term
  | [] => some t
  | b :: m => (node t m).bind (child b)

open Sym Ad in
/-- The S leaf at `o`: a partial involution on tape prefixes (four link pairs); it reads only its own labels. -/
def sLeaf (o : Pos) : List Sym → Option (List Sym)
  | p :: p :: p :: T => some (l (X o) :: p :: p :: T)
  | l (X o') :: p :: p :: T => if o' = o then some (p :: p :: p :: T) else none
  | l (X o') :: l a :: T => if o' = o then some (p :: p :: l (Z1 o a) :: T) else none
  | p :: p :: l (Z1 o' a) :: T => if o' = o then some (l (X o) :: l a :: T) else none
  | l (X o') :: p :: l a :: T => if o' = o then some (p :: l (Y o a) :: p :: T) else none
  | p :: l (Y o' a) :: p :: T => if o' = o then some (l (X o) :: p :: l a :: T) else none
  | p :: l (Y o' a) :: l b :: T => if o' = o then some (p :: p :: l (Z2 o a b) :: T) else none
  | p :: p :: l (Z2 o' a b) :: T => if o' = o then some (p :: l (Y o a) :: l b :: T) else none
  | _ => none

open Sym Ad in
/-- The label-blind table: the same eight lines without the label check (the leaf of a read label is ignored). -/
def sLeafB (o : Pos) : List Sym → Option (List Sym)
  | p :: p :: p :: T => some (l (X o) :: p :: p :: T)
  | l (X _) :: p :: p :: T => some (p :: p :: p :: T)
  | l (X _) :: l a :: T => some (p :: p :: l (Z1 o a) :: T)
  | p :: p :: l (Z1 _ a) :: T => some (l (X o) :: l a :: T)
  | l (X _) :: p :: l a :: T => some (p :: l (Y o a) :: p :: T)
  | p :: l (Y _ a) :: p :: T => some (l (X o) :: p :: l a :: T)
  | p :: l (Y _ a) :: l b :: T => some (p :: p :: l (Z2 o a b) :: T)
  | p :: p :: l (Z2 _ a b) :: T => some (p :: l (Y o a) :: l b :: T)
  | _ => none

/-- One transition, for a given leaf table. -/
def stepG (tbl : Pos → List Sym → Option (List Sym)) (t : Term) (s : St) : Option St :=
  match s.down with
  | true =>
    match node t s.pos with
    | some (app _ _) => some ⟨false :: s.pos, true, .p :: s.tape, s.log⟩
    | some S => (tbl s.pos s.tape).map fun T => ⟨s.pos, false, T, s.log⟩
    | _ => none
  | false =>
    match s.pos with
    | [] => none
    | false :: m =>
      match s.tape with
      | .p :: T => some ⟨m, false, T, s.log⟩
      | .l a :: T => some ⟨true :: m, true, T, a :: s.log⟩
      | [] => none
    | true :: m =>
      match s.log with
      | a :: L => some ⟨false :: m, true, .l a :: s.tape, L⟩
      | [] => none

/-- THE machine: label-checking. -/
abbrev step : Term → St → Option St := stepG sLeaf
/-- The label-blind machine. -/
abbrev stepB : Term → St → Option St := stepG sLeafB

def stepN (t : Term) : Nat → St → Option St
  | 0, s => some s
  | n + 1, s => (step t s).bind (stepN t n)

def init : St := ⟨[], true, [], []⟩

/-! ## The table: its lines with the leaf's own labels, and renaming -/

open Sym Ad in
section
variable (o : Pos) (a b : Ad) (T : List Sym)
theorem sl1 : sLeaf o (p :: p :: p :: T) = some (l (X o) :: p :: p :: T) := rfl
theorem sl4 : sLeaf o (l (X o) :: p :: p :: T) = some (p :: p :: p :: T) := by simp [sLeaf]
theorem sl2 : sLeaf o (l (X o) :: l a :: T) = some (p :: p :: l (Z1 o a) :: T) := by simp [sLeaf]
theorem sl7 : sLeaf o (p :: p :: l (Z1 o a) :: T) = some (l (X o) :: l a :: T) := by simp [sLeaf]
theorem sl3 : sLeaf o (l (X o) :: p :: l a :: T) = some (p :: l (Y o a) :: p :: T) := by simp [sLeaf]
theorem sl6 : sLeaf o (p :: l (Y o a) :: p :: T) = some (l (X o) :: p :: l a :: T) := by simp [sLeaf]
theorem sl5 : sLeaf o (p :: l (Y o a) :: l b :: T) = some (p :: p :: l (Z2 o a b) :: T) := by simp [sLeaf]
theorem sl8 : sLeaf o (p :: p :: l (Z2 o a b) :: T) = some (p :: l (Y o a) :: l b :: T) := by simp [sLeaf]
end

/-- Renaming of the leaf labels in an address. -/
def mapA (g : Pos → Pos) : Ad → Ad
  | .X o => .X (g o)
  | .Z1 o l => .Z1 (g o) (mapA g l)
  | .Y o l => .Y (g o) (mapA g l)
  | .Z2 o l l' => .Z2 (g o) (mapA g l) (mapA g l')

def mapS (g : Pos → Pos) : Sym → Sym
  | .p => .p
  | .l x => .l (mapA g x)

/-- The table commutes with every renaming of labels (the renaming need not be injective). -/
theorem sLeaf_map (g : Pos → Pos) {o : Pos} {T T' : List Sym} (h : sLeaf o T = some T') :
    sLeaf (g o) (T.map (mapS g)) = some (T'.map (mapS g)) := by
  unfold sLeaf at h
  split at h <;> (try split at h) <;> (first | cases h | skip)
  all_goals (try subst_vars) <;> simp [sLeaf, mapS, mapA]

/-- Where the checking table fires, the blind one does the same. -/
theorem sLeaf_sub {o : Pos} {T T' : List Sym} (h : sLeaf o T = some T') : sLeafB o T = some T' := by
  unfold sLeaf at h
  split at h <;> (try split at h) <;> (first | cases h | skip)
  all_goals (try subst_vars) <;> simp [sLeafB]

theorem map_rep (g : Pos → Pos) : ∀ k : Nat, (List.replicate k Sym.p).map (mapS g) = List.replicate k Sym.p
  | 0 => rfl
  | k + 1 => congrArg (Sym.p :: ·) (map_rep g k)

/-! ## Transitions as rewriting lemmas -/

section
variable {tbl : Pos → List Sym → Option (List Sym)}
theorem stepG_D {t : Term} {pos : Pos} {f x : Term} (h : node t pos = some (f ⬝ x)) (T : List Sym) (L : List Ad) :
    stepG tbl t ⟨pos, true, T, L⟩ = some ⟨false :: pos, true, .p :: T, L⟩ := by
  simp only [stepG, h]
theorem stepG_S {t : Term} {pos : Pos} (h : node t pos = some S) {T T' : List Sym} (hT : tbl pos T = some T') (L : List Ad) :
    stepG tbl t ⟨pos, true, T, L⟩ = some ⟨pos, false, T', L⟩ := by
  simp only [stepG, h, hT, Option.map]
theorem stepG_Sn {t : Term} {pos : Pos} (h : node t pos = some S) {T : List Sym} (hT : tbl pos T = none) (L : List Ad) :
    stepG tbl t ⟨pos, true, T, L⟩ = none := by
  simp only [stepG, h, hT, Option.map]
theorem stepG_K {t : Term} {pos : Pos} (h : node t pos = some K) (T : List Sym) (L : List Ad) :
    stepG tbl t ⟨pos, true, T, L⟩ = none := by
  simp only [stepG, h]
theorem stepG_I {t : Term} {pos : Pos} (h : node t pos = some I) (T : List Sym) (L : List Ad) :
    stepG tbl t ⟨pos, true, T, L⟩ = none := by
  simp only [stepG, h]
theorem stepG_none {t : Term} {pos : Pos} (h : node t pos = none) (T : List Sym) (L : List Ad) :
    stepG tbl t ⟨pos, true, T, L⟩ = none := by
  simp only [stepG, h]
end

theorem step_D {t : Term} {pos : Pos} {f x : Term} (h : node t pos = some (f ⬝ x)) (T : List Sym) (L : List Ad) :
    step t ⟨pos, true, T, L⟩ = some ⟨false :: pos, true, .p :: T, L⟩ := stepG_D h T L
theorem step_S {t : Term} {pos : Pos} (h : node t pos = some S) {T T' : List Sym} (hT : sLeaf pos T = some T') (L : List Ad) :
    step t ⟨pos, true, T, L⟩ = some ⟨pos, false, T', L⟩ := stepG_S h hT L
theorem step_Sn {t : Term} {pos : Pos} (h : node t pos = some S) {T : List Sym} (hT : sLeaf pos T = none) (L : List Ad) :
    step t ⟨pos, true, T, L⟩ = none := stepG_Sn h hT L
theorem step_K {t : Term} {pos : Pos} (h : node t pos = some K) (T : List Sym) (L : List Ad) :
    step t ⟨pos, true, T, L⟩ = none := stepG_K h T L
theorem step_I {t : Term} {pos : Pos} (h : node t pos = some I) (T : List Sym) (L : List Ad) :
    step t ⟨pos, true, T, L⟩ = none := stepG_I h T L
theorem step_none {t : Term} {pos : Pos} (h : node t pos = none) (T : List Sym) (L : List Ad) :
    step t ⟨pos, true, T, L⟩ = none := stepG_none h T L
theorem up_p (t : Term) (m : Pos) (T : List Sym) (L : List Ad) :
    step t ⟨false :: m, false, .p :: T, L⟩ = some ⟨m, false, T, L⟩ := rfl
theorem up_in (t : Term) (m : Pos) (x : Ad) (T : List Sym) (L : List Ad) :
    step t ⟨false :: m, false, .l x :: T, L⟩ = some ⟨true :: m, true, T, x :: L⟩ := rfl
theorem up_out (t : Term) (m : Pos) (x : Ad) (T : List Sym) (L : List Ad) :
    step t ⟨true :: m, false, T, x :: L⟩ = some ⟨false :: m, true, .l x :: T, L⟩ := rfl

theorem stepN_cons {t : Term} {s s1 s2 : St} {n : Nat} (h : step t s = some s1) (h' : stepN t n s1 = some s2) :
    stepN t (n + 1) s = some s2 := by
  simp only [stepN, h, Option.bind_some, h']

theorem stepN_add (t : Term) : ∀ (a b : Nat) (s : St), stepN t (a + b) s = (stepN t a s).bind (stepN t b)
  | 0, b, s => by rw [Nat.zero_add]; rfl
  | a + 1, b, s => by
    rw [Nat.succ_add]
    show (step t s).bind (stepN t (a + b)) = ((step t s).bind (stepN t a)).bind (stepN t b)
    cases step t s with
    | none => rfl
    | some x => exact stepN_add t a b x

theorem none_ne {α : Type} {x : α} (h : (none : Option α) = some x) : False := by cases h

/-- A final state is reached at most once, and no run goes beyond it. -/
theorem halt_max {t : Term} {s x y : St} {N K : Nat} (h : stepN t N s = some x) (hx : step t x = none)
    (h' : stepN t K s = some y) : K ≤ N := by
  apply Nat.le_of_not_lt
  intro hlt
  obtain ⟨d, rfl⟩ : ∃ d, K = N + (d + 1) := ⟨K - N - 1, by omega⟩
  rw [stepN_add, h] at h'
  have : stepN t (d + 1) x = none := by show (step t x).bind _ = none; rw [hx]; rfl
  rw [Option.bind_some, this] at h'
  cases h'

theorem halt_det {t : Term} {s x y : St} {N K : Nat} (h : stepN t N s = some x) (hx : step t x = none)
    (h' : stepN t K s = some y) (hy : step t y = none) : x = y := by
  have e : K = N := Nat.le_antisymm (halt_max h hx h') (halt_max h' hy h)
  subst e
  rw [h] at h'
  exact Option.some.inj h'

theorem run_or_halt (t : Term) : ∀ (n : Nat) (s : St), (∃ x, stepN t n s = some x) ∨
    ∃ n1 x, n1 < n ∧ stepN t n1 s = some x ∧ step t x = none
  | 0, s => .inl ⟨s, rfl⟩
  | n + 1, s => by
    rcases run_or_halt t n s with ⟨x, hx⟩ | ⟨n1, x, h1, h2, h3⟩
    · cases hs : step t x with
      | none => exact .inr ⟨n, x, Nat.lt_succ_self n, hx, hs⟩
      | some y =>
        refine .inl ⟨y, ?_⟩
        rw [stepN_add, hx]
        show (step t x).bind _ = _
        rw [hs]; rfl
    · exact .inr ⟨n1, x, Nat.lt_succ_of_lt h1, h2, h3⟩

/-! ## Nodes of a spine -/

abbrev base (m : Nat) : Pos := List.replicate m false

theorem node_append (t : Term) (σ : Pos) : ∀ q : Pos, node t (q ++ σ) = (node t σ).bind (fun u => node u q)
  | [] => by
    show node t σ = (node t σ).bind (fun u => some u)
    cases node t σ <;> rfl
  | b :: q => by
    show (node t (q ++ σ)).bind (child b) = _
    rw [node_append t σ q]
    cases node t σ with
    | none => rfl
    | some u => rfl

theorem node_on_base : ∀ (r : List Term) (u : Term), node (on u r) (base r.length) = some u
  | [], _ => rfl
  | x :: r, u => by
    show (node (on (u ⬝ x) r) (base r.length)).bind (child false) = some u
    rw [node_on_base r]; rfl

theorem node_on_spine : ∀ (r : List Term) (u : Term) (j : Nat), j < r.length →
    ∃ f x, node (on u r) (base j) = some (f ⬝ x)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | x :: r, u, j, h => by
    rcases Nat.lt_or_ge j r.length with h' | h'
    · exact node_on_spine r (u ⬝ x) j h'
    · have e : j = r.length := Nat.le_antisymm (Nat.le_of_lt_succ h) h'
      subst e
      exact ⟨u, x, node_on_base r (u ⬝ x)⟩

theorem node_on_rest : ∀ (r : List Term) (u u' : Term) (j : Nat), j < r.length → ∀ q : Pos,
    node (on u r) (q ++ true :: base j) = node (on u' r) (q ++ true :: base j)
  | [], _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | x :: r, u, u', j, h, q => by
    rcases Nat.lt_or_ge j r.length with h' | h'
    · exact node_on_rest r (u ⬝ x) (u' ⬝ x) j h' q
    · have e : j = r.length := Nat.le_antisymm (Nat.le_of_lt_succ h) h'
      subst e
      rw [node_append, node_append]
      show ((node (on (u ⬝ x) r) (base r.length)).bind (child true)).bind _ =
        ((node (on (u' ⬝ x) r) (base r.length)).bind (child true)).bind _
      rw [node_on_base, node_on_base]; rfl

/-- Straight down the spine. -/
theorem desc {t : Term} : ∀ (k : Nat), (∀ j, j < k → ∃ f x, node t (base j) = some (f ⬝ x)) →
    stepN t k init = some ⟨base k, true, List.replicate k .p, []⟩
  | 0, _ => rfl
  | k + 1, h => by
    rw [stepN_add, desc k (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    obtain ⟨f, x, e⟩ := h k (Nat.lt_succ_self k)
    show (step t _).bind _ = _
    rw [step_D e]; rfl

/-! ## Origins -/


/-- The origin of a node of the reduct, paths from the ROOT; `m` = number of arguments behind the redex.
The three new nodes `a c (b c)`, `a c`, `b c` have no origin (the value there is arbitrary). -/
def origF : Nat → List Bool → List Bool
  | m + 1, false :: r => false :: origF m r
  | _ + 1, r => r
  | 0, false :: false :: q => false :: false :: true :: q
  | 0, false :: true :: q => true :: q
  | 0, true :: false :: q => false :: true :: q
  | 0, true :: true :: q => true :: q
  | 0, r => r

/-- The same on the machine's positions (node up to root). -/
def orig (m : Nat) (o : Pos) : Pos := (origF m o.reverse).reverse

theorem origF_base : ∀ (m : Nat) (r : List Bool), origF m (base m ++ r) = base m ++ origF 0 r
  | 0, _ => rfl
  | m + 1, r => by
    show origF (m + 1) (false :: (base m ++ r)) = false :: (base m ++ origF 0 r)
    rw [origF, origF_base m r]

theorem origF_rest : ∀ (j k : Nat) (r : List Bool), origF (j + (k + 1)) (base j ++ true :: r) = base j ++ true :: r
  | 0, k, r => by rw [Nat.zero_add]; rfl
  | j + 1, k, r => by
    rw [Nat.succ_add]
    show origF (j + (k + 1) + 1) (false :: (base j ++ true :: r)) = false :: (base j ++ true :: r)
    rw [origF, origF_rest j k r]

theorem rev_base (m : Nat) : (base m).reverse = base m := List.reverse_replicate ..

/-! ## One head step `S a b c r → a c (b c) r`: the relation between the two token runs -/

/-- The facts about the two terms that the simulation uses: the redex at depth `m` of the spine. -/
structure Rx (m : Nat) (t t1 a b c : Term) : Prop where
  hb : node t (base m) = some (S ⬝ a ⬝ b ⬝ c)
  hb1 : node t1 (base m) = some (a ⬝ c ⬝ (b ⬝ c))
  sp : ∀ j, j < m → ∃ f x, node t (base j) = some (f ⬝ x)
  sp1 : ∀ j, j < m → ∃ f x, node t1 (base j) = some (f ⬝ x)
  rest : ∀ j, j < m → ∀ q : Pos, node t1 (q ++ true :: base j) = node t (q ++ true :: base j)

theorem rx_on (a b c : Term) (r : List Term) :
    Rx r.length (on S (a :: b :: c :: r)) (on a (c :: (b ⬝ c) :: r)) a b c where
  hb := node_on_base r (S ⬝ a ⬝ b ⬝ c)
  hb1 := node_on_base r (a ⬝ c ⬝ (b ⬝ c))
  sp := node_on_spine r (S ⬝ a ⬝ b ⬝ c)
  sp1 := node_on_spine r (a ⬝ c ⬝ (b ⬝ c))
  rest := fun j hj q => node_on_rest r (a ⬝ c ⬝ (b ⬝ c)) (S ⬝ a ⬝ b ⬝ c) j hj q

/-- Number of argument edges above a node. -/
def boxes : Pos → Nat
  | [] => 0
  | true :: m => boxes m + 1
  | false :: m => boxes m

/-- The contracted S leaf, in the term before the step. -/
abbrev sO (m : Nat) : Pos := false :: false :: false :: base m
/-- Renaming of an address / a tape / a log of the reduct: every leaf label goes to its origin. -/
abbrev fA (m : Nat) : Ad → Ad := mapA (orig m)
abbrev fT (m : Nat) (T : List Sym) : List Sym := T.map (mapS (orig m))
abbrev fL (m : Nat) (L : List Ad) : List Ad := L.map (mapA (orig m))

/-- The copied regions: root in the reduct, root in the term before the step, and the outer part of the log in each
(the box slots of the body of S). -/
inductive Reg (m : Nat) : Pos → Pos → List Ad → List Ad → Prop
  | a : Reg m (false :: false :: base m) (true :: false :: false :: base m) [] [.X (sO m)]
  | c1 (l : Ad) : Reg m (true :: false :: base m) (true :: base m) [l] [.Z1 (sO m) (fA m l)]
  | b (l : Ad) : Reg m (false :: true :: base m) (true :: false :: base m) [l] [.Y (sO m) (fA m l)]
  | c2 (l l' : Ad) : Reg m (true :: true :: base m) (true :: base m) [l', l] [.Z2 (sO m) (fA m l) (fA m l')]
  | rest (j : Nat) (h : j < m) (x : Ad) : Reg m (true :: base j) (true :: base j) [x] [fA m x]

/-- `R m s' s`: the state `s'` of the token on the reduct corresponds to the state `s` of the token on the term before the step. -/
inductive R (m : Nat) : St → St → Prop
  | reg {σ' σ : Pos} {Λ' Λ : List Ad} (h : Reg m σ' σ Λ' Λ) (q : Pos) (d : Bool) (T : List Sym) (L : List Ad)
      (hL : L.length = boxes q) : R m ⟨q ++ σ', d, T, L ++ Λ'⟩ ⟨q ++ σ, d, fT m T, fL m L ++ Λ⟩
  | spine (j : Nat) (h : j ≤ m) (d : Bool) (T : List Sym) : R m ⟨base j, d, T, []⟩ ⟨base j, d, fT m T, []⟩
  | n1dp (T : List Sym) : R m ⟨false :: base m, true, .p :: T, []⟩ ⟨false :: base m, true, .p :: fT m T, []⟩
  | n1dl (x : Ad) (T : List Sym) : R m ⟨false :: base m, true, .l x :: T, []⟩
      ⟨sO m, true, .p :: .l (.Y (sO m) (fA m x)) :: .p :: fT m T, []⟩
  | n1u (T : List Sym) : R m ⟨false :: base m, false, T, []⟩
      ⟨sO m, true, .l (.X (sO m)) :: .p :: fT m T, []⟩
  | n2d (x : Ad) (T : List Sym) : R m ⟨true :: base m, true, T, [x]⟩
      ⟨sO m, false, .p :: .l (.Y (sO m) (fA m x)) :: .p :: fT m T, []⟩
  | n2u (x : Ad) (T : List Sym) : R m ⟨true :: base m, false, T, [x]⟩
      ⟨false :: false :: base m, true, .l (.Y (sO m) (fA m x)) :: .p :: fT m T, []⟩

theorem orig_reg {m : Nat} {σ' σ : Pos} {Λ' Λ : List Ad} (h : Reg m σ' σ Λ' Λ) (q : Pos) :
    orig m (q ++ σ') = q ++ σ := by
  cases h with
  | a =>
    have e : (q ++ false :: false :: base m).reverse = base m ++ false :: false :: q.reverse := by
      simp
    rw [orig, e, origF_base]; simp [origF]
  | c1 l =>
    have e : (q ++ true :: false :: base m).reverse = base m ++ false :: true :: q.reverse := by
      simp
    rw [orig, e, origF_base]; simp [origF]
  | b l =>
    have e : (q ++ false :: true :: base m).reverse = base m ++ true :: false :: q.reverse := by
      simp
    rw [orig, e, origF_base]; simp [origF]
  | c2 l l' =>
    have e : (q ++ true :: true :: base m).reverse = base m ++ true :: true :: q.reverse := by
      simp
    rw [orig, e, origF_base]; simp [origF]
  | rest j hj x =>
    obtain ⟨k, rfl⟩ : ∃ k, m = j + (k + 1) := ⟨m - j - 1, by omega⟩
    have e : (q ++ true :: base j).reverse = base j ++ true :: q.reverse := by
      simp
    rw [orig, e, origF_rest]; simp

section
variable {m : Nat} {t t1 a b c : Term} (rx : Rx m t t1 a b c)
include rx

theorem rx_n2 : node t (false :: base m) = some (S ⬝ a ⬝ b) := by
  show (node t (base m)).bind (child false) = _; rw [rx.hb]; rfl
theorem rx_n1 : node t (false :: false :: base m) = some (S ⬝ a) := by
  show (node t (false :: base m)).bind (child false) = _; rw [rx_n2 rx]; rfl
theorem rx_nS : node t (false :: false :: false :: base m) = some S := by
  show (node t (false :: false :: base m)).bind (child false) = _; rw [rx_n1 rx]; rfl
theorem rx_k1 : node t1 (false :: base m) = some (a ⬝ c) := by
  show (node t1 (base m)).bind (child false) = _; rw [rx.hb1]; rfl
theorem rx_k2 : node t1 (true :: base m) = some (b ⬝ c) := by
  show (node t1 (base m)).bind (child true) = _; rw [rx.hb1]; rfl

theorem reg_node {σ' σ : Pos} {Λ' Λ : List Ad} (h : Reg m σ' σ Λ' Λ) : node t1 σ' = node t σ := by
  cases h with
  | a =>
    show ((node t1 (base m)).bind _).bind _ = (((node t (base m)).bind _).bind _).bind _
    rw [rx.hb, rx.hb1]; rfl
  | c1 l =>
    show ((node t1 (base m)).bind _).bind _ = (node t (base m)).bind _
    rw [rx.hb, rx.hb1]; rfl
  | b l =>
    show ((node t1 (base m)).bind _).bind _ = ((node t (base m)).bind _).bind _
    rw [rx.hb, rx.hb1]; rfl
  | c2 l l' =>
    show ((node t1 (base m)).bind _).bind _ = (node t (base m)).bind _
    rw [rx.hb, rx.hb1]; rfl
  | rest j h x => exact rx.rest j h []

/-- **The step lemma.**  One transition on the reduct is matched by at least one transition on the redex term. -/
theorem sim1 {s' s s'' : St} (hR : R m s' s) (hs : step t1 s' = some s'') :
    ∃ k s2, stepN t (k + 1) s = some s2 ∧ R m s'' s2 := by
  have nS := rx_nS rx
  have n1 := rx_n1 rx
  have n2 := rx_n2 rx
  have k1 := rx_k1 rx
  have k2 := rx_k2 rx
  cases hR with
  | @reg σ' σ Λ' Λ h q d T L hL =>
    cases d with
    | true =>
      have hn : node t1 (q ++ σ') = node t (q ++ σ) := by rw [node_append, node_append, reg_node rx h]
      cases hw : node t (q ++ σ) with
      | none => rw [step_none (hn.trans hw)] at hs; cases hs
      | some w =>
        cases w with
        | S =>
          cases hT : sLeaf (q ++ σ') T with
          | none => rw [step_Sn (hn.trans hw) hT] at hs; cases hs
          | some T' =>
            rw [step_S (hn.trans hw) hT] at hs; cases hs
            have hT2 : sLeaf (q ++ σ) (fT m T) = some (fT m T') := by
              rw [← orig_reg h q]; exact sLeaf_map (orig m) hT
            exact ⟨0, _, stepN_cons (step_S hw hT2 _) rfl, .reg h q false T' L hL⟩
        | K => rw [step_K (hn.trans hw)] at hs; cases hs
        | I => rw [step_I (hn.trans hw)] at hs; cases hs
        | app f x =>
          rw [step_D (hn.trans hw)] at hs; cases hs
          exact ⟨0, _, stepN_cons (step_D hw _ _) rfl, .reg h (false :: q) true (.p :: T) L hL⟩
    | false =>
      cases q with
      | cons e q =>
        cases e with
        | false =>
          cases T with
          | nil => exact (none_ne hs).elim
          | cons y T =>
            cases y with
            | p =>
              cases Option.some.inj hs
              exact ⟨0, _, stepN_cons (up_p _ _ _ _) rfl, .reg h q false T L hL⟩
            | l x =>
              cases Option.some.inj hs
              exact ⟨0, _, stepN_cons (up_in _ _ _ _ _) rfl, .reg h (true :: q) true T (x :: L) (congrArg (· + 1) hL)⟩
        | true =>
          cases L with
          | nil => exact absurd hL (Nat.succ_ne_zero _).symm
          | cons x L =>
            cases Option.some.inj hs
            exact ⟨0, _, stepN_cons (up_out _ _ _ _ _) rfl, .reg h (false :: q) true (.l x :: T) L (Nat.succ.inj hL)⟩
      | nil =>
        cases L with
        | cons x L => exact absurd hL (Nat.succ_ne_zero _)
        | nil =>
          cases h with
          | a =>
            cases T with
            | nil => exact (none_ne hs).elim
            | cons y T =>
              cases y with
              | p =>
                cases Option.some.inj hs
                exact ⟨0, _, stepN_cons (up_out _ _ _ _ _) rfl, .n1u T⟩
              | l x =>
                cases Option.some.inj hs
                exact ⟨4, _, stepN_cons (up_out _ _ _ _ _) (stepN_cons (step_S nS (sl2 _ _ _) _) (stepN_cons (up_p _ _ _ _)
                  (stepN_cons (up_p _ _ _ _) (stepN_cons (up_in _ _ _ _ _) rfl)))), .reg (.c1 x) [] true T [] rfl⟩
          | c1 l =>
            cases Option.some.inj hs
            exact ⟨4, _, stepN_cons (up_out _ _ _ _ _) (stepN_cons (step_D n2 _ _) (stepN_cons (step_D n1 _ _)
              (stepN_cons (step_S nS (sl7 _ _ _) _) (stepN_cons (up_in _ _ _ _ _) rfl)))), .reg .a [] true (.l l :: T) [] rfl⟩
          | b l =>
            cases T with
            | nil => exact (none_ne hs).elim
            | cons y T =>
              cases y with
              | p =>
                cases Option.some.inj hs
                exact ⟨0, _, stepN_cons (up_out _ _ _ _ _) rfl, .n2u l T⟩
              | l x =>
                cases Option.some.inj hs
                exact ⟨5, _, stepN_cons (up_out _ _ _ _ _) (stepN_cons (step_D n1 _ _) (stepN_cons (step_S nS (sl5 _ _ _ _) _)
                  (stepN_cons (up_p _ _ _ _) (stepN_cons (up_p _ _ _ _) (stepN_cons (up_in _ _ _ _ _) rfl))))),
                  .reg (.c2 l x) [] true T [] rfl⟩
          | c2 l l' =>
            cases Option.some.inj hs
            exact ⟨5, _, stepN_cons (up_out _ _ _ _ _) (stepN_cons (step_D n2 _ _) (stepN_cons (step_D n1 _ _)
              (stepN_cons (step_S nS (sl8 _ _ _ _) _) (stepN_cons (up_p _ _ _ _) (stepN_cons (up_in _ _ _ _ _) rfl))))),
              .reg (.b l) [] true (.l l' :: T) [] rfl⟩
          | rest j hj x =>
            cases Option.some.inj hs
            exact ⟨0, _, stepN_cons (up_out _ _ _ _ _) rfl, .spine (j + 1) hj true (.l x :: T)⟩
  | spine j hj d T =>
    cases d with
    | true =>
      rcases Nat.lt_or_ge j m with h | h
      · obtain ⟨f, x, e⟩ := rx.sp j h
        obtain ⟨f', x', e'⟩ := rx.sp1 j h
        rw [step_D e'] at hs; cases hs
        exact ⟨0, _, stepN_cons (step_D e _ _) rfl, .spine (j + 1) h true (.p :: T)⟩
      · have e : j = m := Nat.le_antisymm hj h
        subst e
        rw [step_D rx.hb1] at hs; cases hs
        exact ⟨0, _, stepN_cons (step_D rx.hb _ _) rfl, .n1dp T⟩
    | false =>
      cases j with
      | zero => exact (none_ne hs).elim
      | succ j =>
        cases T with
        | nil => exact (none_ne hs).elim
        | cons y T =>
          cases y with
          | p =>
            cases Option.some.inj hs
            exact ⟨0, _, stepN_cons (up_p _ _ _ _) rfl, .spine j (Nat.le_of_succ_le hj) false T⟩
          | l x =>
            cases Option.some.inj hs
            exact ⟨0, _, stepN_cons (up_in _ _ _ _ _) rfl, .reg (.rest j hj x) [] true T [] rfl⟩
  | n1dp T =>
    rw [step_D k1] at hs; cases hs
    exact ⟨3, _, stepN_cons (step_D n2 _ _) (stepN_cons (step_D n1 _ _) (stepN_cons (step_S nS (sl1 _ _) _)
      (stepN_cons (up_in _ _ _ _ _) rfl))), .reg .a [] true (.p :: .p :: T) [] rfl⟩
  | n1dl x T =>
    rw [step_D k1] at hs; cases hs
    exact ⟨1, _, stepN_cons (step_S nS (sl6 _ _ _) _) (stepN_cons (up_in _ _ _ _ _) rfl),
      .reg .a [] true (.p :: .l x :: T) [] rfl⟩
  | n1u T =>
    cases T with
    | nil => exact (none_ne hs).elim
    | cons y T =>
      cases y with
      | p =>
        cases Option.some.inj hs
        exact ⟨3, _, stepN_cons (step_S nS (sl4 _ _) _) (stepN_cons (up_p _ _ _ _) (stepN_cons (up_p _ _ _ _)
          (stepN_cons (up_p _ _ _ _) rfl))), .spine m (Nat.le_refl m) false T⟩
      | l x =>
        cases Option.some.inj hs
        exact ⟨0, _, stepN_cons (step_S nS (sl3 _ _ _) _) rfl, .n2d x T⟩
  | n2d x T =>
    rw [step_D k2] at hs; cases hs
    exact ⟨1, _, stepN_cons (up_p _ _ _ _) (stepN_cons (up_in _ _ _ _ _) rfl), .reg (.b x) [] true (.p :: T) [] rfl⟩
  | n2u x T =>
    cases Option.some.inj hs
    exact ⟨0, _, stepN_cons (step_D n1 _ _) rfl, .n1dl x T⟩

/-- Iterated: a run on the reduct is matched by a run on the redex term, at least as long. -/
theorem simN : ∀ (n : Nat) {s' s s'' : St}, R m s' s → stepN t1 n s' = some s'' →
    ∃ K s2, n ≤ K ∧ stepN t K s = some s2 ∧ R m s'' s2
  | 0, _, s, _, hR, h => by cases h; exact ⟨0, s, Nat.le_refl 0, rfl, hR⟩
  | n + 1, s', s, s'', hR, h => by
    cases hx : step t1 s' with
    | none => rw [show stepN t1 (n + 1) s' = (step t1 s').bind (stepN t1 n) from rfl, hx] at h; cases h
    | some x =>
      rw [show stepN t1 (n + 1) s' = (step t1 s').bind (stepN t1 n) from rfl, hx] at h
      obtain ⟨k, s2, e2, hR2⟩ := sim1 rx hR hx
      obtain ⟨K, s3, hK, e3, hR3⟩ := simN n hR2 h
      refine ⟨k + 1 + K, s3, by omega, ?_, hR3⟩
      rw [stepN_add, e2]; exact e3
end
def Leaf (x : Term) : Prop := x = S ∨ x = K ∨ x = I

/-- A state at a leaf, going down, on the reduct corresponds to the same state at the origin of the leaf. -/
theorem R_leaf {m : Nat} {t t1 a b c : Term} (rx : Rx m t t1 a b c) {s1 s : St} (hR : R m s1 s)
    (hd : s1.down = true) {x : Term} (hx : node t1 s1.pos = some x) (hl : Leaf x) {k : Nat}
    (hT : s1.tape = List.replicate k .p) :
    s.pos = orig m s1.pos ∧ s.down = true ∧ s.tape = List.replicate k .p ∧ node t (orig m s1.pos) = some x := by
  have napp : ∀ {f y : Term}, x ≠ f ⬝ y := by
    intro f y e; rcases hl with h | h | h <;> rw [h] at e <;> cases e
  cases hR with
  | @reg σ' σ Λ' Λ h q d T L hL =>
    cases hd; cases hT
    have hn : node t1 (q ++ σ') = node t (q ++ σ) := by rw [node_append, node_append, reg_node rx h]
    refine ⟨(orig_reg h q).symm, rfl, map_rep _ k, ?_⟩
    show node t (orig m (q ++ σ')) = some x
    rw [orig_reg h q, ← hn]; exact hx
  | spine j hj d T =>
    rcases Nat.lt_or_ge j m with h | h
    · obtain ⟨f', x', e'⟩ := rx.sp1 j h
      exact absurd (Option.some.inj (hx.symm.trans e')) napp
    · have e : j = m := Nat.le_antisymm hj h
      subst e
      exact absurd (Option.some.inj (hx.symm.trans rx.hb1)) napp
  | n1dp T => exact absurd (Option.some.inj (hx.symm.trans (rx_k1 rx))) napp
  | n1dl y T => exact absurd (Option.some.inj (hx.symm.trans (rx_k1 rx))) napp
  | n1u T => cases hd
  | n2d y T => exact absurd (Option.some.inj (hx.symm.trans (rx_k2 rx))) napp
  | n2u y T => cases hd

/-! ## Head runs with the origin of the head -/

/-- `HdO n t u o`: `n` head S-steps from `t` to `u`, and `o` is the node of `t` from which the head leaf of `u` descends. -/
inductive HdO : Nat → Term → Term → Pos → Prop
  | refl (t : Term) : HdO 0 t t (base (args t).length)
  | step {n : Nat} {t t1 u : Term} {o : Pos} : step? t = some t1 → hdS t = true → HdO n t1 u o →
      HdO (n + 1) t u (orig ((args t).length - 3) o)

theorem HdO.hd {n : Nat} {t u : Term} {o : Pos} (h : HdO n t u o) : Hd n t u := by
  induction h with
  | refl t => exact .refl t
  | step h1 h2 _ ih => exact .step h1 h2 ih

theorem HdO.of_hd {n : Nat} {t u : Term} (h : Hd n t u) : ∃ o, HdO n t u o := by
  induction h with
  | refl t => exact ⟨_, .refl t⟩
  | step h1 h2 _ ih => obtain ⟨o, ih⟩ := ih; exact ⟨_, .step h1 h2 ih⟩

theorem args_leaf {x : Term} (hl : Leaf x) (l : List Term) : args (on x l) = l := by
  rw [GrowthWall.args_on]
  rcases hl with h | h | h <;> rw [h] <;> rfl

theorem hd_leaf : ∀ t : Term, Leaf (hd t)
  | S => .inl rfl
  | K => .inr (.inl rfl)
  | I => .inr (.inr rfl)
  | app f _ => hd_leaf f

theorem sLeaf_short (o : Pos) : ∀ k : Nat, k < 3 → sLeaf o (List.replicate k .p) = none
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | k + 3, h => absurd h (by omega)

theorem leaf_final {t : Term} {o : Pos} {x : Term} (hx : node t o = some x) (hl : Leaf x) {k : Nat}
    (hk : x = S → k < 3) (L : List Ad) : step t ⟨o, true, List.replicate k .p, L⟩ = none := by
  rcases hl with h | h | h
  · subst h; exact step_Sn hx (sLeaf_short o k (hk rfl)) L
  · subst h; exact step_K hx _ L
  · subst h; exact step_I hx _ L

/-- The token goes straight down the spine of `on x l` to the head. -/
theorem desc_on (x : Term) (l : List Term) :
    stepN (on x l) l.length init = some ⟨base l.length, true, List.replicate l.length .p, []⟩ :=
  desc l.length (node_on_spine l x)

/-! ## Soundness: the token passes the origin of every head of the head run -/

theorem sound {n : Nat} {t u : Term} {o : Pos} (h : HdO n t u o) : ∀ (x : Term) (l : List Term), u = on x l → Leaf x →
    ∃ N L, stepN t N init = some ⟨o, true, List.replicate l.length .p, L⟩ ∧ node t o = some x := by
  induction h with
  | refl t =>
    intro x l e hl
    subst e
    rw [args_leaf hl]
    exact ⟨l.length, [], desc_on x l, node_on_base l x⟩
  | @step n t t1 u o h1 h2 _ ih =>
    intro x l e hl
    obtain ⟨N1, L1, e1, hx⟩ := ih x l e hl
    obtain ⟨a, b, c, r, rfl, rfl, -, -⟩ := Adjacency.step_entries h2 h1
    have rx := rx_on a b c r
    obtain ⟨K, s2, -, e2, hR⟩ := simN rx N1 (show R r.length init init from .spine 0 (Nat.zero_le _) true []) e1
    obtain ⟨hp, hd, hT, hn⟩ := R_leaf rx hR rfl hx hl rfl
    obtain ⟨p2, d2, T2, L2⟩ := s2
    cases hp; cases hd; cases hT
    have em : (args (on S (a :: b :: c :: r))).length - 3 = r.length := by
      rw [Adjacency.args_onS]; exact Nat.add_sub_cancel (n := r.length) (m := 3)
    rw [em]
    exact ⟨K, L2, e2, hn⟩

/-! ## Completeness: a token run that halts, halts at the origin of the head of the head normal form -/

theorem complete_aux : ∀ (B N : Nat), N < B → ∀ (t : Term) (s : St), stepN t N init = some s → step t s = none →
    ∃ n x l o, HdO n t (on x l) o ∧ Leaf x ∧ (x = S → l.length < 3) ∧
      s.pos = o ∧ s.down = true ∧ s.tape = List.replicate l.length .p ∧ node t o = some x
  | 0, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | B + 1, N, hN, t, s, hs, hf => by
    have ht : on (hd t) (args t) = t := GrowthWall.on_hd_args t
    have hl := hd_leaf t
    generalize hd t = x at ht hl
    generalize args t = l at ht
    subst ht
    -- the head is inert, or an S short of arguments: the token goes down and stops
    have stop : (x = S → l.length < 3) → ∃ n x' l' o, HdO n (on x l) (on x' l') o ∧ Leaf x' ∧ (x' = S → l'.length < 3) ∧
        s.pos = o ∧ s.down = true ∧ s.tape = List.replicate l'.length .p ∧ node (on x l) o = some x' := by
      intro hk
      have e := halt_det hs hf (desc_on x l) (leaf_final (node_on_base l x) hl hk [])
      subst e
      refine ⟨0, x, l, _, .refl _, hl, hk, ?_, rfl, rfl, ?_⟩
      · rw [args_leaf hl]
      · rw [args_leaf hl]; exact node_on_base l x
    rcases hl with h | h | h
    · subst h
      match l, hs, hf, stop with
      | [], _, _, stop => exact stop (fun _ => by decide)
      | [_], _, _, stop => exact stop (fun _ => (by decide : 1 < 3))
      | [_, _], _, _, stop => exact stop (fun _ => (by decide : 2 < 3))
      | a :: b :: c :: r, hs, hf, _ =>
        have rx := rx_on a b c r
        have h1 : step? (on S (a :: b :: c :: r)) = some (on a (c :: (b ⬝ c) :: r)) := Adjacency.step_of a b c r
        have h2 : hdS (on S (a :: b :: c :: r)) = true := ParityReader.hdS_foldl _ rfl
        -- the first `m + 2` transitions on the reduct, the first `m + 5` on the redex term
        have pre1 : stepN (on a (c :: (b ⬝ c) :: r)) (r.length + 2) init
            = some ⟨false :: false :: base r.length, true, List.replicate (r.length + 2) .p, []⟩ := by
          refine desc (r.length + 2) (fun j hj => ?_)
          rcases Nat.lt_or_ge j r.length with h | h
          · exact rx.sp1 j h
          · rcases Nat.lt_or_ge j (r.length + 1) with h' | h'
            · have e : j = r.length := Nat.le_antisymm (Nat.le_of_lt_succ h') h
              subst e; exact ⟨_, _, rx.hb1⟩
            · have e : j = r.length + 1 := Nat.le_antisymm (Nat.le_of_lt_succ hj) h'
              subst e; exact ⟨_, _, rx_k1 rx⟩
        have pre : stepN (on S (a :: b :: c :: r)) (r.length + 3 + 2) init
            = some ⟨true :: false :: false :: base r.length, true, List.replicate (r.length + 2) .p, [.X (sO r.length)]⟩ := by
          have d : stepN (on S (a :: b :: c :: r)) (r.length + 3) init
              = some ⟨base (r.length + 3), true, List.replicate (r.length + 3) .p, []⟩ := desc_on S (a :: b :: c :: r)
          rw [stepN_add, d]
          exact stepN_cons (step_S (rx_nS rx) (sl1 _ _) _) (stepN_cons (up_in _ _ _ _ _) rfl)
        have hRA : R r.length ⟨false :: false :: base r.length, true, List.replicate (r.length + 2) .p, []⟩
            ⟨true :: false :: false :: base r.length, true, List.replicate (r.length + 2) .p, [.X (sO r.length)]⟩ :=
          by
            have h := R.reg (m := r.length) .a [] true (List.replicate (r.length + 2) .p) [] rfl
            rw [fT, map_rep] at h; exact h
        rcases run_or_halt (on a (c :: (b ⬝ c) :: r)) (N + 1) init with ⟨y, hy⟩ | ⟨N1, s1, hN1, hs1, hf1⟩
        · -- the run on the reduct is longer than the halting run: contradicts `halt_max`
          obtain ⟨K, s2, hK, e2, -⟩ := simN rx (N + 1) (show R r.length init init from .spine 0 (Nat.zero_le _) true []) hy
          exact absurd (halt_max hs hf e2) (by omega)
        · have hge : r.length + 2 ≤ N1 := halt_max hs1 hf1 pre1
          obtain ⟨n', rfl⟩ : ∃ n', N1 = r.length + 2 + n' := ⟨N1 - (r.length + 2), by omega⟩
          rw [stepN_add, pre1] at hs1
          obtain ⟨K, s2, hK, e2, hR⟩ := simN rx n' hRA hs1
          have e3 : stepN (on S (a :: b :: c :: r)) (r.length + 3 + 2 + K) init = some s2 := by
            rw [stepN_add, pre]; exact e2
          have hle := halt_max hs hf e3
          have hs1' : stepN (on a (c :: (b ⬝ c) :: r)) (r.length + 2 + n') init = some s1 := by
            rw [stepN_add, pre1]; exact hs1
          obtain ⟨n, x, l', o, hO, hl, hk, hp, hd, hT, hx⟩ :=
            complete_aux B (r.length + 2 + n') (by omega) _ s1 hs1' hf1
          obtain ⟨p1, d1, T1, L1⟩ := s1
          cases hp; cases hd; cases hT
          obtain ⟨hp2, hd2, hT2, hn2⟩ := R_leaf rx hR rfl hx hl rfl
          obtain ⟨p2, d2, T2, L2⟩ := s2
          cases hp2; cases hd2; cases hT2
          have e := halt_det hs hf e3 (leaf_final hn2 hl hk L2)
          subst e
          have em : (args (on S (a :: b :: c :: r))).length - 3 = r.length := by
            rw [Adjacency.args_onS]; exact Nat.add_sub_cancel (n := r.length) (m := 3)
          refine ⟨n + 1, x, l', _, .step h1 h2 hO, hl, hk, ?_, rfl, rfl, ?_⟩
          · rw [em]; rfl
          · rw [em]; exact hn2
    · subst h; exact stop (fun e => by cases e)
    · subst h; exact stop (fun e => by cases e)

theorem complete {t : Term} {N : Nat} {s : St} (hs : stepN t N init = some s) (hf : step t s = none) :
    ∃ n x l o, HdO n t (on x l) o ∧ Leaf x ∧ (x = S → l.length < 3) ∧
      s.pos = o ∧ s.down = true ∧ s.tape = List.replicate l.length .p ∧ node t o = some x :=
  complete_aux (N + 1) N (Nat.lt_succ_self N) t s hs hf
/-! ## The simulation theorem -/

/-- **HALTING, with the leaf.**  `x` a leaf (`S`, `K` or `I`), and `k < 3` if `x = S`.  The head run of `t` ends at
`x` on `k` arguments, the head occurrence descending from the node `o` of `t`, IF AND ONLY IF the token started at the
root reaches the state "down at `o`, tape `p^k`", and `o` holds `x`.  (That state is final.) -/
theorem simulation {t x : Term} (hl : Leaf x) {k : Nat} (hk : x = S → k < 3) (o : Pos) :
    (∃ n l, HdO n t (on x l) o ∧ l.length = k) ↔
    ∃ N L, stepN t N init = some ⟨o, true, List.replicate k .p, L⟩ ∧ node t o = some x := by
  constructor
  · rintro ⟨n, l, h, rfl⟩
    exact sound h x l rfl hl
  · rintro ⟨N, L, hs, hx⟩
    obtain ⟨n, x', l, o', hO, -, -, hp, -, hT, hx'⟩ := complete hs (leaf_final hx hl hk L)
    cases hp
    cases Option.some.inj (hx.symm.trans hx')
    refine ⟨n, l, hO, ?_⟩
    have := congrArg List.length hT
    rw [List.length_replicate, List.length_replicate] at this
    exact this.symm

/-- **ARRIVAL** (the statement without origins): `a` inert. -/
theorem arrival {t a : Term} (ha : a = K ∨ a = I) (k : Nat) :
    (∃ n l, Hd n t (on a l) ∧ l.length = k) ↔
    ∃ N o L, stepN t N init = some ⟨o, true, List.replicate k .p, L⟩ ∧ node t o = some a := by
  have hl : Leaf a := .inr ha
  have hk : a = S → k < 3 := by rintro rfl; rcases ha with h | h <;> cases h
  constructor
  · rintro ⟨n, l, h, e⟩
    obtain ⟨o, hO⟩ := HdO.of_hd h
    obtain ⟨N, L, h1, h2⟩ := (simulation hl hk o).1 ⟨n, l, hO, e⟩
    exact ⟨N, o, L, h1, h2⟩
  · rintro ⟨N, o, L, h1, h2⟩
    obtain ⟨n, l, hO, e⟩ := (simulation hl hk o).2 ⟨N, L, h1, h2⟩
    exact ⟨n, l, hO.hd, e⟩

/-- **STUCK AT S**: the head run ends at `S` on `k < 3` arguments iff the token reaches an S leaf, going down, with tape `p^k`. -/
theorem stuck {t : Term} {k : Nat} (hk : k < 3) :
    (∃ n l, Hd n t (on S l) ∧ l.length = k) ↔
    ∃ N o L, stepN t N init = some ⟨o, true, List.replicate k .p, L⟩ ∧ node t o = some S := by
  constructor
  · rintro ⟨n, l, h, e⟩
    obtain ⟨o, hO⟩ := HdO.of_hd h
    obtain ⟨N, L, h1, h2⟩ := (simulation (.inl rfl) (fun _ => hk) o).1 ⟨n, l, hO, e⟩
    exact ⟨N, o, L, h1, h2⟩
  · rintro ⟨N, o, L, h1, h2⟩
    obtain ⟨n, l, hO, e⟩ := (simulation (.inl rfl) (fun _ => hk) o).2 ⟨N, L, h1, h2⟩
    exact ⟨n, l, hO.hd, e⟩

/-- **NO OTHER HALT.**  A final state reached from the start is "down at a leaf, tape `p^k`", the leaf inert or an `S`
with `k < 3`.  In particular the token never stops going up, and never at an `S` leaf with an address on the tape. -/
theorem halt_shape {t : Term} {N : Nat} {s : St} (hs : stepN t N init = some s) (hf : step t s = none) :
    ∃ x k L, s = ⟨s.pos, true, List.replicate k .p, L⟩ ∧ node t s.pos = some x ∧ Leaf x ∧ (x = S → k < 3) := by
  obtain ⟨n, x, l, o, -, hl, hk, hp, hd, hT, hx⟩ := complete hs hf
  obtain ⟨p1, d1, T1, L1⟩ := s
  cases hp; cases hd; cases hT
  exact ⟨x, l.length, L1, rfl, hx, hl, hk⟩

/-- No head step from a term whose head is inert, or an `S` short of arguments. -/
theorem hd_stop {n : Nat} {t v : Term} (h : Hd n t v) (hv : hdS v = false ∨ step? v = none) :
    ∀ {m : Nat} {w : Term}, Hd m t w → m ≤ n := by
  induction h with
  | refl t =>
    intro m w h'
    cases h' with
    | refl => exact Nat.le_refl 0
    | step h3 h4 _ =>
      rcases hv with hv | hv
      · rw [hv] at h4; cases h4
      · rw [hv] at h3; cases h3
  | step h1 h2 _ ih =>
    intro m w h'
    cases h' with
    | refl => exact Nat.zero_le _
    | step h3 _ h5 => rw [h1] at h3; cases h3; exact Nat.succ_le_succ (ih hv h5)

theorem leaf_stop {x : Term} (hl : Leaf x) {l : List Term} (hk : x = S → l.length < 3) :
    hdS (on x l) = false ∨ step? (on x l) = none := by
  rcases hl with h | h | h
  · subst h
    right
    match l, hk rfl with
    | [], _ => rfl
    | [_], _ => rfl
    | [_, _], _ => rfl
    | _ :: _ :: _ :: r, h => exact absurd h (by simp)
  · subst h; left; rw [ForLoop.hdS_on]; rfl
  · subst h; left; rw [ForLoop.hdS_on]; rfl

/-- **DIVERGENCE**: the head run has S-steps for ever iff the token run never stops. -/
theorem divergence (t : Term) : (∀ n, ∃ u, Hd n t u) ↔ ∀ N, ∃ s, stepN t N init = some s := by
  constructor
  · intro h N
    rcases run_or_halt t N init with hx | ⟨N1, s, -, hs, hf⟩
    · exact hx
    · obtain ⟨n, x, l, o, hO, hl, hk, -⟩ := complete hs hf
      obtain ⟨u, hu⟩ := h (n + 1)
      exact absurd (hd_stop hO.hd (leaf_stop hl hk) hu) (Nat.not_succ_le_self n)
  · intro h n
    induction n generalizing t with
    | zero => exact ⟨t, .refl t⟩
    | succ n ih =>
      have ht : on (hd t) (args t) = t := GrowthWall.on_hd_args t
      have hl := hd_leaf t
      generalize hd t = x at ht hl
      generalize args t = l at ht
      subst ht
      have stop : (x = S → l.length < 3) → ∃ u, Hd (n + 1) (on x l) u := by
        intro hk
        obtain ⟨s, hs⟩ := h (l.length + 1)
        exact absurd (halt_max (desc_on x l) (leaf_final (node_on_base l x) hl hk []) hs) (Nat.not_succ_le_self _)
      rcases hl with e | e | e
      · subst e
        match l, h, stop with
        | [], _, stop => exact stop (fun _ => by decide)
        | [_], _, stop => exact stop (fun _ => (by decide : 1 < 3))
        | [_, _], _, stop => exact stop (fun _ => (by decide : 2 < 3))
        | a :: b :: c :: r, h, _ =>
          have rx := rx_on a b c r
          have h1 : step? (on S (a :: b :: c :: r)) = some (on a (c :: (b ⬝ c) :: r)) := Adjacency.step_of a b c r
          have h2 : hdS (on S (a :: b :: c :: r)) = true := ParityReader.hdS_foldl _ rfl
          have h' : ∀ N, ∃ s, stepN (on a (c :: (b ⬝ c) :: r)) N init = some s := by
            intro N
            rcases run_or_halt (on a (c :: (b ⬝ c) :: r)) N init with hx | ⟨N1, s1, -, hs1, hf1⟩
            · exact hx
            · obtain ⟨n', x, l', o, -, hl, hk, hp, hd, hT, hx⟩ := complete hs1 hf1
              obtain ⟨K, s2, -, e2, hR⟩ :=
                simN rx N1 (show R r.length init init from .spine 0 (Nat.zero_le _) true []) hs1
              obtain ⟨p1, d1, T1, L1⟩ := s1
              cases hp; cases hd; cases hT
              obtain ⟨hp2, hd2, hT2, hn2⟩ := R_leaf rx hR rfl hx hl rfl
              obtain ⟨p2, d2, T2, L2⟩ := s2
              cases hp2; cases hd2; cases hT2
              obtain ⟨s3, hs3⟩ := h (K + 1)
              exact absurd (halt_max e2 (leaf_final hn2 hl hk L2) hs3) (Nat.not_succ_le_self _)
          obtain ⟨u, hu⟩ := ih _ h'
          exact ⟨u, .step h1 h2 hu⟩
      · subst e; exact stop (fun e => by cases e)
      · subst e; exact stop (fun e => by cases e)

/-! ## `orig` is an origin: every leaf of the reduct is a copy of the leaf at its origin -/

/-- The subterm at a path from the root (the usual root-first lookup). -/
def subAt : Term → List Bool → Option Term
  | t, [] => some t
  | t, b :: r => (child b t).bind (fun u => subAt u r)

theorem subAt_snoc : ∀ (r : List Bool) (t : Term) (b : Bool), subAt t (r ++ [b]) = (subAt t r).bind (child b)
  | [], t, b => by
    show (child b t).bind (fun u => some u) = child b t
    cases child b t <;> rfl
  | c :: r, t, b => by
    show (child c t).bind (fun u => subAt u (r ++ [b])) = ((child c t).bind (fun u => subAt u r)).bind (child b)
    cases child c t with
    | none => rfl
    | some u => exact subAt_snoc r u b

theorem node_eq_sub (t : Term) : ∀ o : Pos, node t o = subAt t o.reverse
  | [] => rfl
  | b :: m => by
    show (node t m).bind (child b) = _
    rw [List.reverse_cons, subAt_snoc, node_eq_sub t m]

/-- A head S-step with `m` arguments behind the redex. -/
inductive Red : Nat → Term → Term → Prop
  | here (a b c : Term) : Red 0 (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c))
  | app {m : Nat} {t t1 : Term} (x : Term) : Red m t t1 → Red (m + 1) (t ⬝ x) (t1 ⬝ x)

theorem red_on (a b c : Term) : ∀ (r : List Term) {m : Nat} {u u1 : Term}, Red m u u1 → Red (m + r.length) (on u r) (on u1 r)
  | [], _, _, _, h => h
  | x :: r, m, _, _, h => by
    have := red_on a b c r (.app x h)
    rw [Nat.succ_add] at this; exact this

theorem orig_sub {m : Nat} {t t1 : Term} (h : Red m t t1) : ∀ (p : List Bool) (x : Term), subAt t1 p = some x → Leaf x →
    subAt t (origF m p) = some x := by
  induction h with
  | here a b c =>
    intro p x hx hl
    have napp : ∀ {f y : Term}, some (f ⬝ y) = some x → False := by
      intro f y e; cases e; rcases hl with h | h | h <;> cases h
    match p, hx with
    | [], hx => exact (napp hx).elim
    | [false], hx => exact (napp hx).elim
    | [true], hx => exact (napp hx).elim
    | false :: false :: q, hx => exact hx
    | false :: true :: q, hx => exact hx
    | true :: false :: q, hx => exact hx
    | true :: true :: q, hx => exact hx
  | @app m t t1 y _ ih =>
    intro p x hx hl
    match p, hx with
    | [], hx => cases hx; rcases hl with h | h | h <;> cases h
    | false :: q, hx => exact ih q x hx hl
    | true :: q, hx => exact hx

/-- **ORIGIN.**  After a head S-step `t → t1`, every leaf occurrence of `t1` has the same leaf at its origin in `t`. -/
theorem orig_leaf {t t1 : Term} (h1 : step? t = some t1) (h2 : hdS t = true) {o : Pos} {x : Term}
    (hx : node t1 o = some x) (hl : Leaf x) : node t (orig ((args t).length - 3) o) = some x := by
  obtain ⟨a, b, c, r, rfl, rfl, -, -⟩ := Adjacency.step_entries h2 h1
  have em : (args (on S (a :: b :: c :: r))).length - 3 = r.length := by
    rw [Adjacency.args_onS]; exact Nat.add_sub_cancel (n := r.length) (m := 3)
  have hr : Red r.length (on S (a :: b :: c :: r)) (on a (c :: (b ⬝ c) :: r)) := by
    have := red_on a b c r (.here a b c)
    rw [Nat.zero_add] at this; exact this
  rw [em, node_eq_sub, orig, List.reverse_reverse]
  rw [node_eq_sub] at hx
  exact orig_sub hr _ x hx hl

/-! ## The label check never fails on a run from the start -/

theorem step_sub {t : Term} {s s' : St} (h : step t s = some s') : stepB t s = some s' := by
  obtain ⟨pos, d, T, L⟩ := s
  cases d with
  | false => exact h
  | true =>
    cases hw : node t pos with
    | none => rw [step_none hw] at h; cases h
    | some w =>
      cases w with
      | S =>
        cases hT : sLeaf pos T with
        | none => rw [step_Sn hw hT] at h; cases h
        | some T' => rw [step_S hw hT] at h; cases h; exact stepG_S hw (sLeaf_sub hT) L
      | K => rw [step_K hw] at h; cases h
      | I => rw [step_I hw] at h; cases h
      | app f x => rw [step_D hw] at h; cases h; exact stepG_D hw T L

theorem sLeafB_short (o : Pos) : ∀ k : Nat, k < 3 → sLeafB o (List.replicate k .p) = none
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | k + 3, h => absurd h (by omega)

/-- **NO MISMATCH.**  On every state reachable from the start, the label-blind machine `stepB` and the
label-checking machine take the same step (or both none).  So their runs from the start are the same (`blind_runs`). -/
theorem blind_agrees {t : Term} {N : Nat} {s : St} (hs : stepN t N init = some s) : stepB t s = step t s := by
  cases h : step t s with
  | some s' => exact step_sub h
  | none =>
    obtain ⟨x, k, L, e, hx, hl, hk⟩ := halt_shape hs h
    obtain ⟨pos, d, T, L0⟩ := s
    cases e
    rcases hl with r | r | r
    · subst r; exact stepG_Sn hx (sLeafB_short pos k (hk rfl)) L
    · subst r; exact stepG_K hx _ L
    · subst r; exact stepG_I hx _ L

/-! ## The runs of the two machines from the start are the same -/

/-- The run of the label-blind machine. -/
def stepNB (t : Term) : Nat → St → Option St
  | 0, s => some s
  | n + 1, s => (stepB t s).bind (stepNB t n)

theorem blind_runs_from {t : Term} : ∀ (n : Nat) {M : Nat} {s : St}, stepN t M init = some s →
    stepNB t n s = stepN t n s
  | 0, _, _, _ => rfl
  | n + 1, M, s, hs => by
    show (stepB t s).bind (stepNB t n) = (step t s).bind (stepN t n)
    rw [blind_agrees hs]
    cases h : step t s with
    | none => rfl
    | some s' =>
      have hs' : stepN t (M + 1) init = some s' := by
        rw [stepN_add, hs]
        show (step t s).bind (stepN t 0) = some s'
        rw [h]; rfl
      exact blind_runs_from n hs'

/-- **SAME RUNS.**  The label-blind machine and the label-checking machine have the same runs from the start. -/
theorem blind_runs (t : Term) (N : Nat) : stepNB t N init = stepN t N init :=
  blind_runs_from N (M := 0) rfl

/-! ## Halting, as one statement -/

/-- **HALTS.**  The token run from the start halts iff the head run of `t` reaches a term from which no head step
applies (its head inert, or an `S` short of arguments). -/
theorem halts_iff (t : Term) :
    (∃ N s, stepN t N init = some s ∧ step t s = none) ↔
    ∃ n u, Hd n t u ∧ (hdS u = false ∨ step? u = none) := by
  constructor
  · rintro ⟨N, s, hs, hf⟩
    obtain ⟨n, x, l, o, hO, hl, hk, -⟩ := complete hs hf
    exact ⟨n, on x l, hO.hd, leaf_stop hl hk⟩
  · rintro ⟨n, u, h, hv⟩
    have hu : on (hd u) (args u) = u := GrowthWall.on_hd_args u
    have hl := hd_leaf u
    generalize hd u = x at hu hl
    generalize args u = l at hu
    subst hu
    have hk : x = S → l.length < 3 := by
      rintro rfl
      match l, hv with
      | [], _ => exact (by decide : 0 < 3)
      | [_], _ => exact (by decide : 1 < 3)
      | [_, _], _ => exact (by decide : 2 < 3)
      | a :: b :: c :: r, hv =>
        rcases hv with hv | hv
        · rw [ForLoop.hdS_on] at hv; exact absurd hv (by decide)
        · rw [Adjacency.step_of a b c r] at hv; cases hv
    obtain ⟨o, hO⟩ := HdO.of_hd h
    obtain ⟨N, L, hs, hx⟩ := sound hO x l rfl hl
    exact ⟨N, _, hs, leaf_final hx hl hk L⟩

/-- **HALTS, with the end term and the final state.**  The token run from the start halts iff the head run of `t`
ends at `x` on `k` arguments, `x` a leaf and `k < 3` if `x = S`; the final state is then "down at the origin `o` of
the head occurrence of the end term, tape `p^k`". -/
theorem halts_iff_end (t : Term) :
    (∃ N s, stepN t N init = some s ∧ step t s = none) ↔
    ∃ n x l o N L, HdO n t (on x l) o ∧ Leaf x ∧ (x = S → l.length < 3) ∧
      stepN t N init = some ⟨o, true, List.replicate l.length .p, L⟩ ∧
      step t ⟨o, true, List.replicate l.length .p, L⟩ = none := by
  constructor
  · rintro ⟨N, s, hs, hf⟩
    obtain ⟨n, x, l, o, hO, hl, hk, hp, hd, hT, -⟩ := complete hs hf
    obtain ⟨p1, d1, T1, L1⟩ := s
    cases hp; cases hd; cases hT
    exact ⟨n, x, l, _, N, L1, hO, hl, hk, hs, hf⟩
  · rintro ⟨n, x, l, o, N, L, -, -, -, hs, hf⟩
    exact ⟨N, _, hs, hf⟩

/-! ## Runs with fuel -/

/-- Run until no rule applies (or the fuel ends). -/
def run (t : Term) : Nat → St → St
  | 0, s => s
  | n + 1, s => match step t s with
    | some s' => run t n s'
    | none => s

theorem run_stepN (t : Term) : ∀ (n : Nat) (s : St), ∃ N, stepN t N s = some (run t n s)
  | 0, s => ⟨0, rfl⟩
  | n + 1, s => by
    cases h : step t s with
    | none => exact ⟨0, by simp only [run, h]; rfl⟩
    | some s' =>
      obtain ⟨N, e⟩ := run_stepN t n s'
      exact ⟨N + 1, by simp only [run, h]; exact stepN_cons h e⟩

/-! ## Pins: runs of the machine, closed by `decide` -/

namespace Pins

/-- The state "down at the node with root-first path `path`, tape `p^k`, log `L`". -/
def at' (path : List Bool) (k : Nat) (L : List Ad) : St := ⟨path.reverse, true, List.replicate k .p, L⟩
abbrev f := false
abbrev r := true
/-- The position of the node with root-first path `path`. -/
def ps (path : List Bool) : Pos := path.reverse
open Ad

/-! ### Three head runs derived by hand, each step checked by the library's `step?` and `hdS` -/

/-- `S S S (S K) K`: three head steps to `K` on two arguments; the `K` comes from inside the first copy of `c = S K`. -/
def T1 : Term := S ⬝ S ⬝ S ⬝ (S ⬝ K) ⬝ K
def T1a : Term := S ⬝ (S ⬝ K) ⬝ (S ⬝ (S ⬝ K)) ⬝ K
def T1b : Term := S ⬝ K ⬝ K ⬝ (S ⬝ (S ⬝ K) ⬝ K)
def U1 : Term := K ⬝ (S ⬝ (S ⬝ K) ⬝ K) ⬝ (K ⬝ (S ⬝ (S ⬝ K) ⬝ K))
theorem hd1 : HdO 3 T1 U1 (ps [f,r,r]) :=
  HdO.step (t1 := T1a) rfl rfl (HdO.step (t1 := T1b) rfl rfl (HdO.step (t1 := U1) rfl rfl (.refl _)))
theorem tok1 : (run T1 1000 init).pos = ps [f,r,r] ∧ (run T1 1000 init).down = true ∧
    (run T1 1000 init).tape = List.replicate 2 .p ∧ step T1 (run T1 1000 init) = none := by decide

/-- `S (S S) K S`: two head steps, stuck at `S` on two arguments: the second `S` of `S S`. -/
def T2 : Term := S ⬝ (S ⬝ S) ⬝ K ⬝ S
def T2a : Term := S ⬝ S ⬝ S ⬝ (K ⬝ S)
def U2 : Term := S ⬝ (K ⬝ S) ⬝ (S ⬝ (K ⬝ S))
theorem hd2 : HdO 2 T2 U2 (ps [f,f,r,r]) := HdO.step (t1 := T2a) rfl rfl (HdO.step (t1 := U2) rfl rfl (.refl _))
theorem tok2 : (run T2 1000 init).pos = ps [f,f,r,r] ∧ (run T2 1000 init).down = true ∧
    (run T2 1000 init).tape = List.replicate 2 .p ∧ step T2 (run T2 1000 init) = none := by decide

/-- `S (S S) S K K`: four head steps to `K` on two arguments; the head `K` is the SECOND copy of `c = K` made by the
first step (origin `[f,r]`), not the other `K` (at `[r]`). -/
def T3 : Term := S ⬝ (S ⬝ S) ⬝ S ⬝ K ⬝ K
def T3a : Term := S ⬝ S ⬝ K ⬝ (S ⬝ K) ⬝ K
def T3b : Term := S ⬝ (S ⬝ K) ⬝ (K ⬝ (S ⬝ K)) ⬝ K
def T3c : Term := S ⬝ K ⬝ K ⬝ (K ⬝ (S ⬝ K) ⬝ K)
def U3 : Term := K ⬝ (K ⬝ (S ⬝ K) ⬝ K) ⬝ (K ⬝ (K ⬝ (S ⬝ K) ⬝ K))
theorem hd3 : HdO 4 T3 U3 (ps [f,r]) :=
  HdO.step (t1 := T3a) rfl rfl (HdO.step (t1 := T3b) rfl rfl (HdO.step (t1 := T3c) rfl rfl
    (HdO.step (t1 := U3) rfl rfl (.refl _))))
theorem tok3 : (run T3 1000 init).pos = ps [f,r] ∧ (run T3 1000 init).down = true ∧
    (run T3 1000 init).tape = List.replicate 2 .p ∧ step T3 (run T3 1000 init) = none := by decide
theorem tok3_not_other : ¬ ((run T3 1000 init).pos = ps [r]) := by decide

/-- An address that contains a `Z2` (a route through the second copy of `c`). -/
def isZ2 : Ad → Bool
  | .Z2 .. => true
  | .X _ => false
  | .Z1 _ a => isZ2 a
  | .Y _ a => isZ2 a
/-- `T3`'s final log contains a `Z2` address; `T1`'s contains none. -/
theorem z2_in_log : ((run T3 1000 init).log.any isZ2) = true := by decide
theorem z2_not_in_log_T1 : ((run T1 1000 init).log.any isZ2) = false := by decide

/-! ### Three runs of earlier constructions (`K` and `I` as the inert constants) -/

namespace Loop
/-- two units of the for-loop: `W (W c') ⬝ (S S) ⬝ s ⬝ e` with `c' = K`, `s = I`, `e = K` -/
def tm : Term := (S ⬝ S ⬝ (S ⬝ S ⬝ K)) ⬝ (S ⬝ S) ⬝ I ⬝ K
def S1 := ps [f,f,f,f,f]
def S2 := ps [f,f,f,f,r]
def S1' := ps [f,f,f,r,f,f]
def S2' := ps [f,f,f,r,f,r]
def S3 := ps [f,f,r,f]
def S4 := ps [f,f,r,r]
def body : Ad := Z1 S3 (X S4)
theorem arrive : run tm 1000 init = at' [f,f,f,r,r] 5 [Y S1' (Y S2' body), Y S1 (Y S2 body)] := by decide
/-- The pin, read through the simulation theorem: the head run of `tm` ends at an inert `K` on five arguments,
and that `K` descends from the leaf `[f,f,f,r,r]` of `tm`. -/
theorem head : ∃ n l, HdO n tm (on K l) (ps [f,f,f,r,r]) ∧ l.length = 5 := by
  obtain ⟨N, e⟩ := run_stepN tm 1000 init
  rw [arrive] at e
  exact (simulation (.inr (.inl rfl)) (fun h => by cases h) _).2 ⟨N, _, e, by decide⟩
end Loop

namespace Flip
/-- one flip `S F p q`, `F = S S S`, `p = I`, `q = K` -/
def t1 : Term := S ⬝ (S ⬝ S ⬝ S) ⬝ I ⬝ K
theorem flip1 : run t1 1000 init
    = at' [r] 2 [Z1 (ps [f,f,f]) (Z1 (ps [f,f,r,f,f]) (X (ps [f,f,r,f,r])))] := by decide
end Flip

namespace Sel
/-- the selector branch, kind 1: `Tx b ⬝ F ⬝ k1` with `b = I`, `F = K`, `τ = K` -/
def Tx (b : Term) : Term := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ b))
def k1 : Term := S ⬝ (S ⬝ S ⬝ K)
def tt : Term := Tx I ⬝ K ⬝ k1
def S1 := ps [f,f,f,f]
def S2 := ps [f,f,f,r,f]
def S3 := ps [f,f,f,r,r]
def S4 := ps [f,f,r,f]
def S5 := ps [f,f,r,r,f,f]
def S6 := ps [f,f,r,r,f,r]
theorem ite1 : run tt 2000 init
    = at' [f,f,r,r,r] 5 [Y S5 (Y S6 (Z1 (ps [r,f]) (Z1 (ps [r,r,f,f]) (X (ps [r,r,f,r]))))), X S4,
        Y S1 (Z1 S2 (X S3))] := by decide
end Sel

end Pins

end Token
