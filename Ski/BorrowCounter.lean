import Ski.PureSBasics
import Ski.SteeredLoop
open Term
open SteeredLoop (on)

/-!
# BorrowCounter: a self-decrementing count under a fixed pure-S caller

Head reduction only (`ParityStack.Hd`: head S-steps, every term before the target is S-headed).  Every program and
every place below is a pure S-term; `K` appears only as an inert base in `exit_K` and in the closed pins.

The fixed parts: `A = S (S (S S S))`, the caller `Y = S A S` (7 leaves), `P = S Y`, `Q = P (S P)`, the loader
`R = S P Q` (26 leaves).  `T0 = S S S (S (S (S S S))) S` (9 leaves) is a closed term found in a census of divergent
S-terms; its head run is the orbit of the last sections.

`To n k t h`: there is a list `l` of `k` further arguments with `Hd n t (h l₁ … l_k)`; nothing is said about what
the arguments are.  `To.under`: every such run holds under any further arguments, which stay last.

The places.  For any bottom `ρ`: `Eg ρ 0 = S ρ`, `Eg ρ (j+1) = S (S (Eg ρ j) (Eg ρ j (S (Eg ρ j))))`; the layer
`pdg ρ j = Eg ρ j (S (Eg ρ j))`; `fullg ρ j W = pdg ρ 0 (pdg ρ 1 (… (pdg ρ (j−1) W)))`.  The counter is the bottom
`R`: `E = Eg R`, `pd = pdg R`, `full = fullg R`, and `O j = S (E j) (pd j)`.  A count over a base `W` is
`Cnt [k₁, …, k_m] W = pd k₁ (pd k₂ (… (pd k_m W)))`, any list of places; `val ds = Σ 2^kᵢ` (with multiplicity).
The state for a count `X` is `Y (Q X)`.

WHAT IS PROVED (all places, all bases, all lists; exact head-step counts).
 (i) Units: `A_rule`, `Y_rule`, `Q_rule`, `R_rule` (`R X ⇒² Y (Q X)`), `call` (`Y (Q v) ⇒¹¹ v` on seven arguments
     made from `v` and `Q v`), `zero_calls`, `round_of`.
 (ii) Any bottom: `descend_g` (`Eg ρ j x y ⇒^(2j+1) ρ (fullg ρ j y)`), `round_calls` (every round calls `ρ` on the
     new count, `12 + 2j` steps after the boundary), `borrow_g`, `chain_ruler_g`, `chain_run_g`, `countdown_g`,
     `ruler_costg`.
 (iii) The counter: `descend`, `borrow` (`Y (Q (pd j W)) ⇒^(14+2j) Y (Q (full j W))`, `j + 9` new arguments),
     `full_eq`, `borrow_cnt`, `val_borrow`, `countdown`, `chain_any` (from `Cnt ds W`, ANY list: exactly `val ds`
     borrow rounds, `16·val ds − 2|ds|` steps, `10·val ds − |ds|` new arguments, to the state of `W`), `count_any`,
     `unary_count`, `val_zero`; the ruler lemmas `ruler_length`, `ruler_cost`, `ruler_junk`, `ruler_mem`.
 (iv) Exits: `exit_full`, `exit_full_steps`, `exit_K`, `machine` (`R (Cnt ds W)` puts `W` at the head after
     `16·val ds − 2|ds| + 13` steps, on `10·val ds + 8 − |ds|` arguments), `seq`, `b4_rule`, `b5_rule`, `Cnt_append`.
 (v) Bases that reload: `reloadE`, `reloadO`, `reload_g`, `place_E`, `wrap_layer`; the reloading base `again`
     (`again_reload`, `again_round`, `again_runs`, `again_leaves`).
 (vi) The orbit of `T0`: `start`, `cycleE`, `cycleO`, `up_round`, `orbit_time` (`Y (Q (E j))` at step
     `48·2^j − 5j − 16`), `endless`; `at_of_To` (a `To` from `T0` is a value of its head run) with its corollaries
     `bnd46` … `bnd184`; closed pins `pin32`, `pin46`, `pin47_off`, `machine_pin`, `machine_pin_26`, `machine_pin_16`.
 (vii) Sizes: `E_leaves` (`2·leaves (E j) + 3 = 57·3^j`), `leaves_fixed`, `pd0_leaves`, `E_ne_layer`, `O_ne_layer`.
 (viii) Bodies: `body_inner`, `nested`, `nested_steps`.
 (ix) A different state format (no `Q`): the unary passenger `lay`, `tick`, `layN`, `ticks`, `ticks_unread`, `finish`,
     `unary_out`.

THE ACCURATE DESCRIPTION.  Under the fixed pure-S caller `Y∘Q` (head reduction only), with a state that contains the
program, the state for a count `n ≥ 1` comes in exactly `14 + 2j` steps (`j` the top place) to the state for `n − 1`,
and the state for `0` calls an arbitrary continuation `W` after 11 steps; one closed 9-leaf term runs such countdowns
without end, reaching the base `E j` (after reloading and counting down) at step `48·2^j − 5j − 16`.  This is a loop
that counts DOWN and tests against ZERO by running the count: the count is a stack of self-decrementing place terms,
not the counter applied to `k` arguments; no input is compared with it; the continuation `W` is part of the datum;
the only lazy count (a passenger that gains one argument per round, `ticks`) is never read.

WHAT THIS IS NOT.
 * `Y` only calls (`call`).  The decrement is in the place terms: each place, called, replaces itself by all lower
   places and re-enters the caller through the `R` at its bottom.  `R` is the loader (2 steps).
 * The test is a dispatch by running the count: what is at the head is called.  Every test consumes: a test is a
   decrement, and nothing inspects the count.
 * "Binary" is not in any theorem.  No theorem uses or states sortedness; place lists are multisets of weights, and
   `Cnt (replicate n 0) W` is a unary count whose unit `pd 0` is one fixed 55-leaf term (`unary_count`).  `Cnt` is
   not a unique parse of a term: `Cnt [0] (pd 1 W) = Cnt [0, 1] W`; "zero" and "base" are relative to the chosen
   `(ds, W)`.  `E_ne_layer`, `O_ne_layer` say only that the bases of the orbit are not layers.
 * The count is not compact as a tree: place `j` has `(57·3^j − 3)/2` leaves (`E_leaves`), so the count for
   `2^j − 1` rounds has more leaves than rounds.  The places are cheap only as shared copies.
 * The base is called on seven arguments that do not depend on the count (`call`).  The count survives as the elapsed
   time and in the number and content of the arguments behind those seven (`machine`: `10·val ds + 8 − |ds|` of
   them, holding earlier counts); no theorem says a base cannot use them.
 * No input is compared with the count; no theorem has two outcomes `k < n` / `k ≥ n`.  There is no second count and
   no increment under control joined to a test.
 * The continuation `W` is part of the datum, except in the orbit, which has no input and no exit.
 * The reload is one place longer every SECOND reload: the loaded lengths are `0, 1, 1, 2, 2, …` (`reloadE j` loads
   `j` places over `O j`; `reloadO j` loads `j + 1` places over `E (j+1)`).  Each single reload is proved as its own
   round.  The arguments present at a round boundary are carried to later boundaries (`To.under`); within a reload
   round the base consumes the first two (`E j`) or the first one (`O j`) of the seven arguments the call gives it.
 * The "reloading base" `again` is not periodic: it reloads the same places, but round `n` takes
   `16(2^j + 2^i) + n` steps (one more each time) and the base doubles as a tree (`again_leaves`).  `again_runs`
   states arrivals only.
 * `borrow_g` and `countdown_g` cover only bodies `ρ` that return to the SAME count, in a time and with a number of
   arguments that do not depend on the count.  A body with a state of its own is not covered.  In `nested` the outer
   places are `Eg (E k x)`-places, the inner ones `E`-places: two kinds in one stack.
 * The unary passenger of `ticks` is never read: started with `k₀` arguments it ends with `k₀ + n` (`ticks_unread`).
   That section uses a different state format (`Y (count t)`, no `Q`) and a prepaid tower of `lay` layers.
 * No claim about universality.

PRIOR ART IN THIS LIBRARY.  `ParityStack.loop_count` has the same ruler recursion: `2ⁿ` runs from `n` pushes, with
waits as a body and an exit, in a bounded setting (every program there ends).  `PausedCounter` (`countdown`,
`any_order`) has a unary decrement with a zero outcome; `ForLoop.forloop` a for-loop with a passenger.  What is new
here: the unbounded reload from a closed 9-leaf term found in a census of divergent S-terms (`orbit_time`, `endless`),
the free base `W` and free place lists (`chain_any`, `machine`), and the per-round hook `ρ` (`round_calls`).

AFTER REVIEW (statement fidelity; mechanical check; hand recount; two independent reviews, merged).  Every theorem
elaborates, no `sorry`, no `native_decide`; axioms `propext` and `Quot.sound` only.  `decide` appears only on closed
leaf counts and closed pins; `omega` only on arithmetic side goals.  Method: `.of_runH rfl` with symbolic parameters,
and induction.  Hand recount agrees: `Y_rule` 5, `R_rule` 2, `call` 11, a borrow at place 0 is 14 steps and at place
1 is 16; `b4_rule` 2, `b5_rule` 7, `seq` 13 steps on 8 arguments, `tick` 9 steps on 4 arguments, `finish` 6.  The
first eleven round boundaries of the run from `T0` (steps 32, 46, 61, 75, 91, 105, 122, 136, 152, 166, 184) were
checked by kernel evaluation and agree with the round theorems (differences 14, 15, 14, 16, 14, 17, 14, 16, 14, 18 =
`reloadE 0`, `reloadO 0`, `borrow 0`, `reloadE 1`, `borrow 0`, `reloadO 1`, `borrow 0`, `borrow 1`, `borrow 0`,
`reloadE 2`); two of them are kept here as `decide` pins with one negative control, and several are re-derived from
the round theorems alone (`bnd46` …, through `at_of_To`).  `machine` at `ds = [0]`: `2 + 14 + 11 = 27` steps on 17
arguments, pinned with base `K` and two negative controls.  Arithmetic rechecked by hand: `ruler_junk`,
`ruler_costg`, `nested_steps`, `again_round`, `exit_full_steps`, `E_leaves`, `orbit_time` at `j = 0, 1, 2` (32, 75,
166).  Readings corrected in review are those listed under WHAT THIS IS NOT.
-/

namespace BorrowCounter
open ParityStack (Hd runH)

/-! ## The fixed parts and their rules -/

def C : Term := S ⬝ S ⬝ S
def B : Term := S ⬝ C
def A : Term := S ⬝ B
/-- the 9-leaf closed term `S S S (S (S (S S S))) S` -/
def T0 : Term := S ⬝ S ⬝ S ⬝ A ⬝ S
/-- the caller: it calls its argument on three terms made from that argument -/
def Y : Term := S ⬝ A ⬝ S
def P : Term := S ⬝ Y
def Q : Term := P ⬝ (S ⬝ P)
/-- the loader -/
def R : Term := S ⬝ P ⬝ Q

def a1 (z : Term) : Term := S ⬝ z
def a2 (z : Term) : Term := S ⬝ z ⬝ (z ⬝ (S ⬝ z))
def a3 (z : Term) : Term := S ⬝ (z ⬝ (S ⬝ z)) ⬝ a2 z

theorem T0_leaves : T0 = S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S))) ⬝ S := rfl

theorem S_step (a b c : Term) : Hd 1 (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c)) := .of_runH rfl

theorem A_rule (x y : Term) :
    Hd 4 (A ⬝ x ⬝ y) (x ⬝ y ⬝ (y ⬝ (x ⬝ y)) ⬝ (S ⬝ (x ⬝ y) ⬝ (y ⬝ (x ⬝ y)))) := .of_runH rfl
/-- `Y z ⇒⁵ z (S z) (S z (z (S z))) (S (z (S z)) (S z (z (S z))))`: the argument is CALLED. -/
theorem Y_rule (z : Term) : Hd 5 (Y ⬝ z) (on z [a1 z, a2 z, a3 z]) := .of_runH rfl
theorem Q_rule (v x : Term) : Hd 1 (Q ⬝ v ⬝ x) (Y ⬝ v ⬝ (S ⬝ P ⬝ v) ⬝ x) := .of_runH rfl
/-- `R X ⇒² Y (Q X) (X (Q X))`: the entry to the state of the count `X`. -/
theorem R_rule (X : Term) : Hd 2 (R ⬝ X) (Y ⬝ (Q ⬝ X) ⬝ (X ⬝ (Q ⬝ X))) := .of_runH rfl

/-- **The call.**  From the state `Y (Q v)`, after 11 steps `v` itself is at the head, on seven arguments made from
`v` and `Q v`. -/
theorem call (v : Term) :
    Hd 11 (Y ⬝ (Q ⬝ v)) (on v [a1 v, a2 v, a3 v, S ⬝ P ⬝ v, a1 (Q ⬝ v), a2 (Q ⬝ v), a3 (Q ⬝ v)]) := .of_runH rfl

theorem two (e p x y : Term) : Hd 2 (S ⬝ (S ⬝ e ⬝ p) ⬝ x ⬝ y) (e ⬝ y ⬝ (p ⬝ y) ⬝ (x ⬝ y)) := .of_runH rfl

/-! ## Runs up to trailing arguments -/

/-- `n` head steps from `t` to `h` applied to `k` further arguments (nothing is said about the arguments). -/
def To (n k : Nat) (t h : Term) : Prop := ∃ l : List Term, l.length = k ∧ Hd n t (on h l)

theorem To.refl (t : Term) : To 0 0 t t := ⟨[], rfl, .refl _⟩

theorem To.trans {n m k k' : Nat} {a b c : Term} (h : To n k a b) (h' : To m k' b c) : To (n + m) (k' + k) a c := by
  obtain ⟨l, hl, h⟩ := h
  obtain ⟨l', hl', h'⟩ := h'
  refine ⟨l' ++ l, by rw [List.length_append, hl, hl'], ?_⟩
  have := h.trans (h'.apps l)
  rwa [← List.foldl_append] at this

theorem To.cast {n m k k' : Nat} {a b : Term} (h : To n k a b) (e : n = m) (e' : k = k') : To m k' a b := by
  subst e; subst e'; exact h

/-- every `To` holds under ANY further arguments, which stay last -/
theorem To.under {n k : Nat} {t h : Term} (H : To n k t h) (r : List Term) :
    ∃ l, l.length = k ∧ Hd n (on t r) (on h (l ++ r)) := by
  obtain ⟨l, hl, H⟩ := H
  refine ⟨l, hl, ?_⟩
  have := H.apps r
  rwa [← List.foldl_append] at this

/-- zero: the base is CALLED, at the head on seven arguments made from `W` and `Q W` -/
theorem zero_calls (W : Term) : To 11 7 (Y ⬝ (Q ⬝ W)) W := ⟨_, rfl, call W⟩

/-- a round from ANY count `X`: all that is used of `X` is that, at the head, it reaches a state -/
theorem round_of {X X' : Term} {m k : Nat} (h : To m k X (Y ⬝ (Q ⬝ X'))) :
    To (11 + m) (k + 7) (Y ⬝ (Q ⬝ X)) (Y ⬝ (Q ⬝ X')) :=
  (zero_calls X).trans h

/-! ## Places over any bottom `ρ` -/

/-- the place `j` over the bottom `ρ` -/
def Eg (ρ : Term) : Nat → Term
  | 0 => S ⬝ ρ
  | j + 1 => S ⬝ (S ⬝ Eg ρ j ⬝ (Eg ρ j ⬝ (S ⬝ Eg ρ j)))
/-- the layer of place `j` -/
def pdg (ρ : Term) (j : Nat) : Term := Eg ρ j ⬝ (S ⬝ Eg ρ j)
/-- all places below `j` over `W`: `pdg ρ 0 (pdg ρ 1 (… (pdg ρ (j-1) W)))` -/
def fullg (ρ : Term) : Nat → Term → Term
  | 0, W => W
  | j + 1, W => fullg ρ j (pdg ρ j ⬝ W)

/-- **The descent.**  `Eg ρ j` on two arguments walks down and calls `ρ` on all places below `j` over the second. -/
theorem descend_g (ρ : Term) : ∀ (j : Nat) (x y : Term), To (2 * j + 1) (j + 1) (Eg ρ j ⬝ x ⬝ y) (ρ ⬝ fullg ρ j y)
  | 0, x, y => ⟨[x ⬝ y], rfl, .of_runH rfl⟩
  | j + 1, x, y => by
    have h1 : To 2 1 (Eg ρ (j + 1) ⬝ x ⬝ y) (Eg ρ j ⬝ y ⬝ (pdg ρ j ⬝ y)) := ⟨[x ⬝ y], rfl, two (Eg ρ j) (pdg ρ j) x y⟩
    exact (h1.trans (descend_g ρ j y (pdg ρ j ⬝ y))).cast (by omega) (by omega)

/-- every round CALLS the bottom `ρ` on the new count, `12 + 2 j` steps after the boundary -/
theorem round_calls (ρ : Term) (j : Nat) (W : Term) :
    To (12 + 2 * j) (j + 8) (Y ⬝ (Q ⬝ (pdg ρ j ⬝ W))) (ρ ⬝ fullg ρ j W) := by
  have h1 : To 11 7 (Y ⬝ (Q ⬝ (pdg ρ j ⬝ W))) (pdg ρ j ⬝ W) := ⟨_, rfl, call _⟩
  exact (h1.trans (descend_g ρ j (S ⬝ Eg ρ j) W)).cast (by omega) (by omega)

/-- a borrow round with ANY body `ρ` that returns to the caller on the same count, in count-independent time -/
theorem borrow_g (ρ : Term) (n m : Nat) (hρ : ∀ X, To n m (ρ ⬝ X) (Y ⬝ (Q ⬝ X))) (j : Nat) (W : Term) :
    To (12 + 2 * j + n) (m + (j + 8)) (Y ⬝ (Q ⬝ (pdg ρ j ⬝ W))) (Y ⬝ (Q ⬝ fullg ρ j W)) :=
  (round_calls ρ j W).trans (hρ _)

/-- `ruler 3 = [0, 1, 0, 2, 0, 1, 0]` -/
def ruler : Nat → List Nat
  | 0 => []
  | j + 1 => ruler j ++ j :: ruler j

/-- a sequence of borrow rounds over the bottom `ρ`, with the given places -/
inductive ChainG (ρ : Term) : List Nat → Term → Term → Prop
  | nil (X : Term) : ChainG ρ [] X X
  | borrow (k : Nat) (W : Term) {ks : List Nat} {X' : Term} :
      ChainG ρ ks (fullg ρ k W) X' → ChainG ρ (k :: ks) (pdg ρ k ⬝ W) X'

theorem ChainG.append {ρ : Term} {ks ks' : List Nat} {X X' X'' : Term} (h : ChainG ρ ks X X')
    (h' : ChainG ρ ks' X' X'') : ChainG ρ (ks ++ ks') X X'' := by
  induction h with
  | nil _ => exact h'
  | borrow k W _ ih => exact .borrow k W (ih h')

theorem chain_ruler_g (ρ : Term) : ∀ (j : Nat) (W : Term), ChainG ρ (ruler j) (fullg ρ j W) W
  | 0, W => .nil W
  | j + 1, W => (chain_ruler_g ρ j (pdg ρ j ⬝ W)).append (.borrow j W (chain_ruler_g ρ j W))

/-- steps of a chain of rounds when the body takes `n` steps -/
def costg (n : Nat) : List Nat → Nat
  | [] => 0
  | k :: ks => (12 + 2 * k + n) + costg n ks
/-- new trailing arguments when the body leaves `m` -/
def junkg (m : Nat) : List Nat → Nat
  | [] => 0
  | k :: ks => (m + (k + 8)) + junkg m ks

theorem chain_run_g {ρ : Term} {n m : Nat} (hρ : ∀ X, To n m (ρ ⬝ X) (Y ⬝ (Q ⬝ X))) {ks : List Nat} {X X' : Term}
    (h : ChainG ρ ks X X') : To (costg n ks) (junkg m ks) (Y ⬝ (Q ⬝ X)) (Y ⬝ (Q ⬝ X')) := by
  induction h with
  | nil _ => exact .refl _
  | borrow k W _ ih => exact ((borrow_g ρ n m hρ k W).trans ih).cast rfl (by simp only [junkg]; omega)

/-- **The countdown with a body.**  For any `ρ` with `ρ X ⇒ⁿ Y (Q X)` (all `X`, the same `n`, `m`): from
`fullg ρ j W` the caller passes `2^j - 1` rounds of the types `ruler j`, in each of which `ρ` is called on the new
count (`round_calls`); then the state of `W`. -/
theorem countdown_g (ρ : Term) (n m : Nat) (hρ : ∀ X, To n m (ρ ⬝ X) (Y ⬝ (Q ⬝ X))) (j : Nat) (W : Term) :
    To (costg n (ruler j)) (junkg m (ruler j)) (Y ⬝ (Q ⬝ fullg ρ j W)) (Y ⬝ (Q ⬝ W)) :=
  chain_run_g hρ (chain_ruler_g ρ j W)

theorem costg_append (n : Nat) : ∀ (l r : List Nat), costg n (l ++ r) = costg n l + costg n r
  | [], r => by simp [costg]
  | k :: l, r => by simp only [List.cons_append, costg, costg_append n l r]; omega

/-- `costg n (ruler j) = (n + 14)(2^j - 1) - 2 j` -/
theorem ruler_costg (n : Nat) : ∀ j : Nat, costg n (ruler j) + 2 * j + (n + 14) = (n + 14) * 2 ^ j
  | 0 => by simp [ruler, costg]
  | j + 1 => by
    have := ruler_costg n j
    have e : (n + 14) * 2 ^ (j + 1) = (n + 14) * 2 ^ j + (n + 14) * 2 ^ j := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    simp only [ruler, costg_append, costg]; omega

/-! ## The counter: bottom `R` -/

/-- the place `j` of the counter -/
def E (j : Nat) : Term := Eg R j
/-- the layer of place `j`: `pd j W` -/
def pd (j : Nat) : Term := pdg R j
/-- all places below `j` set, over `W` -/
def full (j : Nat) (W : Term) : Term := fullg R j W
/-- the odd bases of the orbit: `O j = S (E j) (pd j)` -/
def O (j : Nat) : Term := S ⬝ E j ⬝ pd j

theorem E_zero : E 0 = S ⬝ R := rfl
theorem E_succ (j : Nat) : E (j + 1) = S ⬝ O j := rfl
theorem pd_eq (j : Nat) : pd j = E j ⬝ (S ⬝ E j) := rfl
theorem full_succ (j : Nat) (W : Term) : full (j + 1) W = full j (pd j ⬝ W) := rfl
theorem a2_E (j : Nat) : a2 (E j) = O j := rfl
theorem a1_O (j : Nat) : a1 (O j) = E (j + 1) := rfl

/-- the descent of the counter: `E j x y` enters the state whose count has all places below `j` set, over `y` -/
theorem descend (j : Nat) (x y : Term) : To (2 * j + 3) (j + 2) (E j ⬝ x ⬝ y) (Y ⬝ (Q ⬝ full j y)) :=
  ((descend_g R j x y).trans (⟨[_], rfl, R_rule _⟩ : To 2 1 (R ⬝ fullg R j y) (Y ⬝ (Q ⬝ fullg R j y)))).cast
    (by omega) (by omega)

/-- **BORROW.**  The count `pd j W` becomes `full j W` (place `j` cleared, all lower places set), in exactly
`14 + 2 j` steps, with `j + 9` new trailing arguments. -/
theorem borrow (j : Nat) (W : Term) : To (14 + 2 * j) (j + 9) (Y ⬝ (Q ⬝ (pd j ⬝ W))) (Y ⬝ (Q ⬝ full j W)) := by
  have h1 : To 11 7 (Y ⬝ (Q ⬝ (pd j ⬝ W))) (pd j ⬝ W) := ⟨_, rfl, call _⟩
  exact (h1.trans (descend j (S ⬝ E j) W)).cast (by omega) (by omega)

/-- **Zero, even base.**  The base `E j` is at the head: it loads `full j` over the new base `O j`. -/
theorem reloadE (j : Nat) : To (14 + 2 * j) (j + 7) (Y ⬝ (Q ⬝ E j)) (Y ⬝ (Q ⬝ full j (O j))) := by
  have h1 : To 11 5 (Y ⬝ (Q ⬝ E j)) (E j ⬝ a1 (E j) ⬝ a2 (E j)) := ⟨_, rfl, call _⟩
  exact (h1.trans (descend j (a1 (E j)) (a2 (E j)))).cast (by omega) (by omega)

theorem O_step (j : Nat) (x : Term) : Hd 1 (O j ⬝ x) (E j ⬝ x ⬝ (pd j ⬝ x)) := .of_runH rfl

/-- **Zero, odd base.**  The base `O j` is at the head: it loads `full (j+1)` (one more place) over `E (j+1)`. -/
theorem reloadO (j : Nat) : To (15 + 2 * j) (j + 8) (Y ⬝ (Q ⬝ O j)) (Y ⬝ (Q ⬝ full (j + 1) (E (j + 1)))) := by
  have h1 : To 11 6 (Y ⬝ (Q ⬝ O j)) (O j ⬝ a1 (O j)) := ⟨_, rfl, call _⟩
  have h2 : To 1 0 (O j ⬝ a1 (O j)) (E j ⬝ a1 (O j) ⬝ (pd j ⬝ a1 (O j))) := ⟨[], rfl, O_step j _⟩
  exact ((h1.trans h2).trans (descend j (a1 (O j)) (pd j ⬝ a1 (O j)))).cast (by omega) (by omega)

/-! ## Counts as lists of places -/

/-- the count with places `ds` (outermost first) over the base `W`; any list, no order assumed -/
def Cnt (ds : List Nat) (W : Term) : Term := ds.foldr (fun k X => pd k ⬝ X) W

/-- `[0, 1, …, j-1]` -/
def below : Nat → List Nat
  | 0 => []
  | j + 1 => below j ++ [j]

theorem Cnt_append (ds ds' : List Nat) (W : Term) : Cnt (ds ++ ds') W = Cnt ds (Cnt ds' W) := by
  rw [Cnt, Cnt, Cnt, List.foldr_append]

theorem full_eq : ∀ (j : Nat) (W : Term), full j W = Cnt (below j) W
  | 0, _ => rfl
  | j + 1, W => by
    show full j (pd j ⬝ W) = Cnt (below j ++ [j]) W
    rw [full_eq j, Cnt_append]; rfl

/-- borrow on place lists: the outermost place `k` is replaced by `0 … k-1`; the rest is untouched.  No order on the
list is needed. -/
theorem borrow_cnt (k : Nat) (ds : List Nat) (W : Term) :
    To (14 + 2 * k) (k + 9) (Y ⬝ (Q ⬝ Cnt (k :: ds) W)) (Y ⬝ (Q ⬝ Cnt (below k ++ ds) W)) := by
  have h := borrow k (Cnt ds W)
  rw [full_eq] at h
  rw [Cnt_append]; exact h

/-- the value of a list of places, with multiplicity -/
def val : List Nat → Nat
  | [] => 0
  | k :: ds => 2 ^ k + val ds

theorem val_append : ∀ (l r : List Nat), val (l ++ r) = val l + val r
  | [], r => by simp [val]
  | k :: l, r => by simp only [List.cons_append, val, val_append l r]; omega

theorem val_below : ∀ j : Nat, val (below j) + 1 = 2 ^ j
  | 0 => rfl
  | j + 1 => by
    have := val_below j
    simp only [below, val_append, val, Nat.pow_succ]; omega

/-- the borrow of `borrow_cnt` subtracts one from the value -/
theorem val_borrow (k : Nat) (ds : List Nat) : val (below k ++ ds) + 1 = val (k :: ds) := by
  have := val_below k
  simp only [val_append, val]; omega

/-- value zero iff no layer -/
theorem val_zero : ∀ ds : List Nat, val ds = 0 ↔ ds = []
  | [] => by simp [val]
  | k :: ds => by
    have := Nat.two_pow_pos k
    simp only [val]; constructor
    · intro h; omega
    · intro h; cases h

/-- a sequence of borrow rounds of the counter with the given places -/
inductive Chain : List Nat → Term → Term → Prop
  | nil (X : Term) : Chain [] X X
  | borrow (k : Nat) (W : Term) {ks : List Nat} {X' : Term} : Chain ks (full k W) X' → Chain (k :: ks) (pd k ⬝ W) X'

theorem Chain.append {ks ks' : List Nat} {X X' X'' : Term} (h : Chain ks X X') (h' : Chain ks' X' X'') :
    Chain (ks ++ ks') X X'' := by
  induction h with
  | nil _ => exact h'
  | borrow k W _ ih => exact .borrow k W (ih h')

/-- from `full j W` down to `W`: the borrow places are the ruler word -/
theorem chain_ruler : ∀ (j : Nat) (W : Term), Chain (ruler j) (full j W) W
  | 0, W => .nil W
  | j + 1, W => (chain_ruler j (pd j ⬝ W)).append (.borrow j W (chain_ruler j W))

def cost : List Nat → Nat
  | [] => 0
  | k :: ks => (14 + 2 * k) + cost ks
def junk : List Nat → Nat
  | [] => 0
  | k :: ks => (k + 9) + junk ks

theorem chain_run {ks : List Nat} {X X' : Term} (h : Chain ks X X') :
    To (cost ks) (junk ks) (Y ⬝ (Q ⬝ X)) (Y ⬝ (Q ⬝ X')) := by
  induction h with
  | nil _ => exact .refl _
  | borrow k W _ ih => exact ((BorrowCounter.borrow k W).trans ih).cast rfl (by simp only [junk]; omega)

/-- **The countdown.**  From `full j W` the head run passes `2^j - 1` borrow rounds, of the types `ruler j`, and
arrives at the state of `W`. -/
theorem countdown (j : Nat) (W : Term) :
    To (cost (ruler j)) (junk (ruler j)) (Y ⬝ (Q ⬝ full j W)) (Y ⬝ (Q ⬝ W)) := chain_run (chain_ruler j W)

theorem cost_append : ∀ (l r : List Nat), cost (l ++ r) = cost l + cost r
  | [], r => by simp [cost]
  | k :: l, r => by simp only [List.cons_append, cost, cost_append l r]; omega

theorem junk_append : ∀ (l r : List Nat), junk (l ++ r) = junk l + junk r
  | [], r => by simp [junk]
  | k :: l, r => by simp only [List.cons_append, junk, junk_append l r]; omega

theorem ruler_length : ∀ j : Nat, (ruler j).length + 1 = 2 ^ j
  | 0 => rfl
  | j + 1 => by
    have := ruler_length j
    simp only [ruler, List.length_append, List.length_cons, Nat.pow_succ]; omega

theorem ruler_cost : ∀ j : Nat, cost (ruler j) + 2 * j + 16 = 16 * 2 ^ j
  | 0 => rfl
  | j + 1 => by
    have := ruler_cost j
    simp only [ruler, cost_append, cost, Nat.pow_succ]; omega

theorem ruler_junk : ∀ j : Nat, junk (ruler j) + j + 10 = 10 * 2 ^ j
  | 0 => rfl
  | j + 1 => by
    have := ruler_junk j
    simp only [ruler, junk_append, junk, Nat.pow_succ]; omega

/-- every place below `j` is borrowed from during the countdown from `full j` -/
theorem ruler_mem : ∀ (j k : Nat), k < j → k ∈ ruler j
  | j + 1, k, h => by
    simp only [ruler, List.mem_append, List.mem_cons]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · exact .inl (ruler_mem j k h)
    · exact .inr (.inl h)

/-- **Any place list.**  From `Cnt ds W` (any list: unsorted, with repetitions) the run is a chain of exactly
`val ds` borrow rounds, of `16 · val ds - 2 |ds|` steps, leaving `10 · val ds - |ds|` new arguments. -/
theorem chain_any : ∀ (ds : List Nat) (W : Term), ∃ ks, Chain ks (Cnt ds W) W ∧ ks.length = val ds ∧
    cost ks + 2 * ds.length = 16 * val ds ∧ junk ks + ds.length = 10 * val ds
  | [], W => ⟨[], .nil W, rfl, rfl, rfl⟩
  | k :: ds, W => by
    obtain ⟨ks, h, hl, hc, hj⟩ := chain_any ds W
    refine ⟨k :: (ruler k ++ ks), .borrow k (Cnt ds W) ((chain_ruler k (Cnt ds W)).append h), ?_, ?_, ?_⟩
    · have := ruler_length k
      simp only [List.length_cons, List.length_append, val]; omega
    · have := ruler_cost k
      simp only [cost, cost_append, List.length_cons, val]; omega
    · have := ruler_junk k
      simp only [junk, junk_append, List.length_cons, val]; omega

/-- any count, any base: after `16 · val ds - 2 |ds|` steps the state of the base -/
theorem count_any (ds : List Nat) (W : Term) : ∃ n k, n + 2 * ds.length = 16 * val ds ∧
    To n k (Y ⬝ (Q ⬝ Cnt ds W)) (Y ⬝ (Q ⬝ W)) := by
  obtain ⟨ks, h, -, hc, -⟩ := chain_any ds W
  exact ⟨_, _, hc, chain_run h⟩

/-- the unary special case: the unit `pd 0` is one fixed term; 14 steps and 9 arguments per round -/
theorem unary_count : ∀ (n : Nat) (W : Term),
    To (14 * n) (9 * n) (Y ⬝ (Q ⬝ Cnt (List.replicate n 0) W)) (Y ⬝ (Q ⬝ W))
  | 0, W => .refl _
  | n + 1, W => ((borrow 0 (Cnt (List.replicate n 0) W)).trans (unary_count n W)).cast (by omega) (by omega)

/-! ## Exits -/

/-- exit after a full count of `j` places: `W` at the head -/
theorem exit_full (j : Nat) (W : Term) :
    To (cost (ruler j) + 11) (7 + junk (ruler j)) (Y ⬝ (Q ⬝ full j W)) W :=
  (countdown j W).trans (zero_calls W)

theorem exit_full_steps (j : Nat) : (cost (ruler j) + 11) + 2 * j + 5 = 16 * 2 ^ j := by
  have := ruler_cost j; omega

/-- with the inert `K` as the base: `K` at the head, on the seven stated arguments, then `junk (ruler j)` more -/
theorem exit_K (j : Nat) : ∃ l : List Term, l.length = junk (ruler j) ∧
    Hd (cost (ruler j) + 11) (Y ⬝ (Q ⬝ full j K))
      (on K ([a1 K, a2 K, a3 K, S ⬝ P ⬝ K, a1 (Q ⬝ K), a2 (Q ⬝ K), a3 (Q ⬝ K)] ++ l)) := by
  obtain ⟨l, hl, h⟩ := countdown j K
  refine ⟨l, hl, ?_⟩
  have := h.trans ((call K).apps l)
  rwa [← List.foldl_append] at this

/-- **The machine with a free continuation.**  For ANY place list `ds` and ANY term `W`: `R (Cnt ds W)` puts `W` at
the head after `16 · val ds - 2 |ds| + 13` head steps, on `10 · val ds + 8 - |ds|` arguments. -/
theorem machine (ds : List Nat) (W : Term) : ∃ n k, n + 2 * ds.length = 16 * val ds + 13 ∧
    k + ds.length = 10 * val ds + 8 ∧ To n k (R ⬝ Cnt ds W) W := by
  obtain ⟨ks, h, -, hc, hj⟩ := chain_any ds W
  have h0 : To 2 1 (R ⬝ Cnt ds W) (Y ⬝ (Q ⬝ Cnt ds W)) := ⟨[Cnt ds W ⬝ (Q ⬝ Cnt ds W)], rfl, R_rule _⟩
  exact ⟨_, _, by omega, by omega, (h0.trans (chain_run h)).trans (zero_calls W)⟩

/-- `machine` at `ds = [0]`, from the round theorems: 27 steps, 17 arguments -/
theorem machine_at0 (W : Term) : To 27 17 (R ⬝ Cnt [0] W) W :=
  ((show To 2 1 (R ⬝ Cnt [0] W) (Y ⬝ (Q ⬝ Cnt [0] W)) from ⟨[_], rfl, R_rule _⟩).trans (borrow 0 W)).trans
    (zero_calls W)

/-- sequence: the base `R X'` at zero starts the count `X'` (13 steps) -/
theorem seq (X' : Term) : To 13 8 (Y ⬝ (Q ⬝ (R ⬝ X'))) (Y ⬝ (Q ⬝ X')) :=
  round_of ⟨[X' ⬝ (Q ⬝ X')], rfl, R_rule X'⟩

/-- the fourth argument of the base, `S P W`, called on `x`: the caller on `W x` (not on `Q (W x)`) -/
theorem b4_rule (W x : Term) : Hd 2 (S ⬝ P ⬝ W ⬝ x) (Y ⬝ (W ⬝ x) ⬝ (x ⬝ (W ⬝ x))) := .of_runH rfl
/-- the fifth argument of the base, `S (Q W)`, called on `x y`: the zero call of `W` again, on the same first four
arguments -/
theorem b5_rule (W x y : Term) :
    Hd 7 (S ⬝ (Q ⬝ W) ⬝ x ⬝ y) (on W [a1 W, a2 W, a3 W, S ⬝ P ⬝ W, y, x ⬝ y]) := .of_runH rfl

/-! ## Bases and places with free slots -/

/-- the first slot of a place is free and thrown away: `E j x` is a place of weight `2^j` for ANY `x` -/
theorem place_E (j : Nat) (x W : Term) :
    To (14 + 2 * j) (j + 9) (Y ⬝ (Q ⬝ (E j ⬝ x ⬝ W))) (Y ⬝ (Q ⬝ full j W)) :=
  (round_of (descend j x W)).cast (by omega) (by omega)

/-- a place that also applies a freely chosen `g` to its rest: `S (E j) g` over `W` becomes `full j (g W)` -/
theorem wrap_layer (j : Nat) (g W : Term) :
    To (15 + 2 * j) (j + 9) (Y ⬝ (Q ⬝ (S ⬝ E j ⬝ g ⬝ W))) (Y ⬝ (Q ⬝ full j (g ⬝ W))) := by
  have h1 : To 1 0 (S ⬝ E j ⬝ g ⬝ W) (E j ⬝ W ⬝ (g ⬝ W)) := ⟨[], rfl, .of_runH rfl⟩
  exact (round_of (h1.trans (descend j W (g ⬝ W)))).cast (by omega) (by omega)

/-- the same term as a base: at zero it loads `full j (g (S base))`; `reloadO` is the case `g = pd j` -/
theorem reload_g (j : Nat) (g : Term) :
    To (15 + 2 * j) (j + 8) (Y ⬝ (Q ⬝ (S ⬝ E j ⬝ g))) (Y ⬝ (Q ⬝ full j (g ⬝ (S ⬝ (S ⬝ E j ⬝ g))))) := by
  have h1 : To 11 6 (Y ⬝ (Q ⬝ (S ⬝ E j ⬝ g))) (S ⬝ E j ⬝ g ⬝ a1 (S ⬝ E j ⬝ g)) := ⟨_, rfl, call _⟩
  have h2 : To 1 0 (S ⬝ E j ⬝ g ⬝ a1 (S ⬝ E j ⬝ g)) (E j ⬝ a1 (S ⬝ E j ⬝ g) ⬝ (g ⬝ a1 (S ⬝ E j ⬝ g))) :=
    ⟨[], rfl, .of_runH rfl⟩
  exact ((h1.trans h2).trans (descend j _ _)).cast (by omega) (by omega)

/-! ## A reloading base (not periodic)

`again j g p 0 = S (S (S (S (E j) g))) p`, `again j g p (n+1) = S (again j g p n) (p (S (again j g p n)))`.  At zero
the base `again … n` loads `full j (g (again … (n+1)))`: the same places `j` and the same extra layer `g` each time.
The time grows by one step per reload and the base doubles as a tree (`again_leaves`).  `p` stands in a slot that is
thrown away. -/

/-- the reloading base -/
def again (j : Nat) (g p : Term) : Nat → Term
  | 0 => S ⬝ (S ⬝ (S ⬝ (S ⬝ E j ⬝ g))) ⬝ p
  | n + 1 => S ⬝ again j g p n ⬝ (p ⬝ (S ⬝ again j g p n))

theorem again0_rule (e g p x : Term) :
    Hd 4 (S ⬝ (S ⬝ (S ⬝ (S ⬝ e ⬝ g))) ⬝ p ⬝ x)
      (e ⬝ (x ⬝ (p ⬝ x)) ⬝ (g ⬝ (x ⬝ (p ⬝ x))) ⬝ (p ⬝ x ⬝ (x ⬝ (p ⬝ x)))) := .of_runH rfl

theorem again_head (j : Nat) (g p : Term) : ∀ (n : Nat) (x : Term),
    To (n + 4) (n + 1) (again j g p n ⬝ x) (E j ⬝ (x ⬝ (p ⬝ x)) ⬝ (g ⬝ (x ⬝ (p ⬝ x))))
  | 0, x => ⟨[_], rfl, again0_rule (E j) g p x⟩
  | n + 1, x => by
    have h1 : To 1 1 (again j g p (n + 1) ⬝ x) (again j g p n ⬝ x) :=
      ⟨[p ⬝ (S ⬝ again j g p n) ⬝ x], rfl, S_step _ _ _⟩
    exact (h1.trans (again_head j g p n x)).cast (by omega) (by omega)

/-- zero at the reloading base: `18 + 2 j + n` steps to the same places over the next base -/
theorem again_reload (j : Nat) (g p : Term) (n : Nat) :
    To (18 + 2 * j + n) (j + n + 9) (Y ⬝ (Q ⬝ again j g p n)) (Y ⬝ (Q ⬝ full j (g ⬝ again j g p (n + 1)))) := by
  have h1 : To 11 6 (Y ⬝ (Q ⬝ again j g p n)) (again j g p n ⬝ a1 (again j g p n)) := ⟨_, rfl, call _⟩
  have h2 := again_head j g p n (a1 (again j g p n))
  exact ((h1.trans h2).trans (descend j _ (g ⬝ again j g p (n + 1)))).cast (by omega) (by omega)

/-- one reload with the extra layer `pd i`: the count `2^j - 1 + 2^i` is loaded and counted down, base to base;
reload `n` takes exactly `16 (2^j + 2^i) + n` steps (one more each time). -/
theorem again_round (j i : Nat) (p : Term) (n : Nat) : ∃ s k, s = 16 * (2 ^ j + 2 ^ i) + n ∧
    To s k (Y ⬝ (Q ⬝ again j (pd i) p n)) (Y ⬝ (Q ⬝ again j (pd i) p (n + 1))) := by
  have h1 := again_reload j (pd i) p n
  have h2 := countdown j (pd i ⬝ again j (pd i) p (n + 1))
  have h3 := borrow i (again j (pd i) p (n + 1))
  have h4 := countdown i (again j (pd i) p (n + 1))
  refine ⟨_, _, ?_, ((h1.trans h2).trans h3).trans h4⟩
  have := ruler_cost j; have := ruler_cost i
  omega

/-- the reloading base is reached again for every `n` (arrivals only) -/
theorem again_runs (j i : Nat) (p : Term) :
    ∀ n : Nat, ∃ s k, To s k (Y ⬝ (Q ⬝ again j (pd i) p 0)) (Y ⬝ (Q ⬝ again j (pd i) p n))
  | 0 => ⟨_, _, .refl _⟩
  | n + 1 => by
    obtain ⟨s, k, h⟩ := again_runs j i p n
    obtain ⟨s', k', -, h'⟩ := again_round j i p n
    exact ⟨_, _, h.trans h'⟩

/-- the reloading base doubles in size as a tree -/
theorem again_leaves (j : Nat) (g p : Term) (n : Nat) :
    PureSBasics.leaves (again j g p (n + 1)) = 2 * PureSBasics.leaves (again j g p n) + PureSBasics.leaves p + 2 := by
  simp only [again, PureSBasics.leaves]; omega

/-! ## The orbit of `T0` -/

/-- base `E j`: reload, count down `2^j - 1`, arrive at the base `O j` -/
theorem cycleE (j : Nat) :
    To (14 + 2 * j + cost (ruler j)) (junk (ruler j) + (j + 7)) (Y ⬝ (Q ⬝ E j)) (Y ⬝ (Q ⬝ O j)) :=
  (reloadE j).trans (countdown j (O j))

/-- base `O j`: reload, count down `2^(j+1) - 1`, arrive at the base `E (j+1)` -/
theorem cycleO (j : Nat) :
    To (15 + 2 * j + cost (ruler (j + 1))) (junk (ruler (j + 1)) + (j + 8)) (Y ⬝ (Q ⬝ O j))
      (Y ⬝ (Q ⬝ E (j + 1))) :=
  (reloadO j).trans (countdown (j + 1) (E (j + 1)))

/-- base to base, exact: `Y (Q (E j)) ⇒ Y (Q (E (j+1)))` in `48 · 2^j - 5` steps -/
theorem up_round (j : Nat) : ∃ n k, n + 5 = 48 * 2 ^ j ∧ To n k (Y ⬝ (Q ⬝ E j)) (Y ⬝ (Q ⬝ E (j + 1))) := by
  refine ⟨_, _, ?_, (cycleE j).trans (cycleO j)⟩
  have := ruler_cost j; have := ruler_cost (j + 1)
  simp only [Nat.pow_succ] at *; omega

/-- the start: 32 steps from `T0` to the first state, 13 trailing arguments -/
theorem start : To 32 13 T0 (Y ⬝ (Q ⬝ E 0)) :=
  ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _], rfl, .of_runH rfl⟩

/-- **The orbit, timed.**  `T0` reaches the state of the base `E j` at step `48 · 2^j - 5 j - 16`. -/
theorem orbit_time : ∀ j : Nat, ∃ n k, n + 5 * j + 16 = 48 * 2 ^ j ∧ To n k T0 (Y ⬝ (Q ⬝ E j))
  | 0 => ⟨_, _, rfl, start⟩
  | j + 1 => by
    obtain ⟨n, k, e, h⟩ := orbit_time j
    refine ⟨_, _, ?_, (h.trans (cycleE j)).trans (cycleO j)⟩
    have := ruler_cost j; have := ruler_cost (j + 1)
    simp only [Nat.pow_succ] at *; omega

/-- **Endless.**  For every `m` the `m`-th iterate of the head step from `T0` exists and is S-headed. -/
theorem endless (m : Nat) : ∃ v, _root_.iter m T0 = some v ∧ ParityReader.hdS v = true := by
  obtain ⟨n, k, e, l, -, h⟩ := orbit_time (m + 1)
  have := Nat.lt_two_pow_self (n := m + 1)
  exact h.iter.2 m (by omega)

/-! ### Pins: a `To` from `T0` is a value of its head run -/

/-- drop `k` trailing arguments -/
def strip : Nat → Term → Term
  | k + 1, .app f _ => strip k f
  | _, t => t

/-- the term after `n` head steps from `T0`, without its last `k` arguments -/
def at_ (n k : Nat) : Option Term := (runH n T0).map (strip k)

theorem runH_of_Hd : ∀ {n : Nat} {a b : Term}, Hd n a b → runH n a = some b := by
  intro n a b h
  induction h with
  | refl _ => rfl
  | step h1 h2 _ ih => simp only [runH, h2, h1, if_true, Option.bind_some]; exact ih

theorem strip_add : ∀ (l : List Term) (h : Term) (m : Nat), strip (l.length + m) (on h l) = strip m h
  | [], h, m => by show strip (0 + m) h = strip m h; rw [Nat.zero_add]
  | a :: l, h, m => by
    have := strip_add l (h ⬝ a) (m + 1)
    show strip ((l.length + 1) + m) (on (h ⬝ a) l) = strip m h
    rw [show l.length + 1 + m = l.length + (m + 1) by omega, this]; rfl

theorem strip_on (l : List Term) (h : Term) : strip l.length (on h l) = h := by
  have := strip_add l h 0
  rw [Nat.add_zero] at this; rw [this]; cases h <;> rfl

theorem at_of_To {n k : Nat} {h : Term} (H : To n k T0 h) : at_ n k = some h := by
  obtain ⟨l, rfl, H⟩ := H
  simp only [at_, runH_of_Hd H, Option.map_some, strip_on]

/-- round boundaries of the run from `T0`, derived from the round theorems -/
theorem bnd46 : at_ 46 20 = some (Y ⬝ (Q ⬝ O 0)) := at_of_To (start.trans (reloadE 0))
theorem bnd61 : at_ 61 28 = some (Y ⬝ (Q ⬝ (pd 0 ⬝ E 1))) := at_of_To ((start.trans (reloadE 0)).trans (reloadO 0))
theorem bnd75 : at_ 75 37 = some (Y ⬝ (Q ⬝ E 1)) := at_of_To ((start.trans (cycleE 0)).trans (cycleO 0))
theorem bnd152 : at_ 152 82 = some (Y ⬝ (Q ⬝ (pd 0 ⬝ E 2))) :=
  at_of_To ((((((((start.trans (reloadE 0)).trans (reloadO 0)).trans (borrow 0 (E 1))).trans (reloadE 1)).trans
    (borrow 0 (O 1))).trans (reloadO 1)).trans (borrow 0 (pd 1 ⬝ E 2))).trans (borrow 1 (E 2)))
theorem bnd184 : at_ 184 100 = some (Y ⬝ (Q ⬝ (pd 0 ⬝ (pd 1 ⬝ O 2)))) :=
  at_of_To (((((start.trans (cycleE 0)).trans (cycleO 0)).trans (cycleE 1)).trans (cycleO 1)).trans (reloadE 2))

/-- closed pin, kernel evaluation of the one run from `T0` (independent of the round theorems) -/
theorem pin32 : at_ 32 13 = some (Y ⬝ (Q ⬝ E 0)) := by decide
/-- closed pin: the second boundary -/
theorem pin46 : at_ 46 20 = some (Y ⬝ (Q ⬝ O 0)) := by decide
/-- negative control: one step later the same state is not there -/
theorem pin47_off : at_ 47 20 ≠ some (Y ⬝ (Q ⬝ O 0)) := by decide

/-- closed pin of `machine` at `ds = [0]` with base `K`: 27 steps, 17 arguments -/
theorem machine_pin : (runH 27 (R ⬝ Cnt [0] K)).map (strip 17) = some K := by decide
/-- negative control: not after 26 steps -/
theorem machine_pin_26 : (runH 26 (R ⬝ Cnt [0] K)).map (strip 17) ≠ some K := by decide
/-- negative control: not on 16 arguments -/
theorem machine_pin_16 : (runH 27 (R ⬝ Cnt [0] K)).map (strip 16) ≠ some K := by decide

/-! ## Sizes -/

open PureSBasics in
/-- place `j` has `(57 · 3^j - 3) / 2` leaves: the count is not compact as a tree -/
theorem E_leaves : ∀ j, 2 * leaves (E j) + 3 = 57 * 3 ^ j
  | 0 => by decide
  | j + 1 => by
    have := E_leaves j
    show 2 * (leaves S + (leaves S + leaves (E j) + (leaves (E j) + (leaves S + leaves (E j))))) + 3 = _
    simp only [leaves, Nat.pow_succ]; omega

theorem leaves_fixed : PureSBasics.leaves T0 = 9 ∧ PureSBasics.leaves Y = 7 ∧ PureSBasics.leaves Q = 17 ∧
    PureSBasics.leaves R = 26 := by decide

/-- the unary unit `pd 0` is one fixed term of 55 leaves -/
theorem pd0_leaves : PureSBasics.leaves (pd 0) = 55 := by decide

/-- a base of the orbit is not a layer -/
theorem E_ne_layer (j k : Nat) (W : Term) : E j ≠ pd k ⬝ W := by
  cases j <;> (intro h; injection h with h1 h2; cases k <;> cases h1)
theorem O_ne_layer (j k : Nat) (W : Term) : O j ≠ pd k ⬝ W := by
  intro h; injection h with h1 h2; injection h1 with h3 h4; cases k <;> cases h3

/-! ## Bodies -/

/-- a body: `E k x` (any `x`) loads the count `2^k - 1` on top of the new count and counts it down -/
theorem body_inner (k : Nat) (x X : Term) :
    To (2 * k + 3 + cost (ruler k)) (junk (ruler k) + (k + 2)) (E k ⬝ x ⬝ X) (Y ⬝ (Q ⬝ X)) :=
  (descend k x X).trans (countdown k X)

/-- **Nested loops.**  Outer count `2^j - 1` in places over the bottom `E k x`; every outer round runs an inner
countdown of `2^k - 1` rounds; then the state of `W`. -/
theorem nested (k j : Nat) (x W : Term) :
    To (costg (2 * k + 3 + cost (ruler k)) (ruler j)) (junkg (junk (ruler k) + (k + 2)) (ruler j))
      (Y ⬝ (Q ⬝ fullg (E k ⬝ x) j W)) (Y ⬝ (Q ⬝ W)) :=
  countdown_g (E k ⬝ x) _ _ (body_inner k x) j W

/-- exact time of the nested loop: `(16 · 2^k + 1)(2^j - 1) - 2 j` -/
theorem nested_steps (k j : Nat) :
    costg (2 * k + 3 + cost (ruler k)) (ruler j) + 2 * j + (16 * 2 ^ k + 1) = (16 * 2 ^ k + 1) * 2 ^ j := by
  have h := ruler_costg (2 * k + 3 + cost (ruler k)) j
  have e : 2 * k + 3 + cost (ruler k) + 14 = 16 * 2 ^ k + 1 := by have := ruler_cost k; omega
  rw [e] at h; exact h

/-! ## A different state format: the unary passenger (no `Q`)

State `Y (count t)`: the count is called on the passenger `t`.  `lay x = S (S (S P x))`.  One round removes a layer
and gives the passenger ONE MORE ARGUMENT.  The count is a prepaid unary tower of `lay` layers.  The passenger is
never read (`ticks_unread`). -/

/-- one layer of the unary tower -/
def lay (x : Term) : Term := S ⬝ (S ⬝ (S ⬝ P ⬝ x))

theorem tick (x t : Term) :
    Hd 9 (Y ⬝ (lay x ⬝ t))
      (on (Y ⬝ (x ⬝ (t ⬝ a1 (lay x ⬝ t))))
        [t ⬝ a1 (lay x ⬝ t) ⬝ (x ⬝ (t ⬝ a1 (lay x ⬝ t))), a1 (lay x ⬝ t) ⬝ (t ⬝ a1 (lay x ⬝ t)),
          a2 (lay x ⬝ t), a3 (lay x ⬝ t)]) := .of_runH rfl

def layN : Nat → Term → Term
  | 0, x => x
  | n + 1, x => lay (layN n x)

/-- `n` rounds: the passenger has exactly `n` more arguments, and it is still inside the state -/
theorem ticks : ∀ (n : Nat) (x t : Term), ∃ l : List Term, l.length = n ∧
    To (9 * n) (4 * n) (Y ⬝ (layN n x ⬝ t)) (Y ⬝ (x ⬝ on t l))
  | 0, x, t => ⟨[], rfl, .refl _⟩
  | n + 1, x, t => by
    obtain ⟨l, hl, h⟩ := ticks n x (t ⬝ a1 (lay (layN n x) ⬝ t))
    have h1 : To 9 4 (Y ⬝ (layN (n + 1) x ⬝ t)) (Y ⬝ (layN n x ⬝ (t ⬝ a1 (lay (layN n x) ⬝ t)))) :=
      ⟨_, rfl, tick (layN n x) t⟩
    exact ⟨a1 (lay (layN n x) ⬝ t) :: l, by simp [hl], (h1.trans h).cast (by omega) (by omega)⟩

/-- the passenger is not read: started with `k₀` arguments it ends with `k₀ + n` -/
theorem ticks_unread (n : Nat) (x t : Term) (l0 : List Term) : ∃ l : List Term, l.length = n ∧
    To (9 * n) (4 * n) (Y ⬝ (layN n x ⬝ on t l0)) (Y ⬝ (x ⬝ on t (l0 ++ l))) := by
  obtain ⟨l, hl, h⟩ := ticks n x (on t l0)
  refine ⟨l, hl, ?_⟩
  have e : on t (l0 ++ l) = on (on t l0) l := List.foldl_append ..
  rw [e]; exact h

theorem finish (τ : Term) :
    Hd 6 (Y ⬝ (S ⬝ τ)) (on τ [a2 (S ⬝ τ), a1 (S ⬝ τ) ⬝ a2 (S ⬝ τ), a3 (S ⬝ τ)]) := .of_runH rfl

/-- with the base `S`: after `9 n + 6` steps the passenger `t` is at the head on exactly `n + 3` arguments (then
`4 n` older ones) -/
theorem unary_out (n : Nat) (t : Term) : ∃ l : List Term, l.length = n + 3 ∧
    To (9 * n + 6) (4 * n) (Y ⬝ (layN n S ⬝ t)) (on t l) := by
  obtain ⟨l, hl, h⟩ := ticks n S t
  refine ⟨l ++ [a2 (S ⬝ on t l), a1 (S ⬝ on t l) ⬝ a2 (S ⬝ on t l), a3 (S ⬝ on t l)], by simp [hl], ?_⟩
  have h2 : To 6 0 (Y ⬝ (S ⬝ on t l))
      (on t (l ++ [a2 (S ⬝ on t l), a1 (S ⬝ on t l) ⬝ a2 (S ⬝ on t l), a3 (S ⬝ on t l)])) := by
    refine ⟨[], rfl, ?_⟩
    have := finish (on t l)
    simp only [on, List.foldl_append] at this ⊢
    exact this
  exact (h.trans h2).cast (by omega) (by omega)

end BorrowCounter
