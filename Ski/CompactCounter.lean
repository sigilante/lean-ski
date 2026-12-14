import Ski.BorrowCounter
open Term
open SteeredLoop (on)

/-!
# CompactCounter: places of linear size for the borrow counter, and a closed endless orbit with compact counts

Head reduction only; every fixed part is a pure S-term.  Built on `BorrowCounter` (same caller `Y`, same `Q`, same
loader `R`, same `To`, `val`, `ruler`, `below`).

THE PART.  `V = S (S S)` (3 leaves): `V a b c ⇒³ a b c` (one argument of junk behind).  `M = V V` (6 leaves):
`M D x ⇒⁶ D x (D (V D) x)`: the term `D` is used TWICE at run time, once on `x` and once inside the second argument.
Hence `S (M D) x W ⇒⁷ D W (D (V D) W)` (`dbl_rule`): if `D` on (slot, rest) runs a count over its rest, then
`S (M D)` runs it twice.  The doubling costs 7 leaves, where the place recursion of `BorrowCounter`
(`Eg ρ (j+1) = S (S (Eg ρ j) (Eg ρ j (S (Eg ρ j))))`) costs three copies.

Places over a level-0 term `D0`: `Kd D0 0 = D0`, `Kd D0 (j+1) = S (M (Kd D0 j))`; layer `pl D0 j = Kd D0 j (V (Kd D0 j))`;
`fulld D0 j W = pl 0 (pl 1 (… (pl (j-1) W)))`; counts `Cd D0 ds W` for any list of places.

WHAT IS PROVED.
 (i) The doubling part: `V_rule`, `M_rule`, `dbl_rule`.
 (ii) Places over any level-0 term: `descend_d` (`Kd D0 j x y ⇒^(7j) D0 s (fulld D0 j y)` for some slot `s`, on `2j`
     arguments); `chain_ruler_d`, `chain_rds`, `rds_length`, `rds_cost`, `rds_junk`, `chain_run_d`.
 (iii) FORMAT 1 (the caller and state `Y (Q X)` of `BorrowCounter`; `D0 = S R`, places `Kc`, layers `pc`): `borrow_c`
     (`Y (Q (pc j W)) ⇒^(14+7j) Y (Q (fullc j W))`, `9 + 2j` new arguments), `place_c` (any slot), `borrow_cc`,
     `chain_c` and `machine_c` (ANY place list: exactly `val ds` borrow rounds; `R (Cc ds W)` puts `W` at the head after
     `21·val ds + 13 − 7|ds|` steps on `11·val ds + 8 − 2|ds|` arguments), `round_calls_c` (general bottom `ρ`,
     `D0 = S ρ`), `reload_c`.  Sizes: `Kc_leaves` (`27 + 7j`), `pc_leaves` (`57 + 14j`), `Cc_leaves`, `fullc_leaves`
     (`leaves W + 57j + 14 tri j`, with `tri_sq`), against `pd_leaves` (`leaves (pd j) + 2 = 57·3^j`).  Composed:
     `headline_full` (the full count `fullc j W`, of value `2^j − 1`, runs `2^j − 1` rounds and has
     `leaves W + 7j² + 50j` leaves) and `headline_single` (the single place `Cc [j] W` runs `2^j` rounds and has
     `leaves W + 57 + 14j` leaves).  Purity: `pure_Kc`.
 (iv) FORMAT 2 (state `Y (Q (M X))`: every count carries one `M` on top; `D0 = X0 = S (S (S R) M)`, places `Xo`):
     `zero_x` (the base is called), `borrow_x` (`22 + 7j` steps, `12 + 2j` arguments), `reload_x` (the base `Xo i` at
     zero loads all places below `i + 1` over the base `Xo (i+1)`), `chain_x`, `machine_x`, `cycle_x`, `orbit_x` (from
     the closed state `Y (Q (M X0))` the state of the base `Xo i` comes at step `58·2^i − 14i − 58`), `endless_x`,
     `Xo_leaves` (`35 + 7i`), `start_leaves` (65 leaves), `pure_start`, `pure_Xo`, `Xo_ne_layer`.
 (v) Closed pins, evaluated by the kernel and independent of the round theorems: `pin_borrow_c1`, `pin_reload_x0`,
     with negative controls `pin_borrow_c1_off` (one step fewer), `pin_reload_x0_off` (one argument fewer),
     `pin_reload_x0_early` (one step fewer).
 (vi) Units that call an argument: `redirect`, `calls_first`, `calls_second`.

WHAT "COMPACT" MEANS AND DOES NOT.
 * It counts the tree leaves of the COUNT SUBTERM `X` of a state `Y (Q X)` (or `Y (Q (M X))`) at round boundaries,
   and of the start term.  The running term is not compact: every round leaves `9 + 2k` (format 2: `12 + 2k`)
   trailing arguments that head reduction never drops (`11·val ds − 2|ds|` in all, `chain_c`), and the call's
   arguments carry copies of the count (`call`).  The whole term grows at least linearly in the number of rounds.
 * That every boundary count has the form `Cc ds′ W` holds by construction of the chains (`chain_rds`,
   `chain_ruler_d`) and is not a separate theorem.
 * A "round" is a chain segment: the segment between two states that the chain theorems name.  That no other term of
   the form `Y (Q _) …` is at the head inside a segment is by inspection (the same standard as
   `BorrowCounter.chain_any`).

AS IN `BorrowCounter`.
 * The caller only calls (`call`).  The decrement is in the place terms, which are part of the datum.  The test is a
   dispatch by running the count, and it consumes; nothing inspects a count.
 * Sortedness is used by no theorem; place lists are multisets of weights `2^k`.
 * No input is compared with the count; there is no second count and no increment joined to a test.  No claim about
   universality.
 * The orbit of format 2 has no input and no exit; it grows by one place per reload, without control.
 * In `reload_c` the next base is `Kc (j+1)`, whose own reload (through `a2`) leaves the compact family; only the
   format-2 orbit is closed in compact terms.

PRIOR ART IN THIS LIBRARY.  `ParityStack.loop_count`: exponentially many runs from a program of linear size, in a
bounded setting (every program there ends).  `BorrowCounter`: the same counter, with places that are compact as
shared graphs but have about `3^j` leaves as trees (`E_leaves`).

NEW HERE.  Tree-compact places for that caller (`27 + 7j` leaves), keeping the free base, arbitrary place lists and
exact step and argument counts; a closed endless orbit that loads one more place at every reload, with bases of
`35 + 7i` leaves.

AFTER REVIEW (statement fidelity, mechanical check, hand recount).  Every result elaborates, no `sorry`, no
`native_decide`; axioms `propext` and `Quot.sound` only.  `decide` only on closed leaf counts, `pc_zero_ne` and the
pins; the pins evaluate `runH` and use no round theorem.  Hand recount agrees: `V_rule` 3, `M_rule` 6, `dbl_rule` 7,
`land` 3, `land_x` 5, `zero_x` 17 on 9 arguments, `borrow_c` at j = 1 21 steps on 11 arguments (= `pin_borrow_c1`),
`borrow_x` at j = 0 22 on 12, `reload_x` at i = 0 22 on 10 (= `pin_reload_x0`); `orbit_x` at i = 0, 1, 2: 0, 44,
146; sizes `S R` 27, `X0` 35, start 65, `fullc` at j = 0, 1, 2: |W|, |W| + 57, |W| + 128.  The decrement is the
library's (`borrow_cc` with `BorrowCounter.val_borrow`; same `val`, `below`).  Readings fixed in review: "compact"
is the tree-leaf count of the count subterm at a round boundary and of the start, not of the head term, which keeps
every round's `9 + 2k` (format 2: `12 + 2k`) trailing arguments, `11·val ds − 2|ds|` in all; that every boundary
count has the form `Cc ds′ W` is by construction of `chain_rds`, not a theorem; a single place already gives `2^j`
rounds from `|W| + 57 + 14j` leaves (`headline_single`); the full count is `|W| + 7j² + 50j` (`headline_full`).
Purity of the start and of all places: `pure_start`, `pure_Xo`, `pure_Kc` (no axioms).  `orbit_x` says the state is
reached at that step of the deterministic run, not that it is reached there first.  `ForLoop.passenger_law` says,
for `K`, that at its first call its first argument contains `K` or is headed by the term behind it; read for a pure
called term `t` (a transfer by hand, not a theorem here), it excludes at `t`'s first call a unit `u r t` that puts `t`
at the head on a `t`-free term built from `r`.  `calls_first` and `calls_second` are one instance of each branch.
-/

namespace CompactCounter
open ParityStack (Hd runH)
open BorrowCounter

/-! ## The doubling part -/

/-- `V a b c ⇒³ a b c`, with one argument of junk behind -/
def V : Term := S ⬝ (S ⬝ S)
/-- `M D x ⇒⁶ D x (D (V D) x)`: `D` is used twice at run time -/
def M : Term := V ⬝ V

theorem V_rule (a b c : Term) : Hd 3 (V ⬝ a ⬝ b ⬝ c) (a ⬝ b ⬝ c ⬝ (b ⬝ (a ⬝ b) ⬝ c)) := .of_runH rfl

theorem M_rule (D x : Term) :
    Hd 6 (M ⬝ D ⬝ x) (D ⬝ x ⬝ (D ⬝ (V ⬝ D) ⬝ x) ⬝ (x ⬝ (D ⬝ x) ⬝ (D ⬝ (V ⬝ D) ⬝ x))) := .of_runH rfl

/-- **The doubling.**  `S (M D)` on (slot, rest): `D` on (slot `W`, rest `D (V D) W`). -/
theorem dbl_rule (D x W : Term) :
    Hd 7 (S ⬝ (M ⬝ D) ⬝ x ⬝ W)
      (on (D ⬝ W ⬝ (D ⬝ (V ⬝ D) ⬝ W)) [W ⬝ (D ⬝ W) ⬝ (D ⬝ (V ⬝ D) ⬝ W), x ⬝ W]) := .of_runH rfl

/-! ## Places over any level-0 term -/

/-- the compact place `j` over the level-0 term `D0` -/
def Kd (D0 : Term) : Nat → Term
  | 0 => D0
  | j + 1 => S ⬝ (M ⬝ Kd D0 j)
/-- the layer of place `j` -/
def pl (D0 : Term) (j : Nat) : Term := Kd D0 j ⬝ (V ⬝ Kd D0 j)
/-- all places below `j` over `W` -/
def fulld (D0 : Term) : Nat → Term → Term
  | 0, W => W
  | j + 1, W => fulld D0 j (pl D0 j ⬝ W)

/-- **The descent.**  `Kd D0 j` on two arguments walks down in `7 j` steps and calls `D0` on some slot and on all
places below `j` over the second argument. -/
theorem descend_d (D0 : Term) : ∀ (j : Nat) (x y : Term),
    ∃ s, To (7 * j) (2 * j) (Kd D0 j ⬝ x ⬝ y) (D0 ⬝ s ⬝ fulld D0 j y)
  | 0, x, y => ⟨x, .refl _⟩
  | j + 1, x, y => by
    have h1 : To 7 2 (Kd D0 (j + 1) ⬝ x ⬝ y) (Kd D0 j ⬝ y ⬝ (pl D0 j ⬝ y)) := ⟨_, rfl, dbl_rule (Kd D0 j) x y⟩
    obtain ⟨s, h2⟩ := descend_d D0 j y (pl D0 j ⬝ y)
    exact ⟨s, (h1.trans h2).cast (by omega) (by omega)⟩

/-- counts as lists of places (outermost first), any list -/
def Cd (D0 : Term) (ds : List Nat) (W : Term) : Term := ds.foldr (fun k X => pl D0 k ⬝ X) W

theorem Cd_append (D0 : Term) (ds ds' : List Nat) (W : Term) : Cd D0 (ds ++ ds') W = Cd D0 ds (Cd D0 ds' W) := by
  rw [Cd, Cd, Cd, List.foldr_append]

theorem fulld_eq (D0 : Term) : ∀ (j : Nat) (W : Term), fulld D0 j W = Cd D0 (below j) W
  | 0, _ => rfl
  | j + 1, W => by
    show fulld D0 j (pl D0 j ⬝ W) = Cd D0 (below j ++ [j]) W
    rw [fulld_eq D0 j, Cd_append]; rfl

/-- a sequence of borrow rounds with the given places -/
inductive ChainD (D0 : Term) : List Nat → Term → Term → Prop
  | nil (X : Term) : ChainD D0 [] X X
  | borrow (k : Nat) (W : Term) {ks : List Nat} {X' : Term} :
      ChainD D0 ks (fulld D0 k W) X' → ChainD D0 (k :: ks) (pl D0 k ⬝ W) X'

theorem ChainD.append {D0 : Term} {ks ks' : List Nat} {X X' X'' : Term} (h : ChainD D0 ks X X')
    (h' : ChainD D0 ks' X' X'') : ChainD D0 (ks ++ ks') X X'' := by
  induction h with
  | nil _ => exact h'
  | borrow k W _ ih => exact .borrow k W (ih h')

theorem chain_ruler_d (D0 : Term) : ∀ (j : Nat) (W : Term), ChainD D0 (ruler j) (fulld D0 j W) W
  | 0, W => .nil W
  | j + 1, W => (chain_ruler_d D0 j (pl D0 j ⬝ W)).append (.borrow j W (chain_ruler_d D0 j W))

/-- the places of the rounds from the count `ds`: for each place `k`, a borrow at `k` and then `ruler k` -/
def rds : List Nat → List Nat
  | [] => []
  | k :: ds => k :: (ruler k ++ rds ds)

theorem chain_rds (D0 : Term) : ∀ (ds : List Nat) (W : Term), ChainD D0 (rds ds) (Cd D0 ds W) W
  | [], W => .nil W
  | k :: ds, W => .borrow k (Cd D0 ds W) ((chain_ruler_d D0 k (Cd D0 ds W)).append (chain_rds D0 ds W))

/-- the number of rounds is the value of the list -/
theorem rds_length : ∀ ds : List Nat, (rds ds).length = val ds
  | [] => rfl
  | k :: ds => by
    have := ruler_length k
    simp only [rds, List.length_cons, List.length_append, val, rds_length ds]; omega

/-- steps of a chain when a borrow at place `k` takes `c0 + 7 k` steps -/
def costd (c0 : Nat) : List Nat → Nat
  | [] => 0
  | k :: ks => (c0 + 7 * k) + costd c0 ks
/-- new trailing arguments when a borrow at place `k` leaves `j0 + 2 k` -/
def junkd (j0 : Nat) : List Nat → Nat
  | [] => 0
  | k :: ks => (j0 + 2 * k) + junkd j0 ks

theorem costd_append (c0 : Nat) : ∀ (l r : List Nat), costd c0 (l ++ r) = costd c0 l + costd c0 r
  | [], r => by simp [costd]
  | k :: l, r => by simp only [List.cons_append, costd, costd_append c0 l r]; omega

theorem junkd_append (j0 : Nat) : ∀ (l r : List Nat), junkd j0 (l ++ r) = junkd j0 l + junkd j0 r
  | [], r => by simp [junkd]
  | k :: l, r => by simp only [List.cons_append, junkd, junkd_append j0 l r]; omega

/-- `costd c0 (ruler j) = (c0 + 7)(2^j − 1) − 7 j` -/
theorem ruler_costd (c0 : Nat) : ∀ j : Nat, costd c0 (ruler j) + 7 * j + (c0 + 7) = (c0 + 7) * 2 ^ j
  | 0 => by simp [ruler, costd]
  | j + 1 => by
    have := ruler_costd c0 j
    have e : (c0 + 7) * 2 ^ (j + 1) = (c0 + 7) * 2 ^ j + (c0 + 7) * 2 ^ j := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    simp only [ruler, costd_append, costd]; omega

/-- `junkd j0 (ruler j) = (j0 + 2)(2^j − 1) − 2 j` -/
theorem ruler_junkd (j0 : Nat) : ∀ j : Nat, junkd j0 (ruler j) + 2 * j + (j0 + 2) = (j0 + 2) * 2 ^ j
  | 0 => by simp [ruler, junkd]
  | j + 1 => by
    have := ruler_junkd j0 j
    have e : (j0 + 2) * 2 ^ (j + 1) = (j0 + 2) * 2 ^ j + (j0 + 2) * 2 ^ j := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    simp only [ruler, junkd_append, junkd]; omega

/-- `costd c0 (rds ds) = (c0 + 7) · val ds − 7 |ds|` -/
theorem rds_cost (c0 : Nat) : ∀ ds : List Nat, costd c0 (rds ds) + 7 * ds.length = (c0 + 7) * val ds
  | [] => by simp [rds, costd, val]
  | k :: ds => by
    have := rds_cost c0 ds
    have := ruler_costd c0 k
    have e : (c0 + 7) * (2 ^ k + val ds) = (c0 + 7) * 2 ^ k + (c0 + 7) * val ds := Nat.mul_add ..
    simp only [rds, costd, costd_append, List.length_cons, val]; omega

/-- `junkd j0 (rds ds) = (j0 + 2) · val ds − 2 |ds|` -/
theorem rds_junk (j0 : Nat) : ∀ ds : List Nat, junkd j0 (rds ds) + 2 * ds.length = (j0 + 2) * val ds
  | [] => by simp [rds, junkd, val]
  | k :: ds => by
    have := rds_junk j0 ds
    have := ruler_junkd j0 k
    have e : (j0 + 2) * (2 ^ k + val ds) = (j0 + 2) * 2 ^ k + (j0 + 2) * val ds := Nat.mul_add ..
    simp only [rds, junkd, junkd_append, List.length_cons, val]; omega

/-- a chain of rounds is a run, for ANY state format `St` in which the borrow at place `k` takes `c0 + 7 k` steps -/
theorem chain_run_d {D0 : Term} (St : Term → Term) (c0 j0 : Nat)
    (hb : ∀ (j : Nat) (W : Term), To (c0 + 7 * j) (j0 + 2 * j) (St (pl D0 j ⬝ W)) (St (fulld D0 j W)))
    {ks : List Nat} {X X' : Term} (h : ChainD D0 ks X X') : To (costd c0 ks) (junkd j0 ks) (St X) (St X') := by
  induction h with
  | nil _ => exact .refl _
  | borrow k W _ ih => exact ((hb k W).trans ih).cast rfl (by simp only [junkd]; omega)

/-! ## Format 1: the state `Y (Q X)`, level 0 `S R` -/

/-- the compact place `j` of the counter: `Kc 0 = S R = E 0`, `Kc (j+1) = S (M (Kc j))` -/
def Kc (j : Nat) : Term := Kd (S ⬝ R) j
/-- the compact layer of place `j` -/
def pc (j : Nat) : Term := pl (S ⬝ R) j
def fullc (j : Nat) (W : Term) : Term := fulld (S ⬝ R) j W
/-- the compact count with places `ds` over the base `W` -/
def Cc (ds : List Nat) (W : Term) : Term := Cd (S ⬝ R) ds W

theorem Kc_zero : Kc 0 = E 0 := rfl
theorem Kc_succ (j : Nat) : Kc (j + 1) = S ⬝ (M ⬝ Kc j) := rfl
theorem pc_eq (j : Nat) : pc j = Kc j ⬝ (V ⬝ Kc j) := rfl
theorem pc_zero_ne : pc 0 ≠ pd 0 := by decide

theorem land (s W : Term) : Hd 3 (S ⬝ R ⬝ s ⬝ W) (on (Y ⬝ (Q ⬝ W)) [W ⬝ (Q ⬝ W), s ⬝ W]) := .of_runH rfl

/-- the descent of the compact place: `7 j + 3` steps -/
theorem descend_c (j : Nat) (x y : Term) : To (7 * j + 3) (2 * j + 2) (Kc j ⬝ x ⬝ y) (Y ⬝ (Q ⬝ fullc j y)) := by
  obtain ⟨s, h⟩ := descend_d (S ⬝ R) j x y
  have h3 : To 3 2 (S ⬝ R ⬝ s ⬝ fulld (S ⬝ R) j y) (Y ⬝ (Q ⬝ fulld (S ⬝ R) j y)) := ⟨_, rfl, land s _⟩
  exact (h.trans h3).cast (by omega) (by omega)

/-- **BORROW, compact.**  The count `pc j W` becomes `fullc j W` in exactly `14 + 7 j` steps, with `9 + 2 j` new
trailing arguments. -/
theorem borrow_c (j : Nat) (W : Term) : To (14 + 7 * j) (9 + 2 * j) (Y ⬝ (Q ⬝ (pc j ⬝ W))) (Y ⬝ (Q ⬝ fullc j W)) := by
  have h1 : To 11 7 (Y ⬝ (Q ⬝ (pc j ⬝ W))) (pc j ⬝ W) := ⟨_, rfl, call _⟩
  exact (h1.trans (descend_c j (V ⬝ Kc j) W)).cast (by omega) (by omega)

/-- the slot of a compact place is free: `Kc j x` is a place of weight `2^j` for ANY `x` -/
theorem place_c (j : Nat) (x W : Term) :
    To (14 + 7 * j) (9 + 2 * j) (Y ⬝ (Q ⬝ (Kc j ⬝ x ⬝ W))) (Y ⬝ (Q ⬝ fullc j W)) :=
  (round_of (descend_c j x W)).cast (by omega) (by omega)

theorem fullc_eq (j : Nat) (W : Term) : fullc j W = Cc (below j) W := fulld_eq _ j W

/-- borrow on place lists; with `val_borrow` the value goes down by one -/
theorem borrow_cc (k : Nat) (ds : List Nat) (W : Term) :
    To (14 + 7 * k) (9 + 2 * k) (Y ⬝ (Q ⬝ Cc (k :: ds) W)) (Y ⬝ (Q ⬝ Cc (below k ++ ds) W)) := by
  have h := borrow_c k (Cc ds W)
  rw [fullc_eq] at h
  show To _ _ _ (Y ⬝ (Q ⬝ Cd (S ⬝ R) (below k ++ ds) W))
  rw [Cd_append]; exact h

/-- **Any place list, compact places.**  From `Cc ds W` the run is a chain of exactly `val ds` borrow rounds, of
`21 · val ds − 7 |ds|` steps, leaving `11 · val ds − 2 |ds|` new arguments, to the state of `W`. -/
theorem chain_c (ds : List Nat) (W : Term) : ∃ ks, ChainD (S ⬝ R) ks (Cc ds W) W ∧ ks.length = val ds ∧
    costd 14 ks + 7 * ds.length = 21 * val ds ∧ junkd 9 ks + 2 * ds.length = 11 * val ds ∧
    To (costd 14 ks) (junkd 9 ks) (Y ⬝ (Q ⬝ Cc ds W)) (Y ⬝ (Q ⬝ W)) :=
  ⟨rds ds, chain_rds _ ds W, rds_length ds, rds_cost 14 ds, rds_junk 9 ds,
    chain_run_d (fun X => Y ⬝ (Q ⬝ X)) 14 9 borrow_c (chain_rds _ ds W)⟩

/-- **The machine with compact places.**  For ANY place list `ds` and ANY term `W`: `R (Cc ds W)` puts `W` at the head
after `21 · val ds − 7 |ds| + 13` head steps, on `11 · val ds + 8 − 2 |ds|` arguments. -/
theorem machine_c (ds : List Nat) (W : Term) : ∃ n k, n + 7 * ds.length = 21 * val ds + 13 ∧
    k + 2 * ds.length = 11 * val ds + 8 ∧ To n k (R ⬝ Cc ds W) W := by
  obtain ⟨ks, -, -, hc, hj, h⟩ := chain_c ds W
  have h0 : To 2 1 (R ⬝ Cc ds W) (Y ⬝ (Q ⬝ Cc ds W)) := ⟨[Cc ds W ⬝ (Q ⬝ Cc ds W)], rfl, R_rule _⟩
  exact ⟨_, _, by omega, by omega, (h0.trans h).trans (zero_calls W)⟩

/-- general bottom: the compact places over level 0 `S ρ` call `ρ` on the new count, `12 + 7 j` steps after the
boundary -/
theorem round_calls_c (ρ : Term) (j : Nat) (W : Term) :
    To (12 + 7 * j) (8 + 2 * j) (Y ⬝ (Q ⬝ (pl (S ⬝ ρ) j ⬝ W))) (ρ ⬝ fulld (S ⬝ ρ) j W) := by
  have h1 : To 11 7 (Y ⬝ (Q ⬝ (pl (S ⬝ ρ) j ⬝ W))) (pl (S ⬝ ρ) j ⬝ W) := ⟨_, rfl, call _⟩
  obtain ⟨s, h2⟩ := descend_d (S ⬝ ρ) j (V ⬝ Kd (S ⬝ ρ) j) W
  have h3 : To 1 1 (S ⬝ ρ ⬝ s ⬝ fulld (S ⬝ ρ) j W) (ρ ⬝ fulld (S ⬝ ρ) j W) := ⟨[s ⬝ fulld (S ⬝ ρ) j W], rfl, .of_runH rfl⟩
  exact ((h1.trans h2).trans h3).cast (by omega) (by omega)

/-- the zero call of a base `M W`: `W` at the head, on `S (M W)`, then `W (V W) (S (M W))`, then seven more -/
theorem zero_x (W : Term) :
    Hd 17 (Y ⬝ (Q ⬝ (M ⬝ W)))
      (on W [a1 (M ⬝ W), W ⬝ (V ⬝ W) ⬝ a1 (M ⬝ W), a1 (M ⬝ W) ⬝ (W ⬝ a1 (M ⬝ W)) ⬝ (W ⬝ (V ⬝ W) ⬝ a1 (M ⬝ W)),
        a2 (M ⬝ W), a3 (M ⬝ W), S ⬝ P ⬝ (M ⬝ W), a1 (Q ⬝ (M ⬝ W)), a2 (Q ⬝ (M ⬝ W)), a3 (Q ⬝ (M ⬝ W))]) :=
  .of_runH rfl

/-- **Reload, compact.**  The base `M (Kc j)` at zero loads all places below `j + 1` over the base `Kc (j+1)`. -/
theorem reload_c (j : Nat) :
    To (20 + 7 * j) (9 + 2 * j) (Y ⬝ (Q ⬝ (M ⬝ Kc j))) (Y ⬝ (Q ⬝ fullc (j + 1) (Kc (j + 1)))) := by
  have h1 : To 17 7 (Y ⬝ (Q ⬝ (M ⬝ Kc j))) (Kc j ⬝ Kc (j + 1) ⬝ (pc j ⬝ Kc (j + 1))) := ⟨_, rfl, zero_x _⟩
  exact (h1.trans (descend_c j (Kc (j + 1)) (pc j ⬝ Kc (j + 1)))).cast (by omega) (by omega)

/-! ## Sizes -/

open PureSBasics in
theorem Kd_leaves (D0 : Term) : ∀ j, leaves (Kd D0 j) = leaves D0 + 7 * j
  | 0 => rfl
  | j + 1 => by
    have := Kd_leaves D0 j
    show leaves S + (leaves M + leaves (Kd D0 j)) = _
    have e : leaves M = 6 := by decide
    simp only [leaves] at *; omega

open PureSBasics in
/-- the compact place `j` has `27 + 7 j` leaves -/
theorem Kc_leaves (j : Nat) : leaves (Kc j) = 27 + 7 * j := by
  have := Kd_leaves (S ⬝ R) j
  have e : leaves (S ⬝ R) = 27 := by decide
  rw [e] at this; exact this

open PureSBasics in
/-- the compact layer `j` has `57 + 14 j` leaves -/
theorem pc_leaves (j : Nat) : leaves (pc j) = 57 + 14 * j := by
  have := Kc_leaves j
  show leaves (Kc j) + (leaves V + leaves (Kc j)) = _
  have e : leaves V = 3 := by decide
  omega

open PureSBasics in
/-- the old layer `j` has `57 · 3^j − 2` leaves -/
theorem pd_leaves (j : Nat) : leaves (pd j) + 2 = 57 * 3 ^ j := by
  have := E_leaves j
  show leaves (E j) + (leaves S + leaves (E j)) + 2 = _
  simp only [leaves] at *; omega

/-- `Σ (57 + 14 k)` over the places -/
def size : List Nat → Nat
  | [] => 0
  | k :: ds => (57 + 14 * k) + size ds

open PureSBasics in
/-- the compact count as a tree: `57 + 14 k` leaves per place `k` -/
theorem Cc_leaves : ∀ (ds : List Nat) (W : Term), leaves (Cc ds W) = leaves W + size ds
  | [], _ => rfl
  | k :: ds, W => by
    have := Cc_leaves ds W
    have := pc_leaves k
    show leaves (pc k) + leaves (Cc ds W) = _
    simp only [size]; omega

/-- `tri j = 0 + 1 + … + (j − 1)` -/
def tri : Nat → Nat
  | 0 => 0
  | j + 1 => tri j + j

theorem tri_sq : ∀ j, 2 * tri j + j = j * j
  | 0 => rfl
  | j + 1 => by
    have := tri_sq j
    have e : (j + 1) * (j + 1) = j * j + j + j + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    simp only [tri]; omega

open PureSBasics in
/-- the compact count for `2^j − 1` rounds has `57 j + 14 tri j = 7 j² + 50 j` leaves over its base -/
theorem fullc_leaves : ∀ (j : Nat) (W : Term), leaves (fullc j W) = leaves W + 57 * j + 14 * tri j
  | 0, _ => rfl
  | j + 1, W => by
    have h := fullc_leaves j (pc j ⬝ W)
    have := pc_leaves j
    show leaves (fullc j (pc j ⬝ W)) = _
    rw [h]
    show leaves (pc j) + leaves W + 57 * j + 14 * tri j = _
    simp only [tri]; omega

/-! ## Format 2: the state `Y (Q (M X))`; a closed compact orbit -/

/-- the level-0 place of format 2: it re-enters with `M` on top of the new count -/
def X0 : Term := S ⬝ (S ⬝ (S ⬝ R) ⬝ M)
/-- the place `i` of format 2, which is also the `i`-th base of the orbit -/
def Xo (i : Nat) : Term := Kd X0 i
def px (i : Nat) : Term := pl X0 i
def fullx (i : Nat) (W : Term) : Term := fulld X0 i W
def Cx (ds : List Nat) (W : Term) : Term := Cd X0 ds W

theorem Xo_succ (i : Nat) : Xo (i + 1) = S ⬝ (M ⬝ Xo i) := rfl

theorem land_x (a b : Term) :
    Hd 5 (X0 ⬝ a ⬝ b) (on (Y ⬝ (Q ⬝ (M ⬝ b))) [M ⬝ b ⬝ (Q ⬝ (M ⬝ b)), b ⬝ (M ⬝ b), a ⬝ b]) := .of_runH rfl

theorem descend_x (i : Nat) (x y : Term) :
    To (7 * i + 5) (2 * i + 3) (Xo i ⬝ x ⬝ y) (Y ⬝ (Q ⬝ (M ⬝ fullx i y))) := by
  obtain ⟨s, h⟩ := descend_d X0 i x y
  have h3 : To 5 3 (X0 ⬝ s ⬝ fulld X0 i y) (Y ⬝ (Q ⬝ (M ⬝ fulld X0 i y))) := ⟨_, rfl, land_x s _⟩
  exact (h.trans h3).cast (by omega) (by omega)

/-- **BORROW, format 2.**  `22 + 7 j` steps, `12 + 2 j` new trailing arguments. -/
theorem borrow_x (j : Nat) (W : Term) :
    To (22 + 7 * j) (12 + 2 * j) (Y ⬝ (Q ⬝ (M ⬝ (px j ⬝ W)))) (Y ⬝ (Q ⬝ (M ⬝ fullx j W))) := by
  have h1 : To 17 9 (Y ⬝ (Q ⬝ (M ⬝ (px j ⬝ W)))) (px j ⬝ W) := ⟨_, rfl, zero_x _⟩
  exact (h1.trans (descend_x j (V ⬝ Xo j) W)).cast (by omega) (by omega)

/-- **Reload, format 2.**  The base `Xo i` at zero loads all places below `i + 1` over the base `Xo (i+1)`: it is a
borrow at place `i` whose slot and rest come from the caller. -/
theorem reload_x (i : Nat) :
    To (22 + 7 * i) (10 + 2 * i) (Y ⬝ (Q ⬝ (M ⬝ Xo i))) (Y ⬝ (Q ⬝ (M ⬝ fullx (i + 1) (Xo (i + 1))))) := by
  have h1 : To 17 7 (Y ⬝ (Q ⬝ (M ⬝ Xo i))) (Xo i ⬝ Xo (i + 1) ⬝ (px i ⬝ Xo (i + 1))) := ⟨_, rfl, zero_x _⟩
  exact (h1.trans (descend_x i (Xo (i + 1)) (px i ⬝ Xo (i + 1)))).cast (by omega) (by omega)

/-- any place list in format 2: exactly `val ds` borrow rounds, `29 · val ds − 7 |ds|` steps -/
theorem chain_x (ds : List Nat) (W : Term) : ∃ ks, ChainD X0 ks (Cx ds W) W ∧ ks.length = val ds ∧
    costd 22 ks + 7 * ds.length = 29 * val ds ∧ junkd 12 ks + 2 * ds.length = 14 * val ds ∧
    To (costd 22 ks) (junkd 12 ks) (Y ⬝ (Q ⬝ (M ⬝ Cx ds W))) (Y ⬝ (Q ⬝ (M ⬝ W))) :=
  ⟨rds ds, chain_rds _ ds W, rds_length ds, rds_cost 22 ds, rds_junk 12 ds,
    chain_run_d (fun X => Y ⬝ (Q ⬝ (M ⬝ X))) 22 12 borrow_x (chain_rds _ ds W)⟩

/-- the machine of format 2: ANY place list, ANY base `W`: `W` at the head after `29 · val ds − 7 |ds| + 17` steps -/
theorem machine_x (ds : List Nat) (W : Term) : ∃ n k, n + 7 * ds.length = 29 * val ds + 17 ∧
    k + 2 * ds.length = 14 * val ds + 9 ∧ To n k (Y ⬝ (Q ⬝ (M ⬝ Cx ds W))) W := by
  obtain ⟨ks, -, -, hc, hj, h⟩ := chain_x ds W
  have h0 : To 17 9 (Y ⬝ (Q ⬝ (M ⬝ W))) W := ⟨_, rfl, zero_x W⟩
  exact ⟨_, _, by omega, by omega, h.trans h0⟩

/-- base to base: reload, then `2^(i+1) − 1` borrow rounds -/
theorem cycle_x (i : Nat) :
    To (22 + 7 * i + costd 22 (ruler (i + 1))) (junkd 12 (ruler (i + 1)) + (10 + 2 * i)) (Y ⬝ (Q ⬝ (M ⬝ Xo i)))
      (Y ⬝ (Q ⬝ (M ⬝ Xo (i + 1)))) :=
  (reload_x i).trans
    (chain_run_d (fun X => Y ⬝ (Q ⬝ (M ⬝ X))) 22 12 borrow_x (chain_ruler_d X0 (i + 1) (Xo (i + 1))))

/-- **The compact orbit, timed.**  From the closed state `Y (Q (M X0))` the state of the base `Xo i` comes at step
`58 · 2^i − 14 i − 58`. -/
theorem orbit_x : ∀ i : Nat, ∃ n k, n + 14 * i + 58 = 58 * 2 ^ i ∧ To n k (Y ⬝ (Q ⬝ (M ⬝ X0))) (Y ⬝ (Q ⬝ (M ⬝ Xo i)))
  | 0 => ⟨0, 0, rfl, .refl _⟩
  | i + 1 => by
    obtain ⟨n, k, e, h⟩ := orbit_x i
    refine ⟨_, _, ?_, h.trans (cycle_x i)⟩
    have := ruler_costd 22 (i + 1)
    simp only [Nat.pow_succ] at *; omega

/-- **Endless.**  For every `m` the `m`-th iterate of the head step from `Y (Q (M X0))` exists and is S-headed. -/
theorem endless_x (m : Nat) : ∃ v, _root_.iter m (Y ⬝ (Q ⬝ (M ⬝ X0))) = some v ∧ ParityReader.hdS v = true := by
  obtain ⟨n, k, e, l, -, h⟩ := orbit_x (m + 2)
  have := Nat.lt_two_pow_self (n := m + 2)
  exact h.iter.2 m (by omega)

open PureSBasics in
/-- the `i`-th base of the compact orbit has `35 + 7 i` leaves -/
theorem Xo_leaves (i : Nat) : leaves (Xo i) = 35 + 7 * i := by
  have := Kd_leaves X0 i
  have e : leaves X0 = 35 := by decide
  rw [e] at this; exact this

/-- the closed start of the compact orbit has 65 leaves; `V`, `M` have 3 and 6 -/
theorem start_leaves : PureSBasics.leaves (Y ⬝ (Q ⬝ (M ⬝ X0))) = 65 ∧ PureSBasics.leaves V = 3 ∧
    PureSBasics.leaves M = 6 := by decide


/-! ## Composed headlines, purity, and the bases of the orbit -/

/-- **The full count, composed.**  `fullc j W` (value `2^j − 1`) runs exactly `2^j − 1` borrow rounds to `W` and has
`leaves W + 7 j² + 50 j` leaves. -/
theorem headline_full (j : Nat) (W : Term) :
    (∃ ks, ChainD (S ⬝ R) ks (fullc j W) W ∧ ks.length + 1 = 2 ^ j) ∧
    PureSBasics.leaves (fullc j W) = PureSBasics.leaves W + 7 * j * j + 50 * j := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ks, h, hl, -⟩ := chain_c (below j) W
    refine ⟨ks, ?_, ?_⟩
    · rw [fullc_eq]; exact h
    · rw [hl]; exact val_below j
  · have h1 := fullc_leaves j W
    have h2 := tri_sq j
    rw [h1]
    have : 14 * tri j + 7 * j = 7 * (j * j) := by omega
    rw [Nat.mul_assoc 7 j j]; omega

/-- **A single place.**  `Cc [j] W` runs exactly `2^j` borrow rounds to `W` and has `leaves W + 57 + 14 j` leaves. -/
theorem headline_single (j : Nat) (W : Term) :
    (∃ ks, ChainD (S ⬝ R) ks (Cc [j] W) W ∧ ks.length = 2 ^ j) ∧
    PureSBasics.leaves (Cc [j] W) = PureSBasics.leaves W + 57 + 14 * j := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ks, h, hl, -⟩ := chain_c [j] W
    exact ⟨ks, h, by rw [hl]; simp [val]⟩
  · have := Cc_leaves [j] W
    simp only [size] at this; omega

open HnfS (PureS)

/-- the closed start of the orbit is a pure S-term -/
theorem pure_start : PureS (Y ⬝ (Q ⬝ (M ⬝ X0))) := by
  unfold X0 M V R Q P Y A B C
  repeat (first | exact PureS.S | apply PureS.app)

/-- every base of the orbit is a pure S-term -/
theorem pure_Xo : ∀ i, PureS (Xo i)
  | 0 => by
    unfold Xo Kd X0 R P Q Y A B C M V
    repeat (first | exact PureS.S | apply PureS.app)
  | i + 1 => by
    rw [Xo_succ]; exact .app .S (.app (by unfold M V; repeat (first | exact PureS.S | apply PureS.app)) (pure_Xo i))

/-- every compact place of format 1 is a pure S-term -/
theorem pure_Kc : ∀ j, PureS (Kc j)
  | 0 => by
    unfold Kc Kd R P Q Y A B C
    repeat (first | exact PureS.S | apply PureS.app)
  | j + 1 => by
    rw [Kc_succ]; exact .app .S (.app (by unfold M V; repeat (first | exact PureS.S | apply PureS.app)) (pure_Kc j))

/-- a base of the orbit is not a layer, so "base" is not ambiguous along the orbit -/
theorem Xo_ne_layer (i k : Nat) (W : Term) : Xo i ≠ px k ⬝ W := by
  cases i <;> (intro h; injection h with h1 h2; cases h1)

/-! ## Closed pins (independent of the round theorems) -/

/-- closed pin of `borrow_c` at `j = 1`, base `K`: 21 steps, 11 arguments -/
theorem pin_borrow_c1 : (runH 21 (Y ⬝ (Q ⬝ (pc 1 ⬝ K)))).map (strip 11) = some (Y ⬝ (Q ⬝ (pc 0 ⬝ K))) := by decide
/-- negative control: not after 20 steps -/
theorem pin_borrow_c1_off : (runH 20 (Y ⬝ (Q ⬝ (pc 1 ⬝ K)))).map (strip 11) ≠ some (Y ⬝ (Q ⬝ (pc 0 ⬝ K))) := by
  decide
/-- closed pin of `reload_x` at `i = 0`: 22 steps, 10 arguments -/
theorem pin_reload_x0 :
    (runH 22 (Y ⬝ (Q ⬝ (M ⬝ X0)))).map (strip 10) = some (Y ⬝ (Q ⬝ (M ⬝ (px 0 ⬝ Xo 1)))) := by decide
/-- negative control: not on 9 arguments -/
theorem pin_reload_x0_off :
    (runH 22 (Y ⬝ (Q ⬝ (M ⬝ X0)))).map (strip 9) ≠ some (Y ⬝ (Q ⬝ (M ⬝ (px 0 ⬝ Xo 1)))) := by decide
/-- negative control: not after 21 steps -/
theorem pin_reload_x0_early :
    (runH 21 (Y ⬝ (Q ⬝ (M ⬝ X0)))).map (strip 10) ≠ some (Y ⬝ (Q ⬝ (M ⬝ (px 0 ⬝ Xo 1)))) := by decide

/-! ## Units that call an argument

They show the two outcomes of a first call: the called term receives a term that contains it (`calls_first`), or the
bare term behind it (`calls_second`). -/

/-- redirect: the count `S (S R) o r` re-enters as the count `o r` (the other applied to the rest); it peels, it does
not alternate -/
theorem redirect (o r : Term) :
    Hd 4 (S ⬝ (S ⬝ R) ⬝ o ⬝ r) (on (Y ⬝ (Q ⬝ (o ⬝ r))) [o ⬝ r ⬝ (Q ⬝ (o ⬝ r)), r ⬝ (o ⬝ r)]) := .of_runH rfl

/-- a unit that calls its first argument `c`: `c` receives `b c`, never the bare rest inside `b` -/
theorem calls_first (a b c : Term) : Hd 3 (S ⬝ (S ⬝ S ⬝ a) ⬝ b ⬝ c) (c ⬝ (b ⬝ c) ⬝ (a ⬝ c ⬝ (b ⬝ c))) := .of_runH rfl

/-- the second of three is called on the third: `S S β e z ⇒² e z (β e z)` -/
theorem calls_second (β e z : Term) : Hd 2 (S ⬝ S ⬝ β ⬝ e ⬝ z) (e ⬝ z ⬝ (β ⬝ e ⬝ z)) := .of_runH rfl

end CompactCounter
