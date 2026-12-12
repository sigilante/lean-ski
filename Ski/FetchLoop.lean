import Ski.TriDec
open Term HnfS

/-!
# FetchLoop: the `E = S` fetch in the library, the fetch law for every round, and the loop NOT reached

Notes: `notes/UNIV-P4-FEEDBACK.md` §280–§283 (the task: a triangular decrement; the reviewer's 21-step fetch, §282).
No script, no search.  Every run below is a hand design or a hand trace checked by the kernel (`.of_runH rfl`), or a
composition of library theorems.  One `#eval` of ONE run was made in a separate file (not in this module); it is
labelled "computed only" where it is used.

NOT REACHED.  No theorem here states a loop, a round `k` for every `k`, a continuation past round 2, or an exit
decided for every `n`.  The triangular decrement is not reached.

PROVED (pure head steps `Hd`; every term before the last has head `S`; `M`, `Q`, `W`, `z`, `B` arbitrary).
* `fetch_any` (THE INTERFACE): ANY `W` behind an input of at least two units, `un S ⬝ un (un Q) ⬝ W`, comes in exactly
  15 steps to `W` at the head on `[S Q W, S S U W, J, …]` (`U = un (un Q)`, all six entries stated): one made unit over
  `S` is compared with the input, the bottom `S` fires the handle on the input rest on `W`, and the input after two
  units calls `W` as its visitor.  `fetch_any_last` (one unit `un M`): 11 steps to `M` on `[W, S S U W, …]`.
* `fetch_one` (§282 in the library): from `WriteCompare.rs S M 1 (n + 2)`, exactly 21 steps to the round-1 waiting term
  `e3 = tw S 2 ⬝ tw M (n + 2)` at the head on `[S (tw M n) e3, S S (tw M (n + 2)) e3, …]`, all seven entries stated,
  further arguments `r` behind.  `fetch_last` (`n = 1`): from `rs S M 1 1`, exactly 17 steps to `M` with `e3` FIRST
  (six entries stated).
* THE FETCH LAW for every round (`E = S`), from `ReaderCompare.compare_keep` and `WriteCompare.round_le`:
  - `fetch_le`: `tw S (j + 1) ⬝ tw M (m + j + 2) ⬝ z` (made `j + 1` < input): after exactly `10 j + 15` steps the entry
    `x` that stood at stack place 2 when `S` arrived is at the head as the visitor of the input after `j + 2` units,
    on `[S (tw M m) x, S S (hh S M j 1 (m + 2)) x, …]`; `x = z` when `j = 0`.
  - `fetch_eq` (made = input `j + 1`): after `10 j + 11` steps `M` at the head with that `x` first.
  - `round_fetch`, `round_fetch_eq`: the same for the WriteCompare round `rs S M (j + 1) n` (`10 j + 21`, resp.
    `10 j + 17` steps); `x` is the waiting term `tw S 2 ⬝ tw M n` when `j = 0`.
  So with `E = S` a round exits (`M` at the head) exactly when made ≥ input (`compare_gt` for made > input), and
  otherwise the input after `made + 1` units calls the place-2 entry.  The place-2 entry is the kept `z` (the waiting
  term) for `j = 0`; for `j ≥ 1` it is the first of the `4 j` junk items of `compare_keep` (the theorems leave it
  existential; `two_fetch` names it for `j = 1`).
* ROUND 2 OF THE REVIEWER'S RUN, exact (`two_fetch`, `round_two`, `two_exit`, `round_two_exit`).  The fetched `e3`
  compares the made tower `tw S 2` with the FULL input (its own copy, made by the lead in round 1) and keeps
  `z = S Q e3` behind it.  `two_fetch`: `tw S 2 ⬝ tw M (m + 3) ⬝ z` comes in exactly 25 steps to `x1 M m =
  S (un S) (tw M (m + 3)) (vv M m)` at the head as the visitor of the input after THREE units (`tw M m`), ten entries
  stated, `z` at stack place 7.  `round_two`: from `rs S M 1 (m + 3)` that is step 46.  `two_exit`,
  `round_two_exit` (`n = 2`): `M` at the head at step 21 (resp. 42) with `x1`-shaped first entry
  `S (un S) (tw M 2) (S S qh)`.  `z` does not occur in `x1 M m`; `tw S 3` is not written in round 2 (the run has no
  write; read off the stated terms, no `Occ` theorem).
* DESIGN 2 (`wb B = S (un S) B`, below): `d2_back`, `d2_next`.
ABANDONED DESIGNS (end terms pinned; "abandoned" is a hand judgement).
* DESIGN 1 (the reviewer's: lead (A) of WriteCompare with the made bottom `E = S`; the waiting term is `tw E (k + 1) ⬝
  input`).  Start `rs S M 1 n` = `sg cc (S (tw S 1)) (tw M n)`: one copy of the lead `sg cc`, one made tower of one
  unit over `S`, one input; the lead copies the input into the waiting term (S's third place).  Round 1 (21 steps,
  `fetch_one`) works; round 2 (from the fetch) COMPARES 2 with the full `n` but WRITES nothing (its slot is `S Q e3`,
  and `e3` holds no lead); at its end (`two_fetch`) the visitor called by the input rest is the junk item
  `x1 = S (un S) U (S S qh)` of the last exchange, and `z` stands at place 7.  Exits: `n = 1`: `M` after 17 steps
  with `tw S 2 ⬝ tw M 1` first (two layers over `S`, applied to the input: `n + 1` layers); `n = 2`: `M` after 42
  steps with `x1`-shaped first entry (it holds `tw S 1` and the input; not a made count of 2).  `n ≥ 3`: `x1` at the
  head at step 46.  Computed only (one run, `n = 6`, `M = K`): no head other than `S` within 5000 steps; 2004 entries.
* DESIGN 2 (the waiting term consumes with its OWN handle): `W = wb B = S (un S) B` at the head on `[h, y]` with
  `h = S (un (un Q)) W` (the fetch configuration): `d2_back`: after exactly 17 steps `W` is AT THE HEAD AGAIN, two
  more units consumed, on `[c, S Q (W c), c (W c), …]` with `c = S S h`: the handle's slot `W` brought it back.
  But the live handle `S Q (W c)` is now ENTRY 2 and entry 1 is the spent handle wrapped: `d2_next`: `W`'s own rule
  fires the made unit on `c`, and after 9 steps `B` is at the head with the live handle at ENTRY 5.  The handle
  moves back one entry per cycle of `W`.
WHAT THIS IS NOT.  Not a loop, not the triangular decrement, not a halving or any other loop with a stated exit count:
no design here passes round 2.  The fetch law is about `E = S` and the un-unit compare only.  Nothing is shown to be
impossible: no fixed design is excluded, and the junk item `x1` is not shown to be useless.  `M`, `B` arbitrary:
"at the head" says something only for heads other than `S`.  Nothing about machines or universality.
AFTER REVIEW (§285; this block corrects the prose above where they differ).  `round_fetch` / `round_fetch_eq` DO cover
the end of a round started from `rs S M k n` for every `k ≥ 1`; what is missing: no theorem takes `rs S M k n` to
`rs S M (k+1) n`, and the run from `rs S M 1 n` is followed only to step 46 (`n ≥ 3`) or 42 (`n = 2`).  "Exits exactly
when made ≥ input" is FALSE as worded: `rs S M 1 2` has made 1 < input 2 and `round_two_exit` has `M` at the head at
step 42.  True: from `rs S M k n`, `k ≥ 1`, the round ends with `M` at the head if `k ≥ n` (`round_fetch_eq`,
`WriteCompare.round_gt`), otherwise with `x` at the head; later steps may still reach `M`.  For `j ≥ 1` the fetch law
pins only how the term factors (`x` at the head and as the slot of the first two entries), not which term `x` is;
"the place-2 entry", "the first of the 4j junk items", "`two_fetch` names it" come from the proof, not from a
statement; the `x` of `fetch_eq` is a separate existential.  All of `e3`, `x`, `x1`, `wb B` have head `S`: "at the
head" describes the factoring at that step, not a stop.  `d2_back` / `d2_next` state one cycle and 9 further steps;
no per-cycle law is stated.  Places count from 0, entries from 1.  "Not a count of 2" is interpretation.
REVIEW, kernel `rfl` in a separate file (not in this module): `x1` at the head does not use the handle: it fires its own made
unit and after 9 steps the FULL input is at the head with visitor `S S qh`: a new walk of the full input, nested.
-/

namespace FetchLoop
open PausedCounter (un tw sg)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open ReaderCompare (hh)

/-! ## T0: the fetch -/

/-- **The interface**: any `W` behind an input of at least two units becomes, after one made unit over `S` is
compared, the visitor of the input after two units: 15 steps. -/
theorem fetch_any (Q W : Term) :
    Hd 15 (un S ⬝ un (un Q) ⬝ W)
      (on W [S ⬝ Q ⬝ W, S ⬝ S ⬝ un (un Q) ⬝ W, S ⬝ Q ⬝ W ⬝ (W ⬝ (S ⬝ Q ⬝ W)) ⬝ (S ⬝ S ⬝ un (un Q) ⬝ W),
        un (un Q) ⬝ (S ⬝ un Q ⬝ (S ⬝ S ⬝ un (un Q))) ⬝ W,
        S ⬝ un Q ⬝ (S ⬝ S ⬝ un (un Q)) ⬝ (S ⬝ S ⬝ un (un Q) ⬝ (S ⬝ un Q ⬝ (S ⬝ S ⬝ un (un Q)))) ⬝ W,
        S ⬝ S ⬝ un (un Q) ⬝ (un (un Q) ⬝ (S ⬝ S ⬝ un (un Q))) ⬝ W]) := .of_runH rfl

/-- The interface on one unit: 11 steps to `M` with `W` first. -/
theorem fetch_any_last (M W : Term) :
    Hd 11 (un S ⬝ un M ⬝ W)
      (on M [W, S ⬝ S ⬝ un M ⬝ W, un M ⬝ (S ⬝ M ⬝ (S ⬝ S ⬝ un M)) ⬝ W,
        S ⬝ M ⬝ (S ⬝ S ⬝ un M) ⬝ (S ⬝ S ⬝ un M ⬝ (S ⬝ M ⬝ (S ⬝ S ⬝ un M))) ⬝ W,
        S ⬝ S ⬝ un M ⬝ (un M ⬝ (S ⬝ S ⬝ un M)) ⬝ W]) := .of_runH rfl

/-- **The fetch** (§282): from `rs S M 1 (n + 2)`, 21 steps to the waiting term at the head, the input after two units
calling it as its visitor. -/
theorem fetch_one (M : Term) (n : Nat) (r : List Term) :
    Hd 21 (on (WriteCompare.rs S M 1 (n + 2)) r)
      (on (tw S 2 ⬝ tw M (n + 2)) ([S ⬝ tw M n ⬝ (tw S 2 ⬝ tw M (n + 2)), S ⬝ S ⬝ tw M (n + 2) ⬝ (tw S 2 ⬝ tw M (n + 2)),
        S ⬝ tw M n ⬝ (tw S 2 ⬝ tw M (n + 2)) ⬝ (tw S 2 ⬝ tw M (n + 2) ⬝ (S ⬝ tw M n ⬝ (tw S 2 ⬝ tw M (n + 2)))) ⬝
          (S ⬝ S ⬝ tw M (n + 2) ⬝ (tw S 2 ⬝ tw M (n + 2))),
        tw M (n + 2) ⬝ (S ⬝ tw M (n + 1) ⬝ (S ⬝ S ⬝ tw M (n + 2))) ⬝ (tw S 2 ⬝ tw M (n + 2)),
        S ⬝ tw M (n + 1) ⬝ (S ⬝ S ⬝ tw M (n + 2)) ⬝ (S ⬝ S ⬝ tw M (n + 2) ⬝ (S ⬝ tw M (n + 1) ⬝ (S ⬝ S ⬝ tw M (n + 2)))) ⬝
          (tw S 2 ⬝ tw M (n + 2)),
        S ⬝ S ⬝ tw M (n + 2) ⬝ (tw M (n + 2) ⬝ (S ⬝ S ⬝ tw M (n + 2))) ⬝ (tw S 2 ⬝ tw M (n + 2)),
        WriteCompare.jA (tw S 1) (tw M (n + 2))] ++ r)) :=
  (WriteCompare.leadA (tw S 1) (tw M (n + 2)) r).trans
    (over (fetch_any (tw M n) (tw S 2 ⬝ tw M (n + 2))) (WriteCompare.jA (tw S 1) (tw M (n + 2)) :: r))

/-- **The fetch, input of one unit**: 17 steps to `M` with the waiting term first. -/
theorem fetch_last (M : Term) (r : List Term) :
    Hd 17 (on (WriteCompare.rs S M 1 1) r)
      (on M ([tw S 2 ⬝ tw M 1, S ⬝ S ⬝ tw M 1 ⬝ (tw S 2 ⬝ tw M 1),
        tw M 1 ⬝ (S ⬝ M ⬝ (S ⬝ S ⬝ tw M 1)) ⬝ (tw S 2 ⬝ tw M 1),
        S ⬝ M ⬝ (S ⬝ S ⬝ tw M 1) ⬝ (S ⬝ S ⬝ tw M 1 ⬝ (S ⬝ M ⬝ (S ⬝ S ⬝ tw M 1))) ⬝ (tw S 2 ⬝ tw M 1),
        S ⬝ S ⬝ tw M 1 ⬝ (tw M 1 ⬝ (S ⬝ S ⬝ tw M 1)) ⬝ (tw S 2 ⬝ tw M 1),
        WriteCompare.jA (tw S 1) (tw M 1)] ++ r)) :=
  (WriteCompare.leadA (tw S 1) (tw M 1) r).trans
    (over (fetch_any_last M (tw S 2 ⬝ tw M 1)) (WriteCompare.jA (tw S 1) (tw M 1) :: r))

/-! ## The fetch law for every round -/

/-- `S` on a handle on a unit rest: the third entry becomes the visitor of the rest (6 steps). -/
theorem s_unit (Q0 h' e2 x : Term) (r : List Term) : Hd 6 (on S (S ⬝ un Q0 ⬝ (S ⬝ S ⬝ h') :: e2 :: x :: r))
    (on x (S ⬝ Q0 ⬝ x :: S ⬝ S ⬝ h' ⬝ x :: S ⬝ Q0 ⬝ x ⬝ (x ⬝ (S ⬝ Q0 ⬝ x)) ⬝ (S ⬝ S ⬝ h' ⬝ x) :: e2 ⬝ x :: r)) :=
  over (l := []) (.of_runH rfl) r

/-- `S` on a handle on the bare exit: `M` with the third entry first (2 steps). -/
theorem s_exit (M h' e2 x : Term) (r : List Term) : Hd 2 (on S (S ⬝ M ⬝ (S ⬝ S ⬝ h') :: e2 :: x :: r))
    (on M (x :: S ⬝ S ⬝ h' ⬝ x :: e2 ⬝ x :: r)) :=
  over (l := []) (.of_runH rfl) r

/-- The first item of `l₁ ++ z :: l₂`; it is `z` when `l₁` is empty. -/
theorem third_entry (l₁ : List Term) (z : Term) (l₂ : List Term) :
    ∃ x t, (l₁ = [] → x = z) ∧ l₁ ++ z :: l₂ = x :: t := by
  cases l₁ with
  | nil => exact ⟨z, l₂, fun _ => rfl, rfl⟩
  | cons a t => exact ⟨a, t ++ z :: l₂, fun h => absurd h (List.cons_ne_nil a t), rfl⟩

/-- **THE FETCH LAW, made `j + 1` < input `m + j + 2`** (`E = S`). -/
theorem fetch_le (M z : Term) (j m : Nat) : ∃ x l, (j = 0 → x = z) ∧ ∀ r,
    Hd (10 * j + 15) (on (tw S (j + 1) ⬝ tw M (m + 1 + j + 1) ⬝ z) r)
      (on x (S ⬝ tw M m ⬝ x :: S ⬝ S ⬝ hh S M j 1 (m + 2) ⬝ x :: (l ++ r))) := by
  obtain ⟨l₁, l₂, hl, h⟩ := ReaderCompare.compare_keep S M z j (m + 1)
  obtain ⟨x, t, hx, ht⟩ := third_entry l₁ z l₂
  refine ⟨x, [S ⬝ tw M m ⬝ x ⬝ (x ⬝ (S ⬝ tw M m ⬝ x)) ⬝ (S ⬝ S ⬝ hh S M j 1 (m + 2) ⬝ x),
    (hh S M j 1 (m + 1 + 1) ⬝ hh S M (j + 1) 0 (m + 1)) ⬝ x] ++ t, fun hj => hx (by subst hj; simpa using hl), fun r => ?_⟩
  have h1 := h r
  have e : l₁ ++ z :: (l₂ ++ r) = x :: (t ++ r) := by rw [← List.cons_append, ← List.append_assoc, ht]; rfl
  rw [e] at h1
  have h2 := s_unit (tw M m) (hh S M j 1 (m + 2)) (hh S M j 1 (m + 1 + 1) ⬝ hh S M (j + 1) 0 (m + 1)) x (t ++ r)
  exact (h1.trans h2).cast (by omega)

/-- **THE FETCH LAW, made = input `j + 1`**: `M` at the head with the place-2 entry first. -/
theorem fetch_eq (M z : Term) (j : Nat) : ∃ x l, (j = 0 → x = z) ∧ ∀ r,
    Hd (10 * j + 11) (on (tw S (j + 1) ⬝ tw M (0 + j + 1) ⬝ z) r)
      (on M (x :: S ⬝ S ⬝ hh S M j 1 1 ⬝ x :: (l ++ r))) := by
  obtain ⟨l₁, l₂, hl, h⟩ := ReaderCompare.compare_keep S M z j 0
  obtain ⟨x, t, hx, ht⟩ := third_entry l₁ z l₂
  refine ⟨x, [(hh S M j 1 (0 + 1) ⬝ hh S M (j + 1) 0 0) ⬝ x] ++ t, fun hj => hx (by subst hj; simpa using hl), fun r => ?_⟩
  have h1 := h r
  have e : l₁ ++ z :: (l₂ ++ r) = x :: (t ++ r) := by rw [← List.cons_append, ← List.append_assoc, ht]; rfl
  rw [e] at h1
  have h2 := s_exit M (hh S M j 1 1) (hh S M j 1 (0 + 1) ⬝ hh S M (j + 1) 0 0) x (t ++ r)
  exact (h1.trans h2).cast (by omega)

/-- **The fetch law for the WriteCompare round**, made `j + 1` < input: `10 j + 21` steps; the fetched entry is the
waiting term when `j = 0`. -/
theorem round_fetch (M : Term) (j m : Nat) : ∃ x l, (j = 0 → x = tw S 2 ⬝ tw M (m + 1 + j + 1)) ∧ ∀ r,
    Hd (10 * j + 21) (on (WriteCompare.rs S M (j + 1) (m + 1 + j + 1)) r)
      (on x (S ⬝ tw M m ⬝ x :: S ⬝ S ⬝ hh S M j 1 (m + 2) ⬝ x :: (l ++ r))) := by
  obtain ⟨l₁, l₂, hl, h⟩ := WriteCompare.round_le S M (k := j + 1) (n := m + 1 + j + 1) (by omega) (by omega)
  rw [show m + 1 + j + 1 - (j + 1) = m + 1 by omega, show j + 1 - 1 = j by omega] at h
  obtain ⟨x, t, hx, ht⟩ := third_entry l₁ (tw S (j + 1 + 1) ⬝ tw M (m + 1 + j + 1)) l₂
  refine ⟨x, [S ⬝ tw M m ⬝ x ⬝ (x ⬝ (S ⬝ tw M m ⬝ x)) ⬝ (S ⬝ S ⬝ hh S M j 1 (m + 2) ⬝ x),
    (hh S M j 1 (m + 1 + 1) ⬝ hh S M (j + 1) 0 (m + 1)) ⬝ x] ++ t,
    fun hj => by subst hj; exact hx (by simpa using hl), fun r => ?_⟩
  have h1 := h r
  have e : l₁ ++ (tw S (j + 1 + 1) ⬝ tw M (m + 1 + j + 1)) :: (l₂ ++ r) = x :: (t ++ r) := by
    rw [← List.cons_append, ← List.append_assoc, ht]; rfl
  rw [e] at h1
  have h2 := s_unit (tw M m) (hh S M j 1 (m + 2)) (hh S M j 1 (m + 1 + 1) ⬝ hh S M (j + 1) 0 (m + 1)) x (t ++ r)
  exact (h1.trans h2).cast (by omega)

/-- **The fetch law for the WriteCompare round**, made = input `j + 1`: `M` after `10 j + 17` steps. -/
theorem round_fetch_eq (M : Term) (j : Nat) : ∃ x l, (j = 0 → x = tw S 2 ⬝ tw M (j + 1)) ∧ ∀ r,
    Hd (10 * j + 17) (on (WriteCompare.rs S M (j + 1) (j + 1)) r)
      (on M (x :: S ⬝ S ⬝ hh S M j 1 1 ⬝ x :: (l ++ r))) := by
  obtain ⟨l₁, l₂, hl, h⟩ := WriteCompare.round_le S M (k := j + 1) (n := j + 1) (by omega) (by omega)
  rw [show j + 1 - (j + 1) = 0 by omega, show j + 1 - 1 = j by omega] at h
  obtain ⟨x, t, hx, ht⟩ := third_entry l₁ (tw S (j + 1 + 1) ⬝ tw M (j + 1)) l₂
  refine ⟨x, [(hh S M j 1 (0 + 1) ⬝ hh S M (j + 1) 0 0) ⬝ x] ++ t,
    fun hj => by subst hj; exact hx (by simpa using hl), fun r => ?_⟩
  have h1 := h r
  have e : l₁ ++ (tw S (j + 1 + 1) ⬝ tw M (j + 1)) :: (l₂ ++ r) = x :: (t ++ r) := by
    rw [← List.cons_append, ← List.append_assoc, ht]; rfl
  rw [e] at h1
  have h2 := s_exit M (hh S M j 1 1) (hh S M j 1 (0 + 1) ⬝ hh S M (j + 1) 0 0) x (t ++ r)
  exact (h1.trans h2).cast (by omega)

/-! ## Design 1, round 2: exact -/

/-- The handle on the input after one unit, slot `S (un S) U` (round 2's last exchange). -/
def qh (M : Term) (m : Nat) : Term := S ⬝ tw M (m + 2) ⬝ (S ⬝ un S ⬝ tw M (m + 3))
/-- `S S qh`. -/
def vv (M : Term) (m : Nat) : Term := S ⬝ S ⬝ qh M m
/-- The entry the input rest calls at the end of round 2: the first junk item of the last exchange. -/
def x1 (M : Term) (m : Nat) : Term := S ⬝ un S ⬝ tw M (m + 3) ⬝ vv M m

/-- **Round 2 of design 1**: the fetched compare `tw S 2 ⬝ U ⬝ z`, 25 steps to `x1` as the visitor of the input after
three units; `z` at place 7. -/
theorem two_fetch (M z : Term) (m : Nat) :
    Hd 25 (tw S 2 ⬝ tw M (m + 3) ⬝ z)
      (on (x1 M m) [S ⬝ tw M m ⬝ x1 M m, vv M m ⬝ x1 M m,
        S ⬝ tw M m ⬝ x1 M m ⬝ (x1 M m ⬝ (S ⬝ tw M m ⬝ x1 M m)) ⬝ (vv M m ⬝ x1 M m),
        qh M m ⬝ (S ⬝ tw M (m + 1) ⬝ vv M m) ⬝ x1 M m,
        S ⬝ tw M (m + 1) ⬝ vv M m ⬝ (vv M m ⬝ (S ⬝ tw M (m + 1) ⬝ vv M m)) ⬝ x1 M m,
        tw M (m + 3) ⬝ qh M m, vv M m ⬝ (qh M m ⬝ vv M m) ⬝ (tw M (m + 3) ⬝ qh M m), z,
        S ⬝ tw M (m + 2) ⬝ (S ⬝ un S ⬝ tw M (m + 3)) ⬝
          (S ⬝ un S ⬝ tw M (m + 3) ⬝ (S ⬝ tw M (m + 2) ⬝ (S ⬝ un S ⬝ tw M (m + 3)))) ⬝ z,
        S ⬝ un S ⬝ tw M (m + 3) ⬝ (tw M (m + 3) ⬝ (S ⬝ un S ⬝ tw M (m + 3))) ⬝ z]) := .of_runH rfl

/-- Round 2 of design 1 from the start `rs S M 1 (m + 3)`: step 46. -/
theorem round_two (M : Term) (m : Nat) : ∃ l, ∀ r,
    Hd 46 (on (WriteCompare.rs S M 1 (m + 3)) r)
      (on (x1 M m) ([S ⬝ tw M m ⬝ x1 M m, vv M m ⬝ x1 M m,
        S ⬝ tw M m ⬝ x1 M m ⬝ (x1 M m ⬝ (S ⬝ tw M m ⬝ x1 M m)) ⬝ (vv M m ⬝ x1 M m),
        qh M m ⬝ (S ⬝ tw M (m + 1) ⬝ vv M m) ⬝ x1 M m,
        S ⬝ tw M (m + 1) ⬝ vv M m ⬝ (vv M m ⬝ (S ⬝ tw M (m + 1) ⬝ vv M m)) ⬝ x1 M m,
        tw M (m + 3) ⬝ qh M m, vv M m ⬝ (qh M m ⬝ vv M m) ⬝ (tw M (m + 3) ⬝ qh M m),
        S ⬝ tw M (m + 1) ⬝ (tw S 2 ⬝ tw M (m + 3)),
        S ⬝ tw M (m + 2) ⬝ (S ⬝ un S ⬝ tw M (m + 3)) ⬝
          (S ⬝ un S ⬝ tw M (m + 3) ⬝ (S ⬝ tw M (m + 2) ⬝ (S ⬝ un S ⬝ tw M (m + 3)))) ⬝
          (S ⬝ tw M (m + 1) ⬝ (tw S 2 ⬝ tw M (m + 3))),
        S ⬝ un S ⬝ tw M (m + 3) ⬝ (tw M (m + 3) ⬝ (S ⬝ un S ⬝ tw M (m + 3))) ⬝
          (S ⬝ tw M (m + 1) ⬝ (tw S 2 ⬝ tw M (m + 3)))] ++ (l ++ r))) :=
  ⟨_, fun r => (fetch_one M (m + 1) r).trans (over (two_fetch M _ m) _)⟩

/-- Round 2 of design 1 with an input of two units: `M` after 21 steps. -/
theorem two_exit (M z : Term) :
    Hd 21 (tw S 2 ⬝ tw M 2 ⬝ z)
      (on M [S ⬝ un S ⬝ tw M 2 ⬝ (S ⬝ S ⬝ (S ⬝ tw M 1 ⬝ (S ⬝ un S ⬝ tw M 2))),
        S ⬝ S ⬝ (S ⬝ tw M 1 ⬝ (S ⬝ un S ⬝ tw M 2)) ⬝ (S ⬝ un S ⬝ tw M 2 ⬝ (S ⬝ S ⬝ (S ⬝ tw M 1 ⬝ (S ⬝ un S ⬝ tw M 2)))),
        S ⬝ tw M 1 ⬝ (S ⬝ un S ⬝ tw M 2) ⬝ (S ⬝ M ⬝ (S ⬝ S ⬝ (S ⬝ tw M 1 ⬝ (S ⬝ un S ⬝ tw M 2)))) ⬝
          (S ⬝ un S ⬝ tw M 2 ⬝ (S ⬝ S ⬝ (S ⬝ tw M 1 ⬝ (S ⬝ un S ⬝ tw M 2)))),
        S ⬝ M ⬝ (S ⬝ S ⬝ (S ⬝ tw M 1 ⬝ (S ⬝ un S ⬝ tw M 2))) ⬝
          (S ⬝ S ⬝ (S ⬝ tw M 1 ⬝ (S ⬝ un S ⬝ tw M 2)) ⬝ (S ⬝ M ⬝ (S ⬝ S ⬝ (S ⬝ tw M 1 ⬝ (S ⬝ un S ⬝ tw M 2))))) ⬝
          (S ⬝ un S ⬝ tw M 2 ⬝ (S ⬝ S ⬝ (S ⬝ tw M 1 ⬝ (S ⬝ un S ⬝ tw M 2)))),
        tw M 2 ⬝ (S ⬝ tw M 1 ⬝ (S ⬝ un S ⬝ tw M 2)),
        S ⬝ S ⬝ (S ⬝ tw M 1 ⬝ (S ⬝ un S ⬝ tw M 2)) ⬝ (S ⬝ tw M 1 ⬝ (S ⬝ un S ⬝ tw M 2) ⬝
          (S ⬝ S ⬝ (S ⬝ tw M 1 ⬝ (S ⬝ un S ⬝ tw M 2)))) ⬝ (tw M 2 ⬝ (S ⬝ tw M 1 ⬝ (S ⬝ un S ⬝ tw M 2))), z,
        S ⬝ tw M 1 ⬝ (S ⬝ un S ⬝ tw M 2) ⬝ (S ⬝ un S ⬝ tw M 2 ⬝ (S ⬝ tw M 1 ⬝ (S ⬝ un S ⬝ tw M 2))) ⬝ z,
        S ⬝ un S ⬝ tw M 2 ⬝ (tw M 2 ⬝ (S ⬝ un S ⬝ tw M 2)) ⬝ z]) := .of_runH rfl

/-- Round 2 of design 1 from `rs S M 1 2`: `M` after 42 steps. -/
theorem round_two_exit (M : Term) : ∃ l, ∀ r,
    Hd 42 (on (WriteCompare.rs S M 1 2) r)
      (on M (S ⬝ un S ⬝ tw M 2 ⬝ (S ⬝ S ⬝ (S ⬝ tw M 1 ⬝ (S ⬝ un S ⬝ tw M 2))) :: (l ++ r))) :=
  ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _], fun r => (fetch_one M 0 r).trans (over (two_exit M _) _)⟩

/-! ## Design 2: the waiting term consumes with its own handle -/

/-- The waiting term of design 2: `S (un S) B`. -/
def wb (B : Term) : Term := S ⬝ un S ⬝ B

/-- **Design 2, first cycle**: `wb B` on its own handle comes back to the head after 17 steps, two units consumed. -/
theorem d2_back (Q B y : Term) :
    Hd 17 (wb B ⬝ (S ⬝ un (un Q) ⬝ wb B) ⬝ y)
      (on (wb B) [S ⬝ S ⬝ (S ⬝ un (un Q) ⬝ wb B), S ⬝ Q ⬝ (wb B ⬝ (S ⬝ S ⬝ (S ⬝ un (un Q) ⬝ wb B))),
        S ⬝ S ⬝ (S ⬝ un (un Q) ⬝ wb B) ⬝ (wb B ⬝ (S ⬝ S ⬝ (S ⬝ un (un Q) ⬝ wb B))),
        S ⬝ Q ⬝ (wb B ⬝ (S ⬝ S ⬝ (S ⬝ un (un Q) ⬝ wb B))) ⬝
          (wb B ⬝ (S ⬝ S ⬝ (S ⬝ un (un Q) ⬝ wb B)) ⬝ (S ⬝ Q ⬝ (wb B ⬝ (S ⬝ S ⬝ (S ⬝ un (un Q) ⬝ wb B))))) ⬝
          (S ⬝ S ⬝ (S ⬝ un (un Q) ⬝ wb B) ⬝ (wb B ⬝ (S ⬝ S ⬝ (S ⬝ un (un Q) ⬝ wb B)))),
        S ⬝ un (un Q) ⬝ wb B ⬝ (S ⬝ un Q ⬝ (S ⬝ S ⬝ (S ⬝ un (un Q) ⬝ wb B))) ⬝ (wb B ⬝ (S ⬝ S ⬝ (S ⬝ un (un Q) ⬝ wb B))),
        S ⬝ un Q ⬝ (S ⬝ S ⬝ (S ⬝ un (un Q) ⬝ wb B)) ⬝
          (S ⬝ S ⬝ (S ⬝ un (un Q) ⬝ wb B) ⬝ (S ⬝ un Q ⬝ (S ⬝ S ⬝ (S ⬝ un (un Q) ⬝ wb B)))) ⬝
          (wb B ⬝ (S ⬝ S ⬝ (S ⬝ un (un Q) ⬝ wb B))),
        B ⬝ (S ⬝ un (un Q) ⬝ wb B),
        S ⬝ S ⬝ (S ⬝ un (un Q) ⬝ wb B) ⬝ (S ⬝ un (un Q) ⬝ wb B ⬝ (S ⬝ S ⬝ (S ⬝ un (un Q) ⬝ wb B))) ⬝
          (B ⬝ (S ⬝ un (un Q) ⬝ wb B)), y]) := .of_runH rfl

/-- **Design 2, second cycle**: `wb B` fires the made unit on the spent handle `S S h`; 9 steps to `B`, the live handle
`L` at entry 5. -/
theorem d2_next (B h L e : Term) :
    Hd 9 (wb B ⬝ (S ⬝ S ⬝ h) ⬝ L ⬝ e)
      (on B [S ⬝ S ⬝ h, h ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ h)) ⬝ (B ⬝ (S ⬝ S ⬝ h)),
        S ⬝ S ⬝ h ⬝ (B ⬝ (S ⬝ S ⬝ h)) ⬝ (h ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ h)) ⬝ (B ⬝ (S ⬝ S ⬝ h))),
        S ⬝ S ⬝ (S ⬝ S ⬝ h) ⬝ (S ⬝ S ⬝ h ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ h))) ⬝ (B ⬝ (S ⬝ S ⬝ h)), L, e]) := .of_runH rfl

end FetchLoop
