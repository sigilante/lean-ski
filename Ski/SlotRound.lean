import Ski.SlotLaw
open Term HnfS

/-!
# SlotRound: a round with a free continuation for every `k`, `n`; the exit; a PREPAID loop (not a loop by a fixed program)

Notes: `notes/UNIV-P4-FEEDBACK.md` §299 (PART 3).  Integrated from kernel-checked drafts (`Law.lean`,
namespace `C3`, which carried a private copy of the `SlotLaw` draft: that copy is NOT kept, `SlotLaw` is used instead;
`Rounds.lean`).  No script, no search, no enumeration.  Every run is a hand design checked by the kernel
(`.of_runH rfl`, or `view` on `runH … = some _` by `rfl`), or an induction / composition of such runs and `SlotLaw`.
Statements are unchanged from the drafts.

DEFINITIONS.  `T3 = S ⬝ KeepWalk.cc` (the same term as `Launch.T3`, `S (S (S S))`); `Yw U w = S (S (S U)) w`;
THE LEAD `Zl U w = S (S (S (S (Yw U w)) S)) T3` (`U` the input, `w` ANY continuation term); the visitor
`Vis w T' = S T' (w (S T'))`; `Zn U w 0 = w`, `Zn U w (m + 1) = Zl U (Zn U w m)` (`m` nested leads); the step count
`st k 0 = 0`, `st k (m + 1) = (34 k + 37) + st (k + 1) m`.  The made count `k` is carried as `S (tw S k)`.

PROVED (pure head steps `Hd`; `P`, `M`, `w`, `U`, `T` arbitrary unless a hypothesis says otherwise).
* `lead_start` (7 steps): `Zl U w ⬝ S T` ⇒ `U` on `[Vis w (un T), …]` (four entries named): the lead writes the unit,
  forms `S T'` (`T' = un T`) and fires the INPUT on the visitor.  `fire_vis` (5), `fall` (12): the pieces.
* `round` (hypotheses `1 ≤ k`, `k + 3 ≤ n`): `∃ X l, ∀ r`, from `Zl (tw P n) w ⬝ S (tw S k)` (then `r`), after exactly
  `34 k + 37` steps `w ⬝ S (tw S (k + 1)) ⬝ X` is at the head, then `l ++ r`, for ANY `w`.  Each round compares the
  `k + 1` made units with the input after its first unit (`n - 1` units), by `SlotLaw.slot_law` with the visitor as slot.
* `exit` (hypotheses `1 ≤ k`, `1 ≤ n`, `n ≤ k + 2`): `∃ l, ∀ r`, from `Zl (tw M n) w ⬝ S (tw S k)` the exit `M` is at the
  head after exactly `if n = k + 2 then 10 k + 24 else 10 n + 7` steps, on `l ++ r`.
* `rounds` (hypotheses `1 ≤ k`, `k + m + 2 ≤ n`): `∃ L, ∀ r`, from `Zn (tw P n) w m ⬝ S (tw S k)`, after exactly `st k m`
  steps `w ⬝ S (tw S (k + m))` is at the head, then `L ++ r`.
* `search` (input `n = j + 3 ≥ 3` units over `M`): `∃ l`, from `Zn (tw M (j + 3)) w (j + 1) ⬝ S (tw S 1)` the exit `M` is
  at the head after exactly `st 1 j + (10 (j + 3) + 4)` steps.  Rounds `k = 1 … n - 3` continue, round `n - 2` exits.
* Direct `rfl` instances (first checks; all subsumed by `round` / `exit`, kept as independent kernel runs):
  `round1` (71 steps, input 4), `round2` (105, input 5), `round3` (139, input 6), `three_rounds` (315 steps from
  `Zn (tw P 6) w 3 ⬝ S (tw S 1)` to `w ⬝ S (tw S 4) ⬝ X`), exits `exit1_eq` (34), `exit1_lt` (27), `exit2_eq` (44),
  `exit2_lt` (37), `exit3_eq_aux` (54).  Helpers `peel`, `peel_on`, `view` (read a computed run as a head on its last
  `k` entries).  The drafts' `unwind1/2/3` are NOT kept: they are the instances `m = 0` of `SlotLaw.unwind_one`
  (`unwind1`) and `SlotLaw.unwind_succ` with `j = 0`, `1` (`unwind2`, `unwind3`).

WHAT `search` IS: A PREPAID FOR-LOOP.  Its start holds `n - 2` nested lead frames and `n - 2` copies of the input (each
`Zl (tw M n) _` holds one), one `w`, one made unit: its size is quadratic in `n`.  It is NOT mu with restart by a fixed
program: the program grows with the input.  Not covered: `n = 0` (by any theorem here), `n = 1, 2` by `search` (only by
`exit` with one lead), and round `k = 0`.  That `w` is never called in `search` is not a theorem (the statement only
says that `M` is at the head at the stated step).  "At the head" says something only if the head of `w` (resp. `M`) is
not `S`.

THE MISSING PIECE (not built; AS STATED HERE, for every `s` and every `x`, it is IMPOSSIBLE for pure-S `w`, by
`NoQuine.no_open_piece`: see AFTER REVIEW 2 below, which states the weaker form that is still open): a term `w` with `w s x ⇒ Zl U w s` (the lead as its own
continuation).  With it, `round` would give a loop by a fixed program.  (The same piece in the other formats: §299.)

WHAT THIS IS NOT.  Not a loop by a fixed program; not a round law for a fixed start term; nothing about `w` beyond
"any term".  Nothing about machines or universality.
Sources: notes §299 (rounds, exit, prepaid loop) and §298 (`SlotLaw`); the parts and pinned dead ends in
the last section are from §296.
AFTER REVIEW (§301; this block corrects the prose above where they differ).  In `round` the term `X` is EXISTENTIAL
(in the proof `X = S S Q`; the statement does not export its shape).  `round` and `exit` together cover `k ≥ 1`,
`n ≥ 1`; `n = 0` and `k = 0` are not covered.  `w`'s named arguments are the wrapped counter and `X` only: `w` has the
input only if it holds it [SUPERSEDED: see AFTER REVIEW 3 below: too strong].  `search`: the size of the start is, by hand, `(n - 2) (5 n + |M| + 12) + |w| + c`.
REVIEW, kernel-checked in a separate file (not in this module): the frame count is a BUDGET: any `m ≥ n - 2` frames give `M`
at the same step, and with `m ≤ n - 3` frames `w` is at the head on the counter of `1 + m` units: a bounded search
whose bound is paid for in the start.  THE OPEN PIECE, precisely: a pure-S context `W` such that for `w = W[U]`, every
`σ = S T` and every `x`, `w σ x` reaches by head steps `Zl U w` on `σ :: J` (or the lead's step-7 state); it must hold
for every `x` because `X` is existential here.  [SUPERSEDED: see AFTER REVIEW 2 below: the piece as stated in this
sentence is IMPOSSIBLE for pure-S `w` (`NoQuine.no_open_piece`); a weaker form is open.]  Nothing in these modules refutes or confirms RETURN-N of §289 (other
format).  `Ncfp.no_fpc` does not exclude the open piece (it concerns `Y f = f (Y f)` under conversion).
AFTER REVIEW 2 (§313).  THE OPEN PIECE AS STATED ABOVE ("for every `σ = S T` and every `x`") IS IMPOSSIBLE for pure-S
`w`: `NoQuine.no_open_piece` (one instance with atoms).  What remains open is weaker and is what the loop needs: the
same reduction only for `σ = S (tw S k)` and the `x` that `round` actually supplies (pure-S terms, which `w` may fire),
with `round` restated to export `X`.
AFTER REVIEW 3 (§316).  "`w` has the input only if it holds it" was TOO STRONG: the input `U` is in neither named entry
of `w`, but in the proof `X = S S Q` with `Q` a chain of handles ending in a handle on the input after its first unit;
the statement does not export `X`.  `search_r` adds the form with further arguments.
-/

namespace SlotRound
open PausedCounter (un tw sg)
open ParityStack (Hd runH)
open SteeredLoop (on)
open SameCopy (over)
open SlotLaw (xv)

/-- `T3 = S (S (S S))`, the same term as `Launch.T3` (the draft's own definition, kept). -/
def T3 : Term := S ⬝ KeepWalk.cc
def Yw (U w : Term) : Term := S ⬝ (S ⬝ (S ⬝ U)) ⬝ w
/-- The lead for the input `U` and the continuation `w`. -/
def Zl (U w : Term) : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ Yw U w) ⬝ S)) ⬝ T3
/-- The visitor handed to the input: the handle on the made tower `T'` whose slot is the continuation on `S T'`. -/
def Vis (w T' : Term) : Term := S ⬝ T' ⬝ (w ⬝ (S ⬝ T'))

/-- Lead: 7 steps to the input on the visitor. -/
theorem lead_start (U w T : Term) :
    Hd 7 (Zl U w ⬝ (S ⬝ T))
      (on U [Vis w (un T), w ⬝ (S ⬝ un T) ⬝ Vis w (un T), un T ⬝ (S ⬝ un T), S ⬝ T ⬝ un T]) := .of_runH rfl

/-- The input's first unit fires the visitor: 5 steps to the made tower on the handle input with slot the visitor. -/
theorem fire_vis (P0 T' W y : Term) : ∃ j,
    Hd 5 (un P0 ⬝ (S ⬝ T' ⬝ W) ⬝ y)
      (on (T' ⬝ (S ⬝ P0 ⬝ (S ⬝ T' ⬝ W)) ⬝ (W ⬝ (S ⬝ P0 ⬝ (S ⬝ T' ⬝ W)))) [y, j]) := ⟨_, .of_runH rfl⟩

/-- The return falls through the visitor: `S (un (un A)) W` called on the transparent `X = S S Q`:
12 steps to `W X` at the head. -/
theorem fall (A W Q e1 e2 : Term) : ∃ j1 j2 j3 j4 j5,
    Hd 12 (S ⬝ un (un A) ⬝ W ⬝ xv Q ⬝ e1 ⬝ e2)
      (on (W ⬝ xv Q) [j1, j2, j3, j4, j5, e1, e2]) := ⟨_, _, _, _, _, .of_runH rfl⟩

/-- **THE ROUND WITH A FREE CONTINUATION**, every `k ≥ 1`, every input of `n ≥ k + 3` units over any `P`, any `w`:
from the lead on the made count `k` (as `S (tw S k)`), after exactly `34 k + 37` steps the continuation `w` is at the
head on the made count `k + 1` (as `S (tw S (k + 1))`), then one junk term, then junk. -/
theorem round (P w : Term) {k n : Nat} (hk : 1 ≤ k) (hn : k + 3 ≤ n) : ∃ X l, ∀ r,
    Hd (34 * k + 37) (on (Zl (tw P n) w ⬝ (S ⬝ tw S k)) r) (on (w ⬝ (S ⬝ tw S (k + 1)) ⬝ X) (l ++ r)) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := lead_start (tw P (m + 1)) w (tw S (i + 1))
  obtain ⟨j, h2⟩ := fire_vis (tw P m) (tw S (i + 2)) (w ⬝ (S ⬝ tw S (i + 2)))
    (w ⬝ (S ⬝ un (tw S (i + 1))) ⬝ Vis w (un (tw S (i + 1))))
  obtain ⟨Q, l3, h3⟩ := SlotLaw.slot_law P (Vis w (tw S (i + 2)))
    (w ⬝ (S ⬝ tw S (i + 2)) ⬝ (S ⬝ tw P m ⬝ Vis w (tw S (i + 2)))) (k := i + 2) (n := m) (by omega) (by omega)
  rw [if_neg (by omega)] at h3
  obtain ⟨j1, j2, j3, j4, j5, h4⟩ := fall (tw S i) (w ⬝ (S ⬝ tw S (i + 2))) Q
    (S ⬝ tw P (m - 2) ⬝ (Vis w (tw S (i + 2)) ⬝ xv Q)) (xv Q ⬝ (Vis w (tw S (i + 2)) ⬝ xv Q))
  refine ⟨xv Q, [j1, j2, j3, j4, j5, S ⬝ tw P (m - 2) ⬝ (Vis w (tw S (i + 2)) ⬝ xv Q), xv Q ⬝ (Vis w (tw S (i + 2)) ⬝ xv Q)] ++ (l3 ++ ([w ⬝ (S ⬝ un (tw S (i + 1))) ⬝ Vis w (un (tw S (i + 1))), j] ++ [un (tw S (i + 1)) ⬝ (S ⬝ un (tw S (i + 1))), S ⬝ tw S (i + 1) ⬝ un (tw S (i + 1))])), fun r => ?_⟩
  have a1 := over h1 r
  have a2 := over h2 ([un (tw S (i + 1)) ⬝ (S ⬝ un (tw S (i + 1))), S ⬝ tw S (i + 1) ⬝ un (tw S (i + 1))] ++ r)
  have a3 := h3 ([w ⬝ (S ⬝ un (tw S (i + 1))) ⬝ Vis w (un (tw S (i + 1))), j] ++
    ([un (tw S (i + 1)) ⬝ (S ⬝ un (tw S (i + 1))), S ⬝ tw S (i + 1) ⬝ un (tw S (i + 1))] ++ r))
  have a4 := over h4 (l3 ++ ([w ⬝ (S ⬝ un (tw S (i + 1))) ⬝ Vis w (un (tw S (i + 1))), j] ++
    ([un (tw S (i + 1)) ⬝ (S ⬝ un (tw S (i + 1))), S ⬝ tw S (i + 1) ⬝ un (tw S (i + 1))] ++ r)))
  have a := ((a1.trans a2).trans a3).trans a4
  have e : 7 + 5 + (34 * (i + 2) - 21) + 12 = 34 * (i + 1) + 37 := by omega
  rw [e] at a
  simpa [List.append_assoc] using a

/-- **THE EXIT**, every `k ≥ 1`, input of `1 ≤ n ≤ k + 2` units over `M`: `M` at the head after exactly
`10 k + 24` steps (`n = k + 2`) resp. `10 n + 7` steps (`n < k + 2`). -/
theorem exit (M w : Term) {k n : Nat} (hk : 1 ≤ k) (h1n : 1 ≤ n) (hn : n ≤ k + 2) : ∃ l, ∀ r,
    Hd (if n = k + 2 then 10 * k + 24 else 10 * n + 7) (on (Zl (tw M n) w ⬝ (S ⬝ tw S k)) r) (on M (l ++ r)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := lead_start (tw M (m + 1)) w (tw S k)
  obtain ⟨j, h2⟩ := fire_vis (tw M m) (tw S (k + 1)) (w ⬝ (S ⬝ tw S (k + 1)))
    (w ⬝ (S ⬝ un (tw S k)) ⬝ Vis w (un (tw S k)))
  obtain ⟨l3, h3⟩ := SlotLaw.exit_law M (Vis w (tw S (k + 1)))
    (w ⬝ (S ⬝ tw S (k + 1)) ⬝ (S ⬝ tw M m ⬝ Vis w (tw S (k + 1)))) (k := k + 1) (n := m) (by omega) (by omega)
  refine ⟨l3 ++ ([w ⬝ (S ⬝ un (tw S k)) ⬝ Vis w (un (tw S k)), j] ++
    [un (tw S k) ⬝ (S ⬝ un (tw S k)), S ⬝ tw S k ⬝ un (tw S k)]), fun r => ?_⟩
  have a1 := over h1 r
  have a2 := over h2 ([un (tw S k) ⬝ (S ⬝ un (tw S k)), S ⬝ tw S k ⬝ un (tw S k)] ++ r)
  have a3 := h3 ([w ⬝ (S ⬝ un (tw S k)) ⬝ Vis w (un (tw S k)), j] ++
    ([un (tw S k) ⬝ (S ⬝ un (tw S k)), S ⬝ tw S k ⬝ un (tw S k)] ++ r))
  have a := (a1.trans a2).trans a3
  have e : 7 + 5 + (if m = k + 1 then 10 * (k + 1) + 2 else 10 * m + 5) =
      (if m + 1 = k + 2 then 10 * k + 24 else 10 * (m + 1) + 7) := by
    by_cases h : m = k + 1
    · rw [if_pos h, if_pos (by omega)]; omega
    · rw [if_neg h, if_neg (by omega)]; omega
  rw [e] at a
  simpa [List.append_assoc] using a

/-! ## The prepaid loop: one lead per round in the start -/

/-- `m` nested leads over a last continuation `w`. -/
def Zn (U w : Term) : Nat → Term
  | 0 => w
  | m + 1 => Zl U (Zn U w m)

/-- Steps of `m` rounds from made count `k`. -/
def st (k : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => (34 * k + 37) + st (k + 1) m

/-- **`m` ROUNDS**: from `m` nested leads on the made count `k ≥ 1`, input of `n ≥ k + m + 2` units: after exactly
`st k m` steps the last continuation `w` is at the head on the made count `k + m`. -/
theorem rounds (P w : Term) (n : Nat) : ∀ (m k : Nat), 1 ≤ k → k + m + 2 ≤ n → ∃ L, ∀ r,
    Hd (st k m) (on (Zn (tw P n) w m ⬝ (S ⬝ tw S k)) r) (on (w ⬝ (S ⬝ tw S (k + m))) (L ++ r))
  | 0, k, _, _ => ⟨[], fun r => .refl _⟩
  | m + 1, k, hk, hn => by
    obtain ⟨X, l, h1⟩ := round P (Zn (tw P n) w m) (k := k) (n := n) hk (by omega)
    obtain ⟨L, h2⟩ := rounds P w n m (k + 1) (by omega) (by omega)
    refine ⟨L ++ X :: l, fun r => ?_⟩
    have a := (h1 r).trans (h2 (X :: (l ++ r)))
    have e : k + 1 + m = k + (m + 1) := by omega
    rw [e] at a
    simpa [List.append_assoc, st, Zn] using a

/-- **THE PREPAID SEARCH**: input of `n ≥ 3` units over `M`; the start holds `n - 2` nested leads (the last
continuation `w`; that `w` is never called is NOT stated).  Rounds `k = 1 … n - 3` continue; round `k = n - 2` exits: `M` is at the head after
exactly `st 1 (n - 3) + 10 n + 4` steps. -/
theorem search (M w : Term) (j : Nat) : ∃ l,
    Hd (st 1 j + (10 * (j + 3) + 4)) (Zn (tw M (j + 3)) w (j + 1) ⬝ (S ⬝ tw S 1)) (on M l) := by
  have hz : ∀ m, Zn (tw M (j + 3)) w (m + 1) = Zn (tw M (j + 3)) (Zl (tw M (j + 3)) w) m := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => show Zl _ (Zn _ w (m + 1)) = Zl _ (Zn _ _ m); rw [ih]
  obtain ⟨L, h1⟩ := rounds M (Zl (tw M (j + 3)) w) (j + 3) j 1 (by omega) (by omega)
  obtain ⟨l, h2⟩ := exit M w (k := 1 + j) (n := j + 3) (by omega) (by omega) (by omega)
  rw [if_pos (by omega)] at h2
  rw [hz]
  have a := (h1 []).trans (h2 (L ++ []))
  have e : st 1 j + (10 * (1 + j) + 24) = st 1 j + (10 * (j + 3) + 4) := by omega
  rw [e] at a
  exact ⟨_, a⟩


/-! ## Direct `rfl` instances (from the draft `Rounds.lean`) -/

def peel : Nat → Term → List Term → Term × List Term
  | k + 1, f ⬝ x, acc => peel k f (x :: acc)
  | _, t, acc => (t, acc)

theorem peel_on : ∀ (k : Nat) (t : Term) (acc : List Term), on (peel k t acc).1 (peel k t acc).2 = on t acc
  | 0, t, acc => rfl
  | k + 1, S, acc => rfl
  | k + 1, K, acc => rfl
  | k + 1, I, acc => rfl
  | k + 1, f ⬝ x, acc => by
    show on (peel k f (x :: acc)).1 (peel k f (x :: acc)).2 = _
    rw [peel_on k f (x :: acc)]; rfl

theorem view {n : Nat} {t : Term} (k : Nat) (v : Term) (h : runH n t = some v) (y : Term) (es : List Term)
    (hp : peel k v [] = (y, es)) : Hd n t (on y es) := by
  have h1 := Hd.of_runH h
  have h2 := peel_on k v []
  rw [hp] at h2
  rw [h2]; exact h1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Round with made count 1 (compares 2 units with the input after one unit; input at least 4 units): 71 steps. -/
theorem round1 (P w : Term) : ∃ X l,
    Hd 71 (Zl (tw P 4) w ⬝ (S ⬝ tw S 1)) (on (w ⬝ (S ⬝ tw S 2) ⬝ X) l) :=
  ⟨_, _, view 28 _ rfl _ _ rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem round2 (P w : Term) : ∃ X l,
    Hd 105 (Zl (tw P 5) w ⬝ (S ⬝ tw S 2)) (on (w ⬝ (S ⬝ tw S 3) ⬝ X) l) :=
  ⟨_, _, view 42 _ rfl _ _ rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem round3 (P w : Term) : ∃ X l,
    Hd 139 (Zl (tw P 6) w ⬝ (S ⬝ tw S 3)) (on (w ⬝ (S ⬝ tw S 4) ⬝ X) l) :=
  ⟨_, _, view 56 _ rfl _ _ rfl⟩

/-! ## Exits: the exit `M` at the head when the input has at most `k + 2` units (made count `k`) -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem exit1_eq (M w : Term) : ∃ l, Hd 34 (Zl (tw M 3) w ⬝ (S ⬝ tw S 1)) (on M l) := ⟨_, view 14 _ rfl _ _ rfl⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem exit1_lt (M w : Term) : ∃ l, Hd 27 (Zl (tw M 2) w ⬝ (S ⬝ tw S 1)) (on M l) := ⟨_, view 12 _ rfl _ _ rfl⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem exit2_eq (M w : Term) : ∃ l, Hd 44 (Zl (tw M 4) w ⬝ (S ⬝ tw S 2)) (on M l) := ⟨_, view 18 _ rfl _ _ rfl⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem exit2_lt (M w : Term) : ∃ l, Hd 37 (Zl (tw M 3) w ⬝ (S ⬝ tw S 2)) (on M l) := ⟨_, view 16 _ rfl _ _ rfl⟩

/-- Rounds 1 → 2 → 3 → (start of) 4 from one start, input of at least 6 units, any last continuation `w`:
after exactly 71 + 105 + 139 = 315 steps `w` is at the head on the made count 4 (as `S (tw S 4)`). -/
theorem three_rounds (P w : Term) : ∃ X l,
    Hd 315 (Zn (tw P 6) w 3 ⬝ (S ⬝ tw S 1)) (on (w ⬝ (S ⬝ tw S 4) ⬝ X) l) := by
  obtain ⟨X1, l1, h1⟩ := round1 (tw P 2) (Zn (tw P 6) w 2)
  obtain ⟨X2, l2, h2⟩ := round2 (tw P 1) (Zn (tw P 6) w 1)
  obtain ⟨X3, l3, h3⟩ := round3 P w
  have h2' := over h2 (X1 :: l1)
  have h3' := over h3 (X2 :: (l2 ++ X1 :: l1))
  have h : Hd (71 + 105 + 139) (Zn (tw P 6) w 3 ⬝ (S ⬝ tw S 1)) (on (w ⬝ (S ⬝ tw S 4) ⬝ X3) (l3 ++ X2 :: (l2 ++ X1 :: l1))) :=
    (h1.trans h2').trans h3'
  exact ⟨X3, _, h⟩

/-- The exit in round 3 alone, input of exactly 5 units: from the round-3 start, `M` at the head after 54 steps (its composition with `round1`, `round2` is not stated here). -/
theorem exit3_eq_aux (M w : Term) : ∃ l, Hd 54 (Zl (tw M 5) w ⬝ (S ⬝ tw S 3)) (on M l) := by
  exact ⟨_, view 22 _ rfl _ _ rfl⟩

/-- `search` with further arguments: the form "there is `l` such that for every `r`" (paper S35, review §316). -/
theorem search_r (M w : Term) (j : Nat) : ∃ l, ∀ r,
    Hd (st 1 j + (10 * (j + 3) + 4)) (on (Zn (tw M (j + 3)) w (j + 1) ⬝ (S ⬝ tw S 1)) r) (on M (l ++ r)) := by
  obtain ⟨l, h⟩ := search M w j
  exact ⟨l, fun r => over h r⟩

end SlotRound
