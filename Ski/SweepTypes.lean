import Ski.FreeRound
import Ski.SlotLaw
import Ski.OpenLetter
import Ski.WordReader
import Ski.Predecessor
import Ski.SpineQueue
import Ski.ForLoop
import Ski.WordLoop
import Ski.Race
open Term HnfS

/-!
# SweepTypes: a write-and-continue unit on a run-time rest, its junk and returns, and an eight-state automaton

All runs are plain head runs (`ParityStack.Hd`: `n` head steps, every term before the last one `S`-headed),
hand-built and pinned by `.of_runH rfl` with symbolic parameters, or composed from such pins.  `K` occurs only as an
inert mark.  The blank `ub = S S (S S)`, the writer letter `ql` and `blank_step` are `WordLoop`'s.

WHAT IS PROVED.
(1) THE SWEEP UNIT `sw = S (S S) S` (4 leaves, `sw_pure`).  `sw_step`: `sw T α` reaches `T X` with `α X` behind,
`X = T (S T) α`, in 4 steps: the RUN-TIME rest `T` is called on a new passenger made of the old one.  `sw_ctx`:
`sw T` reaches `ql (T (S T)) T` in 2 steps.  The families `sweep3` (`S (S S) q`) and `fam` (`S (rc n) q`, with
`rc`, `fib`, `fib_shift`, `comb_step`, `comb_run`).  Words over the letters write `w` (`sw`) and blank `b` (`ub`),
tower `tw B s` on a bottom `B` (head of the list = top letter): `pass_junk` (one full pass, any bottom, passenger and
anything behind: after exactly `cost s` steps, 4 per write and 2 per blank, the bottom is called on the written
passenger `wr B s α` with the junk `junk B s α` behind, one entry per letter, the entry of the letter next to the
bottom first), `junk_len`, `pass` (the same with the junk stated only by its length), `junk_wb` (the junk of
`[w, b]`), `tw_snoc`, `wr_snoc_w`.  In context form (the rest static): `append_step`, `spine_step`, `spine_write`,
`spine_headed`, `tower_is_ctx`.
(2) LAWS FOR AN INERT REST (the rest is the mark `K`).  `hd0`, `hd_last`, `ke_step`, `head_law`, `nf_head`,
`split2`, `split3`, `tail_split`, `fam_unreach`, `sweep_unique`, `no_spine_unit`; their scope: `behind_trivial`,
`behind_sw`, `pure_rest_other`, `pure_rest_other_ne`, `written_not_ctx`, `two_entries`, `no_clean_return`,
`kappa_wall`, `kappa_wall_c`.
(3) RETURNS OVER THE BOTTOM `S S`.  The written blank `u = S S (S (S S))` (`u_pure`, `u_step`, `u_written`), the
words `W1 = sw (S S)`, `W2 = sw W1` (`W2_pure`), `W3 = sw W2`, `T1 = ub (S S)`.  Pins `ret1`, `ret_b`, `ret2`,
`wr_W2`, `bot_E`.  The return types `RetA`, `RetB` with `W1_A`, `sw_A_B`, `blank_A_B`, `kappa_A`.  Restart loops:
`Restart`, `Blank`, `Tr`, `Tr.self`, `RetB.restart`, `blank_u`, `pw`, `walk`, `round`, `tcost`, `rounds`,
`tcost_ge`; `W2_B`, `W2_restart`, `W2_round`, `W2_uniform`, `walk_len`, `W2_round_len`.  Three writes: `Q`,
`Q_step`, `Q_restart`, `kappa2_falls`, `W3_falls`, `W3_rounds`, `W3_endless`, `W3_no_return`,
`above_W3_no_return`.
(4) THE AUTOMATON.  Pins `S1`, `bot2`; `R2`, `R2.blank`, the types `TyBw`, `TyBb`, `TyWW`, `TyD` (wrapper `cD`) with
`bw_Bw`, `bb_Bb`, `ww_WW`, `wb_D`.  Endless runs: `Rch`, `Rch1` (with `refl`, `trans`, `step`, `mk`), `E_step`,
`E_step1`, `endless_of_unbounded`, `endless_of_inv`, `Thru` (transparency; `Thru.refl`, `Thru.pre`, `thru_u`),
`restart_fall`, `Fall`, `Fall.blank`, `Fall.write`, `Fall.no_return`.  A write over each two-letter type falls:
`jBw_thru`, `sw_Bw_fall`, `QT`, `QT_step`, `jWW_falls`, `sw_WW_fall`, `sw_Bb_fall`, `sw_D_fall`.  The automaton:
`Ty`, `δ`, `ty`, `δn`, `tn`, `Has`, `has_step`, `automaton`; `lvl`, `δ_F`, `w_deep`, `δ_absorb`, `two_deep`,
`len_deep`, `deep_len`, `ty_absorb`, `ty_F_iff`; `δ_ne_E`, `returns`, `falls`, `no_return`, `excl`, `tn_le`.
Appended words: `run`, `run_append`, `ty_run`, `δ_mono`, `run_mono`, `lvl_le`, `fix3`, `pwr`, `run_pwr3`,
`run_pwr_stable`, `ty_stable`, `exit_round`, `loop_type`, `w_rounds`, `sharp`; the eight words of length three
(`www_falls`, `wbw_falls`, `wwb_falls`, `wbb_falls`, `bww_WW`, `bbw_Bw`, `bwb_D`, `bbb_Bb`).  What the format
carries: `bt`, `bj`, `bj_len`, `blank_tower`, `bj_call`.

THE READING.
The written passenger is a nest of suspended runs of the old rests: `wr B s α = T_k (S T_k) (… (T_1 (S T_1) α))` over
the WRITE letters, `T_i` the tower below letter `i`, the old passenger innermost and the write next to the bottom
outermost (`wr`, `wr_snoc_w`); a blank leaves no trace in it, so with blanks the junk length `|s|` is not a function
of the written passenger.
`sweep_unique`: if `U K` reaches `S (S K) c`, then `U = S (S K)`, `c = K` (no step), or `U = S (S S) S` after exactly
2 steps and `c = K (S K)`, headed by the rest.  This uniqueness law holds for a rest that is an inert atom, the
unit's only argument, with nothing behind (the Q-letter is the whole term).  With entries behind it says nothing,
and there are trivial escapes: `sw K K` reaches `S (S K) (K (S K)) K` (`behind_sw`), and the unit `S (S (S K))`,
which carries `K`, reaches `S (S K) α (K α)` from `U K α` in one step (`behind_trivial`).  For a pure rest the law
is false: `S (S S S) S S` reaches `S (S S) (S S (S S))` in 3 steps, and `S (S S S) S ≠ sw` (`pure_rest_other`,
`pure_rest_other_ne`).  "The only unit that turns a uniform rest into a Q-letter" holds in this scope only.  In the
same scope `T (S T)` makes no Q-letter of the mark rest, for every `T` (`written_not_ctx`); this does not exclude
`T (S T) T' α'` reaching `T' (c α')` by another route.  `no_spine_unit`, same scope: no run of positive length from
`U K` reaches `S (S (S K)) b`.
Any run of at least one step ends on at least two entries (`two_entries`), so no run of at least one step ends at
`K e` with nothing behind (`no_clean_return`): a return reaches the rest with junk behind.  `kappa_wall`: a K-free
written unit `X s`, used uniformly in the rest (instance rest := `K`) on a K-free passenger `π`, that brings `K` to
the head on a K-free first entry `e'`, has `e'` headed by `π` (`ForLoop.passenger_law`); with `e' = c π`, `c` K-free:
`c π` is `π`-headed (`kappa_wall_c`).  Units whose new passenger contains the rest, or is `π`-headed, or that carry a
copy of their rest, are not excluded.
`W2_round`: the fixed pure-S word `W2 = sw (sw (S S))` (10 leaves) on `k` written blanks `u` over itself reaches
itself on `k + 1` blanks after exactly `23 + 2 k` steps, anything behind.  This is a restart-plus-blank loop of the
same kind as `WordLoop`'s (`WordLoop.M_step` on `ub`), with another restart and blank, assembled from sweep letters;
the new blank `u y` is the passenger that the write `sw (S S)` leaves on `y` (`u_written`).  Nothing is tested:
`W2 y` reaches `y (u y)` in 23 steps for every `y` (`W2_uniform`); the count only lengthens the walk, and round `k`
leaves exactly `6 + k` junk entries (`W2_round_len`), never consulted.  `W3_rounds` is the same restart-and-blank
loop on `Q`, not a clock with unbounded storage.
THE AUTOMATON.  Scope: head S-steps; towers `tw (S S) s` of the letters `sw = S (S S) S`, `ub = S S (S S)` (head of
the list = top); for EVERY passenger and any tail: if some write has at least two letters below, the run is endless
(`falls`, `ty_F_iff`); otherwise, for `s ≠ []`, the passenger is at the head after exactly `tn s ≤ 2 |s| + 23` steps
with its first two entries fixed by the type (`automaton`) and the first in one of four forms (`returns`).  The junk
is existential and grows by one per top blank (`blank_tower`).  The loop corollary concerns tests on the TYPE only
of appended words `s₁ V^n s₂`.  Other bottoms, letters, written units, and passengers reading past two entries: not
covered.  "Exactly `tn s` steps" means that the term is headed by the passenger `β` at step `tn s`; this is the
FIRST arrival only for passengers that are not `S`-headed (e.g. `K`).  Returning words do not fall (`excl`).  The
empty word is outside `returns`: `bot_E`, the entry behind is called.  `exit_round` concerns tests of the type alone:
if a test of the type of `s₁ V^n s₂` holds at some round `n`, it holds at a round `m ≤ 3`; the bound 3 is attained
(`w_rounds`, `sharp`).
WHAT IS NOT COVERED.  Other bottoms than `S S` (for the automaton and the returns), other letters, written units
(`u`, `T (S T)`) as letters, passengers that read past the first two entries, exits that read the junk or the step
count.  The junk count handed over by `blank_tower` (exactly `i` entries for `i` top blanks, each a handle `bj_call`
that calls the passenger) is untested, and no law here limits a test of it.  Nothing here concerns universality.

AFTER REVIEW.  All results elaborate with no `sorry`, under propext / Quot.sound only.  Statements were restated from
the Lean and the load-bearing runs re-derived by hand or by separate pins: `sw_step` (4 steps); the pass on `[w, b]` (6 steps, junk
`[S S B X, α X]`, `X = ub B (S (ub B)) α`) and on `[b, w]` (junk: the entry of the letter next to the bottom
first); `ret1` (6 steps); `bw_Bw` (8 steps, every step); `wb_D` (25 = 4 + 6 + 6 + 1 + 6 + 2 steps, 6 junk entries);
`W2_round` directly at `k = 0, 1, 2` (23, 25, 27 steps; 6, 7, 8 junk entries); `kappa2_falls` (23 + 1 + 23 + 9 = 56)
and `W3_falls` (4 + 23 + 56 = 83).  `sweep_unique` is complete: every backward step is given by the predecessor rule
(`Predecessor.pred_iff`, an iff), and the tree closes at `S (S S) S` (2 steps) or the trivial start; its scope is
stated above.  By hand (not in Lean): no pure-S unit reaches a Q-letter with a K-free wrapper and one entry behind;
two or more entries behind are not settled.  `W3_no_return` follows from `W3_endless` by determinism and extends to
every word whose three letters next to the bottom are writes (`above_W3_no_return`); the automaton decides every
other word over `S S`, including words with blanks between writes.  `sw_D_fall`'s invariant (`T a` with `a`
transparent over `T`, at least `n > 0` steps a round) and `endless_of_inv` were checked in full.  The 16 cells of the
table: six concrete pins or identities (from E, A, P), four symbolic blank cells (`R2.blank`), two absorbing cells
(`Fall.blank`, `Fall.write`), four symbolic falls.  The sharpness of 3 is `w_rounds` with the test `(· = F)`
(`sharp`).  No claim about universality.
-/

namespace SweepTypes
open ParityStack (Hd)
open ParityReader (hdS hdK hdK_of_hdS)
open SteeredLoop (on)
open SameCopy (over)
open GrowthWall (hd args hd_on args_on on_hd_args)
open FreeRound (hasK)
open PassiveNoGo (Pre)
open Race (Endless)
open WordLoop (ub ql blank_step)

/-! ## 1. The sweep unit -/

/-- The sweep unit. -/
def sw : Term := S ⬝ (S ⬝ S) ⬝ S

/-- The sweep unit is pure, 4 leaves. -/
theorem sw_pure : PureS sw := .app (.app .S (.app .S .S)) .S

/-- THE FAMILY `S (S S) q` (3 steps, any `q`, rest, passenger): `q` on the rest, the passenger, and the SUSPENDED RUN
`T (q T) α` (the rest on the passenger `q T`, the old passenger behind). -/
theorem sweep3 (q T α : Term) :
    Hd 3 (S ⬝ (S ⬝ S) ⬝ q ⬝ T ⬝ α) (on (q ⬝ T ⬝ α) [T ⬝ (q ⬝ T) ⬝ α]) := .of_runH rfl

/-- The sweep unit turns its RUN-TIME rest into a Q-letter (a one-hole context around the rest). -/
theorem sw_ctx (T : Term) : Hd 2 (sw ⬝ T) (ql (T ⬝ (S ⬝ T)) T) := .of_runH rfl

/-- **WRITE AND CONTINUE** (4 steps, any rest, any passenger): the rest is called on the new passenger
`T (S T) α`; one junk entry behind. -/
theorem sw_step (T α : Term) :
    Hd 4 (sw ⬝ T ⬝ α) (on (T ⬝ (T ⬝ (S ⬝ T) ⬝ α)) [α ⬝ (T ⬝ (S ⬝ T) ⬝ α)]) := .of_runH rfl

/-- The right combs. -/
def rc : Nat → Term
  | 0 => S
  | n + 1 => S ⬝ rc n

/-- The rotation `(P, Q) ↦ (Q, P Q)`. -/
def fib (P Q : Term) : Nat → Term
  | 0 => P
  | 1 => Q
  | n + 2 => fib P Q n ⬝ fib P Q (n + 1)

theorem fib_shift (P Q : Term) : ∀ k, fib Q (P ⬝ Q) k = fib P Q (k + 1) ∧ fib Q (P ⬝ Q) (k + 1) = fib P Q (k + 2)
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := fib_shift P Q k
    refine ⟨h2, ?_⟩
    show fib Q (P ⬝ Q) k ⬝ fib Q (P ⬝ Q) (k + 1) = fib P Q (k + 1) ⬝ fib P Q (k + 2)
    rw [h1, h2]

theorem comb_step (x P Q : Term) : Hd 1 (S ⬝ x ⬝ P ⬝ Q) (x ⬝ Q ⬝ (P ⬝ Q)) := .of_runH rfl

theorem comb_run : ∀ (k : Nat) (P Q : Term), Hd k (rc k ⬝ P ⬝ Q) (S ⬝ fib P Q k ⬝ fib P Q (k + 1))
  | 0, _, _ => .refl _
  | k + 1, P, Q => by
    have h := comb_run k Q (P ⬝ Q)
    rw [(fib_shift P Q k).1, (fib_shift P Q k).2] at h
    exact ((comb_step (rc k) P Q).trans h).cast (Nat.add_comm 1 k)

/-- **THE COMB FAMILY**: the unit `S (rc n) q` on a rest `T` reaches, after `n + 1` steps, the two-entry normal form
`S e_n e_(n+1)`, `e_0 = T`, `e_1 = q T`, `e_(n+2) = e_n e_(n+1)`.  `n = 0`: `S T (q T)`; `n = 1`:
`S (q T) (T (q T))` (`sweep3`); `n = 2`: `S (T (q T)) (q T (T (q T)))`. -/
theorem fam (n : Nat) (q T : Term) :
    Hd (n + 1) (S ⬝ rc n ⬝ q ⬝ T) (S ⬝ fib T (q ⬝ T) n ⬝ fib T (q ⬝ T) (n + 1)) :=
  ((comb_step (rc n) q T).trans (comb_run n T (q ⬝ T))).cast (Nat.add_comm 1 n)

/-! ### One full pass, all words, with the junk -/

/-- Letters: write, blank. -/
inductive Lt
  | w
  | b

def unit : Lt → Term
  | .w => sw
  | .b => ub

/-- The tower of a word on the bottom `B`; the first letter of the list on top. -/
def tw (B : Term) : List Lt → Term
  | [] => B
  | x :: s => unit x ⬝ tw B s

/-- The written passenger. -/
def wr (B : Term) : List Lt → Term → Term
  | [], α => α
  | .w :: s, α => wr B s (tw B s ⬝ (S ⬝ tw B s) ⬝ α)
  | .b :: s, α => wr B s α

def cost : List Lt → Nat
  | [] => 0
  | .w :: s => 4 + cost s
  | .b :: s => 2 + cost s

/-- THE JUNK, explicit; the entry of the letter next to the bottom first.  A write at the rest `T` on the passenger
`α` leaves `α X`, `X = T (S T) α`; a blank leaves `S S T α`. -/
def junk (B : Term) : List Lt → Term → List Term
  | [], _ => []
  | .w :: s, α => junk B s (tw B s ⬝ (S ⬝ tw B s) ⬝ α) ++ [α ⬝ (tw B s ⬝ (S ⬝ tw B s) ⬝ α)]
  | .b :: s, α => junk B s α ++ [S ⬝ S ⬝ tw B s ⬝ α]

theorem junk_len (B : Term) : ∀ (s : List Lt) (α : Term), (junk B s α).length = s.length
  | [], _ => rfl
  | .w :: s, α => by
    show (junk B s _ ++ [_]).length = s.length + 1
    rw [List.length_append, junk_len B s]; rfl
  | .b :: s, α => by
    show (junk B s _ ++ [_]).length = s.length + 1
    rw [List.length_append, junk_len B s]; rfl

/-- **ONE FULL PASS WITH THE JUNK EXPLICIT** (all words, any bottom, any passenger, anything behind): every write
writes and the rest continues on the written passenger; the bottom is called on `wr B s α`, the junk behind. -/
theorem pass_junk (B : Term) : ∀ (s : List Lt) (α : Term) (r : List Term),
    Hd (cost s) (on (tw B s ⬝ α) r) (on (B ⬝ wr B s α) (junk B s α ++ r))
  | [], _, _ => .refl _
  | .w :: s, α, r => by
    have h := pass_junk B s (tw B s ⬝ (S ⬝ tw B s) ⬝ α) ([α ⬝ (tw B s ⬝ (S ⬝ tw B s) ⬝ α)] ++ r)
    show Hd (4 + cost s) _ (on _ ((junk B s _ ++ [_]) ++ r))
    rw [List.append_assoc]
    exact (over (sw_step (tw B s) α) r).trans h
  | .b :: s, α, r => by
    have h := pass_junk B s α ([S ⬝ S ⬝ tw B s ⬝ α] ++ r)
    show Hd (2 + cost s) _ (on _ ((junk B s _ ++ [_]) ++ r))
    rw [List.append_assoc]
    exact (over (blank_step (tw B s) α) r).trans h

/-- **ONE FULL PASS** (the junk by its length): exactly `|s|` junk entries between the bottom's passenger and what
stood behind. -/
theorem pass (B : Term) (s : List Lt) (α : Term) (r : List Term) :
    ∃ j : List Term, j.length = s.length ∧ Hd (cost s) (on (tw B s ⬝ α) r) (on (B ⬝ wr B s α) (j ++ r)) :=
  ⟨junk B s α, junk_len B s α, pass_junk B s α r⟩

/-- The junk of `[w, b]`, the blank's entry (next to the bottom) first; written passenger and cost. -/
theorem junk_wb (B α : Term) :
    junk B [.w, .b] α = [S ⬝ S ⬝ B ⬝ (ub ⬝ B ⬝ (S ⬝ (ub ⬝ B)) ⬝ α), α ⬝ (ub ⬝ B ⬝ (S ⬝ (ub ⬝ B)) ⬝ α)]
    ∧ wr B [.w, .b] α = ub ⬝ B ⬝ (S ⬝ (ub ⬝ B)) ⬝ α ∧ cost [.w, .b] = 6 := ⟨rfl, rfl, rfl⟩

theorem tw_snoc (B : Term) (x : Lt) : ∀ s : List Lt, tw B (s ++ [x]) = tw (unit x ⬝ B) s
  | [] => rfl
  | y :: s => congrArg (unit y ⬝ ·) (tw_snoc B x s)

/-- THE SHAPE OF THE WRITTEN PASSENGER: if the last letter writes, the written passenger is the BOTTOM applied to
`S B` and the passenger written by the letters above: its top unit is `B (S B)`, a suspended call of the bottom. -/
theorem wr_snoc_w (B : Term) : ∀ (s : List Lt) (α : Term), wr B (s ++ [.w]) α = B ⬝ (S ⬝ B) ⬝ wr (sw ⬝ B) s α
  | [], _ => rfl
  | .w :: s, α => by
    show wr B (s ++ [.w]) (tw B (s ++ [.w]) ⬝ (S ⬝ tw B (s ++ [.w])) ⬝ α) = _
    rw [tw_snoc, wr_snoc_w B s]
    rfl
  | .b :: s, α => wr_snoc_w B s α

/-! ### The write in context form (the rest static) -/

/-- The entry behind the passenger is appended to the passenger's spine (the rest `T` static). -/
theorem append_step (T α Y : Term) :
    Hd 2 (S ⬝ (S ⬝ T) ⬝ α ⬝ Y) (on (T ⬝ (α ⬝ Y)) [Y ⬝ (α ⬝ Y)]) := .of_runH rfl

/-- The spine letter, a one-hole context around the rest `N`. -/
def spl (c N : Term) : Term := S ⬝ (S ⬝ (S ⬝ N)) ⬝ c

/-- WRITE AND CONTINUE in context form (3 steps): the rest on `α (c α)`. -/
theorem spine_step (c N α : Term) :
    Hd 3 (spl c N ⬝ α) (on (N ⬝ (α ⬝ (c ⬝ α))) [c ⬝ α ⬝ (α ⬝ (c ⬝ α))]) := .of_runH rfl

def progA (N : Term) : List Term → Term
  | [] => N
  | c :: cs => spl c (progA N cs)

def spine : Term → List Term → Term
  | α, [] => α
  | α, c :: cs => spine (α ⬝ (c ⬝ α)) cs

/-- All words in context form: the end `N` on the passenger applied to one entry per letter. -/
theorem spine_write (N : Term) : ∀ (cs : List Term) (α : Term) (r : List Term),
    ∃ r', Hd (3 * cs.length) (on (progA N cs ⬝ α) r) (on (N ⬝ spine α cs) r')
  | [], _, r => ⟨r, .refl _⟩
  | c :: cs, α, r => by
    obtain ⟨r', h⟩ := spine_write N cs (α ⬝ (c ⬝ α)) ([c ⬝ α ⬝ (α ⬝ (c ⬝ α))] ++ r)
    exact ⟨r', ((over (spine_step c (progA N cs) α) r).trans h).cast
      (by show 3 + 3 * cs.length = 3 * (cs.length + 1); omega)⟩

/-- The written passenger is headed by the old one, with one entry per letter. -/
theorem spine_headed : ∀ (cs : List Term) (α : Term), ∃ l : List Term, l.length = cs.length ∧ spine α cs = on α l
  | [], _ => ⟨[], rfl, rfl⟩
  | c :: cs, α => by
    obtain ⟨l, hl, h⟩ := spine_headed cs (α ⬝ (c ⬝ α))
    exact ⟨(c ⬝ α) :: l, congrArg (· + 1) hl, h⟩

/-- A tower whose wrappers are `S (S N)` IS a Q-letter read from the top (a term identity). -/
theorem tower_is_ctx (N R : Term) : S ⬝ (S ⬝ N) ⬝ R = ql R N := rfl

/-! ## 2. Laws for an inert rest (the rest is the mark `K`) -/

theorem hd0 {t v : Term} (h : Hd 0 t v) : t = v := by cases h; rfl

/-- The last step of a run. -/
theorem hd_last : ∀ {n : Nat} {t v : Term}, Hd (n + 1) t v → ∃ w, Hd n t w ∧ hdS w = true ∧ step? w = some v
  | 0, t, _, h => by
    cases h with
    | step h1 hs h' => cases h'; exact ⟨t, .refl _, hs, h1⟩
  | n + 1, _, _, h => by
    cases h with
    | step h1 hs h' =>
      obtain ⟨w, hw, a, b⟩ := hd_last h'
      exact ⟨w, .step h1 hs hw, a, b⟩

/-- Some entry is headed by the mark. -/
def KE (t : Term) : Prop := ∃ e, e ∈ args t ∧ hdK e = true

theorem ke_step {t t₁ : Term} (h1 : step? t = some t₁) (hs : hdS t = true) (h : KE t) : hdK t₁ = true ∨ KE t₁ := by
  obtain ⟨a, b, c, r, ht, hu, -, e2⟩ := SpineQueue.step_inv h1 hs
  obtain ⟨e, he, hk⟩ := h
  rw [ht] at he
  rcases List.mem_cons.1 he with rfl | he
  · left; rw [e2, ForLoop.hdK_on]; exact hk
  · right
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨e ⬝ c, by rw [hu]; exact List.mem_append.2 (.inr (List.mem_cons.2 (.inr (List.mem_cons.2 (.inl rfl))))), hk⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact ⟨e, by rw [hu]; exact List.mem_append.2 (.inr (List.mem_cons.2 (.inl rfl))), hk⟩
      · exact ⟨e, by rw [hu]; exact List.mem_append.2 (.inr (List.mem_cons.2 (.inr (List.mem_cons.2 (.inr he))))), hk⟩

/-- **THE HEAD LAW** (any start with a mark-headed entry): until the mark is called, some entry is mark-headed. -/
theorem head_law : ∀ {n : Nat} {t v : Term}, Hd n t v → KE t → hdK v = true ∨ KE v := by
  intro n t v h
  induction h with
  | refl _ => exact fun hk => .inr hk
  | step h1 hs h' ih =>
    intro hk
    rcases ke_step h1 hs hk with hh | hh
    · cases h' with
      | refl _ => exact .inl hh
      | step _ hs' _ => rw [hdK_of_hdS hs'] at hh; cases hh
    · exact ih hh

/-- Every two-entry normal form `S a b` of a unit on the marked rest has a mark-headed entry. -/
theorem nf_head {n : Nat} {U a b : Term} (h : Hd n (U ⬝ K) (S ⬝ a ⬝ b)) : hdK a = true ∨ hdK b = true := by
  rcases head_law h ⟨K, List.mem_append.2 (.inr (List.mem_cons.2 (.inl rfl))), rfl⟩ with hh | ⟨e, he, hk⟩
  · cases hh
  · have he' : e ∈ [a, b] := he
    rcases List.mem_cons.1 he' with rfl | he'
    · exact .inl hk
    · rcases List.mem_cons.1 he' with rfl | he'
      · exact .inr hk
      · cases he'

theorem split2 {x y c b : Term} : ∀ {A r : List Term}, [x, y] = A ++ c :: (b ⬝ c) :: r →
    A = [] ∧ x = c ∧ y = b ⬝ c ∧ r = []
  | [], _, h => by
    injection h with h1 h2
    injection h2 with h3 h4
    exact ⟨rfl, h1, h3, h4.symm⟩
  | [_], _, h => by
    injection h with _ h2
    injection h2 with _ h3
    cases h3
  | _ :: _ :: [], _, h => by
    injection h with _ h2
    injection h2 with _ h3
    cases h3
  | _ :: _ :: _ :: _, _, h => by
    injection h with _ h2
    injection h2 with _ h3
    cases h3

theorem split3 {x y z c b : Term} : ∀ {A r : List Term}, [x, y, z] = A ++ c :: (b ⬝ c) :: r →
    (A = [] ∧ x = c ∧ y = b ⬝ c ∧ r = [z]) ∨ (A = [x] ∧ y = c ∧ z = b ⬝ c ∧ r = [])
  | [], _, h => by
    injection h with h1 h2
    injection h2 with h3 h4
    exact .inl ⟨rfl, h1, h3, h4.symm⟩
  | _ :: A, _, h => by
    injection h with h1 h2
    obtain ⟨rfl, e1, e2, e3⟩ := split2 h2
    exact .inr ⟨by rw [h1], e1, e2, e3⟩

theorem tail_split (b c L : Term) : ∀ (l A r : List Term), (∀ x ∈ l, x = S) →
    A ++ c :: (b ⬝ c) :: r = l ++ [L] → b ⬝ c = L ∧ c = S
  | [], [], _, _, h => by
    injection h with _ h2
    cases h2
  | [], _ :: [], _, _, h => by
    injection h with _ h2
    cases h2
  | [], _ :: _ :: _, _, _, h => by
    injection h with _ h2
    cases h2
  | x :: [], [], _, hl, h => by
    injection h with h1 h2
    injection h2 with h3 _
    exact ⟨h3, h1.trans (hl x (List.mem_cons.2 (.inl rfl)))⟩
  | x :: y :: l, [], _, hl, h => by
    injection h with _ h2
    injection h2 with h3 _
    have := hl y (List.mem_cons.2 (.inr (List.mem_cons.2 (.inl rfl))))
    rw [this] at h3
    cases h3
  | x :: l, _ :: A, r, hl, h => by
    injection h with _ h2
    exact tail_split b c L l A r (fun z hz => hl z (List.mem_cons.2 (.inr hz))) h2

/-- THE STACK FAMILY IS UNREACHABLE: no run from `U K` reaches `S S y S … S L` (at least one bare `S` between `y`
and the last entry `L`), for `L` not the mark and not of the form `b S`. -/
theorem fam_unreach (L : Term) (hL : ∀ b, L ≠ b ⬝ S) (hK : L ≠ K) : ∀ (n k : Nat) (y U : Term),
    ¬ Hd n (U ⬝ K) (on S (S :: y :: (List.replicate (k + 1) S ++ [L])))
  | 0, k, y, U => by
    intro h
    have e := hd0 h
    have e' : on S (S :: y :: (List.replicate (k + 1) S ++ [L])) = on S (S :: y :: List.replicate (k + 1) S) ⬝ L :=
      Predecessor.on_append S (S :: y :: List.replicate (k + 1) S) [L]
    rw [e'] at e
    injection e with _ e2
    exact hK e2.symm
  | n + 1, k, y, U => by
    intro h
    obtain ⟨w, hw, hs, h1⟩ := hd_last h
    obtain ⟨A, b, c, r, hl, rfl⟩ := (Predecessor.pred_iff w _).1 ⟨hs, h1⟩
    rw [Adjacency.args_onS] at hl
    rw [hd_on] at hw
    match A, hl with
    | [], hl =>
      injection hl with h1 h2
      injection h2 with h3 h4
      subst h1; subst h4
      exact fam_unreach L hL hK n (k + 1) b U hw
    | [_], hl =>
      injection hl with _ h2
      injection h2 with _ h3
      have h3' : S :: (List.replicate k S ++ [L]) = (b ⬝ c) :: r := h3
      injection h3' with h4 _
      cases h4
    | _ :: _ :: A, hl =>
      injection hl with _ h2
      injection h2 with _ h3
      obtain ⟨e1, e2⟩ := tail_split b c L (List.replicate (k + 1) S) A r
        (fun x hx => List.eq_of_mem_replicate hx) h3.symm
      rw [e2] at e1
      exact hL b e1.symm

/-- **THE SWEEP UNIT IS UNIQUE** (`U` ANY term, the rest the inert mark `K`, its only argument, nothing behind): if
`U K` reaches a Q-letter around the rest, `S (S K) c`, as the whole term, then either nothing happened
(`U = S (S K)`, `c = K`) or `U = S (S S) S`, after exactly 2 steps, and the wrapper is `c = K (S K)`: headed by the
rest.  With entries behind see `behind_trivial`, `behind_sw`; for a pure rest the law fails (`pure_rest_other`). -/
theorem sweep_unique {n : Nat} {U c : Term} (h : Hd n (U ⬝ K) (S ⬝ (S ⬝ K) ⬝ c)) :
    (n = 0 ∧ U = S ⬝ (S ⬝ K) ∧ c = K) ∨ (n = 2 ∧ U = S ⬝ (S ⬝ S) ⬝ S ∧ c = K ⬝ (S ⬝ K)) := by
  match n, h with
  | 0, h =>
    have e := hd0 h
    injection e with e1 e2
    exact .inl ⟨rfl, e1, e2.symm⟩
  | m + 1, h =>
    obtain ⟨w, hw, hs, h1⟩ := hd_last h
    obtain ⟨A, b, c', r, hl, rfl⟩ := (Predecessor.pred_iff w _).1 ⟨hs, h1⟩
    obtain ⟨rfl, e1, e2, rfl⟩ := split2 (show [S ⬝ K, c] = A ++ c' :: (b ⬝ c') :: r from hl)
    subst e1; subst e2
    have hw' : Hd m (U ⬝ K) (S ⬝ S ⬝ b ⬝ (S ⬝ K)) := hw
    match m, hw' with
    | 0, hw' =>
      have e := hd0 hw'
      injection e with _ e2
      cases e2
    | m + 1, hw' =>
      obtain ⟨w, hw, hs, h1⟩ := hd_last hw'
      obtain ⟨A, b', c', r, hl, rfl⟩ := (Predecessor.pred_iff w _).1 ⟨hs, h1⟩
      rcases split3 (show [S, b, S ⬝ K] = A ++ c' :: (b' ⬝ c') :: r from hl) with ⟨rfl, e1, e2, rfl⟩ | ⟨rfl, e1, e2, rfl⟩
      · subst e1; subst e2
        exact absurd hw (fam_unreach (S ⬝ K) (fun _ e => by injection e with _ e2; cases e2) (fun e => by cases e)
          m 0 b' U)
      · subst e1
        injection e2 with e3 e4
        subst e3; subst e4
        have hw' : Hd m (U ⬝ K) (S ⬝ (S ⬝ S) ⬝ S ⬝ K) := hw
        match m, hw' with
        | 0, hw' =>
          have e := hd0 hw'
          injection e with e1 _
          exact .inr ⟨rfl, e1, rfl⟩
        | m + 1, hw' =>
          obtain ⟨w, hw, hs, h1⟩ := hd_last hw'
          obtain ⟨A, b', c', r, hl, rfl⟩ := (Predecessor.pred_iff w _).1 ⟨hs, h1⟩
          rcases split3 (show [S ⬝ S, S, K] = A ++ c' :: (b' ⬝ c') :: r from hl) with
            ⟨rfl, e1, e2, rfl⟩ | ⟨rfl, e1, e2, rfl⟩
          · cases e2
          · cases e2

/-- **NO APPLICATIVE SPINE LETTER** (`U` ANY term, the rest the inert mark `K`, its only argument, nothing behind): no
run of positive length from `U K` reaches `S (S (S K)) b`, the state from which the entry behind the passenger is
appended to its spine and the rest continues (`append_step`, `spine_step`). -/
theorem no_spine_unit {n : Nat} {U b : Term} (h : Hd n (U ⬝ K) (S ⬝ (S ⬝ (S ⬝ K)) ⬝ b)) : n = 0 := by
  match n, h with
  | 0, _ => rfl
  | m + 1, h =>
    exfalso
    obtain ⟨w, hw, hs, h1⟩ := hd_last h
    obtain ⟨A, b₁, c', r, hl, rfl⟩ := (Predecessor.pred_iff w _).1 ⟨hs, h1⟩
    obtain ⟨rfl, e1, e2, rfl⟩ := split2 (show [S ⬝ (S ⬝ K), b] = A ++ c' :: (b₁ ⬝ c') :: r from hl)
    subst e1; subst e2
    have hw' : Hd m (U ⬝ K) (S ⬝ S ⬝ b₁ ⬝ (S ⬝ (S ⬝ K))) := hw
    match m, hw' with
    | 0, hw' =>
      have e := hd0 hw'
      injection e with _ e2
      cases e2
    | m + 1, hw' =>
      obtain ⟨w, hw, hs, h1⟩ := hd_last hw'
      obtain ⟨A, b', c', r, hl, rfl⟩ := (Predecessor.pred_iff w _).1 ⟨hs, h1⟩
      rcases split3 (show [S, b₁, S ⬝ (S ⬝ K)] = A ++ c' :: (b' ⬝ c') :: r from hl) with
        ⟨rfl, e1, e2, rfl⟩ | ⟨rfl, e1, e2, rfl⟩
      · subst e1; subst e2
        exact absurd hw (fam_unreach (S ⬝ (S ⬝ K)) (fun _ e => by injection e with _ e2; cases e2)
          (fun e => by cases e) m 0 b' U)
      · subst e1
        injection e2 with e3 e4
        subst e3; subst e4
        have hw' : Hd m (U ⬝ K) (S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ K)) := hw
        match m, hw' with
        | 0, hw' =>
          have e := hd0 hw'
          injection e with _ e2
          cases e2
        | m + 1, hw' =>
          obtain ⟨w, hw, hs, h1⟩ := hd_last hw'
          obtain ⟨A, b', c', r, hl, rfl⟩ := (Predecessor.pred_iff w _).1 ⟨hs, h1⟩
          rcases split3 (show [S ⬝ S, S, S ⬝ K] = A ++ c' :: (b' ⬝ c') :: r from hl) with
            ⟨rfl, e1, e2, rfl⟩ | ⟨rfl, e1, e2, rfl⟩
          · cases e2
          · subst e1
            injection e2 with _ e4; cases e4

/-! ### The scope of the uniqueness law -/

/-- With an entry behind, the clause "whole term" matters: a unit that carries `K` reaches a Q-letter of the mark in
one step, the entry `α` behind. -/
theorem behind_trivial (α : Term) :
    Hd 1 (S ⬝ (S ⬝ (S ⬝ K)) ⬝ K ⬝ α) (S ⬝ (S ⬝ K) ⬝ α ⬝ (K ⬝ α)) := .of_runH rfl

/-- … and the sweep unit itself with `K` behind. -/
theorem behind_sw : Hd 2 (sw ⬝ K ⬝ K) (S ⬝ (S ⬝ K) ⬝ (K ⬝ (S ⬝ K)) ⬝ K) := .of_runH rfl

/-- A PURE REST: uniqueness fails.  The unit `S (S S S) S` on the rest `S` reaches `S (S S) c` in 3 steps. -/
theorem pure_rest_other :
    Hd 3 (S ⬝ (S ⬝ S ⬝ S) ⬝ S ⬝ S) (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S))) := .of_runH rfl

theorem pure_rest_other_ne : S ⬝ (S ⬝ S ⬝ S) ⬝ S ≠ sw := by
  intro h; injection h with h1 _; injection h1 with _ h2; injection h2 with h3 _; cases h3

/-- COROLLARY of `sweep_unique`, same scope (any `T`): `T (S T)` makes no Q-letter of the mark rest. -/
theorem written_not_ctx {n : Nat} (T c : Term) : ¬ Hd n (T ⬝ (S ⬝ T) ⬝ K) (S ⬝ (S ⬝ K) ⬝ c) := by
  intro h
  rcases sweep_unique h with ⟨_, e, _⟩ | ⟨_, e, _⟩
  · injection e with e1 e2; subst e1; injection e2 with _ e3; cases e3
  · injection e with e1 e2; cases e2

/-- Every run of at least one step ends on at least two entries. -/
theorem two_entries {n : Nat} {t v : Term} (h : Hd (n + 1) t v) : 2 ≤ (args v).length := by
  obtain ⟨w, _, hs, h1⟩ := hd_last h
  obtain ⟨A, b, c, r, hl, -⟩ := (Predecessor.pred_iff w v).1 ⟨hs, h1⟩
  rw [hl]; simp; omega

/-- No run of at least one step ends at `K e` with nothing behind: a return reaches the rest with junk behind. -/
theorem no_clean_return {n : Nat} {t e : Term} (h : Hd (n + 1) t (K ⬝ e)) : False := by
  have := two_entries h
  simp [args] at this

/-- THE WALL for a unit that changes the passenger (by `ForLoop.passenger_law`): a K-free written unit `X s`, used
uniformly in the rest (instance rest := `K`) on a K-free passenger `π`, that brings `K` to the head on a K-free
first entry `e'`, has `e'` headed by `π`. -/
theorem kappa_wall {X s π e' : Term} {k : Nat} {l : List Term} (hXs : hasK (X ⬝ s) = false)
    (hπ : hasK π = false) (he : hasK e' = false) (h : Hd k (X ⬝ s ⬝ K ⬝ π) (on (K ⬝ e') l)) : Pre π e' := by
  rcases ForLoop.passenger_law hXs hπ h with h' | h'
  · rw [he] at h'; cases h'
  · exact h'

/-- … with the first entry `c π`, `c` K-free: `c π` is `π`-headed. -/
theorem kappa_wall_c {X s c π : Term} {k : Nat} {l : List Term} (hXs : hasK (X ⬝ s) = false)
    (hc : hasK c = false) (hπ : hasK π = false) (h : Hd k (X ⬝ s ⬝ K ⬝ π) (on (K ⬝ (c ⬝ π)) l)) :
    Pre π (c ⬝ π) := by
  refine kappa_wall hXs hπ ?_ h
  show (hasK c || hasK π) = false
  rw [hc, hπ]; rfl

/-! ## 3. Returns over the bottom `S S` -/

/-- The unit a write leaves next to the bottom `S S`: `u = S S (S (S S))`, a blank. -/
def u : Term := S ⬝ S ⬝ (S ⬝ (S ⬝ S))

theorem u_pure : PureS u := .app (.app .S .S) (.app .S (.app .S .S))

/-- `u` is a blank: the rest on the same passenger, one entry behind. -/
theorem u_step (T π : Term) : Hd 2 (u ⬝ T ⬝ π) (on (T ⬝ π) [S ⬝ (S ⬝ S) ⬝ T ⬝ π]) := .of_runH rfl

/-- `u` is the passenger that a write over the bottom `S S` writes: `B (S B)` at `B = S S`. -/
theorem u_written (β : Term) : u = S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ∧ wr (S ⬝ S) [.w] β = u ⬝ β := ⟨rfl, rfl⟩

/-- The word `[w]`. -/
def W1 : Term := sw ⬝ (S ⬝ S)
/-- The word `[w, w]`. -/
def W2 : Term := sw ⬝ W1
/-- The word `[w, w, w]`. -/
def W3 : Term := sw ⬝ W2
/-- The word `[b]`. -/
def T1 : Term := ub ⬝ (S ⬝ S)

/-- `W2` is pure S, 10 leaves. -/
theorem W2_pure : PureS W2 :=
  .app (.app (.app .S (.app .S .S)) .S) (.app (.app (.app .S (.app .S .S)) .S) (.app .S .S))

/-- THE EMPTY WORD: the FIRST ENTRY BEHIND the passenger is called on the second. -/
theorem bot_E (β a b : Term) : Hd 2 (S ⬝ S ⬝ β ⬝ a ⬝ b) (on a [b, β ⬝ a ⬝ b]) := .of_runH rfl

/-- ONE WRITE over `S S` (6 steps): THE ORIGINAL PASSENGER is called on itself under `u`; the entry `z` behind the
word is its second entry. -/
theorem ret1 (β z : Term) :
    Hd 6 (W1 ⬝ β ⬝ z) (on β [u ⬝ β, z, u ⬝ β ⬝ (β ⬝ (u ⬝ β)) ⬝ z]) := .of_runH rfl

/-- ONE BLANK over `S S` (6 steps): the passenger is called on the entry behind the word. -/
theorem ret_b (β z : Term) :
    Hd 6 (T1 ⬝ β ⬝ z) (on β [z, S ⬝ S ⬝ β ⬝ z, β ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ β) ⬝ z]) := .of_runH rfl

/-- TWO WRITES over `S S` (23 steps), ALL junk entries explicit, anything behind: the original passenger is called
on itself under `u`; the WRITTEN passenger `u (W1 (S W1) β)` is the fifth entry. -/
theorem ret2 (β : Term) :
    Hd 23 (W2 ⬝ β) (on β
      [u ⬝ β,
       u ⬝ (S ⬝ W1) ⬝ β,
       u ⬝ β ⬝ (β ⬝ (u ⬝ β)) ⬝ (u ⬝ (S ⬝ W1) ⬝ β),
       u ⬝ (S ⬝ W1) ⬝ (S ⬝ W1 ⬝ (u ⬝ (S ⬝ W1))) ⬝ β,
       u ⬝ (W1 ⬝ (S ⬝ W1) ⬝ β),
       β ⬝ (W1 ⬝ (S ⬝ W1) ⬝ β),
       u ⬝ (W1 ⬝ (S ⬝ W1) ⬝ β) ⬝ (W1 ⬝ (S ⬝ W1) ⬝ β ⬝ (u ⬝ (W1 ⬝ (S ⬝ W1) ⬝ β))) ⬝ (β ⬝ (W1 ⬝ (S ⬝ W1) ⬝ β))]) :=
  .of_runH rfl

/-- The written passenger of the two-write word is the fifth entry of `ret2` (an identity of terms). -/
theorem wr_W2 (β : Term) : wr (S ⬝ S) [.w, .w] β = u ⬝ (W1 ⬝ (S ⬝ W1) ⬝ β) := rfl

/-! ### Return types -/

/-- TYPE A: the passenger is called on itself under `c`, and the entry `z` behind the word is its second entry. -/
def RetA (T c : Term) (n : Nat) : Prop :=
  ∀ β z : Term, ∃ J : List Term, Hd n (T ⬝ β ⬝ z) (on β (c ⬝ β :: z :: J))

/-- TYPE B: the passenger is called on itself under `c`; junk directly behind. -/
def RetB (T c : Term) (n : Nat) : Prop :=
  ∀ β : Term, ∃ J : List Term, Hd n (T ⬝ β) (on β (c ⬝ β :: J))

theorem W1_A : RetA W1 u 6 := fun β z => ⟨[_], ret1 β z⟩

/-- **A WRITE OVER A TYPE A REST IS TYPE B**, `3 n + 5` steps; the first junk entry is `c (S T) β`. -/
theorem sw_A_B {T c : Term} {n : Nat} (h : RetA T c n) (β : Term) :
    ∃ J, Hd (3 * n + 5) (sw ⬝ T ⬝ β) (on β (c ⬝ β :: (c ⬝ (S ⬝ T) ⬝ β) :: J)) := by
  have h0 : Hd 4 (sw ⬝ T ⬝ β) (T ⬝ (T ⬝ (S ⬝ T) ⬝ β) ⬝ (β ⬝ (T ⬝ (S ⬝ T) ⬝ β))) := sw_step T β
  obtain ⟨J1, h1⟩ := h (T ⬝ (S ⬝ T) ⬝ β) (β ⬝ (T ⬝ (S ⬝ T) ⬝ β))
  obtain ⟨J2, h2⟩ := h (S ⬝ T) β
  have h2' : Hd n (on (T ⬝ (S ⬝ T) ⬝ β) (c ⬝ (T ⬝ (S ⬝ T) ⬝ β) :: β ⬝ (T ⬝ (S ⬝ T) ⬝ β) :: J1))
      (on (S ⬝ T ⬝ (c ⬝ (S ⬝ T)) ⬝ β) (J2 ++ c ⬝ (T ⬝ (S ⬝ T) ⬝ β) :: β ⬝ (T ⬝ (S ⬝ T) ⬝ β) :: J1)) :=
    over h2 _
  have h3 : Hd 1 (S ⬝ T ⬝ (c ⬝ (S ⬝ T)) ⬝ β) (T ⬝ β ⬝ (c ⬝ (S ⬝ T) ⬝ β)) := .of_runH rfl
  have h3' : Hd 1 (on (S ⬝ T ⬝ (c ⬝ (S ⬝ T)) ⬝ β) (J2 ++ c ⬝ (T ⬝ (S ⬝ T) ⬝ β) :: β ⬝ (T ⬝ (S ⬝ T) ⬝ β) :: J1))
      (on (T ⬝ β ⬝ (c ⬝ (S ⬝ T) ⬝ β)) (J2 ++ c ⬝ (T ⬝ (S ⬝ T) ⬝ β) :: β ⬝ (T ⬝ (S ⬝ T) ⬝ β) :: J1)) := h3.apps _
  obtain ⟨J3, h4⟩ := h β (c ⬝ (S ⬝ T) ⬝ β)
  have h4' : Hd n (on (T ⬝ β ⬝ (c ⬝ (S ⬝ T) ⬝ β)) (J2 ++ c ⬝ (T ⬝ (S ⬝ T) ⬝ β) :: β ⬝ (T ⬝ (S ⬝ T) ⬝ β) :: J1))
      (on β (c ⬝ β :: (c ⬝ (S ⬝ T) ⬝ β) :: (J3 ++ (J2 ++ c ⬝ (T ⬝ (S ⬝ T) ⬝ β) :: β ⬝ (T ⬝ (S ⬝ T) ⬝ β) :: J1)))) :=
    over h4 _
  exact ⟨_, ((h0.trans h1).trans (h2'.trans (h3'.trans h4'))).cast (by omega)⟩

/-- A blank over a type A rest is type B, `n + 2` steps; the first junk entry is the blank's own. -/
theorem blank_A_B {T c : Term} {n : Nat} (h : RetA T c n) (β : Term) :
    ∃ J, Hd (n + 2) (ub ⬝ T ⬝ β) (on β (c ⬝ β :: (S ⬝ S ⬝ T ⬝ β) :: J)) := by
  obtain ⟨J, h1⟩ := h β (S ⬝ S ⬝ T ⬝ β)
  exact ⟨J, ((blank_step T β).trans h1).cast (by omega)⟩

/-- **THE WRITTEN UNIT OVER A TYPE A REST IS A RESTART UNIT** (`2 n + 1` steps, any rest `R`, any passenger `π`,
anything behind): `T (S T) R π ⇒ R (c R)`: the rest is called on ITSELF under `c`; the passenger `π` stands
untouched behind the junk.  The new passenger `c R` contains the rest. -/
theorem kappa_A {T c : Term} {n : Nat} (h : RetA T c n) (R π : Term) (r : List Term) :
    ∃ J, Hd (2 * n + 1) (on (T ⬝ (S ⬝ T) ⬝ R ⬝ π) r) (on (R ⬝ (c ⬝ R)) (J ++ π :: r)) := by
  obtain ⟨J2, h2⟩ := h (S ⬝ T) R
  have h2' : Hd n (on (T ⬝ (S ⬝ T) ⬝ R ⬝ π) r) (on (S ⬝ T ⬝ (c ⬝ (S ⬝ T)) ⬝ R) (J2 ++ π :: r)) := over h2 (π :: r)
  have h3 : Hd 1 (S ⬝ T ⬝ (c ⬝ (S ⬝ T)) ⬝ R) (T ⬝ R ⬝ (c ⬝ (S ⬝ T) ⬝ R)) := .of_runH rfl
  have h3' : Hd 1 (on (S ⬝ T ⬝ (c ⬝ (S ⬝ T)) ⬝ R) (J2 ++ π :: r)) (on (T ⬝ R ⬝ (c ⬝ (S ⬝ T) ⬝ R)) (J2 ++ π :: r)) :=
    h3.apps _
  obtain ⟨J3, h4⟩ := h R (c ⬝ (S ⬝ T) ⬝ R)
  have h4' : Hd n (on (T ⬝ R ⬝ (c ⬝ (S ⬝ T) ⬝ R)) (J2 ++ π :: r))
      (on (R ⬝ (c ⬝ R)) ((c ⬝ (S ⬝ T) ⬝ R) :: (J3 ++ (J2 ++ π :: r)))) := over h4 _
  refine ⟨(c ⬝ (S ⬝ T) ⬝ R) :: (J3 ++ J2), ?_⟩
  rw [List.cons_append, List.append_assoc]
  exact (h2'.trans (h3'.trans h4')).cast (by omega)

/-! ### Restart-and-blank rounds -/

/-- `R` is restart-like: `R y ⇒ y (c y)`, what stood behind stays behind the junk. -/
def Restart (R c : Term) (n : Nat) : Prop :=
  ∀ (y : Term) (r : List Term), ∃ J : List Term, Hd n (on (R ⬝ y) r) (on (y ⬝ (c ⬝ y)) (J ++ r))

/-- `c` is blank-like: the rest on the same passenger. -/
def Blank (c : Term) (m : Nat) : Prop :=
  ∀ (T π : Term) (r : List Term), ∃ J : List Term, Hd m (on (c ⬝ T ⬝ π) r) (on (T ⬝ π) (J ++ r))

/-- `y` is transparent over `R` in exactly `m` steps: `y π ⇒ R π`. -/
def Tr (R y : Term) (m : Nat) : Prop :=
  ∀ (π : Term) (r : List Term), ∃ J : List Term, Hd m (on (y ⬝ π) r) (on (R ⬝ π) (J ++ r))

theorem Tr.self (R : Term) : Tr R R 0 := fun _ _ => ⟨[], .refl _⟩

theorem RetB.restart {T c : Term} {n : Nat} (h : RetB T c n) : Restart T c n := fun y r => by
  obtain ⟨J, h1⟩ := h y
  exact ⟨J, over h1 r⟩

theorem blank_u : Blank u 2 := fun T π r => ⟨[_], over (u_step T π) r⟩

/-- `k` units `c` on `y`. -/
def pw (c y : Term) : Nat → Term
  | 0 => y
  | k + 1 => c ⬝ pw c y k

theorem walk {R c y : Term} {mc m : Nat} (hb : Blank c mc) (hy : Tr R y m) :
    ∀ k : Nat, Tr R (pw c y k) (mc * k + m)
  | 0 => fun π r => by
    obtain ⟨J, h⟩ := hy π r
    exact ⟨J, h.cast (by omega)⟩
  | k + 1 => fun π r => by
    obtain ⟨J1, h1⟩ := hb (pw c y k) π r
    obtain ⟨J2, h2⟩ := walk hb hy k π (J1 ++ r)
    refine ⟨J2 ++ J1, ?_⟩
    rw [List.append_assoc]
    exact (h1.trans h2).cast (by rw [Nat.mul_succ]; omega)

/-- **ONE ROUND** (exact steps, anything behind): `R` on `k` blanks over `y` reaches `R` on `k + 1` blanks over `y`. -/
theorem round {R c y : Term} {n mc m : Nat} (hR : Restart R c n) (hb : Blank c mc) (hy : Tr R y m) (k : Nat)
    (r : List Term) :
    ∃ J, Hd (n + (mc * k + m)) (on (R ⬝ pw c y k) r) (on (R ⬝ pw c y (k + 1)) (J ++ r)) := by
  obtain ⟨J1, h1⟩ := hR (pw c y k) r
  obtain ⟨J2, h2⟩ := walk hb hy k (c ⬝ pw c y k) (J1 ++ r)
  refine ⟨J2 ++ J1, ?_⟩
  rw [List.append_assoc]
  exact h1.trans h2

/-- The cost of `i` rounds from `k` blanks. -/
def tcost (n mc m : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | k, i + 1 => (n + (mc * k + m)) + tcost n mc m (k + 1) i

/-- **ALL ROUNDS**: state(k) ⇒ state(k + i) after exactly `tcost n mc m k i` steps. -/
theorem rounds {R c y : Term} {n mc m : Nat} (hR : Restart R c n) (hb : Blank c mc) (hy : Tr R y m) :
    ∀ (i k : Nat) (r : List Term),
      ∃ J, Hd (tcost n mc m k i) (on (R ⬝ pw c y k) r) (on (R ⬝ pw c y (k + i)) (J ++ r))
  | 0, _, _ => ⟨[], .refl _⟩
  | i + 1, k, r => by
    obtain ⟨J1, h1⟩ := round hR hb hy k r
    obtain ⟨J2, h2⟩ := rounds hR hb hy i (k + 1) (J1 ++ r)
    refine ⟨J2 ++ J1, ?_⟩
    rw [List.append_assoc, show k + (i + 1) = k + 1 + i by omega]
    exact h1.trans h2

theorem tcost_ge (n mc m : Nat) (hn : 1 ≤ n) : ∀ (i k : Nat), i ≤ tcost n mc m k i
  | 0, _ => Nat.le_refl 0
  | i + 1, k => by
    have := tcost_ge n mc m hn i (k + 1)
    show i + 1 ≤ (n + (mc * k + m)) + tcost n mc m (k + 1) i
    omega

/-- The two-write sweep word over `S S` is type B. -/
theorem W2_B : RetB W2 u 23 := fun β => by
  obtain ⟨J, h⟩ := sw_A_B W1_A β
  exact ⟨_, h⟩

theorem W2_restart : Restart W2 u 23 := W2_B.restart

/-- **A RESTART-PLUS-BLANK LOOP** (all `k`, anything behind): the fixed pure-S word `W2 = sw (sw (S S))` on `k`
written blanks `u` over itself reaches itself on `k + 1` blanks, after exactly `23 + 2 k` steps.  Nothing is tested
(`W2_uniform`). -/
theorem W2_round (k : Nat) (r : List Term) :
    ∃ J, Hd (23 + 2 * k) (on (W2 ⬝ pw u W2 k) r) (on (W2 ⬝ pw u W2 (k + 1)) (J ++ r)) := by
  obtain ⟨J, h⟩ := round W2_restart blank_u (Tr.self W2) k r
  exact ⟨J, h.cast (by omega)⟩

/-- The restart is uniform in the state: `W2 y` reaches `y (u y)` in 23 steps for every `y`, 6 entries behind. -/
theorem W2_uniform (y : Term) : ∃ l : List Term, l.length = 6 ∧ Hd 23 (W2 ⬝ y) (on y (u ⬝ y :: l)) :=
  ⟨[_, _, _, _, _, _], rfl, ret2 y⟩

/-- The walk through `k` blanks `u`, with the junk counted: one entry per blank. -/
theorem walk_len (y : Term) : ∀ (k : Nat) (π : Term) (r : List Term),
    ∃ J : List Term, J.length = k ∧ Hd (2 * k) (on (pw u y k ⬝ π) r) (on (y ⬝ π) (J ++ r))
  | 0, _, _ => ⟨[], rfl, .refl _⟩
  | k + 1, π, r => by
    obtain ⟨J, hJ, h⟩ := walk_len y k π ([S ⬝ (S ⬝ S) ⬝ pw u y k ⬝ π] ++ r)
    refine ⟨J ++ [S ⬝ (S ⬝ S) ⬝ pw u y k ⬝ π], by rw [List.length_append, hJ]; rfl, ?_⟩
    rw [List.append_assoc]
    exact ((over (u_step (pw u y k) π) r).trans h).cast (by omega)

/-- **`W2_round` WITH THE JUNK LENGTH**: round `k` leaves exactly `6 + k` new entries behind. -/
theorem W2_round_len (k : Nat) (r : List Term) :
    ∃ J : List Term, J.length = 6 + k ∧
      Hd (23 + 2 * k) (on (W2 ⬝ pw u W2 k) r) (on (W2 ⬝ pw u W2 (k + 1)) (J ++ r)) := by
  obtain ⟨L, hL, h0⟩ : ∃ L : List Term, L.length = 6 ∧ Hd 23 (W2 ⬝ pw u W2 k) (on (pw u W2 k ⬝ (u ⬝ pw u W2 k)) L) :=
    ⟨[_, _, _, _, _, _], rfl, ret2 (pw u W2 k)⟩
  have h1 := over h0 r
  obtain ⟨J, hJ, h2⟩ := walk_len W2 k (u ⬝ pw u W2 k) (L ++ r)
  refine ⟨J ++ L, by rw [List.length_append, hJ, hL]; omega, ?_⟩
  rw [List.append_assoc]
  exact h1.trans h2

/-! ### Three writes -/

/-- The restart into which the three-write word falls. -/
def Q : Term := S ⬝ (S ⬝ S) ⬝ (S ⬝ W1) ⬝ (S ⬝ W2)

theorem Q_step (y : Term) :
    Hd 10 (Q ⬝ y) (on y [u ⬝ y, S ⬝ W2 ⬝ y, u ⬝ y ⬝ (y ⬝ (u ⬝ y)) ⬝ (S ⬝ W2 ⬝ y), S ⬝ W2 ⬝ (S ⬝ W1 ⬝ (S ⬝ W2)) ⬝ y]) :=
  .of_runH rfl

theorem Q_restart : Restart Q u 10 := fun y r => ⟨_, over (Q_step y) r⟩

/-- **THE WRITTEN UNIT OVER THE TWO-WRITE REST DIVERGES** (56 steps, any rest `R`, any passenger `π`, anything
behind): `W2 (S W2) R π ⇒ Q (u Q)`: the original passenger `S W2` of the inner pass takes the FIRST JUNK entry
`u (S W1) (S W2)` of the return as its argument, and that entry restarts `Q`. -/
theorem kappa2_falls (R π : Term) (r : List Term) :
    ∃ r', Hd 56 (on (W2 ⬝ (S ⬝ W2) ⬝ R ⬝ π) r) (on (Q ⬝ (u ⬝ Q)) r') := by
  obtain ⟨J2, h2⟩ := sw_A_B W1_A (S ⬝ W2)
  have h2' : Hd 23 (on (W2 ⬝ (S ⬝ W2) ⬝ R ⬝ π) r)
      (on (S ⬝ W2 ⬝ (u ⬝ (S ⬝ W2)) ⬝ (u ⬝ (S ⬝ W1) ⬝ (S ⬝ W2))) (J2 ++ R :: π :: r)) := over h2 (R :: π :: r)
  have h3 : Hd 1 (S ⬝ W2 ⬝ (u ⬝ (S ⬝ W2)) ⬝ (u ⬝ (S ⬝ W1) ⬝ (S ⬝ W2)))
      (W2 ⬝ (u ⬝ (S ⬝ W1) ⬝ (S ⬝ W2)) ⬝ (u ⬝ (S ⬝ W2) ⬝ (u ⬝ (S ⬝ W1) ⬝ (S ⬝ W2)))) := .of_runH rfl
  obtain ⟨J4, h4⟩ := sw_A_B W1_A (u ⬝ (S ⬝ W1) ⬝ (S ⬝ W2))
  have h5 : Hd 2 (u ⬝ (S ⬝ W1) ⬝ (S ⬝ W2)) (S ⬝ W1 ⬝ (S ⬝ W2) ⬝ Q) := .of_runH rfl
  have h6 : Hd 1 (S ⬝ W1 ⬝ (S ⬝ W2) ⬝ Q) (W1 ⬝ Q ⬝ (S ⬝ W2 ⬝ Q)) := .of_runH rfl
  have h7 := ret1 Q (S ⬝ W2 ⬝ Q)
  have h567 : Hd 9 (u ⬝ (S ⬝ W1) ⬝ (S ⬝ W2)) (on (Q ⬝ (u ⬝ Q)) [S ⬝ W2 ⬝ Q, u ⬝ Q ⬝ (Q ⬝ (u ⬝ Q)) ⬝ (S ⬝ W2 ⬝ Q)]) :=
    (h5.trans (h6.trans h7))
  have h4' := over h4 ((u ⬝ (S ⬝ W2) ⬝ (u ⬝ (S ⬝ W1) ⬝ (S ⬝ W2))) :: (J2 ++ R :: π :: r))
  have h3' := h3.apps (J2 ++ R :: π :: r)
  have h567' := over h567 (u ⬝ (u ⬝ (S ⬝ W1) ⬝ (S ⬝ W2)) :: (u ⬝ (S ⬝ W1) ⬝ (u ⬝ (S ⬝ W1) ⬝ (S ⬝ W2))) ::
    (J4 ++ (u ⬝ (S ⬝ W2) ⬝ (u ⬝ (S ⬝ W1) ⬝ (S ⬝ W2))) :: (J2 ++ R :: π :: r)))
  exact ⟨_, h2'.trans (h3'.trans (h4'.trans h567'))⟩

/-- **THREE WRITES OVER `S S` FALL INTO THE RESTART `Q`** (83 steps, ANY passenger, anything behind): the word
reaches `Q` on itself under one blank. -/
theorem W3_falls (β : Term) (r : List Term) : ∃ r', Hd 83 (on (W3 ⬝ β) r) (on (Q ⬝ (u ⬝ Q)) r') := by
  have h0 := over (sw_step W2 β) r
  obtain ⟨J1, h1⟩ := sw_A_B W1_A (W2 ⬝ (S ⬝ W2) ⬝ β)
  have h1' := over h1 ([β ⬝ (W2 ⬝ (S ⬝ W2) ⬝ β)] ++ r)
  obtain ⟨r', h2⟩ := kappa2_falls β (u ⬝ (W2 ⬝ (S ⬝ W2) ⬝ β))
    ((u ⬝ (S ⬝ W1) ⬝ (W2 ⬝ (S ⬝ W2) ⬝ β)) :: (J1 ++ ([β ⬝ (W2 ⬝ (S ⬝ W2) ⬝ β)] ++ r)))
  exact ⟨r', h0.trans (h1'.trans h2)⟩

/-- All rounds after the fall (any passenger, anything behind): after `83 + tcost 10 2 0 1 i` steps the restart `Q`
stands on `1 + i` blanks over itself: the same restart-and-blank loop as `W2_round`, on `Q`. -/
theorem W3_rounds (β : Term) (r : List Term) (i : Nat) :
    ∃ r', Hd (83 + tcost 10 2 0 1 i) (on (W3 ⬝ β) r) (on (Q ⬝ pw u Q (1 + i)) r') := by
  obtain ⟨r₁, h1⟩ := W3_falls β r
  obtain ⟨J, h2⟩ := rounds Q_restart blank_u (Tr.self Q) i 1 r₁
  exact ⟨_, h1.trans h2⟩

/-- The run of the three-write word never ends, for any passenger and anything behind. -/
theorem W3_endless (β : Term) (r : List Term) : Endless (on (W3 ⬝ β) r) := by
  intro j
  obtain ⟨r', h⟩ := W3_rounds β r (j + 1)
  exact h.iter.2 j (by have := tcost_ge 10 2 0 (by omega) (j + 1) 1; omega)

/-- **NO RETURN**: with the inert mark `K` as the passenger, `K` never comes to the head. -/
theorem W3_no_return (r : List Term) {n : Nat} {l : List Term} : ¬ Hd n (on (W3 ⬝ K) r) (on K l) := by
  intro h
  obtain ⟨v, hv, hs⟩ := W3_endless K r n
  have e := h.iter.1
  rw [e] at hv
  injection hv with hv
  rw [← hv, ForLoop.hdS_on] at hs
  cases hs

/-- … and for every word over the three-write word (the three letters next to the bottom are writes). -/
theorem above_W3_no_return (s : List Lt) (r : List Term) {n : Nat} {l : List Term} :
    ¬ Hd n (on (tw W3 s ⬝ K) r) (on K l) := by
  intro h
  have hE : Endless (on (tw W3 s ⬝ K) r) :=
    Race.Endless.of_hd (pass_junk W3 s K r) (W3_endless (wr W3 s K) (junk W3 s K ++ r))
  obtain ⟨v, hv, hs⟩ := hE n
  rw [h.iter.1] at hv
  injection hv with hv
  rw [← hv, ForLoop.hdS_on] at hs
  cases hs

/-! ## 4. The automaton -/

/-- `S T x y → T y (x y)`. -/
theorem S1 (T x y : Term) : Hd 1 (S ⬝ T ⬝ x ⬝ y) (on (T ⬝ y) [x ⬝ y]) := .of_runH rfl
/-- The bottom rule, as a call: `S S P a b → a b (P a b)`. -/
theorem bot2 (P a b : Term) : Hd 2 (S ⬝ S ⬝ P ⬝ a ⬝ b) (on (a ⬝ b) [P ⬝ a ⬝ b]) := .of_runH rfl

/-- The wrapper of the type D. -/
def cD : Term := S ⬝ S ⬝ (S ⬝ T1)

/-- A RETURN WITH TWO KNOWN ENTRIES: `T β ⇒ β (f β) (g β) [junk]` in exactly `n` steps, for EVERY passenger; nothing
behind the word is used. -/
def R2 (T : Term) (f g : Term → Term) (n : Nat) : Prop :=
  ∀ β : Term, ∃ J : List Term, Hd n (T ⬝ β) (on β (f β :: g β :: J))

/-- **A BLANK KEEPS EVERY `R2` TYPE** (two more steps; one more junk entry, at the END). -/
theorem R2.blank {T : Term} {f g : Term → Term} {n : Nat} (h : R2 T f g n) : R2 (ub ⬝ T) f g (n + 2) := fun β => by
  obtain ⟨J, h1⟩ := h β
  exact ⟨J ++ [S ⬝ S ⬝ T ⬝ β], ((blank_step T β).trans (over h1 [S ⬝ S ⬝ T ⬝ β])).cast (Nat.add_comm 2 n)⟩

/-- Type Bw (`b^i w`, `i ≥ 1`): `β (u β) (S S W1 β) …`. -/
def TyBw (T : Term) (n : Nat) : Prop := R2 T (fun β => u ⬝ β) (fun β => S ⬝ S ⬝ W1 ⬝ β) n
/-- Type Bb (`b^i`, `i ≥ 2`): `β j (S S β j) …`, `j = S S T1 β`. -/
def TyBb (T : Term) (n : Nat) : Prop :=
  R2 T (fun β => S ⬝ S ⬝ T1 ⬝ β) (fun β => S ⬝ S ⬝ β ⬝ (S ⬝ S ⬝ T1 ⬝ β)) n
/-- Type WW (`b^i w w`): `β (u β) (u (S W1) β) …`. -/
def TyWW (T : Term) (n : Nat) : Prop := R2 T (fun β => u ⬝ β) (fun β => u ⬝ (S ⬝ W1) ⬝ β) n
/-- Type D (`b^i w b`): `β (β (cD β)) (S T1 β (β (cD β))) …`: the passenger on ITSELF APPLIED to its wrapping. -/
def TyD (T : Term) (n : Nat) : Prop :=
  R2 T (fun β => β ⬝ (cD ⬝ β)) (fun β => S ⬝ T1 ⬝ β ⬝ (β ⬝ (cD ⬝ β))) n

/-- `[b, w]`, 8 steps. -/
theorem bw_Bw : TyBw (ub ⬝ W1) 8 := fun _ => ⟨[_], .of_runH rfl⟩
/-- `[b, b]`, 8 steps. -/
theorem bb_Bb : TyBb (ub ⬝ T1) 8 := fun _ => ⟨[_], .of_runH rfl⟩
/-- `[w, w]`, 23 steps. -/
theorem ww_WW : TyWW W2 23 := fun _ => ⟨[_, _, _, _, _], .of_runH rfl⟩
/-- `[w, b]`, 25 steps. -/
theorem wb_D : TyD (sw ⬝ T1) 25 := fun _ => ⟨[_, _, _, _, _, _], .of_runH rfl⟩

/-! ### Endless runs -/

/-- `t` reaches `w` (some number of head steps). -/
def Rch (t w : Term) : Prop := ∃ n, Hd n t w
/-- … in at least one step. -/
def Rch1 (t w : Term) : Prop := ∃ n, 0 < n ∧ Hd n t w

theorem Rch.refl (t : Term) : Rch t t := ⟨0, .refl _⟩
theorem Rch.trans {a b c : Term} (h : Rch a b) (h' : Rch b c) : Rch a c := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, h'⟩ := h'
  exact ⟨n + m, h.trans h'⟩
theorem Rch.step {n : Nat} {t v w : Term} {l r : List Term} (h : Hd n t (on v l)) (h' : Rch (on v (l ++ r)) w) :
    Rch (on t r) w := Rch.trans ⟨n, over h r⟩ h'
theorem Rch1.mk {n : Nat} {t v w : Term} {l r : List Term} (hn : 0 < n) (h : Hd n t (on v l))
    (h' : Rch (on v (l ++ r)) w) : Rch1 (on t r) w := by
  obtain ⟨m, h'⟩ := h'
  exact ⟨n + m, Nat.lt_of_lt_of_le hn (Nat.le_add_right n m), (over h r).trans h'⟩

theorem E_step {n : Nat} {t v : Term} {l r : List Term} (h : Hd n t (on v l)) (hu : Endless (on v (l ++ r))) :
    Endless (on t r) := Race.Endless.of_hd (over h r) hu

theorem E_step1 {n : Nat} {t v a : Term} {l r : List Term} (h : Hd n t (on v l))
    (hu : Endless (on v (l ++ a :: r))) : Endless (on (t ⬝ a) r) := E_step (r := a :: r) h hu

theorem endless_of_unbounded {t : Term} (h : ∀ k : Nat, ∃ n v, k < n ∧ Hd n t v) : Endless t := by
  intro j
  obtain ⟨n, v, hk, hv⟩ := h j
  exact hv.iter.2 j hk

/-- **AN INVARIANT THAT IS RESTORED AFTER AT LEAST ONE STEP GIVES AN ENDLESS RUN.** -/
theorem endless_of_inv (Inv : Term → Prop)
    (step : ∀ t, Inv t → ∀ r : List Term, ∃ t' r', Inv t' ∧ Rch1 (on t r) (on t' r')) :
    ∀ t, Inv t → ∀ r, Endless (on t r) := by
  have key : ∀ (k : Nat) (t : Term), Inv t → ∀ r, ∃ n t' r', k ≤ n ∧ Inv t' ∧ Hd n (on t r) (on t' r') := by
    intro k
    induction k with
    | zero => exact fun t ht r => ⟨0, t, r, Nat.le_refl 0, ht, .refl _⟩
    | succ k ih =>
      intro t ht r
      obtain ⟨n, t', r', hn, ht', h⟩ := ih t ht r
      obtain ⟨t'', r'', ht'', m, hm, h'⟩ := step t' ht' r'
      exact ⟨n + m, t'', r'', Nat.add_le_add hn hm, ht'', h.trans h'⟩
  intro t ht r
  apply endless_of_unbounded
  intro k
  obtain ⟨n, t', r', hn, _, h⟩ := key (k + 1) t ht r
  exact ⟨n, _, hn, h⟩

/-- `a` is TRANSPARENT over `b`: `a π ⇒ b π`, whatever stands behind (no step count). -/
def Thru (a b : Term) : Prop := ∀ (π : Term) (r : List Term), ∃ r' : List Term, Rch (on (a ⬝ π) r) (on (b ⬝ π) r')

theorem Thru.refl (a : Term) : Thru a a := fun _ r => ⟨r, Rch.refl _⟩
theorem Thru.pre {a b R : Term} (h : ∀ π, ∃ n l, Hd n (a ⬝ π) (on (b ⬝ π) l)) (hb : Thru b R) : Thru a R :=
  fun π r => by
  obtain ⟨n, l, h1⟩ := h π
  obtain ⟨r', h2⟩ := hb π (l ++ r)
  exact ⟨r', Rch.step h1 h2⟩

/-- **THE RESTART LOOP** (`rounds` without the counts): `R y ⇒ y (c y)` and `c` keeps transparency over `R`: from
any `a` transparent over `R` the run of `R a` is endless (`R a ⇒ R (c a) ⇒ R (c (c a)) ⇒ …`). -/
theorem restart_fall {R c : Term}
    (hR : ∀ (y : Term) (r : List Term), ∃ r', Rch1 (on (R ⬝ y) r) (on (y ⬝ (c ⬝ y)) r'))
    (hc : ∀ a, Thru a R → Thru (c ⬝ a) R) (a : Term) (ha : Thru a R) (r : List Term) : Endless (on (R ⬝ a) r) := by
  refine endless_of_inv (fun t => ∃ a, t = R ⬝ a ∧ Thru a R) ?_ (R ⬝ a) ⟨a, rfl, ha⟩ r
  rintro t ⟨a, rfl, ha⟩ r
  obtain ⟨r1, n, hn, h1⟩ := hR a r
  obtain ⟨r2, m, h2⟩ := ha (c ⬝ a) r1
  exact ⟨R ⬝ (c ⬝ a), r2, ⟨c ⬝ a, rfl, hc a ha⟩, n + m, Nat.lt_of_lt_of_le hn (Nat.le_add_right n m), h1.trans h2⟩

theorem thru_u {a R : Term} (ha : Thru a R) : Thru (u ⬝ a) R := Thru.pre (fun π => ⟨2, [_], u_step a π⟩) ha

/-- TYPE FALL: the run is endless for EVERY passenger and anything behind. -/
def Fall (T : Term) : Prop := ∀ (β : Term) (r : List Term), Endless (on (T ⬝ β) r)

/-- **FALL IS ABSORBING** under both letters (any rest). -/
theorem Fall.blank {T : Term} (h : Fall T) : Fall (ub ⬝ T) := fun β _ => E_step (blank_step T β) (h β _)
theorem Fall.write {T : Term} (h : Fall T) : Fall (sw ⬝ T) := fun α _ => E_step (sw_step T α) (h _ _)

/-- A falling rest never hands control to the inert passenger `K`. -/
theorem Fall.no_return {T : Term} (h : Fall T) (r : List Term) {n : Nat} {l : List Term} :
    ¬ Hd n (on (T ⬝ K) r) (on K l) := by
  intro h'
  obtain ⟨v, hv, hs⟩ := h K r n
  have e := h'.iter.1
  rw [e] at hv
  injection hv with hv
  rw [← hv, ForLoop.hdS_on] at hs
  cases hs

/-! ### A write over each two-letter type falls (symbolic rest) -/

/-- The first junk entry of a Bw rest at the passenger `S T` is transparent over the rest. -/
theorem jBw_thru {T : Term} {n : Nat} (h : TyBw T n) : Thru (S ⬝ S ⬝ W1 ⬝ (S ⬝ T)) T := fun π r => by
  have h0 : Hd 3 (S ⬝ S ⬝ W1 ⬝ (S ⬝ T) ⬝ π) (on (T ⬝ (W1 ⬝ (S ⬝ T) ⬝ π)) [π ⬝ (W1 ⬝ (S ⬝ T) ⬝ π)]) := .of_runH rfl
  obtain ⟨J, h1⟩ := h (W1 ⬝ (S ⬝ T) ⬝ π)
  constructor
  refine Rch.step h0 (Rch.step h1 ?_)
  refine Rch.step (ret1 (S ⬝ T) π) ?_
  show Rch (on (S ⬝ T ⬝ (u ⬝ (S ⬝ T)) ⬝ π) _) _
  exact Rch.step (S1 T _ π) (Rch.refl _)

/-- **A WRITE OVER A Bw REST FALLS** (`b^i w`, `i ≥ 1`, below; any passenger, anything behind):
`T j ⇒ T (u j) ⇒ T (u (u j)) ⇒ …`, `j = S S W1 (S T)`. -/
theorem sw_Bw_fall {T : Term} {n : Nat} (hn : 0 < n) (h : TyBw T n) : Fall (sw ⬝ T) := by
  intro α r
  refine E_step (sw_step T α) ?_
  obtain ⟨J1, h1⟩ := h (T ⬝ (S ⬝ T) ⬝ α)
  refine E_step h1 ?_
  obtain ⟨J2, h2⟩ := h (S ⬝ T)
  refine E_step1 h2 ?_
  show Endless (on (S ⬝ T ⬝ (u ⬝ (S ⬝ T)) ⬝ (S ⬝ S ⬝ W1 ⬝ (S ⬝ T))) _)
  refine E_step (S1 T _ _) ?_
  refine restart_fall (R := T) (c := u) (fun y r => ?_) (fun a ha => thru_u ha) _ (jBw_thru h) _
  obtain ⟨J, hy⟩ := h y
  exact ⟨(S ⬝ S ⬝ W1 ⬝ y :: J) ++ r, Rch1.mk hn hy (Rch.refl _)⟩

/-- The restart of the WW fall (`Q` at `T = W2`). -/
def QT (T : Term) : Term := S ⬝ (S ⬝ S) ⬝ (S ⬝ W1) ⬝ (S ⬝ T)

theorem QT_step (T y : Term) :
    Hd 10 (QT T ⬝ y)
      (on y [u ⬝ y, S ⬝ T ⬝ y, u ⬝ y ⬝ (y ⬝ (u ⬝ y)) ⬝ (S ⬝ T ⬝ y), S ⬝ T ⬝ (S ⬝ W1 ⬝ (S ⬝ T)) ⬝ y]) :=
  .of_runH rfl

/-- The second entry of a WW return at the passenger `S T`, called on anything, makes the restart `QT T` on itself
under one blank. -/
theorem jWW_falls (T π : Term) :
    ∃ l, Hd 9 (u ⬝ (S ⬝ W1) ⬝ (S ⬝ T) ⬝ π) (on (QT T ⬝ (u ⬝ QT T)) l) := ⟨[_, _, _], .of_runH rfl⟩

/-- **A WRITE OVER A WW REST FALLS** (`b^i w w` below): `W3_falls` for every number of blanks on the two writes. -/
theorem sw_WW_fall {T : Term} {n : Nat} (h : TyWW T n) : Fall (sw ⬝ T) := by
  intro α r
  refine E_step (sw_step T α) ?_
  obtain ⟨J1, h1⟩ := h (T ⬝ (S ⬝ T) ⬝ α)
  refine E_step h1 ?_
  obtain ⟨J2, h2⟩ := h (S ⬝ T)
  refine E_step1 h2 ?_
  show Endless (on (S ⬝ T ⬝ (u ⬝ (S ⬝ T)) ⬝ (u ⬝ (S ⬝ W1) ⬝ (S ⬝ T))) _)
  refine E_step (S1 T _ _) ?_
  obtain ⟨J3, h3⟩ := h (u ⬝ (S ⬝ W1) ⬝ (S ⬝ T))
  refine E_step h3 ?_
  show Endless (on (u ⬝ (S ⬝ W1) ⬝ (S ⬝ T) ⬝ (u ⬝ (u ⬝ (S ⬝ W1) ⬝ (S ⬝ T)))) _)
  obtain ⟨l, h4⟩ := jWW_falls T (u ⬝ (u ⬝ (S ⬝ W1) ⬝ (S ⬝ T)))
  refine E_step h4 ?_
  exact restart_fall (R := QT T) (c := u) (fun y r => ⟨_, Rch1.mk (Nat.succ_pos 9) (QT_step T y) (Rch.refl _)⟩)
    (fun a ha => thru_u ha) _ (thru_u (Thru.refl _)) _

/-- **A WRITE OVER A Bb REST FALLS** (`b^i`, `i ≥ 2`, below): `T v ⇒ T (S S (S T) (S S T1 v))`, a nest that grows by
two layers a round, walked down to `j' = S S T1 (S T)` every round. -/
theorem sw_Bb_fall {T : Term} {n : Nat} (hn : 0 < n) (h : TyBb T n) : Fall (sw ⬝ T) := by
  intro α r
  refine E_step (sw_step T α) ?_
  obtain ⟨J1, h1⟩ := h (T ⬝ (S ⬝ T) ⬝ α)
  refine E_step h1 ?_
  obtain ⟨J2, h2⟩ := h (S ⬝ T)
  refine E_step1 h2 ?_
  show Endless (on (S ⬝ T ⬝ (S ⬝ S ⬝ T1 ⬝ (S ⬝ T)) ⬝ (S ⬝ S ⬝ (S ⬝ T) ⬝ (S ⬝ S ⬝ T1 ⬝ (S ⬝ T)))) _)
  refine E_step (S1 T _ _) ?_
  refine endless_of_inv (fun t => ∃ v, t = T ⬝ v ∧ Thru v (S ⬝ S ⬝ T1 ⬝ (S ⬝ T))) ?_ _
    ⟨_, rfl, Thru.pre (fun π => ⟨2, [_], bot2 (S ⬝ T) _ π⟩) (Thru.refl _)⟩ _
  rintro t ⟨v, rfl, hv⟩ r
  obtain ⟨J, k1⟩ := h v
  obtain ⟨r1, g1⟩ := hv (S ⬝ S ⬝ T1 ⬝ v) ((S ⬝ S ⬝ v ⬝ (S ⬝ S ⬝ T1 ⬝ v) :: J) ++ r)
  have k2 : Hd 3 (S ⬝ S ⬝ T1 ⬝ (S ⬝ T) ⬝ (S ⬝ S ⬝ T1 ⬝ v))
      (on (T ⬝ (T1 ⬝ (S ⬝ T) ⬝ (S ⬝ S ⬝ T1 ⬝ v))) [S ⬝ S ⬝ T1 ⬝ v ⬝ (T1 ⬝ (S ⬝ T) ⬝ (S ⬝ S ⬝ T1 ⬝ v))]) :=
    .of_runH rfl
  obtain ⟨J', k3⟩ := h (T1 ⬝ (S ⬝ T) ⬝ (S ⬝ S ⬝ T1 ⬝ v))
  have g3 : ∃ r', Rch (on (S ⬝ S ⬝ T1 ⬝ (S ⬝ T) ⬝ (S ⬝ S ⬝ T1 ⬝ v)) r1)
      (on (T ⬝ (S ⬝ S ⬝ (S ⬝ T) ⬝ (S ⬝ S ⬝ T1 ⬝ v))) r') := by
    constructor
    refine Rch.step k2 (Rch.step k3 ?_)
    refine Rch.step (ret_b (S ⬝ T) (S ⬝ S ⬝ T1 ⬝ v)) ?_
    show Rch (on (S ⬝ T ⬝ (S ⬝ S ⬝ T1 ⬝ v) ⬝ (S ⬝ S ⬝ (S ⬝ T) ⬝ (S ⬝ S ⬝ T1 ⬝ v))) _) _
    exact Rch.step (S1 T _ _) (Rch.refl _)
  obtain ⟨r3, g3⟩ := g3
  exact ⟨T ⬝ (S ⬝ S ⬝ (S ⬝ T) ⬝ (S ⬝ S ⬝ T1 ⬝ v)), r3,
    ⟨_, rfl, Thru.pre (fun π => ⟨2, [_], bot2 (S ⬝ T) _ π⟩) (Thru.pre (fun π => ⟨2, [_], bot2 T1 v π⟩) hv)⟩,
    Rch1.mk hn k1 (g1.trans g3)⟩

/-- **A WRITE OVER A D REST FALLS** (`b^i w b` below): `T a ⇒ T (a (cD a)) ⇒ T (cD a)` for every `a` transparent
over `T`: `T v ⇒ T (cD v) ⇒ T (cD (cD v)) ⇒ …`. -/
theorem sw_D_fall {T : Term} {n : Nat} (hn : 0 < n) (h : TyD T n) : Fall (sw ⬝ T) := by
  intro α r
  refine E_step (sw_step T α) ?_
  obtain ⟨J1, h1⟩ := h (T ⬝ (S ⬝ T) ⬝ α)
  refine E_step h1 ?_
  obtain ⟨J2, h2⟩ := h (S ⬝ T)
  refine E_step1 h2 ?_
  show Endless (on (S ⬝ T ⬝ (S ⬝ T ⬝ (cD ⬝ (S ⬝ T))) ⬝ (S ⬝ T1 ⬝ (S ⬝ T) ⬝ (S ⬝ T ⬝ (cD ⬝ (S ⬝ T))))) _)
  refine E_step (S1 T _ _) ?_
  obtain ⟨J3, h3⟩ := h (S ⬝ T1 ⬝ (S ⬝ T) ⬝ (S ⬝ T ⬝ (cD ⬝ (S ⬝ T))))
  refine E_step h3 ?_
  refine E_step (S1 T1 (S ⬝ T) (S ⬝ T ⬝ (cD ⬝ (S ⬝ T)))) ?_
  show Endless (on (T1 ⬝ (S ⬝ T ⬝ (cD ⬝ (S ⬝ T))) ⬝ (S ⬝ T ⬝ (S ⬝ T ⬝ (cD ⬝ (S ⬝ T))))) _)
  refine E_step (ret_b _ _) ?_
  show Endless (on (S ⬝ T ⬝ (cD ⬝ (S ⬝ T)) ⬝ (S ⬝ T ⬝ (S ⬝ T ⬝ (cD ⬝ (S ⬝ T))))) _)
  refine E_step (S1 T _ _) ?_
  refine endless_of_inv (fun t => ∃ a, t = T ⬝ a ∧ Thru a T) ?_ _
    ⟨_, rfl, Thru.pre (fun π => ⟨1, [_], S1 T _ π⟩) (Thru.refl T)⟩ _
  rintro t ⟨a, rfl, ha⟩ r
  obtain ⟨J, k1⟩ := h a
  obtain ⟨r1, g1⟩ := ha (a ⬝ (cD ⬝ a)) ((S ⬝ T1 ⬝ a ⬝ (a ⬝ (cD ⬝ a)) :: J) ++ r)
  obtain ⟨J', k2⟩ := h (a ⬝ (cD ⬝ a))
  obtain ⟨r2, g2⟩ := ha (cD ⬝ a)
    ((a ⬝ (cD ⬝ a) ⬝ (cD ⬝ (a ⬝ (cD ⬝ a))) :: S ⬝ T1 ⬝ (a ⬝ (cD ⬝ a)) ⬝ (a ⬝ (cD ⬝ a) ⬝ (cD ⬝ (a ⬝ (cD ⬝ a)))) :: J') ++ r1)
  exact ⟨T ⬝ (cD ⬝ a), r2, ⟨_, rfl, Thru.pre (fun π => ⟨2, [_], bot2 (S ⬝ T1) a π⟩) ha⟩,
    Rch1.mk hn k1 (g1.trans (Rch.step k2 g2))⟩

/-! ### The table -/

inductive Ty
  | E
  | A
  | P
  | Bw
  | Bb
  | WW
  | D
  | F

/-- THE TRANSITION TABLE (a letter put on top of a rest of the given type). -/
def δ : Lt → Ty → Ty
  | .b, .E => .P
  | .b, .A => .Bw
  | .b, .P => .Bb
  | .b, .Bw => .Bw
  | .b, .Bb => .Bb
  | .b, .WW => .WW
  | .b, .D => .D
  | .b, .F => .F
  | .w, .E => .A
  | .w, .A => .WW
  | .w, .P => .D
  | .w, .Bw => .F
  | .w, .Bb => .F
  | .w, .WW => .F
  | .w, .D => .F
  | .w, .F => .F

/-- The type of a word, read from the bottom. -/
def ty : List Lt → Ty
  | [] => .E
  | x :: s => δ x (ty s)

/-- The exact step counts of the returns, by the same table. -/
def δn : Lt → Ty → Nat → Nat
  | .b, .E, _ => 6
  | .b, .A, _ => 8
  | .b, .P, _ => 8
  | .b, _, n => n + 2
  | .w, .E, _ => 6
  | .w, .A, _ => 23
  | .w, .P, _ => 25
  | .w, _, n => n

def tn : List Lt → Nat
  | [] => 2
  | x :: s => δn x (ty s) (tn s)

/-- THE BEHAVIOURAL PREDICATE.  E, A, P are single words (the pins `bot_E`, `ret1`, `ret_b` give their behaviour);
the four two-letter types are `R2` returns in exactly `n > 0` steps; F is `Fall`. -/
def Has : Ty → Term → Nat → Prop
  | .E, T, n => T = S ⬝ S ∧ n = 2
  | .A, T, n => T = W1 ∧ n = 6
  | .P, T, n => T = T1 ∧ n = 6
  | .Bw, T, n => 0 < n ∧ TyBw T n
  | .Bb, T, n => 0 < n ∧ TyBb T n
  | .WW, T, n => 0 < n ∧ TyWW T n
  | .D, T, n => 0 < n ∧ TyD T n
  | .F, T, _ => Fall T

/-- **EACH LETTER ACTS ON TYPES** (sixteen cases; the rest is symbolic in the ten cases from Bw, Bb, WW, D, F). -/
theorem has_step : ∀ (x : Lt) (τ : Ty) (T : Term) (n : Nat), Has τ T n → Has (δ x τ) (unit x ⬝ T) (δn x τ n)
  | .b, .E, _, _, ⟨rfl, _⟩ => ⟨rfl, rfl⟩
  | .w, .E, _, _, ⟨rfl, _⟩ => ⟨rfl, rfl⟩
  | .b, .A, _, _, ⟨rfl, _⟩ => ⟨Nat.succ_pos 7, bw_Bw⟩
  | .w, .A, _, _, ⟨rfl, _⟩ => ⟨Nat.succ_pos 22, ww_WW⟩
  | .b, .P, _, _, ⟨rfl, _⟩ => ⟨Nat.succ_pos 7, bb_Bb⟩
  | .w, .P, _, _, ⟨rfl, _⟩ => ⟨Nat.succ_pos 24, wb_D⟩
  | .b, .Bw, _, _, ⟨_, h⟩ => ⟨Nat.succ_pos _, h.blank⟩
  | .b, .Bb, _, _, ⟨_, h⟩ => ⟨Nat.succ_pos _, h.blank⟩
  | .b, .WW, _, _, ⟨_, h⟩ => ⟨Nat.succ_pos _, h.blank⟩
  | .b, .D, _, _, ⟨_, h⟩ => ⟨Nat.succ_pos _, h.blank⟩
  | .b, .F, _, _, h => h.blank
  | .w, .Bw, _, _, ⟨hn, h⟩ => sw_Bw_fall hn h
  | .w, .Bb, _, _, ⟨hn, h⟩ => sw_Bb_fall hn h
  | .w, .WW, _, _, ⟨_, h⟩ => sw_WW_fall h
  | .w, .D, _, _, ⟨hn, h⟩ => sw_D_fall hn h
  | .w, .F, _, _, h => h.write

/-- **THE AUTOMATON THEOREM**: every word tower over `S S` has the type its word is given by the table. -/
theorem automaton : ∀ s : List Lt, Has (ty s) (tw (S ⬝ S) s) (tn s)
  | [] => ⟨rfl, rfl⟩
  | x :: s => has_step x (ty s) (tw (S ⬝ S) s) (tn s) (automaton s)

/-! ### The regular set -/

def lvl : Ty → Nat
  | .E => 0
  | .A => 1
  | .P => 1
  | .Bw => 2
  | .Bb => 2
  | .WW => 2
  | .D => 2
  | .F => 3

theorem δ_F : ∀ (x : Lt) (τ : Ty), δ x τ = .F → τ = .F ∨ (x = .w ∧ 2 ≤ lvl τ) := by
  intro x τ h
  cases x <;> cases τ <;> first
    | exact .inl rfl
    | exact .inr ⟨rfl, Nat.le_refl 2⟩
    | cases h

theorem w_deep : ∀ τ : Ty, 2 ≤ lvl τ → δ .w τ = .F := by
  intro τ h
  cases τ <;> first
    | rfl
    | exact absurd h (by decide)

theorem δ_absorb (x : Lt) : δ x .F = .F := by cases x <;> rfl

theorem two_deep : ∀ (x y : Lt) (τ : Ty), 2 ≤ lvl (δ x (δ y τ)) := by
  intro x y τ
  cases x <;> cases y <;> cases τ <;> decide

theorem len_deep : ∀ s : List Lt, 2 ≤ s.length → 2 ≤ lvl (ty s)
  | [], h => absurd h (Nat.not_succ_le_zero 1)
  | [_], h => absurd h (Nat.not_succ_le_self 1)
  | x :: y :: s, _ => two_deep x y (ty s)

theorem deep_len : ∀ s : List Lt, 2 ≤ lvl (ty s) → 2 ≤ s.length
  | [], h => absurd h (by decide)
  | [x], h => by cases x <;> exact absurd h (by decide)
  | _ :: _ :: s, _ => Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

theorem ty_absorb : ∀ (s₁ s : List Lt), ty s = .F → ty (s₁ ++ s) = .F
  | [], _, h => h
  | x :: s₁, s, h => by
    show δ x (ty (s₁ ++ s)) = .F
    rw [ty_absorb s₁ s h]
    exact δ_absorb x

/-- **THE REGULAR SET**: a word falls (by the table) exactly when some WRITE has AT LEAST TWO LETTERS BELOW it. -/
theorem ty_F_iff (s : List Lt) : ty s = .F ↔ ∃ s₁ s₂, s = s₁ ++ .w :: s₂ ∧ 2 ≤ s₂.length := by
  constructor
  · induction s with
    | nil => intro h; cases h
    | cons x s ih =>
      intro h
      rcases δ_F x (ty s) h with h1 | ⟨rfl, h2⟩
      · obtain ⟨s₁, s₂, rfl, h3⟩ := ih h1
        exact ⟨x :: s₁, s₂, rfl, h3⟩
      · exact ⟨[], s, rfl, deep_len s h2⟩
  · rintro ⟨s₁, s₂, rfl, h⟩
    exact ty_absorb s₁ _ (w_deep _ (len_deep s₂ h))

/-! ### The dichotomy, behaviourally -/

theorem δ_ne_E : ∀ (x : Lt) (τ : Ty), δ x τ ≠ .E := by
  intro x τ h
  cases x <;> cases τ <;> cases h

/-- **RETURN** (every non-empty word that the table does not send to F; every passenger `β`, one entry `z` behind):
at step `tn s` the term is headed by the passenger, and its first entry is one of FOUR forms. -/
theorem returns (s : List Lt) (hs : s ≠ []) (hF : ty s ≠ .F) (β z : Term) :
    ∃ (e : Term) (J : List Term), Hd (tn s) (tw (S ⬝ S) s ⬝ β ⬝ z) (on β (e :: J)) ∧
      (e = u ⬝ β ∨ e = z ∨ e = S ⬝ S ⬝ T1 ⬝ β ∨ e = β ⬝ (cD ⬝ β)) := by
  have h := automaton s
  generalize hτ : ty s = τ at h hF
  cases τ with
  | E =>
    cases s with
    | nil => exact absurd rfl hs
    | cons x s => exact absurd hτ (δ_ne_E x (ty s))
  | A =>
    obtain ⟨hT, hn⟩ := h
    rw [hT, hn]
    exact ⟨_, _, ret1 β z, .inl rfl⟩
  | P =>
    obtain ⟨hT, hn⟩ := h
    rw [hT, hn]
    exact ⟨_, _, ret_b β z, .inr (.inl rfl)⟩
  | Bw =>
    obtain ⟨J, hJ⟩ := h.2 β
    exact ⟨_, _, over hJ [z], .inl rfl⟩
  | Bb =>
    obtain ⟨J, hJ⟩ := h.2 β
    exact ⟨_, _, over hJ [z], .inr (.inr (.inl rfl))⟩
  | WW =>
    obtain ⟨J, hJ⟩ := h.2 β
    exact ⟨_, _, over hJ [z], .inl rfl⟩
  | D =>
    obtain ⟨J, hJ⟩ := h.2 β
    exact ⟨_, _, over hJ [z], .inr (.inr (.inr rfl))⟩
  | F => exact absurd rfl hF

/-- **FALL** (every word with a write over at least two letters): endless for every passenger, anything behind. -/
theorem falls (s : List Lt) (h : ty s = .F) : Fall (tw (S ⬝ S) s) := by
  have h' := automaton s
  rw [h] at h'
  exact h'

/-- … and the inert passenger `K` never comes to the head. -/
theorem no_return (s : List Lt) (h : ty s = .F) (r : List Term) {n : Nat} {l : List Term} :
    ¬ Hd n (on (tw (S ⬝ S) s ⬝ K) r) (on K l) := (falls s h).no_return r

/-- Returning words do not fall (the converse of `falls`, behaviourally, through the inert passenger). -/
theorem excl (s : List Lt) (hs : s ≠ []) (hF : ty s ≠ .F) : ¬ Fall (tw (S ⬝ S) s) := by
  intro hf
  obtain ⟨e, J, h, _⟩ := returns s hs hF K K
  exact hf.no_return [K] (n := tn s) (l := e :: J) h

/-- The return comes within `2 |s| + 23` steps (for words of type F, `tn` is a number with no run attached). -/
theorem tn_le : ∀ s : List Lt, tn s ≤ 2 * s.length + 23
  | [] => by decide
  | x :: s => by
    have ih := tn_le s
    have h := automaton s
    show δn x (ty s) (tn s) ≤ 2 * (s.length + 1) + 23
    revert h ih
    generalize ty s = τ
    generalize tn s = n
    intro ih h
    cases x <;> cases τ <;> first
      | (obtain ⟨_, rfl⟩ := h; show (_ : Nat) ≤ _; omega)
      | (show (_ : Nat) ≤ _; simp only [δn]; omega)

/-! ### Appended words -/

/-- A word read as a map on types. -/
def run : List Lt → Ty → Ty
  | [], τ => τ
  | x :: V, τ => δ x (run V τ)

theorem run_append : ∀ (a b : List Lt) (τ : Ty), run (a ++ b) τ = run a (run b τ)
  | [], _, _ => rfl
  | x :: a, b, τ => congrArg (δ x) (run_append a b τ)

theorem ty_run : ∀ (a b : List Lt), ty (a ++ b) = run a (ty b)
  | [], _ => rfl
  | x :: a, b => congrArg (δ x) (ty_run a b)

theorem δ_mono : ∀ (x : Lt) (τ : Ty), δ x τ = τ ∨ lvl τ < lvl (δ x τ) := by
  intro x τ
  cases x <;> cases τ <;> first
    | exact .inl rfl
    | exact .inr (by decide)

/-- Every word either fixes a type or raises its level. -/
theorem run_mono : ∀ (V : List Lt) (τ : Ty), run V τ = τ ∨ lvl τ < lvl (run V τ)
  | [], _ => .inl rfl
  | x :: V, τ => by
    show δ x (run V τ) = τ ∨ lvl τ < lvl (δ x (run V τ))
    rcases run_mono V τ with e | l <;> rcases δ_mono x (run V τ) with e' | l'
    · exact .inl (e'.trans e)
    · right
      rw [e] at l' ⊢
      exact l'
    · right
      rw [e']
      exact l
    · exact .inr (Nat.lt_trans l l')

theorem lvl_le : ∀ τ : Ty, lvl τ ≤ 3 := by
  intro τ
  cases τ <;> decide

theorem fix3 (G : Ty → Ty) (hG : ∀ τ, G τ = τ ∨ lvl τ < lvl (G τ)) (τ : Ty) : G (G (G (G τ))) = G (G (G τ)) := by
  rcases hG τ with e0 | l0
  · rw [e0, e0, e0, e0]
  · rcases hG (G τ) with e1 | l1
    · rw [e1, e1, e1]
    · rcases hG (G (G τ)) with e2 | l2
      · rw [e2, e2]
      · rcases hG (G (G (G τ))) with e3 | l3
        · exact e3
        · have a1 : 1 ≤ lvl (G τ) := Nat.lt_of_le_of_lt (Nat.zero_le _) l0
          have a2 : 2 ≤ lvl (G (G τ)) := Nat.lt_of_le_of_lt a1 l1
          have a3 : 3 ≤ lvl (G (G (G τ))) := Nat.lt_of_le_of_lt a2 l2
          have a4 : 4 ≤ lvl (G (G (G (G τ)))) := Nat.lt_of_le_of_lt a3 l3
          exact absurd (Nat.le_trans a4 (lvl_le _)) (by decide)

/-- `n` copies of the unit `V`. -/
def pwr (V : List Lt) : Nat → List Lt
  | 0 => []
  | n + 1 => V ++ pwr V n

theorem run_pwr3 (V : List Lt) (τ : Ty) : run (pwr V 3) τ = run V (run V (run V τ)) := by
  show run (V ++ (V ++ (V ++ []))) τ = _
  rw [run_append, run_append, run_append]
  rfl

theorem run_pwr_stable (V : List Lt) : ∀ (n : Nat) (τ : Ty), run (pwr V (n + 3)) τ = run (pwr V 3) τ
  | 0, _ => rfl
  | n + 1, τ => by
    show run (V ++ pwr V (n + 3)) τ = _
    rw [run_append, run_pwr_stable V n τ, run_pwr3, fix3 (run V) (run_mono V)]

/-- **THE TYPE OF `s₁ V^n s₂` IS THE SAME FOR ALL `n ≥ 3`** (any fixed unit word `V`, anything fixed above and below). -/
theorem ty_stable (s₁ V s₂ : List Lt) (n : Nat) :
    ty (s₁ ++ pwr V (n + 3) ++ s₂) = ty (s₁ ++ pwr V 3 ++ s₂) := by
  rw [List.append_assoc, List.append_assoc, ty_run, ty_run (pwr V (n + 3)), ty_run s₁, ty_run (pwr V 3),
    run_pwr_stable]

/-- **A TEST OF THE TYPE ALONE FIRST HOLDS AT A ROUND AT MOST 3, OR NEVER**: whatever is tested on the type of the
word (`P` arbitrary), if the test holds at some round `n` of the appended words `s₁ V^n s₂`, it already holds at a
round `m ≤ 3`.  Tests that read the junk, the step count or written units are outside this statement. -/
theorem exit_round (P : Ty → Prop) (s₁ V s₂ : List Lt) (n : Nat) (h : P (ty (s₁ ++ pwr V n ++ s₂))) :
    ∃ m, m ≤ 3 ∧ P (ty (s₁ ++ pwr V m ++ s₂)) := by
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · exact ⟨n, Nat.le_of_lt h3, h⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, (Nat.sub_add_cancel h3).symm⟩
    rw [ty_stable] at h
    exact ⟨3, Nat.le_refl 3, h⟩

/-- **FROM ROUND 3 ON EVERY ROUND HAS ONE AND THE SAME TYPE**, behaviourally: the tower of `s₁ V^(n+3) s₂` has the type
of `s₁ V^3 s₂`, with its own step count. -/
theorem loop_type (s₁ V s₂ : List Lt) (n : Nat) :
    Has (ty (s₁ ++ pwr V 3 ++ s₂)) (tw (S ⬝ S) (s₁ ++ pwr V (n + 3) ++ s₂)) (tn (s₁ ++ pwr V (n + 3) ++ s₂)) := by
  rw [← ty_stable s₁ V s₂ n]
  exact automaton _

/-- The unit `[w]` over the empty word has four different types at rounds 0, 1, 2, 3. -/
theorem w_rounds : ty (pwr [.w] 0) = .E ∧ ty (pwr [.w] 1) = .A ∧ ty (pwr [.w] 2) = .WW ∧ ty (pwr [.w] 3) = .F :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The bound 3 of `exit_round` is attained: with the test `(· = F)` and `V = [w]` the first round is 3. -/
theorem sharp : ty (pwr [.w] 3) = .F ∧ ∀ m, m < 3 → ty (pwr [.w] m) ≠ .F := by
  refine ⟨rfl, fun m hm => ?_⟩
  match m, hm with
  | 0, _ => exact fun h => by cases h
  | 1, _ => exact fun h => by cases h
  | 2, _ => exact fun h => by cases h

/-! ### The words of length three (including blanks between writes) -/

theorem www_falls : Fall (tw (S ⬝ S) [.w, .w, .w]) := falls _ rfl
theorem wbw_falls : Fall (tw (S ⬝ S) [.w, .b, .w]) := falls _ rfl
theorem wwb_falls : Fall (tw (S ⬝ S) [.w, .w, .b]) := falls _ rfl
theorem wbb_falls : Fall (tw (S ⬝ S) [.w, .b, .b]) := falls _ rfl
theorem bww_WW : TyWW (tw (S ⬝ S) [.b, .w, .w]) 25 := (automaton [.b, .w, .w]).2
theorem bbw_Bw : TyBw (tw (S ⬝ S) [.b, .b, .w]) 10 := (automaton [.b, .b, .w]).2
theorem bwb_D : TyD (tw (S ⬝ S) [.b, .w, .b]) 27 := (automaton [.b, .w, .b]).2
theorem bbb_Bb : TyBb (tw (S ⬝ S) [.b, .b, .b]) 10 := (automaton [.b, .b, .b]).2

/-! ### What the format carries -/

/-- `i` blanks over `T`. -/
def bt (T : Term) : Nat → Term
  | 0 => T
  | i + 1 => ub ⬝ bt T i

/-- The junk of `i` blanks: one entry `S S (bt T k) β` per blank, the lowest blank's first. -/
def bj (T β : Term) : Nat → List Term
  | 0 => []
  | i + 1 => bj T β i ++ [S ⬝ S ⬝ bt T i ⬝ β]

theorem bj_len (T β : Term) : ∀ i : Nat, (bj T β i).length = i
  | 0 => rfl
  | i + 1 => by
    show (bj T β i ++ [_]).length = i + 1
    rw [List.length_append, bj_len T β i]
    rfl

/-- **THE COUNT OF TOP BLANKS IS CARRIED AS JUNK** (any rest `T`, any passenger, anything behind): `i` blanks hand the
passenger to the rest and put EXACTLY `i` entries between the rest's own junk and what stood behind.  No test of
this count is made here. -/
theorem blank_tower (T β : Term) : ∀ (i : Nat) (r : List Term),
    Hd (2 * i) (on (bt T i ⬝ β) r) (on (T ⬝ β) (bj T β i ++ r))
  | 0, _ => .refl _
  | i + 1, r => by
    have h := blank_tower T β i ([S ⬝ S ⬝ bt T i ⬝ β] ++ r)
    show Hd (2 * (i + 1)) _ (on _ ((bj T β i ++ [_]) ++ r))
    rw [List.append_assoc]
    exact ((over (blank_step (bt T i) β) r).trans h).cast (by omega)

/-- Each such entry, called on `y`, calls the passenger on `y` (2 steps), the sealed rest behind. -/
theorem bj_call (T β y : Term) : Hd 2 (S ⬝ S ⬝ T ⬝ β ⬝ y) (on (β ⬝ y) [T ⬝ β ⬝ y]) := .of_runH rfl

end SweepTypes
