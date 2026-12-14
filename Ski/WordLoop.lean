import Ski.FreeRound
import Ski.SlotLaw
import Ski.OpenLetter
import Ski.EntryCalc
import Ski.ForLoop
import Ski.WordReader
open Term HnfS

/-!
# WordLoop: a fixed restart over words: search, write, restart

All runs are plain head runs (`ParityStack.Hd`), hand-built and pinned by `.of_runH rfl` with symbolic parameters.
PROVED: the units `blank_step` (the blank `ub = S S (S S)`, 2 steps), `mark_step` (a mark `S A`, 1 step), `ql_push`
(a writer letter `ql c N = S (S N) c`, 2 steps) and `M_step` (the restart `M = S (S S S) ub`, 3 steps); for the
words `W` (blanks, marks that carry a word, stops) with the tower `tw`, the writer `prog`, the first non-blank letter
`look`, the blanks in front of it `depth`, and the next word `nx` (built with `rapp`): `push_tw`, `write`,
`search_fire`, `search_stop`, `search_bot`; `gen` (one round, all words, exact steps), `Gens`, `gens` (all rounds),
`halt_run` (a stop: `K` at the head), `bottom_run`, `never_bottom`; `grow_gens` and `tc_closed` (a mark that writes
`m` blanks: an endless loop at an exact cost); `prog_pure`, `tw_pure`, `M_size` (8 leaves), `pure_no_exit` and
`no_exit` (a stop-free word on a pure-S bottom never brings `K` to the head); the dynamics `look_nx`,
`last_not_first`, `lst_lt`, `settles`, `next_halts`, `next_same`, `ht_chain`; the end terms `seal_end`,
`restart_ptr`, `report_end`, `keep2_end`, `half_layer_end`, and `seal_law` (an instance of `ForLoop.passenger_law`);
and, in the last section, pre-fired units for `WordReader`'s codes: `gb_step`, `gc_step`, `ga0_step`, `ga1_step`,
`grun`, `twogen`, `twogen_iff`, `writes_G2_word`, `g2_handover_end`, `g2_code_S` (`G2` in these names refers to
`WordReader`'s letter format `jl e N = S (S S e) N`).

WHAT THIS IS.  A fixed 8-leaf restart `M` and fixed unit shapes: the blank `ub`, a mark `S A`, a stop `S K`.  The
input is the word.  Each mark carries its writer program `prog γ`, a chain of writer letters that ends in `M`; so
from round 2 on, the `M` that restarts the loop is a copy taken from the state (the tail of the fired mark's writer).
`M z` runs the word `z` on the passenger `ub z`, the word itself under one blank (`M_step`).  One round (`gen`):
search for the first non-blank letter (non-destructive: a blank passes the same passenger on, `blank_step`); if it
is a mark with the word `γ`, its writer writes `γ` reversed plus one blank on top of the whole old word
(`nx γ w`), and `M` restarts on the result, after exactly `2 * depth w + 2 * len γ + 4` steps.  A stop letter exits
with `K` at the head (`halt_run`, exact steps); a word with no letter hands the bottom the word under one blank
(`bottom_run`).  Written form = running form: what a writer writes is again a tower of units (`push_tw`).

WHAT THIS IS NOT.  Not a transducer: one write burst per round, at the first non-blank letter; the rest below the
mark gets the old passenger and is not run within the round (`mark_step`, `gen`).  Not a test of a count against an
input: the blank count only lengthens the walk (`grow_gens`, `tc_closed`).  No state bit.  The dynamics settle
(`settles`): from a first mark with the word `γ`, within `ht γ` rounds the fired mark's word either ends (its last
non-blank letter) in a stop, and the next round exits (`next_halts`, `halt_run`), or is all blanks, and the same mark
fires in every later round (`next_same`, `grow_gens`); so within `ht γ + 1` rounds the run reaches the exit or one
mark firing for ever.  The letter found next is the LAST non-blank letter of the fired mark's word (`look_nx`,
`last_not_first`), and the nesting height falls (`lst_lt`).  So the run computes one function of the input: the
last-non-blank-letter path down from the first mark.  A start made of a stop-free word on a pure-S bottom never
brings `K` to the head (`no_exit`).  Whether a run exits is decided by a structural recursion on the input along
that path (that the all-blanks case never exits uses `grow_gens` and the determinism of head runs, by hand).
Nothing here concerns universality.

PRIOR ART in the library.  `OpenLetter.search` searches, one way.  `OpenLetter.ret` writes `J b (S z)`, a letter
over a half layer (`half_layer_end`).  `SelfWrite.round` gives endless rounds on self-written state, with no search.
In `UpDown` a count made in the run sets the round length.  New here: search + write + restart closed in one format
for all words, with exact costs.

PRE-FIRED UNITS (last section).  A `WordReader` letter is read with the visitor `S S` behind it.  The pre-fired unit
`gu x = code x ⬝ S S` needs no visitor: `gu x ⬝ T ⬝ α` is `code x` on `[S S, T, α]`, so `grun` reads every word
over b, c, a with the state directly behind the tower, at exact steps.  `twogen`: generation 1, a static chain of
writer letters into which the word is compiled (`g1prog ss`), writes the tower of the word (the first written
deepest) and a SET unit `G1` on top; `End3` hands over; generation 2, the written tower, runs on a fresh kind 1 state
made of itself and brings `K` to the head if the word has no `c`, `I` if it has one; `twogen_iff` adds the converses
(by `WordReader.excl`).  `writes_G2_word`: writer letters with the wrappers `S (S S e)` write a `WordReader` word.
`g2_handover_end`: a letter on a visitor `S S D` made of the datum; the code is not called within the 5 pinned steps.

AFTER REVIEW.  All results elaborate with no `sorry`, under propext / Quot.sound only.  Re-derived by hand: the step
counts of `blank_step`, `mark_step`, `M_step`, `seal_end`, `restart_ptr` and `report_end`; `gen` on the word
[mark [blank]] (6 steps); `tc_closed` at k = 1, 2.  Three closed instances (8, 12 and 6 steps) were checked
independently as instances of `gen`, `gen` and `halt_run`.  Words are a nested inductive type (a mark carries a
word).  The next word is `γ` reversed, on one blank, on the whole old word: nothing is discarded.  FIXED: `M`
(8 leaves) and the unit shapes.  INPUT: the word.  Every mark's writer ends in `M`, so from round 2 on the `M` that
restarts the loop is a copy taken from the state.  The result concerns a fixed encoding of words.  The exit needs
`K` (the stop `S K`); pure-S instances (stop-free words, pure-S bottom) never reach it (`no_exit`).  DYNAMICS: the
next letter found is the LAST non-blank letter of the fired mark's word, or the same mark if that word is all
blanks.  The fired mark's nesting height strictly decreases.  Within `ht γ` rounds the run reaches either a mark
whose word ends in a stop (it exits in the next pass) or a mark whose word is all blanks (then `grow_gens` for
ever).  The bound is attained, by hand, by `chain n` (`ht_chain`).  Everything except the last-letter path from the
first mark is carried along and does not affect the outcome (by hand).  So the run decides, by a structural
recursion of depth at most `ht γ`, whether that path ends at a stop.  After it settles, the blank count only
lengthens the search (as in `UpDown`).  New: the closure of search + write + restart in one format for all words,
with exact costs.  `twogen` states two implications (`K` if no `c`, `I` if a `c`); the converses are `twogen_iff`.
`g2_handover_end`: the code is not at the head within the five steps shown.  `seal_end` with
`ForLoop.passenger_law` (`seal_law`: `X := S`, `s := A`, the rest marked as `K`, `e := α`) excludes "the rest on a new
passenger `c α`" only for passengers independent of the rest.  In this format the passenger always contains the
rest, so "a pass writes or continues, never both" is open here.  No claim about universality.
-/

namespace WordLoop
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)

/-! ## The units -/

/-- The blank unit. -/
def ub : Term := S ⬝ S ⬝ (S ⬝ S)

/-- A writer letter: the rest `N` and the wrapper `c` (as `RaceRound.U c N`). -/
def ql (c N : Term) : Term := S ⬝ (S ⬝ N) ⬝ c

/-- The fixed restart: it runs a word on itself under one blank. -/
def M : Term := S ⬝ (S ⬝ S ⬝ S) ⬝ ub

/-- **BLANK** (2 steps, any rest, any passenger): the rest on the same passenger; one entry behind. -/
theorem blank_step (T α : Term) : Hd 2 (ub ⬝ T ⬝ α) (on (T ⬝ α) [S ⬝ S ⬝ T ⬝ α]) := .of_runH rfl

/-- **MARK** (1 step, any constant `A`): `A` on the BARE passenger; the rest stands behind, on the old passenger. -/
theorem mark_step (A T α : Term) : Hd 1 (S ⬝ A ⬝ T ⬝ α) (on (A ⬝ α) [T ⬝ α]) := .of_runH rfl

/-- **WRITE** (2 steps): the datum is wrapped by `c`; the offcut is the entry behind. -/
theorem ql_push (c N D : Term) : Hd 2 (ql c N ⬝ D) (on (N ⬝ (c ⬝ D)) [D ⬝ (c ⬝ D)]) := .of_runH rfl

/-- **RESTART** (3 steps): the word on itself under one blank. -/
theorem M_step (z : Term) : Hd 3 (M ⬝ z) (on (z ⬝ (ub ⬝ z)) [S ⬝ z ⬝ (ub ⬝ z)]) := .of_runH rfl

/-! ## Words -/

/-- Words: blanks, marks (each with the word it writes) and stops. -/
inductive W
  | nil
  | blank (w : W)
  | mark (γ : W) (w : W)
  | stop (w : W)

/-- The static writer of a word: a chain of writer letters that ends in `M`. -/
def prog : W → Term
  | .nil => M
  | .blank g => ql ub (prog g)
  | .mark γ g => ql (S ⬝ prog γ) (prog g)
  | .stop g => ql (S ⬝ K) (prog g)

/-- The tower of a word on the bottom `B`; the first letter on top. -/
def tw (B : Term) : W → Term
  | .nil => B
  | .blank w => ub ⬝ tw B w
  | .mark γ w => S ⬝ prog γ ⬝ tw B w
  | .stop w => S ⬝ K ⬝ tw B w

/-- What `prog g` writes on a datum: the first letter deepest. -/
def push (D : Term) : W → Term
  | .nil => D
  | .blank g => push (ub ⬝ D) g
  | .mark γ g => push (S ⬝ prog γ ⬝ D) g
  | .stop g => push (S ⬝ K ⬝ D) g

/-- Letters of the top level. -/
def len : W → Nat
  | .nil => 0
  | .blank g => len g + 1
  | .mark _ g => len g + 1
  | .stop g => len g + 1

/-- Reverse `g` onto `w`. -/
def rapp : W → W → W
  | .nil, w => w
  | .blank g, w => rapp g (.blank w)
  | .mark γ g, w => rapp g (.mark γ w)
  | .stop g, w => rapp g (.stop w)

/-- Written form = running form: what the writer of `g` writes on a tower is the tower of `g` reversed onto it. -/
theorem push_tw (B : Term) : ∀ (g w : W), push (tw B w) g = tw B (rapp g w)
  | .nil, _ => rfl
  | .blank g, w => push_tw B g (.blank w)
  | .mark γ g, w => push_tw B g (.mark γ w)
  | .stop g, w => push_tw B g (.stop w)

/-- **THE WRITER, all words, any datum**: two steps per letter; then `M` stands in front of the written datum. -/
theorem write : ∀ (g : W) (D : Term) (r : List Term),
    ∃ r', Hd (2 * len g) (on (prog g ⬝ D) r) (on (M ⬝ push D g) r')
  | .nil, _, r => ⟨r, .refl _⟩
  | .blank g, D, r => by
    obtain ⟨r', h⟩ := write g (ub ⬝ D) ([D ⬝ (ub ⬝ D)] ++ r)
    exact ⟨r', ((over (ql_push ub (prog g) D) r).trans h).cast
      (by show 2 + 2 * len g = 2 * (len g + 1); omega)⟩
  | .mark γ g, D, r => by
    obtain ⟨r', h⟩ := write g (S ⬝ prog γ ⬝ D) ([D ⬝ (S ⬝ prog γ ⬝ D)] ++ r)
    exact ⟨r', ((over (ql_push (S ⬝ prog γ) (prog g) D) r).trans h).cast
      (by show 2 + 2 * len g = 2 * (len g + 1); omega)⟩
  | .stop g, D, r => by
    obtain ⟨r', h⟩ := write g (S ⬝ K ⬝ D) ([D ⬝ (S ⬝ K ⬝ D)] ++ r)
    exact ⟨r', ((over (ql_push (S ⬝ K) (prog g) D) r).trans h).cast
      (by show 2 + 2 * len g = 2 * (len g + 1); omega)⟩

/-! ## The search: the first non-blank letter -/

/-- The outcome of the search. -/
inductive Look
  | bottom
  | halts
  | fires (γ : W)

/-- What the first non-blank letter is. -/
def look : W → Look
  | .nil => .bottom
  | .blank w => look w
  | .mark γ _ => .fires γ
  | .stop _ => .halts

/-- The number of blanks in front of it. -/
def depth : W → Nat
  | .blank w => depth w + 1
  | _ => 0

/-- **SEARCH, a mark** (any passenger, anything behind): after `2 * depth s + 1` steps the mark's writer stands in
front of the bare passenger. -/
theorem search_fire (B : Term) : ∀ (s γ : W), look s = .fires γ → ∀ (α : Term) (r : List Term),
    ∃ r', Hd (2 * depth s + 1) (on (tw B s ⬝ α) r) (on (prog γ ⬝ α) r')
  | .nil, _, h, _, _ => Look.noConfusion (h : Look.bottom = _)
  | .blank s, γ, h, α, r => by
    obtain ⟨r', h2⟩ := search_fire B s γ h α ([S ⬝ S ⬝ tw B s ⬝ α] ++ r)
    exact ⟨r', ((over (blank_step (tw B s) α) r).trans h2).cast
      (by show 2 + (2 * depth s + 1) = 2 * (depth s + 1) + 1; omega)⟩
  | .mark γ' s, γ, h, α, r => by
    have e : Look.fires γ' = Look.fires γ := h
    cases e
    exact ⟨[tw B s ⬝ α] ++ r, over (mark_step (prog γ') (tw B s) α) r⟩
  | .stop _, _, h, _, _ => Look.noConfusion (h : Look.halts = _)

/-- **SEARCH, a stop**: the mark `K` at the head. -/
theorem search_stop (B : Term) : ∀ (s : W), look s = .halts → ∀ (α : Term) (r : List Term),
    ∃ l, Hd (2 * depth s + 1) (on (tw B s ⬝ α) r) (on K l)
  | .nil, h, _, _ => Look.noConfusion (h : Look.bottom = _)
  | .blank s, h, α, r => by
    obtain ⟨l, h2⟩ := search_stop B s h α ([S ⬝ S ⬝ tw B s ⬝ α] ++ r)
    exact ⟨l, ((over (blank_step (tw B s) α) r).trans h2).cast
      (by show 2 + (2 * depth s + 1) = 2 * (depth s + 1) + 1; omega)⟩
  | .mark _ _, h, _, _ => Look.noConfusion (h : Look.fires _ = _)
  | .stop s, _, α, r => ⟨α :: (tw B s ⬝ α) :: r, over (mark_step K (tw B s) α) r⟩

/-- **SEARCH, no letter**: the bottom on the passenger. -/
theorem search_bot (B : Term) : ∀ (s : W), look s = .bottom → ∀ (α : Term) (r : List Term),
    ∃ r', Hd (2 * depth s) (on (tw B s ⬝ α) r) (on (B ⬝ α) r')
  | .nil, _, _, r => ⟨r, .refl _⟩
  | .blank s, h, α, r => by
    obtain ⟨r', h2⟩ := search_bot B s h α ([S ⬝ S ⬝ tw B s ⬝ α] ++ r)
    exact ⟨r', ((over (blank_step (tw B s) α) r).trans h2).cast
      (by show 2 + 2 * depth s = 2 * (depth s + 1); omega)⟩
  | .mark _ _, h, _, _ => Look.noConfusion (h : Look.fires _ = _)
  | .stop _, h, _, _ => Look.noConfusion (h : Look.halts = _)

/-! ## One generation -/

/-- The next word: `γ` reversed, a blank, the old word. -/
def nx (γ w : W) : W := rapp γ (.blank w)

/-- **ONE GENERATION, all words**: `M` on the word `w` whose first non-blank letter is a mark with the word `γ`
reaches `M` on the word `nx γ w` after exactly `2 * depth w + 2 * len γ + 4` steps; any bottom, anything behind. -/
theorem gen (B : Term) (w γ : W) (h : look w = .fires γ) (r : List Term) :
    ∃ r', Hd (2 * depth w + 2 * len γ + 4) (on (M ⬝ tw B w) r) (on (M ⬝ tw B (nx γ w)) r') := by
  have h1 := over (M_step (tw B w)) r
  obtain ⟨r₁, h2⟩ := search_fire B w γ h (ub ⬝ tw B w) ([S ⬝ tw B w ⬝ (ub ⬝ tw B w)] ++ r)
  obtain ⟨r₂, h3⟩ := write γ (ub ⬝ tw B w) r₁
  have e : push (ub ⬝ tw B w) γ = tw B (nx γ w) := push_tw B γ (.blank w)
  rw [e] at h3
  exact ⟨r₂, ((h1.trans h2).trans h3).cast (by omega)⟩

/-! ## All generations -/

/-- `Gens k c w w'`: `k` generations lead from `w` to `w'`, at the cost `c`. -/
inductive Gens : Nat → Nat → W → W → Prop
  | refl (w : W) : Gens 0 0 w w
  | step {k c : Nat} {w γ w' : W} : look w = .fires γ → Gens k c (nx γ w) w' →
      Gens (k + 1) (2 * depth w + 2 * len γ + 4 + c) w w'

theorem Gens.cast {k c c' : Nat} {w w₁ w₂ : W} (h : Gens k c w w₁) (e : c = c') (e' : w₁ = w₂) :
    Gens k c' w w₂ := e ▸ e' ▸ h

/-- **THE LOOP, all generations**: `M ⬝ word` reaches `M ⬝ (the word after k generations)` after exactly `c`
steps. -/
theorem gens (B : Term) {k c : Nat} {w w' : W} (h : Gens k c w w') : ∀ r : List Term,
    ∃ r', Hd c (on (M ⬝ tw B w) r) (on (M ⬝ tw B w') r') := by
  induction h with
  | refl w => exact fun r => ⟨r, .refl _⟩
  | step hl _ ih =>
    intro r
    obtain ⟨r₁, h1⟩ := gen B _ _ hl r
    obtain ⟨r', h2⟩ := ih r₁
    exact ⟨r', h1.trans h2⟩

/-- **EXIT**: if after `k` generations the first non-blank letter is a stop, `K` comes to the head. -/
theorem halt_run (B : Term) {k c : Nat} {w w' : W} (h : Gens k c w w') (hl : look w' = .halts) (r : List Term) :
    ∃ l, Hd (c + (2 * depth w' + 4)) (on (M ⬝ tw B w) r) (on K l) := by
  obtain ⟨r₁, h1⟩ := gens B h r
  have h2 := over (M_step (tw B w')) r₁
  obtain ⟨l, h3⟩ := search_stop B w' hl (ub ⬝ tw B w') ([S ⬝ tw B w' ⬝ (ub ⬝ tw B w')] ++ r₁)
  exact ⟨l, (h1.trans (h2.trans h3)).cast (by omega)⟩

/-- A word of blanks only: the bottom gets the word under one blank. -/
theorem bottom_run (B : Term) {k c : Nat} {w w' : W} (h : Gens k c w w') (hl : look w' = .bottom) (r : List Term) :
    ∃ r', Hd (c + (2 * depth w' + 3)) (on (M ⬝ tw B w) r) (on (B ⬝ (ub ⬝ tw B w')) r') := by
  obtain ⟨r₁, h1⟩ := gens B h r
  have h2 := over (M_step (tw B w')) r₁
  obtain ⟨r', h3⟩ := search_bot B w' hl (ub ⬝ tw B w') ([S ⬝ tw B w' ⬝ (ub ⬝ tw B w')] ++ r₁)
  exact ⟨r', (h1.trans (h2.trans h3)).cast (by omega)⟩

theorem look_rapp : ∀ (g w : W), look w ≠ .bottom → look (rapp g w) ≠ .bottom
  | .nil, _, h => h
  | .blank g, w, h => look_rapp g (.blank w) h
  | .mark γ g, w, _ => look_rapp g (.mark γ w) (fun e => Look.noConfusion (e : Look.fires γ = _))
  | .stop g, w, _ => look_rapp g (.stop w) (fun e => Look.noConfusion (e : Look.halts = _))

/-- The search is non-destructive: once a letter is there, no later word is blank. -/
theorem never_bottom {k c : Nat} {w w' : W} (h : Gens k c w w') : look w ≠ .bottom → look w' ≠ .bottom := by
  induction h with
  | refl _ => exact id
  | step hl _ ih => exact fun hw => ih (look_rapp _ (.blank _) hw)

/-! ## An endless instance: a mark that writes `m` blanks -/

/-- `n` blanks on `w`. -/
def bl : Nat → W → W
  | 0, w => w
  | n + 1, w => .blank (bl n w)

theorem bl_blank : ∀ (n : Nat) (w : W), bl n (.blank w) = .blank (bl n w)
  | 0, _ => rfl
  | n + 1, w => congrArg W.blank (bl_blank n w)

theorem bl_add : ∀ (a b : Nat) (w : W), bl a (bl b w) = bl (a + b) w
  | 0, b, w => by rw [Nat.zero_add]; rfl
  | a + 1, b, w => by
    rw [Nat.succ_add]
    exact congrArg W.blank (bl_add a b w)

theorem look_bl : ∀ (n : Nat) (w : W), look (bl n w) = look w
  | 0, _ => rfl
  | n + 1, w => look_bl n w

theorem len_bl : ∀ n : Nat, len (bl n .nil) = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (len_bl n)

theorem rapp_bl : ∀ (n : Nat) (w : W), rapp (bl n .nil) w = bl n w
  | 0, _ => rfl
  | n + 1, w => by
    show rapp (bl n .nil) (.blank w) = .blank (bl n w)
    rw [rapp_bl n (.blank w), bl_blank]

theorem nx_bl (m : Nat) (w : W) : nx (bl m .nil) w = bl (m + 1) w := by
  show rapp (bl m .nil) (.blank w) = .blank (bl m w)
  rw [rapp_bl, bl_blank]

/-- The exact cost of `k` rounds, the mark standing under `d` blanks at the start. -/
def tc (m : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | d, k + 1 => 2 * d + 2 * m + 4 + tc m (d + (m + 1)) k

/-- **AN ENDLESS LOOP WITH A GROWING SEARCH**: the first non-blank letter of `w` a mark that writes `m` blanks,
under `d` blanks: after `k` generations the word is `w` under `k (m + 1)` more blanks, at the cost `tc m d k`. -/
theorem grow_gens (m : Nat) : ∀ (k d : Nat) (w : W), look w = .fires (bl m .nil) → depth w = d →
    Gens k (tc m d k) w (bl (k * (m + 1)) w)
  | 0, _, w, _, _ => (Gens.refl w).cast rfl (by rw [Nat.zero_mul]; rfl)
  | k + 1, d, w, hl, hd => by
    have hl' : look (bl (m + 1) w) = .fires (bl m .nil) := by rw [look_bl]; exact hl
    have hd' : depth (bl (m + 1) w) = d + (m + 1) := by
      rw [← hd]
      clear hl hl' hd
      induction m + 1 with
      | zero => rfl
      | succ n ih => show depth (bl n w) + 1 = depth w + (n + 1); omega
    have ih := grow_gens m k (d + (m + 1)) (bl (m + 1) w) hl' hd'
    rw [← nx_bl] at ih
    refine (Gens.step hl ih).cast ?_ ?_
    · show 2 * depth w + 2 * len (bl m .nil) + 4 + tc m (d + (m + 1)) k = 2 * d + 2 * m + 4 + tc m (d + (m + 1)) k
      rw [len_bl, hd]
    · rw [nx_bl, bl_add, Nat.succ_mul]

/-- The closed form: `tc m d k = k (2 d + 2 m + 4) + (m + 1) k (k - 1)`, stated without subtraction. -/
theorem tc_closed (m : Nat) : ∀ (k d : Nat), tc m d k + (m + 1) * k = k * (2 * d + 2 * m + 4) + (m + 1) * (k * k)
  | 0, _ => by show 0 + (m + 1) * 0 = 0 * _ + (m + 1) * (0 * 0); simp only [Nat.mul_zero, Nat.zero_mul]
  | k + 1, d => by
    have ih := tc_closed m k (d + (m + 1))
    show 2 * d + 2 * m + 4 + tc m (d + (m + 1)) k + (m + 1) * (k + 1) = _
    have e1 : (m + 1) * (k + 1) = (m + 1) * k + (m + 1) := Nat.mul_succ _ _
    have e2 : (k + 1) * (2 * d + 2 * m + 4) = k * (2 * d + 2 * m + 4) + (2 * d + 2 * m + 4) := Nat.succ_mul _ _
    have e3 : k * (2 * (d + (m + 1)) + 2 * m + 4) = k * (2 * d + 2 * m + 4) + 2 * ((m + 1) * k) := by
      rw [show 2 * (d + (m + 1)) + 2 * m + 4 = (2 * d + 2 * m + 4) + 2 * (m + 1) by omega, Nat.mul_add,
        Nat.mul_comm k (2 * (m + 1)), Nat.mul_assoc]
    have e4 : (m + 1) * ((k + 1) * (k + 1)) = (m + 1) * (k * k) + 2 * ((m + 1) * k) + (m + 1) := by
      rw [show (k + 1) * (k + 1) = k * k + (k + k) + 1 by
        rw [Nat.succ_mul, Nat.mul_succ]; omega]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    rw [e3] at ih
    rw [e1, e2, e4]
    omega

/-! ## Purity and size of the fixed parts -/

theorem ub_pure : PureS ub := .app (.app .S .S) (.app .S .S)
theorem M_pure : PureS M := .app (.app .S (.app (.app .S .S) .S)) ub_pure
theorem M_size : TransferLoop.sz M = 8 := rfl

/-- No stop letter, at any level. -/
def NoStop : W → Prop
  | .nil => True
  | .blank w => NoStop w
  | .mark γ w => NoStop γ ∧ NoStop w
  | .stop _ => False

theorem prog_pure : ∀ g : W, NoStop g → PureS (prog g)
  | .nil, _ => M_pure
  | .blank g, h => .app (.app .S (.app .S (prog_pure g h))) ub_pure
  | .mark γ g, h => .app (.app .S (.app .S (prog_pure g h.2))) (.app .S (prog_pure γ h.1))
  | .stop _, h => h.elim

theorem tw_pure {B : Term} (hB : PureS B) : ∀ w : W, NoStop w → PureS (tw B w)
  | .nil, _ => hB
  | .blank w, h => .app ub_pure (tw_pure hB w h)
  | .mark γ w, h => .app (.app .S (prog_pure γ h.1)) (tw_pure hB w h.2)
  | .stop _, h => h.elim

theorem pure_on_head : ∀ (l : List Term) (h : Term), PureS (on h l) → PureS h
  | [], _, p => p
  | x :: l, h, p => (PureS.app_inv (pure_on_head l (h ⬝ x) p)).1

theorem pure_hd {n : Nat} {t u : Term} (h : Hd n t u) : PureS t → PureS u := by
  induction h with
  | refl _ => exact id
  | step hs _ _ ih => exact fun ht => ih (EntryCalc.pure_step hs ht)

/-- A pure-S term never brings `K` to the head. -/
theorem pure_no_exit {t : Term} (ht : PureS t) {n : Nat} {l : List Term} : ¬ Hd n t (on K l) := fun h => by
  have := pure_on_head l K (pure_hd h ht)
  cases this

/-- **NO EXIT WITHOUT A STOP**: `M` on a stop-free word over a pure-S bottom never brings `K` to the head. -/
theorem no_exit {B : Term} (hB : PureS B) (w : W) (hw : NoStop w) {n : Nat} {l : List Term} :
    ¬ Hd n (M ⬝ tw B w) (on K l) :=
  pure_no_exit (.app M_pure (tw_pure hB w hw))

/-! ## The dynamics -/

/-- Select: a letter if there is one, else the fallback. -/
def sel : Look → Look → Look
  | .bottom, y => y
  | x, _ => x

/-- The LAST non-blank top-level letter of `g`. -/
def lst (g : W) : Look := look (rapp g .nil)

theorem sel_bot : ∀ x, sel x .bottom = x
  | .bottom => rfl
  | .halts => rfl
  | .fires _ => rfl

theorem look_rapp_eq : ∀ (g w : W), look (rapp g w) = sel (lst g) (look w)
  | .nil, w => rfl
  | .blank g, w => by
    show look (rapp g (.blank w)) = sel (look (rapp g (.blank .nil))) (look w)
    rw [look_rapp_eq g (.blank w), look_rapp_eq g (.blank .nil)]
    show sel (lst g) (look w) = sel (sel (lst g) .bottom) (look w)
    rw [sel_bot]
  | .mark γ g, w => by
    show look (rapp g (.mark γ w)) = sel (look (rapp g (.mark γ .nil))) (look w)
    rw [look_rapp_eq g (.mark γ w), look_rapp_eq g (.mark γ .nil)]
    cases lst g <;> rfl
  | .stop g, w => by
    show look (rapp g (.stop w)) = sel (look (rapp g (.stop .nil))) (look w)
    rw [look_rapp_eq g (.stop w), look_rapp_eq g (.stop .nil)]
    cases lst g <;> rfl

/-- **The next round's letter**: the last non-blank letter of `γ`, or (if `γ` is all blanks) the same as now. -/
theorem look_nx (γ w : W) : look (nx γ w) = sel (lst γ) (look w) := look_rapp_eq γ (.blank w)

/-- Mark-nesting height. -/
def ht : W → Nat
  | .nil => 0
  | .blank w => ht w
  | .stop w => ht w
  | .mark γ w => max (ht γ + 1) (ht w)

/-- The mark found next has a smaller nesting height than the word of the mark that fired. -/
theorem lst_lt : ∀ (g γ' : W), lst g = .fires γ' → ht γ' < ht g
  | .nil, _, h => Look.noConfusion (h : Look.bottom = _)
  | .blank g, γ', h => by
    have e : lst (.blank g) = lst g := by
      show look (rapp g (.blank .nil)) = _
      rw [look_rapp_eq]; exact sel_bot _
    rw [e] at h; exact lst_lt g γ' h
  | .mark γ g, γ', h => by
    have e : lst (.mark γ g) = sel (lst g) (.fires γ) := by
      show look (rapp g (.mark γ .nil)) = _
      rw [look_rapp_eq]; rfl
    rw [e] at h
    show ht γ' < max (ht γ + 1) (ht g)
    cases hl : lst g with
    | bottom =>
      rw [hl] at h
      cases (show Look.fires γ = Look.fires γ' from h)
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    | halts => rw [hl] at h; exact Look.noConfusion (h : Look.halts = _)
    | fires x =>
      rw [hl] at h
      cases (show Look.fires x = Look.fires γ' from h)
      exact Nat.lt_of_lt_of_le (lst_lt g _ hl) (Nat.le_max_right _ _)
  | .stop g, γ', h => by
    have e : lst (.stop g) = sel (lst g) .halts := by
      show look (rapp g (.stop .nil)) = _
      rw [look_rapp_eq]; rfl
    rw [e] at h
    cases hl : lst g with
    | bottom => rw [hl] at h; exact Look.noConfusion (h : Look.halts = _)
    | halts => rw [hl] at h; exact Look.noConfusion (h : Look.halts = _)
    | fires x =>
      rw [hl] at h
      cases (show Look.fires x = Look.fires γ' from h)
      exact lst_lt g _ hl

/-- A word with no non-blank letter is all blanks. -/
theorem lst_bottom_blanks : ∀ g : W, lst g = .bottom → ∃ m, g = bl m .nil
  | .nil, _ => ⟨0, rfl⟩
  | .blank g, h => by
    have e : lst (.blank g) = lst g := by
      show look (rapp g (.blank .nil)) = _
      rw [look_rapp_eq]; exact sel_bot _
    rw [e] at h
    obtain ⟨m, rfl⟩ := lst_bottom_blanks g h
    exact ⟨m + 1, rfl⟩
  | .mark γ g, h => by
    have e : lst (.mark γ g) = sel (lst g) (.fires γ) := by
      show look (rapp g (.mark γ .nil)) = _
      rw [look_rapp_eq]; rfl
    rw [e] at h
    cases hl : lst g <;> rw [hl] at h <;> exact Look.noConfusion h
  | .stop g, h => by
    have e : lst (.stop g) = sel (lst g) .halts := by
      show look (rapp g (.stop .nil)) = _
      rw [look_rapp_eq]; rfl
    rw [e] at h
    cases hl : lst g <;> rw [hl] at h <;> exact Look.noConfusion h

/-- **THE DYNAMICS SETTLE**: from any word whose first non-blank letter is a mark `γ`, within at most `ht γ`
generations (at some cost `c`) the run reaches a word whose first non-blank letter is a mark `γ''` whose word either
ENDS (last non-blank letter) in a stop, and then the next round meets the stop (`next_halts`), or is all blanks, and
then the same mark fires in every later round (`next_same`, `grow_gens`). -/
theorem settles : ∀ (n : Nat) (γ w : W), ht γ ≤ n → look w = .fires γ →
    ∃ k c w' γ'', k ≤ ht γ ∧ Gens k c w w' ∧ look w' = .fires γ'' ∧
      (lst γ'' = .halts ∨ ∃ m, γ'' = bl m .nil)
  | n, γ, w, hn, hl => by
    cases hγ : lst γ with
    | bottom =>
      obtain ⟨m, hm⟩ := lst_bottom_blanks γ hγ
      exact ⟨0, 0, w, γ, Nat.zero_le _, .refl w, hl, .inr ⟨m, hm⟩⟩
    | halts => exact ⟨0, 0, w, γ, Nat.zero_le _, .refl w, hl, .inl hγ⟩
    | fires γ' =>
      have hlt := lst_lt γ γ' hγ
      cases n with
      | zero => exact absurd hn (by omega)
      | succ n =>
        have hl' : look (nx γ w) = .fires γ' := by rw [look_nx, hγ]; rfl
        obtain ⟨k, c, w', γ'', hk, hg, hl'', hout⟩ := settles n γ' (nx γ w) (by omega) hl'
        exact ⟨k + 1, _, w', γ'', by omega, .step hl hg, hl'', hout⟩

/-- A mark whose word ends in a stop: the next round meets the stop. -/
theorem next_halts (γ w : W) (h : lst γ = .halts) : look (nx γ w) = .halts := by rw [look_nx, h]; rfl

/-- The fixed point: a mark whose word is all blanks is found again after its round. -/
theorem next_same (m : Nat) (w : W) : look (nx (bl m .nil) w) = look w := by
  rw [look_nx]
  have : lst (bl m .nil) = .bottom := by
    induction m with
    | zero => rfl
    | succ m ih =>
      show look (rapp (bl m .nil) (.blank .nil)) = _
      rw [look_rapp_eq]; show sel (lst (bl m .nil)) .bottom = _; rw [sel_bot]; exact ih
  rw [this]; rfl

/-- A chain of `n` nested marks, each the last letter of the one above, ending in a stop:
`chain 0 = [stop]`, `chain (n+1) = [mark (chain n)]`. -/
def chain : Nat → W
  | 0 => .stop .nil
  | n + 1 => .mark (chain n) .nil

/-- The height of `chain n` is `n`. -/
theorem ht_chain : ∀ n, ht (chain n) = n
  | 0 => rfl
  | n + 1 => by show max (ht (chain n) + 1) 0 = n + 1; rw [ht_chain n]; rfl

/-- The mark found next is the LAST non-blank letter of `γ`, not the first: `γ = [mark a, blank, mark b]` fires
`b` next, not `a`. -/
theorem last_not_first (a b w : W) :
    look (nx (.mark a (.blank (.mark b .nil))) w) = .fires b := rfl

/-! ## End terms -/

/-- A mark whose constant is a writer letter writes on the passenger, and the rest stands THIRD, on the OLD
passenger: within these 3 steps `T (c α)` is not formed. -/
theorem seal_end (c N T α : Term) :
    Hd 3 (S ⬝ ql c N ⬝ T ⬝ α) (on (N ⬝ (c ⬝ α)) [α ⬝ (c ⬝ α), T ⬝ α]) := .of_runH rfl

/-- The mark `S (S S x)` runs the passenger on the rest applied to the passenger. -/
theorem restart_ptr (x T α : Term) :
    Hd 3 (S ⬝ (S ⬝ S ⬝ x) ⬝ T ⬝ α) (on (α ⬝ (T ⬝ α)) [x ⬝ α ⬝ (T ⬝ α)]) := .of_runH rfl

/-- The mark `S (S (S (S S x) y))`: the rest goes on on the same passenger, and the entry directly behind is `y`
applied to `T α`. -/
theorem report_end (x y T α : Term) :
    Hd 5 (S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ x) ⬝ y)) ⬝ T ⬝ α)
      (on (T ⬝ α) [y ⬝ (T ⬝ α), x ⬝ (T ⬝ α) ⬝ (y ⬝ (T ⬝ α)), α ⬝ (T ⬝ α)]) := .of_runH rfl

/-- The unit `S (S S)` with two entries `α`, `Y`: the rest on both, and behind them the entry `α (T α) Y`. -/
theorem keep2_end (T α Y : Term) :
    Hd 3 (S ⬝ (S ⬝ S) ⬝ T ⬝ α ⬝ Y) (on (T ⬝ α ⬝ Y) [α ⬝ (T ⬝ α) ⬝ Y]) := .of_runH rfl

/-- `OpenLetter.ret` writes `J b (S z)`: a letter over a HALF LAYER.  Passed by a letter visitor `V = J e D`, the
old word `z` is run on `D (S z V)`, not on `V`. -/
theorem half_layer_end (b z e D : Term) :
    Hd 7 (S ⬝ (S ⬝ S ⬝ b) ⬝ (S ⬝ z) ⬝ (S ⬝ (S ⬝ S ⬝ e) ⬝ D))
      (on (z ⬝ (D ⬝ (S ⬝ z ⬝ (S ⬝ (S ⬝ S ⬝ e) ⬝ D))))
        [S ⬝ (S ⬝ S ⬝ e) ⬝ D ⬝ (D ⬝ (S ⬝ z ⬝ (S ⬝ (S ⬝ S ⬝ e) ⬝ D))),
         e ⬝ (S ⬝ z ⬝ (S ⬝ (S ⬝ S ⬝ e) ⬝ D)) ⬝ (D ⬝ (S ⬝ z ⬝ (S ⬝ (S ⬝ S ⬝ e) ⬝ D))),
         b ⬝ (S ⬝ (S ⬝ S ⬝ e) ⬝ D) ⬝ (S ⬝ z ⬝ (S ⬝ (S ⬝ S ⬝ e) ⬝ D))]) := .of_runH rfl

/-- **The seal against the passenger law** (`ForLoop.passenger_law` with `X := S`, `s := A`, the rest marked as
`K`, `e := α`): for a `K`-free mark `S A` and a `K`-free passenger `α`, a run from `S A K α` that brings the marked
rest to the head gives it a new passenger that contains the mark or is `α`-headed.  CAVEAT: this covers rests
independent of the passenger (the rest is replaced by `K` while `α` stays `K`-free).  In this format the passenger
contains the rest (`M_step` makes it `ub z`, with the rest inside `z`), so this does not cover this loop's own
configurations. -/
theorem seal_law {A α e' : Term} {k : Nat} {l : List Term} (hA : FreeRound.hasK (S ⬝ A) = false)
    (hα : FreeRound.hasK α = false) (h : Hd k (S ⬝ A ⬝ K ⬝ α) (on (K ⬝ e') l)) :
    FreeRound.hasK e' = true ∨ PassiveNoGo.Pre α e' :=
  ForLoop.passenger_law hA hα h

/-! ## Pre-fired units and a two-generation machine -/

open WordReader (v Sym code Bot one hasC St fin fin_spec exit0 exit1)

/-- The pre-fired unit: `WordReader`'s code on the visitor. -/
def gu (x : Sym) : Term := code x ⬝ v

/-- A tower of wrappers. -/
def twT (B : Term) : List Term → Term
  | [] => B
  | c :: cs => c ⬝ twT B cs

/-- The tower of a word of `WordReader` symbols. -/
def gw (B : Term) (ss : List Sym) : Term := twT B (ss.map gu)

theorem gb_step (T α : Term) : Hd 2 (gu .b ⬝ T ⬝ α) (on (T ⬝ α) [S ⬝ S ⬝ T ⬝ α]) := .of_runH rfl

theorem gc_step (T α : Term) : ∃ j, Hd 3 (gu .c ⬝ T ⬝ α) (on (T ⬝ (S ⬝ S ⬝ T)) [j, α]) := ⟨_, .of_runH rfl⟩

theorem ga0_step (T τ : Term) : ∃ j₁ j₂ j₃,
    Hd 7 (gu .a ⬝ T ⬝ (S ⬝ S ⬝ τ)) (on (T ⬝ (S ⬝ S ⬝ T)) [j₁, j₂, j₃]) := ⟨_, _, _, .of_runH rfl⟩

theorem ga1_step (T e₀ : Term) : ∃ j₁ j₂ j₃,
    Hd 8 (gu .a ⬝ T ⬝ one e₀) (on (T ⬝ one e₀) [j₁, j₂, j₃]) := ⟨_, _, _, .of_runH rfl⟩

/-- Exact steps of the visitorless reading. -/
def gcost : Bool → List Sym → Nat
  | _, [] => 0
  | q, .b :: s => 2 + gcost q s
  | _, .c :: s => 3 + gcost false s
  | true, .a :: s => 8 + gcost true s
  | false, .a :: s => 7 + gcost false s

/-- **`WordReader`'s reading as a tower of pre-fired units, all words, any bottom**: the state is directly behind
the word; no visitor. -/
theorem grun (B e₀ : Term) : ∀ (ss : List Sym) (q : Bool) (α : Term), St e₀ q α → ∀ r : List Term, ∃ α' r',
    St e₀ (fin q ss) α' ∧ Hd (gcost q ss) (on (gw B ss ⬝ α) r) (on (B ⬝ α') r')
  | [], _, α, h, r => ⟨α, r, h, .refl _⟩
  | .b :: s, q, α, h, r => by
    obtain ⟨α', r', hk, h2⟩ := grun B e₀ s q α h ([S ⬝ S ⬝ gw B s ⬝ α] ++ r)
    exact ⟨α', r', hk, (over (gb_step (gw B s) α) r).trans h2⟩
  | .c :: s, _, α, _, r => by
    obtain ⟨j, h1⟩ := gc_step (gw B s) α
    obtain ⟨α', r', hk, h2⟩ := grun B e₀ s false _ ⟨_, rfl⟩ ([j, α] ++ r)
    exact ⟨α', r', hk, (over h1 r).trans h2⟩
  | .a :: s, true, α, h, r => by
    cases (show α = one e₀ from h)
    obtain ⟨j₁, j₂, j₃, h1⟩ := ga1_step (gw B s) e₀
    obtain ⟨α', r', hk, h2⟩ := grun B e₀ s true _ rfl ([j₁, j₂, j₃] ++ r)
    exact ⟨α', r', hk, (over h1 r).trans h2⟩
  | .a :: s, false, α, h, r => by
    obtain ⟨τ, rfl⟩ := h
    obtain ⟨j₁, j₂, j₃, h1⟩ := ga0_step (gw B s) τ
    obtain ⟨α', r', hk, h2⟩ := grun B e₀ s false _ ⟨_, rfl⟩ ([j₁, j₂, j₃] ++ r)
    exact ⟨α', r', hk, (over h1 r).trans h2⟩

/-- A chain of writer letters over any wrappers, with the end `B`. -/
def progT (B : Term) : List Term → Term
  | [] => B
  | c :: cs => ql c (progT B cs)

/-- What `progT B cs` writes on a datum. -/
def pushT (D : Term) : List Term → Term
  | [] => D
  | c :: cs => pushT (c ⬝ D) cs

theorem writeT (B : Term) : ∀ (cs : List Term) (D : Term) (r : List Term),
    ∃ r', Hd (2 * cs.length) (on (progT B cs ⬝ D) r) (on (B ⬝ pushT D cs) r')
  | [], _, r => ⟨r, .refl _⟩
  | c :: cs, D, r => by
    obtain ⟨r', h⟩ := writeT B cs (c ⬝ D) ([D ⬝ (c ⬝ D)] ++ r)
    exact ⟨r', ((over (ql_push c (progT B cs) D) r).trans h).cast
      (by show 2 + 2 * cs.length = 2 * (cs.length + 1); omega)⟩

theorem twT_snoc (D c : Term) : ∀ cs : List Term, twT D (cs ++ [c]) = twT (c ⬝ D) cs
  | [] => rfl
  | x :: cs => congrArg (x ⬝ ·) (twT_snoc D c cs)

theorem pushT_tw : ∀ (cs : List Term) (D : Term), pushT D cs = twT D cs.reverse
  | [], _ => rfl
  | c :: cs, D => by
    show pushT (c ⬝ D) cs = _
    rw [pushT_tw cs, List.reverse_cons, twT_snoc]

/-- The SET unit: a fresh kind 1 state made of the rest. -/
def G1 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S)) ⬝ (S ⬝ S)

theorem set_step (F : Term) : ∃ j₁ j₂ j₃ j₄,
    Hd 11 (G1 ⬝ F) (on (F ⬝ one F) [j₁, j₂, j₃, j₄]) := ⟨_, _, _, _, .of_runH rfl⟩

/-- The end of generation 1: it brings the written datum to the head (3 steps, nothing needed behind). -/
def End3 : Term := S ⬝ (S ⬝ S ⬝ S) ⬝ S

theorem end3_step (D : Term) : Hd 3 (End3 ⬝ D) (on D [S ⬝ D, S ⬝ D ⬝ (S ⬝ D)]) := .of_runH rfl

/-- The program of generation 1 for the word `ss`: the symbols in reverse (the first written is the deepest), then
the SET unit. -/
def g1prog (ss : List Sym) : Term := progT End3 (ss.reverse.map gu ++ [G1])

theorem g1_writes (ss : List Sym) : pushT (Bot ⬝ v) (ss.reverse.map gu ++ [G1]) = G1 ⬝ gw (Bot ⬝ v) ss := by
  rw [pushT_tw, List.reverse_append]
  show G1 ⬝ twT (Bot ⬝ v) (ss.reverse.map gu).reverse = _
  rw [← List.map_reverse, List.reverse_reverse]
  rfl

theorem g1_len (ss : List Sym) : (ss.reverse.map gu ++ [G1]).length = ss.length + 1 := by
  rw [List.length_append, List.length_map, List.length_reverse]
  rfl

/-- **THE TWO-GENERATION MACHINE, all words** (two implications; the converses are `twogen_iff`).  Generation 1
(the static chain `g1prog ss`) writes the tower of `ss` and a SET unit on the bottom `Bot ⬝ v`; `End3` hands over;
generation 2 (the written tower) makes its own kind 1 state and reads itself: no `c`: the mark `K` at the head; a
`c`: the mark `I`; exact steps. -/
theorem twogen (ss : List Sym) (r : List Term) :
    (hasC ss = false → ∃ l,
      Hd (2 * (ss.length + 1) + 3 + 11 + gcost true ss + 7) (on (g1prog ss ⬝ (Bot ⬝ v)) r) (on K l)) ∧
    (hasC ss = true → ∃ l,
      Hd (2 * (ss.length + 1) + 3 + 11 + gcost true ss + 6) (on (g1prog ss ⬝ (Bot ⬝ v)) r) (on I l)) := by
  obtain ⟨r₁, h1⟩ := writeT End3 (ss.reverse.map gu ++ [G1]) (Bot ⬝ v) r
  rw [g1_writes, g1_len] at h1
  have h2 := over (end3_step (G1 ⬝ gw (Bot ⬝ v) ss)) r₁
  obtain ⟨j₁, j₂, j₃, j₄, h3⟩ := set_step (gw (Bot ⬝ v) ss)
  have h3' := over h3 ([S ⬝ (G1 ⬝ gw (Bot ⬝ v) ss),
    S ⬝ (G1 ⬝ gw (Bot ⬝ v) ss) ⬝ (S ⬝ (G1 ⬝ gw (Bot ⬝ v) ss))] ++ r₁)
  obtain ⟨α', r', hk, h4⟩ := grun (Bot ⬝ v) (gw (Bot ⬝ v) ss) ss true _ rfl
    ([j₁, j₂, j₃, j₄] ++ ([S ⬝ (G1 ⬝ gw (Bot ⬝ v) ss),
      S ⬝ (G1 ⬝ gw (Bot ⬝ v) ss) ⬝ (S ⬝ (G1 ⬝ gw (Bot ⬝ v) ss))] ++ r₁))
  have h14 := ((h1.trans h2).trans h3').trans h4
  rw [fin_spec] at hk
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [hc] at hk
    cases (show α' = one _ from hk)
    obtain ⟨l, h5⟩ := exit1 (gw (Bot ⬝ v) ss)
    exact ⟨l ++ r', h14.trans (over h5 r')⟩
  · rw [hc] at hk
    obtain ⟨τ, rfl⟩ := (show ∃ τ, α' = S ⬝ S ⬝ τ from hk)
    obtain ⟨l, h5⟩ := exit0 τ
    exact ⟨l ++ r', h14.trans (over h5 r')⟩

/-- **The two-generation machine as an iff** (both directions, either outcome), for every word and every tail
(head runs are determined: `WordReader.excl`). -/
theorem twogen_iff (ss : List Sym) (r : List Term) :
    (hasC ss = false ↔ ∃ l,
      Hd (2 * (ss.length + 1) + 3 + 11 + gcost true ss + 7) (on (g1prog ss ⬝ (Bot ⬝ v)) r) (on K l)) ∧
    (hasC ss = true ↔ ∃ l,
      Hd (2 * (ss.length + 1) + 3 + 11 + gcost true ss + 6) (on (g1prog ss ⬝ (Bot ⬝ v)) r) (on I l)) := by
  obtain ⟨hK, hI⟩ := twogen ss r
  refine ⟨⟨hK, fun ⟨l, h⟩ => ?_⟩, ⟨hI, fun ⟨l, h⟩ => ?_⟩⟩
  · cases hc : hasC ss
    · rfl
    · obtain ⟨l', h'⟩ := hI hc; exact (WordReader.excl h h').elim
  · cases hc : hasC ss
    · obtain ⟨l', h'⟩ := hK hc; exact (WordReader.excl h' h).elim
    · rfl

/-- Writer letters with the wrappers `S (S S e)` write a tower of `WordReader` letters. -/
theorem twT_wd (D : Term) : ∀ ss : List Sym,
    twT D (ss.map fun x => S ⬝ (S ⬝ S ⬝ code x)) = WordReader.wd D ss
  | [] => rfl
  | x :: s => congrArg (S ⬝ (S ⬝ S ⬝ code x) ⬝ ·) (twT_wd D s)

/-- A chain of writer letters writes a `WordReader` word (written form = the form `WordReader.fire` reads). -/
theorem writes_G2_word (B D : Term) (ss : List Sym) (r : List Term) : ∃ r',
    Hd (2 * ss.length) (on (progT B (ss.reverse.map fun x => S ⬝ (S ⬝ S ⬝ code x)) ⬝ D) r)
      (on (B ⬝ WordReader.wd D ss) r') := by
  obtain ⟨r', h⟩ := writeT B (ss.reverse.map fun x => S ⬝ (S ⬝ S ⬝ code x)) D r
  rw [pushT_tw, ← List.map_reverse, List.reverse_reverse, twT_wd, List.length_map, List.length_reverse] at h
  exact ⟨r', h⟩

/-- A `WordReader` letter on a visitor made of the datum (`S S D`): within the 5 pinned steps the code `e` is not
called (it is not at the head); the rest is applied to the visitor and to the code's closure, and the state is
third. -/
theorem g2_handover_end (e N D α : Term) : ∃ j,
    Hd 5 (S ⬝ (S ⬝ S ⬝ e) ⬝ N ⬝ (S ⬝ S ⬝ D) ⬝ α)
      (on (N ⬝ (S ⬝ S ⬝ D) ⬝ (e ⬝ (S ⬝ S ⬝ D) ⬝ (N ⬝ (S ⬝ S ⬝ D)))) [j, α]) := ⟨_, .of_runH rfl⟩

/-- A `WordReader` letter with the code `S`: the visitor is handed the state; the rest is sealed with the old
state. -/
theorem g2_code_S (N α : Term) : ∃ j,
    Hd 6 (WordReader.jl S N ⬝ v ⬝ α) (on (v ⬝ α) [N ⬝ v ⬝ α, j]) := ⟨_, .of_runH rfl⟩

end WordLoop
