import Ski.TakeUnits
open Term HnfS

/-!
# The paused counter: a unit that hands its rest to the visitor (UNIV-P4-FEEDBACK §179, §180, §181, §183, §192, §208)

Notes: `notes/UNIV-P4-FEEDBACK.md` §179, §180, §181, §183; `notes/checks/univ/fb232_unbaked.py` (own check: towers `b`, `m ≤ 6`; walk `b ≤ 6`, `m ≤ b + 1`), `fb233_anyorder.py` (all programs of length up to 7), `fb234_baked.py` (`b ≤ 6`), `fb235_bottom.py` (9 calls), `fb239_carried.py` (`k ≤ 8`).

The unit is `un P = T3 (S P)`, 5 leaves on any `P`; `tw e b` is `b` units on `e`.  Everything below holds for ALL terms in the places of the letters, with the exact number of head steps unless said otherwise.
A theorem holds under any further arguments, which stay at the end of the stack, exactly when its statement has `∀ r` or a list `r`.  These are `fire`, `resume`, `cancel`, `walk`, `walk_pure`, `at_call`, `at_call_pure`, `fire_zero`, `fire_succ`, `add_rule`, `any_order`, `en_state`, `cv_resumes`, `baked`, `baked_pure`, `baked_at`, `wv_rule`, `wrap_rule`, `ct_fire`, `round`, `loop`, `loop_pure`, `uz_rule`, `uz_calls_gen`, `uz_calls`, `zc_rule`, `tz_handle`, `countdown`, `countdown_at`, `countdown_pure`, `countdown_at_pure` (and the inner `Sy.walk`, `Sy.at_call`).  Every other theorem is stated for the start term alone: the bounds and images (`cancel_first`, `walk_all`, `walk_all_lt`, `baked_all`, `any_order_first`, `cancel_image`, `any_order_image` and their `_pure` forms), `take_zero`, `take_succ`, and the single rules and inner inductions (`cancel_in`, `cancel_step`, `cancel_out`, `walk_first`, `walk_next`, `sg_rule`, `cancel_run`, `en_state_run`, `cv_run`, `fire_zero_run`, `fire_succ_run`, `any_order_run`, `Sy.start`, `Sy.step`, `Sy.run`, `Sy.unit`, `Sy.baked`, `Sy.baked_at`, `ct_fire_run`, `round_rule`, `round_run`, `round_parts`, `Sy.loop`, `ssw_applies`, `cd_first`, `cd_step`, `cd_last`, `Sy.cd_at`, `Sy.cd`), and `loop_endless`, `loop_never`, `loop_at`, `loop_same`, `countdown_all`, `countdown_all_gen`, `countdown_at_all`, `countdown_no_more`, `countdown_same`; `run_apps` and `Sy.over` are what lifts a run over further arguments.
"Comes to the head" tells something only for a term whose head is not `S` (a mark, in the theorems that use marks): for a term with head `S` in the place of `e`, `k`, `M`, `Z` or `q₀` it says only that the whole term has that form after that many steps.

* **Fire** (`fire`): `un P a z` comes in 4 steps to `a (S P a) z J`: the visitor `a` is called on the handle `S P a`, the paused rest.
* **Resume** (`resume`): `S P a x` is `P x (a x)` in 1 step: the handle takes ANY new visitor `x`; the old one stays as the entry `a x`.
* **TOWERS CANCEL** (`cancel`): `tw e b (tw k m) z`.  If `1 ≤ b ≤ m`, then after exactly `10 b - 1` steps the term is `e` on `S (tw k (m - b)) h` and further arguments.  If `m < b`, then after exactly `4 + 10 m` steps it is `k` on `S (tw e (b - m - 1)) v` and further arguments.  (For `b = 0` the term is `e (tw k m) z` itself.)
  With the marks `K`, `I` in the places of `e`, `k` no mark is at the head before (`cancel_first`), and the run for any `e`, `k` is that marked run with `e`, `k` put for the marks, step for step (`cancel_image`); the further argument `z` is transformed too, and it is unchanged if it is over `S` (`cancel_image_pure`).
* **THE WALK** (`walk`): `st σ M m` is `m` layers `S σ (S ·)` on `M`.  With the mark `K` in the place of `σ` and `sg = S S S` as its text: in the run of `tw e b (st K M m) z` the text is called exactly `b` times and then `e` is at the head, after `9 b - 1` steps, if `1 ≤ b ≤ m`; it is called `m` times and then `M` is at the head, after `9 m + 4` steps, if `m < b`.
  (For `b = 0` the term is `e (st K M m) z` itself.)  With the exit `I` and `1 ≤ b ≤ m` no marked run from the start has more calls or more steps (`walk_all`); the same with the bottom `I` and `m < b` (`walk_all_lt`).  The same number of steps with `sg` itself in the place of `σ` (`walk_pure`).
* **At every call** (`at_call`): call `k` of the text, `1 ≤ k ≤ b, m`, is after `5 + 9 (k - 1)` steps, on `c = S (tw e (b - k)) v`, the paused rest, as first argument and on `S (st K M (m - k)) c`, the next visitor, as second.  The unmarked run is there at the same step (`at_call_pure`).
* **Counters** (`Num`, §181): `Num Z n h N` holds for the bottom `Z` (count 0), for `un N` (one more) and for every handle `S N a`, `a` ANY term (the same count); `h` is the number of handles above the top unit.  Fired by any `v`, a counter of count 0 brings `Z` to the head with `v` as first argument, in `h` steps (`fire_zero`; no further argument is needed); a counter of count `n + 1`, with one further argument, brings `v` to the head with a counter of count `n` as first argument, in `h + 4` steps (`fire_succ`).  If `Z` is not `S (S S)`, the count and `h` are determined by the term (`Num.unique`).
* **TAKE AND ADD IN ANY ORDER** (`any_order`): a program `prog M w` is a list `w` of letters on `M`: `add` is `U S (U T3 ·)` (`add_rule`, 4 steps), `take` is the unit `un ·` itself.  Run on a counter of count `c` and one further argument: if some take meets count 0, `Z` comes to the head with first argument `S (prog M rest) N'`, `rest` the program after that take and `N'` a counter of count 0; otherwise `M` comes to the head with a counter of the last count as first argument (`out w c` says which).  For all `Z`, `M`, `w`, by induction.
  One take costs `h + 4` steps on an empty counter and `h + 9` otherwise (`take_zero`, `take_succ`).  With the marks `K`, `I` for `Z`, `M`: the mark that `out w c` names comes to the head, on the same first argument, and no mark is at the head before (`any_order_first`).  The run for any `Z`, `M` is the marked run with them put for the marks (`any_order_image`); the counter and the further argument are transformed too; the counter `tw K c` (units only) becomes `tw Z c`, and a further argument over `S` is unchanged (`any_order_image_pure`).
* **THE WALK ON `en` WITH A STATE** (`baked`, §183): `B q₀ b` is `b` units `CounterTransfer.en` on `q₀`; the walker is `S S`; the state is the argument after it.  `en q (S S) t` brings `t` to the head in 10 steps, on `J` and on the paused rest `q (S S) t J` (`en_state`); the state `cv x`, any `x`, resumes its second argument in 5 steps (`cv_resumes`).  With the mark `K` as the state and `cv x` as its text: exactly `b` calls, and `q₀` at the head, on `S S` and `K`, after exactly `15 b` steps; call `k` is after `10 + 15 (k - 1)` steps, on `J` and on `B q₀ (b - k) (S S) K J` (`baked_at`).  With `I` for `q₀` no marked run from the start has more calls or more steps (`baked_all`).  The same steps with `cv x` itself (`baked_pure`).
* **THE LOOP WITH THE PROGRAM AT THE BOTTOM** (`loop`, §192): `wv = T3 (S S S)` (7 leaves) fires a counter `H` with a wrapper of `H` as the visitor: `wv H z` comes in 4 steps to `H (S S S H) z J` (`wv_rule`), and `S S S H v` is `H v (S H v)` in 2 steps (`wrap_rule`).  The text is `zt = prog wv [add, take]` (21 leaves); it is over `S`, so it holds no copy of the mark and no name of itself.  `ct Z k` is an empty counter on `Z` under wrappers and handles: fired by any `v` it brings `Z` to the head with `v` first, in exactly `2 + 3 k` steps (`ct_fire`).
  One round (`round`), for every `Z`: `zt (ct Z k)` brings `Z` to the head with first argument `ct Z (k + 1)`, in exactly `20 + 3 k` steps.  Its first 18 steps, for ANY counter `C` (`round_parts`): the text puts one unit on `C` (4), the take fires `un C` with the visitor `S wv (un C)` (4), the unit calls the visitor on the handle `S C V` (4), the visitor gives the handle to `wv` (1), `wv` fires the handle with a wrapper of the handle (4), and the handle gives that to `C` (1): `C` is fired with a wrapped handle on itself (not "with itself").  THE LOOP: with the mark `K` at the bottom and `zt` as its text, in the run of `wv K d` the text is called exactly `n` times and then `K` is at the head on `ct K n`, after exactly `lst n` steps, for every `n` (`loop`); `2 * lst n = 8 + 40 n + 3 n (n - 1)` (`lst_eq`), that is `lst n = 4 + 20 n + 3 n (n - 1) / 2`.
  There is a marked run with any number of calls (`loop_endless`), no marked run from the start ends at a term whose head is neither `S` nor the mark (`loop_never`), and a marked run with `n` calls that ends with the mark at the head has exactly `lst n` steps (`loop_at`): the arrivals of the mark are those of `loop` and no others.  With `zt` itself at the bottom: `wv zt d` comes to `zt (ct zt n)` after `lst n` steps (`loop_pure`).  THE MARKED RUN MAPS INTO THE PURE RUN, proved here for `d` over `S`, in this ONE direction (`loop_same`): every marked run from `wv K d` is a run of `wv zt d` with as many steps, the text put for the mark.  `wv`, `zt` are over `S`, and the start `wv K d` holds the mark once if `d` is over `S` (`loop_closed`); the pure start `wv zt d` holds the text once exactly if `d` does not hold it (not a theorem here).  `ct Z k` has `2^k (sz Z + 20) - 17` leaves (`ct_size`), and `ct K k` holds `2^k` marks (`ct_marks`).
* **THE COUNTDOWN: THE UNIT CARRIES THE WAY BACK** (`countdown`, §208): the unit is `uz Z P = S (T3 (S Z)) (S P)`, 7 leaves besides the text `Z` and `P`; `tz Z M k` is `k` such units on `M`.  `uz Z P V` comes in 5 steps to `V (S Z V) (S P V) J` (`uz_rule`): the visitor gets the way back before the handle.  So for every visitor that applies its first argument to its second in some number `n` of steps, the same `n` for all arguments, such as `S S w` for any `w` (`n = 2`), the unit calls ANY text `Z` on the handle `S P V`, in 8 steps for `S S w` (`uz_calls`, `uz_calls_gen`); for a `Z` with head `S` this is the shape of the term only.  The text is `zc = T3 (S S)` (6 leaves): `zc H z` comes in 4 steps to `H (S S H) z J` (`zc_rule`).
  The text is ONE six-leaf term, but the start holds `k + 1` copies of it, ONE COPY PER CALL: call 1 is the copy at the head, call `j + 1` the copy in the outermost unit that is still there.  The number of calls is fixed by the copies in the start.  With the mark `K` for every copy, at the head and in every unit, and `zc` as its text: in the run of `K (tz K M k) d` the text is called exactly `k + 1` times and then `M` is at the head, after exactly `13 k + 4` steps, on `S S` of the first argument of the last call (`countdown`).  Call `j + 1`, `1 ≤ j ≤ k`, is after exactly `12 + 13 (j - 1)` steps, on the handle `S (tz K M (k - j)) V_j`, with `V_1 = S S (tz K M k)` and `V_{j+1} = S S (S (tz K M (k - j)) V_j)` (`countdown_at`; `vz K M k i` is `V_{i+1}`): the TOWER in the handle has one unit less at every call.  The handle itself GROWS: its data `V_j` holds the earlier towers.  That the handle behaves as that tower is `tz_handle` only: a handle on `i + 1` units, fired by any `S S w`, brings the text to the head on a handle on `i` units, and a handle on `M` brings `M` to the head.  That is a rule for the visitors `S S w`, not a class of counters.
  A marked run with `n ≤ k` calls that ends with the mark at the head has exactly the steps of `countdown_at` (0 for `n = 0`): the arrivals of the mark are those and no others (`countdown_at_all`); and for an exit whose head is neither `S` nor the mark there is none after more than `k` calls (`countdown_no_more`).
  With the exit `I`, or any exit whose head is neither `S` nor the mark, no marked run from the start has more calls or steps (`countdown_all`, `countdown_all_gen`).  The same steps with `zc` itself at the head and in every unit, and the same handle at the same step (`countdown_pure`, `countdown_at_pure`); every marked run maps into that run, for `M`, `d` over `S`, in this one direction (`countdown_same`).  `zc` is over `S`, and the start holds the mark `k + 1` times for `M`, `d` over `S` (`countdown_closed`).
* **Closed** (`closed`, `sizes`): over `S` if the parameters are; `un` adds 5 leaves, a layer of `st` adds 2 leaves and the text (the two `S` of `S σ (S ·)`), 5 leaves with the text `sg`.

**What this is not.**
* The program `st σ M m` has one copy of the text per unit, and it is used up, like `tps` in `TakeUnits`.  No fixed program that reproduces itself along the walk is built.
* Nothing is said about a machine or universality.  There are two loops: `loop`, in which no count changes, and `countdown`, in which a count goes down to the exit and nothing is added; neither computes anything else (see below).  In `cancel` and `walk` nothing is written on a handle and nothing is tested.  `any_order` writes units on any counter, also on a handle, and it tells an empty counter in one way only: `Z` comes to the head instead of `M`.
* The exit `e` and the bottom `M` (and `k` in `cancel`) are arbitrary terms.  Nothing is said about what they do, and the counts are up to their first arrival at the head.
  "Called exactly `b` times and then `e` at the head" counts the calls strictly BEFORE that arrival.  If `e`, `M` or `q₀` (in `baked`) is the mark `K` or has it at the head, the arrival is itself one more call of the text; and if it runs on, there may be more (only for the inert `I` are the counts totals: `walk_all`, `walk_all_lt`, `baked_all`).
* What stands behind the first argument of the head (in `at_call`: behind the second) is not described; it is the list `l`, which grows with the run.  `v` and `h` are not described either.
* The text `sg` is the one text for which the walk is proved.  For any other term in the place of `σ` only the first arrival is given (`walk_first`, `walk_next`).
* Programs `prog M w` are straight lines and are used up.  `Z` and `M` are arbitrary terms, and nothing is said about what they do; the run of `any_order` is up to their first arrival at the head.  The number of steps of `any_order` is not given (it depends on the handles in the counters; only the single rules have exact numbers).  The counter that `M` or `Z` gets is described by `Num` only.
  `Num` does not always determine the count: for `Z = S (S S)` the term `un N` is also the handle `S Z (S N)`, so one term has two counts (`Num.two_counts`), and then both outcomes of `any_order` hold of one run and tell nothing apart.  `Num.unique` excludes exactly this bottom.  No fixed program, no second counter, no machine; `any_order` itself has no loop.
* In `baked` the state is given ONCE and is the state at every unit: `en` bakes it into the rest; there is no new state per unit.  The walker is `S S`; nothing is shown here for a walker `cv w`.  The only state texts are `cv x`, and such a text only resumes the rest: it never uses `x` (`cv_resumes` and `baked` hold for every `x`, also for the inert mark `I` in its place, so `x` does not come to the head before `q₀`).  There is no analogue of `baked_at` for the run with `cv x` itself, and no image theorem for `baked` (the run for any `q₀` is `baked` itself, which holds for all `q₀`).  Nothing is said about what `q₀` does.
* The loop of `loop` is the SAME round again and again, each 3 steps longer than the one before.  No count that changes, no branch, nothing computed, no input: the term handed over grows and doubles, but the round is the same.  The counter holds one unit during part of each round (between the add and the take of `zt`) and is empty at each call.  The wrappers grow: `ct Z k` has two more layers per round (one wrapper `S S S ·` and one handle), and the junk on the stack grows too.  The counter DOUBLES: the term handed to the text at call `k + 1` holds `2^k` copies of the bottom (`ct_marks`); only the one that `ct_fire` reaches is called.
  "The `(k + 1)`-th call" is a statement about the MARKED run.  For the pure run, with `zt` itself at the bottom, only the form of the term at step `lst k` is stated (`loop_pure`), and that marked runs map into it (`loop_same`); it is not shown that `zt` stands in head position at no other step.  `ct Z k` is NOT in the class `Num` (which has no wrapper); that it is an empty counter is `ct_fire` alone, and `any_order` is not used for the round.  `round`, `ct_fire` hold for every `Z`; nothing is said about what another `Z` does.
* In `countdown` the name of the text stands in EVERY unit: `k + 1` times in the start term (`countdown_closed`), as letters carry their text.  The text `zc` only goes on: it changes nothing but the visitor.  This loop ADDS no unit; whether a text can add a unit of this kind is not addressed (the visitor is handed `S Z V`, which holds the text).  The count only goes down, once, to the exit.  "Called" is about the marked run; for the run with `zc` itself only the number of steps and the end are given (`countdown_pure`) and that marked runs map into it (`countdown_same`).  `M` is arbitrary and nothing is said after its arrival.  "`M` comes to the head" is an arrival only when the head of `M` is neither `S` nor the mark; for `M` over `S` it is the shape of the term after that many steps; for an `M` with the mark at its head it is one more call.
  HOW THIS DIFFERS FROM `walk` / `at_call`, AND HOW NOT.  Both call one text once per unit, on the paused rest, and both have one copy of the text per unit in the start, used up one per call.  In `walk` the copies are the layers of the visitor `st`; in `countdown` they stand in the UNITS, and the visitor is made afresh by the text at every call (`S S H` from its argument `H`).  In neither does the number of calls depend on anything but the copies given.  There is no input other than the tower.  The handles grow (`vz`), and the junk on the stack is not described.
* `K` and `I` are marks: `step?` has rules for them, and runs in the sense of `Hd` stop there.
-/

namespace PausedCounter
open ParityReader (hdS hdK)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open SelfStop (Run unl unl_on er er_hd hd_le)
open Launch (T3)
open TransferLoop (sz)

/-! ## The terms -/

/-- **The unit** on `P`: 5 leaves.  It is `TakeUnits.kc` without the front `S S S`. -/
def un (P : Term) : Term := T3 ⬝ (S ⬝ P)
/-- `b` units on `e`. -/
def tw (e : Term) : Nat → Term
  | 0 => e
  | b + 1 => un (tw e b)
/-- The program of `n` layers on `M`, with `σ` in the place of the text. -/
def st (σ M : Term) : Nat → Term
  | 0 => M
  | n + 1 => S ⬝ σ ⬝ (S ⬝ st σ M n)
/-- The text. -/
def sg : Term := S ⬝ S ⬝ S

/-! ## The rules -/

/-- **Fire**: the visitor `a` is called on the handle `S P a`. -/
theorem fire (P a z : Term) (r : List Term) : Hd 4 (on (un P ⬝ a ⬝ z) r) (on (a ⬝ (S ⬝ P ⬝ a) ⬝ z ⬝ (S ⬝ P ⬝ a ⬝ (a ⬝ (S ⬝ P ⬝ a)) ⬝ z)) r) :=
  (Hd.of_runH rfl : Hd 4 (un P ⬝ a ⬝ z) _).apps r
/-- **Resume**: the handle takes any new visitor `x`. -/
theorem resume (P a x : Term) (r : List Term) : Hd 1 (on (S ⬝ P ⬝ a ⬝ x) r) (on (P ⬝ x ⬝ (a ⬝ x)) r) :=
  (Hd.of_runH rfl : Hd 1 (S ⬝ P ⬝ a ⬝ x) _).apps r
/-- Two units meet: one is taken off each. -/
theorem cancel_in (P Q z : Term) : ∃ z' l, Hd 9 (un P ⬝ un Q ⬝ z) (on (P ⬝ (S ⬝ Q ⬝ (S ⬝ P ⬝ un Q)) ⬝ z') l) := ⟨_, [_, _, _], .of_runH rfl⟩
/-- The same when the visitor is a handle. -/
theorem cancel_step (P Q h z : Term) : ∃ z' l, Hd 10 (un P ⬝ (S ⬝ un Q ⬝ h) ⬝ z) (on (P ⬝ (S ⬝ Q ⬝ (S ⬝ P ⬝ (S ⬝ un Q ⬝ h))) ⬝ z') l) := ⟨_, [_, _, _, _], .of_runH rfl⟩
/-- A unit and a handle on `k`: `k` is called on the paused rest. -/
theorem cancel_out (P k h z : Term) : ∃ l, Hd 5 (un P ⬝ (S ⬝ k ⬝ h) ⬝ z) (on (k ⬝ (S ⬝ P ⬝ (S ⬝ k ⬝ h))) l) := ⟨[_, _, _], .of_runH rfl⟩
/-- A unit and a first layer: `σ` is called on the paused rest and on the next visitor. -/
theorem walk_first (σ P N z : Term) : ∃ l, Hd 5 (un P ⬝ (S ⬝ σ ⬝ (S ⬝ N)) ⬝ z) (on σ ((S ⬝ P ⬝ (S ⬝ σ ⬝ (S ⬝ N))) :: (S ⬝ N ⬝ (S ⬝ P ⬝ (S ⬝ σ ⬝ (S ⬝ N)))) :: l)) := ⟨[_, _], .of_runH rfl⟩
/-- The same when the visitor is a handle. -/
theorem walk_next (σ P N h z : Term) : ∃ l, Hd 6 (un P ⬝ (S ⬝ (S ⬝ σ ⬝ (S ⬝ N)) ⬝ h) ⬝ z)
    (on σ ((S ⬝ P ⬝ (S ⬝ (S ⬝ σ ⬝ (S ⬝ N)) ⬝ h)) :: (S ⬝ N ⬝ (S ⬝ P ⬝ (S ⬝ (S ⬝ σ ⬝ (S ⬝ N)) ⬝ h))) :: l)) := ⟨[_, _, _], .of_runH rfl⟩
/-- The text resumes its first argument, a handle, with its second. -/
theorem sg_rule (P a y : Term) : Hd 3 (sg ⬝ (S ⬝ P ⬝ a) ⬝ y) (on (P ⬝ y ⬝ (a ⬝ y)) [S ⬝ (S ⬝ P ⬝ a) ⬝ y]) := .of_runH rfl

/-! ## Towers cancel -/

theorem cancel_run (e k : Term) : ∀ (j b m : Nat) (h z : Term), ∃ h' z' l,
    Hd (10 * j) (tw e (b + j) ⬝ (S ⬝ tw k (m + j) ⬝ h) ⬝ z) (on (tw e b ⬝ (S ⬝ tw k m ⬝ h') ⬝ z') l) := by
  intro j
  induction j with
  | zero => exact fun b m h z => ⟨h, z, [], .refl _⟩
  | succ j ih =>
    intro b m h z
    obtain ⟨z₁, l₁, h1⟩ := cancel_step (tw e (b + j)) (tw k (m + j)) h z
    obtain ⟨h', z', l₂, h2⟩ := ih b m (S ⬝ tw e (b + j) ⬝ (S ⬝ un (tw k (m + j)) ⬝ h)) z₁
    exact ⟨h', z', l₂ ++ l₁, (h1.trans (over h2 l₁)).cast (by omega)⟩
/-- **TOWERS CANCEL.**  The shorter tower is used up, one unit of each in 10 steps; the head is then the exit of the shorter one, called on a handle on what is left of the other.  Further arguments `r` stay at the end. -/
theorem cancel (e k z : Term) {b m : Nat} :
    (1 ≤ b → b ≤ m → ∃ h l, ∀ r, Hd (10 * b - 1) (on (tw e b ⬝ tw k m ⬝ z) r) (on (e ⬝ (S ⬝ tw k (m - b) ⬝ h)) (l ++ r))) ∧
    (m < b → ∃ v l, ∀ r, Hd (4 + 10 * m) (on (tw e b ⬝ tw k m ⬝ z) r) (on (k ⬝ (S ⬝ tw e (b - m - 1) ⬝ v)) (l ++ r))) := by
  constructor
  · intro hb hm
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, m = d + j + 1 := ⟨m - (j + 1), by omega⟩
    obtain ⟨z₁, l₁, h1⟩ := cancel_in (tw e j) (tw k (d + j)) z
    have h2 := cancel_run e k j 0 d (S ⬝ tw e j ⬝ un (tw k (d + j))) z₁
    rw [Nat.zero_add] at h2
    obtain ⟨h', z', l₂, h2⟩ := h2
    have h3 : Hd (10 * (j + 1) - 1) (tw e (j + 1) ⬝ tw k (d + j + 1) ⬝ z) (on (e ⬝ (S ⬝ tw k d ⬝ h')) (z' :: (l₂ ++ l₁))) :=
      (h1.trans (over h2 l₁)).cast (by omega)
    rw [show d + j + 1 - (j + 1) = d by omega]
    exact ⟨h', _, fun r => over h3 r⟩
  · intro hm
    cases m with
    | zero =>
      obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
      rw [show j + 1 - 0 - 1 = j by omega]
      have h3 : Hd (4 + 10 * 0) (tw e (j + 1) ⬝ tw k 0 ⬝ z) (on (k ⬝ (S ⬝ tw e j ⬝ k)) [z, S ⬝ tw e j ⬝ k ⬝ (k ⬝ (S ⬝ tw e j ⬝ k)) ⬝ z]) := fire (tw e j) k z []
      exact ⟨k, _, fun r => over h3 r⟩
    | succ i =>
      obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 + i + 1 := ⟨b - (i + 2), by omega⟩
      obtain ⟨z₁, l₁, h1⟩ := cancel_in (tw e (d + 1 + i)) (tw k i) z
      have h2 := cancel_run e k i (d + 1) 0 (S ⬝ tw e (d + 1 + i) ⬝ un (tw k i)) z₁
      rw [Nat.zero_add] at h2
      obtain ⟨h', z', l₂, h2⟩ := h2
      obtain ⟨l₃, h4⟩ := cancel_out (tw e d) k h' z'
      have h3 : Hd (4 + 10 * (i + 1)) (tw e (d + 1 + i + 1) ⬝ tw k (i + 1) ⬝ z) (on (k ⬝ (S ⬝ tw e d ⬝ (S ⬝ k ⬝ h'))) (l₃ ++ (l₂ ++ l₁))) :=
        ((h1.trans (over h2 l₁)).trans (over h4 (l₂ ++ l₁))).cast (by omega)
      rw [show d + 1 + i + 1 - (i + 1) - 1 = d by omega]
      exact ⟨_, _, fun r => over h3 r⟩

/-- A run that ends where the head is not `S` is the longest, and before its end every head is `S`. -/
theorem first_at {n : Nat} {t w : Term} (h : Hd n t w) (hs : hdS w = false) {n' : Nat} {v : Term} (h' : Hd n' t v) : n' ≤ n ∧ (n' < n → hdS v = true) := by
  refine ⟨hd_le h' h hs, fun hlt => ?_⟩
  cases hv : hdS v with
  | true => rfl
  | false => exact absurd (hd_le h h' hv) (Nat.not_le.mpr hlt)
/-- **Not before.**  With the marks `K`, `I` in the places of the two exits: every run from the start has at most the number of steps of `cancel`, and before that number the head is `S`: no mark is at the head earlier. -/
theorem cancel_first (z : Term) {b m n : Nat} {v : Term} (h : Hd n (tw K b ⬝ tw I m ⬝ z) v) :
    (1 ≤ b → b ≤ m → n ≤ 10 * b - 1 ∧ (n < 10 * b - 1 → hdS v = true)) ∧
    (m < b → n ≤ 4 + 10 * m ∧ (n < 4 + 10 * m → hdS v = true)) := by
  constructor
  · intro hb hm
    obtain ⟨x, l, h1⟩ := (cancel K I z).1 hb hm
    exact first_at (h1 []) ((ReturnBase.hdS_eq _ _).trans rfl) h
  · intro hm
    obtain ⟨x, l, h1⟩ := (cancel K I z).2 hm
    exact first_at (h1 []) ((ReturnBase.hdS_eq _ _).trans rfl) h
theorem er_tw (e k x : Term) : ∀ b, er e k (tw x b) = tw (er e k x) b
  | 0 => rfl
  | b + 1 => by show T3 ⬝ (S ⬝ er e k (tw x b)) = _; rw [er_tw e k x b]; rfl
/-- **The marked run is the run for any exits**: put `e` for `K` and `k` for `I` everywhere; the same steps. -/
theorem cancel_image (e k z : Term) {b m n : Nat} {v : Term} (h : Hd n (tw K b ⬝ tw I m ⬝ z) v) : Hd n (tw e b ⬝ tw k m ⬝ er e k z) (er e k v) := by
  have h1 := er_hd (C := e) k h
  have e1 : er e k (tw K b ⬝ tw I m ⬝ z) = er e k (tw K b) ⬝ er e k (tw I m) ⬝ er e k z := rfl
  rw [e1, er_tw, er_tw] at h1
  exact h1

/-! ## The walk.  One induction for the marked run and for the run with the text itself. -/

theorem run_apps {C : Term} {q n : Nat} {t v : Term} (h : Run C q n t v) (r : List Term) : Run C q n (on t r) (on v r) := by
  induction h with
  | hd h => exact .hd (h.apps r)
  | call h hk _ ih => exact .call (h.apps r) ((ReturnBase.hdK_eq r _).trans hk) (by rw [unl_on]; exact ih)
/-- What the induction needs of a notion of run with a count of calls; `σ` stands for the text `τ`. -/
structure Sy (σ τ : Term) (R : Nat → Nat → Term → Term → Prop) : Prop where
  hd : ∀ {n t v}, Hd n t v → R 0 n t v
  tr : ∀ {q q' n m t v w}, R q n t v → R q' m v w → R (q + q') (n + m) t w
  ap : ∀ {q n t v}, R q n t v → ∀ r, R q n (on t r) (on v r)
  call : ∀ r, R 1 0 (on σ r) (on τ r)
section
variable {σ τ : Term} {R : Nat → Nat → Term → Term → Prop}
theorem Sy.to (_ : Sy σ τ R) {q q' n m t v} (h : R q n t v) (e : q = q') (e' : n = m) : R q' m t v := e ▸ e' ▸ h
theorem Sy.over (s : Sy σ τ R) {q n t v} {l : List Term} (h : R q n t (on v l)) (r : List Term) : R q n (on t r) (on v (l ++ r)) := by
  have h1 := s.ap h r
  rwa [show on (on v l) r = on v (l ++ r) from List.foldl_append.symm] at h1
/-- The first unit and the first layer: one call, and the rest is resumed with the next visitor, a handle. -/
theorem Sy.start (s : Sy σ sg R) (P N z : Term) : ∃ z' l, R 1 8 (un P ⬝ (S ⬝ σ ⬝ (S ⬝ N)) ⬝ z) (on (P ⬝ (S ⬝ N ⬝ (S ⬝ P ⬝ (S ⬝ σ ⬝ (S ⬝ N)))) ⬝ z') l) := by
  obtain ⟨l, h1⟩ := walk_first σ P N z
  have h3 := SameCopy.over (sg_rule P (S ⬝ σ ⬝ (S ⬝ N)) (S ⬝ N ⬝ (S ⬝ P ⬝ (S ⬝ σ ⬝ (S ⬝ N))))) l
  exact ⟨_, _, s.to (s.tr (s.hd h1) (s.tr (s.call _) (s.hd h3))) rfl rfl⟩
/-- **One unit, one layer, one call**, 9 steps. -/
theorem Sy.step (s : Sy σ sg R) (P N h z : Term) : ∃ z' l, R 1 9 (un P ⬝ (S ⬝ (S ⬝ σ ⬝ (S ⬝ N)) ⬝ h) ⬝ z) (on (P ⬝ (S ⬝ N ⬝ (S ⬝ P ⬝ (S ⬝ (S ⬝ σ ⬝ (S ⬝ N)) ⬝ h))) ⬝ z') l) := by
  obtain ⟨l, h1⟩ := walk_next σ P N h z
  have h3 := SameCopy.over (sg_rule P (S ⬝ (S ⬝ σ ⬝ (S ⬝ N)) ⬝ h) (S ⬝ N ⬝ (S ⬝ P ⬝ (S ⬝ (S ⬝ σ ⬝ (S ⬝ N)) ⬝ h)))) l
  exact ⟨_, _, s.to (s.tr (s.hd h1) (s.tr (s.call _) (s.hd h3))) rfl rfl⟩
theorem Sy.run (s : Sy σ sg R) (e M : Term) : ∀ (j b m : Nat) (h z : Term), ∃ h' z' l,
    R j (9 * j) (tw e (b + j) ⬝ (S ⬝ st σ M (m + j) ⬝ h) ⬝ z) (on (tw e b ⬝ (S ⬝ st σ M m ⬝ h') ⬝ z') l) := by
  intro j
  induction j with
  | zero => exact fun b m h z => ⟨h, z, [], s.hd (.refl _)⟩
  | succ j ih =>
    intro b m h z
    obtain ⟨z₁, l₁, h1⟩ := s.step (tw e (b + j)) (st σ M (m + j)) h z
    obtain ⟨h', z', l₂, h2⟩ := ih b m (S ⬝ tw e (b + j) ⬝ (S ⬝ (S ⬝ σ ⬝ (S ⬝ st σ M (m + j))) ⬝ h)) z₁
    exact ⟨h', z', l₂ ++ l₁, s.to (s.tr h1 (s.over h2 l₁)) (by omega) (by omega)⟩
/-- The walk, for both notions of run. -/
theorem Sy.walk (s : Sy σ sg R) (e M z : Term) {b m : Nat} :
    (1 ≤ b → b ≤ m → ∃ h l, ∀ r, R b (9 * b - 1) (on (tw e b ⬝ st σ M m ⬝ z) r) (on (e ⬝ (S ⬝ st σ M (m - b) ⬝ h)) (l ++ r))) ∧
    (m < b → ∃ v l, ∀ r, R m (9 * m + 4) (on (tw e b ⬝ st σ M m ⬝ z) r) (on (M ⬝ (S ⬝ tw e (b - m - 1) ⬝ v)) (l ++ r))) := by
  constructor
  · intro hb hm
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, m = d + j + 1 := ⟨m - (j + 1), by omega⟩
    obtain ⟨z₁, l₁, h1⟩ := s.start (tw e j) (st σ M (d + j)) z
    have h2 := s.run e M j 0 d (S ⬝ tw e j ⬝ (S ⬝ σ ⬝ (S ⬝ st σ M (d + j)))) z₁
    rw [Nat.zero_add] at h2
    obtain ⟨h', z', l₂, h2⟩ := h2
    have h3 : R (j + 1) (9 * (j + 1) - 1) (tw e (j + 1) ⬝ st σ M (d + j + 1) ⬝ z) (on (e ⬝ (S ⬝ st σ M d ⬝ h')) (z' :: (l₂ ++ l₁))) :=
      s.to (s.tr h1 (s.over h2 l₁)) (by omega) (by omega)
    rw [show d + j + 1 - (j + 1) = d by omega]
    exact ⟨h', _, fun r => s.over h3 r⟩
  · intro hm
    cases m with
    | zero =>
      obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
      rw [show j + 1 - 0 - 1 = j by omega]
      have h3 : R 0 (9 * 0 + 4) (tw e (j + 1) ⬝ st σ M 0 ⬝ z) (on (M ⬝ (S ⬝ tw e j ⬝ M)) [z, S ⬝ tw e j ⬝ M ⬝ (M ⬝ (S ⬝ tw e j ⬝ M)) ⬝ z]) := s.hd (fire (tw e j) M z [])
      exact ⟨M, _, fun r => s.over h3 r⟩
    | succ i =>
      obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 + i + 1 := ⟨b - (i + 2), by omega⟩
      obtain ⟨z₁, l₁, h1⟩ := s.start (tw e (d + 1 + i)) (st σ M i) z
      have h2 := s.run e M i (d + 1) 0 (S ⬝ tw e (d + 1 + i) ⬝ (S ⬝ σ ⬝ (S ⬝ st σ M i))) z₁
      rw [Nat.zero_add] at h2
      obtain ⟨h', z', l₂, h2⟩ := h2
      obtain ⟨l₃, h4⟩ := cancel_out (tw e d) M h' z'
      have h3 : R (i + 1) (9 * (i + 1) + 4) (tw e (d + 1 + i + 1) ⬝ st σ M (i + 1) ⬝ z) (on (M ⬝ (S ⬝ tw e d ⬝ (S ⬝ M ⬝ h'))) (l₃ ++ (l₂ ++ l₁))) :=
        s.to (s.tr (s.tr h1 (s.over h2 l₁)) (s.hd (SameCopy.over h4 (l₂ ++ l₁)))) (by omega) (by omega)
      rw [show d + 1 + i + 1 - (i + 1) - 1 = d by omega]
      exact ⟨_, _, fun r => s.over h3 r⟩
/-- Call `j + 1`: after `j` calls and `5 + 9 j` steps `σ` is at the head, on the paused rest and on the next visitor. -/
theorem Sy.at_call (s : Sy σ sg R) (e M z : Term) (j b m : Nat) : ∃ v l, ∀ r, R j (5 + 9 * j) (on (tw e (b + 1 + j) ⬝ st σ M (m + 1 + j) ⬝ z) r)
    (on σ ((S ⬝ tw e b ⬝ v) :: (S ⬝ st σ M m ⬝ (S ⬝ tw e b ⬝ v)) :: (l ++ r))) := by
  cases j with
  | zero =>
    obtain ⟨l, h1⟩ := walk_first σ (tw e b) (st σ M m) z
    exact ⟨_, l, fun r => s.hd (SameCopy.over h1 r)⟩
  | succ i =>
    obtain ⟨z₁, l₁, h1⟩ := s.start (tw e (b + 1 + i)) (st σ M (m + 1 + i)) z
    obtain ⟨h', z', l₂, h2⟩ := s.run e M i (b + 1) (m + 1) (S ⬝ tw e (b + 1 + i) ⬝ (S ⬝ σ ⬝ (S ⬝ st σ M (m + 1 + i)))) z₁
    obtain ⟨l₃, h4⟩ := walk_next σ (tw e b) (st σ M m) h' z'
    have h3 : R (i + 1) (5 + 9 * (i + 1)) (tw e (b + 1 + (i + 1)) ⬝ st σ M (m + 1 + (i + 1)) ⬝ z)
        (on σ ((S ⬝ tw e b ⬝ (S ⬝ st σ M (m + 1) ⬝ h')) :: (S ⬝ st σ M m ⬝ (S ⬝ tw e b ⬝ (S ⬝ st σ M (m + 1) ⬝ h'))) :: (l₃ ++ (l₂ ++ l₁)))) :=
      s.to (s.tr (s.tr h1 (s.over h2 l₁)) (s.hd (SameCopy.over h4 (l₂ ++ l₁)))) (by omega) (by omega)
    exact ⟨_, _, fun r => s.over h3 r⟩
end
/-- Runs with the mark `K` in the place of the text. -/
theorem sy_marks (τ : Term) : Sy K τ (Run τ) := ⟨.hd, fun h h' => CounterTransfer.Run.then h h', run_apps, CounterTransfer.one⟩
/-- Runs with the text itself; the calls are not counted. -/
theorem sy_pure (τ : Term) : Sy τ τ (fun _ n t v => Hd n t v) := ⟨fun h => h, Hd.trans, Hd.apps, fun _ => .refl _⟩

/-- **THE WALK**, with the mark `K` in the place of the text of every layer.  `1 ≤ b ≤ m`: the text is called exactly `b` times, then the exit `e` is at the head, called on a handle on the `m - b` layers that are left.  `m < b`: `m` calls, then the bottom `M` is at the head, called on the paused rest, which has `b - m - 1` units. -/
theorem walk (e M z : Term) {b m : Nat} :
    (1 ≤ b → b ≤ m → ∃ h l, ∀ r, Run sg b (9 * b - 1) (on (tw e b ⬝ st K M m ⬝ z) r) (on (e ⬝ (S ⬝ st K M (m - b) ⬝ h)) (l ++ r))) ∧
    (m < b → ∃ v l, ∀ r, Run sg m (9 * m + 4) (on (tw e b ⬝ st K M m ⬝ z) r) (on (M ⬝ (S ⬝ tw e (b - m - 1) ⬝ v)) (l ++ r))) := (sy_marks sg).walk e M z
/-- The same run with the text `sg` in every layer: the same numbers of steps. -/
theorem walk_pure (e M z : Term) {b m : Nat} :
    (1 ≤ b → b ≤ m → ∃ h l, ∀ r, Hd (9 * b - 1) (on (tw e b ⬝ st sg M m ⬝ z) r) (on (e ⬝ (S ⬝ st sg M (m - b) ⬝ h)) (l ++ r))) ∧
    (m < b → ∃ v l, ∀ r, Hd (9 * m + 4) (on (tw e b ⬝ st sg M m ⬝ z) r) (on (M ⬝ (S ⬝ tw e (b - m - 1) ⬝ v)) (l ++ r))) := (sy_pure sg).walk e M z
/-- With the inert exit `I` these are all the calls and all the steps: no marked run from the start has more. -/
theorem walk_all (M z : Term) {b m : Nat} (hb : 1 ≤ b) (hm : b ≤ m) {q n : Nat} {v : Term} (h : Run sg q n (tw I b ⬝ st K M m ⬝ z) v) : q ≤ b ∧ n ≤ 9 * b - 1 := by
  obtain ⟨x, l, h1⟩ := (walk I M z).1 hb hm
  exact (h1 []).stuck ((ReturnBase.hdS_eq _ _).trans rfl) ((ReturnBase.hdK_eq _ _).trans rfl) h
/-- **AT EVERY CALL.**  Call `k` of the text comes after `k - 1` calls and `5 + 9 (k - 1)` steps: the mark is at the head, its first argument is `S (tw e (b - k)) v`, the paused rest, and its second is `S (st K M (m - k))` on that first argument, the next visitor. -/
theorem at_call (e M z : Term) {k b m : Nat} (hk : 1 ≤ k) (hb : k ≤ b) (hm : k ≤ m) : ∃ v l, ∀ r, Run sg (k - 1) (5 + 9 * (k - 1)) (on (tw e b ⬝ st K M m ⬝ z) r)
    (on K ((S ⬝ tw e (b - k) ⬝ v) :: (S ⬝ st K M (m - k) ⬝ (S ⬝ tw e (b - k) ⬝ v)) :: (l ++ r))) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 + j := ⟨b - (j + 1), by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 + j := ⟨m - (j + 1), by omega⟩
  rw [show j + 1 - 1 = j by omega, show b' + 1 + j - (j + 1) = b' by omega, show m' + 1 + j - (j + 1) = m' by omega]
  exact (sy_marks sg).at_call e M z j b' m'
/-- The run with the text itself is at the same place after the same number of steps. -/
theorem at_call_pure (e M z : Term) {k b m : Nat} (hk : 1 ≤ k) (hb : k ≤ b) (hm : k ≤ m) : ∃ v l, ∀ r, Hd (5 + 9 * (k - 1)) (on (tw e b ⬝ st sg M m ⬝ z) r)
    (on sg ((S ⬝ tw e (b - k) ⬝ v) :: (S ⬝ st sg M (m - k) ⬝ (S ⬝ tw e (b - k) ⬝ v)) :: (l ++ r))) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 + j := ⟨b - (j + 1), by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 + j := ⟨m - (j + 1), by omega⟩
  rw [show j + 1 - 1 = j by omega, show b' + 1 + j - (j + 1) = b' by omega, show m' + 1 + j - (j + 1) = m' by omega]
  exact (sy_pure sg).at_call e M z j b' m'

/-! ## Closed terms and sizes -/

/-- The terms are over `S` if their parameters are. -/
theorem closed {P e σ M : Term} : PureS sg ∧ (PureS P → PureS (un P)) ∧ (PureS e → ∀ b, PureS (tw e b)) ∧ (PureS σ → PureS M → ∀ n, PureS (st σ M n)) := by
  have hu : ∀ {Q : Term}, PureS Q → PureS (un Q) := fun h => .app (.app .S (.app .S (.app .S .S))) (.app .S h)
  refine ⟨.app (.app .S .S) .S, hu, fun he b => ?_, fun hσ hM n => ?_⟩
  · induction b with
    | zero => exact he
    | succ b ih => exact hu ih
  · induction n with
    | zero => exact hM
    | succ n ih => exact .app (.app .S hσ) (.app .S ih)
/-- A unit adds 5 leaves; a layer adds 2 leaves and the text (5 leaves with the text `sg`). -/
theorem sizes (P e σ M : Term) : sz sg = 3 ∧ sz (un P) = 5 + sz P ∧ (∀ b, sz (tw e b) = 5 * b + sz e) ∧
    (∀ n, sz (st σ M (n + 1)) = 2 + sz σ + sz (st σ M n)) ∧ ∀ n, sz (st sg M n) = 5 * n + sz M := by
  have hu : ∀ Q : Term, sz (un Q) = 5 + sz Q := fun Q => by simp only [un, T3, sz]; omega
  have hs : ∀ (τ : Term) (n : Nat), sz (st τ M (n + 1)) = 2 + sz τ + sz (st τ M n) := fun τ n => by show 1 + sz τ + (1 + sz (st τ M n)) = _; omega
  refine ⟨rfl, hu P, fun b => ?_, hs σ, fun n => ?_⟩
  · induction b with
    | zero => simp only [tw]; omega
    | succ b ih => show sz (un (tw e b)) = _; rw [hu, ih]; omega
  · induction n with
    | zero => simp only [st]; omega
    | succ n ih => rw [hs, ih]; show 2 + 3 + _ = _; omega

/-! ## Take and add in any order (§181) -/

/-- **Counters** on the bottom `Z`.  `Num Z n h N`: `N` has count `n`, under `h` handles above its top unit (above `Z`, if `n = 0`).  A handle `S N a`, for ANY `a`, has the count of `N`. -/
inductive Num (Z : Term) : Nat → Nat → Term → Prop
  | zero : Num Z 0 0 Z
  | unit {n h N} : Num Z n h N → Num Z (n + 1) 0 (un N)
  | hand {n h N} (a : Term) : Num Z n h N → Num Z n (h + 1) (S ⬝ N ⬝ a)
theorem fire_zero_run {Z N : Term} {n h : Nat} (hN : Num Z n h N) : n = 0 → ∀ v, ∃ l, Hd h (N ⬝ v) (on (Z ⬝ v) l) := by
  induction hN with
  | zero => exact fun _ v => ⟨[], .refl _⟩
  | unit _ _ => exact fun e => absurd e (Nat.succ_ne_zero _)
  | hand a _ ih =>
    intro e v
    obtain ⟨l, h1⟩ := ih e v
    exact ⟨l ++ [a ⬝ v], ((resume _ a v []).trans (over h1 [a ⬝ v])).cast (by omega)⟩
theorem fire_succ_run {Z N : Term} {m h : Nat} (hN : Num Z m h N) : ∀ n, m = n + 1 → ∀ v d, ∃ N' h' l, Num Z n h' N' ∧ Hd (h + 4) (N ⬝ v ⬝ d) (on (v ⬝ N') l) := by
  induction hN with
  | zero => exact fun n e => absurd e.symm (Nat.succ_ne_zero n)
  | @unit n₀ h₀ N₀ hN₀ _ =>
    intro n e v d
    obtain rfl : n₀ = n := Nat.succ.inj e
    exact ⟨S ⬝ N₀ ⬝ v, h₀ + 1, [d, _], .hand v hN₀, (fire N₀ v d []).cast (by omega)⟩
  | hand a _ ih =>
    intro n e v d
    obtain ⟨N', h', l, hN', h1⟩ := ih n e v (a ⬝ v)
    exact ⟨N', h', l ++ [d], hN', ((resume _ a v [d]).trans (over h1 [d])).cast (by omega)⟩
/-- **An empty counter gives the visitor to the bottom**: `Z` is at the head with the visitor `v` as first argument, after one step for each handle. -/
theorem fire_zero {Z N : Term} {h : Nat} (hN : Num Z 0 h N) (v : Term) : ∃ l, ∀ r, Hd h (on (N ⬝ v) r) (on (Z ⬝ v) (l ++ r)) :=
  let ⟨l, h1⟩ := fire_zero_run hN rfl v; ⟨l, fun r => over h1 r⟩
/-- **A counter that is not empty calls the visitor on a counter with one unit less**, after 4 steps and one for each handle above the top unit; one further argument `d` is needed. -/
theorem fire_succ {Z N : Term} {n h : Nat} (hN : Num Z (n + 1) h N) (v d : Term) : ∃ N' h' l, Num Z n h' N' ∧ ∀ r, Hd (h + 4) (on (N ⬝ v ⬝ d) r) (on (v ⬝ N') (l ++ r)) :=
  let ⟨N', h', l, hN', h1⟩ := fire_succ_run hN n rfl v d; ⟨N', h', l, hN', fun r => over h1 r⟩

/-- The two letters of a program. -/
inductive Op
  | add
  | take
/-- **Programs**: a straight line of letters, then `M`.  `add` is two writers of the library, `take` is the unit itself. -/
def prog (M : Term) : List Op → Term
  | [] => M
  | .add :: w => RaceRound.U S (RaceRound.U T3 (prog M w))
  | .take :: w => un (prog M w)
/-- **Add**: `X` is called on the counter with one unit more. -/
theorem add_rule (X N : Term) (r : List Term) : Hd 4 (on (RaceRound.U S (RaceRound.U T3 X) ⬝ N) r) (on (X ⬝ un N ⬝ (S ⬝ N ⬝ un N) ⬝ (N ⬝ (S ⬝ N))) r) :=
  (Hd.of_runH rfl : Hd 4 (RaceRound.U S (RaceRound.U T3 X) ⬝ N) _).apps r
/-- **Take from an empty counter**: the bottom gets the rest of the program and the counter, as one handle. -/
theorem take_zero {Z N : Term} {h : Nat} (P : Term) (hN : Num Z 0 h N) (d : Term) : ∃ l, Hd (h + 4) (un P ⬝ N ⬝ d) (on (Z ⬝ (S ⬝ P ⬝ N)) l) := by
  obtain ⟨l, h1⟩ := fire_zero_run hN rfl (S ⬝ P ⬝ N)
  exact ⟨l ++ [d, _], ((fire P N d []).trans (over h1 [d, _])).cast (by omega)⟩
/-- **Take**: the rest of the program is called on a counter with one unit less. -/
theorem take_succ {Z N : Term} {n h : Nat} (P : Term) (hN : Num Z (n + 1) h N) (d : Term) : ∃ N' h' d' l, Num Z n h' N' ∧ Hd (h + 9) (un P ⬝ N ⬝ d) (on (P ⬝ N' ⬝ d') l) := by
  obtain ⟨N', h', l, hN', h1⟩ := fire_succ_run hN n rfl (S ⬝ P ⬝ N) d
  exact ⟨N', h', N ⬝ N', l ++ [_], hN',
    (((fire P N d []).trans (over h1 [S ⬝ P ⬝ N ⬝ (N ⬝ (S ⬝ P ⬝ N)) ⬝ d])).trans (resume P N N' _)).cast (by omega)⟩
/-- What a program does to a count: the rest of the program after the first take that meets count 0, or else the last count. -/
def out : List Op → Nat → List Op ⊕ Nat
  | [], c => .inr c
  | .add :: w, c => out w (c + 1)
  | .take :: w, 0 => .inl w
  | .take :: w, c + 1 => out w c
/-- How the run from `t` ends. -/
def Ends (Z M t : Term) : List Op ⊕ Nat → Prop
  | .inl rest => ∃ N' h' k l, Num Z 0 h' N' ∧ Hd k t (on (Z ⬝ (S ⬝ prog M rest ⬝ N')) l)
  | .inr c => ∃ N' h' k l, Num Z c h' N' ∧ Hd k t (on (M ⬝ N') l)
theorem Ends.pre {Z M t t' : Term} {o : List Op ⊕ Nat} {j : Nat} {l₀ : List Term} (h : Hd j t (on t' l₀)) (g : Ends Z M t' o) : Ends Z M t o := by
  cases o with
  | inl rest => obtain ⟨N', h', k, l, hN, hk⟩ := g; exact ⟨N', h', j + k, l ++ l₀, hN, h.trans (over hk l₀)⟩
  | inr c => obtain ⟨N', h', k, l, hN, hk⟩ := g; exact ⟨N', h', j + k, l ++ l₀, hN, h.trans (over hk l₀)⟩
theorem any_order_run (Z M : Term) : ∀ (w : List Op) {c h : Nat} {N : Term}, Num Z c h N → ∀ d, Ends Z M (prog M w ⬝ N ⬝ d) (out w c) := by
  intro w
  induction w with
  | nil =>
    intro c h N hN d
    show ∃ N' h' k l, Num Z c h' N' ∧ Hd k (M ⬝ N ⬝ d) (on (M ⬝ N') l)
    exact ⟨N, h, 0, [d], hN, .refl _⟩
  | cons o w ih =>
    intro c h N hN d
    cases o with
    | add =>
      have h1 : Hd 4 (prog M (.add :: w) ⬝ N ⬝ d) (on (prog M w ⬝ un N ⬝ (S ⬝ N ⬝ un N)) [N ⬝ (S ⬝ N), d]) := add_rule (prog M w) N [d]
      exact Ends.pre h1 (ih (.unit hN) _)
    | take =>
      cases c with
      | zero =>
        obtain ⟨l, h1⟩ := take_zero (prog M w) hN d
        show ∃ N' h' k l, Num Z 0 h' N' ∧ Hd k (un (prog M w) ⬝ N ⬝ d) (on (Z ⬝ (S ⬝ prog M w ⬝ N')) l)
        exact ⟨N, h, _, l, hN, h1⟩
      | succ c =>
        obtain ⟨N', h', d', l, hN', h1⟩ := take_succ (prog M w) hN d
        exact Ends.pre (t := prog M (.take :: w) ⬝ N ⬝ d) h1 (ih hN' d')
/-- **TAKE AND ADD IN ANY ORDER.**  For every program `w`, every counter `N` of count `c` and every further argument `d`: if some take of `w` meets count 0 (`out w c = .inl rest`), the run comes to the bottom `Z` at the head, with first argument the handle `S (prog M rest) N'` on the rest of the program after that take, `N'` a counter of count 0.  Otherwise it comes to `M` at the head, with first argument a counter of the last count.  The number of steps `k` is not given: it depends on the handles in the counters. -/
theorem any_order (Z M : Term) (w : List Op) {c h : Nat} {N : Term} (hN : Num Z c h N) (d : Term) :
    (∀ rest, out w c = .inl rest → ∃ N' h' k l, Num Z 0 h' N' ∧ ∀ r, Hd k (on (prog M w ⬝ N ⬝ d) r) (on (Z ⬝ (S ⬝ prog M rest ⬝ N')) (l ++ r))) ∧
    (∀ c', out w c = .inr c' → ∃ N' h' k l, Num Z c' h' N' ∧ ∀ r, Hd k (on (prog M w ⬝ N ⬝ d) r) (on (M ⬝ N') (l ++ r))) := by
  have g := any_order_run Z M w hN d
  constructor
  · intro rest e
    rw [e] at g
    obtain ⟨N', h', k, l, hN', hk⟩ := g
    exact ⟨N', h', k, l, hN', fun r => over hk r⟩
  · intro c' e
    rw [e] at g
    obtain ⟨N', h', k, l, hN', hk⟩ := g
    exact ⟨N', h', k, l, hN', fun r => over hk r⟩
/-- **Not before, and which mark.**  With the marks `K` for `Z` and `I` for `M`.  If some take meets count 0, the run comes to `K` at the head, on the handle on the rest of the program; otherwise to `I` at the head, on a counter of the last count.  Every run from the start has at most that number `k` of steps, and before `k` the head is `S`: no mark is at the head earlier. -/
theorem any_order_first (w : List Op) {c h : Nat} {N : Term} (hN : Num K c h N) (d : Term) :
    (∀ rest, out w c = .inl rest → ∃ N' h' k l, Num K 0 h' N' ∧ Hd k (prog I w ⬝ N ⬝ d) (on (K ⬝ (S ⬝ prog I rest ⬝ N')) l) ∧
      ∀ {n : Nat} {v : Term}, Hd n (prog I w ⬝ N ⬝ d) v → n ≤ k ∧ (n < k → hdS v = true)) ∧
    (∀ c', out w c = .inr c' → ∃ N' h' k l, Num K c' h' N' ∧ Hd k (prog I w ⬝ N ⬝ d) (on (I ⬝ N') l) ∧
      ∀ {n : Nat} {v : Term}, Hd n (prog I w ⬝ N ⬝ d) v → n ≤ k ∧ (n < k → hdS v = true)) := by
  have g := any_order_run K I w hN d
  constructor
  · intro rest e
    rw [e] at g
    obtain ⟨N', h', k, l, hN', hk⟩ := g
    exact ⟨N', h', k, l, hN', hk, fun hv => first_at hk ((ReturnBase.hdS_eq _ _).trans rfl) hv⟩
  · intro c' e
    rw [e] at g
    obtain ⟨N', h', k, l, hN', hk⟩ := g
    exact ⟨N', h', k, l, hN', hk, fun hv => first_at hk ((ReturnBase.hdS_eq _ _).trans rfl) hv⟩
theorem er_prog (Z M : Term) : ∀ w, er Z M (prog I w) = prog M w
  | [] => rfl
  | .add :: w => by
    show S ⬝ (S ⬝ (S ⬝ (S ⬝ er Z M (prog I w)) ⬝ T3)) ⬝ S = _
    rw [er_prog Z M w]; rfl
  | .take :: w => by show T3 ⬝ (S ⬝ er Z M (prog I w)) = _; rw [er_prog Z M w]; rfl
/-- Counters on the mark `K` become counters on `Z`. -/
theorem Num.er (Z M : Term) {n h : Nat} {N : Term} (hN : Num K n h N) : Num Z n h (SelfStop.er Z M N) := by
  induction hN with
  | zero => exact .zero
  | unit _ ih => exact .unit ih
  | hand a _ ih => exact .hand (SelfStop.er Z M a) ih
/-- **The marked run is the run for any `Z`, `M`**: put `Z` for `K` and `M` for `I` everywhere; the same steps. -/
theorem any_order_image (Z M : Term) (w : List Op) (N d : Term) {n : Nat} {v : Term} (h : Hd n (prog I w ⬝ N ⬝ d) v) : Hd n (prog M w ⬝ er Z M N ⬝ er Z M d) (er Z M v) := by
  have h1 := er_hd (C := Z) M h
  have e1 : er Z M (prog I w ⬝ N ⬝ d) = er Z M (prog I w) ⬝ er Z M N ⬝ er Z M d := rfl
  rw [e1, er_prog] at h1
  exact h1

/-! ## The unit `en` with the walker `S S` and the state as an argument (§183) -/

/-- The entry that the walker `S S` leaves at a unit `en` on `q`, with the state `t`. -/
def jk (q t : Term) : Term := q ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (q ⬝ (S ⬝ S))) ⬝ t
theorem en_state_run (q t : Term) : ∃ e, Hd 10 (CounterTransfer.en ⬝ q ⬝ (S ⬝ S) ⬝ t) (on t [jk q t, q ⬝ (S ⬝ S) ⬝ t ⬝ jk q t, e]) := ⟨_, .of_runH rfl⟩
theorem cv_run (x J R : Term) : ∃ l, Hd 5 (LastingPair.cv x ⬝ J ⬝ R) (on R l) := ⟨[_, _, _], .of_runH rfl⟩
/-- **The state comes to the head** at a unit `en`, for all `q`, `t`: its first argument is `J = jk q t`, its second is the paused rest `q (S S) t J`, the walk on `q` with the same state. -/
theorem en_state (q t : Term) : ∃ e, ∀ r, Hd 10 (on (CounterTransfer.en ⬝ q ⬝ (S ⬝ S) ⬝ t) r) (on (t ⬝ jk q t ⬝ (q ⬝ (S ⬝ S) ⬝ t ⬝ jk q t)) (e :: r)) :=
  let ⟨e, h⟩ := en_state_run q t; ⟨e, fun r => over h r⟩
/-- **The state `cv x` resumes its second argument**, for all terms. -/
theorem cv_resumes (x J R : Term) : ∃ l, ∀ r, Hd 5 (on (LastingPair.cv x ⬝ J ⬝ R) r) (on R (l ++ r)) :=
  let ⟨l, h⟩ := cv_run x J R; ⟨l, fun r => over h r⟩
theorem B_add (q : Term) (a : Nat) : ∀ j, CounterTransfer.B (CounterTransfer.B q a) j = CounterTransfer.B q (a + j)
  | 0 => rfl
  | j + 1 => congrArg (CounterTransfer.en ⬝ ·) (B_add q a j)
/-- One unit: one call of the state, 15 steps, and the same walk on what is below. -/
theorem Sy.unit {σ x : Term} {R : Nat → Nat → Term → Term → Prop} (s : Sy σ (LastingPair.cv x) R) (q : Term) : ∃ l, R 1 15 (CounterTransfer.en ⬝ q ⬝ (S ⬝ S) ⬝ σ) (on (q ⬝ (S ⬝ S) ⬝ σ) l) := by
  obtain ⟨e, h1⟩ := en_state_run q σ
  obtain ⟨l, h2⟩ := cv_run x (jk q σ) (q ⬝ (S ⬝ S) ⬝ σ ⬝ jk q σ)
  have h3 : Hd 5 (on (LastingPair.cv x) [jk q σ, q ⬝ (S ⬝ S) ⬝ σ ⬝ jk q σ, e]) (on (q ⬝ (S ⬝ S) ⬝ σ) (jk q σ :: (l ++ [e]))) := SameCopy.over h2 [e]
  exact ⟨_, s.to (s.tr (s.hd h1) (s.tr (s.call _) (s.hd h3))) rfl rfl⟩
theorem Sy.baked {σ x : Term} {R : Nat → Nat → Term → Term → Prop} (s : Sy σ (LastingPair.cv x) R) (q₀ : Term) : ∀ b, ∃ l, R b (15 * b) (CounterTransfer.B q₀ b ⬝ (S ⬝ S) ⬝ σ) (on (q₀ ⬝ (S ⬝ S) ⬝ σ) l) := by
  intro b
  induction b with
  | zero => exact ⟨[], s.hd (.refl _)⟩
  | succ b ih =>
    obtain ⟨l₁, h1⟩ := s.unit (CounterTransfer.B q₀ b)
    obtain ⟨l₂, h2⟩ := ih
    exact ⟨l₂ ++ l₁, s.to (s.tr h1 (s.over h2 l₁)) (by omega) (by omega)⟩
theorem Sy.baked_at {σ x : Term} {R : Nat → Nat → Term → Term → Prop} (s : Sy σ (LastingPair.cv x) R) (q₀ : Term) (j b : Nat) : ∃ l,
    R j (10 + 15 * j) (CounterTransfer.B q₀ (b + 1 + j) ⬝ (S ⬝ S) ⬝ σ)
      (on σ (jk (CounterTransfer.B q₀ b) σ :: (CounterTransfer.B q₀ b ⬝ (S ⬝ S) ⬝ σ ⬝ jk (CounterTransfer.B q₀ b) σ) :: l)) := by
  obtain ⟨l₁, h1⟩ := s.baked (CounterTransfer.B q₀ (b + 1)) j
  rw [B_add] at h1
  obtain ⟨e, h2⟩ := en_state_run (CounterTransfer.B q₀ b) σ
  exact ⟨e :: l₁, s.to (s.tr h1 (s.hd (SameCopy.over h2 l₁))) (by omega) (by omega)⟩
/-- **THE WALK ON `en` WITH A STATE.**  `K` marks the state, given once as an argument after the walker `S S`; its text is `cv x`, for any `x`.  From `b` units on `q₀` the text is called exactly `b` times, and after exactly `15 b` steps `q₀` is at the head, on the walker and the state. -/
theorem baked (q₀ x : Term) (b : Nat) : ∃ l, ∀ r, Run (LastingPair.cv x) b (15 * b) (on (CounterTransfer.B q₀ b ⬝ (S ⬝ S) ⬝ K) r) (on (q₀ ⬝ (S ⬝ S) ⬝ K) (l ++ r)) :=
  let ⟨l, h⟩ := (sy_marks (LastingPair.cv x)).baked q₀ b; ⟨l, fun r => (sy_marks _).over h r⟩
/-- The same run with the text `cv x` itself as the state. -/
theorem baked_pure (q₀ x : Term) (b : Nat) : ∃ l, ∀ r, Hd (15 * b) (on (CounterTransfer.B q₀ b ⬝ (S ⬝ S) ⬝ LastingPair.cv x) r) (on (q₀ ⬝ (S ⬝ S) ⬝ LastingPair.cv x) (l ++ r)) :=
  let ⟨l, h⟩ := (sy_pure (LastingPair.cv x)).baked q₀ b; ⟨l, fun r => over h r⟩
/-- **AT EVERY CALL.**  Call `k` of the state comes after `k - 1` calls and `10 + 15 (k - 1)` steps; its first argument is `J = jk (B q₀ (b - k)) K` and its second is the paused rest `B q₀ (b - k) (S S) K J`, with the same `J`. -/
theorem baked_at (q₀ x : Term) {k b : Nat} (hk : 1 ≤ k) (hb : k ≤ b) : ∃ l, ∀ r, Run (LastingPair.cv x) (k - 1) (10 + 15 * (k - 1)) (on (CounterTransfer.B q₀ b ⬝ (S ⬝ S) ⬝ K) r)
    (on K (jk (CounterTransfer.B q₀ (b - k)) K :: (CounterTransfer.B q₀ (b - k) ⬝ (S ⬝ S) ⬝ K ⬝ jk (CounterTransfer.B q₀ (b - k)) K) :: (l ++ r))) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 + j := ⟨b - (j + 1), by omega⟩
  rw [show j + 1 - 1 = j by omega, show b' + 1 + j - (j + 1) = b' by omega]
  obtain ⟨l, h⟩ := (sy_marks (LastingPair.cv x)).baked_at q₀ j b'
  exact ⟨l, fun r => (sy_marks _).over h r⟩

/-! ## After the review: what determines a count, bounds for inert exits, images for arguments over `S` -/

theorem Num.inv {Z N : Term} {n h : Nat} (hN : Num Z n h N) : (n = 0 ∧ h = 0 ∧ N = Z) ∨ (∃ m k N₀, Num Z m k N₀ ∧ n = m + 1 ∧ h = 0 ∧ N = un N₀) ∨
    ∃ k N₀ a, Num Z n k N₀ ∧ h = k + 1 ∧ N = S ⬝ N₀ ⬝ a := by
  cases hN with
  | zero => exact .inl ⟨rfl, rfl, rfl⟩
  | unit h₀ => exact .inr (.inl ⟨_, _, _, h₀, rfl, rfl, rfl⟩)
  | hand a h₀ => exact .inr (.inr ⟨_, _, a, h₀, rfl, rfl⟩)
theorem Num.sz_le {Z N : Term} {n h : Nat} (hN : Num Z n h N) : sz Z ≤ sz N := by
  induction hN with
  | zero => exact Nat.le_refl _
  | @unit _ _ N₀ _ ih => have : sz (un N₀) = 5 + sz N₀ := (sizes N₀ S S S).2.1; omega
  | @hand _ _ N₀ a _ ih => have : sz (S ⬝ N₀ ⬝ a) = 1 + sz N₀ + sz a := rfl; omega
/-- A unit is a handle only as `S (S (S S)) (S N)`. -/
theorem un_hand {N₁ N₀ a : Term} (e : un N₁ = S ⬝ N₀ ⬝ a) : N₀ = S ⬝ (S ⬝ S) := by
  have e' : S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ N₁) = S ⬝ N₀ ⬝ a := e
  injection e' with e1 _
  injection e1 with _ e2
  exact e2.symm
theorem Num.not_sss {Z : Term} (hZ : Z ≠ S ⬝ (S ⬝ S)) {n h : Nat} : ¬ Num Z n h (S ⬝ (S ⬝ S)) := by
  intro hx
  rcases hx.inv with ⟨-, -, e⟩ | ⟨m, k, N₀, -, -, -, e⟩ | ⟨k, N₀, a, -, -, e⟩
  · exact hZ e.symm
  · have e' : S ⬝ (S ⬝ S) = S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ N₀) := e
    injection e' with e1 _
    cases e1
  · injection e with e1 _
    cases e1
/-- **The count is determined by the term**, and so is the number of handles, if the bottom is not `S (S S)`.  (In particular if the head of `Z` is not `S`.)  For `Z = S (S S)` it is false: `un N = S Z (S N)` is then also a handle on `Z`. -/
theorem Num.unique {Z : Term} (hZ : Z ≠ S ⬝ (S ⬝ S)) {N : Term} {n h : Nat} (hN : Num Z n h N) : ∀ {n' h' : Nat}, Num Z n' h' N → n = n' ∧ h = h' := by
  induction hN with
  | zero =>
    intro n' h' hb
    rcases hb.inv with ⟨e1, e2, -⟩ | ⟨m, k, N₀, h₀, -, -, e⟩ | ⟨k, N₀, a, h₀, -, e⟩
    · exact ⟨e1.symm, e2.symm⟩
    · have h1 := h₀.sz_le; have h2 : sz (un N₀) = 5 + sz N₀ := (sizes N₀ S S S).2.1; rw [← e] at h2; omega
    · have h1 := h₀.sz_le; have h2 : sz (S ⬝ N₀ ⬝ a) = 1 + sz N₀ + sz a := rfl; rw [← e] at h2; omega
  | @unit n₁ h₁ N₁ hN₁ ih =>
    intro n' h' hb
    rcases hb.inv with ⟨-, -, e⟩ | ⟨m, k, N₀, h₀, e1, e2, e⟩ | ⟨k, N₀, a, h₀, -, e⟩
    · have h1 := hN₁.sz_le; have h2 : sz (un N₁) = 5 + sz N₁ := (sizes N₁ S S S).2.1; rw [e] at h2; omega
    · have e' : S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ N₁) = S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ N₀) := e
      injection e' with _ e3
      injection e3 with _ e4
      subst e4
      exact ⟨by rw [e1, (ih h₀).1], e2.symm⟩
    · have := un_hand e; subst this; exact absurd h₀ (Num.not_sss hZ)
  | @hand n₁ h₁ N₁ a₁ hN₁ ih =>
    intro n' h' hb
    rcases hb.inv with ⟨-, -, e⟩ | ⟨m, k, N₀, h₀, -, -, e⟩ | ⟨k, N₀, a, h₀, e1, e⟩
    · have h1 := hN₁.sz_le; have h2 : sz (S ⬝ N₁ ⬝ a₁) = 1 + sz N₁ + sz a₁ := rfl; rw [e] at h2; omega
    · have := un_hand e.symm; subst this; exact absurd hN₁ (Num.not_sss hZ)
    · injection e with e2 _
      injection e2 with _ e3
      subst e3
      exact ⟨(ih h₀).1, by rw [e1, (ih h₀).2]⟩
/-- For the bottom `S (S S)` one term has two counts: `un Z` is a unit on `Z` and a handle on `Z`. -/
theorem Num.two_counts : Num (S ⬝ (S ⬝ S)) 1 0 (un (S ⬝ (S ⬝ S))) ∧ Num (S ⬝ (S ⬝ S)) 0 1 (un (S ⬝ (S ⬝ S))) := ⟨.unit .zero, .hand (S ⬝ (S ⬝ (S ⬝ S))) .zero⟩
/-- With the inert bottom `I` and `m < b` these are all the calls and all the steps of the walk: no marked run from the start has more. -/
theorem walk_all_lt (e z : Term) {b m : Nat} (hm : m < b) {q n : Nat} {v : Term} (h : Run sg q n (tw e b ⬝ st K I m ⬝ z) v) : q ≤ m ∧ n ≤ 9 * m + 4 := by
  obtain ⟨x, l, h1⟩ := (walk e I z).2 hm
  exact (h1 []).stuck ((ReturnBase.hdS_eq _ _).trans rfl) ((ReturnBase.hdK_eq _ _).trans rfl) h
/-- With the inert exit `I` in the place of `q₀` these are all the calls and all the steps: no marked run from the start has more. -/
theorem baked_all (x : Term) (b : Nat) {q n : Nat} {v : Term} (h : Run (LastingPair.cv x) q n (CounterTransfer.B I b ⬝ (S ⬝ S) ⬝ K) v) : q ≤ b ∧ n ≤ 15 * b := by
  obtain ⟨l, h1⟩ := baked I x b
  exact (h1 []).stuck ((ReturnBase.hdS_eq _ _).trans rfl) ((ReturnBase.hdK_eq _ _).trans rfl) h
/-- `cancel_image` for a further argument over `S`: it is not changed. -/
theorem cancel_image_pure (e k : Term) {z : Term} (hz : PureS z) {b m n : Nat} {v : Term} (h : Hd n (tw K b ⬝ tw I m ⬝ z) v) : Hd n (tw e b ⬝ tw k m ⬝ z) (er e k v) := by
  have h1 := cancel_image e k z h
  rwa [SelfStop.er_pure k hz] at h1
/-- `any_order_image` for a start counter of `c` units on the bottom, without handles, and a further argument over `S`. -/
theorem any_order_image_pure (Z M : Term) (w : List Op) (c : Nat) {d : Term} (hd : PureS d) {n : Nat} {v : Term} (h : Hd n (prog I w ⬝ tw K c ⬝ d) v) : Hd n (prog M w ⬝ tw Z c ⬝ d) (er Z M v) := by
  have h1 := any_order_image Z M w (tw K c) d h
  rwa [er_tw, SelfStop.er_pure M hd] at h1

/-! ## The loop with the program at the bottom (§192) -/

/-- The first visitor: it fires a counter `H` with a wrapper of `H` as the visitor. -/
def wv : Term := T3 ⬝ (S ⬝ S ⬝ S)
/-- **The text of the loop**: add, take, and then the visitor `wv`.  21 leaves. -/
def zt : Term := prog wv [.add, .take]
/-- **The counter that the text is called on**, at its call `k + 1`: empty, on the bottom `Z`, under `2 k + 1` wrappers `S S S ·` and handles. -/
def ct (Z : Term) : Nat → Term
  | 0 => S ⬝ S ⬝ S ⬝ Z
  | k + 1 => S ⬝ S ⬝ S ⬝ (S ⬝ ct Z k ⬝ (S ⬝ wv ⬝ un (ct Z k)))
/-- The visitor that is left as the argument of the handle in round `k + 1`. -/
def vt (Z : Term) (k : Nat) : Term := S ⬝ wv ⬝ un (ct Z k)
theorem ct_succ (Z : Term) (k : Nat) : ct Z (k + 1) = S ⬝ S ⬝ S ⬝ (S ⬝ ct Z k ⬝ vt Z k) := rfl
/-- `wv` calls `H` on `H` in a wrapper. -/
theorem wv_rule (H z : Term) (r : List Term) : Hd 4 (on (wv ⬝ H ⬝ z) r) (on (H ⬝ (S ⬝ S ⬝ S ⬝ H) ⬝ z ⬝ (S ⬝ S ⬝ S ⬝ H ⬝ (H ⬝ (S ⬝ S ⬝ S ⬝ H)) ⬝ z)) r) :=
  (Hd.of_runH rfl : Hd 4 (wv ⬝ H ⬝ z) _).apps r
/-- The wrapper gives every visitor to `H`. -/
theorem wrap_rule (H v : Term) (r : List Term) : Hd 2 (on (S ⬝ S ⬝ S ⬝ H ⬝ v) r) (on (H ⬝ v ⬝ (S ⬝ H ⬝ v)) r) :=
  (Hd.of_runH rfl : Hd 2 (S ⬝ S ⬝ S ⬝ H ⬝ v) _).apps r
theorem ct_fire_run (Z v : Term) : ∀ k, ∃ l, Hd (2 + 3 * k) (ct Z k ⬝ v) (on (Z ⬝ v) l)
  | 0 => ⟨[_], wrap_rule Z v []⟩
  | k + 1 => by
    obtain ⟨l, h1⟩ := ct_fire_run Z v k
    have h0 : Hd 3 (ct Z (k + 1) ⬝ v) (on (ct Z k ⬝ v) [vt Z k ⬝ v, S ⬝ (S ⬝ ct Z k ⬝ vt Z k) ⬝ v]) := .of_runH rfl
    exact ⟨_, (h0.trans (over h1 _)).cast (by omega)⟩
/-- **`ct Z k` is an empty counter on `Z`**: fired by any `v` it brings `Z` to the head with `v` as first argument, after exactly `2 + 3 k` steps. -/
theorem ct_fire (Z v : Term) (k : Nat) : ∃ l, ∀ r, Hd (2 + 3 * k) (on (ct Z k ⬝ v) r) (on (Z ⬝ v) (l ++ r)) :=
  let ⟨l, h⟩ := ct_fire_run Z v k; ⟨l, fun r => over h r⟩
/-- The text on any counter `C`: add, take, the unit calls the visitor, `wv` on the handle, the handle: `C` is fired with the next counter. -/
theorem round_rule (C : Term) : ∃ l, Hd 18 (zt ⬝ C) (on (C ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ C ⬝ (S ⬝ wv ⬝ un C)))) l) := ⟨[_, _, _, _, _, _, _], .of_runH rfl⟩
theorem round_run (Z : Term) (k : Nat) : ∃ l, Hd (20 + 3 * k) (zt ⬝ ct Z k) (on (Z ⬝ ct Z (k + 1)) l) := by
  obtain ⟨l₁, h1⟩ := round_rule (ct Z k)
  obtain ⟨l₂, h2⟩ := ct_fire_run Z (ct Z (k + 1)) k
  exact ⟨l₂ ++ l₁, (h1.trans (over h2 l₁)).cast (by omega)⟩
/-- **ONE ROUND**, for every bottom `Z`: the text, called on the counter `ct Z k`, brings `Z` to the head with first argument `ct Z (k + 1)`, after exactly `20 + 3 k` steps.  No further argument is needed. -/
theorem round (Z : Term) (k : Nat) : ∃ l, ∀ r, Hd (20 + 3 * k) (on (zt ⬝ ct Z k) r) (on (Z ⬝ ct Z (k + 1)) (l ++ r)) :=
  let ⟨l, h⟩ := round_run Z k; ⟨l, fun r => over h r⟩
/-- The number of steps up to call `n + 1`: `4`, and `20 + 3 k` more for round `k + 1`. -/
def lst : Nat → Nat
  | 0 => 4
  | n + 1 => lst n + (20 + 3 * n)
/-- `lst n = 4 + 20 n + 3 n (n - 1) / 2`, without the division. -/
theorem lst_eq : ∀ n, 2 * lst n = 8 + 40 * n + 3 * (n * (n - 1))
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have ih := lst_eq (n + 1)
    have e1 : (n + 1) * (n + 1 - 1) = n * n + n := by rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
    have e2 : (n + 2) * (n + 2 - 1) = n * n + 3 * n + 2 := by
      rw [show n + 2 - 1 = n + 1 from rfl, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    rw [e1] at ih
    rw [e2]
    show 2 * (lst (n + 1) + (20 + 3 * (n + 1))) = _
    omega
theorem Sy.loop {σ : Term} {R : Nat → Nat → Term → Term → Prop} (s : Sy σ zt R) (d : Term) : ∀ n, ∃ l, R n (lst n) (wv ⬝ σ ⬝ d) (on (σ ⬝ ct σ n) l)
  | 0 => ⟨[d, _], s.hd (wv_rule σ d [])⟩
  | n + 1 => by
    obtain ⟨l, h1⟩ := Sy.loop s d n
    obtain ⟨l₂, h2⟩ := round_run σ n
    exact ⟨l₂ ++ l, s.to (s.tr h1 (s.tr (s.call (ct σ n :: l)) (s.hd (SameCopy.over h2 l)))) rfl (by show lst n + (0 + (20 + 3 * n)) = lst n + (20 + 3 * n); omega)⟩
/-- **THE LOOP.**  `K` marks the bottom and `zt` is its text.  For every `n`, every `d` and all further arguments: in the run of `wv K d` the text is called exactly `n` times and then the mark is at the head again, with first argument the counter `ct K n`, after exactly `lst n` steps. -/
theorem loop (d : Term) (n : Nat) : ∃ l, ∀ r, Run zt n (lst n) (on (wv ⬝ K ⬝ d) r) (on (K ⬝ ct K n) (l ++ r)) :=
  let ⟨l, h⟩ := (sy_marks zt).loop d n; ⟨l, fun r => (sy_marks zt).over h r⟩
/-- The same with the text itself at the bottom: after `lst n` steps `zt` is at the head, called on `ct zt n`. -/
theorem loop_pure (d : Term) (n : Nat) : ∃ l, ∀ r, Hd (lst n) (on (wv ⬝ zt ⬝ d) r) (on (zt ⬝ ct zt n) (l ++ r)) :=
  let ⟨l, h⟩ := (sy_pure zt).loop d n; ⟨l, fun r => over h r⟩
/-- **THE LOOP DOES NOT END**: for every `n` there is a marked run from the start with `n + 1` calls of the text. -/
theorem loop_endless (d : Term) (n : Nat) : ∃ l, Run zt (n + 1) (lst n) (wv ⬝ K ⬝ d) (on (zt ⬝ ct K n) l) := by
  obtain ⟨l, h⟩ := loop d n
  have h1 := (h []).next ((ReturnBase.hdK_eq _ _).trans rfl)
  rw [unl_on] at h1
  exact ⟨l ++ [], h1⟩
/-- No marked run from the start ends at a term whose head is neither `S` nor the mark. -/
theorem loop_never (d : Term) {q m : Nat} {v : Term} (h : Run zt q m (wv ⬝ K ⬝ d) v) : hdS v = true ∨ hdK v = true := by
  cases hs : hdS v with
  | true => exact .inl rfl
  | false =>
    cases hk : hdK v with
    | true => exact .inr rfl
    | false =>
      obtain ⟨l, h1⟩ := loop_endless d q
      exact absurd (h.stuck hs hk h1).1 (Nat.not_succ_le_self q)
theorem wv_pure : PureS wv := .app (.app .S (.app .S (.app .S .S))) (.app (.app .S .S) .S)
theorem zt_pure : PureS zt :=
  .app (.app .S (.app .S (.app (.app .S (.app .S (.app (.app .S (.app .S (.app .S .S))) (.app .S wv_pure)))) (.app .S (.app .S (.app .S .S)))))) .S
/-- **The marked run is the run with the text at the bottom**: every marked run from `wv K d`, `d` over `S`, is a run of `wv zt d` with as many steps, if the text is put for the mark everywhere (and any `u` for `I`). -/
theorem loop_same {d : Term} (hd : PureS d) (u : Term) {q m : Nat} {v : Term} (h : Run zt q m (wv ⬝ K ⬝ d) v) : Hd m (wv ⬝ zt ⬝ d) (er zt u v) := by
  have h1 := h.er u zt_pure
  have e : er zt u (wv ⬝ K ⬝ d) = wv ⬝ zt ⬝ d := by
    show er zt u wv ⬝ zt ⬝ er zt u d = _
    rw [SelfStop.er_pure u wv_pure, SelfStop.er_pure u hd]
  rwa [e] at h1
/-- `wv` and `zt` are over `S`, of 7 and 21 leaves; and the start `wv K d`, `d` over `S`, holds the mark once. -/
theorem loop_closed : PureS wv ∧ PureS zt ∧ sz wv = 7 ∧ sz zt = 21 ∧ ∀ {d : Term}, PureS d → Race.nK (wv ⬝ K ⬝ d) = 1 :=
  ⟨wv_pure, zt_pure, rfl, rfl, fun hd => by
    show Race.nK wv + 1 + Race.nK _ = 1
    rw [StackTable.nK_pure wv_pure, StackTable.nK_pure hd]⟩

/-! ### After the review of the loop -/

/-- **The round in its parts**, for any counter `C`; `V = S wv (un C)` is the visitor and `H = S C V` the handle.  The text puts one unit on `C` (4 steps); the take fires `un C` with the visitor (4); the unit calls the visitor on the handle (4); the visitor gives the handle to `wv` (1); `wv` fires the handle with the handle in a wrapper (4); the handle gives the wrapped handle to `C` (1).  18 steps: `C` is fired with a wrapped handle on `C`. -/
theorem round_parts (C : Term) : ∃ l₁ l₂ l₃ l₄ l₅ l₆,
    Hd 4 (zt ⬝ C) (on (un wv ⬝ un C) l₁) ∧
    Hd 4 (on (un wv ⬝ un C) l₁) (on (un C ⬝ (S ⬝ wv ⬝ un C)) l₂) ∧
    Hd 4 (on (un C ⬝ (S ⬝ wv ⬝ un C)) l₂) (on (S ⬝ wv ⬝ un C ⬝ (S ⬝ C ⬝ (S ⬝ wv ⬝ un C))) l₃) ∧
    Hd 1 (on (S ⬝ wv ⬝ un C ⬝ (S ⬝ C ⬝ (S ⬝ wv ⬝ un C))) l₃) (on (wv ⬝ (S ⬝ C ⬝ (S ⬝ wv ⬝ un C))) l₄) ∧
    Hd 4 (on (wv ⬝ (S ⬝ C ⬝ (S ⬝ wv ⬝ un C))) l₄) (on (S ⬝ C ⬝ (S ⬝ wv ⬝ un C) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ C ⬝ (S ⬝ wv ⬝ un C)))) l₅) ∧
    Hd 1 (on (S ⬝ C ⬝ (S ⬝ wv ⬝ un C) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ C ⬝ (S ⬝ wv ⬝ un C)))) l₅) (on (C ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ C ⬝ (S ⬝ wv ⬝ un C)))) l₆) :=
  ⟨[_, _], [_, _, _], [_, _, _, _], [_, _, _, _, _], [_, _, _, _, _, _], [_, _, _, _, _, _, _],
    .of_runH rfl, .of_runH rfl, .of_runH rfl, .of_runH rfl, .of_runH rfl, .of_runH rfl⟩
/-- **Every arrival of the mark is one of `loop`**: a marked run from the start with `n` calls that ends with the mark at the head has exactly `lst n` steps. -/
theorem loop_at (d : Term) {n m : Nat} {v : Term} (h : Run zt n m (wv ⬝ K ⬝ d) v) (hk : hdK v = true) : m = lst n := by
  obtain ⟨l, h1⟩ := loop_endless d n
  obtain ⟨l', h2⟩ := loop d n
  exact Nat.le_antisymm (h.le h1 (Nat.lt_succ_self n)) ((h2 []).le (h.next hk) (Nat.lt_succ_self n))
/-- **The counter doubles in every round**: `ct Z k` has `2^k (sz Z + 20) - 17` leaves. -/
theorem ct_size (Z : Term) : ∀ k, sz (ct Z k) + 17 = 2 ^ k * (sz Z + 20)
  | 0 => by show 1 + 1 + 1 + sz Z + 17 = 2 ^ 0 * (sz Z + 20); omega
  | k + 1 => by
    have ih := ct_size Z k
    have e : sz (ct Z (k + 1)) = 2 * sz (ct Z k) + 17 := by
      show 1 + 1 + 1 + (1 + sz (ct Z k) + (1 + sz wv + sz (un (ct Z k)))) = _
      rw [(sizes (ct Z k) S S S).2.1, show sz wv = 7 from rfl]; omega
    rw [e, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, ← ih]
    omega
/-- The counter handed to the text at call `k + 1` holds `2^k` copies of the mark. -/
theorem ct_marks : ∀ k, Race.nK (ct K k) = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    have ih := ct_marks k
    have e : Race.nK (ct K (k + 1)) = 2 * Race.nK (ct K k) := by
      show 0 + 0 + 0 + (0 + Race.nK (ct K k) + (0 + Race.nK wv + (Race.nK T3 + (0 + Race.nK (ct K k))))) = _
      rw [StackTable.nK_pure wv_pure, show Race.nK T3 = 0 from rfl]; omega
    rw [e, ih, Nat.pow_succ, Nat.mul_comm]

/-! ## The countdown: the unit carries the way back (§208) -/

/-- **The unit that carries the text** `Z`, on `P`: 7 leaves besides `Z` and `P`. -/
def uz (Z P : Term) : Term := S ⬝ (T3 ⬝ (S ⬝ Z)) ⬝ (S ⬝ P)
/-- `k` such units on `M`. -/
def tz (Z M : Term) : Nat → Term
  | 0 => M
  | k + 1 => uz Z (tz Z M k)
/-- **The text of the countdown**: it fires its first argument `H` with the visitor `S S H`.  6 leaves. -/
def zc : Term := T3 ⬝ (S ⬝ S)
/-- The visitors of the countdown from `tz Z M k`: `vz Z M k i` is the visitor after call `i + 1`. -/
def vz (Z M : Term) (k : Nat) : Nat → Term
  | 0 => S ⬝ S ⬝ tz Z M k
  | i + 1 => S ⬝ S ⬝ (S ⬝ tz Z M (k - (i + 1)) ⬝ vz Z M k i)
/-- The unit gives the visitor the way back before the handle. -/
theorem uz_rule (Z P V : Term) (r : List Term) : Hd 5 (on (uz Z P ⬝ V) r) (on (V ⬝ (S ⬝ Z ⬝ V) ⬝ (S ⬝ P ⬝ V) ⬝ (S ⬝ Z ⬝ V ⬝ (V ⬝ (S ⬝ Z ⬝ V)) ⬝ (S ⬝ P ⬝ V))) r) :=
  (Hd.of_runH rfl : Hd 5 (uz Z P ⬝ V) _).apps r
/-- **The unit calls any text `Z` on the handle**, for every visitor `V` that applies its first argument to its second in `n` steps. -/
theorem uz_calls_gen {n : Nat} {V : Term} (hV : ∀ A B, ∃ l, Hd n (V ⬝ A ⬝ B) (on (A ⬝ B) l)) (Z P : Term) : ∃ l, ∀ r, Hd (5 + n + 1) (on (uz Z P ⬝ V) r) (on (Z ⬝ (S ⬝ P ⬝ V)) (l ++ r)) := by
  obtain ⟨l, h1⟩ := hV (S ⬝ Z ⬝ V) (S ⬝ P ⬝ V)
  have h0 := uz_rule Z P V []
  have h2 : Hd (5 + n + 1) (uz Z P ⬝ V) (on (Z ⬝ (S ⬝ P ⬝ V)) ((V ⬝ (S ⬝ P ⬝ V)) :: (l ++ [S ⬝ Z ⬝ V ⬝ (V ⬝ (S ⬝ Z ⬝ V)) ⬝ (S ⬝ P ⬝ V)]))) :=
    (h0.trans (over h1 [S ⬝ Z ⬝ V ⬝ (V ⬝ (S ⬝ Z ⬝ V)) ⬝ (S ⬝ P ⬝ V)])).trans (resume Z V (S ⬝ P ⬝ V) _)
  exact ⟨_, fun r => over h2 r⟩
/-- Every `S S w` is such a visitor, in 2 steps. -/
theorem ssw_applies (w A B : Term) : ∃ l, Hd 2 (S ⬝ S ⬝ w ⬝ A ⬝ B) (on (A ⬝ B) l) := ⟨[_], .of_runH rfl⟩
/-- **The unit calls the text on the handle**: for every `Z`, `P`, `w`, in exactly 8 steps. -/
theorem uz_calls (Z P w : Term) : ∃ l, ∀ r, Hd 8 (on (uz Z P ⬝ (S ⬝ S ⬝ w)) r) (on (Z ⬝ (S ⬝ P ⬝ (S ⬝ S ⬝ w))) (l ++ r)) :=
  uz_calls_gen (ssw_applies w) Z P
/-- The text fires `H` with the visitor `S S H`. -/
theorem zc_rule (H z : Term) (r : List Term) : Hd 4 (on (zc ⬝ H ⬝ z) r) (on (H ⬝ (S ⬝ S ⬝ H) ⬝ z ⬝ (S ⬝ S ⬝ H ⬝ (H ⬝ (S ⬝ S ⬝ H)) ⬝ z)) r) :=
  (Hd.of_runH rfl : Hd 4 (zc ⬝ H ⬝ z) _).apps r
/-- **The state is a counter that gets smaller**: a handle on a tower of `i + 1` units, fired by any visitor `S S w`, brings `Z` to the head on a handle on the tower of `i` units, in 9 steps; a handle on `M`, fired by any `v`, brings `M` to the head, in 1 step. -/
theorem tz_handle (Z M a w : Term) (i : Nat) : (∃ l, ∀ r, Hd 9 (on (S ⬝ tz Z M (i + 1) ⬝ a ⬝ (S ⬝ S ⬝ w)) r) (on (Z ⬝ (S ⬝ tz Z M i ⬝ (S ⬝ S ⬝ w))) (l ++ r))) ∧
    ∀ v r, Hd 1 (on (S ⬝ tz Z M 0 ⬝ a ⬝ v) r) (on (M ⬝ v ⬝ (a ⬝ v)) r) := by
  refine ⟨?_, fun v r => resume M a v r⟩
  have h : ∃ l, Hd 9 (S ⬝ uz Z (tz Z M i) ⬝ a ⬝ (S ⬝ S ⬝ w)) (on (Z ⬝ (S ⬝ tz Z M i ⬝ (S ⬝ S ⬝ w))) l) := ⟨[_, _, _, _], .of_runH rfl⟩
  exact h.elim fun l h => ⟨l, fun r => over h r⟩
/-- From the text on the whole tower to the next call. -/
theorem cd_first (σ P z : Term) : ∃ z' l, Hd 12 (zc ⬝ uz σ P ⬝ z) (on (σ ⬝ (S ⬝ P ⬝ (S ⬝ S ⬝ uz σ P)) ⬝ z') l) := ⟨_, [_, _, _, _], .of_runH rfl⟩
/-- **One round**: from the text on a handle on `uz σ P` to the next call, on a handle on `P`. -/
theorem cd_step (σ P V z : Term) : ∃ z' l, Hd 13 (zc ⬝ (S ⬝ uz σ P ⬝ V) ⬝ z) (on (σ ⬝ (S ⬝ P ⬝ (S ⬝ S ⬝ (S ⬝ uz σ P ⬝ V))) ⬝ z') l) := ⟨_, [_, _, _, _, _], .of_runH rfl⟩
/-- The last round: the handle on `M` brings `M` to the head. -/
theorem cd_last (M V z : Term) : ∃ l, Hd 5 (zc ⬝ (S ⬝ M ⬝ V) ⬝ z) (on (M ⬝ (S ⬝ S ⬝ (S ⬝ M ⬝ V))) l) := ⟨[_, _, _], .of_runH rfl⟩
theorem Sy.cd_at {σ : Term} {R : Nat → Nat → Term → Term → Prop} (s : Sy σ zc R) (M d : Term) (k : Nat) : ∀ j, j + 1 ≤ k → ∃ z l,
    R (j + 1) (12 + 13 * j) (σ ⬝ tz σ M k ⬝ d) (on (σ ⬝ (S ⬝ tz σ M (k - (j + 1)) ⬝ vz σ M k j) ⬝ z) l) := by
  intro j
  induction j with
  | zero =>
    intro hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', l, h1⟩ := cd_first σ (tz σ M k') d
    rw [show k' + 1 - (0 + 1) = k' by omega]
    exact ⟨z', l, s.to (s.tr (s.call [tz σ M (k' + 1), d]) (s.hd h1)) rfl rfl⟩
  | succ j ih =>
    intro hk
    obtain ⟨z, l, h0⟩ := ih (by omega)
    have e : k - (j + 1) = k - (j + 1 + 1) + 1 := by omega
    have ev : vz σ M k (j + 1) = S ⬝ S ⬝ (S ⬝ uz σ (tz σ M (k - (j + 1 + 1))) ⬝ vz σ M k j) := by
      show S ⬝ S ⬝ (S ⬝ tz σ M (k - (j + 1)) ⬝ vz σ M k j) = _
      rw [e]; rfl
    rw [e] at h0
    obtain ⟨z', l', h1⟩ := cd_step σ (tz σ M (k - (j + 1 + 1))) (vz σ M k j) z
    rw [ev]
    exact ⟨z', l' ++ l, s.to (s.tr h0 (s.tr (s.call ((S ⬝ uz σ (tz σ M (k - (j + 1 + 1))) ⬝ vz σ M k j) :: z :: l)) (s.hd (SameCopy.over h1 l)))) rfl (by omega)⟩
theorem Sy.cd {σ : Term} {R : Nat → Nat → Term → Term → Prop} (s : Sy σ zc R) (M d : Term) : ∀ k, ∃ l, R (k + 1) (13 * k + 4) (σ ⬝ tz σ M k ⬝ d) (on (M ⬝ vz σ M k k) l)
  | 0 => ⟨[d, _], s.to (s.tr (s.call [M, d]) (s.hd (zc_rule M d []))) rfl rfl⟩
  | k + 1 => by
    obtain ⟨z, l, h0⟩ := s.cd_at M d (k + 1) k (Nat.le_refl _)
    have ev : vz σ M (k + 1) (k + 1) = S ⬝ S ⬝ (S ⬝ M ⬝ vz σ M (k + 1) k) := by
      show S ⬝ S ⬝ (S ⬝ tz σ M (k + 1 - (k + 1)) ⬝ vz σ M (k + 1) k) = _
      rw [Nat.sub_self]; rfl
    rw [Nat.sub_self] at h0
    obtain ⟨l', h1⟩ := cd_last M (vz σ M (k + 1) k) z
    rw [ev]
    exact ⟨l' ++ l, s.to (s.tr h0 (s.tr (s.call ((S ⬝ M ⬝ vz σ M (k + 1) k) :: z :: l)) (s.hd (SameCopy.over h1 l)))) rfl (by omega)⟩
/-- **THE COUNTDOWN.**  `K` marks the text, at the head and in every unit; its text is `zc`.  For all `k`, `M`, `d` and further arguments: in the run of `K (tz K M k) d` the text is called exactly `k + 1` times and then `M` is at the head, after exactly `13 k + 4` steps; its first argument is `vz K M k k`, that is `S S` on the first argument of the last call. -/
theorem countdown (M d : Term) (k : Nat) : ∃ l, ∀ r, Run zc (k + 1) (13 * k + 4) (on (K ⬝ tz K M k ⬝ d) r) (on (M ⬝ vz K M k k) (l ++ r)) :=
  let ⟨l, h⟩ := (sy_marks zc).cd M d k; ⟨l, fun r => (sy_marks zc).over h r⟩
/-- **AT EVERY CALL.**  Call `j + 1`, `1 ≤ j ≤ k`, comes after `j` calls and exactly `12 + 13 (j - 1)` steps (the first call is the start itself); its first argument is the handle `S (tz K M (k - j)) (vz K M k (j - 1))`: the tower in the handle has ONE UNIT LESS at every call (the handle itself grows). -/
theorem countdown_at (M d : Term) {j k : Nat} (hj : 1 ≤ j) (hk : j ≤ k) : ∃ z l, ∀ r, Run zc j (12 + 13 * (j - 1)) (on (K ⬝ tz K M k ⬝ d) r)
    (on (K ⬝ (S ⬝ tz K M (k - j) ⬝ vz K M k (j - 1)) ⬝ z) (l ++ r)) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨z, l, h⟩ := (sy_marks zc).cd_at M d k i hk
  rw [show i + 1 - 1 = i by omega]
  exact ⟨z, l, fun r => (sy_marks zc).over h r⟩
/-- With the inert exit `I` these are all the calls and all the steps: no marked run from the start has more. -/
theorem countdown_all (d : Term) (k : Nat) {q n : Nat} {v : Term} (h : Run zc q n (K ⬝ tz K I k ⬝ d) v) : q ≤ k + 1 ∧ n ≤ 13 * k + 4 := by
  obtain ⟨l, h1⟩ := countdown I d k
  exact (h1 []).stuck ((ReturnBase.hdS_eq _ _).trans rfl) ((ReturnBase.hdK_eq _ _).trans rfl) h
/-- The same run with the text `zc` itself at the head and in every unit: the same number of steps. -/
theorem countdown_pure (M d : Term) (k : Nat) : ∃ l, ∀ r, Hd (13 * k + 4) (on (zc ⬝ tz zc M k ⬝ d) r) (on (M ⬝ vz zc M k k) (l ++ r)) :=
  let ⟨l, h⟩ := (sy_pure zc).cd M d k; ⟨l, fun r => over h r⟩
theorem zc_pure : PureS zc := .app (.app .S (.app .S (.app .S .S))) (.app .S .S)
theorem er_tz (u : Term) {M : Term} (hM : PureS M) : ∀ k, er zc u (tz K M k) = tz zc M k
  | 0 => SelfStop.er_pure u hM
  | k + 1 => by
    show S ⬝ (T3 ⬝ (S ⬝ zc)) ⬝ (S ⬝ er zc u (tz K M k)) = _
    rw [er_tz u hM k]; rfl
/-- **The marked run maps into the pure run** (this one direction), for `M`, `d` over `S`: every marked run from the start is a run of `zc (tz zc M k) d` with as many steps, the text put for the mark everywhere. -/
theorem countdown_same {M d : Term} (hM : PureS M) (hd : PureS d) (u : Term) (k : Nat) {q m : Nat} {v : Term} (h : Run zc q m (K ⬝ tz K M k ⬝ d) v) :
    Hd m (zc ⬝ tz zc M k ⬝ d) (er zc u v) := by
  have h1 := h.er u zc_pure
  have e : er zc u (K ⬝ tz K M k ⬝ d) = zc ⬝ tz zc M k ⬝ d := by
    show zc ⬝ er zc u (tz K M k) ⬝ er zc u d = _
    rw [er_tz u hM, SelfStop.er_pure u hd]
  rwa [e] at h1
theorem tz_marks {M : Term} (hM : PureS M) : ∀ k, Race.nK (tz K M k) = k
  | 0 => StackTable.nK_pure hM
  | k + 1 => by
    show 0 + (Race.nK T3 + (0 + 1)) + (0 + Race.nK (tz K M k)) = k + 1
    rw [tz_marks hM k, show Race.nK T3 = 0 from rfl]; omega
/-- `zc` is over `S`, of 6 leaves; a unit adds 7 leaves besides `Z` and `P`, and is over `S` if they are; the start `K (tz K M k) d` holds the mark `k + 1` times, for `M`, `d` over `S`. -/
theorem countdown_closed : PureS zc ∧ sz zc = 6 ∧ (∀ Z P : Term, sz (uz Z P) = 7 + sz Z + sz P) ∧ (∀ {Z P : Term}, PureS Z → PureS P → PureS (uz Z P)) ∧
    ∀ {M d : Term}, PureS M → PureS d → ∀ k, Race.nK (K ⬝ tz K M k ⬝ d) = k + 1 := by
  refine ⟨zc_pure, rfl, fun Z P => ?_, fun hZ hP => .app (.app .S (.app (.app .S (.app .S (.app .S .S))) (.app .S hZ))) (.app .S hP), @fun M d hM hd k => ?_⟩
  · show 1 + (sz T3 + (1 + sz Z)) + (1 + sz P) = _
    rw [show sz T3 = 4 from rfl]; omega
  · show 1 + Race.nK (tz K M k) + Race.nK d = k + 1
    rw [tz_marks hM k, StackTable.nK_pure hd]; omega

/-! ### After the review of the countdown -/

/-- **Every arrival of the mark is one of `countdown_at`**: a marked run from the start with `n ≤ k` calls that ends with the mark at the head has no step if `n = 0`, and exactly `12 + 13 (n - 1)` steps otherwise. -/
theorem countdown_at_all (M d : Term) {k n m : Nat} {v : Term} (hn : n ≤ k) (h : Run zc n m (K ⬝ tz K M k ⬝ d) v) (hk : hdK v = true) :
    (n = 0 → m = 0) ∧ (1 ≤ n → m = 12 + 13 * (n - 1)) := by
  constructor
  · intro e
    subst e
    have h0 : Run zc 1 0 (K ⬝ tz K M k ⬝ d) (unl zc (K ⬝ tz K M k ⬝ d)) := (Run.hd (.refl _)).next rfl
    exact Nat.le_antisymm (h.le h0 (Nat.lt_succ_self 0)) (Nat.zero_le m)
  · intro h1
    obtain ⟨z, l, h2⟩ := countdown_at M d h1 hn
    exact Nat.le_antisymm (h.le ((h2 []).next ((ReturnBase.hdK_eq _ _).trans rfl)) (Nat.lt_succ_self n)) ((h2 []).le (h.next hk) (Nat.lt_succ_self n))
/-- `countdown_all` for every exit `M` whose head is neither `S` nor the mark: these are all the calls and all the steps. -/
theorem countdown_all_gen {M : Term} (hs : hdS M = false) (hkM : hdK M = false) (d : Term) (k : Nat) {q n : Nat} {v : Term} (h : Run zc q n (K ⬝ tz K M k ⬝ d) v) :
    q ≤ k + 1 ∧ n ≤ 13 * k + 4 := by
  obtain ⟨l, h1⟩ := countdown M d k
  exact (h1 []).stuck ((ReturnBase.hdS_eq _ _).trans hs) ((ReturnBase.hdK_eq _ _).trans hkM) h
/-- For such an exit the mark is not at the head after more than `k` calls: `countdown_at_all` covers every arrival of the mark. -/
theorem countdown_no_more {M : Term} (hs : hdS M = false) (hkM : hdK M = false) (d : Term) (k : Nat) {n m : Nat} {v : Term} (h : Run zc n m (K ⬝ tz K M k ⬝ d) v) (hk : hdK v = true) : n ≤ k :=
  Nat.le_of_succ_le_succ (countdown_all_gen hs hkM d k (h.next hk)).1
/-- The run with the text itself is at the same place after the same number of steps: `zc` on the handle `S (tz zc M (k - j)) (vz zc M k (j - 1))`. -/
theorem countdown_at_pure (M d : Term) {j k : Nat} (hj : 1 ≤ j) (hk : j ≤ k) : ∃ z l, ∀ r, Hd (12 + 13 * (j - 1)) (on (zc ⬝ tz zc M k ⬝ d) r)
    (on (zc ⬝ (S ⬝ tz zc M (k - j) ⬝ vz zc M k (j - 1)) ⬝ z) (l ++ r)) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨z, l, h⟩ := (sy_pure zc).cd_at M d k i hk
  rw [show i + 1 - 1 = i by omega]
  exact ⟨z, l, fun r => over h r⟩
end PausedCounter
