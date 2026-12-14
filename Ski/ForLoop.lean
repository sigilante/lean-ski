import Ski.CopyRegress
import Ski.PausedCounter
open Term HnfS

/-!
# ForLoop: a counted loop over `W`-numerals with any body, and the passenger law

All runs are plain head runs (`ParityStack.Hd`), hand-built and pinned by `.of_runH rfl` with symbolic parameters.
`W x = S S x`; `Nm z n = W^n z` (`n` units on any bottom `z`); `b = S (S S) (S S)`, `P m = W^(m+1) b`.  PROVED:
`u_rule` (`W c X s` reaches `X s (c X s)` in 2 steps); `forloop` (for a BODY `X`, `s`, i.e. `X s Z e` calls `Z` on some
`e'` in `k` steps for ALL `Z`, `e`: `Nm z n X s e` reaches `z X s e'` in exactly `n (k + 2)` steps, for every bottom `z`)
and `forloopQ` (the same with a postcondition `Q` of every body call); the bodies `body_SS`, `body_clock`, `body_wrap`,
`body_num`, `body_rounds` (with `inner`, `inner_walk`, `inner_bottom`); the counts `count_SS`, `count_clock`, `rounds`,
`count_wrap`; `exit_stops`, `num_zero_exit`, `num_not_persist`; the two-argument stop `stop_shape`, `stop_shape_run`,
`stop_SZ` (with `no_step_to_S`, `no_step_to_SA`); the runs `b_run_s`, `w_run_s`, `level_S`, `b_level_S`; the closure
`zplus_run`, `swap`, `no_reentry`; and THE PASSENGER LAW (`passenger_law`, `body_passenger`, `no_const_inc`,
`no_W_body`), with the marked starts `start_inv`, `start_not_inv`, `no_inc`, `no_inc_call` and `pure_to_marked`.

What is not new.  `u_rule` is `DoubleLetter.base_rule` (also `RaceRound.SS_rule`).  A counted loop over `W`-numerals
with a FIXED body is `Register.two_letters`.  New here is `forloop`'s abstraction over any body `X`, any `s` and a
passenger at place 3, with exact cost `n (k + 2)` and any bottom.  In every `forloop`, `X` and `s` are re-supplied
unchanged at every level (`Z = c X s`): ALL loop state is in the passenger.

THE PASSENGER LAW (`passenger_law`, `body_passenger`).  The body hypothesis is for all `Z`; at `Z := K` the start
`X s K e` (`X s`, `e` K-free) satisfies `Inv tK (Cl tK e)`, so by `CopyRegress.class_law` the new passenger CONTAINS
`Z` (i.e. `K`) OR IS `e x₁ … xₘ` (`e`-headed).  Hence (`no_const_inc`, `no_W_body`) no `forloop` body with K-free `X s`
maps a K-free passenger `e ∉ {S, S S}` to `W e = S S e`, or to `A e` for a K-free constant `A` with `A e` not
`e`-headed.  `no_reentry`: a body that passes through `X s K e₁` at a positive step does not satisfy the hypothesis;
so the closure `X X Z` (the two-step reduct of `W c X X`, `zplus_run`) is not called by a `forloop` body.

SCOPE OF THE NO-GO STATEMENTS.  They use the body hypothesis at an inert bottom (`Z := K`, the inert atom in the
place of the counter object).  So they hold for bodies that work uniformly in the bottom, and they say nothing
against a loop whose body is required to work only over a fixed pure bottom.

WHAT THIS IS NOT.  No loop whose count changes: `forloop` has a step count fixed by `n`.  `exit_stops` says only that
the head is not `S` (no `Hd` step); `step?` still reduces a `K`-headed term with two arguments.  `stop_shape` is about
a WHOLE term `S A B`; uses of it on a head part `S A B` with further arguments are outside it.  No claim about
universality.

AFTER REVIEW.  All 26 theorems of the draft elaborate without `sorry`; axioms `propext` or `propext, Quot.sound`.
`u_rule` is `DoubleLetter.base_rule` (also `RaceRound.SS_rule`); the counted loop over `W`-numerals with a fixed body
is `Register.two_letters`; new here is `forloop`'s abstraction over any body `X`, any `s` and a passenger, with exact
cost `n (k + 2)`.  In every `forloop`, `X` and `s` are re-supplied unchanged at every level (`Z = c X s`): all state is
in the passenger; `num_not_persist` adds only that this body overwrites the passenger by `S N₀ Z` (body `W y`, `s` a
bare unit; counters with handles and other bodies are not covered).  `forloopQ`'s `Q` is a postcondition of every body
call (no `Q e` premise), not an invariant.  `exit_stops` says only that the head is not `S` (no `Hd` step); `step?`
still reduces a `K`-headed term with two arguments.  `stop_shape` is about a WHOLE term `S A B`, one step;
`stop_shape_run` about the last step of a run of at least one step.
THE PASSENGER LAW (`passenger_law`, `body_passenger`): the body hypothesis is for all `Z`; at `Z := K` the start
`X s K e` (`X s`, `e` K-free) satisfies `Inv tK (Cl tK e)`, so by `CopyRegress.class_law` the new passenger CONTAINS
`Z` OR IS `e x₁ … xₘ`.  Hence no `forloop` body with pure `X`, `s` maps a pure passenger `e ∉ {S, S S}` to
`W e = S S e`, or to `A e` for any clean constant `A` with `A e` not `e`-headed.  A body that passes through
`X s Z e₁` at a positive step does not satisfy the hypothesis either (at `Z := K`, by `first_at`): the closure
`X X Z` (the two-step reduct of `W c X X`) is not called by a `forloop` body.  The class law therefore DOES apply to
this shape; incrementing a counter (the counter object or a clean numeral passenger) needs a different loop theorem
whose step count is not fixed by `n`, or a passenger that holds the counter object.
-/

namespace ForLoop
open ParityReader (hdS hdK)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open PausedCounter (un Num)
open PassiveNoGo (Inv Cl Pre FR tK tK_app not_tK)
open FreeRound (hasK)
open WriteCompare (Occ)
open SelfStop (er er_step er_pure)

/-- The clock's start term. -/
def b : Term := S ⬝ (S ⬝ S) ⬝ (S ⬝ S)
/-- One unit. -/
def W (x : Term) : Term := S ⬝ S ⬝ x
/-- The tower `W^(n+1) b`. -/
def P : Nat → Term
  | 0 => W b
  | n + 1 => W (P n)
/-- `n` units on the bottom `z`. -/
def Nm (z : Term) : Nat → Term
  | 0 => z
  | n + 1 => W (Nm z n)

/-! ## The two runs with the last entry a variable -/

theorem b_run_s (p s : Term) : Hd 5 (b ⬝ p ⬝ s) (s ⬝ (p ⬝ W p ⬝ s) ⬝ (p ⬝ s ⬝ (p ⬝ W p ⬝ s))) := .of_runH rfl

theorem w_run_s (c y s : Term) : Hd 4 (W c ⬝ W y ⬝ s) (s ⬝ (c ⬝ W y ⬝ s) ⬝ (y ⬝ s ⬝ (c ⬝ W y ⬝ s))) := .of_runH rfl

/-- **The unit rule**: the second entry `X` is CALLED, on the last entry and on the rest of the walk.  (The same
statement as `DoubleLetter.base_rule`.) -/
theorem u_rule (c X s : Term) : Hd 2 (W c ⬝ X ⬝ s) (X ⬝ s ⬝ (c ⬝ X ⬝ s)) := .of_runH rfl

/-- With `s = S`: the entry `e` behind is handed to the rest of the walk as ITS next entry (place 3 again). -/
theorem level_S (c y e : Term) (r : List Term) :
    Hd 5 (on (W c ⬝ W y ⬝ S ⬝ e) r) (on (c ⬝ W y ⬝ S ⬝ e) ((y ⬝ S ⬝ (c ⬝ W y ⬝ S) ⬝ e) :: r)) :=
  (Hd.of_runH rfl : Hd 5 (W c ⬝ W y ⬝ S ⬝ e) (c ⬝ W y ⬝ S ⬝ e ⬝ (y ⬝ S ⬝ (c ⬝ W y ⬝ S) ⬝ e))).apps r

theorem b_level_S (p e : Term) (r : List Term) :
    Hd 6 (on (b ⬝ p ⬝ S ⬝ e) r) (on (p ⬝ W p ⬝ S ⬝ e) ((p ⬝ S ⬝ (p ⬝ W p ⬝ S) ⬝ e) :: r)) :=
  (Hd.of_runH rfl : Hd 6 (b ⬝ p ⬝ S ⬝ e) (p ⬝ W p ⬝ S ⬝ e ⬝ (p ⬝ S ⬝ (p ⬝ W p ⬝ S) ⬝ e))).apps r

/-! ## The counted loop -/

theorem hdS_on (t : Term) : ∀ l : List Term, hdS (on t l) = hdS t
  | [] => rfl
  | x :: l => hdS_on (t ⬝ x) l

/-- **THE COUNTED LOOP, with a postcondition of the passenger.**  A BODY is a pair `X`, `s` such that `X s Z e` calls
`Z` on some `e'` with `Q e'`, in `k` steps, for all `Z`, `e`.  Then `n + 1` units on ANY bottom `z`, applied to `X`,
`s`, `e`, bring `z` to the head on `X`, `s` and a passenger `e'` with `Q e'`, after exactly `(n + 1) (k + 2)` steps.
`Q` is a postcondition of every body call (there is no premise `Q e`): it is not an invariant. -/
theorem forloopQ {X s : Term} {k : Nat} {Q : Term → Prop}
    (body : ∀ Z e, ∃ e' l, Q e' ∧ ∀ r, Hd k (on (X ⬝ s ⬝ Z ⬝ e) r) (on (Z ⬝ e') (l ++ r))) (z : Term) :
    ∀ n e, ∃ e' l, Q e' ∧ ∀ r, Hd ((n + 1) * (k + 2)) (on (Nm z (n + 1) ⬝ X ⬝ s ⬝ e) r) (on (z ⬝ X ⬝ s ⬝ e') (l ++ r))
  | 0, e => by
    obtain ⟨e1, l1, q1, h1⟩ := body (z ⬝ X ⬝ s) e
    refine ⟨e1, l1, q1, fun r => ?_⟩
    have h0 : Hd 2 (on (Nm z 1 ⬝ X ⬝ s ⬝ e) r) (on (X ⬝ s ⬝ (z ⬝ X ⬝ s) ⬝ e) r) := (u_rule z X s).apps (e :: r)
    exact (h0.trans (h1 r)).cast (by omega)
  | n + 1, e => by
    obtain ⟨e1, l1, _, h1⟩ := body (Nm z (n + 1) ⬝ X ⬝ s) e
    obtain ⟨e2, l2, q2, h2⟩ := forloopQ body z n e1
    refine ⟨e2, l2 ++ l1, q2, fun r => ?_⟩
    have h0 : Hd 2 (on (Nm z (n + 2) ⬝ X ⬝ s ⬝ e) r) (on (X ⬝ s ⬝ (Nm z (n + 1) ⬝ X ⬝ s) ⬝ e) r) :=
      (u_rule (Nm z (n + 1)) X s).apps (e :: r)
    have h := (h0.trans (h1 r)).trans (h2 (l1 ++ r))
    rw [List.append_assoc]
    exact h.cast (by rw [Nat.succ_mul (n + 1) (k + 2)]; omega)

/-- **THE COUNTED LOOP** for every `n`: `Nm z n X s e` reaches `z X s e'` in exactly `n (k + 2)` steps; the junk `l`
stands behind `e'`. -/
theorem forloop {X s : Term} {k : Nat}
    (body : ∀ Z e, ∃ e' l, ∀ r, Hd k (on (X ⬝ s ⬝ Z ⬝ e) r) (on (Z ⬝ e') (l ++ r))) (z : Term) :
    ∀ n e, ∃ e' l, ∀ r, Hd (n * (k + 2)) (on (Nm z n ⬝ X ⬝ s ⬝ e) r) (on (z ⬝ X ⬝ s ⬝ e') (l ++ r))
  | 0, e => ⟨e, [], fun r => by rw [Nat.zero_mul]; exact .refl _⟩
  | n + 1, e => by
    obtain ⟨e', l, -, h⟩ := forloopQ (Q := fun _ => True)
      (fun Z e => let ⟨e', l, h⟩ := body Z e; ⟨e', l, trivial, h⟩) z n e
    exact ⟨e', l, h⟩

/-! ## Bodies (each one run, symbolic) -/

/-- The bare body `X = S S`, ANY `s`: 2 steps, the passenger unchanged. -/
theorem body_SS (s Z e : Term) : Hd 2 (S ⬝ S ⬝ s ⬝ Z ⬝ e) (on (Z ⬝ e) [s ⬝ Z ⬝ e]) := .of_runH rfl

/-- The clock's body `X = W y`, `s = S`: 3 steps, the passenger unchanged. -/
theorem body_clock (y Z e : Term) : Hd 3 (W y ⬝ S ⬝ Z ⬝ e) (on (Z ⬝ e) [y ⬝ S ⬝ Z ⬝ e]) := .of_runH rfl

/-- A body that CHANGES the passenger: `X = S (S S)`, `s = S`: `e ↦ Z (S Z) e`, 4 steps. -/
theorem body_wrap (Z e : Term) :
    Hd 4 (S ⬝ (S ⬝ S) ⬝ S ⬝ Z ⬝ e) (on (Z ⬝ (Z ⬝ (S ⬝ Z) ⬝ e)) [e ⬝ (Z ⬝ (S ⬝ Z) ⬝ e)]) := .of_runH rfl

/-- `s` a unit `un N₀` (a counter): the unit is fired by the rest `Z` of the walk; the handle `S N₀ Z` (one unit
less) lands at the PASSENGER place; the old passenger is 3 places further back; `Z` still holds `un N₀`. -/
theorem body_num (y N₀ Z e : Term) :
    Hd 6 (W y ⬝ un N₀ ⬝ Z ⬝ e) (on (Z ⬝ (S ⬝ N₀ ⬝ Z))
      [y ⬝ un N₀ ⬝ Z, S ⬝ N₀ ⬝ Z ⬝ (Z ⬝ (S ⬝ N₀ ⬝ Z)) ⬝ (y ⬝ un N₀ ⬝ Z), e]) := .of_runH rfl

/-- `s = S S`: one level of the walk DOWN THE SECOND ENTRY; `Z` and the passenger stay. -/
theorem inner (y Z e : Term) :
    Hd 4 (W y ⬝ (S ⬝ S) ⬝ Z ⬝ e) (on (y ⬝ (S ⬝ S) ⬝ Z ⬝ e) [Z ⬝ (y ⬝ (S ⬝ S) ⬝ Z) ⬝ e]) := .of_runH rfl

theorem inner_walk (Z e : Term) : ∀ m, ∃ l, l.length = m + 1 ∧
    ∀ r, Hd (4 * (m + 1)) (on (P m ⬝ (S ⬝ S) ⬝ Z ⬝ e) r) (on (b ⬝ (S ⬝ S) ⬝ Z ⬝ e) (l ++ r))
  | 0 => ⟨[_], rfl, fun r => over (inner b Z e) r⟩
  | m + 1 => by
    obtain ⟨l, hl, h⟩ := inner_walk Z e m
    refine ⟨l ++ [Z ⬝ (P m ⬝ (S ⬝ S) ⬝ Z) ⬝ e], by rw [List.length_append, hl]; rfl, fun r => ?_⟩
    have h0 := over (inner (P m) Z e) r
    rw [List.append_assoc]
    exact (h0.trans (h _)).cast (by omega)

/-- The bottom of the second entry calls `Z` on a NEW passenger. -/
theorem inner_bottom (Z e : Term) :
    Hd 5 (b ⬝ (S ⬝ S) ⬝ Z ⬝ e) (on (Z ⬝ (S ⬝ S ⬝ W (S ⬝ S) ⬝ Z)) [S ⬝ S ⬝ Z ⬝ (S ⬝ S ⬝ W (S ⬝ S) ⬝ Z), e]) :=
  .of_runH rfl

/-- The body `X = P m`, `s = S S`: a walk of `m + 1` levels and a bottom call; `4 m + 9` steps. -/
theorem body_rounds (m : Nat) (Z e : Term) :
    ∃ e' l, ∀ r, Hd (4 * (m + 1) + 5) (on (P m ⬝ (S ⬝ S) ⬝ Z ⬝ e) r) (on (Z ⬝ e') (l ++ r)) := by
  obtain ⟨l, -, h⟩ := inner_walk Z e m
  refine ⟨S ⬝ S ⬝ W (S ⬝ S) ⬝ Z, [S ⬝ S ⬝ Z ⬝ (S ⬝ S ⬝ W (S ⬝ S) ⬝ Z), e] ++ l, fun r => ?_⟩
  rw [List.append_assoc]
  exact (h r).trans (over (inner_bottom Z e) (l ++ r))

/-! ## The counted loops with exit (the exit mark `K` is the bottom of the count) -/

/-- **COUNTDOWN, bare**: `n` units on `K`, on `S S`, ANY `s` and ANY `e`: `K` at the head after exactly `4 n` steps,
on `S S`, `s` and the SAME `e`. -/
theorem count_SS (s e : Term) (n : Nat) :
    ∃ l, ∀ r, Hd (n * 4) (on (Nm K n ⬝ (S ⬝ S) ⬝ s ⬝ e) r) (on (K ⬝ (S ⬝ S) ⬝ s ⬝ e) (l ++ r)) := by
  induction n with
  | zero => exact ⟨[], fun r => by rw [Nat.zero_mul]; exact .refl _⟩
  | succ n ih =>
    obtain ⟨l, h⟩ := ih
    refine ⟨l ++ [s ⬝ (Nm K n ⬝ (S ⬝ S) ⬝ s) ⬝ e], fun r => ?_⟩
    have h0 : Hd 2 (on (Nm K (n + 1) ⬝ (S ⬝ S) ⬝ s ⬝ e) r) (on (S ⬝ S ⬝ s ⬝ (Nm K n ⬝ (S ⬝ S) ⬝ s) ⬝ e) r) :=
      (u_rule (Nm K n) (S ⬝ S) s).apps (e :: r)
    have h1 := over (body_SS s (Nm K n ⬝ (S ⬝ S) ⬝ s) e) r
    rw [List.append_assoc]
    exact ((h0.trans h1).trans (h _)).cast (by rw [Nat.succ_mul]; omega)

/-- **THE CLOCK'S WALK WITHOUT THE REGROW**: `n` units on `K`, on the clock's entries `W y`, `S` and a passenger:
`K` at the head after exactly `5 n` steps, the SAME passenger at place 3. -/
theorem count_clock (y e : Term) (n : Nat) :
    ∃ l, ∀ r, Hd (n * 5) (on (Nm K n ⬝ W y ⬝ S ⬝ e) r) (on (K ⬝ W y ⬝ S ⬝ e) (l ++ r)) := by
  induction n with
  | zero => exact ⟨[], fun r => by rw [Nat.zero_mul]; exact .refl _⟩
  | succ n ih =>
    obtain ⟨l, h⟩ := ih
    refine ⟨l ++ [y ⬝ S ⬝ (Nm K n ⬝ W y ⬝ S) ⬝ e], fun r => ?_⟩
    have h0 := level_S (Nm K n) y e r
    rw [List.append_assoc]
    exact (h0.trans (h _)).cast (by rw [Nat.succ_mul]; omega)

/-- **ROUNDS**: `n` units on `K`, on the tower `P m` and `s = S S`: `n` rounds, each a walk down the `m + 1` units
of `P m` and a bottom call; `K` at the head after exactly `n (4 m + 11)` steps. -/
theorem rounds (m n : Nat) (e : Term) :
    ∃ e' l, ∀ r, Hd (n * (4 * (m + 1) + 5 + 2)) (on (Nm K n ⬝ P m ⬝ (S ⬝ S) ⬝ e) r)
      (on (K ⬝ P m ⬝ (S ⬝ S) ⬝ e') (l ++ r)) :=
  forloop (body_rounds m) K n e

/-- The passenger-changing body, counted. -/
theorem count_wrap (n : Nat) (e : Term) :
    ∃ e' l, ∀ r, Hd (n * (4 + 2)) (on (Nm K n ⬝ (S ⬝ (S ⬝ S)) ⬝ S ⬝ e) r)
      (on (K ⬝ (S ⬝ (S ⬝ S)) ⬝ S ⬝ e') (l ++ r)) :=
  forloop (fun Z e => ⟨_, _, fun r => over (body_wrap Z e) r⟩) K n e

/-- At the arrival the head is the mark, not `S`: no `Hd` step.  (Only that: `step?` still reduces a `K`-headed term
with two arguments.) -/
theorem exit_stops (t : Term) (l : List Term) : hdS (on (K ⬝ t) l) = false := hdS_on _ l

/-! ## The last entry a counter -/

/-- An EMPTY counter as last entry: the exit `Z0` is at the head at the FIRST level, on the rest of the walk (one
level, `4 + h` steps; not a loop theorem). -/
theorem num_zero_exit {Z0 N : Term} {h : Nat} (hN : Num Z0 0 h N) (c y : Term) :
    ∃ l, ∀ r, Hd (4 + h) (on (W c ⬝ W y ⬝ N) r) (on (Z0 ⬝ (c ⬝ W y ⬝ N)) (l ++ r)) := by
  obtain ⟨l, h1⟩ := PausedCounter.fire_zero hN (c ⬝ W y ⬝ N)
  refine ⟨l ++ [y ⬝ N ⬝ (c ⬝ W y ⬝ N)], fun r => ?_⟩
  have h0 : Hd 4 (on (W c ⬝ W y ⬝ N) r) (on (N ⬝ (c ⬝ W y ⬝ N)) ((y ⬝ N ⬝ (c ⬝ W y ⬝ N)) :: r)) :=
    (w_run_s c y N).apps r
  rw [List.append_assoc]
  exact h0.trans (h1 _)

/-- **The passenger is overwritten.**  Body `W y`, last entry `un N₀` with `N₀` a counter of count `c` (no handles in
`un N₀`): after ANY number `n + 1` of levels the bottom `z` is at the head, the last entry is still `un N₀` (as in
every `forloop`), and the passenger is a counter of count exactly `c`: each level overwrites it by `S N₀ Z`.  Not
covered: a last entry that is a counter with handles, other bodies. -/
theorem num_not_persist {Z0 N₀ : Term} {c h : Nat} (hN : Num Z0 c h N₀) (y z e : Term) (n : Nat) :
    ∃ e' l, Num Z0 c (h + 1) e' ∧
      ∀ r, Hd ((n + 1) * (6 + 2)) (on (Nm z (n + 1) ⬝ W y ⬝ un N₀ ⬝ e) r) (on (z ⬝ W y ⬝ un N₀ ⬝ e') (l ++ r)) :=
  forloopQ (Q := fun e' => Num Z0 c (h + 1) e')
    (fun Z e => ⟨S ⬝ N₀ ⬝ Z, _, .hand Z hN, fun r => over (body_num y N₀ Z e) r⟩) z n e

/-! ## The shape of a two-argument stop reached by a step -/

theorem no_step_to_S {g : Term} (hs : hdS g = true) : step? g ≠ some S := by
  intro h
  cases g with
  | S => simp [step?] at h
  | K => simp [hdS] at hs
  | I => simp [hdS] at hs
  | app f x =>
    simp only [step?] at h
    cases hf : step? f with
    | some f' => rw [hf] at h; simp at h
    | none =>
      rw [hf] at h
      cases f with
      | S => simp at h
      | K => simp [hdS] at hs
      | I => simp [hdS] at hs
      | app f1 y =>
        cases f1 with
        | S => simp at h
        | K => simp [hdS] at hs
        | I => simp [hdS] at hs
        | app f2 w =>
          cases f2 with
          | S => simp at h
          | K => simp at h
          | I => simp at h
          | app f3 v => simp at h

theorem no_step_to_SA {f : Term} (A : Term) (hs : hdS f = true) : step? f ≠ some (S ⬝ A) := by
  intro h
  cases f with
  | S => simp [step?] at h
  | K => simp [hdS] at hs
  | I => simp [hdS] at hs
  | app g y =>
    simp only [step?] at h
    cases hg : step? g with
    | some g' =>
      rw [hg] at h
      simp at h
      exact no_step_to_S (g := g) hs (by rw [hg, h.1])
    | none =>
      rw [hg] at h
      cases g with
      | S => simp at h
      | K => simp [hdS] at hs
      | I => simp [hdS] at hs
      | app g1 w =>
        cases g1 with
        | S => simp at h
        | K => simp [hdS] at hs
        | I => simp [hdS] at hs
        | app g2 v =>
          cases g2 with
          | S => simp at h
          | K => simp at h
          | I => simp at h
          | app g3 u => simp at h

/-- **A WHOLE TERM `S A B` REACHED BY A HEAD STEP IS MADE FROM `S S u A`**: if one head step of a term with head `S`
gives exactly `S A B`, the term was `S S u A` and `B = u A`.  (About the whole term, not a head part.) -/
theorem stop_shape {t A B : Term} (hs : hdS t = true) (h : step? t = some (S ⬝ A ⬝ B)) :
    ∃ u, t = S ⬝ S ⬝ u ⬝ A ∧ B = u ⬝ A := by
  cases t with
  | S => simp [step?] at h
  | K => simp [hdS] at hs
  | I => simp [hdS] at hs
  | app f x =>
    simp only [step?] at h
    cases hf : step? f with
    | some f' =>
      rw [hf] at h
      simp at h
      exact absurd (by rw [hf, h.1]) (no_step_to_SA (f := f) A hs)
    | none =>
      rw [hf] at h
      cases f with
      | S => simp at h
      | K => simp [hdS] at hs
      | I => simp [hdS] at hs
      | app f1 y =>
        cases f1 with
        | S => simp at h
        | K => simp [hdS] at hs
        | I => simp [hdS] at hs
        | app f2 w =>
          cases f2 with
          | S =>
            simp at h
            obtain ⟨⟨h1, h2⟩, h3⟩ := h
            subst h1; subst h2; subst h3
            exact ⟨y, rfl, rfl⟩
          | K => simp at h
          | I => simp at h
          | app f3 v => simp at h

/-- The same for a run of at least one step: the LAST step into a whole term `S A B`. -/
theorem stop_shape_run {n : Nat} {t A B : Term} (h : Hd (n + 1) t (S ⬝ A ⬝ B)) :
    ∃ u, Hd n t (S ⬝ S ⬝ u ⬝ A) ∧ B = u ⬝ A := by
  induction n generalizing t with
  | zero =>
    cases h with
    | step h1 hs h' =>
      cases h'
      obtain ⟨u, e1, e2⟩ := stop_shape hs h1
      exact ⟨u, e1 ▸ .refl _, e2⟩
  | succ n ih =>
    cases h with
    | step h1 hs h' =>
      obtain ⟨u, h2, e2⟩ := ih h'
      exact ⟨u, .step h1 hs h2, e2⟩

/-- If a run of at least one step ends at the whole term `S A (S Z)`, then `A = Z`. -/
theorem stop_SZ {n : Nat} {t A Z : Term} (h : Hd (n + 1) t (S ⬝ A ⬝ (S ⬝ Z))) : A = Z := by
  obtain ⟨u, -, e⟩ := stop_shape_run h
  injection e with e1 e2
  exact e2.symm

/-! ## The closure `X X Z`, and no re-entry -/

/-- The closure `X X (Nm z n X X)` (the two-step reduct of the successor `W (Nm z n) X X`, by `u_rule`) on `e`
reaches `z X X e'` in exactly `k + n (k + 2)` steps. -/
theorem zplus_run {X : Term} {k : Nat}
    (body : ∀ Z e, ∃ e' l, ∀ r, Hd k (on (X ⬝ X ⬝ Z ⬝ e) r) (on (Z ⬝ e') (l ++ r))) (z : Term) (n : Nat) (e : Term) :
    ∃ e' l, ∀ r, Hd (k + n * (k + 2)) (on (X ⬝ X ⬝ (Nm z n ⬝ X ⬝ X) ⬝ e) r) (on (z ⬝ X ⬝ X ⬝ e') (l ++ r)) := by
  obtain ⟨e1, l1, h1⟩ := body (Nm z n ⬝ X ⬝ X) e
  obtain ⟨e2, l2, h2⟩ := forloop body z n e1
  refine ⟨e2, l2 ++ l1, fun r => ?_⟩
  rw [List.append_assoc]
  exact (h1 r).trans (h2 (l1 ++ r))

/-- **No re-entry.**  For a body satisfying the `forloop` hypothesis there is no run of positive length from
`X s K e` to `on (X s K e₁) l₁`. -/
theorem no_reentry {X s : Term} {k : Nat}
    (body : ∀ Z e, ∃ e' l, ∀ r, Hd k (on (X ⬝ s ⬝ Z ⬝ e) r) (on (Z ⬝ e') (l ++ r)))
    (e : Term) {j : Nat} (hj : 0 < j) {e₁ : Term} {l₁ : List Term}
    (h : Hd j (X ⬝ s ⬝ K ⬝ e) (on (X ⬝ s ⬝ K ⬝ e₁) l₁)) : False := by
  obtain ⟨e', l, h0⟩ := body K e
  obtain ⟨e'', l', h1⟩ := body K e₁
  have hA : Hd k (X ⬝ s ⬝ K ⬝ e) (on (K ⬝ e') l) := by simpa using h0 []
  have hB := h.trans (h1 l₁)
  have := (PausedCounter.first_at hA (by rw [hdS_on]; rfl) hB).1
  omega

/-- A numeral passenger on `X X Z`: `W c X X Z` reaches `X X (c X X) Z` in 2 steps. -/
theorem swap (c X Z : Term) : Hd 2 (W c ⬝ X ⬝ X ⬝ Z) (X ⬝ X ⬝ (c ⬝ X ⬝ X) ⬝ Z) := (u_rule c X X).apps [Z]

/-! ## The marked starts (`Inv` of `PassiveNoGo`, stored copies `K`) -/

section inv
variable {σ : Term}
theorem node {a b : Term} (ha : Inv tK (Cl tK σ) a) (hb : Inv tK (Cl tK σ) b)
    (h : hasK a = false ∨ hasK b = true ∨ Pre σ b) : Inv tK (Cl tK σ) (a ⬝ b) := by
  refine ⟨ha, hb, fun c t => ?_⟩
  rcases h with h | h | h
  · exact not_tK h t
  · exact c.1 h
  · exact c.2 h
theorem clean {a : Term} (h : hasK a = false) : Inv tK (Cl tK σ) a :=
  PassiveNoGo.inv_clean tK_app (not_tK h)
theorem cl_app {a b : Term} (ha : hasK a = false) (hb : hasK b = false) : hasK (a ⬝ b) = false := by
  show (hasK a || hasK b) = false; rw [ha, hb]; rfl
end inv

theorem Nm_clean {z : Term} (hz : hasK z = false) : ∀ n, hasK (Nm z n) = false
  | 0 => hz
  | n + 1 => cl_app (cl_app rfl rfl) (Nm_clean hz n)

/-- With the program marked (`X ↦ K`, `s := X`): the start `Nm z n K K e` (`z`, `e` K-free) is `Inv` for `σ := e`. -/
theorem start_inv {z e : Term} (hz : hasK z = false) (he : hasK e = false) (n : Nat) :
    Inv tK (Cl tK e) (Nm z n ⬝ K ⬝ K ⬝ e) :=
  node (node (node (clean (Nm_clean hz n)) trivial (.inl (Nm_clean hz n))) trivial (.inr (.inl rfl)))
    (clean he) (.inr (.inr .refl))

theorem not_pre_inc {e : Term} (h1 : e ≠ S) (h2 : e ≠ S ⬝ S) : ¬ Pre e (S ⬝ S ⬝ e) := by
  intro p
  cases p with
  | app _ p =>
    cases p with
    | refl => exact h2 rfl
    | app _ p =>
      cases p with
      | refl => exact h1 rfl

/-- From the marked start, with `z`, `e` K-free and `e ∉ {S, S S}`: no node `f ⬝ (S S e)` with `f` containing `K`,
anywhere along `FR` (head runs and liberal firings). -/
theorem no_inc {z e : Term} (hz : hasK z = false) (he : hasK e = false) (h1 : e ≠ S) (h2 : e ≠ S ⬝ S) (n : Nat)
    {v f : Term} (h : FR tK (Nm z n ⬝ K ⬝ K ⬝ e) v) (hf : hasK f = true) : ¬ Occ (f ⬝ (S ⬝ S ⬝ e)) v :=
  CopyRegress.class_law h (start_inv hz he n) hf (cl_app (cl_app rfl rfl) he) (not_pre_inc h1 h2)

/-- In particular the marked counter object is never called on the incremented passenger. -/
theorem no_inc_call {z e : Term} (hz : hasK z = false) (he : hasK e = false) (h1 : e ≠ S) (h2 : e ≠ S ⬝ S) (n m : Nat)
    (l : List Term) : ¬ FR tK (Nm z n ⬝ K ⬝ K ⬝ e) (on (Nm z m ⬝ K ⬝ K ⬝ (S ⬝ S ⬝ e)) l) := fun h =>
  no_inc hz he h1 h2 n h (f := Nm z m ⬝ K ⬝ K) (by simp [hasK])
    (by simpa using CopyRegress.occ_entry (Nm z m) (S ⬝ S ⬝ e) [K, K] l)

/-- The same start is NOT `Inv` for `σ := e` when the second entry `s` is K-free and not `e`-headed. -/
theorem start_not_inv {z e s : Term} (hs : hasK s = false) (hp : ¬ Pre e s) (n : Nat) :
    ¬ Inv tK (Cl tK e) (Nm z n ⬝ K ⬝ s ⬝ e) := fun h =>
  h.1.2.2 ⟨not_tK hs, hp⟩ (by show hasK (Nm z n ⬝ K) = true; simp [hasK])

/-! ## The pure run is the image of a marked `FR` run (`K ↦ X`, `X` pure S) -/

theorem hdS_pure : ∀ {t : Term}, PureS t → hdS t = true
  | _, .S => rfl
  | _, @PureS.app f _ h _ => show hdS f = true from hdS_pure h

theorem hasK_pure : ∀ {t : Term}, PureS t → hasK t = false
  | _, .S => rfl
  | _, .app h1 h2 => cl_app (hasK_pure h1) (hasK_pure h2)

theorem er_step_none (C u : Term) : ∀ {t : Term}, step? t = none → hdS t = true → step? (er C u t) = none
  | .S, _, _ => rfl
  | .app f x, h, hs => by
    unfold step? at h
    cases hf : step? f with
    | some f' => rw [hf] at h; cases h
    | none =>
      rw [hf] at h
      show step? (er C u f ⬝ er C u x) = none
      unfold step?
      rw [er_step_none C u hf hs]
      match f, hs, h with
      | .app (.app .S y) z, _, h => cases h
      | .app (.app (.app _ _) _) _, _, h => rfl
      | .app .S _, _, h => rfl
      | .S, _, h => rfl

theorem hdK_on : ∀ (l : List Term) (t : Term), hdK (on t l) = hdK t
  | [], _ => rfl
  | x :: l, t => hdK_on l (t ⬝ x)

theorem spineK : ∀ {t : Term}, hdK t = true → ∃ l, t = on K l
  | .K, _ => ⟨[], rfl⟩
  | .app f x, h => by
    obtain ⟨l, rfl⟩ := spineK (t := f) h
    exact ⟨l ++ [x], by simp [on, List.foldl_append]⟩

theorem er_on (C u : Term) : ∀ (l : List Term) (t : Term), er C u (on t l) = on (er C u t) (l.map (er C u))
  | [], _ => rfl
  | x :: l, t => er_on C u l (t ⬝ x)

theorem head_cases : ∀ t : Term, hdS t = true ∨ hdK t = true ∨ (hdS t = false ∧ hdK t = false ∧ ∃ l, t = on I l)
  | .S => .inl rfl
  | .K => .inr (.inl rfl)
  | .I => .inr (.inr ⟨rfl, rfl, [], rfl⟩)
  | .app f x => by
    rcases head_cases f with h | h | ⟨h1, h2, l, rfl⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h1, h2, l ++ [x], by simp [on, List.foldl_append]⟩)

/-- Every pure head run from `er X I m` is the image of an `FR` run from `m` (each head `K` fired by `X`). -/
theorem pure_to_marked {X : Term} (hX : PureS X) : ∀ (n : Nat) (m p : Term), Hd n (er X I m) p →
    ∃ m', FR tK m m' ∧ er X I m' = p := by
  intro n
  induction n with
  | zero => intro m p h; cases h; exact ⟨m, .refl _, rfl⟩
  | succ n ih =>
    have sstep : ∀ m p, hdS m = true → Hd (n + 1) (er X I m) p → ∃ m', FR tK m m' ∧ er X I m' = p := by
      intro m p hs h
      cases h with
      | step h1 _ h' =>
        cases hm : step? m with
        | none => rw [er_step_none X I hm hs] at h1; cases h1
        | some m1 =>
          rw [er_step I hm hs] at h1; cases h1
          obtain ⟨m', hr, he⟩ := ih m1 p h'
          exact ⟨m', .hd (.step hm hs (.refl _)) hr, he⟩
    intro m p h
    rcases head_cases m with hs | hk | ⟨_, _, l, rfl⟩
    · exact sstep m p hs h
    · obtain ⟨l, rfl⟩ := spineK hk
      have hX' : hasK X = false := by
        exact hasK_pure hX
      have e1 : er X I (on K l) = er X I (on X l) := by
        rw [er_on, er_on]; show on X _ = on (er X I X) _; rw [er_pure I hX]
      rw [e1] at h
      obtain ⟨m', hr, he⟩ := sstep (on X l) p (by rw [hdS_on]; exact hdS_pure hX) h
      exact ⟨m', .fire l (not_tK hX') hr, he⟩
    · rw [er_on] at h
      cases h with
      | step _ hs _ => rw [hdS_on] at hs; cases hs

/-! ## THE PASSENGER LAW for `forloop` bodies (the counter object is marked, not the program) -/

/-- **THE PASSENGER LAW.**  A head run from `X s K e` (`X s`, `e` K-free) that ends with `K` at the head: the new
first entry of `K` contains `K` or is `e`-headed (`e x₁ … xₘ`). -/
theorem passenger_law {X s e e' : Term} {k : Nat} {l : List Term} (hXs : hasK (X ⬝ s) = false) (he : hasK e = false)
    (h : Hd k (X ⬝ s ⬝ K ⬝ e) (on (K ⬝ e') l)) : hasK e' = true ∨ Pre e e' := by
  have it : Inv tK (Cl tK e) (X ⬝ s ⬝ K ⬝ e) :=
    node (node (clean hXs) trivial (.inl hXs)) (clean he) (.inr (.inr .refl))
  cases hk : hasK e' with
  | true => exact .inl rfl
  | false =>
    refine .inr ?_
    rcases CopyRegress.pre_dec e e' with p | np
    · exact p
    · exact absurd (by simpa using CopyRegress.occ_entry K e' [] l)
        (CopyRegress.class_law (FR.hd h (FR.refl _)) it (f := K) rfl hk np)

/-- Every `forloop` body with `X s` and `e` K-free: at `Z := K` the new passenger holds `Z` or extends `e` on the
right. -/
theorem body_passenger {X s : Term} {k : Nat} (hXs : hasK (X ⬝ s) = false)
    (body : ∀ Z e, ∃ e' l, ∀ r, Hd k (on (X ⬝ s ⬝ Z ⬝ e) r) (on (Z ⬝ e') (l ++ r))) (e : Term) (he : hasK e = false) :
    ∃ e' l, Hd k (X ⬝ s ⬝ K ⬝ e) (on (K ⬝ e') l) ∧ (hasK e' = true ∨ Pre e e') := by
  obtain ⟨e', l, h⟩ := body K e
  have h0 : Hd k (X ⬝ s ⬝ K ⬝ e) (on (K ⬝ e') l) := by simpa using h []
  exact ⟨e', l, h0, passenger_law hXs he h0⟩

/-- No head run from `X s K e` (`X s`, `A`, `e` K-free, any `k`) ends at `K` on the passenger `A e`, unless `A e` is
`e`-headed. -/
theorem no_const_inc {X s A : Term} {k : Nat} (hXs : hasK (X ⬝ s) = false) (hA : hasK A = false)
    (e : Term) (he : hasK e = false) (hp : ¬ Pre e (A ⬝ e)) (l : List Term) :
    ¬ Hd k (X ⬝ s ⬝ K ⬝ e) (on (K ⬝ (A ⬝ e)) l) := fun h =>
  (passenger_law hXs he h).elim (fun c => by rw [cl_app hA he] at c; cases c) hp

/-- The case `A = S S`: the passenger `W e`, for `e ∉ {S, S S}`. -/
theorem no_W_inc {X s : Term} {k : Nat} (hXs : hasK (X ⬝ s) = false) (e : Term) (he : hasK e = false)
    (h1 : e ≠ S) (h2 : e ≠ S ⬝ S) (l : List Term) : ¬ Hd k (X ⬝ s ⬝ K ⬝ e) (on (K ⬝ W e) l) :=
  no_const_inc hXs (cl_app rfl rfl) e he (not_pre_inc h1 h2) l

/-- Hence the body hypothesis (for all `Z`) does not hold with the passenger map `e ↦ W e` for any one K-free
`e ∉ {S, S S}`. -/
theorem no_W_body {X s : Term} {k : Nat} (hXs : hasK (X ⬝ s) = false) (e : Term) (he : hasK e = false)
    (h1 : e ≠ S) (h2 : e ≠ S ⬝ S) :
    ¬ (∀ Z, ∃ l, ∀ r, Hd k (on (X ⬝ s ⬝ Z ⬝ e) r) (on (Z ⬝ W e) (l ++ r))) := fun hb => by
  obtain ⟨l, h⟩ := hb K
  exact no_W_inc hXs e he h1 h2 l (by simpa using h [])

end ForLoop
