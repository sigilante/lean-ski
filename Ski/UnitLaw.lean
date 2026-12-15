import Ski.KControl
import Ski.TwinLaw
open Term

/-!
# UnitLaw: the unit of a driver tower, stated; its control; what is and is not proved (Goal E, after the Poet)

THE QUESTION.  A driver made of identical units `u[u[u[…]]]` needs a term `t` (the unit, with the rest `x` of the
tower inside it) such that, on the count item `σ = S T` and the input item `su = S U`:
(1) the head run of `t σ su` reaches `T3 σ` at the head with first argument a handle `su a` (the made tower with
    one more unit, fired on the input with slot `a`; this is the start of `SlotLaw.slot_law`), and
(2) the slot, called on any further argument `X`, reaches `x` at the head on the next count item `S (T3 σ)` and
    then `su`: the next unit, the next count, the same input.
`UnitSpec run t` says exactly this for the open run `run`, with `x`, `σ`, `su`, `X` the variables `x 0 … x 3`
(so the runs are uniform in the count, the input and the junk; `t` mentions only `x 0`).  A unit that brings
`σ` or `su` to the head (uses that they are `S T`, `S U`) is outside `UnitSpec`.

PROVED.
* `unit_K`: **with the rules of `K` and `I` the unit exists**: `UnitSpec krun tK` for
  `tK = S (K (S E1 E2)) T3`, `E1 = S (K S) (S (K S) K)`, `E2 = S (K (S (K K))) (S (K x) S)`; run (1) takes 10
  steps and ends at `T3 σ (su a)` with `a = E2 (T3 σ) su`; run (2) takes 7 steps and ends at `x (S (T3 σ)) su`.
  Among other uses, `K` drops the old count `σ`, drops the junk `X`, and puts `S c` next to `x`
  (`K x c (S c) → x (S c)`).
* `slot_rb` (pure `S`, from `TwinLaw.trk_left`): in a head run from `t σ su`, as long as the input item is
  tracked (`TwinLaw.Trk`: it stands after the first three items, 0-based index ≥ 3, before every step, so it is
  never one of the redex's `a`, `b`, `c`), the item just before it is built over `σ` on the right
  (`b_n (… (b_1 σ))`).  By hand (from `slot_rb` and `TwinLaw.trk_deep`, not proved here): whatever the first step
  that uses `su` wraps around it is built over the OLD count.
* `neighbour_fails_K`: a `K` step can separate a born item from its twin:
  `S (K A) S c → K A c (S c) → A (S c)`: the born item `S c` has lost its twin `c`.  This is NOT a failure of
  `TwinLaw.trk_left`: there `S c` stands at index 2, outside the law's hypothesis (index ≥ 3, `TwinLaw.Trk`).
  Whether the left-neighbour law survives the rules of `K` and `I` is not decided here.
* `twin_pair` (pure `S`): after ANY head step two adjacent items are a twin pair `c`, `b c`.  `tg_no_step`: the
  exact target with the single-wrap carrier, `Tg = S (S σ') (x σ') su` with `σ' = S (T3 σ)`, is the result of no
  `S` step (its items `S σ'`, `x σ'`, `su` hold no twin pair); `tg_no_run`: no run of positive length ends there.
  `tg_step_K`: with `K` it is (`K Tg y → Tg`).  This refutes one exact format, not `UnitSpec`.

NOT PROVED: THE UNIT LAW FOR `S`.  The statement
    `∀ t, pure-S t → ¬ UnitSpec trun t`
is OPEN.  It is neither proved nor refuted here.  It is the indicative form of the obstruction: it is satisfiable
with `K` (`unit_K`), so if it holds for `S` it is a statement about `S`, not about head reduction.
What is known for `S`, by hand: every route tried asks for the two wraps `S c'` (function position) and `x c'` of
one item, or leaves junk between the next count and the input; `slot_rb` is the law behind the second.
The junk can be accepted instead: a unit taking `m` junk arguments between count and input (`UnitSpec` is the
case `m = 0`).  Neither the law for `m = 0` nor a unit for some `m ≥ 1` is established.
Nothing about universality.
-/

namespace UnitLaw
open StallLaw (Tm trun tstep thdS ton targs)
open OrbitImage.KControl (krun)

local infixl:100 " ⋆ " => Tm.app

/-- The rest of the driver tower. -/
def xr : Tm := .x 0
/-- The count item `σ = S T`. -/
def sg : Tm := .x 1
/-- The input item `su = S U`. -/
def su : Tm := .x 2
/-- Any further argument of the slot. -/
def X : Tm := .x 3
def T3 : Tm := .S ⋆ (.S ⋆ (.S ⋆ .S))

/-- Only the variable `x 0` occurs. -/
def only0 : Tm → Bool
  | .x i => decide (i = 0)
  | .app f a => only0 f && only0 a
  | _ => true

/-- **The unit, specified** for an open head run `run`. -/
def UnitSpec (run : Nat → Tm → Option Tm) (t : Tm) : Prop :=
  only0 t = true ∧ ∃ (n m : Nat) (a : Tm) (R R' : List Tm),
    run n (t ⋆ sg ⋆ su) = some (ton (T3 ⋆ sg) (su ⋆ a :: R)) ∧
    run m (a ⋆ X) = some (ton xr (.S ⋆ (T3 ⋆ sg) :: su :: R'))

def E1 : Tm := .S ⋆ (.K ⋆ .S) ⋆ (.S ⋆ (.K ⋆ .S) ⋆ .K)
def E2 : Tm := .S ⋆ (.K ⋆ (.S ⋆ (.K ⋆ .K))) ⋆ (.S ⋆ (.K ⋆ xr) ⋆ .S)
/-- The unit with `K`. -/
def tK : Tm := .S ⋆ (.K ⋆ (.S ⋆ E1 ⋆ E2)) ⋆ T3
/-- Its slot. -/
def aK : Tm := E2 ⋆ (T3 ⋆ sg) ⋆ su

theorem tK_run : krun 10 (tK ⋆ sg ⋆ su) = some (T3 ⋆ sg ⋆ (su ⋆ aK)) := by decide
theorem aK_run : krun 7 (aK ⋆ X) = some (xr ⋆ (.S ⋆ (T3 ⋆ sg)) ⋆ su) := by decide

/-- **Control: with the rules of `K` and `I` the unit exists.** -/
theorem unit_K : UnitSpec krun tK :=
  ⟨by decide, 10, 7, aK, [], [], tK_run, aK_run⟩

/-- **The slot is built over the old count** (pure `S`): while the input item of `t σ su` is tracked, the item
just before it is built over `σ` on the right.  (`Trk`: the item has 0-based index ≥ 3 before every step.) -/
theorem slot_rb (t : Tm) {u : Tm} {j' : Nat}
    (k : TwinLaw.Trk (t ⋆ sg ⋆ su) ((targs t).length + 1) u j') :
    ∃ L', (targs u)[j' - 1]? = some L' ∧ TwinLaw.RB sg L' := by
  refine TwinLaw.trk_left k (by omega) sg ?_
  show (targs t ++ [sg] ++ [su])[(targs t).length + 1 - 1]? = some sg
  simp

/-- A `K` step separates the born item `S c` from its twin `c`.  (Not a failure of `TwinLaw.trk_left`: the item
is at index 2, outside that law's hypothesis.) -/
theorem neighbour_fails_K (A c : Tm) : krun 2 (.S ⋆ (.K ⋆ A) ⋆ .S ⋆ c) = some (A ⋆ (.S ⋆ c)) := rfl


/-! ## The twin-pair law: what every `S` step leaves, and the exact target -/

/-- A head step needs three items. -/
theorem three_items {t u : Tm} (hs : thdS t = true) (h : tstep t = some u) :
    ∃ a b c R, targs t = a :: b :: c :: R := by
  have e0 : t = ton .S (targs t) := by
    have := TwinLaw.eq_ton t
    rw [FirstArrival.thd_S hs] at this; exact this
  match hl : targs t with
  | [] => rw [e0, hl] at h; cases h
  | [a] => rw [e0, hl] at h; cases h
  | [a, b] => rw [e0, hl] at h; cases h
  | a :: b :: c :: R => exact ⟨a, b, c, R, rfl⟩

/-- **Twin-pair law** (pure `S` step): after any head step, two adjacent items are a twin pair `c`, `b c`. -/
theorem twin_pair {t u : Tm} (hs : thdS t = true) (h : tstep t = some u) :
    ∃ pre c b R, targs u = pre ++ c :: (b ⋆ c) :: R := by
  obtain ⟨a, b, c, R, ht⟩ := three_items hs h
  exact ⟨targs a, c, b, R, (TwinLaw.step_items hs ht h).2⟩

/-- The exact target of the unit with the single-wrap carrier: `S (S σ') (x σ') su`, `σ' = S (T3 σ)`
(`FreeInput.start3` fires `T3 σ` on the handle `su (x σ' su)` from here). -/
def Tg : Tm := .S ⋆ (.S ⋆ (.S ⋆ (T3 ⋆ sg))) ⋆ (xr ⋆ (.S ⋆ (T3 ⋆ sg))) ⋆ su

/-- **The exact target is the result of no `S` step**: its items `S σ'`, `x σ'`, `su` hold no twin pair. -/
theorem tg_no_step {t : Tm} (hs : thdS t = true) : tstep t ≠ some Tg := by
  intro h
  obtain ⟨pre, c, b, R, e⟩ := twin_pair hs h
  have e' : [Tm.S ⋆ (.S ⋆ (T3 ⋆ sg)), xr ⋆ (.S ⋆ (T3 ⋆ sg)), su] = pre ++ c :: (b ⋆ c) :: R := e
  match pre, e' with
  | [], e' =>
    injection e' with e1 e2
    injection e2 with e3 _
    rw [← e1] at e3
    cases e3
  | [p], e' =>
    injection e' with _ e2
    injection e2 with e3 e4
    injection e4 with e5 _
    cases e5
  | [p, q], e' =>
    injection e' with _ e2
    injection e2 with _ e4
    injection e4 with _ e6
    cases e6
  | p :: q :: r :: s, e' =>
    injection e' with _ e2
    injection e2 with _ e4
    injection e4 with _ e6
    exact absurd (congrArg List.length e6) (by simp)

/-- No run of positive length ends exactly at `Tg`. -/
theorem tg_no_run (m : Nat) (t : Tm) : trun (m + 1) t ≠ some Tg := by
  intro h
  obtain ⟨v, _, hs, hv⟩ := TwinLaw.trun_last m h
  exact tg_no_step hs hv

/-- With the rule of `K` the exact target is the result of a step. -/
theorem tg_step_K (y : Tm) : krun 1 (.K ⋆ Tg ⋆ y) = some Tg := rfl
end UnitLaw
