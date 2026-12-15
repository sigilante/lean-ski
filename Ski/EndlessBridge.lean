import Ski.SlotRound
import Ski.OrbitNest
import Ski.BorrowCounter
open Term HnfS

/-!
# EndlessBridge: `SlotRound.rounds` is a pump, and the outer frame an endless search would need

Goal E ("an endless search: build it or bound it"), step 1.  NO endless search is built here.  This module joins
the finite arithmetic part `SlotRound` (paper S35) to the pump law of `OrbitNest`, and states, as Lean
propositions, the one missing run (the outer frame) in two forms.  Nothing in this module shows that either
frame exists for some pure-S term, and nothing shows that none exists.

PROVED.
* `st_eq_pumpLen`: `SlotRound.st k m = OrbitNest.pumpLen 37 34 1 m k` (the step count of `m` rounds from made
  count `k` is the pump length with `(A, B, D) = (37, 34, 1)`).
* Exported junk.  `SlotRound.round` and `SlotRound.search_r` state their junk existentially.  Head reduction is a
  function, so the junk is determined; `rX`, `rL` (round) and `sL` (search) are DEFINED from the computed end term
  (`endT`), and `round_x`, `search_x` restate the two theorems with these names in place of the existentials.
  (The definitions are by computation of the run; they do not display the shape of the junk.)
* `pump_iter_on`: `OrbitNest.pump_iter` with a guard `G j p` on the stroke law that the stroke preserves
  (`pump_iter` is the case `G := True`, `pump_iter_of_on`).
* `rounds_pump`: for `1 ≤ k`, `k + m + 2 ≤ n`, the `m` rounds of `SlotRound.rounds` are the instance of
  `pump_iter_on` with `(A, B, D) = (37, 34, 1)`, state `RS P w n j p r` (`j` leads left, made count `p`, rest `r`),
  guard `1 ≤ p ∧ p + j + 2 ≤ n`, and data map `rF` (one exported junk term and list per stroke).
* `rounds_pump_lit`: the same rounds as a LITERAL instance of `OrbitNest.pump_iter` (no guard).  The stroke law
  of `pump_iter` is asked for every parameter, and `SlotRound.round` needs made count `≥ 1` and input
  `≥ made + 3`; so the literal instance shifts the parameter (`p` is the made count minus one, hence
  `(A, B, D) = (71, 34, 1)`) and carries the slack of the input in the data (`n = p + j + 3 + d`).
  An unguarded instance with `(37, 34, 1)` would need the round at made count `0`, which no theorem covers.
* THE OUTER FRAME, two forms: `FrameM` for the prepaid state `SM M w N r = Zn (tw M N) w (N - 2) ⬝ S (tw S 1)` on
  `r` (`N - 2` leads); `FrameW` for the budget state `RS P w N (N - 3) 1 r` (`N - 3` leads).  At `j = 0` the start
  of `FrameW` is `W 0 ⬝ S (tw S 1)` on the rest: it holds no copy of the input and no comparison is made, so
  there the restart must build `tw P 4` from `W 0` and the rest alone; likewise `runW` starts from a state with
  no input.
  - `FrameM M W c` (exit form; the restart program is the input's base `M`): for every `j` and `r` there is `r'`
    with `c j` head steps from `M` on `sL M (W j) j ++ r` (the state `search_x` ends in: the last comparison has
    taken the exit) to `SM M (W (j + 1)) (j + 4) r'`.
  - `FrameW P W c` (budget form; the restart program is the last continuation `w = W j`, which is called after
    `j` rounds when the start holds only `j` leads): `c j` head steps from `W j ⬝ S (tw S (1 + j))` on the exported
    junk of `j` rounds to the state with `j + 1` leads, input `tw P (j + 4)`, made count `1`.
* `cycleM`, `runM`: given `FrameM`, the run goes from `SM M (W 0) 3 r` through `SM M (W j) (j + 3) _` for every
  `j`, at step `tM c j`, where `tM c (j + 1) = tM c j + cycM c j` and
  `cycM c j = pumpLen 37 34 1 j 1 + (10 * (j + 3) + 4) + c j`; `cycM_closed`:
  `cycM c j = j * 37 + 34 * (j * 1) + 34 * 1 * tri j + (10 * (j + 3) + 4) + c j`.  In cycle `j` (input `j + 3`)
  the comparison is made `j + 1` times: `j` rounds (`rounds`) and the exiting round (`exit`).
  `cycleW`, `runW`: the same for `FrameW`, with `cycW c j = pumpLen 37 34 1 j 1 + c j` (no exiting comparison:
  the budget, not the comparison, ends the cycle).

SCOPE / NOT CLAIMED.  `FrameM` and `FrameW` are hypotheses.  No term `M`, family `W` or count `c` satisfying one
of them is given, and none is excluded here.  For `FrameW` with a constant pure-S `W`, the stronger uniform
piece of `SlotRound`'s header is impossible (`NoQuine.no_open_piece`); that does not refute `FrameW`.  The size
of the start is not bounded by these propositions: `SM` holds `N - 2` leads, so the frame must BUILD the `N - 1`
leads of the next state.  That the cycle length is quadratic and the return time cubic is read from
`cycM_closed` when `c` is at most quadratic; no growth bound on `c` is assumed or proved.  Nothing about
universality.
-/

namespace EndlessBridge
open PausedCounter (un tw)
open ParityStack (Hd runH)
open SteeredLoop (on)
open SlotRound (Zl Zn st)
open OrbitNest (pumpLen pumpOut pump_iter tri pumpLen_closed)

/-! ## The step count is a pump length -/

theorem st_eq_pumpLen : ∀ m k, st k m = pumpLen 37 34 1 m k
  | 0, _ => rfl
  | m + 1, k => by
    show 34 * k + 37 + st (k + 1) m = 37 + 34 * k + pumpLen 37 34 1 m (k + 1)
    rw [st_eq_pumpLen m (k + 1)]; omega

/-! ## Exported junk: the end term of a run, read back -/

/-- The spine arguments of a term. -/
def args : Term → List Term
  | f ⬝ a => args f ++ [a]
  | _ => []

theorem args_on : ∀ (l : List Term) (t : Term), args (on t l) = args t ++ l
  | [], t => (List.append_nil _).symm
  | a :: l, t => by
    show args (on (t ⬝ a) l) = args t ++ a :: l
    rw [args_on l (t ⬝ a)]
    show args t ++ [a] ++ l = args t ++ a :: l
    rw [List.append_assoc]; rfl

/-- The term `n` head steps after `t` (`S` if the run is shorter). -/
def endT (n : Nat) (t : Term) : Term := (runH n t).getD S

theorem endT_eq {n : Nat} {t v : Term} (h : Hd n t v) : endT n t = v := by
  show (runH n t).getD S = v
  rw [BorrowCounter.runH_of_Hd h]; rfl

theorem drop_len_append (a b : List Term) : (a ++ b).drop a.length = b := by
  induction a with
  | nil => rfl
  | cons x a ih => exact ih

/-- The end term of the round from made count `k`. -/
def rEnd (P w : Term) (k n : Nat) : Term := endT (34 * k + 37) (Zl (tw P n) w ⬝ (S ⬝ tw S k))
/-- The junk term handed to the continuation after the made count (the `X` of `SlotRound.round`). -/
def rX (P w : Term) (k n : Nat) : Term := ((args (rEnd P w k n)).drop ((args w).length + 1)).headD S
/-- The junk list behind it (the `l` of `SlotRound.round`). -/
def rL (P w : Term) (k n : Nat) : List Term := (args (rEnd P w k n)).drop ((args w).length + 2)

/-- **`SlotRound.round` with its junk exported.** -/
theorem round_x (P w : Term) {k n : Nat} (hk : 1 ≤ k) (hn : k + 3 ≤ n) (r : List Term) :
    Hd (34 * k + 37) (on (Zl (tw P n) w ⬝ (S ⬝ tw S k)) r)
      (on (w ⬝ (S ⬝ tw S (k + 1)) ⬝ rX P w k n) (rL P w k n ++ r)) := by
  obtain ⟨X, l, h⟩ := SlotRound.round P w hk hn
  have h0 := h []
  rw [List.append_nil] at h0
  have e : rEnd P w k n = on (w ⬝ (S ⬝ tw S (k + 1)) ⬝ X) l := endT_eq h0
  have ea : args (rEnd P w k n) = (args w ++ [S ⬝ tw S (k + 1)]) ++ (X :: l) := by
    rw [e, args_on]
    show args w ++ [S ⬝ tw S (k + 1)] ++ [X] ++ l = _
    rw [List.append_assoc (args w ++ [S ⬝ tw S (k + 1)])]; rfl
  have len1 : (args w ++ [S ⬝ tw S (k + 1)]).length = (args w).length + 1 := by
    rw [List.length_append]; rfl
  have eX : rX P w k n = X := by
    show ((args (rEnd P w k n)).drop ((args w).length + 1)).headD S = X
    rw [ea, ← len1, drop_len_append]; rfl
  have ea2 : args (rEnd P w k n) = (args w ++ [S ⬝ tw S (k + 1), X]) ++ l := by
    rw [ea, List.append_assoc, List.append_assoc]; rfl
  have len2 : (args w ++ [S ⬝ tw S (k + 1), X]).length = (args w).length + 2 := by
    rw [List.length_append]; rfl
  have eL : rL P w k n = l := by
    show (args (rEnd P w k n)).drop ((args w).length + 2) = l
    rw [ea2, ← len2, drop_len_append]
  rw [eX, eL]; exact h r

/-- The junk list of the prepaid search (the `l` of `SlotRound.search_r`). -/
def sL (M w : Term) (j : Nat) : List Term :=
  (args (endT (st 1 j + (10 * (j + 3) + 4)) (Zn (tw M (j + 3)) w (j + 1) ⬝ (S ⬝ tw S 1)))).drop (args M).length

/-- **`SlotRound.search_r` with its junk exported.** -/
theorem search_x (M w : Term) (j : Nat) (r : List Term) :
    Hd (st 1 j + (10 * (j + 3) + 4)) (on (Zn (tw M (j + 3)) w (j + 1) ⬝ (S ⬝ tw S 1)) r)
      (on M (sL M w j ++ r)) := by
  obtain ⟨l, h⟩ := SlotRound.search_r M w j
  have h0 := h []
  rw [List.append_nil] at h0
  have e : sL M w j = l := by
    show (args (endT _ _)).drop (args M).length = l
    have h0' : Hd (st 1 j + (10 * (j + 3) + 4)) (Zn (tw M (j + 3)) w (j + 1) ⬝ (S ⬝ tw S 1)) (on M l) := h0
    rw [endT_eq h0', args_on, drop_len_append]
  rw [e]; exact h r

/-! ## The guarded pump -/

/-- **Pump law with a guard**: `OrbitNest.pump_iter` when the stroke law holds only under a guard `G j p` that
each stroke preserves. -/
theorem pump_iter_on {α : Type} (S : Nat → Nat → α → Term) (A B D : Nat) (f : Nat → Nat → α → α)
    (G : Nat → Nat → Prop) (hG : ∀ j p, G (j + 1) p → G j (p + D))
    (h : ∀ j p a, G (j + 1) p → Hd (A + B * p) (S (j + 1) p a) (S j (p + D) (f j p a))) :
    ∀ k p a, G k p → Hd (pumpLen A B D k p) (S k p a) (S 0 (p + k * D) (pumpOut f D k p a))
  | 0, p, a, _ => by rw [Nat.zero_mul, Nat.add_zero]; exact Hd.refl _
  | k + 1, p, a, g => by
    have h2 := pump_iter_on S A B D f G hG h k (p + D) (f k p a) (hG k p g)
    rw [show p + D + k * D = p + (k + 1) * D by rw [Nat.succ_mul]; omega] at h2
    exact (h k p a g).trans h2

/-- `pump_iter` is the unguarded case. -/
theorem pump_iter_of_on {α : Type} (S : Nat → Nat → α → Term) (A B D : Nat) (f : Nat → Nat → α → α)
    (h : ∀ j p a, Hd (A + B * p) (S (j + 1) p a) (S j (p + D) (f j p a))) (k p : Nat) (a : α) :
    Hd (pumpLen A B D k p) (S k p a) (S 0 (p + k * D) (pumpOut f D k p a)) :=
  pump_iter_on S A B D f (fun _ _ => True) (fun _ _ _ => trivial) (fun j p a _ => h j p a) k p a trivial

/-! ## `SlotRound.rounds` as a pump with `(A, B, D) = (37, 34, 1)` -/

/-- The round state: `j` leads over the last continuation `w`, on the made count `p`, then `r`. -/
def RS (P w : Term) (n : Nat) (j p : Nat) (r : List Term) : Term :=
  on (Zn (tw P n) w j ⬝ (S ⬝ tw S p)) r

/-- What one round adds to the rest: the exported junk of the round whose continuation is the remaining `j` leads. -/
def rF (P w : Term) (n : Nat) (j p : Nat) (r : List Term) : List Term :=
  rX P (Zn (tw P n) w j) p n :: (rL P (Zn (tw P n) w j) p n ++ r)

/-- The stroke law (`SlotRound.round`), under the guard `1 ≤ p`, `p + (j + 1) + 2 ≤ n`. -/
theorem stroke (P w : Term) (n j p : Nat) (r : List Term) (g : 1 ≤ p ∧ p + (j + 1) + 2 ≤ n) :
    Hd (37 + 34 * p) (RS P w n (j + 1) p r) (RS P w n j (p + 1) (rF P w n j p r)) := by
  have h := round_x P (Zn (tw P n) w j) (k := p) (n := n) g.1 (by omega) r
  rw [show 34 * p + 37 = 37 + 34 * p by omega] at h
  exact h

/-- **`SlotRound.rounds` is an instance of the (guarded) pump law with `(A, B, D) = (37, 34, 1)`**, for
`1 ≤ k`, `k + m + 2 ≤ n`: from `m` leads on the made count `k`, `pumpLen 37 34 1 m k` steps reach the last
continuation on the made count `k + m`, with the rest `pumpOut (rF P w n) 1 m k r`. -/
theorem rounds_pump (P w : Term) (n m k : Nat) (r : List Term) (hk : 1 ≤ k) (hn : k + m + 2 ≤ n) :
    Hd (pumpLen 37 34 1 m k) (RS P w n m k r) (RS P w n 0 (k + m * 1) (pumpOut (rF P w n) 1 m k r)) :=
  pump_iter_on (RS P w n) 37 34 1 (rF P w n) (fun j p => 1 ≤ p ∧ p + j + 2 ≤ n)
    (fun j p g => ⟨by omega, by omega⟩) (fun j p a g => stroke P w n j p a g) m k r ⟨hk, hn⟩

/-- The literal state: parameter `p` = made count minus one; the data is the slack `d` of the input and the rest. -/
def RS' (P w : Term) (j p : Nat) (a : Nat × List Term) : Term :=
  RS P w (p + j + 3 + a.1) j (p + 1) a.2

def rF' (P w : Term) (j p : Nat) (a : Nat × List Term) : Nat × List Term :=
  (a.1, rF P w (p + j + 4 + a.1) j (p + 1) a.2)

theorem stroke' (P w : Term) (j p : Nat) (a : Nat × List Term) :
    Hd (71 + 34 * p) (RS' P w (j + 1) p a) (RS' P w j (p + 1) (rF' P w j p a)) := by
  have h := stroke P w (p + j + 4 + a.1) j (p + 1) a.2 ⟨by omega, by omega⟩
  rw [show 37 + 34 * (p + 1) = 71 + 34 * p by omega] at h
  have e1 : RS' P w (j + 1) p a = RS P w (p + j + 4 + a.1) (j + 1) (p + 1) a.2 := by
    show RS P w (p + (j + 1) + 3 + a.1) (j + 1) (p + 1) a.2 = _
    rw [show p + (j + 1) + 3 + a.1 = p + j + 4 + a.1 by omega]
  have e2 : RS' P w j (p + 1) (rF' P w j p a) =
      RS P w (p + j + 4 + a.1) j (p + 1 + 1) (rF P w (p + j + 4 + a.1) j (p + 1) a.2) := by
    show RS P w (p + 1 + j + 3 + a.1) j (p + 1 + 1) (rF P w (p + j + 4 + a.1) j (p + 1) a.2) = _
    rw [show p + 1 + j + 3 + a.1 = p + j + 4 + a.1 by omega]
  rw [e1, e2]; exact h

/-- **The rounds as a literal instance of `OrbitNest.pump_iter`** (no guard): parameter = made count minus one,
`(A, B, D) = (71, 34, 1)`, input `p + j + 3 + d` units. -/
theorem rounds_pump_lit (P w : Term) (k p : Nat) (a : Nat × List Term) :
    Hd (pumpLen 71 34 1 k p) (RS' P w k p a) (RS' P w 0 (p + k * 1) (pumpOut (rF' P w) 1 k p a)) :=
  pump_iter (RS' P w) 71 34 1 (rF' P w) (stroke' P w) k p a

/-! ## The outer frame, exit form: the input's base `M` is the restart program -/

/-- The prepaid state for an input of `N` units: `N - 2` leads over `w`, made count `1`. -/
def SM (M w : Term) (N : Nat) (r : List Term) : Term := on (Zn (tw M N) w (N - 2) ⬝ (S ⬝ tw S 1)) r

/-- **The outer frame, exit form.**  After the last comparison has taken the exit, `M` is at the head on the
exported junk; `c j` steps later the state for the input with one more unit stands, with made count `1` and one
more lead.  `W j` is the last continuation in cycle `j` (never called in `search_x`). -/
def FrameM (M : Term) (W : Nat → Term) (c : Nat → Nat) : Prop :=
  ∀ j r, ∃ r', Hd (c j) (on M (sL M (W j) j ++ r)) (SM M (W (j + 1)) (j + 4) r')

def cycM (c : Nat → Nat) (j : Nat) : Nat := pumpLen 37 34 1 j 1 + (10 * (j + 3) + 4) + c j

theorem cycM_closed (c : Nat → Nat) (j : Nat) :
    cycM c j = j * 37 + 34 * (j * 1) + 34 * 1 * tri j + (10 * (j + 3) + 4) + c j := by
  rw [cycM, pumpLen_closed]

/-- One cycle: `j` rounds, the exiting round, the frame. -/
theorem cycleM {M : Term} {W : Nat → Term} {c : Nat → Nat} (hF : FrameM M W c) (j : Nat) (r : List Term) :
    ∃ r', Hd (cycM c j) (SM M (W j) (j + 3) r) (SM M (W (j + 1)) (j + 4) r') := by
  obtain ⟨r', h2⟩ := hF j r
  have h1 := search_x M (W j) j r
  rw [st_eq_pumpLen] at h1
  exact ⟨r', h1.trans h2⟩

def tM (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => tM c j + cycM c j

/-- **Given the exit frame, the search is endless with these return times.** -/
theorem runM {M : Term} {W : Nat → Term} {c : Nat → Nat} (hF : FrameM M W c) (r : List Term) :
    ∀ j, ∃ r', Hd (tM c j) (SM M (W 0) 3 r) (SM M (W j) (j + 3) r')
  | 0 => ⟨r, Hd.refl _⟩
  | j + 1 => by
    obtain ⟨r1, h1⟩ := runM hF r j
    obtain ⟨r2, h2⟩ := cycleM hF j r1
    exact ⟨r2, h1.trans h2⟩

/-! ## The outer frame, budget form: the last continuation is the restart program -/

/-- **The outer frame, budget form.**  With only `j` leads for an input of `j + 3` units, every comparison says
"less" and the last continuation `W j` is called on the made count `1 + j` and the exported junk of the `j`
rounds; `c j` steps later the state with `j + 1` leads, the input of `j + 4` units and made count `1` stands. -/
def FrameW (P : Term) (W : Nat → Term) (c : Nat → Nat) : Prop :=
  ∀ j r, ∃ r', Hd (c j) (RS P (W j) (j + 3) 0 (1 + j * 1) (pumpOut (rF P (W j) (j + 3)) 1 j 1 r))
    (RS P (W (j + 1)) (j + 4) (j + 1) 1 r')

def cycW (c : Nat → Nat) (j : Nat) : Nat := pumpLen 37 34 1 j 1 + c j

theorem cycleW {P : Term} {W : Nat → Term} {c : Nat → Nat} (hF : FrameW P W c) (j : Nat) (r : List Term) :
    ∃ r', Hd (cycW c j) (RS P (W j) (j + 3) j 1 r) (RS P (W (j + 1)) (j + 4) (j + 1) 1 r') := by
  obtain ⟨r', h2⟩ := hF j r
  exact ⟨r', (rounds_pump P (W j) (j + 3) j 1 r (Nat.le_refl 1) (by omega)).trans h2⟩

def tW (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => tW c j + cycW c j

theorem runW {P : Term} {W : Nat → Term} {c : Nat → Nat} (hF : FrameW P W c) (r : List Term) :
    ∀ j, ∃ r', Hd (tW c j) (RS P (W 0) 3 0 1 r) (RS P (W j) (j + 3) j 1 r')
  | 0 => ⟨r, Hd.refl _⟩
  | j + 1 => by
    obtain ⟨r1, h1⟩ := runW hF r j
    obtain ⟨r2, h2⟩ := cycleW hF j r1
    exact ⟨r2, h1.trans h2⟩

end EndlessBridge
