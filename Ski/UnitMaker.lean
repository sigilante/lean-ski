import Ski.MonoRank
open Term HnfS

/-!
# The unit maker: a text that builds and fires a fresh unit in every round (UNIV-P4-FEEDBACK §216, §217)

Notes: `notes/UNIV-P4-FEEDBACK.md` §216; review §217.  From the probe `notes/checks/univ/probes/wzadd2_Add.lean`.

THE TERMS.  `pb` is the builder (22 leaves), `tx = T3 (S pb)` the text (27 leaves).  From a way back `W` the builder makes the unit `nu W = uz W (gw W)`, `gw W = S (T3 (S W))`: a unit of the countdown's shape (`PausedCounter.uz`) whose REST `gw W` holds the way back again (`nu_shape`).  `hw W = S (gw W) (S S (nu W))` is the handle that the text is called on.

WHAT IS PROVED.
* `build_fires`: the builder on `W` and any second entry reaches `nu W` at the head on the visitor `S S (nu W)` after exactly 12 steps: the unit is built and FIRED.  `build_run`: 8 steps later (`uz_calls`) `W` is at the head on the handle `hw W`: 20 steps.  `build`: so for a way back `W` to `σ` in `n` steps (`WB`), `σ` is at the head on `hw W` after `20 + n` steps.
* `text_run`, `start_run`: the text on a handle `hw W` (13 steps), or on the start's unit `uz σ P` (10 steps), comes to the builder on the next way back.  `Ws σ P k` are the way backs of the run; `wb_ws`: `Ws σ P k` is a way back in `k + 1` steps.
* THE LOOP (`addloop`).  The mark `K` stands for the text, at the head and in the one unit `uz K P` of the start.  For all `P`, `d`, `n` and further arguments: in the run of `K (uz K P) d` the mark is at the head, on `hw (Ws K P n)`, after exactly `n + 1` calls of the text and exactly `stp n` steps: call `n + 2` is on `hw (Ws K P n)`.  `2 * stp n = 62 + 69 n + n²` (`stp_eq`); round `k + 1` takes `35 + k` steps.
  `addloop_at`: THE ARRIVALS OF THE MARK are the start itself (no call, 0 steps) and those after `n + 1` calls at step `stp n`, and no others.  `addloop_never`: no marked run from the start ends at a term whose head is neither `S` nor the mark.  THE MARKED RUN NEVER ENDS: that is `addloop` for every `n` (with `stp_gt`: `n < stp n`) together with `addloop_never`; `addloop_endless` gives a marked run with `n + 2` calls for every `n`; there is no theorem of the form `Race.Endless` for the marked run.  `addloop_pure`: the same steps with the text itself for the mark everywhere; `pure_endless`: that pure run is endless (`Race.Endless`), for all `P`, `d`.
* THE MARKS.  For `P`, `d` over `S` the marked start holds the mark exactly TWICE (`addloop_fresh`).  After the first call the term is `tx (uz K P) d`, which for `P`, `d` over `S` holds exactly ONE mark (`nK_back`), and from it the mark comes to the head after `n` calls and `stp n` steps, for every `n` (`addloop_back`).
* `unit_stored`: the unit `nu (Ws σ P k)` of a round is a subterm of the next way back `Ws σ P (k + 1)`: every unit is stored inside the next way back.
* `addloop_fresh`: for `P`, `d` over `S` the unit `nu (Ws K P n)` of round `n + 1` holds the mark at least four times, so it is not a subterm of the marked start; it is a subterm of the handle `hw (Ws K P n)`.

READINGS AND DESCRIPTIONS, NOT THEOREMS.
* "Every call after the first uses a copy of the unit's mark": the library has no notion of a descendant of a mark.  For `P`, `d` over S it follows from `nK_back` and `addloop_back` by an argument that is not in the file (no step creates a mark; a call puts the pure text for the head mark).
* "Nothing reads a count": a description of the construction.  The depth of the way back grows by one layer per round (round `k + 1` takes `35 + k` steps: `stp`), and no part of the texts was built to read it; no theorem says so.
* "Each round's unit is fired at once, inside the builder's run, and is not placed in a tower": the firing is `build_fires`; "not placed in a tower" is a description.  The unit IS stored, inside the next way back (`unit_stored`); whether a stored unit ever comes to the head again is not established.

WHAT THIS IS NOT.
* There is no exit, and no count is read (see above).
* The rest `P` of the start's unit is never fired: PROVED ONLY FOR `P = I` (`rest_never`: with `P = I` no marked run ends with `I` at the head); for a rest over S nothing is proved.
* UNBOUNDEDLY MANY CALLS FROM FINITELY MANY MARKS IS NOT NEW: `PausedCounter.loop` has it, with one mark.  The fair contrast is only with `PausedCounter.countdown`, where each call uses up a copy.  What is new here: a unit of the countdown's shape is built and fired in every round (`build_fires` for every way back and second entry; that the loop run passes through it follows by determinism and is not stated for the loop); "fresh" means only: for `P`, `d` over S it is not a subterm of the marked start (`addloop_fresh`).
* The marked start holds the mark twice for `P`, `d` over `S`; the PURE start `tx (uz tx P) d` may hold the text more often (if `P` or `d` holds it).  "Called" is about the marked run; that the marked run maps into the pure run is not stated here.
* Nothing about a counter that grows, a machine or universality.
-/

namespace UnitMaker
open PausedCounter
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open Launch (T3)

def q10 : Term := S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S)
def q9 : Term := S ⬝ q10
def q8 : Term := S ⬝ q9
def q7 : Term := S ⬝ q8 ⬝ S
def q6 : Term := S ⬝ q7
def q5 : Term := S ⬝ q6 ⬝ S
def q4 : Term := S ⬝ q5
def q3 : Term := S ⬝ q4 ⬝ T3
def q2 : Term := S ⬝ q3
/-- The builder. -/
def pb : Term := S ⬝ q2 ⬝ S
/-- The text. -/
def tx : Term := T3 ⬝ (S ⬝ pb)
def gw (W : Term) : Term := S ⬝ (T3 ⬝ (S ⬝ W))
/-- The unit made from the way back `W`. -/
def nu (W : Term) : Term := uz W (gw W)
/-- The handle the text is called on. -/
def hw (W : Term) : Term := S ⬝ gw W ⬝ (S ⬝ S ⬝ nu W)

theorem build_run (W e : Term) : ∃ l, Hd 20 (pb ⬝ W ⬝ e) (on W (hw W :: l)) :=
  ⟨[_, _, _, _, _, _, _, _, _], .of_runH rfl⟩

theorem text_run (W z : Term) : ∃ e l, Hd 13 (tx ⬝ hw W ⬝ z)
    (on pb ((S ⬝ W ⬝ (S ⬝ S ⬝ nu W ⬝ (S ⬝ pb ⬝ hw W))) :: e :: l)) :=
  ⟨_, [_, _, _, _, _], .of_runH rfl⟩

theorem start_run (σ P d : Term) : ∃ e l, Hd 10 (tx ⬝ uz σ P ⬝ d)
    (on pb ((S ⬝ σ ⬝ (S ⬝ pb ⬝ uz σ P)) :: e :: l)) :=
  ⟨_, [_, _, _, _], .of_runH rfl⟩



/-! ## Way backs and the loop -/

/-- `W` is a way back to `σ` in `n` steps: called on any `y`, it brings `σ` to the head with `y` first
(and at least one further argument `z`). -/
def WB (σ W : Term) (n : Nat) : Prop := ∀ y, ∃ z l, ∀ r, Hd n (on (W ⬝ y) r) (on σ (y :: z :: (l ++ r)))

theorem wb_base (σ V : Term) : WB σ (S ⬝ σ ⬝ V) 1 :=
  fun y => ⟨V ⬝ y, [], fun r => (Hd.of_runH rfl : Hd 1 (S ⬝ σ ⬝ V ⬝ y) _).apps r⟩

/-- A way back frozen in front of any `X` is a way back, one step longer. -/
theorem wb_step {σ W : Term} {n : Nat} (h : WB σ W n) (X : Term) : WB σ (S ⬝ W ⬝ X) (n + 1) := by
  intro y
  obtain ⟨z, l, hl⟩ := h y
  refine ⟨z, l ++ [X ⬝ y], fun r => ?_⟩
  have h1 : Hd 1 (on (S ⬝ W ⬝ X ⬝ y) r) (on (W ⬝ y) ((X ⬝ y) :: r)) := (Hd.of_runH rfl : Hd 1 (S ⬝ W ⬝ X ⬝ y) _).apps r
  have h2 := hl ((X ⬝ y) :: r)
  rw [List.append_assoc]; exact (h1.trans h2).cast (by omega)

/-- **One unit made and fired**: the builder on any way back `W` (any second entry `e`, any further arguments)
makes `nu W`, fires it, and brings `σ` to the head on `hw W`, which holds `nu W`, in `20 + n` steps. -/
theorem build {σ W : Term} {n : Nat} (hW : WB σ W n) (e : Term) : ∃ z l, ∀ r,
    Hd (20 + n) (on pb (W :: e :: r)) (on σ (hw W :: z :: (l ++ r))) := by
  obtain ⟨l₁, h1⟩ := build_run W e
  obtain ⟨z, l₂, h2⟩ := hW (hw W)
  refine ⟨z, l₂ ++ l₁, fun r => ?_⟩
  have a := over h1 r
  have b := h2 (l₁ ++ r)
  rw [List.append_assoc]; exact a.trans b

/-- The way backs of the run. -/
def Ws (σ P : Term) : Nat → Term
  | 0 => S ⬝ σ ⬝ (S ⬝ pb ⬝ uz σ P)
  | k + 1 => S ⬝ Ws σ P k ⬝ (S ⬝ S ⬝ nu (Ws σ P k) ⬝ (S ⬝ pb ⬝ hw (Ws σ P k)))

theorem wb_ws (σ P : Term) : ∀ k, WB σ (Ws σ P k) (k + 1)
  | 0 => wb_base σ _
  | k + 1 => wb_step (wb_ws σ P k) _

/-- Steps up to call `n + 2`. -/
def stp : Nat → Nat
  | 0 => 31
  | k + 1 => stp k + (35 + k)

theorem addloop_gen {σ : Term} {R : Nat → Nat → Term → Term → Prop} (s : Sy σ tx R) (P d : Term) :
    ∀ n, ∃ z l, R (n + 1) (stp n) (σ ⬝ uz σ P ⬝ d) (on σ (hw (Ws σ P n) :: z :: l))
  | 0 => by
    obtain ⟨e, l₁, h1⟩ := start_run σ P d
    obtain ⟨z, l₂, h2⟩ := build (wb_ws σ P 0) e
    exact ⟨z, _, s.to (s.tr (s.call [uz σ P, d]) (s.hd (h1.trans (h2 l₁)))) rfl rfl⟩
  | k + 1 => by
    obtain ⟨z, l, h0⟩ := addloop_gen s P d k
    obtain ⟨e, l₁, h1⟩ := text_run (Ws σ P k) z
    obtain ⟨z', l₂, h2⟩ := build (wb_ws σ P (k + 1)) e
    have h3 : Hd (13 + (20 + (k + 1 + 1))) (tx ⬝ hw (Ws σ P k) ⬝ z) (on σ (hw (Ws σ P (k + 1)) :: z' :: (l₂ ++ l₁))) :=
      h1.trans (h2 l₁)
    refine ⟨z', l₂ ++ l₁ ++ l, s.to (s.tr h0 (s.tr (s.call (hw (Ws σ P k) :: z :: l)) (s.hd (SameCopy.over h3 l)))) rfl ?_⟩
    show stp k + (0 + (13 + (20 + (k + 1 + 1)))) = stp k + (35 + k)
    omega

/-- **THE LOOP THAT MAKES A UNIT EVERY ROUND.**  The mark `K` stands for the text `tx`, at the head and in the one
unit `uz K P` of the start.  For every `n`, every `P`, `d` and all further arguments: in the run of `K (uz K P) d`
the text is called exactly `n + 1` times and then the mark is at the head again, on `hw (Ws K P n)`, after exactly
`stp n` steps. -/
theorem addloop (P d : Term) (n : Nat) : ∃ z l, ∀ r, SelfStop.Run tx (n + 1) (stp n) (on (K ⬝ uz K P ⬝ d) r)
    (on K (hw (Ws K P n) :: z :: (l ++ r))) := by
  obtain ⟨z, l, h⟩ := addloop_gen (sy_marks tx) P d n
  exact ⟨z, l, fun r => (sy_marks tx).over (l := hw (Ws K P n) :: z :: l) h r⟩

/-- The same with the text itself in place of the mark everywhere: the same steps. -/
theorem addloop_pure (P d : Term) (n : Nat) : ∃ z l, ∀ r, Hd (stp n) (on (tx ⬝ uz tx P ⬝ d) r)
    (on tx (hw (Ws tx P n) :: z :: (l ++ r))) := by
  obtain ⟨z, l, h⟩ := addloop_gen (sy_pure tx) P d n
  exact ⟨z, l, fun r => over (l := hw (Ws tx P n) :: z :: l) h r⟩

theorem stp_eq : ∀ n, 2 * stp n = 62 + 69 * n + n * n
  | 0 => rfl
  | k + 1 => by
    have ih := stp_eq k
    show 2 * (stp k + (35 + k)) = _
    have e : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    rw [e]; omega


/-! ## Exactness, freshness, marks, sizes -/

/-- **Every arrival of the mark is one of `addloop`**: a marked run from the start that ends with the mark at the
head has no step if it has no call, and exactly `stp n` steps if it has `n + 1` calls. -/
theorem addloop_at (P d : Term) {q m : Nat} {v : Term} (h : SelfStop.Run tx q m (K ⬝ uz K P ⬝ d) v)
    (hk : ParityReader.hdK v = true) : (q = 0 → m = 0) ∧ ∀ n, q = n + 1 → m = stp n := by
  constructor
  · intro e
    subst e
    have h0 : SelfStop.Run tx 1 0 (K ⬝ uz K P ⬝ d) (SelfStop.unl tx (K ⬝ uz K P ⬝ d)) := (SelfStop.Run.hd (.refl _)).next rfl
    exact Nat.le_antisymm (h.le h0 (Nat.lt_succ_self 0)) (Nat.zero_le m)
  · intro n e
    subst e
    obtain ⟨z, l, h2⟩ := addloop P d n
    have h2' := h2 []
    simp only [List.append_nil] at h2'
    exact Nat.le_antisymm (h.le (h2'.next ((ReturnBase.hdK_eq _ _).trans rfl)) (Nat.lt_succ_self _))
      (h2'.le (h.next hk) (Nat.lt_succ_self _))

theorem nK_occ {s : Term} : ∀ {t : Term}, MonoRank.Occ s t → Race.nK s ≤ Race.nK t := by
  intro t h
  induction h with
  | refl => exact Nat.le_refl _
  | left _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)
  | right _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem pb_pure : PureS pb := by
  unfold pb q2 q3 q4 q5 q6 q7 q8 q9 q10 Launch.T3; repeat constructor
theorem tx_pure : PureS tx := .app (.app .S (.app .S (.app .S .S))) (.app .S pb_pure)

theorem nK_nu (W : Term) : Race.nK (nu W) = 2 * Race.nK W := by
  show 0 + (Race.nK T3 + (0 + Race.nK W)) + (0 + (0 + (Race.nK T3 + (0 + Race.nK W)))) = _
  rw [show Race.nK T3 = 0 from rfl]; omega
theorem nK_ws {P : Term} (hP : PureS P) : ∀ k, 2 ≤ Race.nK (Ws K P k)
  | 0 => by
    show 2 ≤ 0 + 1 + (0 + Race.nK pb + (0 + (Race.nK T3 + (0 + 1)) + (0 + Race.nK P)))
    rw [StackTable.nK_pure pb_pure, StackTable.nK_pure hP, show Race.nK T3 = 0 from rfl]; omega
  | k + 1 => by
    have := nK_ws hP k
    show 2 ≤ 0 + Race.nK (Ws K P k) + _
    omega

/-- **The unit is not in the start**: for `P`, `d` over `S` the marked start `K (uz K P) d` holds the mark exactly twice,
the unit `nu (Ws K P n)` of round `n + 1` holds it at least four times, so it is not a subterm of the marked start; it is a
subterm of the handle `hw (Ws K P n)` that the text is called on at call `n + 2`. -/
theorem addloop_fresh {P d : Term} (hP : PureS P) (hd : PureS d) (n : Nat) :
    Race.nK (K ⬝ uz K P ⬝ d) = 2 ∧ 4 ≤ Race.nK (nu (Ws K P n)) ∧
    ¬ MonoRank.Occ (nu (Ws K P n)) (K ⬝ uz K P ⬝ d) ∧ MonoRank.Occ (nu (Ws K P n)) (hw (Ws K P n)) := by
  have h2 : Race.nK (K ⬝ uz K P ⬝ d) = 2 := by
    show 1 + (0 + (Race.nK T3 + (0 + 1)) + (0 + Race.nK P)) + Race.nK d = 2
    rw [StackTable.nK_pure hP, StackTable.nK_pure hd, show Race.nK T3 = 0 from rfl]
  have h4 : 4 ≤ Race.nK (nu (Ws K P n)) := by rw [nK_nu]; have := nK_ws hP n; omega
  refine ⟨h2, h4, fun ho => ?_, .right (.right .refl)⟩
  have := nK_occ ho
  omega

/-- The unit of every round has the shape `uz X Q` of the countdown, with the way back `X = Ws K P n` and
`Q = gw X = S (T3 (S X))`, which holds `X` again. -/
theorem nu_shape (W : Term) : nu W = S ⬝ (T3 ⬝ (S ⬝ W)) ⬝ (S ⬝ (S ⬝ (T3 ⬝ (S ⬝ W)))) := rfl

theorem sizes : TransferLoop.sz pb = 22 ∧ TransferLoop.sz tx = 27 ∧ ∀ W, TransferLoop.sz (nu W) = 13 + 2 * TransferLoop.sz W := ⟨rfl, rfl, fun W => by simp only [nu, uz, gw, Launch.T3, TransferLoop.sz]; omega⟩


/-! ## After the review: the unit is fired; the one mark that is left; no other end -/

/-- **The unit is built and fired**: the builder on `W` and any second entry reaches `nu W` at the head, on the visitor `S S (nu W)`, after exactly 12 steps.  (`uz_calls` then calls `W` on the handle `hw W`, 8 steps later: `build_run`.) -/
theorem build_fires (W e : Term) : ∃ l, Hd 12 (pb ⬝ W ⬝ e) (on (nu W) ((S ⬝ S ⬝ nu W) :: l)) :=
  ⟨[_, _, _, _, _, _], .of_runH rfl⟩
/-- **After the first call one mark is left**: from `tx (uz K P) d`, the start with the text put for the head mark, the mark comes to the head on `hw (Ws K P n)` after `n` calls and `stp n` steps, for every `n`.  (That every later call uses a copy of the one mark of that term, `nK_back`, is a reading: see the header.) -/
theorem addloop_back (P d : Term) (n : Nat) : ∃ z l, SelfStop.Run tx n (stp n) (tx ⬝ uz K P ⬝ d) (on K (hw (Ws K P n) :: z :: l)) := by
  obtain ⟨z, l, h⟩ := addloop P d n
  have h' := h []
  rw [List.append_nil] at h'
  generalize hm : stp n = m at h'
  cases h' with
  | call h0 hk rest =>
    cases h0 with
    | refl => exact ⟨z, l, by rw [Nat.zero_add]; exact rest⟩
    | step _ hs _ => exact nomatch hs
/-- That term holds the mark once, for `P`, `d` over `S`. -/
theorem nK_back {P d : Term} (hP : PureS P) (hd : PureS d) : Race.nK (tx ⬝ uz K P ⬝ d) = 1 := by
  show Race.nK tx + (0 + (Race.nK T3 + (0 + 1)) + (0 + Race.nK P)) + Race.nK d = 1
  rw [StackTable.nK_pure tx_pure, StackTable.nK_pure hP, StackTable.nK_pure hd, show Race.nK T3 = 0 from rfl]
/-- No marked run from the start ends at a term whose head is neither `S` nor the mark. -/
theorem addloop_never (P d : Term) {q m : Nat} {v : Term} (h : SelfStop.Run tx q m (K ⬝ uz K P ⬝ d) v) :
    ParityReader.hdS v = true ∨ ParityReader.hdK v = true := by
  cases hs : ParityReader.hdS v with
  | true => exact .inl rfl
  | false =>
    cases hk : ParityReader.hdK v with
    | true => exact .inr rfl
    | false =>
      obtain ⟨z, l, h1⟩ := addloop P d q
      exact absurd (h.stuck hs hk (h1 [])).1 (Nat.not_succ_le_self q)
/-- **The rest of the start's unit is never fired**: with the inert `I` for `P`, no marked run ends with `I` at the head. -/
theorem rest_never (d : Term) {q m : Nat} {v : Term} (h : SelfStop.Run tx q m (K ⬝ uz K I ⬝ d) v) :
    ParityReader.hdS v = true ∨ ParityReader.hdK v = true := addloop_never I d h
/-- A marked run with `n + 2` calls, for every `n`: the marked run goes on after every arrival of the mark. -/
theorem addloop_endless (P d : Term) (n : Nat) : ∃ z l, SelfStop.Run tx (n + 2) (stp n) (K ⬝ uz K P ⬝ d) (on tx (hw (Ws K P n) :: z :: l)) := by
  obtain ⟨z, l, h⟩ := addloop P d n
  have h1 := (h []).next ((ReturnBase.hdK_eq _ _).trans rfl)
  rw [SelfStop.unl_on, List.append_nil] at h1
  exact ⟨z, l, h1⟩
/-- **Every unit is stored inside the next way back.** -/
theorem unit_stored (σ P : Term) (k : Nat) : MonoRank.Occ (nu (Ws σ P k)) (Ws σ P (k + 1)) := .right (.left (.right .refl))
theorem stp_gt (n : Nat) : n < stp n := by have := stp_eq n; omega
/-- The run with the text itself is endless. -/
theorem pure_endless (P d : Term) : Race.Endless (tx ⬝ uz tx P ⬝ d) := fun j => by
  obtain ⟨z, l, h⟩ := addloop_pure P d j
  exact (h []).iter.2 j (stp_gt j)

end UnitMaker
