import Ski.ParityLoad
open Term HnfS

/-!
# A stack of return addresses inside a head run (UNIV-P4-FEEDBACK §49–50)

Notes: `notes/UNIV-P4-FEEDBACK.md` §49, §50, `notes/checks/univ/fb52_callstack.py`.

**Setting.**  Plain head reduction (`Ski.Fuel.step?`) of concrete terms.  The marker machine of `ParityReader`
reads every cell once; here the head comes back to cells it has run, so the tape is a fixed term and a place of the
tape is the rest of the tape from there.  `Hd n t t'`: `n` head steps lead from `t` to `t'`, and all terms before `t'`
have head `S`.

**Programs** are lists of three instructions, written on the tape by `tp`:
* `push u`: the cells `S S X_u` and `S`, with `X_u = push u = S (S (S S)) u` of `ParityLoad`, `u` any term;
* `run`: the cell `β`;
* `wait`: the cell `S (S S)`.
All cells are pure S if the codes `u` are (`pure_cells`).  The end of the tape `U` is any term;
`loop_reader`, `reader_terminates` and the converse put the combinator `K` there.

**The model.**  A configuration is the rest of the program and a stack of labels.  A label is the code `u` of a
`push` and the rest of the program after it, i.e. its return address.  `push` puts its label on the stack and goes on;
`run` takes off the top label and goes on after the `push` that made it, or, if the stack is empty, goes on after
itself; `wait` goes on.  The codes `u` are carried along and have no effect in the model.

**The representation.**  The stack is one term (`layers`): the empty stack is the base `S (β B)`, and a label
`(u, q)` on `x` is the layer `X_u (S T) x`, `T` the tape from `q` on.  A term is *at* a configuration (`At`) if it is the
tape from the configuration's place on, applied to the term of its stack, a second argument and any further ones.
`run` runs the layer: `X_u (S T) x y →⁴ S T (u (S T)) x ⋯ → T x ⋯`.

**Main theorems.**
* `sim`: every run of the model is a head run, with exactly `3` steps for `push`, `3` for `wait`, `10` for a `run` that
  pops and `11` for a `run` on the empty stack (`cost`).
* `At.inj`, `inside`, `visits`: the converse, for `K` at the end of the tape.  A term is at no more than one
  configuration, and during a run of the model the head run is at a configuration only when the model is there.  So for
  `U = K` the head reduction follows the model: it is at a configuration exactly at the steps `costs fs`, `fs` an initial
  part of the model's run, and then at the model's configuration.  For other ends `U` only `sim` is claimed: one term can
  be at two configurations (`ambiguous`).  ("At" is `At`, with the stack as first argument.  In a weaker sense the head
  passes places of the tape also inside an instruction: the second cell of a `push`, and the base's own `β` in an exit.)
* `start`, `start_reader`: the base cells `X_S β` set up the empty stack in `15` steps on any first argument; so a
  program can follow every word that the parity reader reads (pure-S tail and word).
* `loop_count`: `n` pushes, `m` waits and one `run` execute the `run` exactly `2ⁿ` times (`2ⁿ - 1` pops and one exit) and
  go on with the empty stack, in `2ⁿ (13 + 3 m) - 2` head steps.  "Exactly": the model has only one run between two
  configurations (`Exec.uniq`).  `loop_reader`: the same after the reader, as the first arrival of the end of the tape.
* `terminates`, `reader_terminates`: **every program ends**: from the empty stack, in the model in fewer than
  `2 ^ length` instructions, and so the head run reaches the end of the tape.  The bound is sharp (`bound_sharp`).
* `depth`: from the empty stack, the stack never holds more labels than the program has pushes.

**What this is not.**  It is not a pushdown automaton.  The labels are places of the program, and the program is fixed
on the tape: no push depends on an input or on a computed bit, and the switch of `ParitySwitch` is not combined with the
stack here.  A `push` is not a call: the program goes on after it, and the same code is run again on the return.  The
stack is unbounded only over all programs; for one program its depth is bounded (`depth`), and `terminates` is a strict
limit: these programs have no unbounded loop, let alone a universal one.  There is one stack.  The arguments beyond the
first are not described; in particular nothing is said about their number, which grows (computed).
-/

namespace ParityStack
open S10 ParityReader ParitySwitch ParityLoad

/-! ## Head runs through `S`-headed terms -/

/-- `n` head steps lead from `t` to `t'`, and every term before `t'` has head `S`. -/
inductive Hd : Nat → Term → Term → Prop
  | refl (t : Term) : Hd 0 t t
  | step {n : Nat} {t t₁ t' : Term} : step? t = some t₁ → hdS t = true → Hd n t₁ t' → Hd (n + 1) t t'

theorem Hd.trans {n m : Nat} {a b c : Term} (h : Hd n a b) (h' : Hd m b c) : Hd (n + m) a c := by
  induction h with
  | refl _ => rw [Nat.zero_add]; exact h'
  | step h1 h2 _ ih => rw [Nat.succ_add]; exact .step h1 h2 (ih h')

theorem Hd.cast {n m : Nat} {a b : Term} (h : Hd n a b) (e : n = m) : Hd m a b := e ▸ h

/-- Further arguments are carried along. -/
theorem Hd.apps {n : Nat} {a b : Term} (h : Hd n a b) (r : List Term) :
    Hd n (r.foldl Term.app a) (r.foldl Term.app b) := by
  induction h with
  | refl _ => exact .refl _
  | step h1 h2 _ ih => exact .step (step?_foldl h1 r) (hdS_foldl r h2) ih

/-- The head run, as iteration of `step?`. -/
theorem Hd.iter {n : Nat} {a b : Term} (h : Hd n a b) :
    _root_.iter n a = some b ∧ ∀ k, k < n → ∃ v, _root_.iter k a = some v ∧ hdS v = true := by
  induction h with
  | refl _ => exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | step h1 h2 _ ih =>
    refine ⟨by simp only [_root_.iter, h1, Option.bind_some]; exact ih.1, ?_⟩
    intro k hk
    cases k with
    | zero => exact ⟨_, rfl, h2⟩
    | succ k =>
      obtain ⟨v, hv, hs⟩ := ih.2 k (Nat.lt_of_succ_lt_succ hk)
      exact ⟨v, by simp only [_root_.iter, h1, Option.bind_some]; exact hv, hs⟩

theorem Hd.of_iter : ∀ {n : Nat} {a b : Term}, _root_.iter n a = some b →
    (∀ k, k < n → ∃ v, _root_.iter k a = some v ∧ hdS v = true) → Hd n a b
  | 0, a, b, h, _ => by
    simp only [_root_.iter, Option.some.injEq] at h
    subst h
    exact .refl _
  | n + 1, a, b, h, hs => by
    obtain ⟨v, hv, hd⟩ := hs 0 (Nat.succ_pos n)
    simp only [_root_.iter, Option.some.injEq] at hv
    subst hv
    cases h1 : step? a with
    | none => simp [_root_.iter, h1] at h
    | some a₁ =>
      simp only [_root_.iter, h1, Option.bind_some] at h
      refine .step h1 hd (Hd.of_iter h fun k hk => ?_)
      obtain ⟨v, hv, hd⟩ := hs (k + 1) (Nat.succ_lt_succ hk)
      simp only [_root_.iter, h1, Option.bind_some] at hv
      exact ⟨v, hv, hd⟩

/-- Evaluation of a head run that checks the heads. -/
def runH : Nat → Term → Option Term
  | 0, t => some t
  | n + 1, t => if hdS t then (step? t).bind (runH n) else none

theorem Hd.of_runH : ∀ {n : Nat} {a b : Term}, runH n a = some b → Hd n a b
  | 0, _, _, h => by simp only [runH, Option.some.injEq] at h; subst h; exact .refl _
  | n + 1, a, b, h => by
    cases hd : hdS a with
    | false => simp [runH, hd] at h
    | true =>
      cases h1 : step? a with
      | none => simp [runH, hd, h1] at h
      | some a₁ =>
        simp only [runH, hd, h1, if_true, Option.bind_some] at h
        exact .step h1 hd (Hd.of_runH h)

/-! ## Programs and the model -/

/-- The instructions. -/
inductive Ins
  | push (u : Term)
  | run
  | wait

/-- A program written on the tape, with the term `U` at its end. -/
def tp (U : Term) : List Ins → Term
  | [] => U
  | .push u :: p => (S ⬝ S ⬝ ParityLoad.push u) ⬝ (S ⬝ tp U p)
  | .run :: p => β ⬝ tp U p
  | .wait :: p => ParityLoad.wait ⬝ tp U p

/-- The cells of a program. -/
def cells : List Ins → List Term
  | [] => []
  | .push u :: p => (S ⬝ S ⬝ ParityLoad.push u) :: S :: cells p
  | .run :: p => β :: cells p
  | .wait :: p => ParityLoad.wait :: cells p

/-- `tp` is the nested tape of the cells. -/
theorem tp_eq (U : Term) : ∀ p, tp U p = tape (cells p) U
  | [] => rfl
  | .push u :: p => by simp only [tp, cells, tape, tp_eq U p]
  | .run :: p => by simp only [tp, cells, tape, tp_eq U p]
  | .wait :: p => by simp only [tp, cells, tape, tp_eq U p]

/-- The cells of a program are pure S if its codes are. -/
theorem pure_cells : ∀ {p : List Ins}, (∀ u, .push u ∈ p → PureS u) → ∀ c ∈ cells p, PureS c
  | [], _, _, h => by simp [cells] at h
  | i :: p, hp, c, h => by
    have ih := pure_cells (p := p) fun u hu => hp u (List.mem_cons_of_mem _ hu)
    cases i with
    | push u =>
      have hu : PureS u := hp u (List.mem_cons_self ..)
      simp only [cells, List.mem_cons] at h
      rcases h with rfl | rfl | h
      · exact .app (.app .S .S) (.app (.app .S (.app .S (.app .S .S))) hu)
      · exact .S
      · exact ih c h
    | run =>
      simp only [cells, List.mem_cons] at h
      rcases h with rfl | h
      · exact pure_β
      · exact ih c h
    | wait =>
      simp only [cells, List.mem_cons] at h
      rcases h with rfl | h
      · exact .app .S (.app .S .S)
      · exact ih c h

/-- A label: the code of a `push` and the rest of the program after it. -/
abbrev Label := Term × List Ins

/-- A configuration of the model: the rest of the program and the stack of labels. -/
structure Cfg where
  pc : List Ins
  stk : List Label

/-- What an executed instruction did. -/
inductive Ev
  | push
  | wait
  | pop
  | exit
  deriving DecidableEq

/-- One instruction of the model. -/
inductive Step : Cfg → Ev → Cfg → Prop
  | push (u : Term) (p : List Ins) (s : List Label) : Step ⟨.push u :: p, s⟩ .push ⟨p, (u, p) :: s⟩
  | wait (p : List Ins) (s : List Label) : Step ⟨.wait :: p, s⟩ .wait ⟨p, s⟩
  | pop (p : List Ins) (u : Term) (q : List Ins) (s : List Label) : Step ⟨.run :: p, (u, q) :: s⟩ .pop ⟨q, s⟩
  | exit (p : List Ins) : Step ⟨.run :: p, []⟩ .exit ⟨p, []⟩

/-- A run of the model, with the list of what was done. -/
inductive Exec : Cfg → List Ev → Cfg → Prop
  | nil (c : Cfg) : Exec c [] c
  | cons {c c₁ c₂ : Cfg} {e : Ev} {es : List Ev} : Step c e c₁ → Exec c₁ es c₂ → Exec c (e :: es) c₂

theorem Exec.append {a b c : Cfg} {es fs : List Ev} (h : Exec a es b) (h' : Exec b fs c) : Exec a (es ++ fs) c := by
  induction h with
  | nil _ => exact h'
  | cons s _ ih => exact .cons s (ih h')

/-- The model is deterministic. -/
theorem Step.det {c a b : Cfg} {e f : Ev} (h : Step c e a) (h' : Step c f b) : e = f ∧ a = b := by
  cases h <;> cases h' <;> exact ⟨rfl, rfl⟩

/-- Two runs of the model from one configuration to the end of the program are the same run. -/
theorem Exec.det {c a : Cfg} {es : List Ev} (h : Exec c es a) : ∀ {b : Cfg} {fs : List Ev},
    Exec c fs b → a.pc = [] → b.pc = [] → es = fs ∧ a = b := by
  induction h with
  | nil c =>
    intro b fs h' ha _
    cases h' with
    | nil _ => exact ⟨rfl, rfl⟩
    | cons s _ => cases s <;> cases ha
  | cons s _ ih =>
    intro b fs h' ha hb
    cases h' with
    | nil _ => cases s <;> cases hb
    | cons s' h'' =>
      obtain ⟨rfl, rfl⟩ := s.det s'
      obtain ⟨rfl, e⟩ := ih h'' ha hb
      exact ⟨rfl, e⟩

/-- The model stops only at the end of the program. -/
theorem Step.total : ∀ (i : Ins) (p : List Ins) (s : List Label), ∃ e c, Step ⟨i :: p, s⟩ e c
  | .push u, p, s => ⟨_, _, .push u p s⟩
  | .wait, p, s => ⟨_, _, .wait p s⟩
  | .run, p, [] => ⟨_, _, .exit p⟩
  | .run, p, (u, q) :: s => ⟨_, _, .pop p u q s⟩

/-! ## The representation -/

/-- The stack as one term, over the base `S (β B)`; `U` is the end of the tape. -/
def layers (U B : Term) : List Label → Term
  | [] => S ⬝ (β ⬝ B)
  | (u, q) :: s => ParityLoad.push u ⬝ (S ⬝ tp U q) ⬝ layers U B s

/-- The term `t` represents the configuration `c`: the tape from `pc` on, applied to the stack, a second argument
and further ones. -/
def At (U B : Term) (c : Cfg) (t : Term) : Prop :=
  ∃ y r, t = (layers U B c.stk :: y :: r).foldl Term.app (tp U c.pc)

/-- The number of head steps of an instruction. -/
def cost : Ev → Nat
  | .push => 3
  | .wait => 3
  | .pop => 10
  | .exit => 11

/-- The number of head steps of a run of the model. -/
def costs : List Ev → Nat
  | [] => 0
  | e :: es => cost e + costs es

theorem costs_append : ∀ es fs, costs (es ++ fs) = costs es + costs fs
  | [], fs => (Nat.zero_add _).symm
  | e :: es, fs => by simp only [List.cons_append, costs, costs_append es fs, Nat.add_assoc]

/-! ### The four head runs, for all terms -/

/-- `D = x (S x) (T x)`, the first argument that `β` gives to `x`. -/
def dd (T x : Term) : Term := x ⬝ (S ⬝ x) ⬝ (T ⬝ x)

/-- `push`: one argument is enough. -/
theorem hd_push (u T x : Term) : Hd 3 ((S ⬝ S ⬝ ParityLoad.push u) ⬝ (S ⬝ T) ⬝ x)
    (T ⬝ (ParityLoad.push u ⬝ (S ⬝ T) ⬝ x) ⬝ (x ⬝ (ParityLoad.push u ⬝ (S ⬝ T) ⬝ x))) := .of_runH rfl

/-- `wait` needs two arguments and keeps them. -/
theorem hd_wait (T x y : Term) : Hd 3 (ParityLoad.wait ⬝ T ⬝ x ⬝ y) (T ⬝ x ⬝ y ⬝ (x ⬝ (T ⬝ x) ⬝ y)) := .of_runH rfl

/-- `run` on a layer: the head goes to the return address, with the stack below the layer. -/
theorem hd_pop (T u Q x : Term) :
    Hd 10 (β ⬝ T ⬝ (ParityLoad.push u ⬝ (S ⬝ Q) ⬝ x))
      (Q ⬝ x ⬝ (u ⬝ (S ⬝ Q) ⬝ x) ⬝ (u ⬝ (S ⬝ Q) ⬝ (S ⬝ Q ⬝ (u ⬝ (S ⬝ Q))) ⬝ x) ⬝
        dd T (ParityLoad.push u ⬝ (S ⬝ Q) ⬝ x) ⬝
        (T ⬝ (ParityLoad.push u ⬝ (S ⬝ Q) ⬝ x) ⬝ dd T (ParityLoad.push u ⬝ (S ⬝ Q) ⬝ x))) := .of_runH rfl

/-- `run` on the base: the head goes on, with the base still first. -/
theorem hd_exit (T B : Term) : ∃ z w v, Hd 11 (β ⬝ T ⬝ (S ⬝ (β ⬝ B)))
    (T ⬝ (S ⬝ (β ⬝ B)) ⬝ dd T (S ⬝ (β ⬝ B)) ⬝ z ⬝ w ⬝ v) :=
  ⟨T ⬝ (S ⬝ (β ⬝ B)) ⬝ dd T (S ⬝ (β ⬝ B)) ⬝ (S ⬝ (T ⬝ (S ⬝ (β ⬝ B)) ⬝ dd T (S ⬝ (β ⬝ B)))) ⬝
      (B ⬝ (T ⬝ (S ⬝ (β ⬝ B)) ⬝ dd T (S ⬝ (β ⬝ B)))), _, _, .of_runH rfl⟩

/-- **One instruction.** -/
theorem sim_step {U B : Term} {c c' : Cfg} {e : Ev} (h : Step c e c') {t : Term} (ht : At U B c t) :
    ∃ t', Hd (cost e) t t' ∧ At U B c' t' := by
  obtain ⟨y, r, rfl⟩ := ht
  cases h with
  | push u p s => exact ⟨_, (hd_push u (tp U p) (layers U B s)).apps (y :: r), _, y :: r, rfl⟩
  | wait p s => exact ⟨_, (hd_wait (tp U p) (layers U B s) y).apps r, y, _ :: r, rfl⟩
  | pop p u q s =>
    exact ⟨_, (hd_pop (tp U p) u (tp U q) (layers U B s)).apps (y :: r), _, _ :: _ :: _ :: y :: r, rfl⟩
  | exit p =>
    obtain ⟨z, w, v, hd⟩ := hd_exit (tp U p) B
    exact ⟨_, hd.apps (y :: r), _, z :: w :: v :: y :: r, rfl⟩

/-- **Simulation.**  Every run of the model is a head run of exactly `costs es` steps from every term that represents its
start to one that represents its end; all terms before the last have head `S`. -/
theorem sim {U B : Term} {c c' : Cfg} {es : List Ev} (h : Exec c es c') :
    ∀ {t : Term}, At U B c t → ∃ t', Hd (costs es) t t' ∧ At U B c' t' := by
  induction h with
  | nil c => exact fun ht => ⟨_, .refl _, ht⟩
  | cons s _ ih =>
    intro t ht
    obtain ⟨t₁, h1, a1⟩ := sim_step s ht
    obtain ⟨t₂, h2, a2⟩ := ih a1
    exact ⟨t₂, h1.trans h2, a2⟩

/-! ## The base -/

/-- A program on the tape, after the base cells `X_S`, `β`. -/
def full (U : Term) (p : List Ins) : Term := ParityLoad.push S ⬝ (β ⬝ tp U p)

/-- `X_S` pushes `S (β T)`. -/
theorem hd_base (T x : Term) : ∃ z, Hd 4 (ParityLoad.push S ⬝ (β ⬝ T) ⬝ x) (β ⬝ T ⬝ (S ⬝ (β ⬝ T)) ⬝ x ⬝ z) :=
  ⟨_, .of_runH rfl⟩

/-- **The base.**  On any first argument `x`, and any further ones, the base cells set up the empty stack in `15` steps. -/
theorem start (U : Term) (p : List Ins) (x : Term) (r : List Term) :
    ∃ t, Hd 15 ((x :: r).foldl Term.app (full U p)) t ∧ At U (tp U p) ⟨p, []⟩ t := by
  obtain ⟨z, h1⟩ := hd_base (tp U p) x
  obtain ⟨z', w, v, h2⟩ := hd_exit (tp U p) (tp U p)
  exact ⟨_, (h1.apps r).trans (h2.apps (x :: z :: r)), _, z' :: w :: v :: x :: z :: r, rfl⟩

/-- A run of the parity reader as a head run: after a pure-S word `w` with a pure-S tail, the head is at the rest `u` of
the tape, for every `u`, with at least two arguments. -/
theorem reader_hd {V w st : List Term} {t₀ : Nat} {ts : List Nat} (h : Run V w t₀ ts st)
    (hV : ∀ v ∈ V, PureS v) (hw : ∀ c ∈ w, PureS c) (u : Term) :
    ∃ x y r, Hd (t₀ + ts.sum) ((tape w u :: V).foldl Term.app Rdr) ((x :: y :: r).foldl Term.app u) := by
  obtain ⟨x, y, r, rfl⟩ := Run.two h
  have ht := h.terms hV hw u
  exact ⟨_, _, _, .of_iter ht.1 ht.2⟩

/-- **After the reader.**  After every word that the reader reads (pure-S word and tail), a program can follow. -/
theorem start_reader {V w st : List Term} {t₀ : Nat} {ts : List Nat} (h : Run V w t₀ ts st)
    (hV : ∀ v ∈ V, PureS v) (hw : ∀ c ∈ w, PureS c) (U : Term) (p : List Ins) :
    ∃ t, Hd (t₀ + ts.sum + 15) ((tape w (full U p) :: V).foldl Term.app Rdr) t ∧ At U (tp U p) ⟨p, []⟩ t := by
  obtain ⟨x, y, r, h1⟩ := reader_hd h hV hw (full U p)
  obtain ⟨t, h2, a⟩ := start U p x (y :: r)
  exact ⟨t, h1.trans h2, a⟩

/-- The empty word: the reader reaches its tape after `18` steps, for every tail. -/
theorem reader_empty (V : List Term) : ∃ st, Run V [] 18 [] st := by
  obtain ⟨_, _, ⟨s, h, _⟩, _⟩ := first .keep V
  exact ⟨s, s, h, .nil _⟩

/-! ## Pushes, waits and one `run` loop `2ⁿ` times -/

/-- `m` waits, then `run`, then `p`. -/
def tailOf (m : Nat) (p : List Ins) : List Ins := List.replicate m .wait ++ .run :: p

/-- One push for each code of `us`, then `m` waits, `run` and `p`. -/
def loopOf (us : List Term) (m : Nat) (p : List Ins) : List Ins := us.map .push ++ tailOf m p

theorem waits_exec (m : Nat) (p : List Ins) (s : List Label) :
    ∃ es, Exec ⟨tailOf m p, s⟩ es ⟨.run :: p, s⟩ ∧ es.count .pop = 0 ∧ es.count .exit = 0 ∧ costs es = 3 * m := by
  induction m with
  | zero => exact ⟨[], .nil _, rfl, rfl, rfl⟩
  | succ m ih =>
    obtain ⟨es, h, h1, h2, h3⟩ := ih
    refine ⟨.wait :: es, .cons (.wait (tailOf m p) s) h, ?_, ?_, ?_⟩
    · rw [List.count_cons_of_ne (by decide), h1]
    · rw [List.count_cons_of_ne (by decide), h2]
    · simp only [costs, cost, h3]; omega

/-- The loop, from any stack, up to the moment when `run` meets that stack: `2ⁿ - 1` pops. -/
theorem loop_exec (m : Nat) (p : List Ins) : ∀ (us : List Term) (s : List Label),
    ∃ es, Exec ⟨loopOf us m p, s⟩ es ⟨.run :: p, s⟩ ∧ es.count .pop + 1 = 2 ^ us.length ∧ es.count .exit = 0 ∧
      costs es + 13 = 2 ^ us.length * (13 + 3 * m)
  | [], s => by
    obtain ⟨es, h, h1, h2, h3⟩ := waits_exec m p s
    exact ⟨es, h, by rw [h1]; rfl, h2, by rw [h3]; simp only [List.length_nil, Nat.pow_zero]; omega⟩
  | u :: us, s => by
    obtain ⟨es, h, h1, h2, h3⟩ := loop_exec m p us ((u, loopOf us m p) :: s)
    obtain ⟨fs, g, g1, g2, g3⟩ := loop_exec m p us s
    refine ⟨.push :: (es ++ .pop :: fs), .cons (.push u _ s) (h.append (.cons (.pop p u _ s) g)), ?_, ?_, ?_⟩
    · rw [List.count_cons_of_ne (by decide), List.count_append, List.count_cons_self, List.length_cons, Nat.pow_succ]
      omega
    · rw [List.count_cons_of_ne (by decide), List.count_append, List.count_cons_of_ne (by decide), h2, g2]
    · simp only [costs, costs_append, cost, List.length_cons, Nat.pow_succ]
      have e : 2 ^ us.length * 2 * (13 + 3 * m) = 2 ^ us.length * (13 + 3 * m) + 2 ^ us.length * (13 + 3 * m) := by
        rw [Nat.mul_right_comm]; omega
      rw [e]
      omega

/-- **`2ⁿ` turns.**  `n` pushes (of any codes), `m` waits and one `run`, from the empty stack: the `run` is executed exactly
`2ⁿ` times, `2ⁿ - 1` times to pop and once to go on; then the stack is empty again and the rest `p` follows.  The head
run takes `2ⁿ (13 + 3 m) - 2` steps. -/
theorem loop_count (us : List Term) (m : Nat) (p : List Ins) :
    ∃ es, Exec ⟨loopOf us m p, []⟩ es ⟨p, []⟩ ∧ es.count .pop + es.count .exit = 2 ^ us.length ∧
      es.count .exit = 1 ∧ costs es + 2 = 2 ^ us.length * (13 + 3 * m) := by
  obtain ⟨es, h, h1, h2, h3⟩ := loop_exec m p us []
  refine ⟨es ++ [.exit], h.append (.cons (.exit p) (.nil _)), ?_, ?_, ?_⟩
  · have : List.count Ev.pop [Ev.exit] = 0 := rfl
    have : List.count Ev.exit [Ev.exit] = 1 := rfl
    rw [List.count_append, List.count_append]
    omega
  · rw [List.count_append, h2]; rfl
  · rw [costs_append]; simp only [costs, cost]; omega

/-- **The loop on head reduction.**  With the combinator `K` at the end of the tape: after a pure-S word that the reader reads
in `N` steps, the base and the loop, `K` first comes to the head after `N + 13 + 2ⁿ (13 + 3 m)` steps. -/
theorem loop_reader {V w st : List Term} {t₀ : Nat} {ts : List Nat} (h : Run V w t₀ ts st)
    (hV : ∀ v ∈ V, PureS v) (hw : ∀ c ∈ w, PureS c) (us : List Term) (m : Nat) :
    FirstK ((tape w (full K (loopOf us m [])) :: V).foldl Term.app Rdr)
      (t₀ + ts.sum + 13 + 2 ^ us.length * (13 + 3 * m)) := by
  obtain ⟨t, h1, a⟩ := start_reader h hV hw K (loopOf us m [])
  obtain ⟨es, he, -, -, hc⟩ := loop_count us m []
  obtain ⟨t', h2, y, r, rfl⟩ := sim he a
  have hh := ((h1.trans h2).cast (m := t₀ + ts.sum + 13 + 2 ^ us.length * (13 + 3 * m)) (by omega)).iter
  refine ⟨⟨_, hh.1, hdK_foldl _ rfl⟩, fun k hk => ?_⟩
  obtain ⟨v, hv, hs⟩ := hh.2 k hk
  exact ⟨v, hv, hdK_of_hdS hs⟩

/-! ## Every program ends -/

/-- The weight of the labels on a stack. -/
def wts : List Label → Nat
  | [] => 0
  | l :: s => (2 ^ l.2.length - 1) + wts s

/-- The weight of a configuration. -/
def wt (c : Cfg) : Nat := (2 ^ c.pc.length - 1) + wts c.stk

theorem two_pos (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide)

/-- Every instruction lowers the weight. -/
theorem Step.wt_lt {c c' : Cfg} {e : Ev} (h : Step c e c') : wt c' < wt c := by
  cases h with
  | push u p s => have := two_pos p.length; simp only [wt, wts, List.length_cons, Nat.pow_succ]; omega
  | wait p s => have := two_pos p.length; simp only [wt, List.length_cons, Nat.pow_succ]; omega
  | pop p u q s => have := two_pos p.length; simp only [wt, wts, List.length_cons, Nat.pow_succ]; omega
  | exit p => have := two_pos p.length; simp only [wt, wts, List.length_cons, Nat.pow_succ]; omega

theorem Exec.wt_le {a b : Cfg} {es : List Ev} (h : Exec a es b) : wt b + es.length ≤ wt a := by
  induction h with
  | nil _ => exact Nat.le_refl _
  | cons s _ ih => have := s.wt_lt; rw [List.length_cons]; omega

/-- **There is only one run of the model between two configurations.** -/
theorem Exec.uniq {a b : Cfg} {es : List Ev} (h : Exec a es b) : ∀ {fs : List Ev}, Exec a fs b → es = fs := by
  induction h with
  | nil c =>
    intro fs h'
    have := h'.wt_le
    cases fs with
    | nil => rfl
    | cons _ _ => rw [List.length_cons] at this; omega
  | cons s h ih =>
    intro fs h'
    cases h' with
    | nil _ => have := h.wt_le; have := s.wt_lt; omega
    | cons s' h'' =>
      obtain ⟨rfl, rfl⟩ := s.det s'
      rw [ih h'']

theorem ends : ∀ (n : Nat) (c : Cfg), wt c ≤ n → ∃ es s, Exec c es ⟨[], s⟩
  | _, ⟨[], s⟩, _ => ⟨[], s, .nil _⟩
  | 0, ⟨i :: p, s⟩, h => by
    obtain ⟨e, c, hs⟩ := Step.total i p s
    exact absurd hs.wt_lt (by omega)
  | n + 1, ⟨i :: p, s⟩, h => by
    obtain ⟨e, c, hs⟩ := Step.total i p s
    have hl := hs.wt_lt
    obtain ⟨es, s', he⟩ := ends n c (by omega)
    exact ⟨e :: es, s', .cons hs he⟩

/-- **Every program ends**: from the empty stack, the model reaches the end of the program in fewer than `2 ^ length`
instructions.  (The stack need not be empty then.) -/
theorem terminates (p : List Ins) : ∃ es s, Exec ⟨p, []⟩ es ⟨[], s⟩ ∧ es.length < 2 ^ p.length := by
  obtain ⟨es, s, h⟩ := ends _ ⟨p, []⟩ (Nat.le_refl _)
  have := h.wt_le
  have := two_pos p.length
  simp only [wt, wts] at *
  exact ⟨es, s, h, by omega⟩

theorem loop_len (p : List Ins) : ∀ (us : List Term) (s : List Label),
    ∃ es, Exec ⟨loopOf us 0 p, s⟩ es ⟨.run :: p, s⟩ ∧ es.length + 2 = 2 ^ (us.length + 1)
  | [], s => ⟨[], .nil _, rfl⟩
  | u :: us, s => by
    obtain ⟨es, h, h1⟩ := loop_len p us ((u, loopOf us 0 p) :: s)
    obtain ⟨fs, g, g1⟩ := loop_len p us s
    refine ⟨.push :: (es ++ .pop :: fs), .cons (.push u _ s) (h.append (.cons (.pop p u _ s) g)), ?_⟩
    rw [List.length_cons, List.length_append, List.length_cons, List.length_cons, Nat.pow_succ]
    omega

/-- **The bound is sharp**: pushes followed by one `run`, a program of length `n`, take `2ⁿ - 1` instructions. -/
theorem bound_sharp (us : List Term) : ∃ es, Exec ⟨loopOf us 0 [], []⟩ es ⟨[], []⟩ ∧
    es.length + 1 = 2 ^ (loopOf us 0 []).length := by
  obtain ⟨es, h, h1⟩ := loop_len [] us []
  refine ⟨es ++ [.exit], h.append (.cons (.exit []) (.nil _)), ?_⟩
  have e : (loopOf us 0 []).length = us.length + 1 := by simp [loopOf, tailOf]
  rw [e, List.length_append, ← h1]
  rfl

/-! ## The depth of the stack -/

/-- The number of pushes in a program. -/
def pushes : List Ins → Nat
  | [] => 0
  | .push _ :: p => pushes p + 1
  | .run :: p => pushes p
  | .wait :: p => pushes p

/-- Below every label there is room for the pushes after its return address. -/
def Fits (N : Nat) : List Label → Prop
  | [] => True
  | l :: s => s.length + pushes l.2 ≤ N ∧ Fits N s

theorem Step.fits {N : Nat} {c c' : Cfg} {e : Ev} (h : Step c e c') (h1 : c.stk.length + pushes c.pc ≤ N)
    (h2 : Fits N c.stk) : c'.stk.length + pushes c'.pc ≤ N ∧ Fits N c'.stk := by
  cases h with
  | push u p s =>
    simp only [pushes] at h1
    exact ⟨by simp only [List.length_cons]; omega, by show s.length + pushes p ≤ N; omega, h2⟩
  | wait p s => exact ⟨h1, h2⟩
  | pop p u q s => exact h2
  | exit p => exact ⟨h1, h2⟩

theorem Exec.fits {N : Nat} {c c' : Cfg} {es : List Ev} (h : Exec c es c') : c.stk.length + pushes c.pc ≤ N →
    Fits N c.stk → c'.stk.length + pushes c'.pc ≤ N := by
  induction h with
  | nil _ => exact fun h1 _ => h1
  | cons s _ ih => exact fun h1 h2 => ih (s.fits h1 h2).1 (s.fits h1 h2).2

/-- **The depth is bounded by the program**: from the empty stack, there are never more labels than the program has pushes. -/
theorem depth {p : List Ins} {c : Cfg} {es : List Ev} (h : Exec ⟨p, []⟩ es c) : c.stk.length ≤ pushes p := by
  have := h.fits (N := pushes p) (by simp) trivial
  omega

/-- **On head reduction**: after every pure-S word that the reader reads, the base and any program, the head comes to the
combinator `K` at the end of the tape. -/
theorem reader_terminates {V w st : List Term} {t₀ : Nat} {ts : List Nat} (h : Run V w t₀ ts st)
    (hV : ∀ v ∈ V, PureS v) (hw : ∀ c ∈ w, PureS c) (p : List Ins) :
    ∃ N, FirstK ((tape w (full K p) :: V).foldl Term.app Rdr) N := by
  obtain ⟨t, h1, a⟩ := start_reader h hV hw K p
  obtain ⟨es, s, he, -⟩ := terminates p
  obtain ⟨t', h2, y, r, rfl⟩ := sim he a
  have hh := (h1.trans h2).iter
  refine ⟨_, ⟨_, hh.1, hdK_foldl _ rfl⟩, fun k hk => ?_⟩
  obtain ⟨v, hv, hs⟩ := hh.2 k hk
  exact ⟨v, hv, hdK_of_hdS hs⟩

/-! ## The converse: the head is at a configuration only when the model is -/

section Converse
set_option linter.unusedSimpArgs false

/-- The arguments of a term. -/
def sp : Term → List Term
  | app f x => sp f ++ [x]
  | _ => []

theorem sp_fold (r : List Term) : ∀ t : Term, sp (r.foldl Term.app t) = sp t ++ r := by
  induction r with
  | nil => intro t; simp
  | cons a r ih => intro t; rw [List.foldl_cons, ih]; simp [sp]

theorem tpK_ne (p : List Ins) : tp K p ≠ S ∧ tp K p ≠ S ⬝ S ∧ tp K p ≠ A ∧ (∀ u, tp K p ≠ ParityLoad.push u) ∧ (∀ u, tp K p ≠ S ⬝ u) := by
  have H : ∀ p, tp K p ≠ S := by
    intro p; rcases p with _ | ⟨_ | _ | _, p⟩ <;> simp [tp]
  refine ⟨H p, ?_, ?_, ?_, ?_⟩ <;> rcases p with _ | ⟨_ | _ | _, p⟩ <;>
    simp [tp, A, ParitySwitch.β, ParityLoad.push, ParityLoad.wait, H]

/-- With `K` at the end, the tape determines the program. -/
theorem tp_inj : ∀ {p q : List Ins}, tp K p = tp K q → p = q
  | [], [], _ => rfl
  | [], i :: q, h => by cases i <;> simp [tp] at h
  | i :: p, [], h => by cases i <;> simp [tp] at h
  | i :: p, j :: q, h => by
    cases i <;> cases j <;> simp [tp, A, ParitySwitch.β, ParityLoad.push, ParityLoad.wait] at h
    · obtain ⟨h1, h2⟩ := h; rw [h1, tp_inj h2]
    · rw [tp_inj h]
    · rw [tp_inj h]

theorem layers_inj {B : Term} : ∀ {s s' : List Label}, layers K B s = layers K B s' → s = s'
  | [], [], _ => rfl
  | [], l :: s, h => by simp [layers, ParityLoad.push] at h
  | l :: s, [], h => by simp [layers, ParityLoad.push] at h
  | (u, q) :: s, (u', q') :: s', h => by
    simp [layers, ParityLoad.push] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [h1, tp_inj h2, layers_inj h3]

/-- What `At` says about the head and the arguments. -/
def Sh (B : Term) (c : Cfg) (h : Bool) (l : List Term) : Prop :=
  match c.pc with
  | [] => h = true
  | .push u :: p => h = false ∧ ∃ y r, l = S :: ParityLoad.push u :: (S ⬝ tp K p) :: layers K B c.stk :: y :: r
  | .run :: p => h = false ∧ ∃ y r, l = A :: tp K p :: layers K B c.stk :: y :: r
  | .wait :: p => h = false ∧ ∃ y r, l = (S ⬝ S) :: tp K p :: layers K B c.stk :: y :: r

theorem At.sh {B : Term} {c : Cfg} {v : Term} (h : At K B c v) : Sh B c (hdK v) (sp v) := by
  obtain ⟨y, r, rfl⟩ := h
  rcases c with ⟨_ | ⟨_ | _ | _, p⟩, s⟩
  · exact hdK_foldl _ rfl
  all_goals exact ⟨hdK_of_hdS (hdS_foldl _ rfl), y, r, by rw [sp_fold]; rfl⟩

/-- **With `K` at the end, a term is at no more than one configuration.** -/
theorem At.inj {B : Term} {c c' : Cfg} {v : Term} (h : At K B c v) (h' : At K B c' v) : c = c' := by
  have a := h.sh
  have a' := h'.sh
  have hsp : c.pc = [] → c'.pc = [] → c = c' := by
    intro e e'
    obtain ⟨y, r, rfl⟩ := h
    obtain ⟨y', r', hh⟩ := h'
    rcases c with ⟨p, s⟩; rcases c' with ⟨p', s'⟩
    cases e; cases e'
    have := congrArg sp hh
    rw [sp_fold, sp_fold] at this
    simp [tp, sp] at this
    rw [layers_inj this.1]
  rcases c with ⟨_ | ⟨_ | _ | _, p⟩, s⟩ <;> rcases c' with ⟨_ | ⟨_ | _ | _, p'⟩, s'⟩ <;>
    simp only [Sh] at a a'
  · exact hsp rfl rfl
  all_goals try (rw [a] at a'; simp at a'; done)
  all_goals try (rw [a'] at a; simp at a; done)
  all_goals
    obtain ⟨-, y, r, e⟩ := a
    obtain ⟨-, y', r', e'⟩ := a'
    rw [e] at e'
    simp [A, ParityLoad.push] at e'
  · obtain ⟨h1, h2, h3, -⟩ := e'; rw [h1, tp_inj h2, layers_inj h3]
  · obtain ⟨h2, h3, -⟩ := e'; rw [tp_inj h2, layers_inj h3]
  · obtain ⟨h2, h3, -⟩ := e'; rw [tp_inj h2, layers_inj h3]

/-- A term with these arguments is at no configuration. -/
theorem no_sh {B v : Term} (hk : hdK v = false) {a b c : Term} {l : List Term} (e : sp v = a :: b :: c :: l)
    (h1 : a = S → (∀ u, b ≠ ParityLoad.push u) ∨ ∀ p, c ≠ S ⬝ tp K p)
    (h2 : a = A → ∀ s, c ≠ layers K B s)
    (h3 : a = S ⬝ S → (∀ p, b ≠ tp K p) ∨ ∀ s, c ≠ layers K B s) (c' : Cfg) : ¬ At K B c' v := by
  intro h
  have a' := h.sh
  rw [hk, e] at a'
  rcases c' with ⟨_ | ⟨_ | _ | _, p⟩, s⟩ <;> simp only [Sh] at a'
  · cases a'
  · obtain ⟨-, y, r, e⟩ := a'
    simp only [List.cons.injEq] at e
    rcases h1 e.1 with h | h
    · exact h _ e.2.1
    · exact h _ e.2.2.1
  · obtain ⟨-, y, r, e⟩ := a'
    simp only [List.cons.injEq] at e
    exact h2 e.1 _ e.2.2.1
  · obtain ⟨-, y, r, e⟩ := a'
    simp only [List.cons.injEq] at e
    rcases h3 e.1 with h | h
    · exact h _ e.2.1
    · exact h _ e.2.2.1

theorem lay_ne (B : Term) (s : List Label) : layers K B s ≠ S ∧ layers K B s ≠ S ⬝ S ∧ layers K B s ≠ A ∧
    (∀ u, layers K B s ≠ ParityLoad.push u) ∧ (∀ p, layers K B s ≠ tp K p) := by
  have H : ∀ s, layers K B s ≠ S ∧ layers K B s ≠ S ⬝ S := by
    intro s; rcases s with _ | ⟨⟨u, q⟩, s⟩ <;> simp [layers, ParitySwitch.β, ParityLoad.push]
  refine ⟨(H s).1, (H s).2, ?_, ?_, ?_⟩
  · rcases s with _ | ⟨⟨u, q⟩, s⟩ <;> simp [layers, A, ParitySwitch.β, ParityLoad.push]
  · intro u; rcases s with _ | ⟨⟨u, q⟩, s⟩ <;> simp [layers, ParitySwitch.β, ParityLoad.push]
  · intro p; rcases s with _ | ⟨⟨u, q⟩, s⟩ <;> rcases p with _ | ⟨_ | _ | _, p⟩ <;>
      simp [layers, tp, A, ParitySwitch.β, ParityLoad.push, ParityLoad.wait]

/-- **Strictly inside an instruction the head run is at no configuration.** -/
theorem inside {B : Term} {c c' : Cfg} {e : Ev} (h : Step c e c') {t : Term} (ht : At K B c t) {k : Nat} (h0 : 0 < k)
    (hk : k < cost e) {v : Term} (hv : _root_.iter k t = some v) (c'' : Cfg) : ¬ At K B c'' v := by
  obtain ⟨y, r, rfl⟩ := ht
  have key : ∀ {n : Nat} {a b : Term} {l : List Term}, runH n a = some b → _root_.iter n (l.foldl Term.app a) = some v →
      v = l.foldl Term.app b := fun ha hv => Option.some.inj (hv.symm.trans ((Hd.of_runH ha).apps _).iter.1)
  have t6 : ∀ p, S ≠ tp K p := fun p h => (tpK_ne p).1 h.symm
  cases h with
  | push u p s =>
    obtain ⟨t1, t2, t3, t4, t5⟩ := tpK_ne p
    have hk' : k < 3 := hk
    rcases k with _ | _ | _ | k
    all_goals first
      | omega
      | (cases key (a := (S ⬝ S ⬝ ParityLoad.push u) ⬝ (S ⬝ tp K p) ⬝ layers K B s) (l := y :: r) rfl hv
         refine no_sh (hdK_of_hdS (hdS_foldl _ rfl)) (by rw [sp_fold]; rfl) ?_ ?_ ?_ c'' <;> intro h <;> first
           | exact absurd h t3
           | exact absurd (Term.app.inj h).2 (lay_ne B _).1
           | (simp [A, ParityLoad.push, ParitySwitch.β, t1, t2, t3] at h; done)
           | (simp [A, ParityLoad.push, ParitySwitch.β, t1, t2, t3, t4, t5]; done))
  | wait p s =>
    obtain ⟨t1, t2, t3, t4, t5⟩ := tpK_ne p
    obtain ⟨l1, l2, l3, l4, l5⟩ := lay_ne B s
    have hk' : k < 3 := hk
    rcases k with _ | _ | _ | k
    all_goals first
      | omega
      | (cases key (a := ParityLoad.wait ⬝ tp K p ⬝ layers K B s ⬝ y) (l := r) rfl hv
         refine no_sh (hdK_of_hdS (hdS_foldl _ rfl)) (by rw [sp_fold]; rfl) ?_ ?_ ?_ c'' <;> intro h <;> first
           | exact absurd h t3
           | exact absurd (Term.app.inj h).2 (lay_ne B _).1
           | (simp [A, ParityLoad.push, ParitySwitch.β, t1, t2, t3] at h; done)
           | (simp [A, ParityLoad.push, ParitySwitch.β, t1, t2, t3, t4, t5, l1, l2, l3, l4]; done))
  | pop p u q s =>
    obtain ⟨t1, t2, t3, t4, t5⟩ := tpK_ne q
    have t7 : ∀ a p, S ⬝ a ≠ tp K p := fun a p h => (tpK_ne p).2.2.2.2 a h.symm
    have hk' : k < 10 := hk
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals first
      | omega
      | (cases key (a := ParitySwitch.β ⬝ tp K p ⬝ (ParityLoad.push u ⬝ (S ⬝ tp K q) ⬝ layers K B s)) (l := y :: r) rfl hv
         refine no_sh (hdK_of_hdS (hdS_foldl _ rfl)) (by rw [sp_fold]; rfl) ?_ ?_ ?_ c'' <;> intro h <;> first
           | exact absurd h t3
           | exact absurd (Term.app.inj h).2 (lay_ne B _).1
           | (simp [A, ParityLoad.push, ParitySwitch.β, t1, t2, t3] at h; done)
           | (simp [A, ParityLoad.push, ParitySwitch.β, t1, t2, t3, t4, t5, t6, t7]; done))
  | exit p =>
    obtain ⟨t1, t2, t3, t4, t5⟩ := tpK_ne p
    have t8 : ∀ a b s, tp K p ⬝ a ⬝ b ≠ layers K B s := by
      intro a b s
      rcases s with _ | ⟨⟨u, q⟩, s⟩
      · simp [layers]
      · intro h; simp only [layers, Term.app.injEq] at h; exact t4 _ h.1.1
    have hk' : k < 11 := hk
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals first
      | omega
      | (cases key (a := ParitySwitch.β ⬝ tp K p ⬝ (S ⬝ (ParitySwitch.β ⬝ B))) (l := y :: r) rfl hv
         refine no_sh (hdK_of_hdS (hdS_foldl _ rfl)) (by rw [sp_fold]; rfl) ?_ ?_ ?_ c'' <;> intro h <;> first
           | exact absurd h t3
           | exact absurd (Term.app.inj h).2 (lay_ne B _).1
           | (simp [A, ParityLoad.push, ParitySwitch.β, t1, t2, t3] at h; done)
           | (simp [A, ParityLoad.push, ParitySwitch.β, t1, t2, t3, t4, t5, t6, t8]; done))

/-- **The converse of `sim`**, with `K` at the end: if the head run is at a configuration `d` after `k` steps, up to the end of a
run `es` of the model, then an initial part `fs` of `es` leads to `d`, and `k = costs fs`. -/
theorem visits {B : Term} {c c' : Cfg} {es : List Ev} (h : Exec c es c') : ∀ {t : Term}, At K B c t → ∀ {k : Nat},
    k ≤ costs es → ∀ {v : Term}, _root_.iter k t = some v → ∀ {d : Cfg}, At K B d v →
    ∃ fs gs, es = fs ++ gs ∧ Exec c fs d ∧ k = costs fs := by
  induction h with
  | nil c =>
    intro t ht k hk v hv d hd
    cases Nat.le_zero.1 hk
    cases hv
    cases ht.inj hd
    exact ⟨[], [], rfl, .nil _, rfl⟩
  | @cons c c₁ c₂ e es s _ ih =>
    intro t ht k hk v hv d hd
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · cases hv
      cases ht.inj hd
      exact ⟨[], e :: es, rfl, .nil _, rfl⟩
    · rcases Nat.lt_or_ge k (cost e) with hlt | hge
      · exact absurd hd (inside s ht h0 hlt hv d)
      · obtain ⟨t₁, h1, a1⟩ := sim_step s ht
        obtain ⟨j, rfl⟩ : ∃ j, k = cost e + j := ⟨k - cost e, by omega⟩
        rw [iter_add, h1.iter.1, Option.bind_some] at hv
        obtain ⟨fs, gs, rfl, hf, rfl⟩ := ih a1 (by simp only [costs] at hk; omega) hv hd
        exact ⟨e :: fs, gs, rfl, .cons s hf, rfl⟩

/-- For a general end `U` a term can be at two configurations. -/
theorem ambiguous : ∃ U t, At U (tp U []) ⟨[], []⟩ t ∧ At U (tp U []) ⟨[.push S, .run], []⟩ t :=
  let U := S ⬝ S ⬝ ParityLoad.push S
  let L := S ⬝ (ParitySwitch.β ⬝ U)
  ⟨U, U ⬝ L ⬝ L ⬝ S ⬝ S, ⟨L, [S, S], rfl⟩, ⟨S, [S], rfl⟩⟩

end Converse

end ParityStack
