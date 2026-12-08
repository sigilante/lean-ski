import Ski.ParityLoad
open Term HnfS

/-!
# A call stack inside a pure-S head run (UNIV-P4-FEEDBACK §49)

Notes: `notes/UNIV-P4-FEEDBACK.md` §49, `notes/checks/univ/fb52_callstack.py`.

**Setting.**  Plain head reduction (`Ski.Fuel.step?`) of concrete terms.  The marker machine of `ParityReader`
reads every cell once; here the head comes back to cells it has run, so the tape is a fixed term, and "the head
is at a place of the tape" means that the term is the rest of the tape from that place, applied to arguments.
`Hd n t t'`: `n` head steps lead from `t` to `t'`, and all terms before `t'` have head `S`.

**Programs** are lists of three instructions, written on the tape by `tp`:
* `push u`: the cells `S S X_u` and `S`, with `X_u = push u = S (S (S S)) u` of `ParityLoad`, `u` any term;
* `run`: the cell `β`;
* `wait`: the cell `S (S S)`.

**The model.**  A configuration is the rest of the program and a stack of labels.  A label is the code `u` of a
`push` and the rest of the program after it, i.e. its return address.  `push` puts its label on the stack; `run`
takes off the top label and goes on after the `push` that made it, or, if the stack is empty, goes on after itself;
`wait` goes on.

**The representation.**  The stack is one term (`layers`): the empty stack is the base `S (β B)`, and a label
`(u, q)` on `x` is the layer `X_u (S T) x`, `T` the tape from `q` on.  A configuration is the tape from its place on,
applied to this term, a second argument and any further ones (`At`).  `run` runs the layer:
`X_u (S T) x A →⁴ S T (u (S T)) x ⋯ → T x ⋯`.

**Main theorems.**
* `sim`: every run of the model is a head run, with exactly `3` steps for `push`, `3` for `wait`, `10` for a `run` that
  pops and `11` for a `run` on the empty stack (`cost`).
* `start`, `start_reader`: the base cells `X_S β` set up the empty stack in `15` steps on any first argument; so a
  program can follow every word that the parity reader reads (pure-S tail and word).
* `loop_count`: `n` pushes, `m` waits and one `run` execute the `run` exactly `2ⁿ` times (`2ⁿ - 1` pops and one exit) and
  go on with the empty stack, in `2ⁿ (13 + 3 m) - 2` head steps (the model is deterministic, `Step.det`, `Exec.det`); `loop_reader`: the same after the reader, as the first
  arrival of the end of the tape.
* `terminates`, `reader_terminates`: **every program ends**, in the model within `3 ^ length` instructions, and so the
  head run reaches the end of the tape.

**What this is not.**  The labels are places of the program, and the program is fixed on the tape: no push depends on an
input or on a computed bit, and the switch of `ParitySwitch` is not combined with the stack here.  There is one stack.
`terminates` is a strict limit: these programs have no unbounded loop, let alone a universal one.  The arguments
beyond the first are not described; in particular nothing is said about their number, which grows (computed).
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
  | l :: s => 3 ^ l.2.length + wts s

/-- The weight of a configuration. -/
def wt (c : Cfg) : Nat := 3 ^ c.pc.length + wts c.stk

/-- Every instruction lowers the weight. -/
theorem Step.wt_lt {c c' : Cfg} {e : Ev} (h : Step c e c') : wt c' < wt c := by
  have pos : ∀ n, 0 < 3 ^ n := fun n => Nat.pow_pos (by decide)
  cases h with
  | push u p s =>
    have := pos p.length
    simp only [wt, wts, List.length_cons, Nat.pow_succ]; omega
  | wait p s =>
    have := pos p.length
    simp only [wt, List.length_cons, Nat.pow_succ]; omega
  | pop p u q s =>
    have := pos (Ins.run :: p).length
    simp only [wt, wts]; omega
  | exit p =>
    have := pos p.length
    simp only [wt, wts, List.length_cons, Nat.pow_succ]; omega

theorem ends : ∀ (n : Nat) (c : Cfg), wt c ≤ n →
    ∃ es s, Exec c es ⟨[], s⟩ ∧ es.length + 1 ≤ wt c
  | 0, c, h => by
    have : 0 < 3 ^ c.pc.length := Nat.pow_pos (by decide)
    simp only [wt] at h
    exact absurd h (by omega)
  | n + 1, ⟨[], s⟩, _ => ⟨[], s, .nil _, by simp only [wt, List.length_nil, Nat.pow_zero]; omega⟩
  | n + 1, ⟨i :: p, s⟩, h => by
    obtain ⟨e, c, hs⟩ := Step.total i p s
    have hl := hs.wt_lt
    obtain ⟨es, s', he, hb⟩ := ends n c (by omega)
    exact ⟨e :: es, s', .cons hs he, by rw [List.length_cons]; omega⟩

/-- **Every program ends**: from the empty stack, the model reaches the end of the program in fewer than `3 ^ length`
instructions.  (The stack need not be empty then.) -/
theorem terminates (p : List Ins) : ∃ es s, Exec ⟨p, []⟩ es ⟨[], s⟩ ∧ es.length < 3 ^ p.length := by
  obtain ⟨es, s, h, hb⟩ := ends _ ⟨p, []⟩ (Nat.le_refl _)
  exact ⟨es, s, h, hb⟩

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

end ParityStack
