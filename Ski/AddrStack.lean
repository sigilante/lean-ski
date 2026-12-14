import Ski.Successor
open Term HnfS

/-!
# A stack of addresses in pure S: push, pop and look (UNIV-P4-FEEDBACK §79, §80)

Notes: `notes/UNIV-P4-FEEDBACK.md` §79, §80, `notes/checks/univ/fb93_dec.py`, `fb94_mixed.py`.

**Setting.**  Plain head reduction; `Hd n t t'` (`ParityStack`): `n` head steps from `t` to `t'`, through terms with head `S`.
A tape is a nested term, a cell is called as `c P x y ⋯` with `P` the address after it; an address may be any term.

**Represented by behaviour.**  A stack is a list `l` of addresses over a bottom address `Z`; `top Z l` is its first address,
or `Z` if it is empty.  `Half Z l q`: run on any `v`, `q` brings `v` to the head, with second argument `A v p`, `A` the top
address; if `l` is not empty, the first argument `p` is `Half` for the popped stack, and if it is empty, `p` is
`v (S v) (Z v)`.  `Rep Z l N`: `N x` is `Half Z l` for every `x`.  The size is not fixed by the shape of the term: what the
instructions leave on top differs from the term first written, and represents the same kind of stack.

**Instructions**, each for every stack, every term that represents it, and any further arguments:
* `zero`: the cells `MARK`, `β`, then `E`: at `E` with the empty stack over `E` on top.
* `inc`: the cells `W`, `S S`, `S`, `S S`, then `F`: pushes `F` and goes to `F`.
* `test`: the cell `TEST = S (S β)`: goes to the top address, stack unchanged.
* `dec`: the cell `DEC = S (S (S S) S S S)`: pops and goes to the new top address; on the empty stack (`dec_nil`) it goes to
  `Z`, stack still empty.
Read as a number, the stack is its depth, and `test` and `dec` branch on zero to `Z`.

**Programs.**  `tp Q p` is the tape of a list of instructions, then `Q`.  The model `Cfg`, `step` has a program counter and a
stack of program positions over the first position `z`.  `sim_step`, `sim`: the tape does what the model does.
`loop`: the tape `MARK, β, INC, INC, DEC` runs for ever, and arrives at its cell `DEC` again and again.

**What this is not.**  It is one stack, not two, and not universality.
* `depth_le`: on one tape the depth of the stack is at most the number of `inc` in the program, so the
  model has only finitely many configurations in reach.
* `test` and `dec` always jump to an address on the stack, never to the cell after them.  So `dead`: the cells after the
  first `test` or `dec` are never used, and a program is `n` times `inc`, then at most one useful instruction more.
An address with head `S` may be at the head earlier than stated.
-/

namespace AddrStack
open S10 ParityReader ParitySwitch ParityStack
open Successor (W MARK hd_W)

/-- `t` runs to `u`. -/
def Go (t u : Term) : Prop := ∃ n, Hd n t u

theorem Go.trans {t u v : Term} : Go t u → Go u v → Go t v
  | ⟨_, h⟩, ⟨_, h'⟩ => ⟨_, h.trans h'⟩

/-- `t` applied to a list. -/
abbrev on (t : Term) (r : List Term) : Term := List.foldl Term.app t r

theorem go {n : Nat} {t u : Term} (h : Hd n t u) (r : List Term) : Go (on t r) (on u r) := ⟨n, h.apps r⟩

/-! ## Stacks by behaviour -/

/-- The top address. -/
def top {α : Type} (Z : α) : List α → α
  | [] => Z
  | F :: _ => F

/-- A stack, run on one argument. -/
def Half (Z : Term) : List Term → Term → Prop
  | [], q => ∀ v r, ∃ r', Go (on (q ⬝ v) r) (on (v ⬝ (v ⬝ (S ⬝ v) ⬝ (Z ⬝ v)) ⬝ (Z ⬝ v ⬝ (v ⬝ (S ⬝ v) ⬝ (Z ⬝ v)))) r')
  | F :: l, q => ∀ v r, ∃ p r', Half Z l p ∧ Go (on (q ⬝ v) r) (on (v ⬝ p ⬝ (F ⬝ v ⬝ p)) r')

/-- `N` represents the stack `l` over `Z`. -/
def Rep (Z : Term) (l : List Term) (N : Term) : Prop := ∀ x, Half Z l (N ⬝ x)

/-- What both cases have in common. -/
theorem Half.run {Z q : Term} : ∀ {l : List Term}, Half Z l q → ∀ v r,
    ∃ p r', Go (on (q ⬝ v) r) (on (v ⬝ p ⬝ (top Z l ⬝ v ⬝ p)) r')
  | [], h, v, r => by obtain ⟨r', h⟩ := h v r; exact ⟨_, r', h⟩
  | _ :: _, h, v, r => by obtain ⟨p, r', _, h⟩ := h v r; exact ⟨p, r', h⟩

/-- If `q'` runs as `q` does, up to further arguments, it is the same stack. -/
theorem Half.of {Z q q' : Term} (hq : ∀ v, ∃ s, ∃ n, Hd n (q' ⬝ v) (on (q ⬝ v) s)) :
    ∀ {l : List Term}, Half Z l q → Half Z l q'
  | [], h => fun v r => by
    obtain ⟨s, n, h1⟩ := hq v
    obtain ⟨r', h2⟩ := h v (s ++ r)
    have h1 := go h1 r
    rw [on, on, ← List.foldl_append] at h1
    exact ⟨r', h1.trans h2⟩
  | _ :: _, h => fun v r => by
    obtain ⟨s, n, h1⟩ := hq v
    obtain ⟨p, r', hp, h2⟩ := h v (s ++ r)
    have h1 := go h1 r
    rw [on, on, ← List.foldl_append] at h1
    exact ⟨p, r', hp, h1.trans h2⟩

/-- `S q` represents the stack that `q` is. -/
theorem rep_S {Z q : Term} {l : List Term} (h : Half Z l q) : Rep Z l (S ⬝ q) := fun x =>
  Half.of (q := q) (fun v => ⟨[x ⬝ v], 1, (.of_runH rfl : Hd 1 (S ⬝ q ⬝ x ⬝ v) (q ⬝ v ⬝ (x ⬝ v)))⟩) h

/-! ## The instructions -/

/-- The cell `β`. -/
theorem hd_β (t q : Term) : Hd 5 (β ⬝ t ⬝ q) (q ⬝ (q ⬝ (S ⬝ q) ⬝ (t ⬝ q)) ⬝ (t ⬝ q ⬝ (q ⬝ (S ⬝ q) ⬝ (t ⬝ q)))) := .of_runH rfl

/-- **The landing**: `β t q` goes to the top address of `q`, with `S q` on top. -/
theorem land {Z q : Term} {l : List Term} (h : Half Z l q) (t : Term) (r : List Term) :
    ∃ r', Go (on (β ⬝ t ⬝ q) r) (on (top Z l ⬝ (S ⬝ q)) r') := by
  obtain ⟨p₁, r₁, h1⟩ := h.run (q ⬝ (S ⬝ q) ⬝ (t ⬝ q)) ((t ⬝ q ⬝ (q ⬝ (S ⬝ q) ⬝ (t ⬝ q))) :: r)
  obtain ⟨p₂, r₂, h2⟩ := h.run (S ⬝ q) ((t ⬝ q) :: p₁ :: _ :: r₁)
  have h3 : Hd 1 (S ⬝ q ⬝ p₂ ⬝ (top Z l ⬝ (S ⬝ q) ⬝ p₂)) (q ⬝ (top Z l ⬝ (S ⬝ q) ⬝ p₂) ⬝ (p₂ ⬝ (top Z l ⬝ (S ⬝ q) ⬝ p₂))) :=
    .of_runH rfl
  obtain ⟨p₄, r₄, h4⟩ := h.run (top Z l ⬝ (S ⬝ q) ⬝ p₂) (_ :: r₂)
  exact ⟨p₂ :: p₄ :: _ :: r₄, (((go (hd_β t q) r).trans h1).trans h2).trans ((go h3 r₂).trans h4)⟩

/-- The address of the handler: the cells `S S`, `S`, `S S`, then `F`. -/
def hdl (F : Term) : Term := S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ F))

/-- The handler runs `v`, with the popped stack first. -/
theorem handler {Z N : Term} {l : List Term} (h : Rep Z l N) (F v : Term) (r : List Term) :
    ∃ r', Go (on (hdl F ⬝ N ⬝ v) r) (on (v ⬝ (N ⬝ v) ⬝ (F ⬝ v ⬝ (N ⬝ v))) r') := by
  have h1 : Hd 2 (hdl F ⬝ N ⬝ v) (N ⬝ v ⬝ (S ⬝ (S ⬝ S ⬝ F) ⬝ N ⬝ v)) := .of_runH rfl
  have h3 : Hd 3 (S ⬝ (S ⬝ S ⬝ F) ⬝ N ⬝ v) (v ⬝ (N ⬝ v) ⬝ (F ⬝ v ⬝ (N ⬝ v))) := .of_runH rfl
  obtain ⟨p, r', h2⟩ := (h v).run (S ⬝ (S ⬝ S ⬝ F) ⬝ N ⬝ v) r
  exact ⟨_, ((go h1 r).trans h2).trans (go h3 (p :: _ :: r'))⟩

/-- The letter `S (hdl F N)` represents the pushed stack. -/
theorem rep_push {Z N : Term} {l : List Term} (h : Rep Z l N) (F : Term) : Rep Z (F :: l) (S ⬝ (hdl F ⬝ N)) := by
  intro x v r
  have h1 : Hd 1 (S ⬝ (hdl F ⬝ N) ⬝ x ⬝ v) (hdl F ⬝ N ⬝ v ⬝ (x ⬝ v)) := .of_runH rfl
  obtain ⟨r', h2⟩ := handler h F v ((x ⬝ v) :: r)
  exact ⟨N ⬝ v, r', h v, (go h1 r).trans h2⟩

/-- The exit `S (β Z)` represents the empty stack. -/
theorem rep_nil (Z : Term) : Rep Z [] (S ⬝ (β ⬝ Z)) := by
  intro x v r
  have h1 : Hd 1 (S ⬝ (β ⬝ Z) ⬝ x ⬝ v) (β ⬝ Z ⬝ v ⬝ (x ⬝ v)) := .of_runH rfl
  exact ⟨_ :: r, (go h1 r).trans (go (hd_β Z v) (_ :: r))⟩

/-- The cells of the push: `W`, then the handler, then `F`. -/
def INC (F : Term) : Term := W ⬝ hdl F

/-- The cell that looks at the top address. -/
def TEST : Term := S ⬝ (S ⬝ β)

/-- The cell that pops. -/
def DEC : Term := S ⬝ (S ⬝ (S ⬝ S) ⬝ S ⬝ S ⬝ S)

/-- `t` runs to `u` in at least one step. -/
def Go1 (t u : Term) : Prop := ∃ n, Hd (n + 1) t u

theorem Go1.of {n : Nat} {t u v : Term} {r : List Term} (h : Hd (n + 1) t u) (h' : Go (on u r) v) : Go1 (on t r) v := by
  obtain ⟨m, h'⟩ := h'
  exact ⟨n + m, ((h.apps r).trans h').cast (by omega)⟩

/-- **Zero.** -/
theorem zero (E x : Term) (r : List Term) : ∃ N r', Rep E [] N ∧ Go1 (on (MARK ⬝ (β ⬝ E) ⬝ x) r) (on (E ⬝ N) r') := by
  obtain ⟨r', h⟩ := Successor.zero E x r
  exact ⟨_, r', rep_nil E, 14, h⟩

/-- **Push** `F` and go to `F`. -/
theorem inc {Z N : Term} {l : List Term} (h : Rep Z l N) (F : Term) (r : List Term) :
    ∃ N' r', Rep Z (F :: l) N' ∧ Go1 (on (INC F ⬝ N) r) (on (F ⬝ N') r') := by
  obtain ⟨z, z', h1⟩ := hd_W (hdl F) N
  have hp := rep_push h F
  obtain ⟨r₁, h2⟩ := handler h F (S ⬝ (hdl F ⬝ N)) (z :: z' :: r)
  obtain ⟨p, r₂, h3⟩ := (hp (N ⬝ (S ⬝ (hdl F ⬝ N)))).run (F ⬝ (S ⬝ (hdl F ⬝ N)) ⬝ (N ⬝ (S ⬝ (hdl F ⬝ N)))) r₁
  exact ⟨_, _ :: p :: _ :: r₂, hp, Go1.of h1 (h2.trans h3)⟩

/-- **Look**: go to the top address, with the same stack. -/
theorem test {Z N : Term} {l : List Term} (h : Rep Z l N) (P : Term) (r : List Term) :
    ∃ N' r', Rep Z l N' ∧ Go1 (on (TEST ⬝ P ⬝ N) r) (on (top Z l ⬝ N') r') := by
  have h1 : Hd 2 (TEST ⬝ P ⬝ N) (β ⬝ (P ⬝ N) ⬝ (N ⬝ (P ⬝ N))) := .of_runH rfl
  obtain ⟨r', h2⟩ := land (h (P ⬝ N)) (P ⬝ N) r
  exact ⟨_, r', rep_S (h (P ⬝ N)), Go1.of h1 h2⟩

/-- The common part of the pop: `N` is run on `β N`. -/
theorem dec_start {Z N : Term} {l : List Term} (h : Rep Z l N) (P : Term) (r : List Term) :
    ∃ r', Go1 (on (DEC ⬝ P ⬝ N) r) (on (N ⬝ (S ⬝ N) ⬝ (β ⬝ N)) r') := by
  have h1 : Hd 5 (DEC ⬝ P ⬝ N) (β ⬝ β ⬝ N ⬝ (P ⬝ N)) := .of_runH rfl
  obtain ⟨p, r₁, h2⟩ := (h (N ⬝ (S ⬝ N) ⬝ (β ⬝ N))).run (β ⬝ N ⬝ (N ⬝ (S ⬝ N) ⬝ (β ⬝ N))) ((P ⬝ N) :: r)
  exact ⟨_ :: _ :: p :: _ :: r₁, Go1.of h1 (((go (hd_β β N) ((P ⬝ N) :: r)).trans h2).trans (go (hd_β N _) (p :: _ :: r₁)))⟩

/-- **Pop**, and go to the new top address. -/
theorem dec {Z N F : Term} {l : List Term} (h : Rep Z (F :: l) N) (P : Term) (r : List Term) :
    ∃ N' r', Rep Z l N' ∧ Go1 (on (DEC ⬝ P ⬝ N) r) (on (top Z l ⬝ N') r') := by
  obtain ⟨r₁, n, h1⟩ := dec_start h P r
  obtain ⟨q, r₂, hq, m, h2⟩ := h (S ⬝ N) (β ⬝ N) r₁
  obtain ⟨r', k, h3⟩ := land hq N (_ :: r₂)
  exact ⟨_, r', rep_S hq, n + m + k, ((h1.trans h2).trans h3).cast (m := n + m + k + 1) (by omega)⟩

/-- **Pop on the empty stack**: it goes to `Z`, and the stack is still empty. -/
theorem dec_nil {Z N : Term} (h : Rep Z [] N) (P : Term) (r : List Term) :
    ∃ N' r', Rep Z [] N' ∧ Go1 (on (DEC ⬝ P ⬝ N) r) (on (Z ⬝ N') r') := by
  obtain ⟨r₁, n, h1⟩ := dec_start h P r
  obtain ⟨r₂, h2⟩ := h (S ⬝ N) (β ⬝ N) r₁
  generalize hv : β ⬝ N = v at h1 h2
  have hβ : ∀ q, ∃ a b, Hd 5 (v ⬝ q) (q ⬝ a ⬝ b) := fun q => hv ▸ ⟨_, _, hd_β N q⟩
  -- `v p` runs `p = v (S v) (Z v)`, that runs `S v` on `Y` and `N (S v) Y`
  obtain ⟨a₁, b₁, h3⟩ := hβ (v ⬝ (S ⬝ v) ⬝ (Z ⬝ v))
  have h4 : Hd 5 (v ⬝ (S ⬝ v)) (S ⬝ v ⬝ (S ⬝ v ⬝ (S ⬝ (S ⬝ v)) ⬝ (N ⬝ (S ⬝ v))) ⬝ (N ⬝ (S ⬝ v) ⬝ (S ⬝ v ⬝ (S ⬝ (S ⬝ v)) ⬝ (N ⬝ (S ⬝ v))))) :=
    hv ▸ hd_β N (S ⬝ (β ⬝ N))
  have h5 : ∀ a b, Hd 1 (S ⬝ v ⬝ a ⬝ b) (v ⬝ b ⬝ (a ⬝ b)) := fun _ _ => .of_runH rfl
  obtain ⟨a₂, b₂, h6⟩ := hβ (N ⬝ (S ⬝ v) ⬝ (S ⬝ v ⬝ (S ⬝ (S ⬝ v)) ⬝ (N ⬝ (S ⬝ v))))
  have hq := h (S ⬝ v)
  let r₃ := (Z ⬝ v) :: a₁ :: b₁ :: (Z ⬝ v ⬝ (v ⬝ (S ⬝ v) ⬝ (Z ⬝ v))) :: r₂
  obtain ⟨p, r₄, h7⟩ := hq.run (S ⬝ v ⬝ (S ⬝ (S ⬝ v)) ⬝ (N ⬝ (S ⬝ v))) (a₂ :: b₂ :: _ :: r₃)
  obtain ⟨r', h8⟩ := land hq N (_ :: p :: _ :: r₄)
  rw [hv] at h8
  have g : Go (on (v ⬝ (v ⬝ (S ⬝ v) ⬝ (Z ⬝ v)) ⬝ (Z ⬝ v ⬝ (v ⬝ (S ⬝ v) ⬝ (Z ⬝ v)))) r₂) (on (Z ⬝ (S ⬝ (N ⬝ (S ⬝ v)))) r') :=
    (go h3 (_ :: r₂)).trans ((go h4 r₃).trans ((go (h5 _ _) r₃).trans ((go h6 (_ :: r₃)).trans (h7.trans
      ((go (h5 _ _) (p :: _ :: r₄)).trans h8)))))
  obtain ⟨m, h9⟩ := h2.trans g
  exact ⟨_, r', rep_S hq, n + m, (h1.trans h9).cast (m := n + m + 1) (by omega)⟩

/-! ## Programs -/

/-- The instructions. -/
inductive Op
  | inc
  | test
  | dec
  deriving DecidableEq

/-- The tape of a program, then `Q`. -/
def tp (Q : Term) : List Op → Term
  | [] => Q
  | .inc :: p => INC (tp Q p)
  | .test :: p => TEST ⬝ tp Q p
  | .dec :: p => DEC ⬝ tp Q p

/-- A configuration of the model: the program from the current position on, and the stack of such positions. -/
structure Cfg where
  pc : List Op
  stk : List (List Op)

/-- One instruction of the model, for the bottom position `z`; `none` at the end of the program. -/
def step (z : List Op) : Cfg → Option Cfg
  | ⟨[], _⟩ => none
  | ⟨.inc :: p, s⟩ => some ⟨p, p :: s⟩
  | ⟨.test :: _, s⟩ => some ⟨top z s, s⟩
  | ⟨.dec :: _, s⟩ => some ⟨top z s.tail, s.tail⟩

/-- `n` instructions of the model. -/
def steps (z : List Op) : Nat → Cfg → Option Cfg
  | 0, c => some c
  | n + 1, c => (step z c).bind (steps z n)

/-- The term `t` is at the configuration `c`. -/
def At (Q : Term) (z : List Op) (c : Cfg) (t : Term) : Prop :=
  ∃ N r, Rep (tp Q z) (c.stk.map (tp Q)) N ∧ t = on (tp Q c.pc ⬝ N) r

theorem top_map (Q : Term) (z : List Op) : ∀ s : List (List Op), top (tp Q z) (s.map (tp Q)) = tp Q (top z s)
  | [] => rfl
  | _ :: _ => rfl

/-- **The tape does one instruction of the model.** -/
theorem sim_step {Q : Term} {z : List Op} {c c' : Cfg} (h : step z c = some c') {t : Term} (ht : At Q z c t) :
    ∃ t', At Q z c' t' ∧ Go1 t t' := by
  obtain ⟨pc, s⟩ := c
  obtain ⟨N, r, hN, rfl⟩ := ht
  match pc, s, h, hN with
  | .inc :: p, s, h, hN =>
    cases h
    obtain ⟨N', r', h1, h2⟩ := inc hN (tp Q p) r
    exact ⟨_, ⟨N', r', h1, rfl⟩, h2⟩
  | .test :: p, s, h, hN =>
    cases h
    obtain ⟨N', r', h1, h2⟩ := test hN (tp Q p) r
    rw [top_map] at h2
    exact ⟨_, ⟨N', r', h1, rfl⟩, h2⟩
  | .dec :: p, [], h, hN =>
    cases h
    obtain ⟨N', r', h1, h2⟩ := dec_nil hN (tp Q p) r
    exact ⟨_, ⟨N', r', h1, rfl⟩, h2⟩
  | .dec :: p, _ :: s, h, hN =>
    cases h
    obtain ⟨N', r', h1, h2⟩ := dec hN (tp Q p) r
    rw [top_map] at h2
    exact ⟨_, ⟨N', r', h1, rfl⟩, h2⟩

/-- **The tape does `n` instructions of the model**, in at least `n` head steps. -/
theorem sim {Q : Term} {z : List Op} : ∀ {n : Nat} {c c' : Cfg}, steps z n c = some c' → ∀ {t : Term}, At Q z c t →
    ∃ t' m, At Q z c' t' ∧ n ≤ m ∧ Hd m t t'
  | 0, c, _, h, t, ht => by cases h; exact ⟨t, 0, ht, Nat.le_refl _, .refl t⟩
  | n + 1, c, c', h, t, ht => by
    rw [steps] at h
    cases hs : step z c with
    | none => rw [hs] at h; cases h
    | some c₁ =>
      rw [hs] at h
      obtain ⟨t₁, h1, k, h2⟩ := sim_step hs ht
      obtain ⟨t', m, h3, hm, h4⟩ := sim (c := c₁) h h1
      exact ⟨t', _, h3, by omega, h2.trans h4⟩

/-- The cells `MARK`, `β`, then the program. -/
def full (Q : Term) (z : List Op) : Term := MARK ⬝ (β ⬝ tp Q z)

/-- **A program from the start**: no stack is given, only one argument `x`. -/
theorem run {Q : Term} {z : List Op} {n : Nat} {c : Cfg} (h : steps z n ⟨z, []⟩ = some c) (x : Term) (r : List Term) :
    ∃ t m, At Q z c t ∧ n ≤ m ∧ Hd m (on (full Q z ⬝ x) r) t := by
  obtain ⟨N, r₁, h1, k, h2⟩ := zero (tp Q z) x r
  obtain ⟨t, m, h3, hm, h4⟩ := sim (Q := Q) h ⟨N, r₁, h1, rfl⟩
  exact ⟨t, _, h3, by omega, h2.trans h4⟩

/-! ## A tape that loops -/

/-- The program `INC, INC, DEC`. -/
def lp : List Op := [.inc, .inc, .dec]

theorem lp_steps : ∀ k, steps lp (2 * k) ⟨[.dec], [[.dec], [.inc, .dec]]⟩ = some ⟨[.dec], [[.dec], [.inc, .dec]]⟩
  | 0 => rfl
  | k + 1 => lp_steps k

/-- **The loop**: arbitrarily late the head is at the cell `DEC` of the tape, with a stack of depth `2` on top. -/
theorem loop (Q x : Term) (r : List Term) (k : Nat) : ∃ m N r', k ≤ m ∧
    Rep (tp Q lp) [tp Q [.dec], tp Q [.inc, .dec]] N ∧
    _root_.iter m (on (full Q lp ⬝ x) r) = some (on (DEC ⬝ Q ⬝ N) r') := by
  have h : steps lp (2 * k + 2) ⟨lp, []⟩ = some ⟨[.dec], [[.dec], [.inc, .dec]]⟩ := lp_steps k
  obtain ⟨t, m, ⟨N, r', hN, rfl⟩, hm, h1⟩ := run (Q := Q) h x r
  exact ⟨m, N, r', by omega, hN, h1.iter.1⟩

/-- The run of this tape never stops. -/
theorem loop_endless (Q x : Term) (r : List Term) (k : Nat) : ∃ t, _root_.iter k (on (full Q lp ⬝ x) r) = some t := by
  have h : steps lp (2 * (k + 1) + 2) ⟨lp, []⟩ = some ⟨[.dec], [[.dec], [.inc, .dec]]⟩ := lp_steps (k + 1)
  obtain ⟨_, m, _, hm, h1⟩ := run (Q := Q) h x r
  obtain ⟨v, hv, _⟩ := h1.iter.2 k (by omega)
  exact ⟨v, hv⟩

/-! ## Limits, on the model -/

/-- The number of `inc` in a program. -/
def incs : List Op → Nat
  | [] => 0
  | .inc :: p => incs p + 1
  | .test :: p => incs p
  | .dec :: p => incs p

/-- Every position on the stack has at most `n` pushes left, less the depth up to it. -/
def Inv (n : Nat) : List (List Op) → Prop
  | [] => True
  | F :: s => s.length + 1 + incs F ≤ n ∧ Inv n s

theorem inv_top {z : List Op} : ∀ {s : List (List Op)}, Inv (incs z) s → s.length + incs (top z s) ≤ incs z
  | [], _ => Nat.le_of_eq (Nat.zero_add _)
  | _ :: _, h => h.1

theorem inv_step {z : List Op} {c c' : Cfg} (h : step z c = some c') (h1 : c.stk.length + incs c.pc ≤ incs z)
    (h2 : Inv (incs z) c.stk) : c'.stk.length + incs c'.pc ≤ incs z ∧ Inv (incs z) c'.stk := by
  obtain ⟨pc, s⟩ := c
  match pc, s, h, h1, h2 with
  | .inc :: p, s, h, h1, h2 =>
    cases h
    have h1 : s.length + (incs p + 1) ≤ incs z := h1
    exact ⟨by show s.length + 1 + incs p ≤ _; omega, by omega, h2⟩
  | .test :: p, s, h, _, h2 => cases h; exact ⟨inv_top h2, h2⟩
  | .dec :: p, [], h, _, h2 => cases h; exact ⟨inv_top (s := []) h2, h2⟩
  | .dec :: p, _ :: s, h, _, h2 => cases h; exact ⟨inv_top (s := s) h2.2, h2.2⟩

theorem steps_inv {z : List Op} {P : Cfg → Prop} (hP : ∀ c c', step z c = some c' → P c → P c') :
    ∀ {n : Nat} {c c' : Cfg}, steps z n c = some c' → P c → P c'
  | 0, _, _, h, hc => by cases h; exact hc
  | n + 1, c, c', h, hc => by
    rw [steps] at h
    cases hs : step z c with
    | none => rw [hs] at h; cases h
    | some c₁ => rw [hs] at h; exact steps_inv hP (c := c₁) h (hP _ _ hs hc)

/-- **The depth is bounded by the tape**: it is at most the number of `inc` in the program. -/
theorem depth_le {z : List Op} {n : Nat} {c : Cfg} (h : steps z n ⟨z, []⟩ = some c) : c.stk.length ≤ incs z := by
  have := steps_inv (P := fun c => c.stk.length + incs c.pc ≤ incs z ∧ Inv (incs z) c.stk)
    (fun _ _ hs hc => inv_step hs hc.1 hc.2) h ⟨Nat.le_of_eq (Nat.zero_add _), trivial⟩
  omega

/-- The positions of a program before its first `test` or `dec`, and that instruction. -/
def Live (n : Nat) (o : Op) (p : List Op) (pc : List Op) : Prop := ∃ k, k ≤ n ∧ pc = List.replicate k .inc ++ o :: p

theorem live_step {n : Nat} {o : Op} (ho : o ≠ .inc) {p : List Op} {c c' : Cfg}
    (h : step (List.replicate n .inc ++ o :: p) c = some c') (h1 : Live n o p c.pc) (h2 : ∀ F ∈ c.stk, Live n o p F) :
    Live n o p c'.pc ∧ ∀ F ∈ c'.stk, Live n o p F := by
  have ht : ∀ s : List (List Op), (∀ F ∈ s, Live n o p F) → Live n o p (top (List.replicate n .inc ++ o :: p) s) := by
    intro s hs
    cases s with
    | nil => exact ⟨n, Nat.le_refl n, rfl⟩
    | cons F s => exact hs F (List.mem_cons_self ..)
  obtain ⟨pc, s⟩ := c
  obtain ⟨k, hk, rfl⟩ := h1
  cases k with
  | succ k =>
    cases h
    have hl : Live n o p (List.replicate k .inc ++ o :: p) := ⟨k, by omega, rfl⟩
    refine ⟨hl, fun F hF => ?_⟩
    rcases List.mem_cons.mp hF with rfl | hF
    · exact hl
    · exact h2 F hF
  | zero =>
    cases o with
    | inc => exact absurd rfl ho
    | test => cases h; exact ⟨ht s h2, h2⟩
    | dec => cases h; exact ⟨ht _ fun F hF => h2 F (List.mem_of_mem_tail hF), fun F hF => h2 F (List.mem_of_mem_tail hF)⟩

/-- **The cells after the first `test` or `dec` are dead**: no run of the model gets past that instruction. -/
theorem dead {n : Nat} {o : Op} (ho : o ≠ .inc) {p : List Op} {m : Nat} {c : Cfg}
    (h : steps (List.replicate n .inc ++ o :: p) m ⟨List.replicate n .inc ++ o :: p, []⟩ = some c) :
    ∃ k, k ≤ n ∧ c.pc = List.replicate k .inc ++ o :: p :=
  (steps_inv (P := fun c => Live n o p c.pc ∧ ∀ F ∈ c.stk, Live n o p F) (fun _ _ hs hc => live_step ho hs hc.1 hc.2) h
    ⟨⟨n, Nat.le_refl n, rfl⟩, fun _ h => absurd h List.not_mem_nil⟩).1

end AddrStack
