import Ski.FirstTouch
import Ski.FreeRound
open Term HnfS

/-!
# PassiveNoGo: with the holder an inert atom, nothing containing the holder is ever applied to a unit `S τ`

Notes: `notes/UNIV-P4-FEEDBACK.md` §319–§323 (the Dilemma; "Lemma B"; the hand argument of §323).  No script, no
search, no enumeration.  Everything is proved for all terms; five runs of 1 to 4 steps are kernel-checked
(`.of_runH rfl`, every piece symbolic).

THE MODELLING OF "PASSIVE".  The holder `H` is the atom `K`.  Head runs `Hd` fire `S` only, so `K` is inert: a run
stops when `K` is at the head, and "contains `K`" (`tK`, from `FreeRound.hasK`) marks every term that holds a copy of
the holder.  The program `B` is `K`-free.  THE COUNTER NEEDS NO ATOM: `σ` is ANY `K`-free term other than `S` itself
(it may be pure `S`, it may be fired, it may contain `I`).  So only the holder is passive in the theorems; a passive
counter (built on `I`) is a special case.

PROVED.
* THE GENERAL LAW (`Inv`, `inv_step`, `inv_hd`, `no_node`).  `tn` any taint (`happ : tn (a ⬝ b) ↔ tn a ∨ tn b`); `A`
  any class of UNTAINTED terms CLOSED UNDER TAKING THE FUNCTION PART (`A (b ⬝ c) → A b`).  `Inv tn A t`: no node
  `f ⬝ g` of `t` has `g` in `A` and `f` tainted.  One head step keeps `Inv`; so from a start with `Inv`, no term of the
  run has a node (tainted) ⬝ (member of `A`).  (`Taint.Good` is the case `A` = all untainted terms.)  Why: the step
  `S a b c r → a c (b c) r` makes the nodes `a c`, `b c`, `(a c) (b c)` and the spine nodes; an argument that is new
  is `b c`, and if `b c` is in `A` then so is `b`, and `b` stood behind `S a` on the spine, so `a` is untainted.
* THE TWO ORDERS, any taint.  `passive_left`: start `B H σ r` (`B`, `σ` untainted; `H` tainted; entries of `r`
  tainted or headed by `σ`): no term of the run has a node `f ⬝ g` with `f` tainted and `g` untainted, UNLESS `g` IS
  HEADED BY `σ` (`Pre σ g`: `g = σ x₁ … x_m`, `m ≥ 0`).  `passive_right`: start `B σ H r` (entries of `r` tainted):
  no node (tainted) ⬝ (untainted) at all; this is `Taint.no_inverted` for this start.  `passive_entries`: a clean head
  part on any entries each of which is tainted or headed by `σ`.
* THE HOLDER `K` (`no_unit_arg`, `passive_no_go`, `no_test_state`, `no_spine_state`, `unit_front_clean`).  `B`, `σ`
  `K`-free, `σ ≠ S`, start `B K σ` or `B σ K`.  With `σ⁺ = S (T3 σ)`:
  - `passive_no_go`: no term of the run has a subterm `f ⬝ σ⁺` with `K` in `f`.  (So no `W = f σ⁺`, `H` in `f`; the
    intended `W = G H σ⁺` is the case `f = G H`; `f = H` is included.)
  - `no_test_state` (T-a): no term of the run is `U'` on `(σ⁺ (f σ⁺)) :: r'` with `K` in `f`; `U'`, `r'` arbitrary.
  - `no_spine_state` (T-a, spine form): no term of the run is `S` on `x :: f :: σ⁺ :: r'` with `K` in `f`.
  - `no_unit_arg`: the same for every unit `S τ`, `τ` `K`-free, `σ ≠ S τ`, and with further entries `r` behind that
    all contain `K` (and have no forbidden node themselves).  `T3` plays no part: the statement is about the `S` in
    front of `τ`.
  - `unit_front_clean`: in a term `S a S c r'` of the run (the step that makes the unit `S c`), `a` is `K`-free.
* Kernel-checked runs.  `counter_built`: `S (S (S (S a S)) T3) H σ` reaches `a` on
  `[T3 σ, σ⁺, σ (T3 σ), H σ]` in 4 steps: WITH THE HOLDER ON THE LEFT THE NEW COUNTER IS BUILT, by the clean `a`-side,
  after the fusion at step 0; the holder ends in the last entry, on the old counter.  `t3_born` (2 steps).
  `fusion_node`: the exception "headed by `σ`" is real (`S a K σ → a σ (K σ)`).  `sharp_S`: the one-step run
  `S K S τ → K τ (S τ)` with `σ = S` AND a further `K`-free entry `τ` behind (two hypotheses broken at once: it does
  NOT show that `σ ≠ S` is needed; see AFTER REVIEW below).  `clean_entry_behind`: with a `K`-free entry `S` behind,
  3 steps give `(K σ) ⬝ S`.

THE CLASS.  The holder is the ATOM `K` (in `passive_left` / `passive_right`: any tainted term with `Inv` / `Good`);
the program and the counter are `K`-free; the start is the program on the two entries in either order; further
entries are absent, or each contains `K` and has no forbidden node (the option "or is headed by `σ`" exists only in
`passive_left` / `passive_entries`, not in the `K` theorems: see AFTER REVIEW below); `σ ≠ S`.  The
conclusions are about terms (subterms of the terms of the run), not about origins of leaf occurrences.

WHAT WAS WRONG IN THE HAND ARGUMENT (§323, and the task's sketch).  "With `H` left of `σ` the node `T3 σ` is never
born": false, `t3_born`, `counter_built`.  First-touch and ascent are not used: the proof is the one invariant above.
What is true in its place is `unit_front_clean` (the receiver `a` at the step that puts `S` on is `K`-free) and
`passive_left` (after it, holder-material takes clean arguments only if they are headed by `σ`).

ESCAPES (not excluded by anything here).
* (e1) THE HOLDER IS FIRED.  The real holder is a pure-S term (`cc^j B`); it has no taint, and firing it calls `B` on
  two entries (`FreeRound.nest_pass`).  The theorems are about the atom `K`; nothing is transferred to a pure-S holder
  (`Taint.sb_hd` transfers runs, not "contains").  The right half for arbitrary `H`, firing included, in terms of
  ORIGINS of leaves, is `FirstTouch.no_descent_strong`.  [NARROWED: see AFTER REVIEW below, `left_with_firing`.]
* (e2) The program at the bottom of the counter, no separate holder (`NoWriter.incr_lt`): no `K`, no statement.
* (e3) Another format.  A unit that contains `K` (supplied by tainted material): `S τ` is then tainted, no statement.
  In the LEFT order, an argument headed by `σ` (the counter applied to a continuation, `f ⬝ (σ x)`; this is NOT the rebase
  format, where the counter is the function part: see AFTER REVIEW below): allowed by `passive_left`, and `fusion_node` shows the first such node.  In the RIGHT order there is no such
  exception.
* (e4) Further entries behind that are `K`-free and not headed by `σ` (`clean_entry_behind`: the entry `S`).
* (e5) A `W` in which the holder-containing part is not applied to `σ⁺`: for instance `W = g σ⁺ H` (holder last), or
  `σ⁺` as a function part.  No run to such a state is exhibited here either.
* The counter `σ = S`: not covered.  Whether `σ ≠ S` is needed with no clean entry behind is open (`sharp_S` has a
  clean entry behind: see AFTER REVIEW below).

WHAT THIS IS NOT.  Not a statement about a pure-S holder, hence not a statement about any loop by a fixed pure-S
program: it says that a round whose test state has the slot `f σ⁺` with the holder in `f` is not reached WHILE THE
HOLDER IS AN INERT ATOM.  Not the Dilemma of §319 in general (one target shape; one model of "passive").  Nothing
about machines or universality.
AFTER REVIEW (§325; this block corrects the prose above where they differ).  `sharp_S` does NOT show that `σ ≠ S` is
needed in `passive_no_go`: it has a further K-free entry `τ`, so it breaks two hypotheses at once; whether `σ ≠ S` is
needed with no clean entry behind is OPEN.  Further entries: in the `K` theorems each must contain `K` and have no
forbidden node; the σ-headed option exists only in `passive_left` / `passive_entries`.  The entries there must each
satisfy `Inv` (left) / `Good` (right).  The exception "arguments headed by `σ`" is NOT the rebase format: in rebase the
COUNTER is the function part (`X ⬝ e`), a clean function on a tainted argument, allowed in both orders.  ESCAPE (e1)
NARROWED, theorem added below: `left_with_firing`: along runs that interleave head segments with FIRINGS (the head part
replaced by any clean term: `FR`, `fire_keeps`, `fr_inv`), from `B K σ` no `f ⬝ S (T3 σ)` with `K` in `f` ever occurs:
the marked `K`s are the holder copies that have never reached the head; a copy that is never fired never takes the
new counter, however many other copies fire.  What escapes is the TEXT a firing releases, not the copies left unfired.
Transfer to a real pure-S holder `H` is clean when `σ` contains no copy of `H` (by hand).  THE MAP (hand): holder takes
the new counter: excluded in both orders for never-fired copies; the new counter takes the holder: excluded in the
left order when the argument ends in a holder- or program-leaf (`FirstTouch.ascent`), ALLOWED in the right order
(the rebase direction: the counter applied to the continuation).  Small runs added: `carry_lazy`, `sg_fires`,
`self_release`, `cc_unfold`.
-/

namespace PassiveNoGo
open ParityReader (hdS)
open ParityStack (Hd)
open SteeredLoop (on)
open Taint (Has Good)
open Launch (T3)
open FreeRound (hasK hasK_app)

/-! ## The invariant -/

/-- `Inv tn A t`: `t` has no node `f ⬝ g` with `g` in the class `A` and `f` tainted. -/
def Inv (tn A : Term → Prop) : Term → Prop
  | a ⬝ b => Inv tn A a ∧ Inv tn A b ∧ (A b → ¬ tn a)
  | _ => True

section general
variable {tn A : Term → Prop}

theorem inv_head : ∀ (l : List Term) (h : Term), Inv tn A (on h l) → Inv tn A h
  | [], _, g => g
  | x :: l, h, g => (inv_head l (h ⬝ x) g).1

/-- Replace the head part by another one that is tainted only if the old one was. -/
theorem inv_swap (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) :
    ∀ (l : List Term) (h h' : Term), Inv tn A (on h l) → Inv tn A h' → (tn h' → tn h) → Inv tn A (on h' l)
  | [], _, _, _, g', _ => g'
  | x :: l, h, h', g, g', i => by
    have gx := inv_head l (h ⬝ x) g
    refine inv_swap happ l (h ⬝ x) (h' ⬝ x) g ⟨g', gx.2.1, fun ax t => gx.2.2 ax (i t)⟩ ?_
    intro t
    rcases (happ h' x).1 t with t | t
    · exact (happ h x).2 (.inl (i t))
    · exact (happ h x).2 (.inr t)

/-- **One head step keeps `Inv`**, for a class `A` of untainted terms that is closed under taking the function part. -/
theorem inv_step (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) (hA1 : ∀ b c, A (b ⬝ c) → A b) (hA2 : ∀ g, A g → ¬ tn g)
    {t u : Term} (hs : hdS t = true) (h : step? t = some u) (g : Inv tn A t) : Inv tn A u := by
  obtain ⟨a, b, c, r, rfl, rfl, -, -⟩ := Adjacency.step_entries hs h
  have g0 : Inv tn A (S ⬝ a ⬝ b ⬝ c) := inv_head r (S ⬝ a ⬝ b ⬝ c) g
  obtain ⟨⟨⟨-, ga, -⟩, gb, i2⟩, gc, i3⟩ := g0
  refine inv_swap happ r (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c)) g
    ⟨⟨ga, gc, fun ac ta => i3 ac ((happ _ _).2 (.inl ((happ _ _).2 (.inr ta))))⟩,
     ⟨gb, gc, fun ac tb => i3 ac ((happ _ _).2 (.inr tb))⟩, fun abc tac => ?_⟩ ?_
  · rcases (happ a c).1 tac with t | t
    · exact i2 (hA1 b c abc) ((happ _ _).2 (.inr t))
    · exact hA2 _ abc ((happ b c).2 (.inr t))
  · intro t
    rcases (happ _ _).1 t with t | t
    · rcases (happ a c).1 t with t | t
      · exact (happ _ _).2 (.inl ((happ _ _).2 (.inl ((happ _ _).2 (.inr t)))))
      · exact (happ _ _).2 (.inr t)
    · rcases (happ b c).1 t with t | t
      · exact (happ _ _).2 (.inl ((happ _ _).2 (.inr t)))
      · exact (happ _ _).2 (.inr t)

/-- **Head runs keep `Inv`.** -/
theorem inv_hd (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) (hA1 : ∀ b c, A (b ⬝ c) → A b) (hA2 : ∀ g, A g → ¬ tn g)
    {n : Nat} {t u : Term} (h : Hd n t u) : Inv tn A t → Inv tn A u := by
  induction h with
  | refl _ => exact id
  | step h1 h2 _ ih => exact fun g => ih (inv_step happ hA1 hA2 h2 h1 g)

theorem inv_sub {p : Term} : ∀ {t : Term}, Inv tn A t → Has p t → Inv tn A p
  | S, g, h => by cases h; exact g
  | K, g, h => by cases h; exact g
  | I, g, h => by cases h; exact g
  | a ⬝ b, g, h => by
    rcases h with h | h | h
    · subst h; exact g
    · exact inv_sub g.1 h
    · exact inv_sub g.2.1 h

/-- **THE GENERAL LAW.**  `A` a class of untainted terms closed under taking the function part.  From a start with no
node (tainted) ⬝ (member of `A`), no term of the head run has such a node. -/
theorem no_node (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) (hA1 : ∀ b c, A (b ⬝ c) → A b) (hA2 : ∀ g, A g → ¬ tn g)
    {n : Nat} {t u f g : Term} (h : Hd n t u) (it : Inv tn A t) (hf : tn f) (hg : A g) : ¬ Has (f ⬝ g) u :=
  fun hh => (inv_sub (inv_hd happ hA1 hA2 h it) hh).2.2 hg hf

/-- An untainted term has no tainted function part. -/
theorem inv_clean (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) : ∀ {t : Term}, ¬ tn t → Inv tn A t
  | S, _ => trivial
  | K, _ => trivial
  | I, _ => trivial
  | a ⬝ b, h =>
    ⟨inv_clean happ (fun t => h ((happ a b).2 (.inl t))), inv_clean happ (fun t => h ((happ a b).2 (.inr t))),
     fun _ t => h ((happ a b).2 (.inl t))⟩

/-- Building a start: a head part with `Inv` on entries that have `Inv` and are not in `A`. -/
theorem inv_on : ∀ (l : List Term) (h : Term), Inv tn A h → (∀ x ∈ l, Inv tn A x ∧ ¬ A x) → Inv tn A (on h l)
  | [], _, g, _ => g
  | x :: l, h, g, hl =>
    inv_on l (h ⬝ x) ⟨g, (hl x (List.mem_cons_self ..)).1, fun ax _ => (hl x (List.mem_cons_self ..)).2 ax⟩
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem has_on_head {p : Term} : ∀ (l : List Term) (h : Term), Has p h → Has p (on h l)
  | [], _, hh => hh
  | x :: l, h, hh => has_on_head l (h ⬝ x) (.inr (.inl hh))

theorem has_on_mem {p : Term} : ∀ (l : List Term) (h : Term) {x : Term}, x ∈ l → Has p x → Has p (on h l)
  | y :: l, h, x, hx, hh => by
    rcases List.mem_cons.1 hx with e | hx
    · subst e; exact has_on_head l (h ⬝ x) (.inr (.inr hh))
    · exact has_on_mem l (h ⬝ y) hx hh

/-- For a general taint: an untainted term is `Good`. -/
theorem good_of_clean (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) : ∀ {t : Term}, ¬ tn t → Good tn t
  | S, _ => trivial
  | K, _ => trivial
  | I, _ => trivial
  | a ⬝ b, h =>
    ⟨good_of_clean happ (fun t => h ((happ a b).2 (.inl t))), good_of_clean happ (fun t => h ((happ a b).2 (.inr t))),
     fun t => absurd ((happ a b).2 (.inl t)) h⟩

end general

/-! ## The class of arguments: untainted and not headed by `σ` -/

/-- `Pre σ g`: `σ` is a head part of `g` (`g = σ x₁ … x_m`, `m ≥ 0`). -/
inductive Pre (σ : Term) : Term → Prop
  | refl : Pre σ σ
  | app {g : Term} (x : Term) : Pre σ g → Pre σ (g ⬝ x)

theorem pre_inv {σ g : Term} (h : Pre σ g) : g = σ ∨ ∃ g' x, g = g' ⬝ x ∧ Pre σ g' := by
  cases h with
  | refl => exact .inl rfl
  | app x h => exact .inr ⟨_, x, rfl, h⟩

/-- `S τ` is headed by `σ` only if `σ = S` or `σ = S τ`. -/
theorem not_pre_unit {σ τ : Term} (h1 : σ ≠ S) (h2 : σ ≠ S ⬝ τ) : ¬ Pre σ (S ⬝ τ) := by
  intro p
  rcases pre_inv p with e | ⟨g', x, e, p'⟩
  · exact h2 e.symm
  · injection e with e1 e2
    subst e1
    rcases pre_inv p' with e | ⟨g'', y, e, -⟩
    · exact h1 e.symm
    · cases e

/-- The class: untainted, and not headed by `σ`. -/
def Cl (tn : Term → Prop) (σ : Term) (g : Term) : Prop := ¬ tn g ∧ ¬ Pre σ g

theorem cl_left {tn : Term → Prop} (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) (σ b c : Term) (h : Cl tn σ (b ⬝ c)) :
    Cl tn σ b :=
  ⟨fun t => h.1 ((happ b c).2 (.inl t)), fun p => h.2 (.app c p)⟩

/-- Size, for `σ ≠ S (T3 σ)`. -/
def sz : Term → Nat
  | a ⬝ b => sz a + sz b + 1
  | _ => 1

theorem ne_unit (x σ : Term) : σ ≠ S ⬝ (x ⬝ σ) := by
  intro e
  have h : sz σ = sz (S ⬝ (x ⬝ σ)) := congrArg sz e
  have h' : sz σ = 1 + (sz x + sz σ + 1) + 1 := h
  omega

/-! ## The general theorems for the two orders -/

section orders
variable {tn : Term → Prop}

/-- **ANY ENTRIES.**  A clean head part `B` on entries each of which is tainted or headed by `σ`, and has `Inv`.  No term
of the head run has a node `f ⬝ g` with `f` tainted and `g` untainted and not headed by `σ`. -/
theorem passive_entries (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) {B σ : Term} {l : List Term} (hB : ¬ tn B)
    (hl : ∀ x ∈ l, Inv tn (Cl tn σ) x ∧ (tn x ∨ Pre σ x)) {n : Nat} {v : Term} (h : Hd n (on B l) v)
    {f g : Term} (hf : tn f) (hg : ¬ tn g) (hp : ¬ Pre σ g) : ¬ Has (f ⬝ g) v := by
  refine no_node happ (cl_left happ σ) (fun _ c => c.1) h (inv_on l B (inv_clean happ hB) ?_) hf ⟨hg, hp⟩
  intro x hx
  refine ⟨(hl x hx).1, fun c => ?_⟩
  rcases (hl x hx).2 with t | p
  · exact c.1 t
  · exact c.2 p

/-- **THE HOLDER LEFT OF THE COUNTER.**  Start `B H σ r`: `B` and `σ` untainted, `H` tainted with `Inv` (an atom has
it), every entry of `r` tainted or headed by `σ`, with `Inv`.  No term of the head run has a node `f ⬝ g` with `f`
tainted and `g` untainted, unless `g` is headed by `σ`. -/
theorem passive_left (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) {B H σ : Term} {r : List Term} (hB : ¬ tn B)
    (hH : tn H) (iH : Inv tn (Cl tn σ) H) (hσ : ¬ tn σ)
    (hr : ∀ x ∈ r, Inv tn (Cl tn σ) x ∧ (tn x ∨ Pre σ x)) {n : Nat} {v : Term} (h : Hd n (on B (H :: σ :: r)) v)
    {f g : Term} (hf : tn f) (hg : ¬ tn g) (hp : ¬ Pre σ g) : ¬ Has (f ⬝ g) v := by
  refine passive_entries happ hB ?_ h hf hg hp
  intro x hx
  rcases List.mem_cons.1 hx with e | hx
  · subst e; exact ⟨iH, .inl hH⟩
  · rcases List.mem_cons.1 hx with e | hx
    · subst e; exact ⟨inv_clean happ hσ, .inr .refl⟩
    · exact hr x hx

/-- **THE COUNTER LEFT OF THE HOLDER** (`Taint.no_inverted` for this start).  Start `B σ H r`: `B` and `σ` untainted,
`H` tainted and `Good`, every entry of `r` tainted and `Good`.  No term of the head run has a node `f ⬝ g` with `f`
tainted and `g` untainted. -/
theorem passive_right (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) {B H σ : Term} {r : List Term} (hB : ¬ tn B)
    (hH : tn H) (gH : Good tn H) (hσ : ¬ tn σ)
    (hr : ∀ x ∈ r, Good tn x ∧ tn x) {n : Nat} {v : Term} (h : Hd n (on B (σ :: H :: r)) v)
    {f g : Term} (hf : tn f) (hg : ¬ tn g) : ¬ Has (f ⬝ g) v := by
  refine Taint.no_inverted happ h ?_ hf hg
  refine Taint.good_on (H :: r) (B ⬝ σ) ⟨good_of_clean happ hB, good_of_clean happ hσ, fun t => absurd t hB⟩ ?_
  intro x hx
  rcases List.mem_cons.1 hx with e | hx
  · subst e; exact ⟨gH, hH⟩
  · exact hr x hx

end orders

/-! ## The holder is the atom `K`; the taint is "contains `K`" -/

/-- The taint "contains the atom `K`". -/
def tK (t : Term) : Prop := hasK t = true

theorem tK_app (a b : Term) : tK (a ⬝ b) ↔ tK a ∨ tK b := hasK_app a b

theorem not_tK {t : Term} (h : hasK t = false) : ¬ tK t := fun c => by
  have c' : hasK t = true := c
  rw [h] at c'; cases c'

/-- **THE PASSIVE NO-GO, node form, both orders, with further entries.**  `B` and `σ` are `K`-free, `σ ≠ S`; the
start is `B K σ r` or `B σ K r`, and every entry of `r` contains `K` and has no node (`K`-containing) ⬝ (`K`-free)
[left order: unless the argument is headed by `σ`].  Then no term of the head run has a node `f ⬝ S τ` with `K` in `f`
and `τ` `K`-free, `σ ≠ S τ`. -/
theorem no_unit_arg {B σ : Term} {r : List Term} (hB : hasK B = false) (hσ : hasK σ = false) (hS : σ ≠ S)
    {t₀ : Term}
    (h0 : (t₀ = on B (K :: σ :: r) ∧ ∀ x ∈ r, Inv tK (Cl tK σ) x ∧ tK x) ∨
          (t₀ = on B (σ :: K :: r) ∧ ∀ x ∈ r, Good tK x ∧ tK x))
    {n : Nat} {v : Term} (h : Hd n t₀ v) {f τ : Term} (hf : hasK f = true) (hτ : hasK τ = false)
    (hne : σ ≠ S ⬝ τ) : ¬ Has (f ⬝ (S ⬝ τ)) v := by
  have cg : ¬ tK (S ⬝ τ) := fun c => by
    rcases (tK_app S τ).1 c with c | c
    · cases c
    · exact not_tK hτ c
  rcases h0 with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
  · exact passive_left tK_app (not_tK hB) (H := K) rfl trivial (not_tK hσ)
      (fun x hx => ⟨(hr x hx).1, .inl (hr x hx).2⟩) h hf cg (not_pre_unit hS hne)
  · exact passive_right tK_app (not_tK hB) (H := K) rfl trivial (not_tK hσ) hr h hf cg

/-- **THE PASSIVE NO-GO for `W = f σ⁺`** (`σ⁺ = S (T3 σ)`), both orders, no further entries: no term of the head run
from `B K σ` or from `B σ K` has a subterm `f ⬝ σ⁺` with `K` in `f`. -/
theorem passive_no_go {B σ : Term} (hB : hasK B = false) (hσ : hasK σ = false) (hS : σ ≠ S) {t₀ : Term}
    (h0 : t₀ = B ⬝ K ⬝ σ ∨ t₀ = B ⬝ σ ⬝ K) {n : Nat} {v : Term} (h : Hd n t₀ v) {f : Term} (hf : hasK f = true) :
    ¬ Has (f ⬝ (S ⬝ (T3 ⬝ σ))) v := by
  have hτ : hasK (T3 ⬝ σ) = false := by
    show (hasK T3 || hasK σ) = false
    rw [hσ]; rfl
  refine no_unit_arg (r := []) hB hσ hS ?_ h hf hτ (ne_unit T3 σ)
  rcases h0 with e | e
  · exact .inl ⟨e, fun x hx => absurd hx List.not_mem_nil⟩
  · exact .inr ⟨e, fun x hx => absurd hx List.not_mem_nil⟩

/-- **(T-a), the test state.**  No term of the run is `U'` on `(σ⁺ (f σ⁺)) :: r'` with `K` in `f`, for any `U'` and
`r'` at all. -/
theorem no_test_state {B σ : Term} (hB : hasK B = false) (hσ : hasK σ = false) (hS : σ ≠ S) {t₀ : Term}
    (h0 : t₀ = B ⬝ K ⬝ σ ∨ t₀ = B ⬝ σ ⬝ K) {n : Nat} {v : Term} (h : Hd n t₀ v) {f : Term} (hf : hasK f = true)
    (U' : Term) (r' : List Term) :
    v ≠ on U' ((S ⬝ (T3 ⬝ σ)) ⬝ (f ⬝ (S ⬝ (T3 ⬝ σ))) :: r') := by
  intro e
  refine passive_no_go hB hσ hS h0 h hf ?_
  rw [e]
  exact has_on_head r' _ (.inr (.inr (.inr (.inr (.inl rfl)))))

/-- **(T-a), the spine form.**  No term of the run is `S` on `x :: f :: σ⁺ :: r'` with `K` in `f` (for instance
`x = S (S U)`: the state one step before the test state), for any `x`, `r'`. -/
theorem no_spine_state {B σ : Term} (hB : hasK B = false) (hσ : hasK σ = false) (hS : σ ≠ S) {t₀ : Term}
    (h0 : t₀ = B ⬝ K ⬝ σ ∨ t₀ = B ⬝ σ ⬝ K) {n : Nat} {v : Term} (h : Hd n t₀ v) {f : Term} (hf : hasK f = true)
    (x : Term) (r' : List Term) : v ≠ on S (x :: f :: (S ⬝ (T3 ⬝ σ)) :: r') := by
  intro e
  have hf' : hasK (S ⬝ x ⬝ f) = true := (hasK_app _ _).2 (.inr hf)
  refine passive_no_go hB hσ hS h0 h hf' ?_
  rw [e]
  exact has_on_head r' (S ⬝ x ⬝ f ⬝ (S ⬝ (T3 ⬝ σ))) (.inl rfl)

/-- **THE UNIT `S` IS PUT ON BY `K`-FREE CODE.**  In a term `S a S c r'` of the run (the step that makes `S c`), `a` is
`K`-free. -/
theorem unit_front_clean {B σ : Term} (hB : hasK B = false) (hσ : hasK σ = false) (hS : σ ≠ S) {t₀ : Term}
    (h0 : t₀ = B ⬝ K ⬝ σ ∨ t₀ = B ⬝ σ ⬝ K) {n : Nat} {a c : Term} {r' : List Term}
    (h : Hd n t₀ (on S (a :: S :: c :: r'))) : hasK a = false := by
  cases ha : hasK a with
  | false => rfl
  | true =>
    have hSa : tK (S ⬝ a) := (hasK_app S a).2 (.inr ha)
    have hh : Has (S ⬝ a ⬝ S) (on S (a :: S :: c :: r')) := has_on_head (c :: r') (S ⬝ a ⬝ S) (.inl rfl)
    rcases h0 with e | e
    · subst e
      exact absurd hh (passive_left tK_app (not_tK hB) (H := K) (r := []) rfl trivial (not_tK hσ)
        (fun x hx => absurd hx List.not_mem_nil) h hSa (fun c => by cases c)
        (fun p => by
          rcases pre_inv p with e | ⟨_, _, e, -⟩
          · exact hS e.symm
          · cases e))
    · subst e
      exact absurd hh (passive_right tK_app (not_tK hB) (H := K) (r := []) rfl trivial (not_tK hσ)
        (fun x hx => absurd hx List.not_mem_nil) h hSa (fun c => by cases c))

/-! ## Kernel-checked runs (every piece symbolic) -/

/-- THE NEW COUNTER IS BUILT WITH THE HOLDER ON THE LEFT (so "`T3 σ` is never born when `H` is left of `σ`" is false):
4 steps; the entries are `T3 σ`, `σ⁺`, `σ (T3 σ)`, `H σ`; the holder is in the last one, fused with the old counter. -/
theorem counter_built (a H σ : Term) :
    Hd 4 (S ⬝ (S ⬝ (S ⬝ (S ⬝ a ⬝ S)) ⬝ T3) ⬝ H ⬝ σ)
      (on a [T3 ⬝ σ, S ⬝ (T3 ⬝ σ), σ ⬝ (T3 ⬝ σ), H ⬝ σ]) := .of_runH rfl

/-- `T3 σ` is born, 2 steps, holder on the left. -/
theorem t3_born (a H σ : Term) : Hd 2 (S ⬝ (S ⬝ a ⬝ T3) ⬝ H ⬝ σ) (a ⬝ σ ⬝ (T3 ⬝ σ) ⬝ (H ⬝ σ)) := .of_runH rfl

/-- SHARPNESS of `σ ≠ S`: with `σ = S` and one further entry `τ`, one step gives the node `(K τ) ⬝ (S τ)`. -/
theorem sharp_S (τ : Term) : Hd 1 (S ⬝ K ⬝ S ⬝ τ) (K ⬝ τ ⬝ (S ⬝ τ)) := .of_runH rfl

/-- ESCAPE (e4), a `K`-free further entry: with the entry `S` behind, 3 steps give the nodes `(K σ) ⬝ S` and
`(σ (K σ)) ⬝ S`: `K`-containing function parts on the clean argument `S`. -/
theorem clean_entry_behind (σ : Term) :
    Hd 3 (S ⬝ (S ⬝ S) ⬝ K ⬝ σ ⬝ S) (K ⬝ σ ⬝ S ⬝ (σ ⬝ (K ⬝ σ) ⬝ S)) := .of_runH rfl

/-- THE EXCEPTION IN THE LEFT ORDER IS REAL: the fusion makes `(K) ⬝ σ`: a `K`-containing function part on the
`K`-free argument `σ` (headed by `σ`). -/
theorem fusion_node (a σ : Term) : Hd 1 (S ⬝ a ⬝ K ⬝ σ) (a ⬝ σ ⬝ (K ⬝ σ)) := .of_runH rfl

/-! ## After the review (§325): the invariant survives firing; small runs -/

/-- Unmarking (firing) the head occurrence keeps `Inv`: replace the head atom `K` by any clean term. -/
theorem fire_keeps {tn A : Term → Prop} (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b)
    (l : List Term) (h H : Term) (g : Inv tn A (on h l)) (hH : ¬ tn H) : Inv tn A (on H l) :=
  inv_swap happ l h H g (inv_clean happ hH) (fun t => absurd t hH)

/-- Runs with firings: head steps, or replace the head part by a clean one. -/
inductive FR (tn : Term → Prop) : Term → Term → Prop
  | refl (t : Term) : FR tn t t
  | hd {n : Nat} {t u v : Term} : Hd n t u → FR tn u v → FR tn t v
  | fire {h H v : Term} (l : List Term) : ¬ tn H → FR tn (on H l) v → FR tn (on h l) v

theorem fr_inv {tn A : Term → Prop} (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) (hA1 : ∀ b c, A (b ⬝ c) → A b)
    (hA2 : ∀ g, A g → ¬ tn g) {t v : Term} (h : FR tn t v) : Inv tn A t → Inv tn A v := by
  induction h with
  | refl _ => exact id
  | hd h _ ih => exact fun g => ih (inv_hd happ hA1 hA2 h g)
  | fire l hH _ ih => exact fun g => ih (fire_keeps happ l _ _ g hH)

/-- The passive no-go SURVIVES FIRINGS of holder copies at the head (left order): the copies never fired are never
applied to `σ⁺`. -/
theorem left_with_firing {B σ : Term} (hB : hasK B = false) (hσ : hasK σ = false) (hS : σ ≠ S) {v : Term}
    (h : FR tK (B ⬝ K ⬝ σ) v) {f : Term} (hf : hasK f = true) : ¬ Has (f ⬝ (S ⬝ (T3 ⬝ σ))) v := by
  intro hh
  have it : Inv tK (Cl tK σ) (B ⬝ K ⬝ σ) :=
    ⟨⟨inv_clean tK_app (not_tK hB), trivial, fun c _ => c.1 rfl⟩, inv_clean tK_app (not_tK hσ),
      fun c _ => c.2 .refl⟩
  have iv := fr_inv tK_app (cl_left tK_app σ) (fun _ c => c.1) h it
  have hτ : hasK (T3 ⬝ σ) = false := by show (hasK T3 || hasK σ) = false; rw [hσ]; rfl
  refine (inv_sub iv hh).2.2 ⟨fun c => ?_, not_pre_unit hS (ne_unit T3 σ)⟩ hf
  rcases (tK_app S _).1 c with c | c
  · cases c
  · exact not_tK hτ c

/-- The fired holder's wrapper leaves a copy of the inner part, applied to the first argument. -/
theorem cc_unfold (X x y : Term) : Hd 3 (KeepWalk.cc ⬝ X ⬝ x ⬝ y) (X ⬝ x ⬝ y ⬝ (x ⬝ (X ⬝ x) ⬝ y)) := .of_runH rfl

/-- The carry gives the holder the lazy counter `σ c`. -/
theorem carry_lazy (H σ c : Term) : Hd 1 (S ⬝ H ⬝ σ ⬝ c) (H ⬝ c ⬝ (σ ⬝ c)) := .of_runH rfl

theorem sg_fires (H σ : Term) : Hd 2 (S ⬝ S ⬝ S ⬝ H ⬝ σ) (H ⬝ σ ⬝ (S ⬝ H ⬝ σ)) := .of_runH rfl
/-- A holder holding B twice hands B a clean copy of B (bare) in front. -/
theorem self_release (B Q R c : Term) :
    Hd 2 (S ⬝ (S ⬝ B ⬝ Q ⬝ B) ⬝ R ⬝ c) (B ⬝ B ⬝ (Q ⬝ B) ⬝ c ⬝ (R ⬝ c)) := .of_runH rfl

end PassiveNoGo
