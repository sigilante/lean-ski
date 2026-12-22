import Ski.VisitorAdjacency
import Ski.RouterCost

/-!
# The escape shape is unreachable for a copy of the visitor's own router

Notes: `notes/UNIV-STEP2-LOG.md` entries 86-90 and 115, `notes/LAWS.md` L-Lean.RouterEnum.1, the
measurements `notes/checks/p4/zero/trace/t45.py` / `.out` (2 056 closed pure-S `α`, fuel 1 500,
1.79M states: ZERO states whose head is `nn (w R)`) and `t46.py` (the positive control, on which all
three detectors fire, routing at step 45).

This file proves the structural MECHANISM that `Ski/RouterCost.lean`'s docstring describes
informally, as a condition on ONE POSITION rather than as a count.  It does NOT prove `Cost.Route`'s or `Cost.CostLaw`'s negative half: both are untouched and
remain open (see the next section, and the limits at the end).

## FIRST: THIS DOES NOT CLOSE ROUTING, AND THE REASON IS NOT A MISSING PROOF

`Cost.escape_routes : Go 45 (nn (w R) ⬝ cv v ⬝ rest) (R ⬝ cv v)` is the SUFFICIENT direction.  The
necessary direction -- that a run of `α ⬝ cv (w R) ⬝ cv v` reaching `R ⬝ cv v` must have passed
through a state whose head is `nn (w R)` -- comes in two forms, and they must not be confused.

* PER PAIR, with `R` and `v` universally quantified: **false**, and `nec_outside_false` below proves
  it outright (`routing_without_escape` gives the route, `zero_route_no_escape` gives that no state
  of it is of escape shape).  Put `R := α` and `v := w α`: the target `R ⬝ cv v = α ⬝ cv (w α)` is
  ALREADY a head prefix of the start `α ⬝ cv (w α) ⬝ cv (w α)`, so the run routes in ZERO steps and
  visits no escape state at all; `routing_without_escape_pure` gives a closed pure-S instance
  (`α := S`).  This diagonal is NOT new -- `Ski/RouterCost.lean`'s own docstring records it as what
  refuted the first version of `CostLaw` in the 2026-12-22 review, which is why `Cost.Route` puts
  `∀ R v` where it does.  What is new here is only that it is applied to the NECESSITY link, and
  proved rather than described.
* FOR SOME WELL-CHOSEN PAIR -- "`Route α` → the run of SOME `(R, v)` visits an escape state" -- which
  is the form that would actually turn the obstruction below into `¬ Route α`, and which the sweeps
  stand in for by holding `R` and `v` inert and generic: **neither proved nor refuted here.  Open.**
  The diagonal does not touch it, since it kills only the pair `R := α`.

So the gap between this file and routing is not a missing lemma that the diagonal rules out; it is
the second bullet, and it is open.  Neither
`P5g.router_of_crux`, `P5g.route_of_pick2` nor `P5g.crux_of_pick2` (scratch,
`notes/checks/p4/zero/front2.lean`) supplies it either: all three are implications of the form
"hole filled → routing happens" (`Pick2 → Crux → Router`), i.e. the same sufficient direction, with
no converse anywhere in the chain.

So what follows is an obstruction to the escape SHAPE, and it is reported as that.

## The informal law

Run `α ⬝ cv (w R) ⬝ cv v` by the repo's `step?`, for ANY host `α` and any terms `R`, `v`.  The
written visitor `cv (w R) = S ⬝ (T3 ⬝ w R)` carries the router `w R` under `T3`.  Then at no state of
the run does a COPY of that router ever have a LEAF directly in front of it on any spine, at any
depth.  In particular the escape term `nn (w R) = S ⬝ S ⬝ (w R)` never occurs with that copy in it,
so the head of no state is `nn (w R)` BUILT FROM THE COPY -- and only that: the `Term`-level sentence,
with any `w R`, is false, see `diagonal_escapes` and the limits at the end.  Indeed more: a copy of
the router that is a spine item at all is the SECOND item, with `S ⬝ (S ⬝ S)` first and the head leaf
an `S` -- the state is `T3 ⬝ (w R) ⬝ ⋯`, the deposit, and
nothing else (`copy_item_index_one`, and `copy_index_one_items` for the item-list reading).  That is
the law `Ski/RouterCost.lean`'s docstring states from `trace/t28.py`-`t31.py`: the applied router
sits at distance 1, 3, 4, 5, 6, 7, 8, 10, 11, 18, ... from a visitor head and NEVER at distance 2.
(`t45.py` measures something else -- the three head detectors -- and reports only zeros.)

## The formulation, and why a new labelling was needed

The calculus is `SpineOrder.LTm` unchanged, so `stepL` is the repo's full `step?` (`K` and `I` fire
too) and nothing stops at the first stall.  The labelling is NOT `startL`'s uniform one: the leaves of
`α` get `0`, the visitor's shell `1`, the loop's visitor `cv v` gets `2`, and the router's **head
leaf alone** gets `3` (`labW`, `labX`, `startR`).  The unique label `3` is what makes the SECOND
invariant clause (`¬ IsPre x Pl`) checkable, exactly as `VisitorAdjacency.labP` does it: a proper left prefix of a
term shares its head leaf, hence its label (`IsPre.hdOrigin_eq`), so "no item is a proper prefix of
the packet" reduces to a label inequality.  Under the uniform `lift 1` labelling the clause is FALSE:
the bare `S` leaf inside `T3 = S ⬝ (S ⬝ (S ⬝ S))` is then a label-1 leaf and IS a proper prefix of
the label-1 `w R`, so the no-forging clause could not be stated.

`Ordered` and `ro` play no part here; this invariant is about POSITION, not about origins.  That is
deliberate: `Ski/SpineOrder.lean` is silent at the crux because the origins saturate there (log entry
85, `trace/t27.out`), and no ordering fact is used below.

## The invariant

`W Pl Q` carries two clauses at every application node `f ⬝ x`, hereditarily:

* `x = Pl → ∃ o, f = .ap (.lf .cS o) Q` -- the parent of a copy is a LEAF `S` applied to `Q`, which
  for `Q = S ⬝ (S ⬝ S)` is `T3` on the nose (`copy_parent_erases`);
* `¬ IsPre x Pl` -- no right child is a proper left prefix of the packet.

The first clause does the work twice over.  It gives the conclusion directly, and it also discharges
the hardest case of its own preservation: a copy can never be the argument `x` of a FIRING `S`,
because that would ask `(S ⬝ y) ⬝ z = .lf .cS o`, and `S ⬝ y` is an application.  So of the two nodes
the `S` rule creates with a fresh right child, `y ⬝ x` and `z ⬝ x`, neither has `x = Pl`, and the
third, `(y ⬝ x) ⬝ (z ⬝ x)`, would need `z ⬝ x = Pl`, i.e. `z` a proper prefix of `Pl`, which the second
clause forbids.  The congruence case is vacuous for the same reason: `stepL (.ap (.lf .cS o) Q)` is
`none`, so a node whose left side is the parent of a copy never steps on the left.  `K` and `I`
create no node.

## What is proved

* `W_stepL`, `W_iterL`: the invariant holds at every state of the repo's own run, every rule covered,
  no side condition on the head.
* `W_startR`: it holds at the start, for EVERY `α`, `R` and `v` -- no purity, closedness, inertness
  or distinctness hypothesis anywhere.
* `parent_of_copy`, `copy_under_T3`, `copy_parent_erases`: the parent law, at every state.
* `copy_item_index_one`, `copy_item_index_one_run`: the positive form -- a copy that is a spine item
  is the second item, behind `S ⬝ (S ⬝ S)`, under an `S` head leaf.
* `no_leaf_before_router`: nothing with a leaf last argument ever stands in front of a copy, anywhere
  in any state.
* `no_escape_state`: **the obstruction** -- no state of the run is `nn (w R) ⬝ a₁ ⬝ ⋯ ⬝ a_j` WITH THE
  COPY as the `w R`, for any arguments, hence in particular not `nn (w R) ⬝ cv v ⬝ rest`, the term
  `Cost.escape_routes` routes from.  The labels of the two leading `S` leaves are quantified over, so
  nothing is assumed about where they came from; the third component must be `labW R` on the nose, and
  `gap_is_W` shows a labelled term that merely ERASES to `nn (w R)` is NOT excluded.
* `run_never_escapes`: the two halves in one statement, with the labelled state pinned to the real
  one by `s.erase = u`.
* `startR_run`: the labelled run IS the repo's run on `α ⬝ cv (w R) ⬝ cv v`.
* `copy_becomes_item`: the law is not vacuous.  With `α = S ⬝ S ⬝ S` the written visitor reaches the
  head in two steps and at state 3 the copy IS a spine item, at index 1 behind `Q1` -- the deposit the
  parent law predicts.
* `ex_escape_not_W`, `ex_escape_erase`: the forbidden object exists.  `nn (w R)` with the copy is a
  well-formed labelled term, it erases to `nn (w R)`, and it is not `W` -- which is why no run reaches
  it.
* `diagonal_escapes`, `diagonal_closed_pure`, `routing_without_escape(_pure)`: the scope, below.

## What is NOT proved / where a reader could be misled

* **IT DOES NOT CLOSE ROUTING.**  See the top of this docstring.  `Cost.CostLaw` is untouched.
* **THE CONCLUSION IS ABOUT COPIES, NOT ABOUT TERMS**, and here the `Term` sentence is OUTRIGHT
  FALSE, not merely unproved.  `diagonal_escapes`: take `α := nn (w R)`, which is closed and pure S
  whenever `R` is (`nn_w_pure`, `diagonal_closed_pure` for `R := S`), and `v := w R`.  Then the START
  of the run already IS the escape state and routes in 45 steps.  So "for every closed pure-S `α` and
  all `R`, `v`, the head of no state is `nn (w R)`" is refuted: no theorem of that UNRESTRICTED shape
  can be had, whatever the method.  `α`'s own material is exactly what is not covered -- in the
  diagonal the `w R` is built from `α`'s leaves (label `0`) and is not `labW R`.  What this does NOT
  show is that the copy restriction is forced for the class the program needs: an `α` satisfying
  `Cost.Route` must route for EVERY `R`, so it cannot be `nn (w R)`, and whether the `Term` sentence
  holds for an `α` that does not contain `w R` is open (next bullet).  The diagonal pins the scope; it
  does not vindicate the method on the restricted class.
* The residue, for a reader who wants the `Term` sentence under some hypothesis on `α`, is precisely
  reflection: `no_escape_term_of_reflection` shows that a state erasing to `nn (w R) ⬝ args` has its
  first two components FORCED to be `S` leaves (`erase_eq_S`), so the whole gap is "the third
  component, which erases to `w R`, IS the copy".  That hypothesis is taken explicitly there and is
  NOT discharged.  Whether it could be discharged for an `α` that does not contain `w R` is open;
  `Ski/VisitorAdjacency.lean` records the same gap for its own packet and the same open question.
* `labW R` is a copy of the deposit in the ANCESTOR sense only, which rests, as in `SpineOrder` and
  `VisitorAdjacency`, on two facts proved there for this very calculus -- `stepL` never consults a
  label (`SpineOrder.stepL_relab`) and a step invents none (`SpineOrder.labels_iterL`) -- plus
  inspection of `stepL` for the one residual freedom, a positional permutation of existing labels.
  A formal ancestor statement still has no counterpart.  Label `3` occurs exactly once in `startR`,
  which is what makes the reading "an item that IS `labW R` carries that leaf at its head" the
  intended one.
* Nothing here says a copy is ever CONSUMED, that the run diverges or terminates, or anything about
  `cv v`, the reader `R`, the loop, or `Router`/`Crux`/`Pick2`.  `cv v` enters the statement only as
  the start term's last argument; the obstruction does not use it, and is therefore stated for
  `nn (w R)` applied to ANY arguments, which is strictly stronger than the escape.
* `R` is an arbitrary `Term`, not an inert atom: `w R`'s interior may contain anything, including
  further copies of `S`, `K`, `I` or of `w` of something else.  The proof never inspects it.
* `t45.py`'s detector compares items as TERMS, so the measurement is of the wider sentence and this
  file proves the narrower one.  A cross-check of the parent law against the tracer, on t45's own rig
  (2 056 closed pure-S `α`, fuel 1 500), found 38 133 states in which the BARE `w R` is a spine item,
  every one of them at index 1 with `S ⬝ (S ⬝ S)` in front, and no state whose head is `nn (w R)`.
  THAT FIGURE HAS NO ARTIFACT IN THE TREE: it is an unrecorded session cross-check, not reproducible
  from `notes/`, and should be read as hearsay until its script and `.out` are landed.  A sample
  would not be a theorem in any case, and the diagonal shows the wider sentence is false in general.
* One claim in `Ski/RouterCost.lean`'s docstring reads further than the code: "the law is an
  equivalence, not a one-way bound".  `escape_routes` gives only `escape → routes`, and
  `nec_outside_false` refutes the per-pair converse.  The converse that matters -- for some chosen
  pair -- is open, so the equivalence is unestablished in either direction of reading.  That docstring
  is left as it stands, since it belongs to another session's module; the correction is recorded here.

No `sorry`, no `native_decide`, no `Classical`; every theorem is in the audit gate
(`Ski/Audit.lean`, allow-list `{propext, Quot.sound}`).
-/

open Term

namespace RouterEscape

open SpineOrder (Comb LTm hdOrigin stepL iterL argsL lift)
open VisitorAdjacency (IsPre)
open LastingPair (cv)
open HnfS (PureS)

/-! ## Subterms of a labelled term -/

/-- `Sub u t`: `u` occurs as a subterm of `t`. -/
inductive Sub : LTm → LTm → Prop
  | refl (t : LTm) : Sub t t
  | left {u f x : LTm} : Sub u f → Sub u (.ap f x)
  | right {u f x : LTm} : Sub u x → Sub u (.ap f x)

/-- `t` applied to a list of arguments. -/
def appL (t : LTm) : List LTm → LTm
  | [] => t
  | a :: l => appL (.ap t a) l

theorem Sub_appL {u : LTm} : ∀ (l : List LTm) (t : LTm), Sub u t → Sub u (appL t l)
  | [], _, h => h
  | a :: l, t, h => Sub_appL l (.ap t a) (.left h)

/-! ## The invariant

`W Pl Q t`: hereditarily at every application node `f ⬝ x`, if `x` is the marked packet `Pl` then
`f` is a LEAF `S` applied to `Q` -- so `Pl` can only ever sit where `T3 ⬝ Pl` puts it; and no `x` is
a proper left prefix of `Pl`, which is what stops a step from forging a copy. -/
inductive W (Pl Q : LTm) : LTm → Prop
  | lf (c : Comb) (o : Nat) : W Pl Q (.lf c o)
  | ap {f x : LTm} : W Pl Q f → W Pl Q x → (x = Pl → ∃ o, f = .ap (.lf .cS o) Q) →
      ¬ IsPre x Pl → W Pl Q (.ap f x)

theorem W_sub {Pl Q : LTm} : ∀ {u t : LTm}, Sub u t → W Pl Q t → W Pl Q u := by
  intro u t hs
  induction hs with
  | refl => exact id
  | left _ ih => intro h; cases h with | ap hf _ _ _ => exact ih hf
  | right _ ih => intro h; cases h with | ap _ hx _ _ => exact ih hx

/-- **The one-step lemma.**  Every rule of the repo's `step?` is covered. -/
theorem W_stepL (Pl Q : LTm) : ∀ {t t' : LTm}, W Pl Q t → stepL t = some t' → W Pl Q t' := by
  intro t
  induction t with
  | lf c o => intro t' _ h; simp [SpineOrder.stepL] at h
  | ap f x ihf _ =>
    intro t' hw h
    cases hw with
    | ap hf hx hpar hpre =>
      simp only [SpineOrder.stepL] at h
      split at h
      · rename_i f' hstep
        cases h
        refine .ap (ihf hf hstep) hx ?_ hpre
        intro he
        obtain ⟨o, hfo⟩ := hpar he
        rw [hfo] at hstep
        simp [SpineOrder.stepL] at hstep
      · rename_i hnf
        have hwh := SpineOrder.whnfL_of_none hnf
        cases hwh with
        | lf c o =>
          cases c with
          | cS => simp at h
          | cK => simp at h
          | cI => cases h; exact hx
        | S1 o y => simp at h
        | S2 o y z =>
          cases h
          cases hf with
          | ap hSy hz hparz hprez =>
            cases hSy with
            | ap _ hy _ _ =>
              have hxne : x ≠ Pl := by
                intro he
                obtain ⟨o', ho'⟩ := hpar he
                exact absurd ho' (by simp)
              have hzxne : (LTm.ap z x) ≠ Pl := fun he => hprez (he ▸ IsPre.base x)
              exact .ap (.ap hy hx (fun he => absurd he hxne) hpre)
                (.ap hz hx (fun he => absurd he hxne) hpre)
                (fun he => absurd he hzxne) (fun hp => hprez hp.of_ap)
        | K1 o y =>
          cases h
          cases hf with
          | ap _ hy _ _ => exact hy

theorem W_iterL (Pl Q : LTm) : ∀ {k : Nat} {t s : LTm}, W Pl Q t → iterL k t = some s →
    W Pl Q s := by
  intro k
  induction k with
  | zero => intro t s hw h; simp only [SpineOrder.iterL, Option.some.injEq] at h; cases h; exact hw
  | succ k ih =>
    intro t s hw h
    simp only [SpineOrder.iterL] at h
    cases hs : stepL t with
    | none => rw [hs] at h; simp at h
    | some u => rw [hs] at h; exact ih (W_stepL Pl Q hw hs) h

/-! ## What the invariant says about an occurrence -/

/-- **The parent law.**  Wherever a copy of the packet occurs, its parent node applies a LEAF `S`
to `Q`.  In the router instance that parent is exactly `T3`. -/
theorem parent_of_copy {Pl Q t f : LTm} (h : W Pl Q t) (hs : Sub (.ap f Pl) t) :
    ∃ o, f = .ap (.lf .cS o) Q := by
  have hw := W_sub hs h
  cases hw with
  | ap _ _ hpar _ => exact hpar rfl

/-- **Nothing with a LEAF last argument ever stands in front of a copy.**  `Q` is an application in
the router instance, so a parent whose own last argument is a leaf is impossible. -/
theorem never_leaf_before_copy {Pl Q t : LTm} (h : W Pl Q t) (hQ : ∀ c o, Q ≠ LTm.lf c o)
    (g : LTm) (c : Comb) (o : Nat) : ¬ Sub (.ap (.ap g (.lf c o)) Pl) t := by
  intro hs
  obtain ⟨o', ho'⟩ := parent_of_copy h hs
  have : Q = LTm.lf c o := by
    have := (LTm.ap.injEq g (.lf c o) (.lf .cS o') Q) ▸ ho'
    exact (this.2).symm
  exact hQ c o this

/-! ## The labelling: host `0`, the visitor's shell `1`, the loop's visitor `2`,
and the router's HEAD LEAF `3`

`Cost.w R = S ⬝ (S ⬝ k0) ⬝ (S ⬝ S ⬝ hh R)`; `labW R` is that term with its head leaf labelled `3`
and every other leaf labelled `1`.  The unique label `3` is what makes "no item is a proper prefix of
the packet" checkable: a proper prefix shares the head leaf, hence the label `3`. -/

/-- `S ⬝ (S ⬝ S)`: the spine argument `T3` deposits in front of whatever it carries. -/
def Q1 : LTm := lift 1 (S ⬝ (S ⬝ S))

/-- The router carried by the written visitor, labelled. -/
def labW (R : Term) : LTm :=
  .ap (.ap (.lf .cS 3) (lift 1 (S ⬝ Cost.k0))) (lift 1 (S ⬝ S ⬝ Cost.hh R))

/-- The written visitor `cv (w R) = S ⬝ (T3 ⬝ w R)`, labelled. -/
def labX (R : Term) : LTm := .ap (.lf .cS 1) (.ap (.ap (.lf .cS 1) Q1) (labW R))

/-- The start term `α ⬝ cv (w R) ⬝ cv v`, labelled. -/
def startR (α R v : Term) : LTm := .ap (.ap (lift 0 α) (labX R)) (lift 2 (cv v))

theorem erase_labW (R : Term) : (labW R).erase = Cost.w R := by
  simp [labW, LTm.erase, SpineOrder.erase_lift, Cost.w, Comb.toTerm]

theorem erase_labX (R : Term) : (labX R).erase = cv (Cost.w R) := by
  simp [labX, Q1, LTm.erase, SpineOrder.erase_lift, erase_labW, cv, Launch.T3, Comb.toTerm]

theorem erase_startR (α R v : Term) : (startR α R v).erase = α ⬝ cv (Cost.w R) ⬝ cv v := by
  simp [startR, LTm.erase, SpineOrder.erase_lift, erase_labX]

theorem hdOrigin_lift : ∀ (o : Nat) (t : Term), hdOrigin (lift o t) = o := by
  intro o t
  induction t with
  | S => rfl
  | K => rfl
  | I => rfl
  | app f x ihf _ => simpa [SpineOrder.lift, SpineOrder.hdOrigin] using ihf

theorem hdOrigin_labW (R : Term) : hdOrigin (labW R) = 3 := rfl

theorem hdOrigin_labX (R : Term) : hdOrigin (labX R) = 1 := rfl

theorem hdOrigin_cell (R : Term) :
    hdOrigin (LTm.ap (LTm.ap (.lf .cS 1) Q1) (labW R)) = 1 := rfl

theorem Q1_not_leaf : ∀ (c : Comb) (o : Nat), Q1 ≠ LTm.lf c o := by
  intro c o h; simp [Q1, SpineOrder.lift] at h

/-- A term whose head leaf has a different label is neither the packet nor a prefix of it. -/
theorem off_packet {Pl u : LTm} (h : hdOrigin u ≠ hdOrigin Pl) : u ≠ Pl ∧ ¬ IsPre u Pl :=
  ⟨fun he => h (he ▸ rfl), fun hp => h hp.hdOrigin_eq⟩

/-- Everything labelled uniformly with a label other than the packet's head label is `W`. -/
theorem W_lift {Pl Q : LTm} {o : Nat} (ho : o ≠ hdOrigin Pl) : ∀ t : Term, W Pl Q (lift o t) := by
  intro t
  induction t with
  | S => exact .lf _ _
  | K => exact .lf _ _
  | I => exact .lf _ _
  | app f x ihf ihx =>
    have h := off_packet (Pl := Pl) (u := lift o x) (by rw [hdOrigin_lift]; exact ho)
    exact .ap ihf ihx (fun he => absurd he h.1) h.2

/-- Material labelled uniformly `o ≠ 3` is neither the packet nor a prefix of it. -/
theorem lift_off (R : Term) {o : Nat} (ho : o ≠ 3) (t : Term) :
    lift o t ≠ labW R ∧ ¬ IsPre (lift o t) (labW R) :=
  off_packet (by rw [hdOrigin_lift, hdOrigin_labW]; exact ho)

theorem W_lift' (R : Term) {o : Nat} (ho : o ≠ 3) (t : Term) : W (labW R) Q1 (lift o t) :=
  W_lift (by rw [hdOrigin_labW]; exact ho) t

theorem W_labW (R : Term) : W (labW R) Q1 (labW R) := by
  have h1 := lift_off R (o := 1) (by decide) (S ⬝ Cost.k0)
  have h2 := lift_off R (o := 1) (by decide) (S ⬝ S ⬝ Cost.hh R)
  exact .ap (.ap (.lf _ _) (W_lift' R (by decide) _) (fun he => absurd he h1.1) h1.2)
    (W_lift' R (by decide) _) (fun he => absurd he h2.1) h2.2

theorem W_labX (R : Term) : W (labW R) Q1 (labX R) := by
  have hq := lift_off R (o := 1) (by decide) (S ⬝ (S ⬝ S))
  have hinner : W (labW R) Q1 (.ap (.ap (.lf .cS 1) Q1) (labW R)) :=
    .ap (.ap (.lf _ _) (W_lift' R (by decide) _) (fun he => absurd he hq.1) hq.2) (W_labW R)
      (fun _ => ⟨1, rfl⟩) (IsPre.irrefl _)
  have htop := off_packet (Pl := labW R) (u := LTm.ap (LTm.ap (.lf .cS 1) Q1) (labW R))
    (by rw [hdOrigin_cell, hdOrigin_labW]; decide)
  exact .ap (.lf _ _) hinner (fun he => absurd he htop.1) htop.2

/-- **The invariant holds at the start**, for every host `α`, every reader `R` and every visitor
`v`.  No purity, closedness or inertness hypothesis anywhere. -/
theorem W_startR (α R v : Term) : W (labW R) Q1 (startR α R v) := by
  have hx := off_packet (Pl := labW R) (u := labX R)
    (by rw [hdOrigin_labX, hdOrigin_labW]; decide)
  have hv := lift_off R (o := 2) (by decide) (cv v)
  exact .ap (.ap (W_lift' R (by decide) _) (W_labX R)
    (fun he => absurd he hx.1) hx.2) (W_lift' R (by decide) _)
    (fun he => absurd he hv.1) hv.2

/-! ## The run -/

/-- The labelled run IS the repo's run. -/
theorem startR_run (α R v : Term) (k : Nat) :
    (iterL k (startR α R v)).map LTm.erase = iter k (α ⬝ cv (Cost.w R) ⬝ cv v) := by
  rw [SpineOrder.erase_iterL, erase_startR]

/-- Every state of the run satisfies the invariant. -/
theorem W_state (α R v : Term) (k : Nat) {s : LTm} (h : iterL k (startR α R v) = some s) :
    W (labW R) Q1 s := W_iterL _ _ (W_startR α R v) h

/-- **The parent law along the run**: at every state, every occurrence of a copy of the router sits
directly under `T3` -- a leaf `S` applied to `S ⬝ (S ⬝ S)`, which is `T3` on the nose. -/
theorem copy_under_T3 (α R v : Term) (k : Nat) {s f : LTm} (h : iterL k (startR α R v) = some s)
    (hs : Sub (.ap f (labW R)) s) : ∃ o, f = .ap (.lf .cS o) Q1 :=
  parent_of_copy (W_state α R v k h) hs

/-- and the erased parent really is `T3`. -/
theorem copy_parent_erases (α R v : Term) (k : Nat) {s f : LTm}
    (h : iterL k (startR α R v) = some s) (hs : Sub (.ap f (labW R)) s) :
    f.erase = Launch.T3 := by
  obtain ⟨o, ho⟩ := copy_under_T3 α R v k h hs
  simp [ho, Q1, LTm.erase, SpineOrder.erase_lift, Launch.T3, Comb.toTerm]

/-- **THE OBSTRUCTION, invariant form.**  No state of the run of `α ⬝ cv (w R) ⬝ cv v` contains
anywhere a copy of the router with a LEAF directly in front of it.  `nn (w R) = S ⬝ S ⬝ w R` is
exactly that shape, so the escape term never occurs. -/
theorem no_leaf_before_router (α R v : Term) (k : Nat) {s : LTm}
    (h : iterL k (startR α R v) = some s) (g : LTm) (c : Comb) (o : Nat) :
    ¬ Sub (.ap (.ap g (.lf c o)) (labW R)) s :=
  never_leaf_before_copy (W_state α R v k h) Q1_not_leaf g c o

/-- **THE OBSTRUCTION, the escape's own shape.**  No state of the run is
`nn (w R) ⬝ a₁ ⬝ ⋯ ⬝ a_j` for any arguments -- in particular not
`nn (w R) ⬝ cv v ⬝ rest`, the term `Cost.escape_routes` routes from.  The `w R` here is the COPY the
written visitor carries (see the limits below). -/
theorem no_escape_state (α R v : Term) (k : Nat) {s : LTm}
    (h : iterL k (startR α R v) = some s) (h₁ o₁ : Nat) (args : List LTm) :
    s ≠ appL (.ap (.ap (.lf .cS h₁) (.lf .cS o₁)) (labW R)) args := by
  intro he
  exact no_leaf_before_router α R v k h (.lf .cS h₁) .cS o₁
    (he ▸ Sub_appL args _ (.refl _))

/-! ### The positive form: a copy is a spine item only at index 1, behind `S ⬝ (S ⬝ S)`

`sl` counts the spine items.  Since the parent of a copy is a leaf applied to `Q1`, a copy that is a
spine item at all is the SECOND item, with `Q1 = S ⬝ (S ⬝ S)` first and the head leaf an `S` -- i.e.
the state is `T3 ⬝ (w R) ⬝ ⋯`, the deposit, and nothing else.  This is the law
`notes/UNIV-STEP2-LOG.md` entries 86-90 measured (`trace/t28.py`-`t31.py`): the applied router is at
distance 1, 3, 4, 5, ... from a visitor head and NEVER at distance 2. -/

/-- The number of spine items. -/
def sl : LTm → Nat
  | .lf _ _ => 0
  | .ap f _ => sl f + 1

theorem sl_appL : ∀ (l : List LTm) (t : LTm), sl (appL t l) = sl t + l.length
  | [], t => by simp [appL]
  | a :: l, t => by
    simpa [appL, sl, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using sl_appL l (.ap t a)

/-- **The deposit is the only place a copy can be an item.**  If a copy of the router is the item
after `pre` on the spine of a state, then `pre` is exactly `[S ⬝ (S ⬝ S)]` and the head leaf is `S`. -/
theorem copy_item_index_one {Pl Q s : LTm} (h : W Pl Q s) (c : Comb) (o' : Nat)
    (pre post : List LTm) (he : s = appL (.ap (appL (.lf c o') pre) Pl) post) :
    c = .cS ∧ pre = [Q] := by
  obtain ⟨o, ho⟩ := parent_of_copy h (he ▸ Sub_appL post _ (.refl _))
  have hlen : pre.length = 1 := by
    have h1 : sl (appL (.lf c o') pre) = pre.length := by simpa [sl] using sl_appL pre (.lf c o')
    rw [ho] at h1
    simpa [sl] using h1.symm
  match pre, hlen with
  | [a], _ =>
    simp only [appL] at ho
    injection ho with h1 h2
    injection h1 with h3 _
    exact ⟨h3, by rw [h2]⟩

/-- the same along the run. -/
theorem copy_item_index_one_run (α R v : Term) (k : Nat) {s : LTm}
    (h : iterL k (startR α R v) = some s) (c : Comb) (o' : Nat) (pre post : List LTm)
    (he : s = appL (.ap (appL (.lf c o') pre) (labW R)) post) : c = .cS ∧ pre = [Q1] :=
  copy_item_index_one (W_state α R v k h) c o' pre post he

/-! ### The converse of that hypothesis shape, so the law covers EVERY spine occurrence

`copy_item_index_one` is phrased with `appL`.  On its own a reader could not tell whether that form
captures "the copy is a spine item"; `item_shape` shows it does -- every state whose item list splits
as `l₁ ++ Pl :: l₂` can be written in exactly that form -- so `copy_index_one_items` is the honest
reading, over `argsL`.  (Found by the Wizard, 2026-12-23, finding Q3; the file had the theorem
without the converse, which is the kind of phrasing a reader can over-read.) -/

theorem appL_app : ∀ (l₁ l₂ : List LTm) (t : LTm), appL t (l₁ ++ l₂) = appL (appL t l₁) l₂
  | [], _, _ => by simp [appL]
  | a :: l, l₂, t => by simpa [appL] using appL_app l l₂ (.ap t a)

theorem spine_decomp : ∀ t : LTm, ∃ c o, ∀ acc : List LTm,
    appL t acc = appL (LTm.lf c o) (argsL t acc) := by
  intro t
  induction t with
  | lf c o => exact ⟨c, o, fun acc => by simp [argsL]⟩
  | ap f x ihf _ =>
    obtain ⟨c, o, h⟩ := ihf
    exact ⟨c, o, fun acc => by
      have hstep : appL (LTm.ap f x) acc = appL f (x :: acc) := rfl
      rw [hstep, h (x :: acc)]
      rfl⟩

/-- Any term in which `Pl` is a spine item can be written in `copy_item_index_one`'s form. -/
theorem item_shape {Pl s : LTm} {l₁ l₂ : List LTm} (h : argsL s [] = l₁ ++ Pl :: l₂) :
    ∃ c o, s = appL (.ap (appL (.lf c o) l₁) Pl) l₂ := by
  obtain ⟨c, o, hd⟩ := spine_decomp s
  refine ⟨c, o, ?_⟩
  have h0 : s = appL (LTm.lf c o) (argsL s []) := by simpa [appL] using hd []
  rw [h0, h, appL_app l₁ (Pl :: l₂)]
  rfl

/-- **The positive law over `argsL`**: if a copy of the router is a spine item of a state, the items
in front of it are exactly `[S ⬝ (S ⬝ S)]`.  So it is the item at index 1, and it is a spine item at
most once. -/
theorem copy_index_one_items (α R v : Term) (k : Nat) {s : LTm}
    (h : iterL k (startR α R v) = some s) (l₁ l₂ : List LTm)
    (he : argsL s [] = l₁ ++ labW R :: l₂) : l₁ = [Q1] := by
  obtain ⟨c, o, hs⟩ := item_shape he
  exact (copy_item_index_one_run α R v k h c o l₁ l₂ hs).2

/-! ## The law is not vacuous: a copy really does become a spine item

`α = S ⬝ S ⬝ S` brings the written visitor to the head in two steps; at the third state the copy of
the router IS a spine item, with `Q1 = S ⬝ (S ⬝ S)` directly in front of it -- the deposit the
parent law predicts.  (The "153 such states" figure belongs to `trace/t28.out` / `t31.out`, not to
`t45.out`, which reports only zeros.) -/
theorem copy_becomes_item (R v : Term) :
    ∃ s, iterL 3 (startR (S ⬝ S ⬝ S) R v) = some s ∧ (argsL s []).take 2 = [Q1, labW R] :=
  ⟨_, rfl, rfl⟩

/-! ## The `Term`-level sentence is FALSE, so the restriction to copies is forced

Take `α := nn (w R)` -- closed and pure S whenever `R` is -- and `v := w R`.  Then the START of the
run already IS the escape state, and it routes in 45 steps.  So no theorem of the form "for every
closed pure-S `α` and every `R`, `v`, the run of `α ⬝ cv (w R) ⬝ cv v` never has head `nn (w R)`"
can be true; the `w R` in the obstruction above must be the COPY, and `α`'s own material is exactly
what is not covered. -/
theorem w_pure {R : Term} (h : PureS R) : PureS (Cost.w R) := by
  unfold Cost.w Cost.k0 Cost.hh Cost.zz RaceRound.U ReusedLoop.qf Launch.F1 Launch.T3
    OpenLetter.g
  repeat' first | exact h | constructor

theorem nn_w_pure {R : Term} (h : PureS R) : PureS (SameCopy.nn (Cost.w R)) := by
  unfold SameCopy.nn
  exact .app (.app .S .S) (w_pure h)

/-- The diagonal: a closed pure-S `α` whose run reaches `R ⬝ cv v` at once.  It is NOT a router --
`Cost.Route` asks for every `R` and `v`, and this `α` depends on `R` -- but it does refute the
`Term`-level reading of the obstruction. -/
theorem diagonal_escapes (R : Term) :
    LoopContract.Go 45 (SameCopy.nn (Cost.w R) ⬝ cv (Cost.w R) ⬝ cv (Cost.w R))
      (R ⬝ cv (Cost.w R)) :=
  Cost.escape_routes R (Cost.w R) (cv (Cost.w R))

theorem diagonal_closed_pure : PureS (SameCopy.nn (Cost.w S)) := nn_w_pure .S

/-! ## The forbidden object exists: the invariant is doing work

The escape term is a perfectly good labelled term that erases to `nn (w R)`; what the invariant says
is that no state of the run is it. -/

theorem ex_escape_erase (R : Term) :
    (LTm.ap (LTm.ap (.lf .cS 0) (.lf .cS 0)) (labW R)).erase = SameCopy.nn (Cost.w R) := by
  simp [LTm.erase, Comb.toTerm, erase_labW, SameCopy.nn]

theorem ex_escape_not_W (R : Term) :
    ¬ W (labW R) Q1 (LTm.ap (LTm.ap (.lf .cS 0) (.lf .cS 0)) (labW R)) := by
  intro h
  cases h with
  | ap _ _ hpar _ =>
    obtain ⟨o, ho⟩ := hpar rfl
    injection ho with _ h2
    exact Q1_not_leaf .cS 0 h2.symm

/-! ### and the invariant does NOT forbid a term that merely ERASES to the escape

The separation is by LABEL, not by erasure.  `gap_is_W` exhibits a labelled term that erases to
`nn (w R)` and satisfies the invariant, so the reflection gap recorded below is a fact about the
statement, not a hedge.  (Wizard, 2026-12-23, Q1.) -/

theorem gap_erases (R : Term) :
    (LTm.ap (LTm.ap (.lf .cS 0) (.lf .cS 0)) (lift 1 (Cost.w R))).erase
      = SameCopy.nn (Cost.w R) := by
  simp [LTm.erase, Comb.toTerm, SpineOrder.erase_lift, SameCopy.nn]

theorem gap_is_W (R : Term) :
    W (labW R) Q1 (LTm.ap (LTm.ap (.lf .cS 0) (.lf .cS 0)) (lift 1 (Cost.w R))) := by
  have h0 : hdOrigin (LTm.lf Comb.cS 0) ≠ hdOrigin (labW R) := by rw [hdOrigin_labW]; decide
  have hA := off_packet (Pl := labW R) h0
  have hB := lift_off R (o := 1) (by decide) (Cost.w R)
  exact .ap (.ap (.lf _ _) (.lf _ _) (fun he => absurd he hA.1) hA.2)
    (W_lift' R (by decide) _) (fun he => absurd he hB.1) hB.2

/-! ## The `Term` sentence, reduced to reflection

If a state ERASES to `nn (w R) ⬝ args` then its first two components are forced to be `S` leaves
(`erase_eq_S`); the whole residue is whether its third component, which erases to `w R`, IS the copy.
That is the same reflection gap `Ski/VisitorAdjacency.lean` records, and `diagonal_escapes` below
shows it is not a gap in the method: the `Term` sentence is FALSE. -/

theorem erase_eq_S : ∀ {u : LTm}, u.erase = S → ∃ o, u = .lf .cS o := by
  intro u h
  cases u with
  | lf c o =>
    cases c with
    | cS => exact ⟨o, rfl⟩
    | cK => simp [LTm.erase, Comb.toTerm] at h
    | cI => simp [LTm.erase, Comb.toTerm] at h
  | ap f x => simp [LTm.erase] at h

theorem no_escape_term_of_reflection (α R v : Term) (k : Nat) {s : LTm}
    (h : iterL k (startR α R v) = some s) {u₁ u₂ u₃ : LTm} {args : List LTm}
    (hs : s = appL (.ap (.ap u₁ u₂) u₃) args)
    (he1 : u₁.erase = S) (he2 : u₂.erase = S) (hrefl : u₃ = labW R) : False := by
  obtain ⟨o₁, rfl⟩ := erase_eq_S he1
  obtain ⟨o₂, rfl⟩ := erase_eq_S he2
  subst hrefl
  exact no_escape_state α R v k h o₁ o₂ args hs

/-! ## ROUTING DOES NOT REQUIRE THE ESCAPE SHAPE

`Cost.escape_routes` is the sufficient direction.  The necessary direction -- a run of
`α ⬝ cv (w R) ⬝ cv v` that reaches `R ⬝ cv v` must have had a state whose head is `nn (w R)` -- is
FALSE when it is universally quantified over `R` and `v` PER PAIR.  Put `R := α` and `v := w α`: the
target `R ⬝ cv v = α ⬝ cv (w α)` is already a head prefix of the start `α ⬝ cv (w α) ⬝ cv (w α)`, so
the run routes in ZERO steps (`routing_without_escape`) and no state of it is of escape shape
(`zero_route_no_escape`); together these refute the per-pair statement (`nec_outside_false`).  The
witness is degenerate -- the start IS the target -- and the diagonal is the one
`Ski/RouterCost.lean`'s docstring already records from the 2026-12-22 review; what is added here is
the necessity reading, and a proof in place of a description.

The form that WOULD close routing is the existential one -- `Route α` → SOME pair's run visits an
escape state -- and it is untouched: open.  Consequence for the ledger: `no_escape_state` above is an
obstruction to the escape SHAPE, and does NOT close routing; `L-Lean.RouterEnum.1` keeps its `[E]`. -/

/-- **Routing with no escape state**, for every `α`: the run is zero steps long. -/
theorem routing_without_escape (α : Term) (rest : List Term) :
    ParityStack.Hd 0 (SteeredLoop.on (α ⬝ cv (Cost.w α) ⬝ cv (Cost.w α)) rest)
      (SteeredLoop.on (α ⬝ cv (Cost.w α)) (cv (Cost.w α) :: rest)) := .refl _

/-- The same with a closed pure-S `α`, so the hypothesis class of the cost law is met. -/
theorem routing_without_escape_pure (rest : List Term) :
    PureS S ∧ ParityStack.Hd 0 (SteeredLoop.on (S ⬝ cv (Cost.w S) ⬝ cv (Cost.w S)) rest)
      (SteeredLoop.on (S ⬝ cv (Cost.w S)) (cv (Cost.w S) :: rest)) :=
  ⟨.S, .refl _⟩

/-! ### and that route really does visit no escape state

`Hd 0 X X` alone does not say the run avoided the escape; this is the other half, by spine length.
(Wizard, 2026-12-23, Q4: without it `routing_without_escape` refutes nothing.) -/

/-- The number of spine items of a `Term`. -/
def spL (t : Term) : Nat := (SpineOrder.argsT t []).length

theorem spL_acc (t : Term) (acc : List Term) :
    (SpineOrder.argsT t acc).length = spL t + acc.length := by
  rw [SpineOrder.argsT_spine t acc]
  unfold spL
  rw [SpineOrder.argsT_spine t ([] : List Term)]
  simp

theorem spL_app (f x : Term) : spL (f ⬝ x) = spL f + 1 := by
  show (SpineOrder.argsT (f ⬝ x) []).length = _
  rw [show SpineOrder.argsT (f ⬝ x) [] = SpineOrder.argsT f [x] from rfl, spL_acc]
  simp

theorem spL_on : ∀ (r : List Term) (t : Term), spL (SteeredLoop.on t r) = spL t + r.length := by
  intro r
  induction r with
  | nil => intro t; simp [SteeredLoop.on]
  | cons a r ih =>
    intro t
    have h : SteeredLoop.on t (a :: r) = SteeredLoop.on (t ⬝ a) r := rfl
    rw [h, ih (t ⬝ a), spL_app]
    simp [Nat.add_assoc, Nat.add_comm]

/-- **The zero-step route visits no escape state**: its only state has two spine items, and every
`nn (w S) ⬝ cv v ⬝ args` has at least three. -/
theorem zero_route_no_escape (args : List Term) :
    SteeredLoop.on (S ⬝ cv (Cost.w S) ⬝ cv (Cost.w S)) []
      ≠ SteeredLoop.on (SameCopy.nn (Cost.w S) ⬝ cv (Cost.w S)) args := by
  intro he
  have h := congrArg spL he
  rw [spL_on, spL_on] at h
  simp [spL, SpineOrder.argsT, SameCopy.nn, cv] at h
  omega

/-- **The per-pair necessity statement is refuted.**  There is no need of any hypothesis on `α`:
`α := S` is closed and pure S, it routes in zero steps, and no state of that run is of escape
shape. -/
theorem nec_outside_false :
    ¬ (∀ (α R v : Term) (rest : List Term) (n : Nat) (l : List Term),
        ParityStack.Hd n (SteeredLoop.on (α ⬝ cv (Cost.w R) ⬝ cv v) rest)
          (SteeredLoop.on (R ⬝ cv v) l) →
        ∃ k, k ≤ n ∧ ∃ u args, iter k (SteeredLoop.on (α ⬝ cv (Cost.w R) ⬝ cv v) rest) = some u
          ∧ u = SteeredLoop.on (SameCopy.nn (Cost.w R) ⬝ cv v) args) := by
  intro h
  obtain ⟨k, hk, u, args, hu, heq⟩ :=
    h S S (Cost.w S) [] 0 (cv (Cost.w S) :: []) (routing_without_escape_pure []).2
  have hk0 : k = 0 := Nat.le_zero.mp hk
  subst hk0
  simp only [iter, Option.some.injEq] at hu
  exact zero_route_no_escape args (hu ▸ heq)

/-! ## The law, both halves in one statement -/

/-- **THE LAW.**  For every host `α` and all `R`, `v`: at every step of the repo's OWN run of
`α ⬝ cv (w R) ⬝ cv v`, the state is not `nn (w R) ⬝ a₁ ⬝ ⋯ ⬝ a_j`, with `w R` the copy the written
visitor carries.  The labelled state is pinned to the real one by `s.erase = u`; read the two halves
together, neither alone is the law. -/
theorem run_never_escapes (α R v : Term) (k : Nat) {u : Term}
    (h : iter k (α ⬝ cv (Cost.w R) ⬝ cv v) = some u) :
    ∃ s : LTm, iterL k (startR α R v) = some s ∧ s.erase = u ∧
      ∀ (h₁ o₁ : Nat) (args : List LTm),
        s ≠ appL (.ap (.ap (.lf .cS h₁) (.lf .cS o₁)) (labW R)) args := by
  have hm := startR_run α R v k
  rw [h] at hm
  cases hs : iterL k (startR α R v) with
  | none => rw [hs] at hm; simp at hm
  | some s =>
    rw [hs] at hm
    simp only [Option.map_some, Option.some.injEq] at hm
    exact ⟨s, rfl, hm, fun h₁ o₁ args => no_escape_state α R v k hs h₁ o₁ args⟩

end RouterEscape
