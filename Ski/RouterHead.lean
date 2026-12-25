import Ski.RouterEscape
import Ski.GrowthWall
import Ski.ForLoop

/-!
# The head case of the router obstruction is FALSE, and the router shape is reachable

Notes: `notes/UNIV-STEP2-LOG.md` entries 86-90, 115, 117; `notes/LAWS.md` L-Lean.RouterEnum.1;
`notes/INTERFACES.md`'s router table; the measurements `notes/checks/p4/zero/trace/t45.py`-`t48.py`.

`Ski/RouterEscape.lean` proves, for every host `α` and all `R`, `v`, that no state of the run of
`α ⬝ cv (w R) ⬝ cv v` has a copy of the written visitor's router with a LEAF in front of it
(`no_leaf_before_router`), hence that no state is `nn (w R) ⬝ args` built from that copy
(`no_escape_state`).  Its own limits section names the hole: those statements constrain the copy as
a RIGHT CHILD, and **a state in which the copy HEADS a spine is unconstrained**.

**This file settles that hole: the head case is FALSE, and not narrowly.**  For the host
`hostI = S ⬝ I ⬝ (K ⬝ (K ⬝ (K ⬝ I)))` and EVERY `R` and `v`, the state at step 16 of the repo's own
run of `hostI ⬝ cv (w R) ⬝ cv v` is

    w R ⬝ cv v ⬝ r₁ ⬝ r₂ ⬝ r₃

with the `w R` a COPY of the router the written visitor carries (`copy_heads_state`, over the
labelled run).
That is the router shape of `notes/INTERFACES.md`'s table on the nose -- the router's own term at the
head with the loop's visitor as its argument -- and the run goes on to the reader: at step 54 the
state is `R ⬝ cv v ⬝ ⋯` (`reaches_reader`).

**The positive half needs no reading of the labels.**  `router_shape_reachable` is stated over plain
`Term` and the repo's own `iter`, with no labelling anywhere: the state at step 16 IS
`w R ⬝ cv v ⬝ r₁ ⬝ r₂ ⬝ r₃`.  The labelled form adds only that this `w R` is the carried copy, and it
carries the same ancestor caveat as `Ski/RouterEscape.lean` (label `3` occurs once in `startR`,
`stepL` consults no label and invents none; a formal ancestor statement still has no counterpart).
Nothing in the refutation depends on that caveat.

`w_routes` -- the table's 38, promoted here from inside the `Cost.escape_routes` chain to a theorem
of its own -- says `w R ⬝ cv v` comes to `R ⬝ cv v` in 38 steps, and 16 + 38 = 54 accounts for
`reaches_reader`.  That is the explanation and not the proof: `reaches_reader` is proved directly, by
running the 54 steps.

So the escape-shape obstruction does not generalise to the head position, and the generalisation is
not merely unproved: a witness exists, for every `R` and `v` at once.

## This contradicts nothing in `Ski/RouterEscape.lean`

The two shapes are different, and the witness satisfies both statements:

* `no_escape_state` forbids `appL (.ap (.ap (.lf .cS h₁) (.lf .cS o₁)) (labW R)) args` -- the copy as
  the third component of `nn (w R)`.  `still_no_escape_state` records that it continues to hold at
  step 16, of the very state exhibited here.
* the witness is `appL (labW R) args` -- the copy as the HEAD.  The invariant `W` cannot exclude it:
  `W_head_allowed` gives the three (weak) conditions `W` puts on a head occurrence, and
  `W_router_shape` shows the router term applied to the visitor meets them, so it satisfies `W`
  itself.  The hole is therefore in the invariant and not in the proof that used it.

**How to read "heads a spine".**  `w R = S ⬝ (S ⬝ k0) ⬝ (S ⬝ S ⬝ hh R)` is itself `S`-headed, so the
MAXIMAL spine of the step-16 state is a bare `S` leaf with six arguments
`[S ⬝ k0, S ⬝ S ⬝ hh R, cv v, r₁, r₂, r₃]`: the router is the head prefix made of that leaf and the
first TWO of them, and `cv v` is the third.  That is the same reading `Cost.escape_routes`
uses of `nn (w R) ⬝ cv v ⬝ rest`, and it is the only reading available in this calculus.  A second
consequence of `S`-duplication: by step 16 the state carries several occurrences of `labW R`, so
"the copy" is singular only in the ancestor sense (Wizard, 2026-12-23).

## WHAT THIS DOES *NOT* SHOW: `Cost.CostLaw` is untouched, and for two separate reasons

* **`hostI` is not pure S.**  It uses `K` and `I`, and `Cost.CostLaw` quantifies over `PureS α`.
  Nothing here is a counterexample to it, and nothing here says a pure-S host can do this.  The
  witness brings the copy's application to the head through an `I`, and `K`-material is what puts the
  `I` where it is needed.  Whether pure-S material can do the same is NOT settled here, in either
  direction: there is no theorem below about the pure-S class, and the reading that `T3`'s deposit
  leaves the copy's application in a position only an `I` or `K` head can promote is an INFORMAL
  reading of the step rule, not proved.  `t48.py` reports zero routing over 2 056 closed pure-S `α`
  at fuel 1 500, which is a sample and not a theorem.
* **`hostI` does not satisfy `Cost.Route`** -- `not_route_hostI`, proved below.  And the reason is
  NOT that it fails to reach the reader, which it demonstrably does: `Route` is phrased with
  `ParityStack.Hd`, which carries `hdS t = true` on the source of every step, so it constrains the
  head of every state strictly before its target (and at `n = 0` constrains nothing).  The head of
  `hostI`'s run is an `I` at state 1 (`head_not_S`), so no `Hd` run of length `≥ 2` starts from it
  with any trailing arguments (`no_hd_two`), and the two short cases go by shape.  The 54-step route
  lives in `step?`/`iter`, which is what `Ski/RouterEscape.lean` is stated over.  Read
  `not_route_hostI` as a fact about `Route`'s formulation and not about `hostI`'s behaviour: a host
  can reach `R ⬝ cv v` for every `R` and `v` and still not `Route`.

So: the obstruction's head case is closed negatively, the `S`-headed question is open, and the
existential necessity link (`RouterEscape`'s second bullet) is untouched -- it is out of scope here
and remains the line's bottleneck.

## The two promoted router facts

`notes/INTERFACES.md`'s router table lists four shapes that take `cv v` to `R ⬝ cv v`.  Two were
library theorems (`w R` at 38 -- here `w_routes`, previously only inside `Cost.escape_routes`' chain;
`nn u ⬝ R` at 2 -- `LoopContract.nn_go`).  Two were scratch, and are promoted here:

* `hh_reader`: `h R ⬝ cv v` at 8 steps, from `P5x.h_reader` in `notes/checks/p4/zero/expose.lean`.
  `P5x.h` is `Cost.hh` on the nose (same `z`, same `qf`), so no definition had to be copied.
* `np_second`: `np R y H ⬝ cv v` at 8 steps, from `P5t.np_second` in
  `notes/checks/p4/zero/split.lean` (also in `compose.lean`, `tag.lean`, `front2.lean`).  `P5t.z` is
  `Cost.zz`, so only `tag` and `np` are new here.

Both survived the move unchanged and both turn out to be instances of ONE lemma: `zz_reader`, which
takes the second argument of `zz R` to be ARBITRARY.  `Cost.hh R = zz R ⬝ (qf ⬝ zz R)` and
`np R y H = zz R ⬝ tag y H` are two choices of it, so the promotions are corollaries and the
duplication between the four scratch files does not enter the library.

## The four-shape invariant is NOT stated

The goal this file was written for asked for it only if the head case closed positively.  It did
not, and the invariant is false in its UNRESTRICTED form: `router_shape_reachable` is a state of a
run which IS the shape `w R ⬝ cv v`.  The invariant as the goal stated it ranges over closed pure-S
`α` (that is what `t48.py` sweeps), and `hostI` is not pure S, so the pure-S form of all four shapes
is untouched -- open, in both directions.  The three remaining shapes are likewise neither proved nor
refuted here, for any class of host.

No `sorry`, no `native_decide`, no `Classical`; every theorem is in the audit gate
(`Ski/Audit.lean`, allow-list `{propext, Quot.sound}`).
-/

open Term

namespace RouterHead

open SpineOrder (LTm iterL lift argsL hdOrigin)
open VisitorAdjacency (IsPre)
open RouterEscape (W Q1 labW startR appL Sub Sub_appL W_labW W_lift' lift_off)
open LastingPair (cv)
open LoopContract (Go go_of)
open Launch (T3)
open ReusedLoop (qf)

/-! ## The invariant `W` is too weak to exclude a copy at the head

Before the witness, the structural reason there is a hole at all.  `W Pl Q` constrains the PARENT of
a copy: at `f ⬝ x` with `x = Pl` it demands `f = S ⬝ Q`.  Of a copy at the head, `Pl ⬝ x`, it demands
only what it demands of every subterm -- that `Pl` and `x` are themselves `W`, that `x` is not the
packet, and that `x` is not a proper prefix of it, which is exactly the hypothesis list of
`W_head_allowed`.  So `W` does exclude `Pl ⬝ Pl`; what it does not exclude is the witness below, and
`W_router_shape` proves that.  The head case was therefore never within reach of this invariant and
a different one would be needed -- a reading of the invariant, not a theorem: nothing here
quantifies over strengthenings. -/

/-- **`W` permits the copy at the head.**  Whatever `x` is, as long as it is itself `W`, is not the
packet and is not a proper prefix of it, the application `Pl ⬝ x` is `W`. -/
theorem W_head_allowed {Pl Q x : LTm} (hP : W Pl Q Pl) (hx : W Pl Q x) (hne : x ≠ Pl)
    (hpre : ¬ IsPre x Pl) : W Pl Q (.ap Pl x) :=
  .ap hP hx (fun he => absurd he hne) hpre

/-- **and the router shape itself is `W`.**  `w R ⬝ cv v`, with the `w R` the copy, satisfies the
invariant that `Ski/RouterEscape.lean` carries along the run.  So the invariant cannot exclude the
state the next section exhibits, and the hole is in the invariant and not in its use. -/
theorem W_router_shape (R v : Term) : W (labW R) Q1 (.ap (labW R) (lift 2 (cv v))) :=
  W_head_allowed (W_labW R) (W_lift' R (by decide) _) (lift_off R (by decide) (cv v)).1
    (lift_off R (by decide) (cv v)).2

/-! ## The witness: a host whose run puts the copy at the head, applied to the visitor

`hostI` hands the written visitor two arguments with the loop's visitor second, so that `T3`'s
deposit receives `cv v` and the copy is applied to it; the `K`-material that follows then brings the
copy's application to the head of the state through an `I`.  Both steps are deliberate, and both use
`K` or `I`; whether a pure-S host can do the same is NOT settled here, in either direction (see the
limits in the docstring). -/

/-- The host.  NOT pure S -- that is the point, and the limit. -/
def hostI : Term := S ⬝ I ⬝ (K ⬝ (K ⬝ (K ⬝ I)))

/-- **THE HEAD CASE, refuted.**  At step 16 of the repo's own labelled run, for every `R` and `v`,
the state IS the copy applied to the loop's visitor and three further arguments. -/
theorem copy_heads_state (R v : Term) :
    ∃ a b c, iterL 16 (startR hostI R v) = some (appL (labW R) [lift 2 (cv v), a, b, c]) :=
  ⟨_, _, _, rfl⟩

/-- the same as an occurrence statement, to be read against
`RouterEscape.no_leaf_before_router`. -/
theorem copy_heads_sub (R v : Term) :
    ∃ s, iterL 16 (startR hostI R v) = some s ∧ Sub (.ap (labW R) (lift 2 (cv v))) s := by
  obtain ⟨a, b, c, h⟩ := copy_heads_state R v
  exact ⟨_, h, Sub_appL [a, b, c] _ (.refl _)⟩

/-- **The general sentence, refuted.**  There is no theorem of the shape
"no state of any run is the copy applied to anything". -/
theorem head_case_false :
    ¬ ∀ (α R v : Term) (k : Nat) (s : LTm) (args : List LTm),
        iterL k (startR α R v) = some s → s ≠ appL (labW R) args := by
  intro h
  obtain ⟨a, b, c, hs⟩ := copy_heads_state S S
  exact h hostI S S 16 _ [lift 2 (cv S), a, b, c] hs rfl

/-- **THE ROUTER SHAPE, over `Term` and the repo's own `step?`.**  No labels: at step 16 the state
of the run of `hostI ⬝ cv (w R) ⬝ cv v` is `w R ⬝ cv v` applied to three arguments, for every `R`
and every `v`. -/
theorem router_shape_reachable (R v : Term) :
    ∃ r₁ r₂ r₃, iter 16 (hostI ⬝ cv (Cost.w R) ⬝ cv v)
      = some (Cost.w R ⬝ cv v ⬝ r₁ ⬝ r₂ ⬝ r₃) := ⟨_, _, _, rfl⟩

/-- and the escape-shape obstruction still holds of that very state: the two statements are about
different positions, and `Ski/RouterEscape.lean` is not contradicted. -/
theorem still_no_escape_state (R v : Term) (h₁ o₁ : Nat) (args : List LTm) :
    ∃ s, iterL 16 (startR hostI R v) = some s ∧
      s ≠ appL (.ap (.ap (.lf .cS h₁) (.lf .cS o₁)) (labW R)) args := by
  obtain ⟨a, b, c, hs⟩ := copy_heads_state R v
  exact ⟨_, hs, RouterEscape.no_escape_state hostI R v 16 hs h₁ o₁ args⟩

/-! ## and the run reaches the reader

`notes/INTERFACES.md`'s router table gives `w R ⬝ cv v ↠ R ⬝ cv v` at 38 steps and attributes it to
the `Cost.escape_routes` chain, where it was not a theorem of its own.  It is one here, and it turns
the witness above into a route. -/

set_option maxRecDepth 100000 in
/-- **The table's 38**, promoted: the zero branch's own visitor material is a router, applied
directly to a visitor.  (`Cost.escape_routes`' 45 is 2 + 5 + 38 with the `nn` wrapper in front.) -/
theorem w_routes (R v : Term) : Go 38 (Cost.w R ⬝ cv v) (R ⬝ cv v) :=
  go_of ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩

set_option maxRecDepth 100000 in
/-- **The host reaches the reader**, for every `R` and `v`: 16 steps to the router shape, 38 more
through it, and the state is `R ⬝ cv v ⬝ ⋯` -- the reader, holding the loop's visitor.  Read it with
`no_hd_two` below: this run is a `step?` run and no `Hd` run, so it does not witness
`Cost.Route`. -/
theorem reaches_reader (R v : Term) :
    ∃ l, iter 54 (hostI ⬝ cv (Cost.w R) ⬝ cv v) = some (SteeredLoop.on (R ⬝ cv v) l) :=
  ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], rfl⟩

/-! ## Why this is no counterexample to `Cost.CostLaw`: `Hd` never leaves the `S` heads

`Cost.Route` and `LoopContract.Go` are both built on `ParityStack.Hd`, which carries
`hdS t = true` at every step.  `hostI`'s run has an `I` head at state 1, so it has no `Hd` run of
length `≥ 2` at all.  The second reason -- that `hostI` is not `PureS` -- needs no proof. -/

/-- A `Hd` run of length `≥ 2` checks the head of the SECOND state too. -/
theorem hdS_second {n : Nat} {a b t₁ : Term} (h : ParityStack.Hd (n + 2) a b)
    (h1 : step? a = some t₁) : ParityReader.hdS t₁ = true := by
  cases h with
  | step h1' _ h2 =>
    cases h2 with
    | step _ hd _ =>
      rw [h1] at h1'
      injection h1' with e
      exact e ▸ hd

/-- **The head of state 1 is an `I`.** -/
theorem head_not_S (R v : Term) :
    ∃ u, iter 1 (hostI ⬝ cv (Cost.w R) ⬝ cv v) = some u ∧ ParityReader.hdS u = false :=
  ⟨_, rfl, rfl⟩

/-- **so no `Hd` run of length `≥ 2` starts from it**, with ANY trailing arguments -- `rest` is
quantified exactly as `Cost.Route` quantifies it, since `hdS (on t rest) = hdS t`.  So the 54-step
route above is not an `Hd` run, and is invisible to `Go` and to `Cost.Route`.

`Route` asks only for SOME `n`, so this alone does not refute it; `n = 0` and `n = 1` go by shape in
`not_route_hostI` below. -/
theorem no_hd_two (R v : Term) (rest : List Term) (n : Nat) (b : Term) :
    ¬ ParityStack.Hd (n + 2) (SteeredLoop.on (hostI ⬝ cv (Cost.w R) ⬝ cv v) rest) b := by
  intro h
  have h2 := hdS_second h
    (GrowthWall.step_on (rfl : step? (hostI ⬝ cv (Cost.w R) ⬝ cv v) = some _) rest)
  rw [ForLoop.hdS_on] at h2
  exact Bool.noConfusion (h2.symm.trans (rfl : _ = false))

/-! ### and the two short cases, so `Route` is refuted outright

`Hd 0` and `Hd 1` constrain no head at all, so they need a shape argument rather than `hdS`.  With
`R := S`, `v := S`, `rest := []`: at `n = 0` the target would have to BE the start, and their first
spine items differ (`cv S` against `I`); at `n = 1` it would have to be the start's one-step reduct,
whose head is the `I` while the target's is an `S`.  (Found by the Wizard, 2026-12-23: the earlier
version of this file declined to claim `¬ Route hostI` and said so; the claim is cheap after all.) -/

theorem argsT_on : ∀ (r : List Term) (t : Term),
    SpineOrder.argsT (SteeredLoop.on t r) [] = SpineOrder.argsT t r := by
  intro r
  induction r with
  | nil => intro t; rfl
  | cons a r ih =>
    intro t
    have h : SteeredLoop.on t (a :: r) = SteeredLoop.on (t ⬝ a) r := rfl
    rw [h, ih (t ⬝ a)]
    rfl

theorem Hd_zero {a b : Term} (h : ParityStack.Hd 0 a b) : a = b := by cases h; rfl

theorem Hd_one {a b : Term} (h : ParityStack.Hd 1 a b) : step? a = some b := by
  cases h with
  | step h1 _ h0 => rw [Hd_zero h0] at h1; exact h1

set_option maxRecDepth 100000 in
/-- **`hostI` is not a `Cost.Route`r**, though it reaches `R ⬝ cv v` for every `R` and `v`
(`reaches_reader`).  So this file exhibits no counterexample to `Cost.CostLaw`, and the obstruction
line loses nothing to it -- what it loses is the reading of `Route` as "reaches the reader". -/
theorem not_route_hostI : ¬ Cost.Route hostI := by
  intro h
  obtain ⟨n, l, hn⟩ := h S S []
  match n, hn with
  | 0, hn =>
    have hz := congrArg (fun t => (SpineOrder.argsT t []).head?) (Hd_zero hn)
    simp only [argsT_on] at hz
    rw [show SpineOrder.argsT (hostI ⬝ cv (Cost.w S) ⬝ cv S) []
          = I :: (K ⬝ (K ⬝ (K ⬝ I))) :: cv (Cost.w S) :: cv S :: [] from rfl,
       show SpineOrder.argsT (S ⬝ cv S) l = cv S :: l from rfl] at hz
    simp [cv, T3] at hz
  | 1, hn =>
    have h1 := Hd_one hn
    rw [show step? (SteeredLoop.on (hostI ⬝ cv (Cost.w S) ⬝ cv S) [])
          = some (I ⬝ cv (Cost.w S) ⬝ (K ⬝ (K ⬝ (K ⬝ I)) ⬝ cv (Cost.w S)) ⬝ cv S) from rfl] at h1
    injection h1 with h1
    have hd := congrArg ParityReader.hdS h1
    rw [ForLoop.hdS_on] at hd
    simp [ParityReader.hdS] at hd
  | (n + 2), hn => exact no_hd_two S S [] n _ hn

/-! ## The two scratch router facts, promoted

Both are instances of one lemma: `zz R`'s second argument plays no part in the route.  `zz R ⬝ A`
hands a `cv`-visitor the pair whose second component is `R ⬝ cv v`, the visitor picks its second,
and the reader heads the spine eight steps in -- whatever `A` is. -/

/-- **The general form.**  `A` is arbitrary: the route does not touch it. -/
theorem zz_reader (R A v : Term) : Go 8 (Cost.zz R ⬝ A ⬝ cv v) (R ⬝ cv v) :=
  go_of ⟨[_, _, _, _], .of_runH rfl⟩

/-- **`P5x.h_reader` promoted** (`notes/checks/p4/zero/expose.lean`): `P5x.h R` is `Cost.hh R`. -/
theorem hh_reader (R v : Term) : Go 8 (Cost.hh R ⬝ cv v) (R ⬝ cv v) :=
  zz_reader R (qf ⬝ Cost.zz R) v

/-- the tag of `notes/checks/p4/zero/split.lean`'s `P5t`. -/
def tag (y H : Term) : Term := T3 ⬝ (S ⬝ y ⬝ H)

/-- and its new pair; `P5t.z` is `Cost.zz`. -/
def np (R y H : Term) : Term := Cost.zz R ⬝ tag y H

/-- **`P5t.np_second` promoted** (`notes/checks/p4/zero/split.lean`, and `compose.lean`, `tag.lean`,
`front2.lean`): the new pair hands every `cv`-visitor to the reader in 8 steps. -/
theorem np_second (R y H v : Term) : Go 8 (np R y H ⬝ cv v) (R ⬝ cv v) :=
  zz_reader R (tag y H) v

end RouterHead
