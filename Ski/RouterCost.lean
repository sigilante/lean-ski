import Ski.SpineOrder
import Ski.LoopContract

/-!
# The cost law: why the visitor's pick never takes the router (library form)

Notes: `notes/UNIV-STEP2-LOG.md` entries 86-90; the goal of 2026-12-22.  This is the negative half of
`notes/LAWS.md` L-Lean.RouterEnum.1 -- the part the bounded sweeps stand in for.

**The mechanism, measured first** (`trace/t28.py`, `t29.py`, `t30.py`, `t31.py`).  A `cv`-term picks exactly its
SECOND item.  So the route exists iff the loop's visitor `cv v` ever heads with the APPLIED router
`w R ⬝ cv v ⬝ …` as its second item.  Over 2,056 closed pure-S α to 9 leaves:

* the applied router is at distance 1 from a visitor-head in 153 states, and at 3, 4, 5, 6, 7, 8, 10, 11, 18, …
  in others -- **never at distance 2**;
* distance 2 can arise only from a state whose items are `[S, w R, cv v, …]`, i.e. from the term
  `nn (w R) ⬝ cv v ⬝ rest`, since `[cv v, (w R ⬝ cv v)]` adjacent can only be created by one step: the pair
  `[a₃, (a₂ ⬝ a₃)]` with `a₃ = cv v` and `a₂` the BARE `w R`, and the item in front must then contribute no
  spine arguments of its own, i.e. be the bare `S`;
* in all 153 states where the bare `w R` does have the visitor next, the item in front is `S ⬝ (S ⬝ S)` --
  never the bare `S`.  And that is forced: `w R` enters the item list only by unfolding `T3 ⬝ (w R)`, whose
  own spine arguments are exactly `[S ⬝ (S ⬝ S), w R]`, deposited adjacently.

**Proved here.**
* `escape_routes`: `nn (w R) ⬝ cv v ⬝ rest` comes to `R ⬝ cv v` in 45 steps, for every `R`, `v`, `rest`.  So the
  escape term really is a router.  That is the SUFFICIENT direction ONLY, and calling it an equivalence
  (as this docstring did until 2026-12-23) was wrong: nothing here says a router must pass through that shape.
  `RouterEscape.nec_outside_false` since refutes the per-pair converse outright, by the same diagonal that
  refuted the first `CostLaw` below; the converse that matters -- that some well-chosen pair's run visits an
  escape state -- is open, and is the bottleneck of this whole line.
* `t3_deposits`: the spine arguments of `T3 ⬝ z` are `[S ⬝ (S ⬝ S), z]`.  This is the structural fact that puts
  `S ⬝ (S ⬝ S)` in front of a freshly deposited `w R`, and it is pure syntax -- nothing α does can change it.
* `cv_spine`: the spine arguments of `cv z` are `[T3 ⬝ z]`, so the only way into `T3 ⬝ z` is through `cv z`'s
  own unfolding.

**What is NOT proved**, and it is the whole of the law: that no run of `α ⬝ cv (w R) ⬝ cv v` reaches
`nn (w R) ⬝ cv v ⬝ rest`.  `Route` below states it.  The case analysis the proof needs is named in
`notes/UNIV-STEP2-LOG.md` entry 90; the sweeps cover α to 9-12 leaves.
-/


namespace Cost
open Term HnfS SpineOrder
open Launch (T3)
open LastingPair (cv)
open SameCopy (nn)
open LoopContract (Go go_of)
open RaceRound (U)
open ReusedLoop (qf)

/-! The visitor the zero branch's program writes, copied from `split.lean`'s `P5t` (those are scratch files,
not importable). -/
def k0 : Term := U T3 (S ⬝ OpenLetter.g ⬝ S)
def zz (R : Term) : Term := S ⬝ (S ⬝ S ⬝ R)
def hh (R : Term) : Term := zz R ⬝ (qf ⬝ zz R)
def w (R : Term) : Term := S ⬝ (S ⬝ k0) ⬝ (S ⬝ S ⬝ hh R)

set_option maxRecDepth 20000 in
/-- **The escape term is a router.**  If a run ever reaches `nn (w R) ⬝ cv v ⬝ rest`, the visitor heads with the
applied router as its second item, picks it, and the reader is reached. -/
theorem escape_routes (R v rest : Term) : Go 45 (nn (w R) ⬝ cv v ⬝ rest) (R ⬝ cv v) :=
  go_of ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩

/-- `T3 ⬝ z` deposits `S ⬝ (S ⬝ S)` immediately in front of `z`: pure syntax, and the reason the bare `w R`
never has the bare `S` in front of it. -/
theorem t3_deposits (z : Term) : argsT (T3 ⬝ z) [] = [S ⬝ (S ⬝ S), z] := rfl

/-- and the only way into `T3 ⬝ z` is `cv z`'s own unfolding. -/
theorem cv_spine (z : Term) : argsT (cv z) [] = [T3 ⬝ z] := rfl

set_option maxRecDepth 8000 in
/-- **The constructive seed** (log entry 67): the continuation the crux needs EXISTS when it need not carry the
visitor's own material -- `S (S S)` hands the visitor the pair `(P, Q)` with `Q` second, and a `cv`-term picks its
second.  Parametric in `v`, `P`, `Q`.  What the bound of `L-Lean.RouterEnum.1` measures is therefore the cost of
`α` having to pay for `X`, not the absence of the shape. -/
theorem seed_picks (v P Q : Term) : Go 8 (S ⬝ (S ⬝ S) ⬝ cv v ⬝ P ⬝ Q) Q :=
  go_of ⟨[_, _, _, _], .of_runH rfl⟩

/-- The predicate the sweeps stand in for: `α` routes the loop's visitor back to the reader, FOR EVERY reader
and visitor.  The quantifiers sit inside deliberately: with `R` and `v` outside, the diagonal `R := α`,
`v := w α` satisfies the body in zero steps (the start already has the target shape), which made the first
version of `CostLaw` below FALSE -- refuted in Lean by the 2026-12-22 review.  The sweeps hold `R` and `v`
inert and generic, so the universal inside is also the faithful reading. -/
def Route (α : Term) : Prop := ∀ R v : Term, ∀ rest : List Term, ∃ n l,
  ParityStack.Hd n (SteeredLoop.on (α ⬝ cv (w R) ⬝ cv v) rest) (SteeredLoop.on (R ⬝ cv v) l)

/-- The cost law, as a statement: no closed pure-S `α` routes.  NOT PROVED -- this is the open half, and what
`L-Lean.RouterEnum.1` records as a bounded search (α to 9-12 leaves, no hit).  `¬ Route α` reads "α fails for
SOME reader and visitor", which is what the bounded sweeps measured.

**A FLAW IN THIS DEFINITION, found 2026-12-23 and NOT fixed here, because changing a definition other sessions
build on is the user's call.** `Route` demands routing for EVERY `R`, `v`, `rest`, and `Hd` demands `hdS` on the
source of every step. So `¬ Route α` can be witnessed by an ADVERSARIAL pair rather than by any obstruction: pick
a `v` whose material reaches the head with arguments -- `v := I` is the obvious try, since `T3 ⬝ v` hands `v` on
-- and the run stalls on a non-`S` head for reasons that have nothing to do with routing.
`RouterHead.not_route_hostI` demonstrates the mechanism in the one case now proved: `hostI` reaches `R ⬝ cv v`
for every `R` and `v` and is STILL `¬ Route`, purely because its state 1 is `I`-headed. A host can route in the
intended sense and fail this predicate.
Consequence: `CostLaw` as written may be TRUE BUT HOLLOW -- satisfiable by a genuine router -- in which case
proving it settles nothing. The faithful object is what the sweeps measure: `R` and `v` held as FRESH OPAQUE
ATOMS, for which the run stays `S`-headed until it reaches the reader. Either restate `Route` that way, or keep
this one and stop calling it the cost law. -/
def CostLaw : Prop := ∀ α : Term, PureS α → ¬ Route α


/-! ### The faithful restatement (2026-12-23)

`Route` above is KEPT, and unchanged, because several sessions build on it; `costLaw_of_costLawF` below shows
that nothing is lost by proving the new law instead, because the new law is STRONGER.  One change per flaw
recorded above.

* **`Hd` becomes `iter`.**  `Hd` demands `hdS` on the source of EVERY step, so a host that routes in the intended
  sense can fail `Route` purely by passing through a non-`S` head -- `RouterHead.not_route_hostI` is exactly that,
  and `RouterFirstArg.routeF_hostI` shows the same host DOES satisfy the predicate below.  Plain `iter` asks only
  that the run reach the reader.
* **`R` and `v` must be FRESH.**  In a type with no atoms, "fresh opaque atom" means the host does not contain the
  material: that is `Fresh`.  It is what kills the diagonal that has now refuted three statements on this line --
  the first `CostLaw`, `RouterEscape.nec_outside_false`, and `RouterFirstArg.not_firstArgT_diag` -- every one of
  which takes `R` or `v` to be built from `α` itself and then routes in zero steps with nothing run. -/

/-- `R` and `v` are not built from the host: the Lean reading of the sweeps' fresh opaque atoms. -/
def Fresh (α R v : Term) : Prop := ¬ HnfB0.Sub (w R) α ∧ ¬ HnfB0.Sub (cv v) α

/-- **The faithful route predicate**: for every FRESH reader and visitor, the run of the deposit state reaches
a state headed by the reader applied to the visitor.  Plain head reduction, no `hdS` side condition. -/
def RouteF (α : Term) : Prop := ∀ R v : Term, Fresh α R v →
  ∃ n l, iter n (α ⬝ cv (w R) ⬝ cv v) = some (SteeredLoop.on (R ⬝ cv v) l)

/-- **The faithful cost law.**  Still NOT PROVED; this is the open half, restated. -/
def CostLawF : Prop := ∀ α : Term, PureS α → ¬ RouteF α

/-- Routing in the old sense implies routing in the new: drop `rest`, forget the `hdS` conditions, and weaken
to fresh pairs only. -/
theorem routeF_of_route {α : Term} (h : Route α) : RouteF α := by
  intro R v _
  obtain ⟨n, l, hn⟩ := h R v []
  exact ⟨n, l, (ParityStack.Hd.iter hn).1⟩

/-- **So the restatement loses nothing**: the new law implies the old one.  Anything built on `CostLaw` still
follows from a proof of `CostLawF`, which is why `Route` need not be touched. -/
theorem costLaw_of_costLawF (h : CostLawF) : CostLaw :=
  fun α hα hr => h α hα (routeF_of_route hr)

/-- and the diagonal is excluded by construction: `α := w S` with `R := S` is not a fresh pair. -/
theorem diag_not_fresh : ¬ Fresh (w S) S (w S) :=
  fun h => h.1 (.refl _)
end Cost

namespace Necessity
open SpineOrder

/-- The usable form: in a pairwise-ordered list, an entry of origin `0` cannot come after one of origin
`≥ 1`.  This is the ordering law's entire contribution to the necessity argument. -/
theorem le_after {a b : Nat} {l₁ l₂ : List Nat} (h : Pw (l₁ ++ a :: l₂)) (hb : b ∈ l₂) : a ≤ b := by
  have key : ∀ {l : List Nat}, Pw l → ∀ {x : Nat} {r : List Nat}, l = x :: r → ∀ y ∈ r, x ≤ y := by
    intro l hl x r hlr y hy
    cases hl with
    | nil => cases hlr
    | cons hall _ => cases hlr; exact hall y hy
  have : ∀ {l₁ : List Nat}, Pw (l₁ ++ a :: l₂) → Pw (a :: l₂) := by
    intro l₁
    induction l₁ with
    | nil => exact id
    | cons c t ih =>
      intro hp
      cases hp with
      | cons _ hrest => exact ih hrest
  exact key (this h) rfl b hb

/-- The ordering law for a TWO-ARGUMENT head run.  The router setting is the intended reading -- `X := cv (w R)`,
`V := cv v`, so that origins are `α = 0`, the written visitor `1`, the loop's visitor `2` -- but this statement
does not impose it: `X` and `V` are arbitrary terms (2026-12-22 review, finding F3). -/
theorem router_origins (α X V : Term) (k : Nat) {s : LTm}
    (h : stateL α [X, V] k = some s) : NonDec (origins s) ∧ Pw (origins s) :=
  let ⟨_, h2, h3⟩ := ordering_law_state α [X, V] k h
  ⟨h2, h3⟩

/-- The threshold form, for readers of the log: an entry of origin `0` cannot come after one of origin `≥ 1`.
(Entry 93 of the log cites the `≥ 2` form; `le_after` gives `a ≤ b`, which yields both.) -/
theorem zero_not_after {a b : Nat} {l₁ l₂ : List Nat} (h : Pw (l₁ ++ a :: l₂)) (hb : b ∈ l₂)
    (ha : 1 ≤ a) : 1 ≤ b := Nat.le_trans ha (le_after h hb)

/-- **What it forbids**: an item whose rightmost leaf descends from `α` (origin `0`) can never sit behind one
whose rightmost leaf descends from an argument (origin `≥ 1`).  Stated for the router setting. -/
theorem alpha_item_first (α X V : Term) (k : Nat) {s : LTm} (h : stateL α [X, V] k = some s)
    {a b : Nat} {l₁ l₂ : List Nat} (hsplit : origins s = l₁ ++ a :: l₂) (ha : 1 ≤ a) (hb : b ∈ l₂) :
    1 ≤ b :=
  zero_not_after (hsplit ▸ (router_origins α X V k h).2) hb ha

end Necessity
