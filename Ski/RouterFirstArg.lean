import Ski.RouterHead

/-!
# The router's FIRST ARGUMENT: the occurrence form is false, and the head form reduces to item 0

Notes: `notes/UNIV-STEP2-LOG.md` entries 115-119; `notes/LAWS.md` L-Lean.RouterEnum.1;
`notes/INTERFACES.md`'s router table; the measurements `notes/checks/p4/zero/trace/t45.py`-`t50.py`.

The question this file was written for: in the run of `α ⬝ cv (w R) ⬝ cv v`, when a copy of the
router `w R` heads the state, can the loop's visitor `cv v` be its first argument?  Equivalently, is
any state `w R ⬝ cv v ⬝ args`?  That shape routes to the reader in 38 steps
(`RouterHead.w_routes`), so it is the obstruction itself and not a proxy for it.

**It is NOT settled here, in either direction, and the statement is named below rather than proved
(`FirstArg`, `FirstArgT`).**  What is settled is sharper than it sounds, and it closes off one
method while opening another:

1. **The OCCURRENCE form is FALSE for a closed pure-S host.**  For `host0 = T3 ⬝ S`, which is
   `S ⬝ (S ⬝ (S ⬝ S)) ⬝ S` and so pure `S` (`host0_pure`), and for EVERY `R` and `v`, the state at
   step 6 of the repo's own run IS

       S ⬝ (S ⬝ S) ⬝ cv v ⬝ (w R ⬝ cv v) ⬝ Z ⬝ G

   (`deposit_on_visitor`), and at the labelled level the third item is the node
   `.ap (labW R) (lift 2 (cv v))` -- the CARRIED COPY of the router applied to the loop's visitor
   (`copy_on_visitor`).  So the deposit really is applied to the loop's visitor by a pure-S host:
   no hereditary invariant of `Ski/RouterEscape.lean`'s kind can prove the lemma, because the node
   it would have to forbid is reachable (`occurrence_form_false`).  `RouterHead.W_router_shape`
   already showed `W` permits that node; this shows a pure-S run BUILDS it.

2. **The mechanism is the pair's order, not the node's absence** (`deposit_hands_pair`,
   `pair_picks_second`).  `T3 ⬝ (w R) ⬝ x` steps to `S ⬝ (S ⬝ S) ⬝ x ⬝ (w R ⬝ x)` -- pure syntax,
   for every `R` and `x`.  With `x = cv v` that is `Cost.seed_picks`' start term with
   `P = w R ⬝ cv v` and `Q` the next argument, and a `cv`-term picks the SECOND component of the
   pair: the state reaches `Q` in 8 steps (`bypassed`).  So the router applied to the visitor is
   handed over as the FIRST half of the pair and passed by.  This is the exact dual of the
   constructive seed of log entry 67: the seed works because `S ⬝ (S ⬝ S)` puts the target SECOND,
   and `T3`'s deposit necessarily puts the router FIRST.

3. **The head form reduces to one position: item 0.**  `step_leading` and `spine_transition` state
   the step rule on the spine -- the three leading items `b0, b1, b2` are replaced by `b0`'s own
   items, then `b2`, then `b1 ⬝ b2`, the rest untouched -- and `on_hdLeaf_argsT` with `step_decomp`
   show that EVERY state the repo's `step?` produces from an `S`-headed state with three or more
   items has that shape, so the analysis is about the run and not about a displayed term.
   `head_prefix_source` and `head_prefix_step` then give the complete case analysis: a state's head
   acquires a prefix `P` only from item 0 of the state before it, or as item 0 applied to item 2, or
   with the whole new head a prefix of `P`.  For `P = w R ⬝ cv v` the third case is impossible by
   syntax (`wcv_not_long_prefix`), so `wcv_head_step` leaves exactly two: **`w R ⬝ cv v` is already
   a head prefix of item 0**, or item 0 is `w R` and item 2 is `cv v`.  The second is impossible for
   the CARRIED COPY (`copy_not_under_bare_S`, from `Ski/RouterEscape.lean`'s parent law), but see
   the limits: that exclusion is a statement about the labelled copy and the disjunct is a `Term`
   equation, and THE JOIN BETWEEN THEM IS NOT FORMALISED HERE.
   So the whole of the lemma is the inductive clause "item 0 never has the prefix `w R ⬝ cv v`", and
   that is where the induction fails to close: for `host0` and every `R` and `v`, item 0 DOES
   acquire the weaker prefix `w R`, so that at step 25 the copy HEADS the state
   (`copy_heads_host0`) -- with the visitor NOT its first argument (`visitor_not_first_host0`).
   That is the measured phenomenon ("heading is common and harmless") as a theorem over a closed
   pure-S host, generic in `R` and `v`.  `copy_heads_host0` is a statement about the STATE at step
   25; that the state's head prefix comes from item 0 at step 24 is `head_prefix_step`'s content and
   is not separately asserted for that step.

## What is NOT proved, and one correction to the measurements

* **`FirstArg` / `FirstArgT` are not proved and not refuted.**  No claim here says a pure-S host
  cannot reach `w R ⬝ cv v ⬝ args`.  Nothing here touches `Cost.Route` or `Cost.CostLaw`, which are
  untouched and still carry the formulation flaw `Ski/RouterCost.lean` records.
* **The zeros of `t47.py`, `t48.py` and `t50.py` are measured largely on runs that STALLED.**  Those
  sweeps instantiate the loop's visitor as the opaque atom `v'`, and the tracer halts at an atom
  head.  Over the 197 closed pure-S `α` to 7 leaves, 126 of the runs (64%) die with head `v'`, at a
  median of 40 steps and none past 161, far short of the 1 500 fuel the scripts report; only 64 of
  the 197 reach that fuel.  So the counters are weaker evidence than the fuel figure suggests.  A
  rerun with a CONCRETE pure-S `v` (`α` to 7 leaves, `v` ranging over six small pure-S terms, fuel
  400) still reports zero states whose head is `w R` with `cv v` first -- so the zero survives the
  correction, on that smaller rig.  Both are samples and neither is a theorem; the scripts and their
  `.out` are in the scratchpad and are not landed in `notes/`.
* `host0` is pure `S` and closed, but the claims about it are claims about ONE host.  Nothing here
  quantifies over the class, in either direction.
* The copy reading of `labW R` carries the same ancestor caveat as `Ski/RouterEscape.lean` and
  `Ski/RouterHead.lean`: label `3` occurs once in `startR`, `stepL` consults no label and invents
  none, and a formal ancestor statement still has no counterpart.  By step 25 the state carries
  several occurrences of `labW R`, so "the copy" is singular only in that sense.
* `R` and `v` are arbitrary `Term`s throughout; no inertness, purity or distinctness is assumed of
  them, and none is used.

No `sorry`, no `native_decide`, no `Classical`; every theorem is in the audit gate
(`Ski/Audit.lean`, allow-list `{propext, Quot.sound}`).
-/

open Term

namespace RouterFirstArg

open SpineOrder (LTm iterL lift argsL argsT)
open RouterEscape (W Q1 labW startR appL Sub Sub_appL)
open RouterHead (argsT_on)
open LastingPair (cv)
open Launch (T3)
open LoopContract (Go)
open SteeredLoop (on)
open HnfS (PureS)

/-! ## The two statements, named

Neither is proved below.  They are given so that what follows can be read against them. -/

/-- **The lemma, labelled form**: no state of the run is the CARRIED COPY of the router applied to
the loop's visitor and further arguments. -/
def FirstArg (α : Term) : Prop :=
  ∀ (R v : Term) (k : Nat) (s : LTm) (args : List LTm),
    iterL k (startR α R v) = some s → s ≠ appL (.ap (labW R) (lift 2 (cv v))) args

/-- **the same over `Term` and the repo's own `iter`**, which is the form
`RouterHead.router_shape_reachable` refutes for the non-pure `hostI`. -/
def FirstArgT (α : Term) : Prop :=
  ∀ (R v : Term) (k : Nat) (u : Term) (l : List Term),
    iter k (α ⬝ cv (Cost.w R) ⬝ cv v) = some u → u ≠ on (Cost.w R ⬝ cv v) l

/-! ## 1. The occurrence form is FALSE for a closed pure-S host

`host0 = T3 ⬝ S` hands the written visitor two arguments with the loop's visitor SECOND, which is
what `hostI` needed an `I` for; pure-S material does it in four steps.  Then the shell fires, the
deposit receives `cv v`, and the copy is applied to it. -/

/-- The host: the launcher's own `T3`, applied to `S`. -/
def host0 : Term := T3 ⬝ S

/-- It is pure `S` -- `S ⬝ (S ⬝ (S ⬝ S)) ⬝ S`, five leaves, no `K` and no `I`. -/
theorem host0_pure : PureS host0 :=
  .app (.app .S (.app .S (.app .S .S))) .S

set_option maxRecDepth 100000 in
/-- **THE DEPOSIT IS APPLIED TO THE LOOP'S VISITOR.**  At step 6 of the run of
`host0 ⬝ cv (w R) ⬝ cv v`, for every `R` and `v`, the state is
`S ⬝ (S ⬝ S) ⬝ cv v ⬝ (w R ⬝ cv v) ⬝ Z ⬝ G`: the router applied to the visitor is the third spine
item. -/
theorem deposit_on_visitor (R v : Term) : ∃ Z G, iter 6 (host0 ⬝ cv (Cost.w R) ⬝ cv v)
    = some (S ⬝ (S ⬝ S) ⬝ cv v ⬝ (Cost.w R ⬝ cv v) ⬝ Z ⬝ G) := ⟨_, _, rfl⟩

set_option maxRecDepth 100000 in
/-- the same read off the spine: the leading items are `S ⬝ S`, the loop's visitor, and the router
applied to it. -/
theorem deposit_on_visitor_items (R v : Term) : ∃ s, iter 6 (host0 ⬝ cv (Cost.w R) ⬝ cv v) = some s ∧
    (argsT s []).take 3 = [S ⬝ S, cv v, Cost.w R ⬝ cv v] := ⟨_, rfl, rfl⟩

set_option maxRecDepth 100000 in
/-- **and the `w R` is the CARRIED COPY.**  At the same step of the labelled run the state is
`Q1 ⬝ (cv v) ⬝ (labW R ⬝ cv v) ⬝ a ⬝ b` -- the copy the written visitor carries, applied to the
loop's visitor, with `Q1 = S ⬝ (S ⬝ S)` in front of the pair exactly as `Cost.t3_deposits`
predicts. -/
theorem copy_on_visitor (R v : Term) : ∃ a b, iterL 6 (startR host0 R v)
    = some (appL Q1 [lift 2 (cv v), .ap (labW R) (lift 2 (cv v)), a, b]) := ⟨_, _, rfl⟩

/-- as an occurrence statement, to be read against `RouterEscape.no_leaf_before_router` and
`RouterHead.W_router_shape`. -/
theorem copy_on_visitor_sub (R v : Term) : ∃ s, iterL 6 (startR host0 R v) = some s ∧
    Sub (.ap (labW R) (lift 2 (cv v))) s := by
  obtain ⟨a, b, h⟩ := copy_on_visitor R v
  exact ⟨_, h, Sub_appL [a, b] _ (.right (.refl _))⟩

/-- **The occurrence form of the lemma is refuted**, and not only for a non-pure host: there is no
theorem saying that no state of a CLOSED PURE-S host's run contains the copy applied to the loop's
visitor. -/
theorem occurrence_form_false :
    ¬ ∀ (α R v : Term) (k : Nat) (s : LTm), PureS α →
        iterL k (startR α R v) = some s → ¬ Sub (.ap (labW R) (lift 2 (cv v))) s := by
  intro h
  obtain ⟨s, hs, hsub⟩ := copy_on_visitor_sub S S
  exact h host0 S S 6 s host0_pure hs hsub

/-- and the escape-shape obstruction still holds of that very state: as in
`RouterHead.still_no_escape_state`, the two statements are about different positions. -/
theorem still_no_escape_state (R v : Term) (h₁ o₁ : Nat) (args : List LTm) :
    ∃ s, iterL 6 (startR host0 R v) = some s ∧
      s ≠ appL (.ap (.ap (.lf .cS h₁) (.lf .cS o₁)) (labW R)) args := by
  obtain ⟨a, b, h⟩ := copy_on_visitor R v
  exact ⟨_, h, RouterEscape.no_escape_state host0 R v 6 h h₁ o₁ args⟩

/-! ## 2. The mechanism: the deposit hands the router over as the FIRST half of the pair

Nothing above depends on `host0`; what `host0` supplies is only that a pure-S host can put the
loop's visitor where the deposit will receive it.  The two steps that follow are pure syntax. -/

/-- **The deposit's own step.**  `T3 ⬝ (w R) ⬝ x` becomes `S ⬝ (S ⬝ S) ⬝ x ⬝ (w R ⬝ x)`: the router
applied to `x` is deposited BEHIND `x`, with `S ⬝ (S ⬝ S)` in front.  For every `R`, `x` and
trailing `l`. -/
theorem deposit_hands_pair (R x : Term) (l : List Term) :
    step? (on (T3 ⬝ Cost.w R ⬝ x) l) = some (on (S ⬝ (S ⬝ S) ⬝ x ⬝ (Cost.w R ⬝ x)) l) :=
  GrowthWall.step_on (rfl : step? (T3 ⬝ Cost.w R ⬝ x) = some (S ⬝ (S ⬝ S) ⬝ x ⬝ (Cost.w R ⬝ x))) l

set_option maxRecDepth 20000 in
/-- **and the visitor picks the SECOND component.**  `Cost.seed_picks` at `P = w R ⬝ cv v`: the pair
`(w R ⬝ cv v, Q)` is offered to `cv v`, which takes `Q`. -/
theorem pair_picks_second (R v Q : Term) :
    Go 8 (S ⬝ (S ⬝ S) ⬝ cv v ⬝ (Cost.w R ⬝ cv v) ⬝ Q) Q :=
  Cost.seed_picks v (Cost.w R ⬝ cv v) Q

set_option maxRecDepth 20000 in
/-- **the two together**: when the deposit is applied to the loop's visitor, the next state offers
the pair `(w R ⬝ cv v, Q)` and the run comes to `Q` -- the router applied to the visitor is created
and passed by, not prevented. -/
theorem bypassed (R v Q : Term) :
    step? (T3 ⬝ Cost.w R ⬝ cv v ⬝ Q) = some (S ⬝ (S ⬝ S) ⬝ cv v ⬝ (Cost.w R ⬝ cv v) ⬝ Q) ∧
      Go 8 (S ⬝ (S ⬝ S) ⬝ cv v ⬝ (Cost.w R ⬝ cv v) ⬝ Q) Q :=
  ⟨deposit_hands_pair R (cv v) [Q], pair_picks_second R v Q⟩

/-! ## 3. Head prefixes, and the reduction of the head form to item 0

`on` is the repo's "applied to a list"; `HdPre P t` says `t` is `P` with further arguments, which is
the reading `Cost.escape_routes` and `RouterHead.router_shape_reachable` both use of a state's
head. -/

/-- `P` is a head prefix of `t`: `t` is `P` applied to arguments. -/
def HdPre (P t : Term) : Prop := ∃ l : List Term, t = on P l

theorem hdPre_refl (P : Term) : HdPre P P := ⟨[], rfl⟩

theorem hdPre_snoc {P t a : Term} (h : HdPre P t) : HdPre P (t ⬝ a) := by
  obtain ⟨l, rfl⟩ := h; exact ⟨l ++ [a], by simp [on, List.foldl_append]⟩

theorem hdPre_of_app : ∀ (l : List Term) (P t a : Term), on P l = t ⬝ a →
    HdPre P t ∨ P = t ⬝ a := by
  intro l
  induction l with
  | nil => intro P t a h; exact .inr h
  | cons c r ih =>
    intro P t a h
    rcases ih (P ⬝ c) t a h with ⟨m, hm⟩ | he
    · exact .inl ⟨c :: m, by simpa [on] using hm⟩
    · injection he with h1 _
      exact .inl ⟨[], h1.symm⟩

/-- A head prefix of `t ⬝ a` is `t ⬝ a` itself or a head prefix of `t`. -/
theorem hdPre_app {P t a : Term} (h : HdPre P (t ⬝ a)) : HdPre P t ∨ P = t ⬝ a := by
  obtain ⟨l, hl⟩ := h; exact hdPre_of_app l P t a hl.symm

theorem hdPre_cons {X P c : Term} (h : HdPre (X ⬝ c) P) : HdPre X P := by
  obtain ⟨m, hm⟩ := h; exact ⟨c :: m, by simpa [on] using hm⟩

theorem on_eq_S : ∀ (l : List Term) (X : Term), on X l = S → X = S := by
  intro l
  induction l with
  | nil => intro X h; exact h
  | cons c r ih =>
    intro X h
    exact Term.noConfusion (ih (X ⬝ c) (by simpa [on] using h))

/-- Only a leaf is a head prefix of a leaf. -/
theorem hdPre_S {X : Term} (h : HdPre X S) : X = S := by
  obtain ⟨l, hl⟩ := h; exact on_eq_S l X hl.symm

/-- **A head prefix of `on X l` is either a head prefix of `X` or has `X` as a head prefix.** -/
theorem hdPre_on : ∀ (l : List Term) (X P : Term), HdPre P (on X l) →
    HdPre P X ∨ HdPre X P := by
  intro l
  induction l with
  | nil => intro X P h; exact .inl h
  | cons c r ih =>
    intro X P h
    rcases ih (X ⬝ c) P (by simpa [on] using h) with h1 | h2
    · rcases hdPre_app h1 with h3 | h4
      · exact .inl h3
      · exact .inr ⟨[c], by simpa [on] using h4⟩
    · exact .inr (hdPre_cons h2)

/-! ### The step rule, read on the spine -/

theorem argsT_snoc (t a : Term) (l : List Term) : argsT (t ⬝ a) l = argsT t [] ++ a :: l := by
  rw [show argsT (t ⬝ a) l = argsT t (a :: l) from rfl, SpineOrder.argsT_spine,
      SpineOrder.argsT_spine t []]
  simp

/-- **The step rule, as a step**: the three leading items of an `S`-headed state are replaced by
`b0 ⬝ b2` and `b1 ⬝ b2`, whatever trails. -/
theorem step_leading (b0 b1 b2 : Term) (l : List Term) :
    step? (on (S ⬝ b0 ⬝ b1 ⬝ b2) l) = some (on (b0 ⬝ b2 ⬝ (b1 ⬝ b2)) l) :=
  GrowthWall.step_on (rfl : step? (S ⬝ b0 ⬝ b1 ⬝ b2) = some (b0 ⬝ b2 ⬝ (b1 ⬝ b2))) l

/-- **The spine transition law**: after the step the items are `b0`'s own items, then `b2`, then
`b1 ⬝ b2`, then the untouched rest.  This is what makes item 0 the only source of a new head
prefix. -/
theorem spine_transition (b0 b1 b2 : Term) (l : List Term) :
    argsT (on (b0 ⬝ b2 ⬝ (b1 ⬝ b2)) l) [] = argsT b0 [] ++ b2 :: (b1 ⬝ b2) :: l := by
  rw [argsT_on, argsT_snoc, argsT_snoc]; simp

/-- **THE REDUCTION.**  If the state after an `S` step has `P` as a head prefix, then `P` is a head
prefix of item 0, or `P = b0 ⬝ b2` (item 0 applied to item 2), or `b0 ⬝ b2 ⬝ (b1 ⬝ b2)` is itself a
head prefix of `P`.  The first disjunct is the inductive clause; the other two are boundaries. -/
theorem head_prefix_source {P b0 b1 b2 : Term} {l : List Term}
    (h : HdPre P (on (b0 ⬝ b2 ⬝ (b1 ⬝ b2)) l)) :
    HdPre P b0 ∨ P = b0 ⬝ b2 ∨ HdPre (b0 ⬝ b2 ⬝ (b1 ⬝ b2)) P := by
  rcases hdPre_on l _ P h with h1 | h2
  · rcases hdPre_app h1 with h3 | h4
    · rcases hdPre_app h3 with h5 | h6
      · exact .inl h5
      · exact .inr (.inl h6)
    · exact .inr (.inr (h4 ▸ hdPre_refl _))
  · exact .inr (.inr h2)

/-! ### and the shape really is the run's

`head_prefix_source` analyses one displayed shape; `hdLeaf` and `step_decomp` show that every state
the repo's own `step?` produces from an `S`-headed state with three or more items HAS that shape, so
the analysis applies to the run (`head_prefix_step`). -/

/-- The head leaf of a spine. -/
def hdLeaf : Term → Term
  | .app f _ => hdLeaf f
  | t => t

/-- **Every term is its head leaf applied to its spine items.** -/
theorem on_hdLeaf_argsT : ∀ t : Term, t = on (hdLeaf t) (argsT t []) := by
  intro t
  induction t with
  | S => rfl
  | K => rfl
  | I => rfl
  | app f x ih =>
    show f ⬝ x = on (hdLeaf f) (argsT (f ⬝ x) [])
    rw [argsT_snoc]
    rw [show (argsT f [] ++ [x] : List Term) = argsT f [] ++ [x] from rfl]
    rw [on, List.foldl_append, ← on, ← on, ← ih]
    rfl

/-- **The run's states have the analysed shape.**  If an `S`-headed state with at least three spine
items steps, the next state is `b0 ⬝ b2 ⬝ (b1 ⬝ b2)` applied to the untouched rest, where
`b0, b1, b2` are the state's three leading items. -/
theorem step_decomp {t u b0 b1 b2 : Term} {l : List Term}
    (hhd : hdLeaf t = S) (hit : argsT t [] = b0 :: b1 :: b2 :: l) (h : step? t = some u) :
    u = on (b0 ⬝ b2 ⬝ (b1 ⬝ b2)) l := by
  have ht : t = on (S ⬝ b0 ⬝ b1 ⬝ b2) l := by
    have h0 := on_hdLeaf_argsT t
    rw [hhd, hit] at h0
    exact h0
  rw [ht, step_leading] at h
  exact (Option.some.inj h).symm

/-- **THE REDUCTION, on the run.**  If the state after a step has `P` as a head prefix then, at the
state before it, `P` is a head prefix of item 0, or `P` is item 0 applied to item 2, or the whole
new head `b0 ⬝ b2 ⬝ (b1 ⬝ b2)` is itself a head prefix of `P`. -/
theorem head_prefix_step {P t u b0 b1 b2 : Term} {l : List Term}
    (hhd : hdLeaf t = S) (hit : argsT t [] = b0 :: b1 :: b2 :: l) (h : step? t = some u)
    (hP : HdPre P u) :
    HdPre P b0 ∨ P = b0 ⬝ b2 ∨ HdPre (b0 ⬝ b2 ⬝ (b1 ⬝ b2)) P :=
  head_prefix_source (step_decomp hhd hit h ▸ hP)

/-! ### Both boundaries are closed for `P = w R ⬝ cv v` -/

/-- **The third disjunct is impossible.**  `b0 ⬝ b2 ⬝ (b1 ⬝ b2)` is never a head prefix of
`w R ⬝ cv v`: the four head prefixes of that term are itself, `w R`, `S ⬝ (S ⬝ k0)` and `S`, and
none of them splits that way.  Pure syntax, for every `R` and `v`. -/
theorem wcv_not_long_prefix (R v b0 b1 b2 : Term) :
    ¬ HdPre (b0 ⬝ b2 ⬝ (b1 ⬝ b2)) (Cost.w R ⬝ cv v) := by
  intro h
  rcases hdPre_app h with h1 | h1
  · simp only [Cost.w] at h1
    rcases hdPre_app h1 with h2 | h2
    · rcases hdPre_app h2 with h3 | h3
      · exact Term.noConfusion (hdPre_S h3)
      · injection h3 with hl _
        exact Term.noConfusion hl
    · -- `b0 ⬝ b2 ⬝ (b1 ⬝ b2) = w R`: forces `b2 = S ⬝ k0` and `b2 = hh R` at once
      injection h2 with hl hr
      injection hl with _ e2
      injection hr with _ e2'
      rw [e2] at e2'
      simp only [Cost.hh, Cost.zz] at e2'
      injection e2' with hl2 _
      exact Term.noConfusion hl2
  · -- `b0 ⬝ b2 ⬝ (b1 ⬝ b2) = w R ⬝ cv v`: forces `b2 = S ⬝ S ⬝ hh R` and `b2 = T3 ⬝ v`
    injection h1 with hl hr
    simp only [Cost.w] at hl
    injection hl with _ e2
    simp only [cv] at hr
    injection hr with _ e2'
    rw [e2] at e2'
    simp only [T3] at e2'
    injection e2' with hl2 _
    injection hl2 with _ hr2
    exact Term.noConfusion hr2

/-- **The second disjunct is closed for the carried copy.**  `P = b0 ⬝ b2` with `P = w R ⬝ cv v`
asks for `b0 = w R` as the FIRST argument of the state's head leaf, i.e. for the subterm
`S ⬝ (w R)`; `Ski/RouterEscape.lean`'s parent law says the parent of a copy is `T3`, a leaf applied
to `Q1`, never a bare leaf. -/
theorem copy_not_under_bare_S (α R v : Term) (k : Nat) {s : LTm}
    (h : iterL k (startR α R v) = some s) (o : Nat) :
    ¬ Sub (.ap (.lf .cS o) (labW R)) s := by
  intro hs
  obtain ⟨o', ho⟩ := RouterEscape.copy_under_T3 α R v k h hs
  exact LTm.noConfusion ho

/-- **THE REDUCTION, specialised.**  On the run, a state's head becomes `w R ⬝ cv v ⬝ args` only if
`w R ⬝ cv v` was already a head prefix of the previous state's ITEM 0, or that state had `w R` as
item 0 and `cv v` as item 2 -- that is, had the bare head leaf `S` applied to `w R`.  The third
boundary is gone by `wcv_not_long_prefix`.  For the CARRIED COPY the second disjunct is impossible
too (`copy_not_under_bare_S`), but note what that costs: the disjunct is a `Term` equation and the
exclusion is a statement about the labelled copy, so the step from one to the other is the same
copy-versus-term reading `Ski/RouterEscape.lean` takes, and for an `α` that contains `w R` itself
the `Term` form is outright false (`RouterEscape.diagonal_escapes`).  THE JOIN IS NOT FORMALISED
HERE: these are two theorems, not one. -/
theorem wcv_head_step {R v t u b0 b1 b2 : Term} {l : List Term}
    (hhd : hdLeaf t = S) (hit : argsT t [] = b0 :: b1 :: b2 :: l) (h : step? t = some u)
    (hP : HdPre (Cost.w R ⬝ cv v) u) :
    HdPre (Cost.w R ⬝ cv v) b0 ∨ (b0 = Cost.w R ∧ b2 = cv v) := by
  rcases head_prefix_step hhd hit h hP with h1 | h2 | h3
  · exact .inl h1
  · injection h2 with e1 e2
    exact .inr ⟨e1.symm, e2.symm⟩
  · exact absurd h3 (wcv_not_long_prefix R v b0 b1 b2)

/-! ## 4. Where the induction fails: item 0 does acquire the weaker prefix

By `head_prefix_source` and the two boundary lemmas the lemma is exactly the inductive clause "item
0 never has the prefix `w R ⬝ cv v`".  It is not closed, and the reason is not slack in the
boundaries: for `host0` and every `R` and `v`, item 0 acquires the prefix `w R`, so that the copy
HEADS the state five steps after the pair is offered.  The visitor is not its first argument there,
which is the measured phenomenon of entry 119 -- heading is common and harmless -- but it shows that
no argument from the positions alone will close the clause. -/

set_option maxRecDepth 200000 in
/-- **The copy heads the state**, for `host0` and every `R` and `v`: at step 25 the leading two
spine items are `w R`'s own, so `w R` is a head prefix of the state. -/
theorem copy_heads_host0 (R v : Term) : ∃ s, iter 25 (host0 ⬝ cv (Cost.w R) ⬝ cv v) = some s ∧
    (argsT s []).take 2 = [S ⬝ Cost.k0, S ⬝ S ⬝ Cost.hh R] := ⟨_, rfl, rfl⟩

set_option maxRecDepth 200000 in
/-- **and the visitor is NOT its first argument** there: the third spine item is not `cv v`. -/
theorem visitor_not_first_host0 (R v : Term) :
    ∃ s, iter 25 (host0 ⬝ cv (Cost.w R) ⬝ cv v) = some s ∧ (argsT s [])[2]? ≠ some (cv v) := by
  refine ⟨_, rfl, ?_⟩
  intro h
  simp [argsT, cv, T3, Cost.w, Cost.k0] at h

end RouterFirstArg
