import Ski.BareAdjacency

/-!
# No two adjacent copies of a deposited firing packet

History: `notes/UNIV-STEP2-LOG.md` entry 91 (the escape), entry 109 (the question this file answers),
and the measurement `notes/checks/p4/zero/trace/t43.py` / `.out`: over 2 056 closed pure-S `α` at
fuel 1 200 the deposit state `α ⬝ X ⬝ V` never shows two adjacent VISITOR items, while adjacent
equal items of other kinds occur 78 265 times in the same runs, so the detector is not a dead probe.
This file replaces that bound with a proof, for the object the escape names: CREATED COPIES of the
deposited packet.

**What it bears on.**  `notes/LAWS.md` L-Lean.RouterEnum.1, escape (v-bis): the deposit routes if two
copies of the loop's visitor `V = cv v = S ⬝ (T3 ⬝ v)` sit ADJACENT in the item list.  Unlike
`Ski/BareAdjacency.lean`, whose subject is an inert ATOM argument and which is therefore silent
here, this file's subject IS the escape's object: `V` is a firing pure-S packet, it is deposited
once, and the items that can equal it are the copies the `S` rule makes of it.  What is proved is
that no two of those copies are ever adjacent -- indeed that at most ONE item is ever a copy -- at
any state of the run, for any host term and any deposited packet whatever.  What is NOT proved is
the `Term`-level sentence "no two adjacent spine items are equal to `V` as terms"; the bullets below
say exactly where the two part company, and that the `Term` sentence is outright FALSE for a host
that already carries the packet.

**The informal lemma.**  Run `D ⬝ P` by the repo's reduction `step?`, for any terms `D` and `P` --
the packet DEPOSITED LAST, which is what the loop's deposit state does and what the start term
`startV` fixes.  Call an item of the spine a COPY of the deposit if it descends from the deposited
`P` as a whole -- formally, if in the labelled run of this file it is the labelled packet `labP P`.
Then at no state of the run do two adjacent spine items both be copies of the deposit.  Indeed
nothing whose rightmost leaf descends from the INTERIOR of the deposit stands directly in front of a
copy of it, and so at most one item is a copy at all.

**The sketch, and its three cases.**  A step sends the spine `[a, b, c, r₀, …]` to
`[spine args of a …, c, b ⬝ c, r₀, …]`.
* The pair `(c, b ⬝ c)` -- two copies created TOGETHER -- is impossible outright and needs no
  hypothesis: it would ask `P = b ⬝ P`, false by size.  In the proof this case is discharged not by
  size but by the third clause: `.ap z x = Pl` would make `z` a proper left prefix of `Pl`, which no
  item is.  (`IsPre.irrefl`, whose own proof is the size argument, is used once, at the start term.)
* The tail `r₀, r₁, …` keeps its adjacency, and `(b ⬝ c, r₀)` transports because `ro (b ⬝ c) = ro c`
  exactly.
* THE HARD CASE, the one `BareAdjacency` also met: when the head item `a` is promoted its OWN spine
  arguments enter in front of `c`, so an item ENDING in a copy can land directly in front of a copy.
  `S ⬝ (u ⬝ P) ⬝ b ⬝ P → (u ⬝ P ⬝ P) ⬝ (b ⬝ P)` really does put two `P` items side by side, from a
  state that has none, so the hard case is not a formality and the lemma is FALSE as a statement
  about arbitrary states: it is a statement about states REACHABLE from the deposit.  It is closed
  here as it was there, by strengthening the invariant rather than by case analysis: `ro`, the
  origin of an item's rightmost leaf, increases STRICTLY immediately in front of a copy of the
  deposit, and `ro (u ⬝ P) = ro P`, so the configuration the step would need is already not
  `Good`.

**What had to be new, and why `BareAdjacency` could not be reused.**  That module's argument needs
`A i = K ⬝ Wᵢ`: its arguments are LEAVES of the labelled calculus (`ATm.atm i`), inert because `Hd`
cannot fire a `K`-headed term, and its reflection step (`erase_eq_atom`, "an item that erases to the
argument IS the argument") needs BOTH that `K` at the argument's head AND no `K` leaf anywhere else
in the state (`kFree`, which `PureS C` supplies).  A firing packet is none of that: it has
an interior, it reduces when it reaches the head, and nothing marks it off inside a `Term`.  So the
atom constructor is dropped and the packet is LIFTED instead, with its head leaf labelled `1` and
its interior labelled `2` (`labP`), the host's leaves labelled `0`.  Two consequences, both gains:
the calculus is `SpineOrder.LTm` unchanged, so `stepL` is the repo's full `step?` -- `K` and `I`
fire too -- and the coverage therefore does NOT end at the first stall, as `BareAdjacency`'s does;
and the host `D` and the packet `P` are arbitrary terms, with no inertness, purity or distinctness
hypothesis anywhere.

**The invariant.**  `Good Pl` carries three clauses at every application node `f ⬝ x`, hereditarily:
`ro f ≤ ro x` (which is `SpineOrder.Ordered`), `x = Pl → ro f < ro Pl` (the strict clause, which
closes the hard case), and `¬ IsPre x Pl` -- no item is a PROPER LEFT PREFIX of the labelled packet.
The third clause is what `BareAdjacency` did not need and could not have stated: without it the step
could FORGE a copy, since the new item `b ⬝ c` is the packet exactly when `b` is the packet's
prefix `S` and `c` its argument `T3 ⬝ v`, and the strict clause cannot refute that -- both sides
have `ro = 2`.  `IsPre` is preserved because a prefix of a prefix is a prefix (`IsPre.of_ap`), and
it holds at the start because every proper prefix of `labP P` shares its head leaf's label `1`
(`IsPre.hdOrigin_eq`) and is smaller (`IsPre.szL_lt`).

**What is proved.**
* `Good_stepL`, `Good_iterL`: the invariant holds at every state of the repo's own run, with no
  side condition on the head -- the `S`, `K` and `I` rules are all handled.
* `nothing_from_P_before_copy`: at every state, nothing whose rightmost leaf descends from the
  packet's interior stands directly in front of a copy of the packet.  STRONGER than asked.
* `no_adjacent_copies`, `no_two_adjacent_visitors`: the lemma, for arbitrary `D` and `P`, at every
  state of the run of `D ⬝ P`, with the items pinned to the real spine (`items_are_spine`).
* `loop_deposit`: the instance the escape names, `α ⬝ X ⬝ cv v` with `cv v = S ⬝ (T3 ⬝ v)`, for
  arbitrary `α`, `X` and `T3 ⬝ v`.
* `at_most_one_copy`: strictly more.  Since `ro` is non-decreasing along the whole item list and a
  copy carries the maximal `ro`, a SECOND copy cannot appear at any distance behind the first, not
  merely next to it.  `no_adjacent_copies` is its `mid = []` case.  This matters for the ledger:
  escape (v-bis) asks only for two copies, so the stronger form is the one that answers it.
* `ex_hard_not_good` and the `#guard`s around it: the hard case is realised, not hypothetical.  The
  labelled term `exHard` has an item ending in a copy in front of a copy, one step on it really does
  produce two adjacent copies, and it is not `Good` -- which is why no run from a deposit reaches it.
  The `Term` counterpart is checked too, so a reader need not trust the labelling to see that one
  step can create an adjacency that was not there.
* The remaining `#guard`s: a copy really does become an item with something in front of it, and
  adjacent EQUAL items of other kinds really do occur (78 265 of them in `t43.out`), so the
  restriction to COPIES is doing work rather than hiding emptiness.  Two copies as items, on the
  other hand, never occur at all -- that is `at_most_one_copy`, not an omission.

**What is NOT proved / where a reader could be misled.**
* THE CONCLUSION IS ABOUT COPIES, NOT ABOUT TERMS.  `no_two_adjacent_visitors` forbids two adjacent
  items that are both `labP P`.  The `Term` sentence -- no two adjacent entries of
  `HnfSound.spine v` are equal to `P` -- needs in addition that an item which ERASES to `P` IS a
  copy, and that reflection does not hold here.  Two ways it fails, of unequal strength.  (1) `D`
  may contain `P`: if `D = D' ⬝ P` then the item `lift 0 P` erases to `P` and is not a copy, and for
  such a host the `Term` sentence is OUTRIGHT FALSE -- `ex_term_sentence_fails` exhibits a run whose
  state 0 has two adjacent spine entries equal to `P`.  (2) A labelled term can be ASSEMBLED that
  erases to `P` without being a copy: the step's new item `b ⬝ c` erases to `P = S ⬝ W` whenever `b`
  erases to `S` -- a bare `S` leaf of the host will do -- and `c` to `W`.  Whether such a term is
  ever an item of a REACHABLE state is not settled here in either direction; `#guard`s under "The
  reflection really does fail" exhibit the term, not a reachable item.  `BareAdjacency` bought
  reflection with `PureS C` (no `K` leaf anywhere, so the argument `K ⬝ Wᵢ` cannot be counterfeited);
  a pure-S packet in a pure-S host leaves nothing to play that role, which is the precise sense in
  which the firing packet is a harder object than the inert atom.  `visitor_adjacency_spine`
  therefore takes the reflection as an explicit hypothesis about the state, and is offered as a
  reduction, not as a proof of the `Term` sentence.  That it could not be discharged by SOME OTHER
  argument, for a host that does not contain `P`, is NOT claimed: that question is open.
* So the escape is closed FOR CREATED COPIES OF THE VISITOR, which is what entry 91 and `t43.py`
  name, and is NOT closed for an item the host happens to build that equals `cv v` as a term.  The
  ledger must record that distinction; `t43.py`'s detector compares items as TERMS (`sp[i] == V`),
  so the measurement is of the wider sentence and this file proves the narrower one.
* The invariant is carried on the LABELLED run: `∃ s, s.erase = v ∧ Good (labP P) s` would be
  vacuous, so every theorem PINS `s` to the labelled run's state (`iterL m (startV D P) = some s`)
  and separately proves that this run erases to the repo's (`SpineOrder.erase_iterL`).  Read the
  halves together; neither alone is the lemma.
* THE DEPOSIT MUST BE THE START TERM'S LAST ARGUMENT.  `startV D P = lift 0 D ⬝ labP P`, so nothing
  here covers a start that carries arguments to the RIGHT of the packet, and for the labelling used
  here the invariant is not merely unproved there but false: `Good (labP P) (startV D P ⬝ lift 0 T)`
  would need `ro (labP P) ≤ ro (lift 0 T) = 0`.  (A third label for `T` would restore it; no start
  term here does that.)  The loop's deposit state does have the visitor last, as does `t43.py`'s
  rig, so the measured object is covered -- but a reader generalising past `D ⬝ P` is on their own.
  (Wizard, 2026-12-23, finding F7.)
* The labelling is coarse by design: the host gets `0`, the packet's head leaf `1`, the packet's
  whole interior `2`.  For `P` an APPLICATION, `ro (labP P) = 2`, so `ro x < ro (labP P)` reads
  "x's rightmost leaf is the host's, or is the packet's head leaf" -- and that converse reading also
  needs that the run invents no label, which is `SpineOrder.labels_iterL`, cited but not instantiated
  here.  For `P` a LEAF, `ro (labP P) = 1` and the conclusion is the narrower `ro x = 0`.  The
  labelling does not locate anything inside the packet, and nothing here distinguishes two deposits
  of the same packet -- there is exactly one.
* `labP P` is a copy of the deposit in the ancestor sense only, which rests, as in `SpineOrder` and
  `BareAdjacency`, on `stepL` never inspecting a label and a step never inventing one.  Those two
  facts are proved THERE (`SpineOrder.stepL_relab`, `SpineOrder.labels_stepL`) for the very calculus
  reused here, and, as there, they still fall short of a formal ancestor statement.  More IS within
  reach than that concession suggests: the third clause already shows that neither node the `S` rule
  creates can be `Pl` (that is the obligation discharged inside `Good_stepL`), and `K` and `I` create
  no node, so under `Good` a `Pl` subterm at step `n + 1` can only be a duplicate of one at step `n`.
  Turning that into a formal ancestor statement would need a subterm relation and one more lemma; it
  is not done here, and the bullet above stands as written until it is.
* `P` is not required to be a firing packet, pure-S, closed, or an application at all; `D` likewise.
  The sketch's hypothesis "`P` is not an application of anything onto itself" (`P ≠ y ⬝ P`) is not
  taken as a hypothesis because it is free: `szL_pos` refutes it outright, and the one place the
  proof needs that kind of fact is `IsPre.irrefl`, at the start term.
* Nothing here says a copy is ever CONSUMED, or that the run terminates, or anything about the
  router: this is one adjacency fact about one item list, per state.

No `sorry`, no `native_decide`, no `Classical`; every theorem is in the audit gate
(`Ski/Audit.lean`, allow-list `{propext, Quot.sound}`).
-/

open Term

namespace VisitorAdjacency

open SpineOrder (Comb LTm hdOrigin stepL iterL argsL Ordered lift)

/-! ## Proper left prefixes

The clause `BareAdjacency` did not need.  `IsPre u w` says `u` is a PROPER left prefix of `w`'s
spine: `w = u ⬝ b₁ ⬝ ⋯ ⬝ b_j` with `j ≥ 1`. -/

/-- `u` is a proper left prefix of `w`. -/
inductive IsPre (u : LTm) : LTm → Prop
  | base (b : LTm) : IsPre u (.ap u b)
  | step {w : LTm} (b : LTm) : IsPre u w → IsPre u (.ap w b)

/-- A prefix of a prefix is a prefix.  This one line is what makes the forged-copy case go. -/
theorem IsPre.of_ap : ∀ {z x w : LTm}, IsPre (.ap z x) w → IsPre z w := by
  intro z x w h
  induction h with
  | base b => exact .step b (.base x)
  | step b _ ih => exact .step b ih

/-- Leaf count. -/
def szL : LTm → Nat
  | .lf _ _ => 1
  | .ap f x => szL f + szL x

theorem szL_pos : ∀ t : LTm, 0 < szL t := by
  intro t
  induction t with
  | lf c o => simp [szL]
  | ap f x ihf _ => simp only [szL]; omega

theorem IsPre.szL_lt : ∀ {u w : LTm}, IsPre u w → szL u < szL w := by
  intro u w h
  induction h with
  | base b => simp only [szL]; have := szL_pos b; omega
  | step b _ ih => simp only [szL]; have := szL_pos b; omega

/-- A term is not a proper prefix of itself: the sketch's "`P = y ⬝ P` is false by size". -/
theorem IsPre.irrefl (u : LTm) : ¬ IsPre u u := by
  intro h
  exact absurd h.szL_lt (by omega)

/-- A prefix shares the head leaf, hence its label. -/
theorem IsPre.hdOrigin_eq : ∀ {u w : LTm}, IsPre u w → hdOrigin u = hdOrigin w := by
  intro u w h
  induction h with
  | base b => rfl
  | step b _ ih => simpa [SpineOrder.hdOrigin] using ih

/-! ## The invariant -/

/-- Along any spine at any depth: `ro` does not go down; it goes up STRICTLY in front of a copy of
the deposit; and no item is a proper left prefix of the deposit.  The first clause is
`SpineOrder.Ordered`, the second closes the hard case, the third forbids forging a copy. -/
inductive Good (Pl : LTm) : LTm → Prop
  | lf (c : Comb) (o : Nat) : Good Pl (.lf c o)
  | ap {f x : LTm} : Good Pl f → Good Pl x → f.ro ≤ x.ro →
      (x = Pl → f.ro < Pl.ro) → ¬ IsPre x Pl → Good Pl (.ap f x)

theorem Good.ordered {Pl : LTm} : ∀ {t : LTm}, Good Pl t → Ordered t := by
  intro t h
  induction h with
  | lf c o => exact .lf c o
  | ap _ _ hle _ _ ihf ihx => exact .ap ihf ihx hle

/-- **The one-step lemma.**  Every rule of the repo's `step?` is covered. -/
theorem Good_stepL (Pl : LTm) : ∀ {t t' : LTm}, Good Pl t → stepL t = some t' → Good Pl t' := by
  intro t
  induction t with
  | lf c o => intro t' _ h; simp [SpineOrder.stepL] at h
  | ap f x ihf _ =>
    intro t' hg h
    cases hg with
    | ap hf hx hfx hstr hpre =>
      simp only [SpineOrder.stepL] at h
      split at h
      · rename_i f' hstep
        cases h
        have hro := SpineOrder.ro_stepL hf.ordered hstep
        exact .ap (ihf hf hstep) hx (Nat.le_trans hro hfx)
          (fun he => Nat.lt_of_le_of_lt hro (hstr he)) hpre
      · rename_i hnf
        have hw := SpineOrder.whnfL_of_none hnf
        cases hw with
        | lf c o =>
          cases c with
          | cS => simp at h
          | cK => simp at h
          | cI => cases h; exact hx
        | S1 o y => simp at h
        | S2 o y z =>
          cases h
          cases hf with
          | ap hSy hz hSyz hSyzStr hSyzPre =>
            cases hSy with
            | ap _ hy _ _ _ =>
              have hyz : y.ro ≤ z.ro := by simpa [LTm.ro] using hSyz
              have hzx : z.ro ≤ x.ro := by simpa [LTm.ro] using hfx
              have hyx : y.ro ≤ x.ro := Nat.le_trans hyz hzx
              have hstrz : x = Pl → z.ro < Pl.ro := by
                intro he; simpa [LTm.ro] using hstr he
              refine .ap (.ap hy hx hyx (fun he => Nat.lt_of_le_of_lt hyz (hstrz he)) hpre)
                (.ap hz hx hzx hstrz hpre) (by simp [LTm.ro]) ?_ ?_
              · intro he
                exact absurd (he ▸ IsPre.base (u := z) x) hSyzPre
              · intro hp
                exact absurd hp.of_ap hSyzPre
        | K1 o y =>
          cases h
          cases hf with
          | ap _ hy _ _ _ => exact hy

theorem Good_iterL (Pl : LTm) : ∀ {k : Nat} {t s : LTm}, Good Pl t → iterL k t = some s →
    Good Pl s := by
  intro k
  induction k with
  | zero => intro t s hg h; simp only [SpineOrder.iterL, Option.some.injEq] at h; cases h; exact hg
  | succ k ih =>
    intro t s hg h
    simp only [SpineOrder.iterL] at h
    cases hs : stepL t with
    | none => rw [hs] at h; simp at h
    | some u => rw [hs] at h; exact ih (Good_stepL Pl hg hs) h

/-! ## Reading the spine -/

/-- The adjacency condition on an item list: `ro` never goes down, and goes up STRICTLY in front of
a copy of the deposit. -/
inductive AdjOk (Pl : LTm) : List LTm → Prop
  | nil : AdjOk Pl []
  | one (x : LTm) : AdjOk Pl [x]
  | cons {x y : LTm} {l : List LTm} : x.ro ≤ y.ro → (y = Pl → x.ro < Pl.ro) →
      AdjOk Pl (y :: l) → AdjOk Pl (x :: y :: l)

theorem AdjOk.tail {Pl : LTm} : ∀ {z : LTm} {l : List LTm}, AdjOk Pl (z :: l) → AdjOk Pl l := by
  intro z l h
  cases h with
  | one _ => exact .nil
  | cons _ _ h' => exact h'

theorem adjOk_argsL (Pl : LTm) : ∀ (t : LTm), Good Pl t → ∀ (acc : List LTm), AdjOk Pl acc →
    (∀ y, acc.head? = some y → t.ro ≤ y.ro ∧ (y = Pl → t.ro < Pl.ro)) →
    AdjOk Pl (argsL t acc) := by
  intro t
  induction t with
  | lf c o => intro _ acc hacc _; exact hacc
  | ap f x ihf _ =>
    intro hg acc hacc hhd
    cases hg with
    | ap hf hx hle hstr _ =>
      refine ihf hf (x :: acc) ?_ ?_
      · cases acc with
        | nil => exact .one _
        | cons y l =>
          obtain ⟨h1, h2⟩ := hhd y rfl
          exact .cons (by simpa [LTm.ro] using h1) (by simpa [LTm.ro] using h2) hacc
      · intro y hy
        simp only [List.head?, Option.some.injEq] at hy
        subst hy
        exact ⟨hle, hstr⟩

/-- **The spine form of the invariant.** -/
theorem AdjOk_items {Pl t : LTm} (h : Good Pl t) : AdjOk Pl (argsL t []) :=
  adjOk_argsL Pl t h [] .nil (by simp)

/-- Reading `AdjOk` at one neighbouring pair. -/
theorem adjOk_nb {Pl : LTm} : ∀ {l : List LTm} {x y : LTm}, BareAdjacency.Nb x y l →
    AdjOk Pl l → y = Pl → x.ro < Pl.ro := by
  intro l x y hnb
  induction hnb with
  | here l => intro h; cases h with | cons _ h2 _ => exact h2
  | there _ ih => intro h; exact ih h.tail

/-! ## The lemma, at one state -/

/-- **THE LEMMA, invariant form.**  Nothing whose rightmost leaf descends from the deposit's
interior stands directly in front of a copy of the deposit.  Strictly stronger than "no two adjacent
items are copies". -/
theorem nothing_from_P_before_copy {Pl t : LTm} (h : Good Pl t) {x : LTm}
    (hnb : BareAdjacency.Nb x Pl (argsL t [])) : x.ro < Pl.ro :=
  adjOk_nb hnb (AdjOk_items h) rfl

/-- **THE LEMMA.**  No two adjacent spine items are both copies of the deposit. -/
theorem no_adjacent_copies_nb {Pl t : LTm} (h : Good Pl t) :
    ¬ BareAdjacency.Nb Pl Pl (argsL t []) := by
  intro hnb
  exact absurd (nothing_from_P_before_copy h hnb) (by omega)

/-- The same, read off a split of the item list. -/
theorem no_adjacent_copies {Pl t : LTm} (h : Good Pl t) (pre post : List LTm) :
    argsL t [] ≠ pre ++ Pl :: Pl :: post := by
  intro he
  have hnb : BareAdjacency.Nb Pl Pl (argsL t []) := by
    rw [he]; exact BareAdjacency.Nb.of_append _ _ pre post
  exact absurd (nothing_from_P_before_copy h hnb) (by omega)

/-! ### Strictly more: at most one item is ever a copy

Adjacency is not in fact where the invariant stops.  `AdjOk` makes `ro` non-decreasing along the
WHOLE item list, so once an item is a copy -- the maximum `ro` there is -- everything after it has
`ro ≥ ro Pl`, and the strict clause forbids any such thing from standing in front of a copy.  So a
second copy cannot appear anywhere later in the list, at any distance.  `no_adjacent_copies` is the
`mid = []` case of `at_most_one_copy`.  (Found by the Wizard, 2026-12-23, finding F2, against a
docstring that had claimed two copies could coexist non-adjacently; a search over 1 060 states had
already reported none and this is why.) -/

/-- Walking right from a copy: everything later has `ro` at least the copy's. -/
theorem adjOk_no_second_copy {Pl : LTm} : ∀ (mid : List LTm) (x : LTm) (post : List LTm),
    Pl.ro ≤ x.ro → AdjOk Pl (x :: (mid ++ Pl :: post)) → False := by
  intro mid
  induction mid with
  | nil =>
    intro x post hx h
    cases h with
    | cons _ hstr _ => exact absurd (hstr rfl) (by omega)
  | cons y mid ih =>
    intro x post hx h
    cases h with
    | cons hle _ h' => exact ih y post (Nat.le_trans hx hle) h'

theorem adjOk_at_most_one_copy {Pl : LTm} : ∀ (pre : List LTm) {l : List LTm}, AdjOk Pl l →
    ∀ (mid post : List LTm), l ≠ pre ++ Pl :: (mid ++ Pl :: post) := by
  intro pre
  induction pre with
  | nil =>
    intro l h mid post he
    subst he
    exact adjOk_no_second_copy mid Pl post (Nat.le_refl _) (by simpa using h)
  | cons z pre ih =>
    intro l h mid post he
    subst he
    exact ih h.tail mid post rfl

/-- **THE LEMMA, STRENGTHENED.**  At most ONE spine item is a copy of the deposit -- not merely no
two ADJACENT items. -/
theorem at_most_one_copy {Pl t : LTm} (h : Good Pl t) (pre mid post : List LTm) :
    argsL t [] ≠ pre ++ Pl :: (mid ++ Pl :: post) :=
  adjOk_at_most_one_copy pre (AdjOk_items h) mid post

/-! ## The labelled start: host `0`, packet head `1`, packet interior `2` -/

/-- The deposited packet, labelled: its head leaf `1`, every other leaf `2`. -/
def labP : Term → LTm
  | Term.S => .lf .cS 1
  | Term.K => .lf .cK 1
  | Term.I => .lf .cI 1
  | Term.app f x => .ap (labP f) (lift 2 x)

theorem erase_labP : ∀ t : Term, (labP t).erase = t := by
  intro t
  induction t with
  | S => rfl
  | K => rfl
  | I => rfl
  | app f x ihf _ => simp [labP, LTm.erase, ihf, SpineOrder.erase_lift]

theorem hdOrigin_lift (o : Nat) : ∀ t : Term, hdOrigin (lift o t) = o := by
  intro t
  induction t with
  | S => rfl
  | K => rfl
  | I => rfl
  | app f x ihf _ => simpa [SpineOrder.lift, SpineOrder.hdOrigin] using ihf

theorem hdOrigin_labP : ∀ t : Term, hdOrigin (labP t) = 1 := by
  intro t
  induction t with
  | S => rfl
  | K => rfl
  | I => rfl
  | app f x ihf _ => simpa [labP, SpineOrder.hdOrigin] using ihf

theorem ro_labP_le : ∀ t : Term, (labP t).ro ≤ 2 := by
  intro t
  cases t with
  | S => simp [labP, LTm.ro]
  | K => simp [labP, LTm.ro]
  | I => simp [labP, LTm.ro]
  | app f x => simp [labP, LTm.ro, SpineOrder.ro_lift]

theorem ro_labP_pos : ∀ t : Term, 1 ≤ (labP t).ro := by
  intro t
  cases t with
  | S => simp [labP, LTm.ro]
  | K => simp [labP, LTm.ro]
  | I => simp [labP, LTm.ro]
  | app f x => simp [labP, LTm.ro, SpineOrder.ro_lift]

/-- A uniformly labelled term is `Good` as soon as its label is not the packet's head label: then no
subterm of it can be the packet, nor a prefix of it, since both carry the packet's head leaf. -/
theorem Good_lift (Pl : LTm) (o : Nat) (ho : o ≠ hdOrigin Pl) : ∀ t : Term,
    Good Pl (lift o t) := by
  intro t
  have key : ∀ u : Term, lift o u ≠ Pl ∧ ¬ IsPre (lift o u) Pl := by
    intro u
    constructor
    · intro he; exact ho (by rw [← hdOrigin_lift o u, he])
    · intro hp; exact ho (by rw [← hdOrigin_lift o u, hp.hdOrigin_eq])
  induction t with
  | S => exact .lf _ _
  | K => exact .lf _ _
  | I => exact .lf _ _
  | app f x ihf ihx =>
    exact .ap ihf ihx (by simp [SpineOrder.ro_lift])
      (fun he => absurd he (key x).1) (key x).2

/-- The packet's own labelling is `Good`: inside it every item is interior, labelled `2`, and so is
neither the packet nor a prefix of it. -/
theorem Good_labP (Pl : LTm) (hPl : hdOrigin Pl = 1) : ∀ t : Term, Good Pl (labP t) := by
  intro t
  have h2 : (2 : Nat) ≠ hdOrigin Pl := by rw [hPl]; decide
  have key : ∀ u : Term, lift 2 u ≠ Pl ∧ ¬ IsPre (lift 2 u) Pl := by
    intro u
    constructor
    · intro he; exact h2 (by rw [← hdOrigin_lift 2 u, he])
    · intro hp; exact h2 (by rw [← hdOrigin_lift 2 u, hp.hdOrigin_eq])
  induction t with
  | S => exact .lf _ _
  | K => exact .lf _ _
  | I => exact .lf _ _
  | app f x ihf _ =>
    refine .ap ihf (Good_lift Pl 2 h2 x) ?_ (fun he => absurd he (key x).1) (key x).2
    rw [SpineOrder.ro_lift]
    exact ro_labP_le f

/-- The labelled start: the host's leaves `0`, the deposited packet labelled by `labP`. -/
def startV (D P : Term) : LTm := .ap (lift 0 D) (labP P)

theorem erase_startV (D P : Term) : (startV D P).erase = D ⬝ P := by
  simp [startV, LTm.erase, SpineOrder.erase_lift, erase_labP]

theorem Good_startV (D P : Term) : Good (labP P) (startV D P) := by
  have hhd : hdOrigin (labP P) = 1 := hdOrigin_labP P
  refine .ap (Good_lift (labP P) 0 (by rw [hhd]; decide) D) (Good_labP (labP P) hhd P) ?_ ?_ ?_
  · rw [SpineOrder.ro_lift]; exact Nat.zero_le _
  · intro _; rw [SpineOrder.ro_lift]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one (ro_labP_pos P)
  · exact IsPre.irrefl _

/-! ## The run -/

/-- The labelled items are the real spine items -- with no side condition, since `LTm` has no
constructor that erases to an application. -/
theorem items_are_spine (s : LTm) : (argsL s []).map LTm.erase = HnfSound.spine s.erase := by
  have h := SpineOrder.argsL_erase s []
  simpa [SpineOrder.argsT_spine] using h

/-- Every state of the repo's run of `D ⬝ P` is a state of the labelled run, and `Good`. -/
theorem deposit_states (D P : Term) (m : Nat) {v : Term} (hv : iter m (D ⬝ P) = some v) :
    ∃ s : LTm, iterL m (startV D P) = some s ∧ s.erase = v ∧ Good (labP P) s := by
  have h := SpineOrder.erase_iterL m (startV D P)
  rw [erase_startV, hv] at h
  obtain ⟨s, hs, hse⟩ := Option.map_eq_some_iff.mp h
  exact ⟨s, hs, hse, Good_iterL (labP P) (Good_startV D P) hs⟩

/-- **THE VISITOR ADJACENCY LEMMA.**  Run `D ⬝ P` by the repo's reduction, `P` the deposited packet.
At every state `v` of that run: the labelled run reaches a state `s` erasing to `v` whose items are
`v`'s real spine; nothing whose rightmost leaf descends from the packet's interior stands directly
in front of a copy of the packet; no two adjacent items are both copies; and -- strictly more -- at
most ONE item is a copy at all. -/
theorem no_two_adjacent_visitors (D P : Term) (m : Nat) {v : Term}
    (hv : iter m (D ⬝ P) = some v) :
    ∃ s : LTm, iterL m (startV D P) = some s ∧ s.erase = v ∧
      (argsL s []).map LTm.erase = HnfSound.spine v ∧
      (∀ {x : LTm}, BareAdjacency.Nb x (labP P) (argsL s []) → x.ro < (labP P).ro) ∧
      ¬ BareAdjacency.Nb (labP P) (labP P) (argsL s []) ∧
      (∀ pre post : List LTm, argsL s [] ≠ pre ++ labP P :: labP P :: post) ∧
      (∀ pre mid post : List LTm,
        argsL s [] ≠ pre ++ labP P :: (mid ++ labP P :: post)) := by
  obtain ⟨s, hs, hse, hg⟩ := deposit_states D P m hv
  exact ⟨s, hs, hse, by rw [items_are_spine s, hse], fun hnb => nothing_from_P_before_copy hg hnb,
    no_adjacent_copies_nb hg, no_adjacent_copies hg, at_most_one_copy hg⟩

/-- **The instance the escape names.**  The loop's deposit state is `α ⬝ X ⬝ (S ⬝ (T3 ⬝ v))`: the
host is `α ⬝ X` and the deposited packet is the visitor `cv v` (`LastingPair.lean`'s `cv`).  At no
state of its run do two copies of the visitor sit adjacent in the item list -- indeed at no state is
more than one item a copy. -/
theorem loop_deposit (α X Tv : Term) (m : Nat) {v : Term}
    (hv : iter m (α ⬝ X ⬝ (Term.S ⬝ Tv)) = some v) :
    ∃ s : LTm, iterL m (startV (α ⬝ X) (Term.S ⬝ Tv)) = some s ∧ s.erase = v ∧
      (argsL s []).map LTm.erase = HnfSound.spine v ∧
      ¬ BareAdjacency.Nb (labP (Term.S ⬝ Tv)) (labP (Term.S ⬝ Tv)) (argsL s []) ∧
      (∀ pre mid post : List LTm, argsL s [] ≠
        pre ++ labP (Term.S ⬝ Tv) :: (mid ++ labP (Term.S ⬝ Tv) :: post)) := by
  obtain ⟨s, h1, h2, h3, _, h5, _, h7⟩ := no_two_adjacent_visitors (α ⬝ X) (Term.S ⬝ Tv) m hv
  exact ⟨s, h1, h2, h3, h5, h7⟩

/-- **The reduction to the `Term` sentence.**  IF every item of the state that erases to `P` is a
copy of the deposit, THEN no two adjacent entries of the real spine are equal to `P`.  The
hypothesis is NOT discharged anywhere in this file: it is FALSE for a host that contains `P`
(`ex_term_sentence_fails`), and the obvious syntactic route to it fails (see "The reflection really
does fail").  Whether some other argument discharges it for a host that does not contain `P` is
open; nothing here settles that either way. -/
theorem visitor_adjacency_spine (D P : Term) (m : Nat) {v : Term}
    (hv : iter m (D ⬝ P) = some v) {s : LTm} (hs : iterL m (startV D P) = some s)
    (hrefl : ∀ x ∈ argsL s [], x.erase = P → x = labP P) :
    ¬ BareAdjacency.Nb P P (HnfSound.spine v) := by
  intro hnb
  obtain ⟨s', hs', hse, hg⟩ := deposit_states D P m hv
  rw [hs] at hs'
  cases hs'
  rw [← hse, ← items_are_spine s] at hnb
  obtain ⟨x, y, h1, h2, h3⟩ := BareAdjacency.nb_map LTm.erase (argsL s []) hnb
  have hx : x = labP P := hrefl x h1.mem_left h2
  have hy : y = labP P := hrefl y h1.mem_right h3
  subst hx; subst hy
  exact absurd (nothing_from_P_before_copy hg h1) (by omega)

/-! ## Worked examples

A small packet in place of the loop's `cv v = S ⬝ (T3 ⬝ v)`: an `S` applied to one argument, which
is the shape the escape's visitor has.  Everything below is kernel-checked. -/

deriving instance DecidableEq for SpineOrder.LTm

/-- The example packet, `S ⬝ (S ⬝ S)`: an `S` applied to one argument, as `cv v` is. -/
def exP : Term := Term.S ⬝ (Term.S ⬝ Term.S)

-- A COPY REALLY IS AN ITEM, AND SOMETHING REALLY DOES STAND IN FRONT OF IT.  With `D = S ⬝ S` the
-- deposit is the second item and a host leaf, origin `0`, stands directly in front of it -- which is
-- what `nothing_from_P_before_copy` permits and `2 < 2` would not be.
#guard argsL (startV (Term.S ⬝ Term.S) exP) [] = [lift 0 Term.S, labP exP]
#guard (argsL (startV (Term.S ⬝ Term.S) exP) []).map LTm.ro = [0, 2]

/-- The state one step into the run of `S ⬝ S ⬝ S ⬝ P`. -/
def exS1 : LTm := .ap (.ap (lift 0 Term.S) (labP exP)) (.ap (lift 0 Term.S) (labP exP))

theorem ex_state : iterL 1 (startV (Term.S ⬝ Term.S ⬝ Term.S) exP) = some exS1 := rfl

theorem ex_erase : iter 1 (Term.S ⬝ Term.S ⬝ Term.S ⬝ exP) = some exS1.erase := rfl

-- THE FORBIDDEN PAIR, IN MIRROR IMAGE.  One step on `S ⬝ S ⬝ S ⬝ P` leaves a BARE COPY followed by
-- an item ENDING in a copy, and both items have origin `2`.  So the strict clause is not a strict
-- order on origins: origin `2` may stand in front of origin `2`, and only a COPY may not be preceded
-- by origin `2`.  What the lemma forbids is exactly this pair the other way round.
#guard argsL exS1 [] = [labP exP, .ap (lift 0 Term.S) (labP exP)]
#guard (argsL exS1 []).map LTm.ro = [2, 2]
#guard (argsL exS1 []).map LTm.erase = HnfSound.spine exS1.erase

/-- **The lemma, applied.**  At that state no two adjacent items are both copies of the deposit. -/
theorem ex_lemma_applies : ¬ BareAdjacency.Nb (labP exP) (labP exP) (argsL exS1 []) :=
  no_adjacent_copies_nb (Good_iterL (labP exP) (Good_startV _ _) ex_state)

-- ADJACENT EQUAL ITEMS OF OTHER KINDS REALLY DO OCCUR, so the restriction to COPIES is doing work
-- rather than hiding emptiness: with `D = S ⬝ S ⬝ S` the start already shows two equal items side by
-- side, neither of them a copy.  (`t43.out` counts 78 265 such pairs in the real runs.)
#guard argsL (startV (Term.S ⬝ Term.S ⬝ Term.S) exP) []
     = [lift 0 Term.S, lift 0 Term.S, labP exP]
#guard lift 0 Term.S ≠ labP exP

/-! ### The hard case, realised

An item ENDING in a copy, standing in front of a copy -- the configuration the strict clause is there
to forbid.  It is not hypothetical: one step on it really does produce two adjacent copies.  What the
lemma says is that this configuration is never REACHED from a deposit, because it is not `Good`. -/

/-- `S ⬝ (S ⬝ P) ⬝ (S ⬝ P) ⬝ P`, labelled.  `Good` fails at its last node: the item `S⁰ ⬝ Pl` has
origin `2`, and a copy may not be preceded by origin `2`. -/
def exHard : LTm := .ap (.ap (.ap (lift 0 Term.S) (.ap (lift 0 Term.S) (labP exP)))
    (.ap (lift 0 Term.S) (labP exP))) (labP exP)

#guard (argsL exHard []).map LTm.ro = [2, 2, 2]
#guard (stepL exHard).map (fun s => argsL s [])
     = some [labP exP, labP exP, .ap (.ap (lift 0 Term.S) (labP exP)) (labP exP)]

/-- And it is NOT `Good`, so no state of any run from a deposit is it. -/
theorem ex_hard_not_good : ¬ Good (labP exP) exHard := by
  intro h
  cases h with
  | ap _ _ _ hstr _ => exact absurd (hstr rfl) (by decide)

-- The same about `Term`s, so a reader need not trust the labelling to see that one step can create
-- an adjacency that was not there: the spine `[S ⬝ P, S ⬝ P, P]` has no two adjacent `P`, and one
-- step makes `[P, P, S ⬝ P ⬝ P]`.
#guard HnfSound.spine (Term.S ⬝ (Term.S ⬝ exP) ⬝ (Term.S ⬝ exP) ⬝ exP)
     = [Term.S ⬝ exP, Term.S ⬝ exP, exP]
#guard (step? (Term.S ⬝ (Term.S ⬝ exP) ⬝ (Term.S ⬝ exP) ⬝ exP)).map HnfSound.spine
     = some [exP, exP, Term.S ⬝ exP ⬝ exP]
#guard exHard.erase = Term.S ⬝ (Term.S ⬝ exP) ⬝ (Term.S ⬝ exP) ⬝ exP

/-! ### The reflection really does fail

Two demonstrations that an item can erase to `P` without being a copy, which is why
`visitor_adjacency_spine` carries its hypothesis and why this file claims nothing about the `Term`
sentence. -/

-- (1) THE HOST MAY ALREADY CARRY THE PACKET, and then the `Term` sentence is outright FALSE.  Take
-- `D = S ⬝ P`.  At step 0 the two spine entries are `P` and `P` as TERMS, adjacent; the labelled
-- items are the host's `P` and the deposit's copy, which are different labelled terms, so
-- `no_two_adjacent_visitors` is silent -- and right to be, since there are not two copies here.
#guard HnfSound.spine (Term.S ⬝ exP ⬝ exP) = [exP, exP]
#guard argsL (startV (Term.S ⬝ exP) exP) [] = [lift 0 exP, labP exP]
#guard lift 0 exP ≠ labP exP
#guard (lift 0 exP).erase = exP && (labP exP).erase = exP

/-- **The `Term` sentence has a counterexample**, so the reflection hypothesis of
`visitor_adjacency_spine` cannot simply be dropped. -/
theorem ex_term_sentence_fails :
    ∃ (D P : Term) (m : Nat) (v : Term), iter m (D ⬝ P) = some v ∧
      BareAdjacency.Nb P P (HnfSound.spine v) := by
  refine ⟨Term.S ⬝ exP, exP, 0, Term.S ⬝ exP ⬝ exP, rfl, ?_⟩
  have h : HnfSound.spine (Term.S ⬝ exP ⬝ exP) = [] ++ exP :: exP :: [] := rfl
  rw [h]
  exact BareAdjacency.Nb.of_append _ _ [] []

-- (2) A LABELLED TERM THAT ERASES TO `P` AND IS NOT A COPY.  The step's new item is `b ⬝ c`, and
-- that erases to `P = S ⬝ W` whenever `b` erases to `S` -- a bare host leaf will serve -- and `c` to
-- `W`, whatever the labels; the two `#guard`s exhibit such a term.  Whether such a term is ever an
-- ITEM of a reachable state is NOT settled here, in either direction: nothing below exhibits one,
-- and no theorem above excludes one.  Failure (1), by contrast, is reachable at step 0.  The
-- reflection hypothesis is unavailable either way, because the invariant says nothing about an item
-- that merely erases to `P`.
#guard (LTm.ap (lift 0 Term.S) (lift 0 (Term.S ⬝ Term.S))).erase = exP
#guard LTm.ap (lift 0 Term.S) (lift 0 (Term.S ⬝ Term.S)) ≠ labP exP

end VisitorAdjacency
