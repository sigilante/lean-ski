import Ski.RouterFirstArg

/-!
# Provenance: freshness is free, and what that exposes about the law

Notes: `notes/UNIV-STEP2-LOG.md` entries 118-122; the goal of 2026-12-23.

`Cost.Fresh α R v` was added on 2026-12-23 to kill the diagonal that had refuted three statements on this
line.  The first thing to ask of it is what it costs to satisfy, and the answer is NOTHING, for a reason that
is one line of the `PureS` grammar: `PureS` admits `S` and application and nothing else, so every subterm of a
pure-S term is pure S.  Hence a pair built with any `K` or `I` in it is fresh for EVERY closed pure-S host,
automatically (`fresh_of_not_pureS`).

That is useful, and it is also a warning.  It means `¬ Cost.RouteF α` -- which asks for ONE failing pair --
can be witnessed by handing the host a reader that is not a reader at all (`costLawF_of_one_pair`).  The
restatement fixed the `Hd` flaw and the diagonal; it did NOT fix the quantifier.  `Cost.CostLawG` below is the
form with no escape hatch, and `costLawF_of_costLawG` places it above the other two.
-/

namespace RouterProvenance

open Term HnfS SteeredLoop Launch LastingPair

/-! ## 1. Freshness is free -/

/-- A subterm of a pure-S term is pure S.  The whole leverage below. -/
theorem pureS_of_sub : ∀ {s t : Term}, HnfB0.Sub s t → PureS t → PureS s := by
  intro s t h
  induction h with
  | refl => exact id
  | left x _ ih => exact fun ht => ih ht.app_inv.1
  | right f _ ih => exact fun ht => ih ht.app_inv.2

/-- `R` sits inside `w R`, twice; one occurrence is enough. -/
theorem pureS_of_w {R : Term} (h : PureS (Cost.w R)) : PureS R := by
  unfold Cost.w Cost.hh Cost.zz at h
  exact ((((h.app_inv.2).app_inv.2).app_inv.1).app_inv.2).app_inv.2

/-- and `v` sits inside `cv v`. -/
theorem pureS_of_cv {v : Term} (h : PureS (cv v)) : PureS v := by
  unfold LastingPair.cv Launch.T3 at h
  exact (h.app_inv.2).app_inv.2

/-- **Freshness is free.**  A reader and visitor that are not pure `S` -- anything with a `K` or an `I` in it --
are fresh for EVERY closed pure-S host, with no condition on the host beyond `PureS`. -/
theorem fresh_of_not_pureS {α R v : Term} (hα : PureS α) (hR : ¬ PureS R) (hv : ¬ PureS v) :
    Cost.Fresh α R v :=
  ⟨fun h => hR (pureS_of_w (pureS_of_sub h hα)), fun h => hv (pureS_of_cv (pureS_of_sub h hα))⟩

/-- in particular the pair `(K, K)` is fresh for every closed pure-S host. -/
theorem fresh_K {α : Term} (hα : PureS α) : Cost.Fresh α K K :=
  fresh_of_not_pureS hα PureS.not_K PureS.not_K

/-! ## 2. What that exposes: `CostLawF`'s quantifier is still the wrong way round -/

/-- **`CostLawF` reduces to a SINGLE pair** -- and that is a defect, not a convenience.  `¬ RouteF α` asks only
that SOME fresh pair fail, so blocking the one pair `(K, K)` proves the whole law.  A reader of `K` is not a
reader: it cannot use the visitor it is handed.  This is entry 118's adversarial-pair hollowness, which the
2026-12-23 restatement did NOT remove -- it fixed `Hd` and the diagonal and left the quantifier alone. -/
theorem costLawF_of_one_pair {R v : Term} (hR : ¬ PureS R) (hv : ¬ PureS v)
    (h : ∀ α : Term, PureS α → ∀ (n : Nat) (l : List Term),
      iter n (α ⬝ cv (Cost.w R) ⬝ cv v) ≠ some (on (R ⬝ cv v) l)) :
    Cost.CostLawF := by
  intro α hα hroute
  obtain ⟨n, l, hn⟩ := hroute R v (fresh_of_not_pureS hα hR hv)
  exact h α hα n l hn

/-! ## 3. The form with no escape hatch -/

/-- **The faithful law, third attempt**: EVERY closed pure-S host fails for EVERY fresh pair.  No adversarial
pair can witness this, because there is no existential to aim one at. -/
def CostLawG : Prop := ∀ α : Term, PureS α → ∀ R v : Term, Cost.Fresh α R v →
  ∀ (n : Nat) (l : List Term), iter n (α ⬝ cv (Cost.w R) ⬝ cv v) ≠ some (on (R ⬝ cv v) l)

/-- and it sits above both earlier forms: `CostLawG → CostLawF → CostLaw`.  So the three statements are
ordered, nothing built on the weakest is lost, and only the strongest is worth proving. -/
theorem costLawF_of_costLawG (h : CostLawG) : Cost.CostLawF :=
  costLawF_of_one_pair PureS.not_K PureS.not_K
    (fun α hα => h α hα K K (fresh_K hα))

theorem costLaw_of_costLawG (h : CostLawG) : Cost.CostLaw :=
  Cost.costLaw_of_costLawF (costLawF_of_costLawG h)


/-! ## 4. `CostLawG` is FALSE: non-occurrence is not opacity

Asked of the first host with two leaves, `CostLawG` dies in ONE step.  Take `α := S ⬝ S`, `R := S`, `v := K`.
The pair is fresh -- `w S` is far too big to sit inside `S ⬝ S`, and `cv K` has a `K` in it -- and the start
term `S ⬝ S ⬝ cv (w S) ⬝ cv K` is just `S` with three arguments, so one step gives

    S ⬝ cv K ⬝ (cv (w S) ⬝ cv K)   =   on (S ⬝ cv K) [cv (w S) ⬝ cv K]

which is the target with `R = S`.  Nothing was peeled and no router was built: `R := S` is the bare leaf the
rule itself puts in front, so the host reaches "the reader applied to the visitor" by accident of spelling.

**This is the fourth statement on this line killed by a degenerate instantiation**, after the first `CostLaw`,
`RouterEscape.nec_outside_false` and `RouterFirstArg.not_firstArgT_diag`.  The lesson is sharper than the
previous three: `Cost.Fresh` asks only that the reader not OCCUR in the host, and the most confusable term in
the language -- the bare `S` -- satisfies that.  Non-occurrence is not opacity. -/

/-- `w S` does not fit inside `S ⬝ S`. -/
theorem not_sub_wS : ¬ HnfB0.Sub (Cost.w S) (S ⬝ S) := by
  intro h; cases h with
  | left x h' => cases h'
  | right f h' => cases h'

/-- and `cv K` is not a subterm of it either. -/
theorem not_sub_cvK : ¬ HnfB0.Sub (cv K) (S ⬝ S) := by
  intro h; cases h with
  | left x h' => cases h'
  | right f h' => cases h'

/-- The pair `(S, K)` is fresh for the host `S ⬝ S`. -/
theorem fresh_SS : Cost.Fresh (S ⬝ S) S K := ⟨not_sub_wS, not_sub_cvK⟩

/-- **One step to the reader**, with nothing peeled: the bare `S` of the rule is the "reader". -/
theorem ss_reaches : iter 1 (S ⬝ S ⬝ cv (Cost.w S) ⬝ cv K)
    = some (on (S ⬝ cv K) [cv (Cost.w S) ⬝ cv K]) := rfl

/-- **so `CostLawG` is false.** -/
theorem costLawG_false : ¬ CostLawG := by
  intro h
  exact h (S ⬝ S) (.app .S .S) S K fresh_SS 1 [cv (Cost.w S) ⬝ cv K] ss_reaches

/-! ## 5. The form that survives: opaque, not merely absent

`fresh_of_not_pureS` says a pair with any `K` or `I` in it is fresh for every pure-S host automatically.  That
same condition is what `CostLawG` was missing: a reader containing a `K` cannot be confused with anything a
pure-S host builds, because `PureS` has no `K`.  So the quantifier runs over NON-PURE pairs, which is both the
honest reading of "fresh opaque atom" and, by `fresh_of_not_pureS`, a strengthening of `Cost.Fresh`. -/

/-- **The faithful law, fourth attempt.**  Every closed pure-S host fails for every reader and visitor that are
not themselves pure `S`.  No existential for an adversarial pair to fill, and no bare-`S` reader to fall to. -/
def CostLawH : Prop := ∀ α : Term, PureS α → ∀ R v : Term, ¬ PureS R → ¬ PureS v →
  ∀ (n : Nat) (l : List Term), iter n (α ⬝ cv (Cost.w R) ⬝ cv v) ≠ some (on (R ⬝ cv v) l)

/-- and it still sits above the two earlier forms, through the pair `(K, K)`. -/
theorem costLawF_of_costLawH (h : CostLawH) : Cost.CostLawF :=
  costLawF_of_one_pair PureS.not_K PureS.not_K
    (fun α hα => h α hα K K PureS.not_K PureS.not_K)

theorem costLaw_of_costLawH (h : CostLawH) : Cost.CostLaw :=
  Cost.costLaw_of_costLawF (costLawF_of_costLawH h)

/-- The refutation does not touch it: the witness `R := S` is pure `S`, so `CostLawH` never quantifies over it.
This is the one line that separates the fourth attempt from the third. -/
theorem costLawG_witness_excluded : PureS (S : Term) := .S


/-! ## 6. Why the provenance invariant cannot be carried at the `Term` level

The natural engine for a peeling classification is a conservation invariant: every non-pure subterm of every
state descends from the packet.  Write it:

    Guarded R v t  :=  ∀ s, Sub s t → ¬ PureS s → Sub R s ∨ Sub v s

It is PRESERVED -- `guarded_app` below is the whole induction, since a step only rearranges and duplicates
subterms and `PureS` is closed under application.  What fails is the START, and the reason is structural rather
than incidental: `R` is an arbitrary non-pure term, so `R` may have non-pure PROPER subterms of its own, and
those are guarded by nothing.  `guarded_fails_at_start` exhibits it with `R := S ⬝ K`, whose subterm `K` is
non-pure and contains neither `R` nor `v`.

The invariant holds at the start exactly when `R` has no proper non-pure subterm -- that is, when `R` is the
bare leaf `K` or `I`.  And there the statement stops being about routers: a reader of `K` cannot use the visitor
it is handed, which is the hollowness of §2 again.

**So the two requirements pull against each other.**  Opacity wants the reader ATOMIC; faithfulness wants it to
be a READER.  `Term` has no atoms -- it is `S`, `K`, `I` and application -- so every surrogate is either
confusable with the host's own material (anything pure `S`, which killed `CostLawG`) or not a reader at all
(`K`, `I`, which hollow out `CostLawF`).  That is the common cause of all four failed statements on this line:
each tried to express a fresh opaque atom inside a type that has none.  The sweeps' `R` is a FREE VARIABLE in a
tracer, not a term, and that is why they measure the right thing and no `Term`-level statement has.

The consequence for the goal: the classification must be carried where origins already live -- the labelled
calculus, whose `lift o` tags every leaf with where it came from (`startR` labels `α` with `0` and the visitor
with `2`).  The second guard of the goal applies with full force: the join back to `Term` has to be designed
first, because the labelled notion is the only one in which "descends from the packet" is even expressible. -/

/-- `PureS` is structurally decidable, so the case split in `guarded_app` need not be classical.  Without this
the gate rejects the file: `by_cases` on an undecidable `Prop` pulls in `Classical.choice`. -/
instance decPureS : ∀ t : Term, Decidable (PureS t)
  | .S => isTrue .S
  | .K => isFalse PureS.not_K
  | .I => isFalse PureS.not_I
  | .app f x =>
    match decPureS f, decPureS x with
    | isTrue hf, isTrue hx => isTrue (.app hf hx)
    | isFalse hf, _ => isFalse (fun h => hf h.app_inv.1)
    | _, isFalse hx => isFalse (fun h => hx h.app_inv.2)

/-- Every non-pure subterm descends from the packet. -/
def Guarded (R v t : Term) : Prop :=
  ∀ s, HnfB0.Sub s t → ¬ PureS s → HnfB0.Sub R s ∨ HnfB0.Sub v s

/-- Subterm inversion at an application. -/
theorem sub_app_inv {s f x : Term} (h : HnfB0.Sub s (f ⬝ x)) :
    s = f ⬝ x ∨ HnfB0.Sub s f ∨ HnfB0.Sub s x := by
  cases h with
  | refl => exact .inl rfl
  | left x h => exact .inr (.inl h)
  | right f h => exact .inr (.inr h)

/-- A pure-S term guards vacuously: all of its subterms are pure. -/
theorem guarded_pureS {R v t : Term} (ht : PureS t) : Guarded R v t :=
  fun _ hs hnp => absurd (pureS_of_sub hs ht) (by simpa using hnp)

/-- **The invariant is preserved by application**, which is the whole of the step induction: a step rearranges
and duplicates subterms and builds new ones only by application. -/
theorem guarded_app {R v f x : Term} (hf : Guarded R v f) (hx : Guarded R v x) :
    Guarded R v (f ⬝ x) := by
  intro s hs hnp
  rcases sub_app_inv hs with rfl | h | h
  · by_cases hpf : PureS f
    · by_cases hpx : PureS x
      · exact absurd (PureS.app hpf hpx) hnp
      · rcases hx x (.refl x) hpx with h' | h'
        · exact .inl (.right _ h')
        · exact .inr (.right _ h')
    · rcases hf f (.refl f) hpf with h' | h'
      · exact .inl (.left _ h')
      · exact .inr (.left _ h')
  · exact hf s h hnp
  · exact hx s h hnp

/-- **But the start does not satisfy it.**  With `R := S ⬝ K` -- non-pure, so a legitimate reader for
`CostLawH` -- the subterm `K` of `R` is non-pure and contains neither `R` nor `v`. -/
theorem guarded_fails_at_start (v : Term) (hv : ¬ HnfB0.Sub v K) :
    ¬ Guarded (S ⬝ K) v (S ⬝ K) := by
  intro h
  rcases h K (.right _ (.refl K)) PureS.not_K with h' | h'
  · cases h'
  · exact hv h'

/-- and the obstruction is exactly that `R` has a proper non-pure subterm: a bare `K` has none. -/
theorem guarded_K {v : Term} : Guarded K v K := by
  intro s hs _
  cases hs
  exact .inl (.refl _)

end RouterProvenance
