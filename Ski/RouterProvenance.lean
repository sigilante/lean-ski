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

end RouterProvenance
