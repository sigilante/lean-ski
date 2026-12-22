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
open SpineOrder (LTm lift stepL iterL)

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


/-! ## 7. The labelled engine, which does start

§6 is a negative method result; this is the positive one it points at.  Labels are attached to LEAVES, not
inferred from shape, so "descends from the packet" needs no subterm reasoning and no atom: it is a property of
the leaf itself.  `stepL` never creates a leaf -- every clause of it rearranges existing subterms -- so an
origin predicate is preserved, and unlike `Guarded` it HOLDS AT THE START.

One thing had to be fixed first.  `RouterEscape.labW` labels `R`'s own leaves `1`, the same origin as the
wrapper around it, so the existing labelling cannot trace the reader at all.  `labW4` below gives `R` the fresh
origin `4` and leaves every other label as it was, and `erase_startR4` is the join back to `Term`, written
before anything is proved with it rather than after. -/

/-- Every leaf of `t` has an origin satisfying `P`. -/
def OrigIn (P : Nat → Prop) : LTm → Prop
  | .lf _ o => P o
  | .ap f x => OrigIn P f ∧ OrigIn P x

theorem origIn_mono {P Q : Nat → Prop} (hpq : ∀ o, P o → Q o) : ∀ {t : LTm}, OrigIn P t → OrigIn Q t
  | .lf _ _, h => hpq _ h
  | .ap _ _, h => ⟨origIn_mono hpq h.1, origIn_mono hpq h.2⟩

/-- `lift o` puts origin `o` on every leaf. -/
theorem origIn_lift {P : Nat → Prop} {o : Nat} (ho : P o) : ∀ t : Term, OrigIn P (SpineOrder.lift o t)
  | Term.S | Term.K | Term.I => ho
  | Term.app f x => ⟨origIn_lift ho f, origIn_lift ho x⟩

/-- **Two disjoint origin predicates cannot both hold**, because every `LTm` has a leaf.  This is the
separation that `Term` could not provide: it needs no atom and no non-occurrence hypothesis. -/
theorem origIn_disjoint {P Q : Nat → Prop} (hpq : ∀ o, P o → Q o → False) :
    ∀ {t : LTm}, OrigIn P t → OrigIn Q t → False
  | .lf _ _, hp, hq => hpq _ hp hq
  | .ap _ _, hp, hq => origIn_disjoint hpq hp.1 hq.1

/-- **The engine: `stepL` never invents an origin.** -/
theorem origIn_stepL {P : Nat → Prop} : ∀ {t u : LTm}, OrigIn P t → SpineOrder.stepL t = some u →
    OrigIn P u
  | .lf _ _, _, _, h => by simp [SpineOrder.stepL] at h
  | .ap f x, u, ht, h => by
    simp only [SpineOrder.stepL] at h
    cases hf : SpineOrder.stepL f with
    | some f' =>
      rw [hf] at h
      cases h
      exact ⟨origIn_stepL ht.1 hf, ht.2⟩
    | none =>
      rw [hf] at h
      match f, ht.1 with
      | .lf .cI _, _ => cases h; exact ht.2
      | .ap (.lf .cK _) y, hfy => cases h; exact hfy.2
      | .ap (.ap (.lf .cS _) y) z, hfy =>
        cases h; exact ⟨⟨hfy.1.2, ht.2⟩, ⟨hfy.2, ht.2⟩⟩
      | .lf .cS _, _ | .lf .cK _, _ => simp at h
      | .ap (.lf .cS _) _, _ | .ap (.lf .cI _) _, _ => simp at h
      | .ap (.ap (.lf .cI _) _) _, _ | .ap (.ap (.lf .cK _) _) _, _ => simp at h
      | .ap (.ap (.ap _ _) _) _, _ => simp at h

/-- and so no origin is invented over a whole run. -/
theorem origIn_iterL {P : Nat → Prop} : ∀ (k : Nat) {t u : LTm}, OrigIn P t → SpineOrder.iterL k t = some u →
    OrigIn P u
  | 0, _, _, ht, h => by cases h; exact ht
  | k + 1, t, u, ht, h => by
    simp only [SpineOrder.iterL, Option.bind_eq_some_iff] at h
    obtain ⟨t', h1, h2⟩ := h
    exact origIn_iterL k (origIn_stepL ht h1) h2


@[simp] theorem origIn_lf {P : Nat → Prop} (c : SpineOrder.Comb) (o : Nat) :
    OrigIn P (.lf c o) ↔ P o := Iff.rfl

@[simp] theorem origIn_ap {P : Nat → Prop} (f x : LTm) :
    OrigIn P (.ap f x) ↔ (OrigIn P f ∧ OrigIn P x) := Iff.rfl

/-! ## 8. The reader gets its own origin, and the provenance law for the run -/

/-- `zz R = S ⬝ (S ⬝ S ⬝ R)` with `R`'s leaves at the fresh origin `4`. -/
def labZZ4 (R : Term) : LTm :=
  .ap (.lf .cS 1) (.ap (.ap (.lf .cS 1) (.lf .cS 1)) (lift 4 R))

/-- `hh R = zz R ⬝ (qf ⬝ zz R)`. -/
def labHH4 (R : Term) : LTm := .ap (labZZ4 R) (.ap (lift 1 ReusedLoop.qf) (labZZ4 R))

/-- `w R` with the head leaf at `3`, the wrapper at `1`, and `R` at `4`.  `RouterEscape.labW` puts `R` at `1`,
the wrapper's own origin, which is why the existing labelling cannot trace the reader at all. -/
def labW4 (R : Term) : LTm :=
  .ap (.ap (.lf .cS 3) (lift 1 (S ⬝ Cost.k0))) (.ap (.ap (.lf .cS 1) (.lf .cS 1)) (labHH4 R))

/-- the written visitor `cv (w R)`. -/
def labX4 (R : Term) : LTm :=
  .ap (.lf .cS 1) (.ap (.ap (.lf .cS 1) RouterEscape.Q1) (labW4 R))

/-- and the start term. -/
def startR4 (α R v : Term) : LTm := .ap (.ap (lift 0 α) (labX4 R)) (lift 2 (cv v))

/-- **The join back to `Term`**: the labelled start erases to the real start, so by `SpineOrder.erase_iterL`
the labelled run erases to the real run.

**THAT IS ONE DIRECTION ONLY, and the other is FALSE.**  What §11-§18 would need is the converse: that a
`Term` state headed by `R ⬝ cv v` comes from a labelled state containing `.ap (lift 4 R) (lift 2 (cv v))`.
It does not, and §4 of this file refutes it.  At `α := S ⬝ S`, `R := S`, `v := K`, one `stepL` from
`startR4` gives `.ap (.ap (.lf .cS 0) (lift 2 (cv K))) (.ap (labX4 S) (lift 2 (cv K)))`, which ERASES to
`on (S ⬝ cv K) [cv (w S) ⬝ cv K]` -- the `Term` target -- while no subterm of it is
`.ap (lift 4 S) (lift 2 (cv K))`: that head `S` carries origin `0`, the host's, not `4`.  So "non-occurrence
is not opacity" returns one level up, and the theorems of §11-§18 have a hypothesis STRICTLY STRONGER than
the event the cost law is about.  This is a third open piece beside the two named in §14 and §18, and it is
the one that stands between this module and `CostLawH`. -/
theorem erase_startR4 (α R v : Term) : (startR4 α R v).erase = α ⬝ cv (Cost.w R) ⬝ cv v := by
  simp [startR4, labX4, labW4, labHH4, labZZ4, RouterEscape.Q1, LTm.erase, SpineOrder.erase_lift,
    cv, Launch.T3, Cost.w, Cost.hh, Cost.zz, SpineOrder.Comb.toTerm]

/-- every origin in the start is at most `4`. -/
theorem origIn_startR4 (α R v : Term) : OrigIn (· ≤ 4) (startR4 α R v) := by
  simp only [startR4, labX4, labW4, labHH4, labZZ4, RouterEscape.Q1, origIn_lf, origIn_ap]
  repeat' first
    | exact (by decide : (0:Nat) ≤ 4)
    | exact (by decide : (1:Nat) ≤ 4)
    | exact (by decide : (2:Nat) ≤ 4)
    | exact (by decide : (3:Nat) ≤ 4)
    | exact (by decide : (4:Nat) ≤ 4)
    | exact origIn_lift (by decide) _
    | constructor

/-- **No origin is invented over the run**: the engine that §6 shows cannot be built at the `Term` level. -/
theorem run_origins {α R v : Term} (k : Nat) {s : LTm}
    (h : SpineOrder.iterL k (startR4 α R v) = some s) : OrigIn (· ≤ 4) s :=
  origIn_iterL k (origIn_startR4 α R v) h

/-- The host's material carries origin `0`. -/
theorem host_origin (α : Term) : OrigIn (· = 0) (lift 0 α) :=
  origIn_lift (P := (· = 0)) (o := 0) rfl α

/-- The reader's material carries origin `4`. -/
theorem reader_origin (R : Term) : OrigIn (· = 4) (lift 4 R) :=
  origIn_lift (P := (· = 4)) (o := 4) rfl R

/-- A subterm inherits an origin predicate. -/
theorem origIn_sub {P : Nat → Prop} : ∀ {u t : LTm}, RouterEscape.Sub u t → OrigIn P t → OrigIn P u
  | _, _, .refl _, h => h
  | _, _, .left hs, h => origIn_sub hs h.1
  | _, _, .right hs, h => origIn_sub hs h.2

/-- **THE PROVENANCE LAW, base case: the host cannot forge the reader.**  In the run of
`α ⬝ cv (w R) ⬝ cv v`, no subterm of any state that is built entirely from the host's own material is the
reader -- for EVERY `α` and `R`, with no freshness hypothesis and no restriction on `R`, because origins ride
on the leaves instead of being inferred from shape.  This is precisely the statement §6 proves unreachable at
the `Term` level, and the contrast is the point: there it needed `R` to have no proper non-pure subterm, here
it needs nothing. -/
theorem host_cannot_forge_reader {α R v : Term} (k : Nat) {s u : LTm}
    (_h : SpineOrder.iterL k (startR4 α R v) = some s)
    (hsub : RouterEscape.Sub u s) (h0 : OrigIn (· = 0) u) : u ≠ lift 4 R := by
  intro he
  subst he
  exact origIn_disjoint (fun o h1 h2 => by omega) h0 (reader_origin R)

/-- and the separation in the form the classification will use. -/
theorem host_ne_reader (α R : Term) : lift 0 α ≠ lift 4 R := by
  intro he
  exact origIn_disjoint (fun o h1 h2 => by omega) (he ▸ host_origin α) (reader_origin R)


/-! ## 9. The peeling event, and the base case of its enumeration

The event the classification must enumerate is READER MATERIAL APPLIED TO NON-READER MATERIAL: a node `A ⬝ B`
with every leaf of `A` at origin `4` and some leaf of `B` elsewhere.  `NoApp4` says a state has no such node.

`noApp4_startR4` is the base case: THE START HAS NONE, because `R` occurs there only as the ARGUMENT of
`S ⬝ S ⬝ R`, inside each copy of `zz R`, and never in function position.  So the run's first violation is
created by a step, and that step is the peeling. -/

/-- No node applies reader material to non-reader material. -/
def NoApp4 : LTm → Prop
  | .lf _ _ => True
  | .ap f x => NoApp4 f ∧ NoApp4 x ∧ ¬ (OrigIn (· = 4) f ∧ ¬ OrigIn (· = 4) x)

/-- A leaf is reader material only at origin `4`. -/
theorem not_origIn4_lf {c : SpineOrder.Comb} {o : Nat} (ho : o ≠ 4) : ¬ OrigIn (· = 4) (.lf c o) :=
  fun h => ho h

/-- A block at any origin but `4` carries no reader material. -/
theorem not_origIn4_lift {o : Nat} (ho : o ≠ 4) (t : Term) : ¬ OrigIn (· = 4) (lift o t) := fun h =>
  origIn_disjoint (P := (· = 4)) (Q := (· = o)) (fun _ h1 h2 => ho (h2 ▸ h1)) h
    (origIn_lift (P := (· = o)) (o := o) rfl t)

/-- and a node is reader material only if its function part is. -/
theorem not_origIn4_ap {f x : LTm} (hf : ¬ OrigIn (· = 4) f) : ¬ OrigIn (· = 4) (.ap f x) :=
  fun h => hf h.1

/-- The first way a node fails to be a peeling: its function part is not reader material. -/
theorem noApp4_ap_of_not4 {f x : LTm} (hf : NoApp4 f) (hx : NoApp4 x) (h4 : ¬ OrigIn (· = 4) f) :
    NoApp4 (.ap f x) := ⟨hf, hx, fun h => h4 h.1⟩

/-- and the second: BOTH parts are reader material, as inside `lift 4 R` itself. -/
theorem noApp4_ap_of_both {f x : LTm} (hf : NoApp4 f) (hx : NoApp4 x) (h4 : OrigIn (· = 4) x) :
    NoApp4 (.ap f x) := ⟨hf, hx, fun h => h.2 h4⟩

/-- A uniformly-labelled block never peels, by one case or the other. -/
theorem noApp4_lift (o : Nat) : ∀ t : Term, NoApp4 (lift o t)
  | Term.S | Term.K | Term.I => trivial
  | Term.app f x => by
    by_cases ho : o = 4
    · exact noApp4_ap_of_both (noApp4_lift o f) (noApp4_lift o x)
        (origIn_lift (P := (· = 4)) (o := o) (show (o = 4) by simp [ho]) x)
    · exact noApp4_ap_of_not4 (noApp4_lift o f) (noApp4_lift o x) (not_origIn4_lift ho f)

theorem not_origIn4_labZZ4 (R : Term) : ¬ OrigIn (· = 4) (labZZ4 R) :=
  not_origIn4_ap (not_origIn4_lf (by decide))

/-- `zz R`: `R` is the ARGUMENT under `S ⬝ S`, so nothing here peels. -/
theorem noApp4_labZZ4 (R : Term) : NoApp4 (labZZ4 R) :=
  have n2 : NoApp4 (.ap (.lf .cS 1) (.lf (c := .cS) 1)) :=
    noApp4_ap_of_not4 trivial trivial (not_origIn4_lf (by decide))
  have n3 : NoApp4 (.ap (.ap (.lf .cS 1) (.lf (c := .cS) 1)) (lift 4 R)) :=
    noApp4_ap_of_not4 n2 (noApp4_lift 4 R) (not_origIn4_ap (not_origIn4_lf (by decide)))
  noApp4_ap_of_not4 trivial n3 (not_origIn4_lf (by decide))

theorem noApp4_labHH4 (R : Term) : NoApp4 (labHH4 R) :=
  have a : NoApp4 (.ap (lift 1 ReusedLoop.qf) (labZZ4 R)) :=
    noApp4_ap_of_not4 (noApp4_lift 1 _) (noApp4_labZZ4 R) (not_origIn4_lift (by decide) _)
  noApp4_ap_of_not4 (noApp4_labZZ4 R) a (not_origIn4_labZZ4 R)

theorem noApp4_labW4 (R : Term) : NoApp4 (labW4 R) :=
  have b : NoApp4 (.ap (.lf .cS 3) (lift 1 (S ⬝ Cost.k0))) :=
    noApp4_ap_of_not4 trivial (noApp4_lift 1 _) (not_origIn4_lf (by decide))
  have n2 : NoApp4 (.ap (.lf .cS 1) (.lf (c := .cS) 1)) :=
    noApp4_ap_of_not4 trivial trivial (not_origIn4_lf (by decide))
  have c : NoApp4 (.ap (.ap (.lf .cS 1) (.lf (c := .cS) 1)) (labHH4 R)) :=
    noApp4_ap_of_not4 n2 (noApp4_labHH4 R) (not_origIn4_ap (not_origIn4_lf (by decide)))
  noApp4_ap_of_not4 b c (not_origIn4_ap (not_origIn4_lf (by decide)))

theorem noApp4_labX4 (R : Term) : NoApp4 (labX4 R) :=
  have d : NoApp4 (.ap (.lf .cS 1) RouterEscape.Q1) :=
    noApp4_ap_of_not4 trivial (noApp4_lift 1 (S ⬝ (S ⬝ S))) (not_origIn4_lf (by decide))
  have e : NoApp4 (.ap (.ap (.lf .cS 1) RouterEscape.Q1) (labW4 R)) :=
    noApp4_ap_of_not4 d (noApp4_labW4 R) (not_origIn4_ap (not_origIn4_lf (by decide)))
  noApp4_ap_of_not4 trivial e (not_origIn4_lf (by decide))

/-- **The base case of the enumeration: the start peels nothing.** -/
theorem noApp4_startR4 (α R v : Term) : NoApp4 (startR4 α R v) :=
  have g : NoApp4 (.ap (lift 0 α) (labX4 R)) :=
    noApp4_ap_of_not4 (noApp4_lift 0 α) (noApp4_labX4 R) (not_origIn4_lift (by decide) α)
  noApp4_ap_of_not4 g (noApp4_lift 2 (cv v)) (not_origIn4_ap (not_origIn4_lift (by decide) α))


/-! ## 10. Which clause peels: only `S`, and only one way

With the base case in hand the classification reduces to a single step.  `stepL`'s recursive clause builds `.ap f' x`, which is why §19 is needed; of its three FIRING clauses,
the two that discard cannot peel: the `I`-clause returns the argument and the `K`-clause returns a subterm of
the function, both already free of peelings.  Only the `S`-clause builds new nodes, and `peel_from_S` says what
a peeling built there must look like -- reader material in the `y`- or `z`-slot meeting the argument.

`S ⬝ S ⬝ R ⬝ A →¹ S ⬝ A ⬝ (R ⬝ A)` is that event with `R` in the `z`-slot, and it is `zz R`'s own redex: one of
`INTERFACES.md`'s four shapes, the 8-step one.  So the enumeration bottoms out where the interface sheet says
it should, which is the first independent corroboration that the four-shape list is the right list. -/

/-- Reader material is decidable, so the case splits below need no choice. -/
instance decOrigIn4 : ∀ t : LTm, Decidable (OrigIn (· = 4) t)
  | .lf _ o => inferInstanceAs (Decidable (o = 4))
  | .ap f x =>
    have := decOrigIn4 f
    have := decOrigIn4 x
    inferInstanceAs (Decidable (OrigIn (· = 4) f ∧ OrigIn (· = 4) x))

/-- The `I`-clause returns the argument, which already had no peeling. -/
theorem noApp4_of_I {o : Nat} {x : LTm} (h : NoApp4 (.ap (.lf .cI o) x)) : NoApp4 x := h.2.1

/-- The `K`-clause returns a subterm of the function, which already had no peeling. -/
theorem noApp4_of_K {o : Nat} {y x : LTm} (h : NoApp4 (.ap (.ap (.lf .cK o) y) x)) :
    NoApp4 y := h.1.2.1

/-- **Only the `S`-clause can peel, and a peeling built there is reader material from the `y`- or `z`-slot
meeting the argument.**  This is the creation step of the enumeration. -/
theorem peel_from_S {o : Nat} {y z x : LTm}
    (h : NoApp4 (.ap (.ap (.ap (.lf .cS o) y) z) x))
    (hu : ¬ NoApp4 (.ap (.ap y x) (.ap z x))) :
    (¬ OrigIn (· = 4) x ∧ (OrigIn (· = 4) y ∨ OrigIn (· = 4) z)) ∨
      (OrigIn (· = 4) y ∧ OrigIn (· = 4) x ∧ ¬ OrigIn (· = 4) z) := by
  have hy : NoApp4 y := h.1.1.2.1
  have hz : NoApp4 z := h.1.2.1
  have hx : NoApp4 x := h.2.1
  by_cases h4x : OrigIn (· = 4) x
  · right
    by_cases h4y : OrigIn (· = 4) y
    · by_cases h4z : OrigIn (· = 4) z
      · exact absurd ⟨⟨hy, hx, fun k => k.2 h4x⟩, ⟨hz, hx, fun k => k.2 h4x⟩,
          fun k => k.2 ⟨h4z, h4x⟩⟩ hu
      · exact ⟨h4y, h4x, h4z⟩
    · exact absurd ⟨⟨hy, hx, fun k => k.2 h4x⟩, ⟨hz, hx, fun k => k.2 h4x⟩,
        fun k => h4y k.1.1⟩ hu
  · refine .inl ⟨h4x, ?_⟩
    by_cases h4y : OrigIn (· = 4) y
    · exact .inl h4y
    · by_cases h4z : OrigIn (· = 4) z
      · exact .inr h4z
      · exact absurd ⟨⟨hy, hx, fun k => h4y k.1⟩, ⟨hz, hx, fun k => h4z k.1⟩,
          fun k => h4y k.1.1⟩ hu


/-! ## 11. The bridge: reaching the reader IS a peeling

The classification is about peelings; the goal is about reaching `R ⬝ cv v`.  These lemmas join the two.  The
target node has reader material on the left and the loop's visitor -- origin `2` -- on the right, so it IS a
peeling, and `NoApp4` is hereditary, so a state containing it has none. -/

/-- `NoApp4` is hereditary: no subterm of a peeling-free state peels. -/
theorem noApp4_sub : ∀ {u t : LTm}, RouterEscape.Sub u t → NoApp4 t → NoApp4 u
  | _, _, .refl _, h => h
  | _, _, .left hs, h => noApp4_sub hs h.1
  | _, _, .right hs, h => noApp4_sub hs h.2.1

/-- **The target node is a peeling.**  Reader material on the left, the loop's visitor at origin `2` on the
right -- which is not reader material, so this is exactly the forbidden node. -/
theorem node_peels (R v : Term) : ¬ NoApp4 (.ap (lift 4 R) (lift 2 (cv v))) :=
  fun h => h.2.2 ⟨reader_origin R, not_origIn4_lift (by decide) (cv v)⟩

/-- **So any state containing the reader applied to the visitor has peeled.**  With `noApp4_startR4` this says
the run cannot reach the target without a peeling step somewhere between, and `peel_from_S` says what that step
must have been. -/
theorem target_peels {R v : Term} {s : LTm}
    (hsub : RouterEscape.Sub (.ap (lift 4 R) (lift 2 (cv v))) s) : ¬ NoApp4 s :=
  fun h => node_peels R v (noApp4_sub hsub h)

/-- and in particular the start cannot contain it -- the `k = 0` base case the earlier attempts kept missing. -/
theorem start_lacks_target (α R v : Term) :
    ¬ RouterEscape.Sub (.ap (lift 4 R) (lift 2 (cv v))) (startR4 α R v) :=
  fun hsub => target_peels hsub (noApp4_startR4 α R v)


/-! ## 12. The classification, over a run

Base case, creation step and bridge assemble into the goal's object: reaching the reader applied to the visitor
forces an earlier step that peeled, and `peel_from_S` says what such a step is. -/

/-- Peelings are decidable, so the minimality argument needs no choice. -/
instance decNoApp4 : ∀ t : LTm, Decidable (NoApp4 t)
  | .lf _ _ => inferInstanceAs (Decidable True)
  | .ap f x =>
    have := decNoApp4 f
    have := decNoApp4 x
    inferInstanceAs (Decidable (NoApp4 f ∧ NoApp4 x ∧ ¬ (OrigIn (· = 4) f ∧ ¬ OrigIn (· = 4) x)))

/-- **A run that ends peeled has a FIRST peeling step.** -/
theorem first_peel : ∀ (k : Nat) {t0 s : LTm}, SpineOrder.iterL k t0 = some s → NoApp4 t0 → ¬ NoApp4 s →
    ∃ (j : Nat) (a b : LTm), j < k ∧ SpineOrder.iterL j t0 = some a ∧ SpineOrder.stepL a = some b ∧
      NoApp4 a ∧ ¬ NoApp4 b
  | 0, _, _, h, h0, hs => by cases h; exact absurd h0 hs
  | k + 1, t0, s, h, h0, hs => by
    simp only [SpineOrder.iterL, Option.bind_eq_some_iff] at h
    obtain ⟨t1, h1, h2⟩ := h
    by_cases hn : NoApp4 t1
    · obtain ⟨j, a, b, hj, ha, hb, hna, hnb⟩ := first_peel k h2 hn hs
      refine ⟨j + 1, a, b, Nat.succ_lt_succ hj, ?_, hb, hna, hnb⟩
      simp only [SpineOrder.iterL, Option.bind_eq_some_iff]
      exact ⟨t1, h1, ha⟩
    · exact ⟨0, t0, t1, Nat.succ_pos k, rfl, h1, h0, hn⟩

/-- **THE CLASSIFICATION, over a run.**  If any state of the run of `α ⬝ cv (w R) ⬝ cv v` contains the reader
applied to the loop's visitor, then some STRICTLY EARLIER state takes the step that first exposes the reader --
and `peel_from_S` says that step fires an `S`-redex with reader material in its `y`- or `z`-slot and the
visitor as the argument, `noApp4_of_I` and `noApp4_of_K` saying the discarding clauses cannot do it.

This is the goal's object.  What it does NOT yet do is name WHICH of the four shapes: it localises the peeling
to one step and one clause, and the step from there to the four shapes of `INTERFACES.md` is the enumeration of
how `R` arrives in a `y`- or `z`-slot, which remains open.  `S ⬝ S ⬝ R ⬝ A` is the `z`-slot case and is `zz R`'s
own redex, the 8-step shape. -/
theorem reader_forces_peel (α R v : Term) (k : Nat) {s : LTm}
    (h : SpineOrder.iterL k (startR4 α R v) = some s)
    (hsub : RouterEscape.Sub (.ap (lift 4 R) (lift 2 (cv v))) s) :
    ∃ (j : Nat) (a b : LTm), j < k ∧ SpineOrder.iterL j (startR4 α R v) = some a ∧
      SpineOrder.stepL a = some b ∧ NoApp4 a ∧ ¬ NoApp4 b :=
  first_peel k h (noApp4_startR4 α R v) (target_peels hsub)


/-! ## 13. Naming the z-slot case: it is `zz R`'s own redex

`peel_from_S` leaves two slots open.  This section identifies the `z`-slot one with a named shape, which is the
first of the four to be pinned down rather than listed.

In the start, `R` sits as the `z`-slot of `S ⬝ S ⬝ R` inside each copy of `zz R` -- that is the only place it
occurs.  Firing that redex against an argument is `zz_peels`, and against the loop's visitor it produces the
goal's target node verbatim (`zz_peels_to_target`).  `erase_zz_inner` is the join: the redex erases to
`S ⬝ S ⬝ R ⬝ A`, which is `Cost.zz R`'s body, `INTERFACES.md`'s 8-step shape. -/

/-- The node `S ⬝ S ⬝ R` inside `labZZ4 R` -- the only place `R` occurs in the start. -/
def zz_inner (R : Term) : LTm := .ap (.ap (.lf .cS 1) (.lf .cS 1)) (lift 4 R)

/-- it really is the node inside `labZZ4`. -/
theorem labZZ4_eq (R : Term) : labZZ4 R = .ap (.lf .cS 1) (zz_inner R) := rfl

/-- **Firing it is the peeling**: the reader meets the argument, in the `z`-slot case of `peel_from_S`. -/
theorem zz_peels (R : Term) (x : LTm) :
    SpineOrder.stepL (.ap (zz_inner R) x) = some (.ap (.ap (.lf .cS 1) x) (.ap (lift 4 R) x)) := rfl

/-- **and against the loop's visitor it produces the goal's target node verbatim.** -/
theorem zz_peels_to_target (R v : Term) :
    SpineOrder.stepL (.ap (zz_inner R) (lift 2 (cv v)))
      = some (.ap (.ap (.lf .cS 1) (lift 2 (cv v))) (.ap (lift 4 R) (lift 2 (cv v)))) := rfl

/-- The reduct contains the target, so this step alone takes the run from peeling-free to peeled. -/
theorem zz_reduct_peels (R v : Term) :
    ¬ NoApp4 (.ap (.ap (.lf .cS 1) (lift 2 (cv v))) (.ap (lift 4 R) (lift 2 (cv v)))) :=
  target_peels (.right (.refl _))

/-- **The join**: the redex erases to `S ⬝ S ⬝ R ⬝ A`, the body of `Cost.zz R` -- `INTERFACES.md`'s 8-step
shape.  So the `z`-slot case of the classification is that shape and not some fifth thing. -/
theorem erase_zz_inner (R : Term) (x : LTm) :
    (.ap (zz_inner R) x : LTm).erase = S ⬝ S ⬝ R ⬝ x.erase := by
  simp [zz_inner, LTm.erase, SpineOrder.erase_lift, SpineOrder.Comb.toTerm]

/-- and `Cost.zz R` is built from exactly that body. -/
theorem zz_body (R : Term) : Cost.zz R = S ⬝ (S ⬝ S ⬝ R) := rfl


/-! ## 14. The y-slot case, and why it is probably vacuous -- NOT PROVED

What is left of the enumeration is the other half of `peel_from_S`: a peeling with reader material in the
`y`-slot, from a redex `S ⬝ (lift 4 R) ⬝ z ⬝ x`.  There is an argument that this cannot be the FIRST peeling,
and it is recorded here as an argument and nothing more.

For that redex to exist, the node `.ap (.lf .cS o) (lift 4 R)` -- a BARE LEAF applied to reader material --
must exist.  The start does not contain one: there `lift 4 R` occurs only as the argument of `zz_inner R`,
whose function part is `.ap (.lf .cS 1) (.lf .cS 1)`, not a leaf.  And `stepL` builds new nodes only as
`.ap y x` and `.ap z x`, so to build it the reader would have to be the ARGUMENT `x` of an `S`-redex -- that
is, `lift 4 R` would have to be a spine ITEM of the state.

But the reader leaves its wrapper only by being applied: firing `S ⬝ S ⬝ R ⬝ A` yields `S ⬝ A ⬝ (R ⬝ A)`, in
which `R` is already applied to `A`.  That step IS a peeling (`zz_peels`).  So before the first peeling the
reader is never a bare spine item, no leaf-applied-to-reader node is ever built, and the `y`-slot case cannot
arise first.  If that holds, THE FIRST PEELING IS ALWAYS `zz R`'s REDEX, and the enumeration closes with one
shape rather than four.

**This is not proved.**  It needs an invariant saying the wrapper stays intact -- that every reader block in
every state before the first peeling sits as the argument of a `zz_inner` node -- of the same size as §9, and
with one real subtlety: when `R` is itself a leaf (`R = K` is a legitimate reader for `CostLawH`), reader
material is a leaf too, so the invariant cannot be stated by a structural recursion that assumes reader blocks
are applications.  Until it is proved, `peel_from_S`'s disjunction stands with both slots live. -/


/-! ## 15. Towards the y-slot exclusion: the leaf-application invariant

§14's argument needs one predicate: no node applies a NON-READER LEAF to reader material.  That is the node the
`y`-slot redex requires -- `.ap (.lf .cS o) (lift 4 R)` -- and `noLeafApp4_startR4` shows the start has none.

The qualification "non-reader" is not decoration.  Inside `lift 4 R` itself there are nodes applying a leaf to
reader material whenever `R` is an application: `R = S ⬝ S` gives `.ap (.lf .cS 4) (.lf .cS 4)`.  Those are
internal to the reader and harmless, and the origin on the leaf is exactly what tells them apart -- the same
trick that made §7 work where §6 could not. -/

/-- `t` is a leaf that is not reader material. -/
def nonReaderLeaf : LTm → Prop
  | .lf _ o => o ≠ 4
  | .ap _ _ => False

/-- No node applies a non-reader leaf to reader material. -/
def NoLeafApp4 : LTm → Prop
  | .lf _ _ => True
  | .ap f x => NoLeafApp4 f ∧ NoLeafApp4 x ∧ ¬ (nonReaderLeaf f ∧ OrigIn (· = 4) x)

/-- An application in function position is not a leaf, so the node is harmless. -/
theorem noLeafApp4_ap_of_ap {f₁ f₂ x : LTm} (hf : NoLeafApp4 (.ap f₁ f₂)) (hx : NoLeafApp4 x) :
    NoLeafApp4 (.ap (.ap f₁ f₂) x) := ⟨hf, hx, fun h => h.1⟩

/-- and a non-reader argument makes it harmless whatever the function is. -/
theorem noLeafApp4_ap_of_not4 {f x : LTm} (hf : NoLeafApp4 f) (hx : NoLeafApp4 x)
    (h4 : ¬ OrigIn (· = 4) x) : NoLeafApp4 (.ap f x) := ⟨hf, hx, fun h => h4 h.2⟩

/-- Inside a uniformly-labelled block: at origin `4` the leaves are reader material, so `nonReaderLeaf` fails;
at any other origin the arguments are not reader material. -/
theorem noLeafApp4_lift (o : Nat) : ∀ t : Term, NoLeafApp4 (lift o t)
  | Term.S | Term.K | Term.I => trivial
  | Term.app f x => by
    by_cases ho : o = 4
    · refine ⟨noLeafApp4_lift o f, noLeafApp4_lift o x, ?_⟩
      rintro ⟨hl, -⟩
      cases f with
      | S | K | I => exact hl (by simp [ho])
      | app _ _ => exact hl
    · exact noLeafApp4_ap_of_not4 (noLeafApp4_lift o f) (noLeafApp4_lift o x)
        (not_origIn4_lift ho x)

theorem noLeafApp4_zz_inner (R : Term) : NoLeafApp4 (zz_inner R) :=
  noLeafApp4_ap_of_ap
    (noLeafApp4_ap_of_not4 trivial trivial (not_origIn4_lf (by decide)))
    (noLeafApp4_lift 4 R)

theorem noLeafApp4_labZZ4 (R : Term) : NoLeafApp4 (labZZ4 R) :=
  noLeafApp4_ap_of_not4 trivial (noLeafApp4_zz_inner R)
    (not_origIn4_ap (not_origIn4_ap (not_origIn4_lf (by decide))))


theorem not_origIn4_labHH4 (R : Term) : ¬ OrigIn (· = 4) (labHH4 R) :=
  not_origIn4_ap (not_origIn4_labZZ4 R)

theorem not_origIn4_labW4 (R : Term) : ¬ OrigIn (· = 4) (labW4 R) :=
  not_origIn4_ap (not_origIn4_ap (not_origIn4_lf (by decide)))

theorem not_origIn4_labX4 (R : Term) : ¬ OrigIn (· = 4) (labX4 R) :=
  not_origIn4_ap (not_origIn4_lf (by decide))

theorem noLeafApp4_labHH4 (R : Term) : NoLeafApp4 (labHH4 R) :=
  have a : NoLeafApp4 (.ap (lift 1 ReusedLoop.qf) (labZZ4 R)) :=
    noLeafApp4_ap_of_not4 (noLeafApp4_lift 1 _) (noLeafApp4_labZZ4 R)
      (not_origIn4_labZZ4 R)
  noLeafApp4_ap_of_not4 (noLeafApp4_labZZ4 R) a
    (not_origIn4_ap (not_origIn4_lift (by decide) ReusedLoop.qf))

theorem noLeafApp4_labW4 (R : Term) : NoLeafApp4 (labW4 R) :=
  have b : NoLeafApp4 (.ap (.lf .cS 3) (lift 1 (S ⬝ Cost.k0))) :=
    noLeafApp4_ap_of_not4 trivial (noLeafApp4_lift 1 _) (not_origIn4_lift (by decide) _)
  have c : NoLeafApp4 (.ap (.ap (.lf .cS 1) (.lf (c := .cS) 1)) (labHH4 R)) :=
    noLeafApp4_ap_of_not4
      (noLeafApp4_ap_of_not4 trivial trivial (not_origIn4_lf (by decide)))
      (noLeafApp4_labHH4 R) (not_origIn4_labHH4 R)
  noLeafApp4_ap_of_not4 b c (not_origIn4_ap (not_origIn4_ap (not_origIn4_lf (by decide))))

theorem noLeafApp4_labX4 (R : Term) : NoLeafApp4 (labX4 R) :=
  have d : NoLeafApp4 (.ap (.lf .cS 1) RouterEscape.Q1) :=
    noLeafApp4_ap_of_not4 trivial (noLeafApp4_lift 1 (S ⬝ (S ⬝ S)))
      (not_origIn4_lift (by decide) _)
  have e : NoLeafApp4 (.ap (.ap (.lf .cS 1) RouterEscape.Q1) (labW4 R)) :=
    noLeafApp4_ap_of_not4 d (noLeafApp4_labW4 R) (not_origIn4_labW4 R)
  noLeafApp4_ap_of_not4 trivial e
    (not_origIn4_ap (not_origIn4_ap (not_origIn4_lf (o := 1) (by decide))))

/-- **The start applies no non-reader leaf to reader material** -- so the node the `y`-slot redex needs is
absent at the start, which is §14's base case. -/
theorem noLeafApp4_startR4 (α R v : Term) : NoLeafApp4 (startR4 α R v) :=
  have g : NoLeafApp4 (.ap (lift 0 α) (labX4 R)) :=
    noLeafApp4_ap_of_not4 (noLeafApp4_lift 0 α) (noLeafApp4_labX4 R) (not_origIn4_labX4 R)
  noLeafApp4_ap_of_not4 g (noLeafApp4_lift 2 (cv v)) (not_origIn4_lift (by decide) (cv v))


/-- **The full base case of §14**: the start neither peels nor applies a non-reader leaf to reader material.
Both halves are needed -- the first says the reader is unexposed, the second says the node the `y`-slot redex
would need is absent.  What is still missing is that the SECOND half is preserved, which needs the reader never
to be a bare spine item; §14 gives the argument and the spine machinery for it is not built here. -/
theorem start_clean (α R v : Term) :
    NoApp4 (startR4 α R v) ∧ NoLeafApp4 (startR4 α R v) :=
  ⟨noApp4_startR4 α R v, noLeafApp4_startR4 α R v⟩


/-! ## 16. The y-slot is excluded, and the peeling is the z-slot case

§15's predicate does the work directly, with no spine indices: the `y`-slot redex contains the node
`.ap (.lf .cS o) y` with `y` reader material, which is exactly what `NoLeafApp4` forbids.  So wherever
`NoLeafApp4` holds, `peel_from_S`'s disjunction collapses to ONE case -- reader material in the `z`-slot
meeting a non-reader argument, which §13 identifies as `zz R`'s redex.

The head leaf's own origin needs no hypothesis: if it were `4` the whole redex would be reader material, and
then nothing it builds is a peeling at all. -/

/-- **The `y`-slot is forbidden**: a non-reader `S` at the head cannot be applied to reader material. -/
theorem no_y_slot {o : Nat} {y z x : LTm}
    (hl : NoLeafApp4 (.ap (.ap (.ap (.lf .cS o) y) z) x)) (ho : o ≠ 4) :
    ¬ OrigIn (· = 4) y := fun h4 => hl.1.1.2.2 ⟨ho, h4⟩

/-- **So a peeling is the `z`-slot case.**  Given both invariants at the peeling state, the reader material sits
in the `z`-slot and the argument is not reader material -- the shape `S ⬝ y ⬝ R ⬝ A`, which is `zz R`'s redex
when `y` is the bare `S` leaf. -/
theorem peel_is_z_slot {o : Nat} {y z x : LTm}
    (hn : NoApp4 (.ap (.ap (.ap (.lf .cS o) y) z) x))
    (hl : NoLeafApp4 (.ap (.ap (.ap (.lf .cS o) y) z) x))
    (hu : ¬ NoApp4 (.ap (.ap y x) (.ap z x))) :
    OrigIn (· = 4) z ∧ ¬ OrigIn (· = 4) x := by
  have hy : NoApp4 y := hn.1.1.2.1
  have hz : NoApp4 z := hn.1.2.1
  have hx : NoApp4 x := hn.2.1
  by_cases ho : o = 4
  · subst ho
    have h4y : OrigIn (· = 4) y := by
      by_cases hcy : OrigIn (· = 4) y
      · exact hcy
      · exact absurd ⟨rfl, hcy⟩ hn.1.1.2.2
    have h4z : OrigIn (· = 4) z := by
      by_cases hcz : OrigIn (· = 4) z
      · exact hcz
      · exact absurd ⟨⟨rfl, h4y⟩, hcz⟩ hn.1.2.2
    have h4x : OrigIn (· = 4) x := by
      by_cases hcx : OrigIn (· = 4) x
      · exact hcx
      · exact absurd ⟨⟨⟨rfl, h4y⟩, h4z⟩, hcx⟩ hn.2.2
    exact absurd (noApp4_ap_of_both (noApp4_ap_of_both hy hx h4x)
      (noApp4_ap_of_both hz hx h4x) ⟨h4z, h4x⟩) hu
  · rcases peel_from_S hn hu with ⟨hx4, hyz⟩ | ⟨h4y, -, -⟩
    · rcases hyz with h4y | h4z
      · exact absurd h4y (no_y_slot hl ho)
      · exact ⟨h4z, hx4⟩
    · exact absurd h4y (no_y_slot hl ho)


/-! ## 17. `Wrapped`: the invariant that is actually preserved

§16 left one gap, and §15's predicate cannot close it: preservation of `NoLeafApp4` ALONE IS FALSE, because in
the recursive case a reduct can be a non-reader leaf -- `.ap (.lf .cI 1) (.lf .cS 1)` reduces to `.lf .cS 1` --
so a bad node appears the moment the argument is reader material.  Both failing cases reduce to the same
condition: the argument of the head redex must not be reader material.  `Wrapped` says exactly that, with the
two exceptions that make it true.

The three alternatives are each load-bearing.  The first is the generic case.  The second is the one legitimate
place reader material sits as an argument -- `zz_inner`, whose function is `zzPrefix`.  The THIRD is for nodes
INTERNAL to the reader: `lift 4 (S ⬝ S)` is `.ap (.lf .cS 4) (.lf .cS 4)`, whose argument is reader material and
whose function is not `zzPrefix`, so without it `Wrapped` fails inside `R` itself.  That is the same trap as
§6 and §15, met a third time.

Preservation then turns on one syntactic fact: a saturated `S`-redex has function `.ap (.ap (.lf .cS o) y) z`,
which is STRUCTURALLY NOT `zzPrefix`, and in the recursive case `f` reduces while `zzPrefix` does not. -/

/-- `S ⬝ S`: the function part of `zz_inner`, and the one place reader material may sit as an argument. -/
def zzPrefix : LTm := .ap (.lf .cS 1) (.lf (c := .cS) 1)

theorem stepL_zzPrefix : SpineOrder.stepL zzPrefix = none := rfl

theorem zz_inner_eq (R : Term) : zz_inner R = .ap zzPrefix (lift 4 R) := rfl

/-- Reader material appears as an argument only under `zzPrefix`, or inside the reader itself. -/
def Wrapped : LTm → Prop
  | .lf _ _ => True
  | .ap f x => Wrapped f ∧ Wrapped x ∧
      (¬ OrigIn (· = 4) x ∨ f = zzPrefix ∨ OrigIn (· = 4) f)

/-- **`Wrapped` is preserved by a step.** -/
theorem wrapped_stepL : ∀ {t u : LTm}, Wrapped t → SpineOrder.stepL t = some u → Wrapped u
  | .lf _ _, _, _, h => by simp [SpineOrder.stepL] at h
  | .ap f x, u, ht, h => by
    simp only [SpineOrder.stepL] at h
    cases hf : SpineOrder.stepL f with
    | some f' =>
      rw [hf] at h
      cases h
      have hne : f ≠ zzPrefix := by
        intro he; rw [he, stepL_zzPrefix] at hf; cases hf
      refine ⟨wrapped_stepL ht.1 hf, ht.2.1, ?_⟩
      rcases ht.2.2 with h1 | h2 | h3
      · exact .inl h1
      · exact absurd h2 hne
      · exact .inr (.inr (origIn_stepL h3 hf))
    | none =>
      rw [hf] at h
      match f, ht.1 with
      | .lf .cI _, _ => cases h; exact ht.2.1
      | .ap (.lf .cK _) y, hfy => cases h; exact hfy.2.1
      | .ap (.ap (.lf .cS o) y) z, hfy =>
        cases h
        have hne : (.ap (.ap (.lf .cS o) y) z : LTm) ≠ zzPrefix := by
          intro he; cases he
        have hy : Wrapped y := hfy.1.2.1
        have hz : Wrapped z := hfy.2.1
        have hx : Wrapped x := ht.2.1
        rcases ht.2.2 with h1 | h2 | h3
        · exact ⟨⟨hy, hx, .inl h1⟩, ⟨hz, hx, .inl h1⟩, .inl (fun k => h1 k.2)⟩
        · exact absurd h2 hne
        · refine ⟨⟨hy, hx, .inr (.inr h3.1.2)⟩, ⟨hz, hx, .inr (.inr h3.2)⟩, ?_⟩
          by_cases h4x : OrigIn (· = 4) x
          · exact .inr (.inr ⟨h3.1.2, h4x⟩)
          · exact .inl (fun k => h4x k.2)
      | .lf .cS _, _ | .lf .cK _, _ => simp at h
      | .ap (.lf .cS _) _, _ | .ap (.lf .cI _) _, _ => simp at h
      | .ap (.ap (.lf .cI _) _) _, _ | .ap (.ap (.lf .cK _) _) _, _ => simp at h
      | .ap (.ap (.ap _ _) _) _, _ => simp at h

/-- and so over a whole run. -/
theorem wrapped_iterL : ∀ (k : Nat) {t u : LTm}, Wrapped t → SpineOrder.iterL k t = some u → Wrapped u
  | 0, _, _, ht, h => by cases h; exact ht
  | k + 1, t, u, ht, h => by
    simp only [SpineOrder.iterL, Option.bind_eq_some_iff] at h
    obtain ⟨t', h1, h2⟩ := h
    exact wrapped_iterL k (wrapped_stepL ht h1) h2


/-- **`Wrapped` implies `NoLeafApp4`**, so §16's hypothesis follows from the preserved invariant.  A non-reader
leaf in function position is neither `zzPrefix` (an application) nor reader material (its origin is not `4`),
so the only alternative left is that the argument is not reader material. -/
theorem noLeafApp4_of_wrapped : ∀ {t : LTm}, Wrapped t → NoLeafApp4 t
  | .lf _ _, _ => trivial
  | .ap f x, h => by
    refine ⟨noLeafApp4_of_wrapped h.1, noLeafApp4_of_wrapped h.2.1, ?_⟩
    rintro ⟨hlf, h4x⟩
    rcases h.2.2 with h1 | h2 | h3
    · exact h1 h4x
    · cases f with
      | lf c o => cases h2
      | ap _ _ => exact hlf
    · cases f with
      | lf c o => exact hlf h3
      | ap _ _ => exact hlf

/-- Inside a uniformly-labelled block: at origin `4` the function is reader material, at any other origin the
argument is not. -/
theorem wrapped_lift (o : Nat) : ∀ t : Term, Wrapped (lift o t)
  | Term.S | Term.K | Term.I => trivial
  | Term.app f x => by
    by_cases ho : o = 4
    · exact ⟨wrapped_lift o f, wrapped_lift o x,
        .inr (.inr (origIn_lift (P := (· = 4)) (o := o) (show (o = 4) by simp [ho]) f))⟩
    · exact ⟨wrapped_lift o f, wrapped_lift o x, .inl (not_origIn4_lift ho x)⟩

/-- `zz_inner` is the legitimate case: its function IS `zzPrefix`. -/
theorem wrapped_zz_inner (R : Term) : Wrapped (zz_inner R) :=
  ⟨⟨trivial, trivial, .inl (not_origIn4_lf (by decide))⟩, wrapped_lift 4 R, .inr (.inl rfl)⟩

theorem wrapped_labZZ4 (R : Term) : Wrapped (labZZ4 R) :=
  ⟨trivial, wrapped_zz_inner R, .inl (not_origIn4_ap (not_origIn4_ap (not_origIn4_lf (by decide))))⟩

theorem wrapped_labHH4 (R : Term) : Wrapped (labHH4 R) :=
  have a : Wrapped (.ap (lift 1 ReusedLoop.qf) (labZZ4 R)) :=
    ⟨wrapped_lift 1 _, wrapped_labZZ4 R, .inl (not_origIn4_labZZ4 R)⟩
  ⟨wrapped_labZZ4 R, a, .inl (not_origIn4_ap (not_origIn4_lift (by decide) ReusedLoop.qf))⟩

theorem wrapped_labW4 (R : Term) : Wrapped (labW4 R) :=
  have b : Wrapped (.ap (.lf .cS 3) (lift 1 (S ⬝ Cost.k0))) :=
    ⟨trivial, wrapped_lift 1 _, .inl (not_origIn4_lift (by decide) _)⟩
  have c : Wrapped (.ap (.ap (.lf .cS 1) (.lf (c := .cS) 1)) (labHH4 R)) :=
    ⟨⟨trivial, trivial, .inl (not_origIn4_lf (by decide))⟩, wrapped_labHH4 R,
      .inl (not_origIn4_labHH4 R)⟩
  ⟨b, c, .inl (not_origIn4_ap (not_origIn4_ap (not_origIn4_lf (by decide))))⟩

theorem wrapped_labX4 (R : Term) : Wrapped (labX4 R) :=
  have d : Wrapped (.ap (.lf .cS 1) RouterEscape.Q1) :=
    ⟨trivial, wrapped_lift 1 (S ⬝ (S ⬝ S)), .inl (not_origIn4_lift (by decide) _)⟩
  have e : Wrapped (.ap (.ap (.lf .cS 1) RouterEscape.Q1) (labW4 R)) :=
    ⟨d, wrapped_labW4 R, .inl (not_origIn4_labW4 R)⟩
  ⟨trivial, e, .inl (not_origIn4_ap (not_origIn4_ap (not_origIn4_lf (o := 1) (by decide))))⟩

/-- **The start is `Wrapped`.** -/
theorem wrapped_startR4 (α R v : Term) : Wrapped (startR4 α R v) :=
  have g : Wrapped (.ap (lift 0 α) (labX4 R)) :=
    ⟨wrapped_lift 0 α, wrapped_labX4 R, .inl (not_origIn4_labX4 R)⟩
  ⟨g, wrapped_lift 2 (cv v), .inl (not_origIn4_lift (by decide) (cv v))⟩

/-- **So every state of the run is `Wrapped`, and therefore satisfies `NoLeafApp4`.**  §16's hypothesis is
discharged: the `y`-slot is excluded at every state, not merely at the start. -/
theorem run_noLeafApp4 {α R v : Term} (k : Nat) {s : LTm}
    (h : SpineOrder.iterL k (startR4 α R v) = some s) : NoLeafApp4 s :=
  noLeafApp4_of_wrapped (wrapped_iterL k (wrapped_startR4 α R v) h)


/-! ## 18. The classification, unconditional

`run_noLeafApp4` discharges §16's hypothesis at every state, so the `y`-slot exclusion holds throughout the run
and not merely at the start. -/

/-- **Reaching the reader forces a peeling step at which BOTH invariants hold.** -/
theorem reader_forces_clean_peel (α R v : Term) (k : Nat) {s : LTm}
    (h : SpineOrder.iterL k (startR4 α R v) = some s)
    (hsub : RouterEscape.Sub (.ap (lift 4 R) (lift 2 (cv v))) s) :
    ∃ (j : Nat) (a b : LTm), j < k ∧ SpineOrder.iterL j (startR4 α R v) = some a ∧
      SpineOrder.stepL a = some b ∧ NoApp4 a ∧ NoLeafApp4 a ∧ ¬ NoApp4 b := by
  obtain ⟨j, a, b, hj, ha, hb, hna, hnb⟩ := reader_forces_peel α R v k h hsub
  exact ⟨j, a, b, hj, ha, hb, hna, run_noLeafApp4 j ha, hnb⟩

/-- **and when that step fires a head `S`-redex at full arity, the reader is in the `z`-slot.**  The
`NoLeafApp4` hypothesis of `peel_is_z_slot` comes from the preserved invariant rather than being assumed.

The shape is `S ⬝ y ⬝ R' ⬝ A` with `R'` reader material and `A` not -- which `§13` identifies, when `y` is the
bare `S` leaf, as `zz R`'s own redex and `INTERFACES.md`'s 8-step shape.

**The caveat that remains**: this is about a peeling that fires the redex AT THE HEAD.  A peeling created by a
step deeper in the head spine is not excluded here, and showing the first peeling is always at the head is
one of the pieces still missing.

**And two more limits, both in the hypothesis.**  It asks the state to BE the saturated redex -- exactly
three spine arguments, nothing trailing -- so a head redex with trailing items does not match, and this does
NOT compose with `reader_forces_clean_peel` in general, whose state `a` need not have that shape.
"Unconditional" means unconditional in `α`, `R`, `v` and `j`, not in the state's arity.  And the whole chain
is about the LABELLED target node; `erase_startR4`'s docstring records why that is strictly stronger than the
`Term` event the cost law is about. -/
theorem peel_z_slot_of_run (α R v : Term) {j o : Nat} {y z x : LTm}
    (ha : SpineOrder.iterL j (startR4 α R v) = some (.ap (.ap (.ap (.lf .cS o) y) z) x))
    (hna : NoApp4 (.ap (.ap (.ap (.lf .cS o) y) z) x))
    (hnb : ¬ NoApp4 (.ap (.ap y x) (.ap z x))) :
    OrigIn (· = 4) z ∧ ¬ OrigIn (· = 4) x :=
  peel_is_z_slot hna (run_noLeafApp4 j ha) hnb


/-! ## 19. A step cannot manufacture reader material

Towards the head-position claim.  The naive form of this is FALSE: `R = K ⬝ S` makes `lift 4 R` equal to
`.ap (.lf .cK 4) (.lf .cS 4)`, so `.ap (lift 4 R) (.lf .cS 0)` steps to `.lf .cS 4`, turning a state that is not
reader material into one that is.  But that state is ITSELF a peeling, and under the two invariants the case
cannot arise -- which is why both hypotheses appear below.

With this, the recursive clause of `stepL` cannot create a peeling at the top node, which is the half of the
head-position claim that was missing. -/

/-- **Under both invariants, a step cannot turn non-reader material into reader material.** -/
theorem not_origIn4_stepL : ∀ {t u : LTm}, NoApp4 t → NoLeafApp4 t → ¬ OrigIn (· = 4) t →
    SpineOrder.stepL t = some u → ¬ OrigIn (· = 4) u
  | .lf _ _, _, _, _, _, h => by simp [SpineOrder.stepL] at h
  | .ap f x, u, hn, hl, h4, h => by
    simp only [SpineOrder.stepL] at h
    cases hf : SpineOrder.stepL f with
    | some f' =>
      rw [hf] at h
      cases h
      rintro ⟨h4f', h4x⟩
      exact not_origIn4_stepL hn.1 hl.1 (fun hc => h4 ⟨hc, h4x⟩) hf h4f'
    | none =>
      rw [hf] at h
      match f, hn, hl with
      | .lf .cI o, _, hli =>
        cases h
        intro h4x
        have ho : o = 4 := by
          by_cases hc : o = 4
          · exact hc
          · exact absurd ⟨hc, h4x⟩ hli.2.2
        exact h4 ⟨ho, h4x⟩
      | .ap (.lf .cK o) y, hnk, hlk =>
        cases h
        intro h4y
        have ho : o = 4 := by
          by_cases hc : o = 4
          · exact hc
          · exact absurd ⟨hc, h4y⟩ hlk.1.2.2
        by_cases h4x : OrigIn (· = 4) x
        · exact h4 ⟨⟨ho, h4y⟩, h4x⟩
        · exact hnk.2.2 ⟨⟨ho, h4y⟩, h4x⟩
      | .ap (.ap (.lf .cS o) y) z, _, hls =>
        cases h
        rintro ⟨⟨h4y, h4x⟩, h4z, -⟩
        have ho : o = 4 := by
          by_cases hc : o = 4
          · exact hc
          · exact absurd ⟨hc, h4y⟩ hls.1.1.2.2
        exact h4 ⟨⟨⟨ho, h4y⟩, h4z⟩, h4x⟩
      | .lf .cS _, _, _ | .lf .cK _, _, _ => simp at h
      | .ap (.lf .cS _) _, _, _ | .ap (.lf .cI _) _, _, _ => simp at h
      | .ap (.ap (.lf .cI _) _) _, _, _ | .ap (.ap (.lf .cK _) _) _, _, _ => simp at h
      | .ap (.ap (.ap _ _) _) _, _, _ => simp at h

/-- **So the recursive clause cannot peel at the top node.**  If the head reduces and the argument is not reader
material, the result is not a peeling there -- the peeling must come from an `S`-redex. -/
theorem recursive_clause_no_top_peel {f x f' : LTm}
    (hn : NoApp4 (.ap f x)) (hl : NoLeafApp4 (.ap f x))
    (hf : SpineOrder.stepL f = some f') (h4x : ¬ OrigIn (· = 4) x) :
    ¬ OrigIn (· = 4) f' :=
  not_origIn4_stepL hn.1 hl.1 (fun hc => hn.2.2 ⟨hc, h4x⟩) hf

end RouterProvenance
