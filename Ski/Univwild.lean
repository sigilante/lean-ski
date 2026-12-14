import Ski.Ifix
import Ski.Unquote
import Ski.ParityStack
open Term HnfS

/-!
# Univwild: universality forces uncertifiable terms, at fixed conventions

**The question is open in both directions.**  Nothing here says that pure `S` is universal, and nothing says it is
not.  This module proves the implication "if some package witnesses universality, then eternity is not recursively
enumerable and every sound certificate system for it misses some pure-S term", and its contrapositive.

## Conventions

* **System.**  Closed pure-S terms (`PureS`) under the head run `Hd` of `ParityStack`: `step?` (normal order, one
  leftmost-outermost contraction), taken only while the head is `S`.  On a pure-S term every step is an `S`-step,
  the run stops exactly at weak head normal forms (`S`, `S a`, `S a b`; by `whnf_iff_step?_none`, not restated here), and `Hd n t v` says `v` is the `n`-th term
  of the run.  Reading the run as the iterate `Fⁿ t` of a head step `F` that is the identity on normal forms, "a
  letter occurs in `ω (Fⁿ t)` for some `n`" is `Fire ω a t` below.
* **Observer.**  A package's observer is RATIONAL: a deterministic bottom-up tree automaton `TreeAut α` (finitely
  many states `Fin N`, a state for each leaf `S`, `K`, `I`, a binary transition for application, and an output map
  `Fin N → α`); `ω v = out (eval v)`, so the preimage of each letter is a rational tree language.  The alphabet is
  the image of `out`, finite since `Fin N` is.  On the runs of pure-`S` terms the leaf states for `K` and `I` are never read.  `a : α` is the designated letter.  The class is REQUIRED: with an
  unrestricted observer `∃ p, p.Witnesses` is trivial (embed the instance injectively into normal forms and let the
  observer decide `Halts`).  The theorems below about a fixed `ω` (`Fire`, `Eternal`, `SoundCert`) hold for every
  function `ω`; for packages they are stated with the rational observer `p.ω`.  The class is not used in the
  proofs; it matters for the half not proved here (`Fire` is `Σ⁰₁`) and for what `∃ p, p.Witnesses` means.
* **Computability is the library's own model.**  Terms are coded by `quoteT` (the data encoding over `S | K | I |
  App`).  `f : Term → Term` is `Computable` when one SKI term `E` satisfies `E ⟨t⟩ ↠ ⟨f t⟩` for all `t`
  (weak reduction).  A set `A` of terms is `SemiDec` (r.e.) when one SKI term `P` satisfies: `t ∈ A` iff `P ⟨t⟩`
  reaches a weak head normal form.  Identifying these with Turing computability and recursive enumerability is the
  Church-Turing convention; it is a reading of the definitions, not a theorem of this file.
* **The halting problem.**  `H = Halts`: instances are SKI terms, `I ∈ H` iff `I` reaches a weak head normal form.
  It is `SemiDec` (`halts_semidec`); its `Σ⁰₁`-completeness is the classical theorem and is NOT formalised (the in-model analogue, every `SemiDec` set reduces to `Halts`, is `FireSemidec.halts_complete`): not
  used by these theorems (only `co_halts_not_semidec` is); carrying the contrapositive to packages over another
  `Σ⁰₁`-complete `H′` needs a `Computable` many-one reduction from `Halts` to `H′`, which is not formalised.
* **Package.**  A total `Computable` encoder `e` from instances to closed pure-S terms, a rational observer `ω` and a letter
  `a`.  It *witnesses universality* when `I ∈ H ↔ Fire ω a (e I)` for every `I`, i.e. `e` many-one reduces `H` to
  `Fire_ω`.  A term is *eternal* (for `ω`, `a`) if it does not fire.  A *sound certificate system* is a `SemiDec` set
  of terms each of which is eternal.

## Proved (no hypotheses beyond the definitions; axioms `propext`, `Quot.sound` only)

* `halts_semidec`: `H` is `SemiDec`, via the library's unquoter (`E ⟨t⟩ ↠ t`).
* `co_halts_not_semidec`: the complement of `H` is not `SemiDec` (Post's half of the theorem, by the intensional
  fixed point `Ifix.fixQ` applied to a would-be semi-decider: the diagonal is constructive).
* `semidec_comp`: `SemiDec` is closed under preimage by `Computable` maps (composition `S (K P) E`).
* `fire_hard`: a witnessing package makes `Fire_ω` many-one hard for `H`.
* `eternal_not_semidec`: a witnessing package makes the eternal terms (ALL terms, `K` and `I` included) not `SemiDec`.
* `pure_eternal_not_semidec`: the same for the eternal pure-S terms.
* `uncertifiable`: a witnessing package and a sound certificate system give an explicit pure-S term `e d` that is
  eternal and not certified (`d = fixQ (S (K P) E)`).
* `not_universal_of_certifiable`: the contrapositive: if some sound certificate system certifies every eternal pure-S
  term, no package with observer `ω` and letter `a` witnesses universality.

## Not proved here

* That `Fire_ω` is `Σ⁰₁` (run and watch), hence `Σ⁰₁`-complete, and that eternity is `Π⁰₁`-complete: this needs an SKI
  interpreter for the head run and for `ω`, and a rational observer.  Only hardness is proved, and only hardness is
  used: the consequences for certificates do not depend on the upper bound.  (The upper bound is proved in
  `Ski/FireSemidec.lean`: `fire_semidec`, `fire_complete`, `eternal_complete`.)
* That `H` is `Σ⁰₁`-complete, or any comparison with other models of computation.
* Anything about the Karp-Miller certifier beyond its being, by hypothesis, a sound certificate system.
-/

namespace Univwild
open ParityStack (Hd)

/-! ## The model of computation -/

/-- `t` reaches a weak head normal form under normal order. -/
def Halts (t : Term) : Prop := ∃ v, Eval t v

/-- `f` is computed by one SKI term on codes: `E ⟨t⟩ ↠ ⟨f t⟩`. -/
def Computable (f : Term → Term) : Prop := ∃ E : Term, ∀ t, WSteps (E ⬝ quoteT t) (quoteT (f t))

/-- `A` is semi-decided by one SKI term on codes: `t ∈ A` iff `P ⟨t⟩` halts. -/
def SemiDec (A : Term → Prop) : Prop := ∃ P : Term, ∀ t, A t ↔ Halts (P ⬝ quoteT t)

/-- Many-one reducibility by a `Computable` map. -/
def ManyOne (A B : Term → Prop) : Prop := ∃ f, Computable f ∧ ∀ t, A t ↔ B (f t)

/-- Weak head normal forms are closed under weak reduction. -/
theorem whnf_wsteps {v w : Term} (h : WSteps v w) (hv : Whnf v) : Whnf w := by
  induction h with
  | refl => exact hv
  | step h1 _ ih => exact ih (h1.par.whnf hv)

/-- Halting is invariant under weak reduction, in both directions. -/
theorem halts_iff {t u : Term} (h : WSteps t u) : Halts t ↔ Halts u := by
  constructor
  · intro ⟨v, hv⟩
    obtain ⟨w, huw, hvw⟩ := church_rosser h hv.1.weak
    have hw : Whnf w := whnf_wsteps hvw hv.2
    obtain ⟨v', hv', _⟩ := eval_back huw ⟨.refl w, hw⟩
    exact ⟨v', hv'⟩
  · intro ⟨v, hv⟩
    obtain ⟨v', hv', _⟩ := eval_back h hv
    exact ⟨v', hv'⟩

/-- **The diagonal.**  A semi-decidable set of non-halting terms misses a non-halting term, given explicitly. -/
theorem diag {A : Term → Prop} (hA : SemiDec A) (hs : ∀ t, A t → ¬ Halts t) : ∃ d, ¬ Halts d ∧ ¬ A d := by
  obtain ⟨P, hP⟩ := hA
  have key : Halts (Ifix.fixQ P) ↔ A (Ifix.fixQ P) := (halts_iff (Ifix.ifix P)).trans (hP _).symm
  have hn : ¬ A (Ifix.fixQ P) := fun ha => hs _ ha (key.2 ha)
  exact ⟨Ifix.fixQ P, fun hh => hn (key.1 hh), hn⟩

/-- `H` is semi-decidable: the unquoter `Unquote.E` (`E ⟨t⟩ ↠ t`) semi-decides it. -/
theorem halts_semidec : SemiDec Halts :=
  ⟨Unquote.E, fun t => (halts_iff (Unquote.unquote t)).symm⟩

/-- **Post's half.**  The complement of the halting problem is not semi-decidable. -/
theorem co_halts_not_semidec : ¬ SemiDec (fun t => ¬ Halts t) := fun h =>
  match diag h (fun _ ht => ht) with
  | ⟨_, h1, h2⟩ => h2 h1

/-- `S (K P) E x ↠ P (E x)`. -/
theorem compose_wsteps (P E x : Term) : WSteps (S ⬝ (K ⬝ P) ⬝ E ⬝ x) (P ⬝ (E ⬝ x)) :=
  .step (.S _ _ _) (.single (.left _ (.K _ _)))

/-- Semi-decidable sets are closed under computable preimage. -/
theorem semidec_comp {A : Term → Prop} {f : Term → Term} (hA : SemiDec A) (hf : Computable f) :
    SemiDec (fun t => A (f t)) := by
  obtain ⟨P, hP⟩ := hA
  obtain ⟨E, hE⟩ := hf
  refine ⟨S ⬝ (K ⬝ P) ⬝ E, fun t => (hP (f t)).trans ?_⟩
  exact (halts_iff ((compose_wsteps P E _).trans (.right P (hE t)))).symm

/-! ## Packages -/

/-- The designated letter occurs along the head run of `t`. -/
def Fire {α : Type} (ω : Term → α) (a : α) (t : Term) : Prop := ∃ n v, Hd n t v ∧ ω v = a

/-- `t` never fires. -/
def Eternal {α : Type} (ω : Term → α) (a : α) (t : Term) : Prop := ¬ Fire ω a t

/-- A deterministic bottom-up tree automaton over `S`, `K`, `I` and application, with output in `α`. -/
structure TreeAut (α : Type) where
  N : Nat
  qS : Fin N
  qK : Fin N
  qI : Fin N
  app : Fin N → Fin N → Fin N
  out : Fin N → α

/-- The state of a term. -/
def TreeAut.eval {α : Type} (A : TreeAut α) : Term → Fin A.N
  | .S => A.qS
  | .K => A.qK
  | .I => A.qI
  | .app f x => A.app (A.eval f) (A.eval x)

/-- The rational observer computed by `A`. -/
def TreeAut.obs {α : Type} (A : TreeAut α) (v : Term) : α := A.out (A.eval v)

/-- A package: a total computable encoder into closed pure-S terms, a rational observer (a tree automaton), a
    designated letter. -/
structure Package (α : Type) where
  e : Term → Term
  enc : Computable e
  pure : ∀ i, PureS (e i)
  aut : TreeAut α
  a : α

/-- The package's observer. -/
def Package.ω {α : Type} (p : Package α) : Term → α := p.aut.obs

/-- The package witnesses universality: `e` many-one reduces `H` to `Fire_ω`. -/
def Package.Witnesses {α : Type} (p : Package α) : Prop := ∀ i, Halts i ↔ Fire p.ω p.a (p.e i)

/-- A sound certificate system for eternity: a semi-decidable set of eternal terms. -/
def SoundCert {α : Type} (ω : Term → α) (a : α) (C : Term → Prop) : Prop :=
  SemiDec C ∧ ∀ t, C t → Eternal ω a t

/-- A witnessing package makes `Fire_ω` many-one hard for `H`. -/
theorem fire_hard {α : Type} {p : Package α} (hw : p.Witnesses) : ManyOne Halts (Fire p.ω p.a) :=
  ⟨p.e, p.enc, hw⟩

/-- **Universality forces uncertifiable terms.**  Given a witnessing package and a sound certificate system, the
    pure-S term `p.e d` with `d = fixQ (S (K P) E)` is eternal and uncertified. -/
theorem uncertifiable {α : Type} {p : Package α} (hw : p.Witnesses) {C : Term → Prop} (hC : SoundCert p.ω p.a C) :
    ∃ t, PureS t ∧ Eternal p.ω p.a t ∧ ¬ C t := by
  have hs : ∀ i, C (p.e i) → ¬ Halts i := fun i hc hh => hC.2 _ hc ((hw i).1 hh)
  obtain ⟨d, hd, hnc⟩ := diag (semidec_comp hC.1 p.enc) hs
  exact ⟨p.e d, p.pure d, fun hf => hd ((hw d).2 hf), hnc⟩

/-- A witnessing package makes the eternal terms not semi-decidable. -/
theorem eternal_not_semidec {α : Type} {p : Package α} (hw : p.Witnesses) : ¬ SemiDec (Eternal p.ω p.a) :=
  fun h => match uncertifiable hw ⟨h, fun _ ht => ht⟩ with
    | ⟨_, _, h1, h2⟩ => h2 h1

/-- A witnessing package makes the eternal pure-S terms not semi-decidable. -/
theorem pure_eternal_not_semidec {α : Type} {p : Package α} (hw : p.Witnesses) :
    ¬ SemiDec (fun t => PureS t ∧ Eternal p.ω p.a t) := fun h =>
  match uncertifiable hw ⟨h, fun _ ht => ht.2⟩ with
  | ⟨_, hp, he, hn⟩ => hn ⟨hp, he⟩

/-- **Contrapositive.**  If a sound certificate system certifies every eternal pure-S term, then no package with
    observer `ω` and letter `a` witnesses universality. -/
theorem not_universal_of_certifiable {α : Type} (ω : Term → α) (a : α) {C : Term → Prop} (hC : SoundCert ω a C)
    (hcomplete : ∀ t, PureS t → Eternal ω a t → C t) :
    ¬ ∃ p : Package α, p.ω = ω ∧ p.a = a ∧ p.Witnesses := by
  intro ⟨p, hω, ha, hw⟩
  subst hω ha
  obtain ⟨t, hp, he, hn⟩ := uncertifiable hw hC
  exact hn (hcomplete t hp he)

end Univwild
