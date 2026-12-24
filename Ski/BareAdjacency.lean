import Ski.ParityStack

import Ski.HnfSound
import Ski.SpineOrder

/-!
# The adjacency lemma: no two adjacent spine items are the same bare argument

History: `notes/UNIV-STEP2-LOG.md` entry 92 (the question), entry 96 (checked at 7 leaves), entry 108
(the search in `notes/checks/p4/zero/trace/t42.py`: 2 056 closed terms of at most 9 leaves, four
inert arguments, written to HUNT a counterexample, no witness).  This file replaces those bounds
with a proof.

What it bears on, AND WHY THAT BEARING IS NOT CLAIMED: the escape of log entry 91, carried as part of
`notes/LAWS.md` L-Lean.RouterEnum.1 -- the deposit state `[w R, cv v, cv v]` routes if two copies of
the loop's visitor sit ADJACENT in the item list.  This file does NOT retire that escape, and the
ledger must not record it as retired on this file's strength.  The lemma speaks of two adjacent
BARE ARGUMENTS of the run; the escape's pair is two copies of `cv v`, and `cv v` is a FIRING pure-S
packet, not an inert argument (`notes/checks/p4/zero/front2.lean`, `launchT`: `cv (w R) ⬝ a ⬝ T`
goes in 5 head steps).  Its copies are therefore CREATED items, which neither
`no_adjacent_same_atom` nor even `no_origin_i_before_atom` forbids.  Log entry 96 ran two checks --
the router runs for `X` and `cv v`, and the general shape; of those, only the general shape, the one
entries 92 and 108 state, is proved here.  (Wizard, 2026-12-22, finding G3.)

**The informal lemma.**  Let `C` be a closed term and run `C a₁ ⋯ a_k` by head reduction, with the
`aᵢ` pairwise distinct INERT atoms (this program's idiom for a variable: a `K`-headed term, as in
`Ski/LazyHolder.lean`, which the head run `ParityStack.Hd` cannot fire).  Then at no state of the
run do two ADJACENT spine items both equal the same `aᵢ`.

**The sketch, and the gap it had.**  A step sends the spine `[a, b, c, r₀, …]` to
`[spine args of a …, c, b ⬝ c, r₀, …]`.  `c` and `b ⬝ c` differ (one is an application of the
other); `b ⬝ c` and `r₀` differ (a created item is an application, an inert atom is not); `r₀, r₁, …`
keep their adjacency.  THE GAP: when `a` becomes the head its OWN spine arguments enter in front of
`c`, so if `a = f ⬝ aᵢ` and `c = aᵢ`, those two land adjacent, and the ordering law
(`Ski/SpineOrder.lean`) permits it -- both items have origin `i`.

**How the gap is closed.**  By strengthening the invariant, not by case analysis.  Carry
`Inv`: along every spine at every depth `ro` is non-decreasing (`SpineOrder.Ordered`), AND it
increases STRICTLY immediately in front of a bare argument.  Then the gap case is immediate: the
item in front of `c` inside `a` has `ro a`, and `ro a ≤ ro b < ro c = i` because `b` stood directly
in front of the bare `c` in the OLD state.  The same one inequality settles the pair inside the new
node `b ⬝ c`.  The other two pairs need no strictness of their own: `(c, b ⬝ c)` because `b ⬝ c` is
an application and so never a bare argument, and `(b ⬝ c, r₀)` because `ro (b ⬝ c) = ro c` exactly
(`ro_stepA`), so whatever `(c, r₀)` had transports unchanged.  So `Inv` propagates (`Inv_stepA`),
and the strict clause is consumed only at the two pairs that touch the third item.

**What is reused from `Ski/SpineOrder.lean`.**  Its alphabet `SpineOrder.Comb` and `Comb.toTerm`
verbatim; the design of the whole file (a labelled calculus plus an erasure simulation, which is
forced because `Ski.Basic`'s `Term` has no variables and the origin of an item of a reduct is a fact
about the HISTORY of the run, not about the reduct); its `LTm.ro` as `ATm.ro`, `argsL` as `argsA`,
`lift`/`startL` as `liftA`/`startA`, `iterL` as `iterA`, and the accumulator shape of `nd_spAux` in
`adjOk_argsA`.  Its tie to the library, `SpineOrder.argsT` and `argsT_spine`, is used to state the
items as `HnfSound.spine`.  `Inv` is `SpineOrder.Ordered` with one clause added, and `Inv_stepA`
follows the shape of `Ordered_stepL`; neither is DERIVED from `SpineOrder` -- `ATm` is a different
type, since it has an atom constructor that `LTm` lacks (the very extension `SpineOrder`'s own
docstring calls for), and no translation between the two is proved here.  `Nb` is the shape of
`Adjacency.Nb`, generalised to an arbitrary element type so that it can be pushed through
`List.map`.

**The formulation.**  `ATm` is the term language over `{S, K, I} × ℕ` PLUS an inert atom `atm i` for
each `i`: a LEAF with no rule, which is what "inert" buys.  `stepA` is the `S` rule alone -- exactly
`ParityStack.Hd`'s discipline, under which a `K`-headed term at the head stalls the run, which is
what makes a `K`-headed argument inert in this program.  `erase A` maps `atm i` to the caller's
chosen argument `A i`; `erase_stepA` proves the simulation

    step? (t.erase A) = (stepA t).map (ATm.erase A)   whenever   hdS (t.erase A) = true

so the labelled machine runs in lockstep with the repo's machine at every state where `Hd` can step,
and `run_states` turns a `Hd n (C a₁ ⋯ a_k) u` into the labelled state at every `m ≤ n`, pinned to
the repo's `iter m`.

**What is proved.**
* `Inv_stepA`, `Inv_iterA`: the strengthened invariant holds at every state.  This is the lemma's
  content; everything else reads it off.
* `no_origin_i_before_atom`: at every state, nothing whose rightmost leaf comes from `aᵢ` stands
  directly in front of a bare `aᵢ`.  STRONGER than asked.
* `no_adjacent_same_atom`, `adjacency_law_hd`: the lemma about the LABELLED items, for an arbitrary
  `C : Term` (`K` and `I` admitted) and any family of `K`-headed arguments, at every state of a `Hd`
  run.  Distinctness is not a hypothesis there and is not needed: the arguments are distinct by
  LABEL.  That also means it is the `Term` statement, not this one, that rules out two adjacent
  items being the same TERM; see the bullets on `hAinj` below.
* `adjacency_lemma`: the lemma about real `Term` spines (`HnfSound.spine`), for a pure-S `C` and
  arguments `aᵢ = K ⬝ Wᵢ` pairwise distinct.  Both of those hypotheses are load-bearing; the bullets
  below say why.
* `ex_adjacency`: `adjacency_lemma` is not vacuous.  Its hypotheses hold together on a real run --
  `aᵢ = K ⬝ Sⁱ⁺¹` (`atomK_shape`, `atomK_inj`), `C = S (S S) S` (`exC_pureS`), five arguments, four
  `Hd` steps (`ex_hd`) -- and at state 3 two BARE arguments do stand side by side in the real spine
  (kernel-checked `#guard`), so there is something for the lemma to forbid.

**What is NOT proved / where a reader could be misled.**
* The invariant is carried on the LABELLED run, as in `SpineOrder`: `∃ s, s.erase A = u ∧ Inv s`
  would be vacuous, so the theorems pin `s` to the labelled run's state (`iterA m (startA C k)
  = some s`) and separately prove that this run erases to the real one.  Read the halves together.
* `no_adjacent_same_atom` says two adjacent ITEMS OF `ATm` are not the same atom.  Getting from
  there to the `Term` statement needs `erase_eq_atom`: an item that erases to `A i` IS `atm i`.
  That is FALSE in general -- `ATm.ap (.lf .cK o) w` erases to `K ⬝ w.erase`, which is some `A i` if
  the caller picked that argument -- and is why `adjacency_lemma` asks `PureS C`: then no `K` leaf
  is ever present (`kFree_startA`, `kFree_stepA`), the counterfeit cannot be built, and the `Term`
  statement is honest.  For a `C` containing `K`, only the labelled statement is available here.
* `adjacency_lemma` excludes states with `hdK v = true`, i.e. states where the run has STALLED with
  an argument at the head.  There the model and the `Term` part company: `atm i` is a leaf of `ATm`
  but `A i = K ⬝ Wᵢ` is an application, so the real spine of such a state shows `Wᵢ`, the argument's
  own interior, in front of the items (`argsA_erase` is stated with `hdAtom t = false` for exactly
  this reason).  Nothing here rules out `Wᵢ = A j` for some `j` -- a reader who wants the `Term`
  statement at a stalled state must also assume that no argument occurs inside another.  The
  LABELLED statement (`adjacency_law_hd`) holds at every state, stalled or not.
* THE COVERAGE ENDS AT THE FIRST STALL.  `stepA` has the `S` rule only, which is exactly `Hd`'s
  discipline (`Hd.step` carries `hdS t = true`), and `Hd` is the run this program means by head
  reduction (`Ski/LazyHolder.lean`).  But the repo's own `step?`/`iter` does NOT stop there: on this
  file's own example, `ParityStack.runH 5 exStart = none` while `iter 5 exStart` is `some v` --
  `step?` fires the `K` and keeps going.  Every state from the first stall on is outside every
  `Hd n`, hence outside every theorem here, and those states are not all `hdK`-headed either, so the
  `hdK v = false` side condition of `adjacency_lemma` is NOT what marks the boundary; `m ≤ n` for an
  `Hd n` run is.  Nor is extending `stepA` a matter of adding two lines: a `K` step at the head of
  `K ⬝ Wᵢ ⬝ u₁ ⬝ …` does not reduce inside an argument, it DISCARDS the item `u₁` and promotes the
  argument's interior `Wᵢ` to the head -- which `ATm` cannot even express, since `atm i` is a leaf
  with no interior.  The three `#guard`s under "The two scope limits" check this, so it is not
  prose.  (An earlier version of this bullet said such a step "would reduce INSIDE an argument".
  That was false, and it was offered as the justification for the restriction, which it is not: the
  justification is that `Hd` is the run.  Wizard, 2026-12-22, finding G1.)
* `adjacency_lemma` asks `A i = K ⬝ Wᵢ`, a `K` applied to EXACTLY ONE argument -- narrower than the
  inert idiom it cites, which is `hdK (A i) = true` (`LazyHolder.Ok.inert`), and under which
  `K ⬝ W ⬝ V` is inert too.  `adjacency_law_hd` does ask only `hdK`.  The narrowing is NECESSARY,
  not a convenience: with arguments of differing spine length the reflection `erase_eq_atom` is
  FALSE.  Take `A 1 = K ⬝ P` and `A 2 = K ⬝ P ⬝ Q`, distinct and both inert; then
  `ATm.ap (.atm 1) g` with `g.erase = Q` erases to `A 2` and is `K`-free, yet is not `atm 2` -- so a
  `Term` spine CAN counterfeit an argument out of another argument, and the labelled statement does
  not see it.  That family is `badA` below and the four `#guard`s there check every clause of the
  counterexample.  Asking every `A i` to have spine length 1 is what rules it out; a general
  `hdK`-headed version would need the extra hypothesis that no argument is another applied to more
  arguments.  (Raised as Wizard finding G2, 2026-12-22, with the guess that the narrowing was a
  convenience of the shape match; `badA` is why it is not.)
* The arguments get the distinct origins `1, …, k` in increasing order, as the lemma says; nothing
  here covers a repeated or permuted origin.  `C`'s leaves all get origin `0`.  `hAinj` asks the
  whole family `A : ℕ → Term` to be injective, not just the `k` arguments in play; for a run of `k`
  arguments that is no restriction (extend any distinct `a₁ ⋯ a_k` arbitrarily), but it is what the
  statement literally says.
* "Pairwise distinct" is a hypothesis of `adjacency_lemma` (`hAinj`) ONLY.  `adjacency_law_hd` does
  not ask it and is not stronger for that: its items are items of `ATm`, where the arguments are
  distinct by LABEL whatever `A` does.  Two adjacent items could be `atm 2` and `atm 5` with
  `A 2 = A 5`; the labelled statement says nothing against it, and the `Term` statement rules it out
  only because `hAinj` forbids `A 2 = A 5`.
* Labels are an annotation only: `stepA` never inspects one (`stepA_relab`) and a step invents none
  (`labels_stepA`), which is what lets the simulation hold and what makes "origin" the ancestor
  reading.  As in `SpineOrder`, these two do not amount to a formal ancestor statement.

No `sorry`, no `native_decide`, no `Classical`; every theorem is in the audit gate
(`Ski/Audit.lean`, allow-list `{propext, Quot.sound}`).
-/

open Term HnfS

namespace BareAdjacency

open SpineOrder (Comb)
/-! ## The labelled calculus with inert atoms -/

inductive ATm
  | lf (c : Comb) (o : Nat)
  | atm (i : Nat)
  | ap (f x : ATm)

def ATm.erase (A : Nat → Term) : ATm → Term
  | .lf c _ => c.toTerm
  | .atm i => A i
  | .ap f x => ATm.erase A f ⬝ ATm.erase A x

def ATm.ro : ATm → Nat
  | .lf _ o => o
  | .atm i => i
  | .ap _ x => x.ro

def hdOrigin : ATm → Nat
  | .lf _ o => o
  | .atm i => i
  | .ap f _ => hdOrigin f

/-- `Hd`'s step: only `S` fires. -/
def stepA : ATm → Option ATm
  | .lf _ _ => none
  | .atm _ => none
  | .ap f x =>
    match stepA f with
    | some f' => some (.ap f' x)
    | none =>
      match f with
      | .ap (.ap (.lf .cS _) y) z => some (.ap (.ap y x) (.ap z x))
      | _ => none

/-- One unfolding of `stepA` at an application. -/
theorem stepA_ap (f x : ATm) : stepA (.ap f x) =
    (match stepA f with
     | some f' => some (.ap f' x)
     | none =>
       match f with
       | .ap (.ap (.lf .cS _) y) z => some (.ap (.ap y x) (.ap z x))
       | _ => none) := rfl

/-- The only redex: head leaf `S` with three arguments. -/
theorem stepA_redex : ∀ {f x t' : ATm}, stepA f = none → stepA (.ap f x) = some t' →
    ∃ o y z, f = .ap (.ap (.lf .cS o) y) z ∧ t' = .ap (.ap y x) (.ap z x) := by
  intro f x t' hf h
  rw [stepA_ap, hf] at h
  match f with
  | .lf c o => simp at h
  | .atm i => simp at h
  | .ap (.lf c o) z => simp at h
  | .ap (.atm i) z => simp at h
  | .ap (.ap (.lf .cS o) y) z => exact ⟨o, y, z, rfl, by simpa using h.symm⟩
  | .ap (.ap (.lf .cK o) y) z => simp at h
  | .ap (.ap (.lf .cI o) y) z => simp at h
  | .ap (.ap (.atm i) y) z => simp at h
  | .ap (.ap (.ap a b) y) z => simp at h


/-! ## The invariant -/

/-- Along any spine at any depth `ro` does not go down, and in front of an inert atom it goes up
STRICTLY.  The first clause is `SpineOrder.Ordered`; the second is what closes the gap. -/
inductive Inv : ATm → Prop
  | lf (c : Comb) (o : Nat) : Inv (.lf c o)
  | atm (i : Nat) : Inv (.atm i)
  | ap {f x : ATm} : Inv f → Inv x → f.ro ≤ x.ro →
      (∀ i, x = .atm i → f.ro < i) → Inv (.ap f x)

/-- A step preserves the rightmost-leaf origin exactly (`S a b c ⇒ a c (b c)` keeps `c` last). -/
theorem ro_stepA : ∀ {t t' : ATm}, stepA t = some t' → t'.ro = t.ro := by
  intro t
  induction t with
  | lf c o => intro t' h; simp [stepA] at h
  | atm i => intro t' h; simp [stepA] at h
  | ap f x ihf _ =>
    intro t' h
    cases hf : stepA f with
    | some f' =>
      rw [stepA_ap, hf] at h
      simp only [Option.some.injEq] at h
      cases h; simp [ATm.ro]
    | none =>
      obtain ⟨o, y, z, hfe, hte⟩ := stepA_redex hf h
      subst hte; simp [ATm.ro]

/-- **The one-step lemma.** -/
theorem Inv_stepA : ∀ {t t' : ATm}, Inv t → stepA t = some t' → Inv t' := by
  intro t
  induction t with
  | lf c o => intro t' _ h; simp [stepA] at h
  | atm i => intro t' _ h; simp [stepA] at h
  | ap f x ihf _ =>
    intro t' ho h
    cases ho with
    | ap hf hx hle hst =>
      cases hfs : stepA f with
      | some f' =>
        rw [stepA_ap, hfs] at h
        simp only [Option.some.injEq] at h
        cases h
        exact .ap (ihf hf hfs) hx (by rw [ro_stepA hfs]; exact hle)
          (by rw [ro_stepA hfs]; exact hst)
      | none =>
        obtain ⟨o, y, z, hfe, hte⟩ := stepA_redex hfs h
        subst hfe; subst hte
        -- hf : Inv ((S^o ⬝ y) ⬝ z); hle : z.ro ≤ x.ro; hst : x = atm i → z.ro < i
        cases hf with
        | ap hSy hz hyz hyz' =>
          cases hSy with
          | ap _ hy hSy1 hSy2 =>
            -- hSy1 : o ≤ y.ro ; hyz : y.ro ≤ z.ro
            have hyx : y.ro ≤ x.ro := Nat.le_trans hyz (by simpa [ATm.ro] using hle)
            have hzx : z.ro ≤ x.ro := by simpa [ATm.ro] using hle
            have hst' : ∀ i, x = .atm i → z.ro < i := by
              intro i hi; exact hst i hi
            have hsty : ∀ i, x = .atm i → y.ro < i := by
              intro i hi; exact Nat.lt_of_le_of_lt hyz (hst i hi)
            exact .ap (.ap hy hx hyx hsty) (.ap hz hx hzx hst')
              (by simp [ATm.ro]) (by intro i hi; simp at hi)

/-! ## The run -/

def iterA : Nat → ATm → Option ATm
  | 0, t => some t
  | k + 1, t => (stepA t).bind (iterA k)

theorem Inv_iterA : ∀ {k : Nat} {t s : ATm}, Inv t → iterA k t = some s → Inv s := by
  intro k
  induction k with
  | zero => intro t s ho h; simp only [iterA, Option.some.injEq] at h; cases h; exact ho
  | succ k ih =>
    intro t s ho h
    simp only [iterA] at h
    cases hs : stepA t with
    | none => rw [hs] at h; simp at h
    | some u => rw [hs] at h; exact ih (Inv_stepA ho hs) h

/-! ## Reading the spine -/

/-- The spine items, outermost last. -/
def argsA : ATm → List ATm → List ATm
  | .lf _ _, acc => acc
  | .atm _, acc => acc
  | .ap f x, acc => argsA f (x :: acc)

/-- The head leaf is an inert atom. -/
def hdAtom : ATm → Bool
  | .lf _ _ => false
  | .atm _ => true
  | .ap f _ => hdAtom f

/-- The labelled items are the real spine items, as long as the state is not headed by an atom.
(An atom is a LEAF of `ATm` but erases to a composite `Term`, so when an atom reaches the head the
real spine shows that atom's own arguments in front of the items.  Under `Hd` such a state is
terminal: its head is not `S`.) -/
theorem argsA_erase (A : Nat → Term) : ∀ (t : ATm), hdAtom t = false → ∀ (acc : List ATm),
    (argsA t acc).map (ATm.erase A) = SpineOrder.argsT (t.erase A) (acc.map (ATm.erase A)) := by
  intro t
  induction t with
  | lf c o => intro _ acc; cases c <;> simp [argsA, SpineOrder.argsT, ATm.erase, Comb.toTerm]
  | atm i => intro h _; simp [hdAtom] at h
  | ap f x ihf _ =>
    intro h acc
    simp only [hdAtom] at h
    simp [argsA, SpineOrder.argsT, ATm.erase, ihf h]

/-- The adjacency condition on an item list: `ro` never goes down, and goes up STRICTLY in front of
an inert atom. -/
inductive AdjOk : List ATm → Prop
  | nil : AdjOk []
  | one (x : ATm) : AdjOk [x]
  | cons {x y : ATm} {l : List ATm} : x.ro ≤ y.ro → (∀ i, y = .atm i → x.ro < i) →
      AdjOk (y :: l) → AdjOk (x :: y :: l)

theorem AdjOk.tail : ∀ {z : ATm} {l : List ATm}, AdjOk (z :: l) → AdjOk l := by
  intro z l h
  cases h with
  | one _ => exact .nil
  | cons _ _ h' => exact h'

theorem adjOk_argsA : ∀ (t : ATm), Inv t → ∀ (acc : List ATm), AdjOk acc →
    (∀ y, acc.head? = some y → t.ro ≤ y.ro ∧ (∀ i, y = .atm i → t.ro < i)) →
    AdjOk (argsA t acc) := by
  intro t
  induction t with
  | lf c o => intro _ acc hacc _; exact hacc
  | atm i => intro _ acc hacc _; exact hacc
  | ap f x ihf _ =>
    intro ho acc hacc hhd
    cases ho with
    | ap hf hx hle hst =>
      refine ihf hf (x :: acc) ?_ ?_
      · cases acc with
        | nil => exact .one _
        | cons y l =>
          obtain ⟨h1, h2⟩ := hhd y rfl
          exact .cons (by simpa [ATm.ro] using h1) (by simpa [ATm.ro] using h2) hacc
      · intro y hy
        simp only [List.head?, Option.some.injEq] at hy
        subst hy
        exact ⟨hle, hst⟩

/-- **The spine form of the invariant.** -/
theorem AdjOk_items {t : ATm} (h : Inv t) : AdjOk (argsA t []) :=
  adjOk_argsA t h [] .nil (by simp)

/-! ## The start term -/

/-- Label every leaf of a `Term` with `o`. -/
def liftA (o : Nat) : Term → ATm
  | Term.S => .lf .cS o
  | Term.K => .lf .cK o
  | Term.I => .lf .cI o
  | Term.app f x => .ap (liftA o f) (liftA o x)

theorem liftA_ne_atm (o : Nat) : ∀ (t : Term) (i : Nat), liftA o t ≠ .atm i := by
  intro t i
  cases t <;> simp [liftA]

theorem erase_liftA (A : Nat → Term) (o : Nat) : ∀ (t : Term), (liftA o t).erase A = t := by
  intro t
  induction t with
  | S => rfl
  | K => rfl
  | I => rfl
  | app f x ihf ihx => simp [liftA, ATm.erase, ihf, ihx]

theorem ro_liftA (o : Nat) : ∀ (t : Term), (liftA o t).ro = o := by
  intro t
  induction t with
  | S => rfl
  | K => rfl
  | I => rfl
  | app f x _ ihx => simpa [liftA, ATm.ro] using ihx

theorem Inv_liftA (o : Nat) : ∀ (t : Term), Inv (liftA o t) := by
  intro t
  induction t with
  | S => exact .lf _ _
  | K => exact .lf _ _
  | I => exact .lf _ _
  | app f x ihf ihx =>
    exact .ap ihf ihx (by simp [ro_liftA]) (fun i hi => absurd hi (liftA_ne_atm o x i))

/-- `acc ⬝ a_i ⬝ a_{i+1} ⋯` with `k` inert atoms. -/
def appAtoms : ATm → Nat → Nat → ATm
  | acc, _, 0 => acc
  | acc, i, k + 1 => appAtoms (.ap acc (.atm i)) (i + 1) k

/-- The start term: `C a₁ ⋯ a_k`, `C`'s leaves labelled `0`, the `i`-th argument the atom `i`. -/
def startA (C : Term) (k : Nat) : ATm := appAtoms (liftA 0 C) 1 k

theorem Inv_appAtoms : ∀ (k i : Nat) (acc : ATm), Inv acc → acc.ro < i → Inv (appAtoms acc i k) := by
  intro k
  induction k with
  | zero => intro i acc ho _; exact ho
  | succ k ih =>
    intro i acc ho hlt
    refine ih (i + 1) (.ap acc (.atm i)) (.ap ho (.atm i) (Nat.le_of_lt hlt) ?_) ?_
    · intro j hj
      simp only [ATm.atm.injEq] at hj
      subst hj; exact hlt
    · simp [ATm.ro]

theorem Inv_startA (C : Term) (k : Nat) : Inv (startA C k) :=
  Inv_appAtoms k 1 (liftA 0 C) (Inv_liftA 0 C) (by rw [ro_liftA]; exact Nat.zero_lt_one)

/-- The arguments, as `Term`s. -/
def atomsT (A : Nat → Term) : Nat → Nat → List Term
  | _, 0 => []
  | i, k + 1 => A i :: atomsT A (i + 1) k

theorem erase_appAtoms (A : Nat → Term) : ∀ (k i : Nat) (acc : ATm),
    (appAtoms acc i k).erase A = (atomsT A i k).foldl Term.app (acc.erase A) := by
  intro k
  induction k with
  | zero => intro i acc; rfl
  | succ k ih =>
    intro i acc
    simpa [appAtoms, atomsT, ATm.erase] using ih (i + 1) (.ap acc (.atm i))

theorem erase_startA (A : Nat → Term) (C : Term) (k : Nat) :
    (startA C k).erase A = (atomsT A 1 k).foldl Term.app C := by
  have h := erase_appAtoms A k 1 (liftA 0 C)
  rw [erase_liftA] at h
  simpa [startA] using h

/-! ## Adjacency as a relation

`Nb` is the shape of `Adjacency.Nb`, generalised to an arbitrary element type so that a
neighbouring pair can be pushed back through `List.map` (`nb_map`), which is what carries the
labelled statement over to real `Term` spines. -/

/-- `Nb x y l`: `x` stands directly in front of `y` in `l`. -/
inductive Nb {α : Type} : α → α → List α → Prop
  | here (x y : α) (l : List α) : Nb x y (x :: y :: l)
  | there {x y z : α} {l : List α} : Nb x y l → Nb x y (z :: l)

theorem Nb.of_append {α : Type} (x y : α) : ∀ (pre post : List α),
    Nb x y (pre ++ x :: y :: post) := by
  intro pre
  induction pre with
  | nil => intro post; exact .here x y post
  | cons z pre ih => intro post; exact .there (ih post)

theorem Nb.mem_left {α : Type} : ∀ {x y : α} {l : List α}, Nb x y l → x ∈ l := by
  intro x y l h
  induction h with
  | here l => simp
  | there _ ih => exact List.mem_cons_of_mem _ ih

theorem Nb.mem_right {α : Type} : ∀ {x y : α} {l : List α}, Nb x y l → y ∈ l := by
  intro x y l h
  induction h with
  | here l => simp
  | there _ ih => exact List.mem_cons_of_mem _ ih

/-- A neighbouring pair in a mapped list comes from a neighbouring pair of the list. -/
theorem nb_map {α β : Type} (f : α → β) : ∀ (l : List α) {a b : β}, Nb a b (l.map f) →
    ∃ x y, Nb x y l ∧ f x = a ∧ f y = b := by
  intro l
  induction l with
  | nil => intro a b h; cases h
  | cons x l ih =>
    intro a b h
    cases l with
    | nil => cases h with | there h' => cases h'
    | cons y l' =>
      cases h with
      | here => exact ⟨x, y, .here x y l', rfl, rfl⟩
      | there h' =>
        obtain ⟨u, v, h1, h2, h3⟩ := ih h'
        exact ⟨u, v, .there h1, h2, h3⟩

/-- Reading `AdjOk` at one neighbouring pair. -/
theorem adjOk_nb : ∀ {l : List ATm} {x y : ATm}, Nb x y l → AdjOk l → ∀ i, y = .atm i →
    x.ro < i := by
  intro l x y hnb
  induction hnb with
  | here l => intro h; cases h with | cons _ h2 _ => exact h2
  | there _ ih => intro h; exact ih h.tail

/-! ## The simulation: the labelled run IS the repo's head run -/

/-- One unfolding of the repo's `step?` at an application. -/
theorem step?_app (g y : Term) : step? (g ⬝ y) =
    (match step? g with
     | some g' => some (g' ⬝ y)
     | none =>
       match g with
       | Term.I => some y
       | Term.app Term.K z => some z
       | Term.app (Term.app Term.S z) w => some ((z ⬝ y) ⬝ (w ⬝ y))
       | _ => none) := rfl

/-- Only an atom's erasure can be headed by an atom, and an atom is `K`-headed. -/
theorem hdAtom_of_hdS (A : Nat → Term) (hA : ∀ i, ParityReader.hdK (A i) = true) :
    ∀ (t : ATm), ParityReader.hdS (t.erase A) = true → hdAtom t = false := by
  intro t
  induction t with
  | lf c o => intro _; rfl
  | atm i =>
    intro h
    simp only [ATm.erase] at h
    exact absurd (hA i) (by simp [ParityReader.hdK_of_hdS h])
  | ap f x ihf _ =>
    intro h
    simp only [ATm.erase, ParityReader.hdS] at h
    simpa [hdAtom] using ihf h

/-- **The simulation.**  At a state whose head is `S` -- exactly `Hd`'s side condition -- the
labelled machine and the repo's machine take the same step.  (`Hd` fires only `S`, so `stepA` has
only the `S` rule; the atoms, and `K` and `I`, are inert for it.) -/
theorem erase_stepA (A : Nat → Term) (hA : ∀ i, ParityReader.hdK (A i) = true) :
    ∀ (t : ATm), ParityReader.hdS (t.erase A) = true →
      step? (t.erase A) = (stepA t).map (ATm.erase A) := by
  intro t
  induction t with
  | lf c o => intro _; cases c <;> simp [ATm.erase, Comb.toTerm, step?, stepA]
  | atm i =>
    intro h
    simp only [ATm.erase] at h
    exact absurd (hA i) (by simp [ParityReader.hdK_of_hdS h])
  | ap f x ihf _ =>
    intro h
    have hf : ParityReader.hdS (f.erase A) = true := by
      simpa [ATm.erase, ParityReader.hdS] using h
    have ihf' := ihf hf
    cases hs : stepA f with
    | some f' =>
      rw [hs] at ihf'
      simp only [Option.map_some] at ihf'
      rw [stepA_ap, hs]
      simp only [ATm.erase, step?_app, ihf', Option.map_some]
    | none =>
      rw [hs] at ihf'
      simp only [Option.map_none] at ihf'
      rw [stepA_ap, hs, ATm.erase, step?_app, ihf']
      match f with
      | .lf c o =>
        cases c <;> simp [ATm.erase, Comb.toTerm] <;>
          simp [ATm.erase, Comb.toTerm, ParityReader.hdS] at hf
      | .atm i =>
        exact absurd (hA i) (by
          simp only [ATm.erase] at hf
          simp [ParityReader.hdK_of_hdS hf])
      | .ap (.lf c o) y =>
        cases c <;> simp [ATm.erase, Comb.toTerm] <;>
          simp [ATm.erase, Comb.toTerm, ParityReader.hdS] at hf
      | .ap (.atm i) y =>
        exact absurd (hA i) (by
          simp only [ATm.erase, ParityReader.hdS] at hf
          simp [ParityReader.hdK_of_hdS hf])
      | .ap (.ap (.lf .cS o) z) y => simp [ATm.erase, Comb.toTerm]
      | .ap (.ap (.lf .cK o) z) y =>
        simp [ATm.erase, Comb.toTerm, ParityReader.hdS] at hf
      | .ap (.ap (.lf .cI o) z) y =>
        simp [ATm.erase, Comb.toTerm, ParityReader.hdS] at hf
      | .ap (.ap (.atm i) z) y =>
        exact absurd (hA i) (by
          simp only [ATm.erase, ParityReader.hdS] at hf
          simp [ParityReader.hdK_of_hdS hf])
      | .ap (.ap (.ap a b) z) y => simp [ATm.erase]

/-- **Every state of the labelled run is a state of the repo's head run.**  Along `Hd n v u` with
`v = C a₁ ⋯ a_k`, for every `m ≤ n` the labelled machine reaches a state `s` whose erasure is the
repo's state after `m` steps. -/
theorem run_states (A : Nat → Term) (hA : ∀ i, ParityReader.hdK (A i) = true) :
    ∀ {n : Nat} {v u : Term}, ParityStack.Hd n v u → ∀ (t : ATm), t.erase A = v →
      ∀ m, m ≤ n → ∃ s : ATm, iterA m t = some s ∧ iter m v = some (s.erase A) := by
  intro n v u h
  induction h with
  | refl v =>
    intro t ht m hm
    have : m = 0 := Nat.le_zero.mp hm
    subst this
    exact ⟨t, rfl, by simp [iter, ht]⟩
  | step h1 h2 _ ih =>
    rename_i v v₁ u' _
    intro t ht m hm
    subst ht
    cases m with
    | zero => exact ⟨t, rfl, by simp [iter]⟩
    | succ m =>
      have hsim := erase_stepA A hA t h2
      rw [h1] at hsim
      cases hst : stepA t with
      | none => rw [hst] at hsim; simp at hsim
      | some s₁ =>
        rw [hst] at hsim
        simp only [Option.map_some, Option.some.injEq] at hsim
        obtain ⟨s, h4, h5⟩ := ih s₁ hsim.symm m (Nat.le_of_succ_le_succ hm)
        exact ⟨s, by simp [iterA, hst, h4], by simp only [iter, h1, Option.bind_some]; exact h5⟩


/-! ## The adjacency lemma -/

/-- **THE ADJACENCY LEMMA, invariant form.**  At any state of the labelled run, no item whose
rightmost leaf comes from `aᵢ` stands directly in front of a bare `aᵢ`.  Strictly stronger than
"no two adjacent items are the same bare argument". -/
theorem no_origin_i_before_atom {t : ATm} (h : Inv t) {x : ATm} {i : Nat}
    (hnb : Nb x (.atm i) (argsA t [])) : x.ro < i :=
  adjOk_nb hnb (AdjOk_items h) i rfl

/-- **THE ADJACENCY LEMMA.**  At no state of the run do two ADJACENT spine items both equal the
same bare argument `aᵢ`. -/
theorem no_adjacent_same_atom {t : ATm} (h : Inv t) (i : Nat) (pre post : List ATm) :
    argsA t [] ≠ pre ++ .atm i :: .atm i :: post := by
  intro he
  have hnb : Nb (.atm i) (.atm i) (argsA t []) := by
    rw [he]; exact Nb.of_append _ _ pre post
  have hlt := no_origin_i_before_atom h hnb
  simp [ATm.ro] at hlt

/-- **The lemma over a head run.**  `C` an arbitrary closed term (`K` and `I` admitted),
`a₁ ⋯ a_k` inert arguments (any `K`-headed family `A`), `Hd n` the repo's head run of `C a₁ ⋯ a_k`.
For every `m ≤ n` the labelled state `s` after `m` steps erases to the repo's state after `m` steps,
and no two adjacent items of `s` are the same bare argument -- indeed nothing whose rightmost leaf
comes from `aᵢ` stands directly in front of a bare `aᵢ`.

`A` is NOT asked to be injective here, and that is not a strengthening: the items this speaks of are
items of `ATm`, where the arguments are distinct BY LABEL whatever `A` does.  Distinctness is a real
hypothesis only once the statement is about `Term`s, where it appears as `hAinj` in
`adjacency_lemma`. -/
theorem adjacency_law_hd (A : Nat → Term) (hA : ∀ i, ParityReader.hdK (A i) = true)
    (C : Term) (k : Nat) {n : Nat} {u : Term}
    (hrun : ParityStack.Hd n ((atomsT A 1 k).foldl Term.app C) u) (m : Nat) (hm : m ≤ n) :
    ∃ s : ATm, iterA m (startA C k) = some s ∧
      iter m ((atomsT A 1 k).foldl Term.app C) = some (s.erase A) ∧
      Inv s ∧ AdjOk (argsA s []) ∧
      (∀ {x : ATm} {i : Nat}, Nb x (.atm i) (argsA s []) → x.ro < i) ∧
      (∀ (i : Nat) (pre post : List ATm), argsA s [] ≠ pre ++ .atm i :: .atm i :: post) := by
  obtain ⟨s, h1, h2⟩ := run_states A hA hrun (startA C k) (erase_startA A C k) m hm
  have hinv : Inv s := Inv_iterA (Inv_startA C k) h1
  exact ⟨s, h1, h2, hinv, AdjOk_items hinv, no_origin_i_before_atom hinv,
    no_adjacent_same_atom hinv⟩

/-- The items of the labelled state are the repo's spine, at any state not headed by an argument
(every state of an `Hd` run from which a step is taken is such a state, by `hdAtom_of_hdS`). -/
theorem items_are_spine (A : Nat → Term) (t : ATm) (h : hdAtom t = false) :
    (argsA t []).map (ATm.erase A) = HnfSound.spine (t.erase A) := by
  have h1 := argsA_erase A t h []
  simpa [SpineOrder.argsT_spine] using h1

/-! ## From the labelled statement to a statement about real `Term`s -/

/-- No `K` leaf.  `PureS C` gives it at the start and `stepA` keeps it; it is what makes an item
that ERASES to an argument BE that argument. -/
def kFree : ATm → Bool
  | .lf c _ => match c with | .cK => false | _ => true
  | .atm _ => true
  | .ap f x => kFree f && kFree x

theorem kFree_liftA : ∀ {C : Term}, PureS C → kFree (liftA 0 C) = true := by
  intro C h
  induction h with
  | S => rfl
  | app _ _ ihf ihx => simp [liftA, kFree, ihf, ihx]

theorem kFree_appAtoms : ∀ (k i : Nat) (acc : ATm), kFree acc = true →
    kFree (appAtoms acc i k) = true := by
  intro k
  induction k with
  | zero => intro i acc h; exact h
  | succ k ih => intro i acc h; exact ih (i + 1) _ (by simp [kFree, h])

theorem kFree_startA {C : Term} (h : PureS C) (k : Nat) : kFree (startA C k) = true :=
  kFree_appAtoms k 1 _ (kFree_liftA h)

theorem kFree_stepA : ∀ {t t' : ATm}, kFree t = true → stepA t = some t' → kFree t' = true := by
  intro t
  induction t with
  | lf c o => intro t' _ h; simp [stepA] at h
  | atm i => intro t' _ h; simp [stepA] at h
  | ap f x ihf _ =>
    intro t' hk h
    simp only [kFree, Bool.and_eq_true] at hk
    cases hfs : stepA f with
    | some f' =>
      rw [stepA_ap, hfs] at h
      simp only [Option.some.injEq] at h
      cases h
      simp [kFree, ihf hk.1 hfs, hk.2]
    | none =>
      obtain ⟨o, y, z, hfe, hte⟩ := stepA_redex hfs h
      subst hfe; subst hte
      simp only [kFree, Bool.and_eq_true] at hk ⊢
      exact ⟨⟨hk.1.1.2, hk.2⟩, hk.1.2, hk.2⟩

theorem kFree_iterA : ∀ {k : Nat} {t s : ATm}, kFree t = true → iterA k t = some s →
    kFree s = true := by
  intro k
  induction k with
  | zero => intro t s hk h; simp only [iterA, Option.some.injEq] at h; cases h; exact hk
  | succ k ih =>
    intro t s hk h
    simp only [iterA] at h
    cases hs : stepA t with
    | none => rw [hs] at h; simp at h
    | some u => rw [hs] at h; exact ih (kFree_stepA hk hs) h

theorem kFree_mem_argsA : ∀ (t : ATm) (acc : List ATm), kFree t = true →
    (∀ z ∈ acc, kFree z = true) → ∀ z ∈ argsA t acc, kFree z = true := by
  intro t
  induction t with
  | lf c o => intro acc _ hacc; exact hacc
  | atm i => intro acc _ hacc; exact hacc
  | ap f x ihf _ =>
    intro acc hk hacc
    simp only [kFree, Bool.and_eq_true] at hk
    refine ihf (x :: acc) hk.1 ?_
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hk.2
    · exact hacc z hz'

/-- A `K`-free term never erases to the bare `K`. -/
theorem erase_ne_K (A : Nat → Term) (hA1 : ∀ i, ∃ W, A i = Term.K ⬝ W) :
    ∀ {x : ATm}, kFree x = true → x.erase A ≠ Term.K := by
  intro x hk
  cases x with
  | lf c o => cases c <;> simp [ATm.erase, Comb.toTerm] <;> simp [kFree] at hk
  | atm i => obtain ⟨W, hW⟩ := hA1 i; simp [ATm.erase, hW]
  | ap f g => simp [ATm.erase]

/-- **Reflection.**  With no `K` leaf about, an item that ERASES to the argument `aᵢ` IS the atom
`aᵢ`: in this setting a `Term` spine cannot counterfeit an argument. -/
theorem erase_eq_atom (A : Nat → Term) (hA1 : ∀ i, ∃ W, A i = Term.K ⬝ W)
    (hAinj : ∀ i j, A i = A j → i = j) :
    ∀ {x : ATm}, kFree x = true → ∀ i, x.erase A = A i → x = .atm i := by
  intro x
  cases x with
  | lf c o =>
    intro _ i he
    obtain ⟨W, hW⟩ := hA1 i
    rw [hW] at he
    cases c <;> simp [ATm.erase, Comb.toTerm] at he
  | atm j => intro _ i he; rw [hAinj j i he]
  | ap f g =>
    intro hk i he
    simp only [kFree, Bool.and_eq_true] at hk
    obtain ⟨W, hW⟩ := hA1 i
    rw [hW] at he
    simp only [ATm.erase, Term.app.injEq] at he
    exact absurd he.1 (erase_ne_K A hA1 hk.1)

/-- An atom at the head erases to a `K`-headed `Term`.  So for a `K`-free state, `hdK` of the
erasure decides whether the run has stalled on an opaque argument. -/
theorem hdK_of_hdAtom (A : Nat → Term) (hA : ∀ i, ParityReader.hdK (A i) = true) :
    ∀ (t : ATm), hdAtom t = true → ParityReader.hdK (t.erase A) = true := by
  intro t
  induction t with
  | lf c o => intro h; simp [hdAtom] at h
  | atm i => intro _; exact hA i
  | ap f x ihf _ =>
    intro h
    simpa [ATm.erase, ParityReader.hdK] using ihf (by simpa [hdAtom] using h)
/-- **THE ADJACENCY LEMMA FOR REAL `Term` SPINES.**  `C` pure-S, the arguments `aᵢ = K ⬝ Wᵢ`
pairwise distinct: at a state of the head run that has not stalled on an argument, no two adjacent
entries of the real spine are the same argument. -/
theorem no_adjacent_same_arg_spine (A : Nat → Term) (hA1 : ∀ i, ∃ W, A i = Term.K ⬝ W)
    (hAinj : ∀ i j, A i = A j → i = j) {s : ATm} (hinv : Inv s) (hk : kFree s = true)
    (hh : hdAtom s = false) (i : Nat) : ¬ Nb (A i) (A i) (HnfSound.spine (s.erase A)) := by
  intro hnb
  rw [← items_are_spine A s hh] at hnb
  obtain ⟨x, y, h1, h2, h3⟩ := nb_map (ATm.erase A) (argsA s []) hnb
  have hmem := kFree_mem_argsA s [] hk (by simp)
  have hx : x = .atm i := erase_eq_atom A hA1 hAinj (hmem x h1.mem_left) i h2
  have hy : y = .atm i := erase_eq_atom A hA1 hAinj (hmem y h1.mem_right) i h3
  have hlt := adjOk_nb h1 (AdjOk_items hinv) i hy
  rw [hx] at hlt
  simp [ATm.ro] at hlt

/-- **THE ADJACENCY LEMMA, end to end, about `Term`s.**  Let `C` be a closed pure-S term and
`a₁ ⋯ a_k` pairwise distinct inert arguments `aᵢ = K ⬝ Wᵢ`.  Run `C a₁ ⋯ a_k` by the repo's head
reduction `Hd`.  At every state `v` of that run which has not stalled on an argument
(`hdK v = false`), no two ADJACENT entries of `v`'s spine are the same `aᵢ`. -/
theorem adjacency_lemma (A : Nat → Term) (hA1 : ∀ i, ∃ W, A i = Term.K ⬝ W)
    (hAinj : ∀ i j, A i = A j → i = j) {C : Term} (hC : PureS C) (k : Nat)
    {n : Nat} {u : Term} (hrun : ParityStack.Hd n ((atomsT A 1 k).foldl Term.app C) u)
    (m : Nat) (hm : m ≤ n) {v : Term}
    (hv : iter m ((atomsT A 1 k).foldl Term.app C) = some v)
    (hvK : ParityReader.hdK v = false) (i : Nat) :
    ¬ Nb (A i) (A i) (HnfSound.spine v) := by
  have hA : ∀ i, ParityReader.hdK (A i) = true := by
    intro i; obtain ⟨W, hW⟩ := hA1 i; simp [hW, ParityReader.hdK]
  obtain ⟨s, h1, h2⟩ := run_states A hA hrun (startA C k) (erase_startA A C k) m hm
  rw [hv] at h2
  have hsv : s.erase A = v := by simpa using h2.symm
  have hinv : Inv s := Inv_iterA (Inv_startA C k) h1
  have hk : kFree s = true := kFree_iterA (kFree_startA hC k) h1
  have hh : hdAtom s = false := by
    cases hda : hdAtom s with
    | false => rfl
    | true => exact absurd (hdK_of_hdAtom A hA s hda) (by rw [hsv, hvK]; simp)
  rw [← hsv]
  exact no_adjacent_same_arg_spine A hA1 hAinj hinv hk hh i

/-! ## Worked examples -/

deriving instance DecidableEq for SpineOrder.Comb
deriving instance DecidableEq for ATm
deriving instance Repr for SpineOrder.Comb
deriving instance Repr for ATm


-- The arguments of `C a₁ ⋯ a₄`: origins `1, 2, 3, 4`.
#guard (argsA (startA Term.S 4) []).map ATm.ro = [1, 2, 3, 4]

-- `S a₁ a₂ a₃ a₄` steps to `a₁ a₃ (a₂ a₃) a₄`: the items are `a₃`, `a₂ ⬝ a₃`, `a₄`.
#guard (iterA 1 (startA Term.S 4)).map (fun s => argsA s [])
     = some [.atm 3, .ap (.atm 2) (.atm 3), .atm 4]

-- Their origins are `3, 3, 4`: TWO ADJACENT ITEMS OF THE SAME ORIGIN.  So `Inv`'s strict clause is
-- not a strict order on origins -- only a bare argument may not be preceded by its own origin.
#guard (iterA 1 (startA Term.S 4)).map (fun s => (argsA s []).map ATm.ro) = some [3, 3, 4]

-- And there the argument `a₁` has reached the head, so the head run has stalled: an argument is
-- inert.
#guard (iterA 1 (startA Term.S 4)).map hdAtom = some true
#guard ((iterA 1 (startA Term.S 4)).bind stepA).isNone

/-! ### The gap case, realised

`C = S (S S) S` with five arguments.  At state 2 the first item is `S⁰ ⬝ a₁`, an APPLICATION ENDING
IN `a₁` (origin 1), and the second item `a₁ ⬝ (S⁰ ⬝ a₁)` also has origin 1: -/
#guard (iterA 2 (startA (Term.S ⬝ (Term.S ⬝ Term.S) ⬝ Term.S) 5)).map
    (fun s => (argsA s []).map ATm.ro) = some [1, 1, 2, 3, 4, 5]

-- The next step is the gap case: the first item becomes the head and its own argument, the BARE
-- `a₁`, enters in front of the old third item `a₂`.  The two land adjacent and both are bare
-- arguments.  They are distinct -- and the lemma is exactly that they must be.  Had the old third
-- item been a bare `a₁` instead of `a₂`, the invariant at state 2 would already have been broken:
-- the old SECOND item has origin 1, and nothing of origin 1 may stand directly in front of a bare
-- `a₁`.
#guard (iterA 3 (startA (Term.S ⬝ (Term.S ⬝ Term.S) ⬝ Term.S) 5)).map
    (fun s => (argsA s []).map ATm.ro) = some [1, 2, 2, 3, 4, 5]

-- One more step and the first item ends in `a₂` while the third is the bare `a₃`.
#guard (iterA 4 (startA (Term.S ⬝ (Term.S ⬝ Term.S) ⬝ Term.S) 5)).map
    (fun s => (argsA s []).map ATm.ro) = some [2, 2, 3, 4, 5]

/-! ## Honesty of the labelling

What certifies the labels as origins is not `erase_stepA` -- `erase` forgets the labels.  It is
that `stepA` never consults a label (`stepA_relab`) and that a step invents none (`labels_stepA`),
plus inspection of `stepA`'s four lines.  The shape is `SpineOrder.stepL_relab` / `labels_stepL`,
and, as there, the two together still fall short of a formal ancestor statement. -/

def relabA (σ : Nat → Nat) : ATm → ATm
  | .lf c o => .lf c (σ o)
  | .atm i => .atm (σ i)
  | .ap f x => .ap (relabA σ f) (relabA σ x)

theorem stepA_relab (σ : Nat → Nat) : ∀ (t : ATm),
    stepA (relabA σ t) = (stepA t).map (relabA σ) := by
  intro t
  induction t with
  | lf c o => simp [relabA, stepA]
  | atm i => simp [relabA, stepA]
  | ap f x ihf _ =>
    simp only [relabA, stepA_ap, ihf]
    cases hf : stepA f with
    | some f' => simp [relabA]
    | none =>
      simp only [Option.map_none]
      match f with
      | .lf c o => simp [relabA]
      | .atm i => simp [relabA]
      | .ap (.lf c o) y => cases c <;> simp [relabA]
      | .ap (.atm i) y => simp [relabA]
      | .ap (.ap (.lf .cS o) z) y => simp [relabA]
      | .ap (.ap (.lf .cK o) z) y => simp [relabA]
      | .ap (.ap (.lf .cI o) z) y => simp [relabA]
      | .ap (.ap (.atm i) z) y => simp [relabA]
      | .ap (.ap (.ap a b) z) y => simp [relabA]

def labels : ATm → List Nat
  | .lf _ o => [o]
  | .atm i => [i]
  | .ap f x => labels f ++ labels x

theorem labels_stepA : ∀ {t t' : ATm}, stepA t = some t' → ∀ o ∈ labels t', o ∈ labels t := by
  intro t
  induction t with
  | lf c o => intro t' h; simp [stepA] at h
  | atm i => intro t' h; simp [stepA] at h
  | ap f x ihf _ =>
    intro t' h
    cases hf : stepA f with
    | some f' =>
      rw [stepA_ap, hf] at h
      simp only [Option.some.injEq] at h
      cases h
      intro p hp
      simp only [labels, List.mem_append] at hp ⊢
      rcases hp with hp | hp
      · exact Or.inl (ihf hf p hp)
      · exact Or.inr hp
    | none =>
      obtain ⟨o, y, z, hfe, hte⟩ := stepA_redex hf h
      subst hfe; subst hte
      intro p hp
      simp only [labels, List.mem_append] at hp ⊢
      rcases hp with (hy | hx) | (hz | hx)
      · exact Or.inl (Or.inl (Or.inr hy))
      · exact Or.inr hx
      · exact Or.inl (Or.inr hz)
      · exact Or.inr hx

theorem labels_iterA : ∀ {k : Nat} {t s : ATm}, iterA k t = some s → ∀ o ∈ labels s,
    o ∈ labels t := by
  intro k
  induction k with
  | zero => intro t s h; simp only [iterA, Option.some.injEq] at h; cases h; exact fun o ho => ho
  | succ k ih =>
    intro t s h
    simp only [iterA] at h
    cases hs : stepA t with
    | none => rw [hs] at h; simp at h
    | some u => rw [hs] at h; exact fun o ho => labels_stepA hs o (ih h o ho)



/-! ## Non-vacuity: the hypotheses hold together on a real run -/

/-- `Sⁿ⁺¹` as a left comb, to index the arguments apart. -/
def tally : Nat → Term
  | 0 => Term.S
  | n + 1 => tally n ⬝ Term.S

/-- A concrete family of pairwise distinct inert arguments, `aᵢ = K ⬝ Sⁱ⁺¹`. -/
def atomK (i : Nat) : Term := Term.K ⬝ tally i

theorem atomK_shape (i : Nat) : ∃ W, atomK i = Term.K ⬝ W := ⟨tally i, rfl⟩

theorem tally_inj : ∀ (i j : Nat), tally i = tally j → i = j := by
  intro i
  induction i with
  | zero => intro j h; cases j with
    | zero => rfl
    | succ j => simp [tally] at h
  | succ i ih => intro j h; cases j with
    | zero => simp [tally] at h
    | succ j =>
      simp only [tally, Term.app.injEq] at h
      rw [ih j h.1]

theorem atomK_inj (i j : Nat) : atomK i = atomK j → i = j := by
  intro h
  simp only [atomK, Term.app.injEq] at h
  exact tally_inj i j h.2

/-- `C = S (S S) S`, five arguments: four `Hd` steps, then the run stalls with `a₁` at the head. -/
def exC : Term := Term.S ⬝ (Term.S ⬝ Term.S) ⬝ Term.S

theorem exC_pureS : PureS exC := .app (.app .S (.app .S .S)) .S

def exStart : Term := (atomsT atomK 1 5).foldl Term.app exC

theorem ex_hd : ∃ u, ParityStack.Hd 4 exStart u := ⟨_, ParityStack.Hd.of_runH rfl⟩

/-- **The lemma, applied.**  At the state three steps into that run, no two adjacent entries of the
real spine are the same argument. -/
theorem ex_adjacency (i : Nat) : ∀ {v : Term}, iter 3 exStart = some v →
    ¬ Nb (atomK i) (atomK i) (HnfSound.spine v) := by
  intro v hv
  obtain ⟨u, hu⟩ := ex_hd
  have h0 : (iter 3 exStart).map ParityReader.hdK = some false := rfl
  rw [hv] at h0
  refine adjacency_lemma atomK atomK_shape atomK_inj exC_pureS 5 hu 3 (by exact Nat.le_of_lt (Nat.lt_succ_self 3)) hv ?_ i
  simpa using h0

-- The spine at state 3 really does hold two BARE arguments side by side -- distinct ones.
#guard (iter 3 exStart).map (fun v => (HnfSound.spine v).take 2) = some [atomK 1, atomK 2]

-- The run really does take four steps and really does stall at the fifth.
#guard (ParityStack.runH 4 exStart).isSome
#guard (ParityStack.runH 5 exStart).isNone


/-! ### The two scope limits, kernel-checked rather than asserted -/

-- COVERAGE ENDS AT THE FIRST STALL.  `Hd` stops after four steps, but the repo's own `step?` fires
-- the argument's `K` and keeps going; state 5 is a real state of `iter` that no theorem here
-- reaches, and its head is not even `K`.
#guard (ParityStack.runH 5 exStart).isNone
#guard (iter 5 exStart).isSome
#guard (iter 5 exStart).map ParityReader.hdK = some false

-- WHY `adjacency_lemma` ASKS `A i = K ⬝ Wᵢ` AND NOT MERELY `hdK (A i) = true`.  With arguments of
-- differing spine length a `Term` spine can counterfeit one argument out of another, and
-- `erase_eq_atom` fails: `badA 1 = K S` and `badA 2 = K S S` are distinct and both inert, yet the
-- `K`-free item `a₁ ⬝ S⁰` erases to `badA 2` without being the atom `a₂`.
def badA : Nat → Term
  | 1 => Term.K ⬝ Term.S
  | 2 => Term.K ⬝ Term.S ⬝ Term.S
  | i => Term.K ⬝ tally (i + 2)

#guard ParityReader.hdK (badA 1) && ParityReader.hdK (badA 2) && badA 1 ≠ badA 2
#guard ATm.erase badA (.ap (.atm 1) (.lf .cS 0)) = badA 2
#guard kFree (.ap (.atm 1) (.lf .cS 0))
#guard (ATm.ap (.atm 1) (.lf .cS 0)) ≠ ATm.atm 2


end BareAdjacency
