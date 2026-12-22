import Ski.ParityStack

import Ski.HnfSound

/-!
# The ordering law: origins are non-decreasing along the spine

Library form of `notes/checks/p4/zero/ordering.lean`, whose history is `notes/UNIV-STEP2-LOG.md` entries
52, 80 and 81: property-tested in `notes/checks/p4/zero/trace/t17.py` (378 runs), then proved, then reviewed
(Wizard, 2026-12-22: SOUND-WITH-GAPS, every finding applied).  It retires the property-test half of `notes/LAWS.md` L-Lean.RouterEnum.1, escape (v); that ledger entry
also records what this law does NOT do -- it is silent at the crux, where the origins saturate, and so is not
the spine of the item-counting argument.

**The informal law.**  Let `C` be a closed term and run `C a₁ ⋯ a_k` by head reduction.  Give every leaf an
*origin*: `0` for a leaf of `C`, `i` for a leaf of `a_i`.  Give every spine *item* the origin of its rightmost
leaf.  Then at every state of the run the items' origins are non-decreasing along the spine.

**The problem.**  `Ski.Basic`'s `Term` is `S | K | I | app`: there are no variables, so an origin cannot be
read off a `Term`.  Worse, the origin of an item of a *reduct* is not a function of that reduct at all — it is
a fact about the history of the run.

**The formulation chosen.**  A labelled calculus.  `LTm` is the term language over the alphabet
`{S, K, I} × ℕ`: every leaf carries a natural number, its origin.  `LTm.erase : LTm → Term` forgets the
labels, `stepL` is `step?` on labelled terms (the rules ignore and copy labels exactly as substitution
copies leaves), and `erase_stepL` proves the simulation

    step? t.erase = (stepL t).map LTm.erase

so the labelled machine runs in lockstep with the repo's machine, label-blind.  `lift i t` labels every leaf
of a `Term` with `i`, and `startL C as` is `C a₁ ⋯ a_k` with `C`'s leaves labelled `0` and `a_i`'s leaves
labelled `i` — exactly the informal law's labelling.  `LTm.ro` is the origin of the rightmost leaf, obtained
structurally (`ro (f ⬝ x) = ro x`), matching `t17.py`'s `origin`.

The invariant is `Ordered`, which is *hereditary*: in `f ⬝ x` both sides are `Ordered` and `ro f ≤ ro x`.
Unfolded, `Ordered (h ⬝ u₁ ⬝ ⋯ ⬝ u_m)` says `o(h) ≤ ro u₁ ≤ ⋯ ≤ ro u_m` **and** the same of every `u_j`
hereditarily.  The hereditary strengthening is forced: the informal proof sketch's step
"the args inside `a₁` have origin at most `o(a₁)`" is exactly the induction hypothesis applied inside an item,
and the top-level statement alone is not preserved by a step.

`origins t` is the literal reading of the informal law: the list of origins along the spine, head leaf first
(`origins_eq`: it is `hdOrigin t :: (argsL t []).map ro`), and `argsL_erase` proves that `argsL t []` erases
to the spine items of `t.erase`, so the list really is indexed by the real spine.  `NonDec` is the chain
condition and `Pw` the pairwise one.

**What is captured.**  Everything the informal law states, for an arbitrary head run of an arbitrary `C`
applied to arbitrary `a₁ ⋯ a_k`, at every state, plus two strengthenings: the head leaf's own origin is
included at the front of the chain, and the chain is hereditary inside every item.

**What is NOT captured / where a reader could be misled.**
* The law is proved about the labelled run, not about `Term`s.  `∃ s, s.erase = u ∧ Ordered s` would be
  vacuous (take `lift 0 u`), so the theorems below always *pin* `s` to the labelled run's state at step `k`
  (`iterL k (startL C as) = some s`) and separately prove that this run erases to the real run.  Read the two
  halves together; neither alone is the law.
* (Of the strengthenings listed here, "not required to be CLOSED" is empty content -- `Term` has no variables,
  so there is nothing for `C` to be open in; dropping a vacuous hypothesis is not a strengthening.  Two and a
  half, not three: `K`/`I` admitted, the head leaf's origin included, and the hereditary chain.  Wizard, F4.)
* `C` is not required to be closed or pure-S.  The proof never uses it: labelling all of `C`'s leaves `0` is
  all the "closed" is doing, and `0 ≤ i`.  `K` and `I` are handled, so the law is stated for all of `Term`.
* The run-level theorems are about `iter`/`Hd`; `Hd`'s extra side condition (every term before the last has
  head `S`) is used only to extract the states, never in the invariant.
* The arguments `a_i` are given *distinct* origins `1, 2, …, k` in increasing order, as the law says.  Nothing
  here says what happens if two arguments share an origin or if the order is permuted.
* Labels are an annotation only: `stepL` never inspects them, which is what makes the simulation hold.  So the
  "origin" is the origin of the leaf's *ancestor* in the start term, i.e. the history reading, as intended.
* The law is per state, not across states: the *head* origin can go down from one state to the next (state 5
  to state 6 of the example cross-checked below does `[1,1,2,3,3,4] → [0,1,3,3,3,4]`).  Only the order within
  each state is claimed.
* `t17.py`'s `origin` is not quite this labelling: it reads an argument's interior `S` leaves as origin `0`,
  since it cannot tell them from `C`'s.  The Lean labels every leaf of `a_i` with `i`, which is what the prose
  says.  CORRECTED (Wizard, finding F2): `ordering_law_gen` covers the t17-style labelling INSIDE `Term`, since
  it asks only that the start be `Ordered` and t17's starts are — but the runs t17.py actually performs lie
  OUTSIDE this formalization: its arguments carry an inert marker leaf that halts the run, and `LTm` over
  {S,K,I} × ℕ has no inert leaf (`K` and `I` both reduce).  Nor is "t17's starts are `Ordered`" a fact about the
  labelling scheme in general: a t17-style argument whose rightmost leaf is interior closed material is NOT
  `Ordered`.  An extra `LTm` constructor with no rule would make the coverage claim literally true.

The definitions were cross-checked against an independent reference implementation of the law
(`lift`-style labelling, `C = S (S S) S` with four arguments, ten states): the `origins` lists agree exactly.

No `sorry`, no `native_decide`; every theorem is in the audit gate (`Ski/Audit.lean`, allow-list `{propext, Quot.sound}`).
-/

namespace SpineOrder

/-! ## Non-decreasing lists -/

/-- The chain condition: each entry is at most its successor. -/
inductive NonDec : List Nat → Prop
  | nil : NonDec []
  | one (a : Nat) : NonDec [a]
  | cons {a b : Nat} {l : List Nat} : a ≤ b → NonDec (b :: l) → NonDec (a :: b :: l)

/-- The pairwise condition: each entry is at most every later entry. -/
inductive Pw : List Nat → Prop
  | nil : Pw []
  | cons {a : Nat} {l : List Nat} : (∀ b ∈ l, a ≤ b) → Pw l → Pw (a :: l)

theorem NonDec.pw : ∀ {l : List Nat}, NonDec l → Pw l
  | _, .nil => .nil
  | _, .one a => .cons (by simp) .nil
  | _, .cons (a := a) (b := b) (l := l) hab h => by
    have ih : Pw (b :: l) := NonDec.pw h
    refine .cons ?_ ih
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hab
    · cases ih with
      | cons hb _ => exact Nat.le_trans hab (hb c hc')

/-! ## Labelled terms -/

/-- The three leaves. -/
inductive Comb
  | cS | cK | cI

/-- A term over the alphabet `{S, K, I} × ℕ`: every leaf carries its origin. -/
inductive LTm
  | lf (c : Comb) (o : Nat)
  | ap (f x : LTm)

def Comb.toTerm : Comb → Term
  | .cS => Term.S
  | .cK => Term.K
  | .cI => Term.I

/-- Forget the labels. -/
def LTm.erase : LTm → Term
  | .lf c _ => c.toTerm
  | .ap f x => f.erase ⬝ x.erase

/-- The origin of the rightmost leaf (`t17.py`'s `origin`). -/
def LTm.ro : LTm → Nat
  | .lf _ o => o
  | .ap _ x => x.ro

/-- The origin of the head leaf of the spine. -/
def hdOrigin : LTm → Nat
  | .lf _ o => o
  | .ap f _ => hdOrigin f

/-- `step?` on labelled terms: the same rules, blind to the labels. -/
def stepL : LTm → Option LTm
  | .lf _ _ => none
  | .ap f x =>
    match stepL f with
    | some f' => some (.ap f' x)
    | none =>
      match f with
      | .lf .cI _ => some x
      | .ap (.lf .cK _) y => some y
      | .ap (.ap (.lf .cS _) y) z => some (.ap (.ap y x) (.ap z x))
      | _ => none

/-- Weak head normal forms of `LTm`, mirroring `Whnf`. -/
inductive WhnfL : LTm → Prop
  | lf (c : Comb) (o : Nat) : WhnfL (.lf c o)
  | S1 (o : Nat) (x : LTm) : WhnfL (.ap (.lf .cS o) x)
  | S2 (o : Nat) (x y : LTm) : WhnfL (.ap (.ap (.lf .cS o) x) y)
  | K1 (o : Nat) (x : LTm) : WhnfL (.ap (.lf .cK o) x)

theorem whnfL_of_none : ∀ {t : LTm}, stepL t = none → WhnfL t := by
  intro t
  induction t with
  | lf c o => intro _; exact .lf c o
  | ap f x ihf _ =>
    intro h
    simp only [stepL] at h
    split at h
    · exact absurd h (by simp)
    · rename_i hf
      have hw := ihf hf
      cases hw with
      | lf c o =>
        cases c with
        | cS => exact .S1 o x
        | cK => exact .K1 o x
        | cI => simp at h
      | S1 o y => exact .S2 o y x
      | S2 o y z => simp at h
      | K1 o y => simp at h

/-! ## The invariant -/

/-- Hereditarily non-decreasing: `ro` does not go down along any spine, at any depth. -/
inductive Ordered : LTm → Prop
  | lf (c : Comb) (o : Nat) : Ordered (.lf c o)
  | ap {f x : LTm} : Ordered f → Ordered x → f.ro ≤ x.ro → Ordered (.ap f x)

/-- A step never raises the rightmost-leaf origin OF AN `Ordered` TERM.  (Without `Ordered` the
sentence is false: `(K⁰ ⬝ S⁹) ⬝ S⁰` has `ro = 0` and steps to `S⁹`, `ro = 9`.) -/
theorem ro_stepL : ∀ {t t' : LTm}, Ordered t → stepL t = some t' → t'.ro ≤ t.ro := by
  intro t
  induction t with
  | lf c o => intro t' _ h; simp [stepL] at h
  | ap f x _ _ =>
    intro t' ho h
    cases ho with
    | ap hf hx hfx =>
      simp only [stepL] at h
      split at h
      · rename_i f' _
        cases h; simp [LTm.ro]
      · rename_i hnf
        have hw := whnfL_of_none hnf
        cases hw with
        | lf c o =>
          cases c with
          | cS => simp at h
          | cK => simp at h
          | cI => cases h; simp [LTm.ro]
        | S1 o y => simp at h
        | S2 o y z =>
          cases h; simp [LTm.ro]
        | K1 o y =>
          cases h
          simpa [LTm.ro] using hfx

/-- **The one-step lemma**: the inductive core of the ordering law. -/
theorem Ordered_stepL : ∀ {t t' : LTm}, Ordered t → stepL t = some t' → Ordered t' := by
  intro t
  induction t with
  | lf c o => intro t' _ h; simp [stepL] at h
  | ap f x ihf _ =>
    intro t' ho h
    cases ho with
    | ap hf hx hfx =>
      simp only [stepL] at h
      split at h
      · rename_i f' hstep
        cases h
        exact .ap (ihf hf hstep) hx (Nat.le_trans (ro_stepL hf hstep) hfx)
      · rename_i hnf
        have hw := whnfL_of_none hnf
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
          | ap hSy hz hSyz =>
            cases hSy with
            | ap _ hy _ =>
              have h1 : y.ro ≤ x.ro := Nat.le_trans (by simpa [LTm.ro] using hSyz)
                (by simpa [LTm.ro] using hfx)
              have h2 : z.ro ≤ x.ro := by simpa [LTm.ro] using hfx
              exact .ap (.ap hy hx h1) (.ap hz hx h2) (by simp [LTm.ro])
        | K1 o y =>
          cases h
          cases hf with
          | ap _ hy _ => exact hy

/-! ## Reading the spine -/

/-- The spine items, outermost last. -/
def argsL : LTm → List LTm → List LTm
  | .lf _ _, acc => acc
  | .ap f x, acc => argsL f (x :: acc)

/-- The spine items of a `Term`, outermost last. -/
def argsT : Term → List Term → List Term
  | Term.S, acc => acc
  | Term.K, acc => acc
  | Term.I, acc => acc
  | Term.app f x, acc => argsT f (x :: acc)

/-- The labelled items are the real spine items. -/
theorem argsL_erase : ∀ (t : LTm) (acc : List LTm),
    (argsL t acc).map LTm.erase = argsT t.erase (acc.map LTm.erase) := by
  intro t
  induction t with
  | lf c o => intro acc; cases c <;> simp [argsL, argsT, LTm.erase, Comb.toTerm]
  | ap f x ihf _ => intro acc; simp [argsL, argsT, LTm.erase, ihf]

/-- Auxiliary: origins along the spine, with an accumulator. -/
def spAux : LTm → List Nat → List Nat
  | .lf _ o, acc => o :: acc
  | .ap f x, acc => spAux f (x.ro :: acc)

/-- The origins along the spine of `t`, head leaf first. -/
def origins (t : LTm) : List Nat := spAux t []

theorem spAux_eq : ∀ (t : LTm) (acc : List LTm),
    spAux t (acc.map LTm.ro) = hdOrigin t :: (argsL t acc).map LTm.ro := by
  intro t
  induction t with
  | lf c o => intro acc; simp [spAux, argsL, hdOrigin]
  | ap f x ihf _ =>
    intro acc
    have := ihf (x :: acc)
    simpa [spAux, argsL, hdOrigin, LTm.ro] using this

/-- `origins` is the head leaf's origin followed by the items' origins. -/
theorem origins_eq (t : LTm) : origins t = hdOrigin t :: (argsL t []).map LTm.ro := by
  simpa [origins] using spAux_eq t []

theorem nd_spAux : ∀ (t : LTm), Ordered t → ∀ (acc : List Nat),
    NonDec acc → (∀ b, acc.head? = some b → t.ro ≤ b) → NonDec (spAux t acc) := by
  intro t
  induction t with
  | lf c o =>
    intro _ acc hacc hhd
    cases acc with
    | nil => exact .one o
    | cons b l => exact .cons (hhd b rfl) hacc
  | ap f x ihf _ =>
    intro ho acc hacc hhd
    cases ho with
    | ap hf hx hfx =>
      refine ihf hf (x.ro :: acc) ?_ ?_
      · cases acc with
        | nil => exact .one _
        | cons b l => exact .cons (hhd b rfl) hacc
      · intro b hb
        simp only [List.head?, Option.some.injEq] at hb
        subst hb
        exact hfx

/-- **The literal informal statement**, at one state: the origins are non-decreasing along the spine. -/
theorem NonDec_origins {t : LTm} (h : Ordered t) : NonDec (origins t) :=
  nd_spAux t h [] .nil (by simp)

theorem Pw_origins {t : LTm} (h : Ordered t) : Pw (origins t) := (NonDec_origins h).pw

/-! ## The simulation -/

theorem erase_stepL : ∀ (t : LTm), step? t.erase = (stepL t).map LTm.erase := by
  intro t
  induction t with
  | lf c o => cases c <;> simp [LTm.erase, Comb.toTerm, step?, stepL]
  | ap f x ihf _ =>
    cases hf : stepL f with
    | some f' =>
      have h1 : step? f.erase = some f'.erase := by rw [ihf, hf]; rfl
      simp [LTm.erase, step?, stepL, h1, hf]
    | none =>
      have hw := whnfL_of_none hf
      cases hw with
      | lf c o => cases c <;> simp [LTm.erase, Comb.toTerm, step?, stepL]
      | S1 o y => simp [LTm.erase, Comb.toTerm, step?, stepL]
      | S2 o y z => simp [LTm.erase, Comb.toTerm, step?, stepL]
      | K1 o y => simp [LTm.erase, Comb.toTerm, step?, stepL]

/-- `iter` on labelled terms. -/
def iterL : Nat → LTm → Option LTm
  | 0, t => some t
  | k + 1, t => (stepL t).bind (iterL k)

/-- The labelled run erases to the repo's run, step for step. -/
theorem erase_iterL : ∀ (k : Nat) (t : LTm), (iterL k t).map LTm.erase = iter k t.erase := by
  intro k
  induction k with
  | zero => intro t; simp [iterL, iter]
  | succ k ih =>
    intro t
    simp only [iterL, iter]
    cases hs : stepL t with
    | none =>
      have h1 : step? t.erase = none := by rw [erase_stepL, hs]; rfl
      simp [h1]
    | some u =>
      have h1 : step? t.erase = some u.erase := by rw [erase_stepL, hs]; rfl
      simp [h1, ih u]

theorem Ordered_iterL : ∀ {k : Nat} {t s : LTm}, Ordered t → iterL k t = some s → Ordered s := by
  intro k
  induction k with
  | zero => intro t s ho h; simp only [iterL, Option.some.injEq] at h; cases h; exact ho
  | succ k ih =>
    intro t s ho h
    simp only [iterL] at h
    cases hs : stepL t with
    | none => rw [hs] at h; simp at h
    | some u => rw [hs] at h; exact ih (Ordered_stepL ho hs) h

/-! ## The start term -/

/-- Label every leaf of a `Term` with `o`. -/
def lift (o : Nat) : Term → LTm
  | Term.S => .lf .cS o
  | Term.K => .lf .cK o
  | Term.I => .lf .cI o
  | Term.app f x => .ap (lift o f) (lift o x)

theorem erase_lift : ∀ (o : Nat) (t : Term), (lift o t).erase = t := by
  intro o t
  induction t with
  | S => rfl
  | K => rfl
  | I => rfl
  | app f x ihf ihx => simp [lift, LTm.erase, ihf, ihx]

theorem ro_lift : ∀ (o : Nat) (t : Term), (lift o t).ro = o := by
  intro o t
  induction t with
  | S => rfl
  | K => rfl
  | I => rfl
  | app f x _ ihx => simpa [lift, LTm.ro] using ihx

theorem Ordered_lift : ∀ (o : Nat) (t : Term), Ordered (lift o t) := by
  intro o t
  induction t with
  | S => exact .lf _ _
  | K => exact .lf _ _
  | I => exact .lf _ _
  | app f x ihf ihx => exact .ap ihf ihx (by simp [ro_lift])

/-- `acc a_i a_{i+1} ⋯`, with the leaves of `a_j` labelled `j`. -/
def startFrom : Nat → LTm → List Term → LTm
  | _, acc, [] => acc
  | i, acc, a :: as => startFrom (i + 1) (.ap acc (lift i a)) as

/-- The start term: `C a₁ ⋯ a_k` with `C`'s leaves labelled `0` and `a_i`'s labelled `i`. -/
def startL (C : Term) (as : List Term) : LTm := startFrom 1 (lift 0 C) as

theorem erase_startFrom : ∀ (as : List Term) (i : Nat) (acc : LTm),
    (startFrom i acc as).erase = as.foldl Term.app acc.erase := by
  intro as
  induction as with
  | nil => intro i acc; rfl
  | cons a as ih =>
    intro i acc
    simpa [startFrom, LTm.erase, erase_lift] using ih (i + 1) (.ap acc (lift i a))

theorem erase_startL (C : Term) (as : List Term) :
    (startL C as).erase = as.foldl Term.app C := by
  have h := erase_startFrom as 1 (lift 0 C)
  rw [erase_lift] at h
  simpa [startL] using h

theorem Ordered_startFrom : ∀ (as : List Term) (i : Nat) (acc : LTm),
    Ordered acc → acc.ro ≤ i → Ordered (startFrom i acc as) := by
  intro as
  induction as with
  | nil => intro i acc ho _; exact ho
  | cons a as ih =>
    intro i acc ho hle
    refine ih (i + 1) (.ap acc (lift i a)) (.ap ho (Ordered_lift i a) ?_) ?_
    · rw [ro_lift]; exact hle
    · simp [LTm.ro, ro_lift]

theorem Ordered_startL (C : Term) (as : List Term) : Ordered (startL C as) :=
  Ordered_startFrom as 1 (lift 0 C) (Ordered_lift 0 C) (by rw [ro_lift]; omega)

/-! ## The run-level statement -/

theorem iter_le : ∀ (k n : Nat) (t u : Term), k ≤ n → iter n t = some u → ∃ v, iter k t = some v := by
  intro k
  induction k with
  | zero => intro n t u _ _; exact ⟨t, rfl⟩
  | succ k ih =>
    intro n t u hkn h
    cases n with
    | zero => exact absurd hkn (by omega)
    | succ n =>
      simp only [iter] at h
      cases hs : step? t with
      | none => rw [hs] at h; simp at h
      | some t₁ =>
        rw [hs] at h
        obtain ⟨v, hv⟩ := ih n t₁ u (by omega) h
        exact ⟨v, by simp [iter, hs, hv]⟩

/--
**The ordering law for an arbitrary ordered labelling.**  Nothing below needs the particular labelling of
`startL`: any labelled term whose origins start out ordered keeps them ordered for the whole head run.  In
particular this covers `t17.py`'s labelling, which gives origin `0` to the interior `S` leaves of an argument
and `i` only to its rightmost marker (also an ordered start).
-/
theorem ordering_law_gen (t : LTm) (ho : Ordered t) (k : Nat) {u : Term}
    (h : iter k t.erase = some u) :
    ∃ s : LTm, iterL k t = some s ∧ s.erase = u ∧ Ordered s ∧
      NonDec (origins s) ∧ Pw (origins s) := by
  have hmap : (iterL k t).map LTm.erase = some u := by rw [erase_iterL]; exact h
  cases hs : iterL k t with
  | none => rw [hs] at hmap; simp at hmap
  | some s =>
    rw [hs] at hmap
    simp only [Option.map_some, Option.some.injEq] at hmap
    have ho' : Ordered s := Ordered_iterL ho hs
    exact ⟨s, rfl, hmap, ho', NonDec_origins ho', Pw_origins ho'⟩

/--
**The ordering law**, at the state reached after `k` steps of the head run of `C a₁ ⋯ a_k`.

The labelled run `iterL k (startL C as)` is pinned to the real run by `erase_startL` together with
`erase_iterL` (and `s.erase = u` below): it is the same run, with origins carried along.  At its state `s`
the origins along the spine are non-decreasing (`NonDec`), hence each item's origin is at most every later
item's (`Pw`), and the invariant holds hereditarily inside every item (`Ordered`).
-/
theorem ordering_law (C : Term) (as : List Term) (k : Nat) {u : Term}
    (h : iter k (as.foldl Term.app C) = some u) :
    ∃ s : LTm, iterL k (startL C as) = some s ∧ s.erase = u ∧ Ordered s ∧
      NonDec (origins s) ∧ Pw (origins s) :=
  ordering_law_gen (startL C as) (Ordered_startL C as) k (by rw [erase_startL]; exact h)

/--
**The ordering law over `Hd`**: along a head run `Hd n (C a₁ ⋯ a_k) u`, every state — at every `k ≤ n` —
has non-decreasing origins along its spine.
-/
theorem ordering_law_hd (C : Term) (as : List Term) {n : Nat} {u : Term}
    (h : ParityStack.Hd n (as.foldl Term.app C) u) (k : Nat) (hk : k ≤ n) :
    ∃ s : LTm, iterL k (startL C as) = some s ∧ iter k (as.foldl Term.app C) = some s.erase ∧
      Ordered s ∧ NonDec (origins s) ∧ Pw (origins s) := by
  obtain ⟨v, hv⟩ := iter_le k n _ u hk h.iter.1
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := ordering_law C as k hv
  exact ⟨s, h1, by rw [hv, h2], h3, h4, h5⟩

/-- The last state of the head run. -/
theorem ordering_law_hd_last (C : Term) (as : List Term) {n : Nat} {u : Term}
    (h : ParityStack.Hd n (as.foldl Term.app C) u) :
    ∃ s : LTm, iterL n (startL C as) = some s ∧ s.erase = u ∧ Ordered s ∧
      NonDec (origins s) ∧ Pw (origins s) :=
  ordering_law C as n h.iter.1

/-! ## Worked examples: the definitions are not vacuous

`a₁ a₂ a₃` below are the three arguments (each the one-leaf term `S`, labelled `1`, `2`, `3`).
-/

-- `S a₁ a₂ a₃`: the head leaf of `C = S` has origin `0`, the three items have origins `1, 2, 3`.
#guard origins (startL Term.S [Term.S, Term.S, Term.S]) = [0, 1, 2, 3]

-- After one step the state is `a₁ a₃ (a₂ a₃)`: head `a₁` (origin 1), items `a₃` and `a₂ a₃` (origin 3).
#guard (iterL 1 (startL Term.S [Term.S, Term.S, Term.S])).map origins = some [1, 3, 3]

-- The labelled run erases to the real run.
#guard (iterL 1 (startL Term.S [Term.S, Term.S, Term.S])).map LTm.erase
     = iter 1 (Term.S ⬝ Term.S ⬝ Term.S ⬝ Term.S)

-- `C`'s own spine items count as items, with origin `0`: `(S S) a₁` has origins `[0, 0, 1]`.
#guard origins (startL (Term.S ⬝ Term.S) [Term.S]) = [0, 0, 1]

/-! ### What actually certifies the labels as origins (Wizard, 2026-12-22, finding F1)

`erase_stepL` does NOT do it: `erase` forgets the labels, so a `stepL` that zeroed every output label, or
swapped `y`'s and `z`'s labels in the S rule, would satisfy it unchanged.  What it DOES exclude is a `stepL`
that stalls early or permutes the S rule's arguments.  The labelling is certified instead by the two facts
below -- `stepL` never consults a label, and a step invents none -- plus inspection of `stepL`'s six lines for
the one residual freedom (a positional permutation of existing labels).  The full ancestor statement ("each
leaf's label is its ancestor leaf's label in the start term") still has no formal counterpart here.
Both lemmas are the reviewer's, lifted from his probe file and recompiled here. -/

def relab (σ : Nat → Nat) : LTm → LTm
  | .lf c o => .lf c (σ o)
  | .ap f x => .ap (relab σ f) (relab σ x)

theorem erase_relab : ∀ (σ : Nat → Nat) (t : LTm), (relab σ t).erase = t.erase := by
  intro σ t
  induction t with
  | lf c o => cases c <;> rfl
  | ap f x ihf ihx => simp [relab, LTm.erase, ihf, ihx]

theorem stepL_relab : ∀ (σ : Nat → Nat) (t : LTm), stepL (relab σ t) = (stepL t).map (relab σ) := by
  intro σ t
  induction t with
  | lf c o => simp [relab, stepL]
  | ap f x ihf _ =>
    cases hf : stepL f with
    | some f' => simp [relab, stepL, ihf, hf]
    | none =>
      have hw := whnfL_of_none hf
      cases hw with
      | lf c o => cases c <;> simp [relab, stepL, ihf, hf]
      | S1 o y => simp [relab, stepL, ihf, hf]
      | S2 o y z => simp [relab, stepL, ihf, hf]
      | K1 o y => simp [relab, stepL, ihf, hf]

/-! ### 2. Honesty of the labelling, half two: a step INVENTS no label. -/

def labels : LTm → List Nat
  | .lf _ o => [o]
  | .ap f x => labels f ++ labels x

theorem labels_stepL : ∀ {t t' : LTm}, stepL t = some t' → ∀ o ∈ labels t', o ∈ labels t := by
  intro t
  induction t with
  | lf c o => intro t' h; simp [stepL] at h
  | ap f x ihf _ =>
    intro t' h
    simp only [stepL] at h
    split at h
    · rename_i f' hstep
      cases h
      intro o ho
      simp only [labels, List.mem_append] at ho ⊢
      rcases ho with ho | ho
      · exact Or.inl (ihf hstep o ho)
      · exact Or.inr ho
    · rename_i hnf
      have hw := whnfL_of_none hnf
      cases hw with
      | lf c o =>
        cases c with
        | cS => simp at h
        | cK => simp at h
        | cI => cases h; intro p hp; simp only [labels, List.mem_append]; exact Or.inr hp
      | S1 o y => simp at h
      | S2 o y z =>
        cases h
        intro p hp
        simp only [labels, List.mem_append] at hp ⊢
        rcases hp with (hy | hx) | (hz | hx)
        · exact Or.inl (Or.inl (Or.inr hy))
        · exact Or.inr hx
        · exact Or.inl (Or.inr hz)
        · exact Or.inr hx
      | K1 o y =>
        cases h
        intro p hp
        simp only [labels, List.mem_append] at hp ⊢
        exact Or.inl (Or.inr hp)

theorem labels_iterL : ∀ {k : Nat} {t s : LTm}, iterL k t = some s → ∀ o ∈ labels s, o ∈ labels t := by
  intro k
  induction k with
  | zero => intro t s h; simp only [iterL, Option.some.injEq] at h; cases h; exact fun o ho => ho
  | succ k ih =>
    intro t s h
    simp only [iterL] at h
    cases hs : stepL t with
    | none => rw [hs] at h; simp at h
    | some u => rw [hs] at h; exact fun o ho => labels_stepL hs o (ih h o ho)


/-! ### Ties to the library, and the law without existentials (Wizard's ship list, 2026-12-22) -/

theorem argsT_spine : ∀ (t : Term) (acc : List Term), argsT t acc = HnfSound.spine t ++ acc := by
  intro t
  induction t with
  | S => intro acc; rfl
  | K => intro acc; rfl
  | I => intro acc; rfl
  | app f x ihf _ => intro acc; simpa [argsT, HnfSound.spine] using ihf (x :: acc)

theorem origins_length (t : LTm) : (origins t).length = (argsT t.erase []).length + 1 := by
  have h := argsL_erase t []
  have h2 : ((argsL t []).map LTm.erase).length = (argsT t.erase []).length := by rw [h]; simp
  rw [origins_eq]
  simp at h2 ⊢
  exact h2

/-- The state of the labelled run, as a function: no existential for a reader to mistake. -/
def stateL (C : Term) (as : List Term) (k : Nat) : Option LTm := iterL k (startL C as)

theorem stateL_erase (C : Term) (as : List Term) (k : Nat) :
    (stateL C as k).map LTm.erase = iter k (as.foldl Term.app C) := by
  simp only [stateL, erase_iterL, erase_startL]

/-- **The ordering law, stated without an existential.**  Every state of the labelled run is `Ordered`, and
its origins are non-decreasing along the spine; `stateL_erase` says that run IS the real one. -/
theorem ordering_law_state (C : Term) (as : List Term) (k : Nat) {s : LTm}
    (h : stateL C as k = some s) : Ordered s ∧ NonDec (origins s) ∧ Pw (origins s) :=
  let ho := Ordered_iterL (Ordered_startL C as) h
  ⟨ho, NonDec_origins ho, (NonDec_origins ho).pw⟩

end SpineOrder

