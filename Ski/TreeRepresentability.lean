import Ski.IntensionalCodeDiagonal

/-!
# μ-Recursive Soundness, Injective Numbering, & Scott–Curry / Halting Undecidability in Tree Calculus (`Δ`)

Building on Barry Jay's Tree Calculus (`Ski/TreeCalc.lean`, `Ski/TreeIntensional.lean`,
`Ski/TreeDynamics.lean`, `Ski/TreeComputability.lean`, and `Ski/IntensionalCodeDiagonal.lean`;
see B. Jay, *Reflective Programs in Tree Calculus* (2020–2021), pp. 27, 37, 48, 86, 124–125, and
Coq `https://github.com/barry-jay-personal/tree-calculus`, `Extensional_Programs.v` l. 309–774
for μ-recursive representability), Kleene (1936), and Barendregt (1984), this module mechanizes
the bridge from internal code-level diagonalization
(`IntensionalCodeDiagonal.tree_no_internal_decider_on_codes`) to Scott–Curry and halting /
convertibility undecidability relative to `MuRec` (with Church–Turing relating `MuRec` to
algorithms), all strictly constructive (`∅` / `{propext}` / `{propext, Quot.sound}` only, zero
`Classical.choice`, zero `Classical.em`, zero `native_decide`):

## Part 1 — Inductive μ-Recursive Functions (`MuRec`, `MuEval`) & One-Directional Soundness
- **`MuRec`** & **`MuEval : MuRec → List Nat → Nat → Prop`**: inductive syntax and big-step
  semantics of the six μ-recursive constructors (`zero`, `succ`, `proj`, `comp`, `primRec`, `mu`)
  on `List Nat` (Jay defines `recfun` with the same six constructors in `Extensional_Programs.v`
  l. 309–774).
- **Jay's chain numerals (`scottT n`) & fork-encoded argument lists (`listT xs`)**:
  `scottT 0 := Δ`, `scottT (n + 1) := Δ ▲ scottT n` (Barry Jay's **chains**, book p. 27 &
  Ex. 6 p. 37 — retained under the identifier `scottT` for audit compatibility; not Scott
  numerals); `listT [] := Δ`, `listT (h :: t) := Δ ▲ h ▲ listT t` (book p. 48).
- **`compileMu : MuRec → TreeTerm`** & **`compileMu_sound`** (`{propext, Quot.sound}` only):
  one-directional soundness (computes every defined value of `f`:
  `MuEval f xs v → TreeSteps (compileMu f ▲ listT (xs.map scottT)) (scottT v)`). Note that the
  converse is **false** for this non-strict compiler (e.g., `comp zero [mu succ]` on `[0]` and
  `succ` on `[]` have no `MuEval` value yet reduce to chains) and compiled trees need not be in
  normal form (see `Ski/TreeTheorem77.lean` and `Ski/TreeReductionMuRec.lean` for strict
  normal-program adequacy and `wn_iff_defined`). That
  μ-recursive functions are definable in tree calculus is Jay's (book p. 48; Coq
  `rf_to_tree_preserves_eval`).

## Part 2 — Injective Numbering (`encTree`) & Internal Encoder (`astToNatT`)
- **`encTree : TreeTerm → Nat`** (`encTree Δ = 0`, `encTree (f ▲ a) = 2 ^ encTree f * (2 * encTree a + 1)`),
  proved injective (`encTree_inj`; bijectivity is proved in `Ski/TreeTheorem77.lean`).
- **`astToNatT : TreeTerm`** & **`astToNatT_spec`** (`{propext, Quot.sound}` only):
  `∀ t : TreeTerm, TreeSteps (astToNatT ▲ astTree t) (scottT (encTree t))` (existence of a
  program-numbering function is asserted by Jay on p. 125; `astToNatT` operates on quotations
  `astTree t` of arbitrary closed trees).

## Part 3 — Scott–Curry & Normalizability / Convertibility Undecidability Relative to `MuRec`
- **`tree_scott_curry_murec`** (`{propext, Quot.sound}` only): for any non-trivial `TreeConv`-invariant
  predicate `P : TreeTerm → Prop`, no `MuRec` function `f` decides `P` from the number
  `encTree t` (`∀ t, (P t → MuEval f [encTree t] 1) ∧ (¬ P t → MuEval f [encTree t] 0)`).
- **`tree_wn_murec_undecidable`**: no `MuRec` function decides `TreeWN` (having a normal form)
  from `encTree t`.
- **`tree_conv_murec_undecidable`**: for every `t₀ : TreeTerm`, no `MuRec` function decides
  `TreeConv t t₀` from `encTree t`.
-/

set_option autoImplicit false

namespace TreeRepresentability

open TreeCalc TreeIntensional TreeDynamics TreeComputability IntensionalCodeDiagonal

/-! ## Part 1: Inductive μ-Recursive Functions (`MuRec`, `MuEval`) & One-Directional `{Δ}` Soundness -/

section MuRecSyntax

/-- Inductive syntax of μ-recursive functions on `List Nat` (cf. Jay's `recfun`,
`Extensional_Programs.v` l. 309–774). -/
inductive MuRec : Type
  | zero : MuRec
  | succ : MuRec
  | proj (i : Nat) : MuRec
  | comp (f : MuRec) (gs : List MuRec) : MuRec
  | primRec (base step : MuRec) : MuRec
  | mu (f : MuRec) : MuRec

mutual
  /-- Big-step evaluation of `MuRec` on `List Nat` inputs. -/
  inductive MuEval : MuRec → List Nat → Nat → Prop
    | zero (xs : List Nat) : MuEval .zero xs 0
    | succ (n : Nat) (xs : List Nat) : MuEval .succ (n :: xs) (n + 1)
    | proj (i : Nat) (xs : List Nat) : MuEval (.proj i) xs (xs.getD i 0)
    | comp {f : MuRec} {gs : List MuRec} {xs vs : List Nat} {v : Nat} :
        MuEvalList gs xs vs → MuEval f vs v → MuEval (.comp f gs) xs v
    | primRec_zero {base step : MuRec} {xs : List Nat} {v : Nat} :
        MuEval base xs v → MuEval (.primRec base step) (0 :: xs) v
    | primRec_succ {base step : MuRec} {n : Nat} {xs : List Nat} {r v : Nat} :
        MuEval (.primRec base step) (n :: xs) r →
        MuEval step (n :: r :: xs) v →
        MuEval (.primRec base step) ((n + 1) :: xs) v
    | mu {f : MuRec} {xs : List Nat} {m : Nat} {w : Nat → Nat} :
        (∀ j, j < m → MuEval f (j :: xs) (w j + 1)) →
        MuEval f (m :: xs) 0 →
        MuEval (.mu f) xs m

  /-- Pointwise evaluation of a list of `MuRec` functions on shared inputs `xs`. -/
  inductive MuEvalList : List MuRec → List Nat → List Nat → Prop
    | nil (xs : List Nat) : MuEvalList [] xs []
    | cons {g : MuRec} {gs : List MuRec} {xs vs : List Nat} {v : Nat} :
        MuEval g xs v → MuEvalList gs xs vs → MuEvalList (g :: gs) xs (v :: vs)
end

end MuRecSyntax

section TreeDataAndCombinators

/-- Barry Jay's chain numerals (`Δ^n Δ`, book p. 27, Ex. 6 p. 37): `0 ↦ Δ`, `n + 1 ↦ Δ ▲ scottT n`
(identifier `scottT` retained for audit compatibility; not Scott numerals). -/
def scottT : Nat → TreeTerm
  | 0 => Δ
  | n + 1 => Δ ▲ scottT n

/-- Fork-encoded lists in Tree Calculus (`Δ`): `[] ↦ Δ`, `h :: t ↦ Δ ▲ h ▲ listT t`. -/
def listT : List TreeTerm → TreeTerm
  | [] => Δ
  | h :: t => Δ ▲ h ▲ listT t

/-- `natCaseT z s ▲ scottT 0 →* z` and `natCaseT z s ▲ scottT (n + 1) →* s ▲ scottT n`. -/
def natCaseT (z s : TreeTerm) : TreeTerm := triage3 ▲ z ▲ s ▲ Δ

theorem natCaseT_zero (z s : TreeTerm) : TreeSteps (natCaseT z s ▲ scottT 0) z :=
  (triage3_steps z s Δ Δ).trans (triageTree_leaf z s Δ)

theorem natCaseT_succ (z s : TreeTerm) (n : Nat) :
    TreeSteps (natCaseT z s ▲ scottT (n + 1)) (s ▲ scottT n) :=
  (triage3_steps z s Δ (Δ ▲ scottT n)).trans (triageTree_stem (scottT n) z s Δ)

/-- `forkCaseT h ▲ (Δ ▲ w ▲ x) →* h ▲ w ▲ x`. -/
def forkCaseT (h : TreeTerm) : TreeTerm := triage3 ▲ Δ ▲ Δ ▲ h

theorem forkCaseT_fork (h w x : TreeTerm) :
    TreeSteps (forkCaseT h ▲ (Δ ▲ w ▲ x)) (h ▲ w ▲ x) :=
  (triage3_steps Δ Δ h (Δ ▲ w ▲ x)).trans (triageTree_fork w x Δ Δ h)

/-- `headT ▲ listT [] →* Δ` and `headT ▲ listT (h :: t) →* h`. -/
def headT : TreeTerm := triage3 ▲ Δ ▲ Δ ▲ K_t

theorem headT_nil : TreeSteps (headT ▲ listT []) Δ :=
  (triage3_steps Δ Δ K_t Δ).trans (triageTree_leaf Δ Δ K_t)

theorem headT_cons (h : TreeTerm) (t : List TreeTerm) :
    TreeSteps (headT ▲ listT (h :: t)) h :=
  ((triage3_steps Δ Δ K_t (Δ ▲ h ▲ listT t)).trans (triageTree_fork h (listT t) Δ Δ K_t)).trans
    (K_t_steps h (listT t))

/-- `tailT ▲ listT [] →* Δ` and `tailT ▲ listT (h :: t) →* listT t`. -/
def tailT : TreeTerm := triage3 ▲ Δ ▲ Δ ▲ falseT

theorem tailT_nil : TreeSteps (tailT ▲ listT []) (listT []) :=
  (triage3_steps Δ Δ falseT Δ).trans (triageTree_leaf Δ Δ falseT)

theorem tailT_cons (h : TreeTerm) (t : List TreeTerm) :
    TreeSteps (tailT ▲ listT (h :: t)) (listT t) :=
  ((triage3_steps Δ Δ falseT (Δ ▲ h ▲ listT t)).trans (triageTree_fork h (listT t) Δ Δ falseT)).trans
    (falseT_steps h (listT t))

/-- `projT i ▲ listT (xs.map scottT) →* scottT (xs.getD i 0)`. -/
def projT : Nat → TreeTerm
  | 0 => headT
  | i + 1 => B_t ▲ projT i ▲ tailT

theorem projT_spec : ∀ (i : Nat) (xs : List Nat),
    TreeSteps (projT i ▲ listT (xs.map scottT)) (scottT (xs.getD i 0)) := by
  intro i
  induction i with
  | zero =>
    intro xs
    cases xs with
    | nil => exact headT_nil
    | cons x rest => exact headT_cons (scottT x) (rest.map scottT)
  | succ i ih =>
    intro xs
    cases xs with
    | nil =>
      exact (B_t_steps (projT i) tailT (listT [])).trans
        ((TreeSteps.appR (projT i) tailT_nil).trans (ih []))
    | cons x rest =>
      exact (B_t_steps (projT i) tailT (listT (scottT x :: rest.map scottT))).trans
        ((TreeSteps.appR (projT i) (tailT_cons (scottT x) (rest.map scottT))).trans (ih rest))

/-! ### Primitive Recursion Combinator (`primRecT`) -/

/-- For `s, r, rest, m`: `prSuccBody s r rest ▲ m →* s ▲ (Δ ▲ m ▲ (Δ ▲ (r ▲ (Δ ▲ m ▲ rest)) ▲ rest))`. -/
def prSuccBody (s r rest : TreeTerm) : TreeTerm :=
  B_t ▲ s ▲ (S_t ▲ Δ ▲ (S_t ▲ (B_t ▲ Δ ▲ (B_t ▲ r ▲ (C_t ▲ Δ ▲ rest))) ▲ (K_t ▲ rest)))

theorem prSuccBody_steps (s r rest m : TreeTerm) :
    TreeSteps (prSuccBody s r rest ▲ m)
      (s ▲ (Δ ▲ m ▲ (Δ ▲ (r ▲ (Δ ▲ m ▲ rest)) ▲ rest))) := by
  have h1 : TreeSteps (prSuccBody s r rest ▲ m)
      (s ▲ ((S_t ▲ Δ ▲ (S_t ▲ (B_t ▲ Δ ▲ (B_t ▲ r ▲ (C_t ▲ Δ ▲ rest))) ▲ (K_t ▲ rest))) ▲ m)) :=
    B_t_steps s _ m
  have h2 : TreeSteps ((S_t ▲ Δ ▲ (S_t ▲ (B_t ▲ Δ ▲ (B_t ▲ r ▲ (C_t ▲ Δ ▲ rest))) ▲ (K_t ▲ rest))) ▲ m)
      ((Δ ▲ m) ▲ ((S_t ▲ (B_t ▲ Δ ▲ (B_t ▲ r ▲ (C_t ▲ Δ ▲ rest))) ▲ (K_t ▲ rest)) ▲ m)) :=
    S_t_steps Δ _ m
  have h3 : TreeSteps ((S_t ▲ (B_t ▲ Δ ▲ (B_t ▲ r ▲ (C_t ▲ Δ ▲ rest))) ▲ (K_t ▲ rest)) ▲ m)
      (((B_t ▲ Δ ▲ (B_t ▲ r ▲ (C_t ▲ Δ ▲ rest))) ▲ m) ▲ (K_t ▲ rest ▲ m)) :=
    S_t_steps _ (K_t ▲ rest) m
  have h4 : TreeSteps ((B_t ▲ Δ ▲ (B_t ▲ r ▲ (C_t ▲ Δ ▲ rest))) ▲ m)
      (Δ ▲ (r ▲ (Δ ▲ m ▲ rest))) :=
    (B_t_steps Δ (B_t ▲ r ▲ (C_t ▲ Δ ▲ rest)) m).trans
      (TreeSteps.appR Δ ((B_t_steps r (C_t ▲ Δ ▲ rest) m).trans
        (TreeSteps.appR r (C_t_steps Δ rest m))))
  have h5 : TreeSteps (K_t ▲ rest ▲ m) rest := K_t_steps rest m
  exact h1.trans (TreeSteps.appR s (h2.trans (TreeSteps.appR (Δ ▲ m) (h3.trans (TreeSteps.app h4 h5)))))

/-- Abstract `rest` out of `prSuccBody s r rest`: `prSuccAbs s r ▲ rest →* prSuccBody s r rest`.
Equivalently, `prSuccAbs s r ▲ rest ▲ m →* s ▲ (Δ ▲ m ▲ (Δ ▲ (r ▲ (Δ ▲ m ▲ rest)) ▲ rest))`. -/
def prSuccAbs (s r : TreeTerm) : TreeTerm :=
  B_t ▲ (B_t ▲ s) ▲
    (B_t ▲ (S_t ▲ Δ) ▲
      (S_t ▲ (B_t ▲ S_t ▲ (B_t ▲ (B_t ▲ Δ) ▲ (B_t ▲ (B_t ▲ r) ▲ (C_t ▲ Δ)))) ▲ K_t))

theorem prSuccAbs_steps (s r rest m : TreeTerm) :
    TreeSteps (prSuccAbs s r ▲ rest ▲ m)
      (s ▲ (Δ ▲ m ▲ (Δ ▲ (r ▲ (Δ ▲ m ▲ rest)) ▲ rest))) := by
  have hinner : TreeSteps
      ((S_t ▲ (B_t ▲ S_t ▲ (B_t ▲ (B_t ▲ Δ) ▲ (B_t ▲ (B_t ▲ r) ▲ (C_t ▲ Δ)))) ▲ K_t) ▲ rest)
      (S_t ▲ (B_t ▲ Δ ▲ (B_t ▲ r ▲ (C_t ▲ Δ ▲ rest))) ▲ (K_t ▲ rest)) :=
    (S_t_steps _ K_t rest).trans
      (TreeSteps.appL (K_t ▲ rest)
        ((B_t_steps S_t _ rest).trans
          (TreeSteps.appR S_t
            ((B_t_steps (B_t ▲ Δ) _ rest).trans
              (TreeSteps.appR (B_t ▲ Δ)
                ((B_t_steps (B_t ▲ r) (C_t ▲ Δ) rest)))))))
  have hbody : TreeSteps (prSuccAbs s r ▲ rest) (prSuccBody s r rest) :=
    (B_t_steps (B_t ▲ s) _ rest).trans
      (TreeSteps.appR (B_t ▲ s)
        ((B_t_steps (S_t ▲ Δ) _ rest).trans (TreeSteps.appR (S_t ▲ Δ) hinner)))
  exact (TreeSteps.appL m hbody).trans (prSuccBody_steps s r rest m)

/-- `mkNatCase z s n →* triage3 ▲ z ▲ s ▲ Δ ▲ n`. -/
def mkNatCase : TreeTerm := C_t ▲ (B_t ▲ C_t ▲ triage3) ▲ Δ

theorem mkNatCase_steps (z s n : TreeTerm) :
    TreeSteps (mkNatCase ▲ z ▲ s ▲ n) (triageTree ▲ n ▲ z ▲ s ▲ Δ) :=
  (TreeSteps.appL n (TreeSteps.appL s (C_t_steps (B_t ▲ C_t ▲ triage3) Δ z))).trans
    ((TreeSteps.appL n (TreeSteps.appL s (TreeSteps.appL Δ (B_t_steps C_t triage3 z)))).trans
      ((TreeSteps.appL n (C_t_steps (triage3 ▲ z) Δ s)).trans (triage3_steps z s Δ n)))

/-- Clean handler: `prDispatch b s r ▲ n ▲ rest →* triageTree ▲ n ▲ (b ▲ rest) ▲ (prSuccAbs s r ▲ rest) ▲ Δ`. -/
def prDispatch (b s r : TreeTerm) : TreeTerm :=
  C_t ▲ (S_t ▲ (B_t ▲ mkNatCase ▲ b) ▲ (prSuccAbs s r))

theorem prDispatch_steps (b s r n rest : TreeTerm) :
    TreeSteps (prDispatch b s r ▲ n ▲ rest)
      (triageTree ▲ n ▲ (b ▲ rest) ▲ (prSuccAbs s r ▲ rest) ▲ Δ) :=
  (C_t_steps _ n rest).trans
    ((TreeSteps.appL n
      ((S_t_steps (B_t ▲ mkNatCase ▲ b) (prSuccAbs s r) rest).trans
        (TreeSteps.appL (prSuccAbs s r ▲ rest) (B_t_steps mkNatCase b rest)))).trans
      (mkNatCase_steps (b ▲ rest) (prSuccAbs s r ▲ rest) n))

/-- Abstract `r` out of `forkCaseT (prDispatch b s r)`:
`primRecStep b s ▲ r ▲ xsT →* forkCaseT (prDispatch b s r) ▲ xsT`. -/
def prSuccAbsComb (s : TreeTerm) : TreeTerm :=
  B_t ▲ (B_t ▲ (B_t ▲ s)) ▲
    (B_t ▲ (B_t ▲ (S_t ▲ Δ)) ▲
      (B_t ▲ (C_t ▲ S_t ▲ K_t) ▲
        (B_t ▲ (B_t ▲ S_t) ▲
          (B_t ▲ (B_t ▲ (B_t ▲ Δ)) ▲ (C_t ▲ (B_t ▲ B_t ▲ B_t) ▲ (C_t ▲ Δ))))))

theorem prSuccAbsComb_steps (s r : TreeTerm) :
    TreeSteps (prSuccAbsComb s ▲ r) (prSuccAbs s r) := by
  have h1 : TreeSteps ((C_t ▲ (B_t ▲ B_t ▲ B_t) ▲ (C_t ▲ Δ)) ▲ r)
      (B_t ▲ (B_t ▲ r) ▲ (C_t ▲ Δ)) :=
    (C_t_steps (B_t ▲ B_t ▲ B_t) (C_t ▲ Δ) r).trans
      (TreeSteps.appL (C_t ▲ Δ) (B_t_steps B_t B_t r))
  have h2 : TreeSteps ((B_t ▲ (B_t ▲ (B_t ▲ Δ)) ▲ (C_t ▲ (B_t ▲ B_t ▲ B_t) ▲ (C_t ▲ Δ))) ▲ r)
      (B_t ▲ (B_t ▲ Δ) ▲ (B_t ▲ (B_t ▲ r) ▲ (C_t ▲ Δ))) :=
    (B_t_steps (B_t ▲ (B_t ▲ Δ)) _ r).trans (TreeSteps.appR (B_t ▲ (B_t ▲ Δ)) h1)
  have h3 : TreeSteps ((B_t ▲ (B_t ▲ S_t) ▲ _) ▲ r)
      (B_t ▲ S_t ▲ (B_t ▲ (B_t ▲ Δ) ▲ (B_t ▲ (B_t ▲ r) ▲ (C_t ▲ Δ)))) :=
    (B_t_steps (B_t ▲ S_t) _ r).trans (TreeSteps.appR (B_t ▲ S_t) h2)
  have h4 : TreeSteps ((B_t ▲ (C_t ▲ S_t ▲ K_t) ▲ _) ▲ r)
      (S_t ▲ (B_t ▲ S_t ▲ (B_t ▲ (B_t ▲ Δ) ▲ (B_t ▲ (B_t ▲ r) ▲ (C_t ▲ Δ)))) ▲ K_t) :=
    (B_t_steps (C_t ▲ S_t ▲ K_t) _ r).trans
      ((TreeSteps.appR (C_t ▲ S_t ▲ K_t) h3).trans (C_t_steps S_t K_t _))
  exact (B_t_steps (B_t ▲ (B_t ▲ s)) _ r).trans
    (TreeSteps.appR (B_t ▲ (B_t ▲ s))
      ((B_t_steps (B_t ▲ (S_t ▲ Δ)) _ r).trans (TreeSteps.appR (B_t ▲ (S_t ▲ Δ)) h4)))

def primRecStep (b s : TreeTerm) : TreeTerm :=
  B_t ▲ (triage3 ▲ Δ ▲ Δ) ▲ (B_t ▲ C_t ▲ (B_t ▲ (S_t ▲ (B_t ▲ mkNatCase ▲ b)) ▲ prSuccAbsComb s))

theorem primRecStep_steps (b s r xsT : TreeTerm) :
    TreeSteps (primRecStep b s ▲ r ▲ xsT) (forkCaseT (prDispatch b s r) ▲ xsT) := by
  have h : TreeSteps (primRecStep b s ▲ r) (forkCaseT (prDispatch b s r)) :=
    (B_t_steps (triage3 ▲ Δ ▲ Δ) _ r).trans
      (TreeSteps.appR (triage3 ▲ Δ ▲ Δ)
        ((B_t_steps C_t _ r).trans
          (TreeSteps.appR C_t
            ((B_t_steps (S_t ▲ (B_t ▲ mkNatCase ▲ b)) (prSuccAbsComb s) r).trans
              (TreeSteps.appR (S_t ▲ (B_t ▲ mkNatCase ▲ b)) (prSuccAbsComb_steps s r))))))
  exact TreeSteps.appL xsT h

/-- Primitive recursion combinator `primRecT b s := Theta_t ▲ primRecStep b s`. -/
def primRecT (b s : TreeTerm) : TreeTerm := Theta_t ▲ primRecStep b s

theorem primRecT_zero (b s rest : TreeTerm) :
    TreeSteps (primRecT b s ▲ (Δ ▲ scottT 0 ▲ rest)) (b ▲ rest) :=
  (TreeSteps.appL (Δ ▲ scottT 0 ▲ rest) (Theta_t_steps (primRecStep b s))).trans
    ((primRecStep_steps b s (primRecT b s) (Δ ▲ scottT 0 ▲ rest)).trans
      ((forkCaseT_fork (prDispatch b s (primRecT b s)) (scottT 0) rest).trans
        ((prDispatch_steps b s (primRecT b s) (scottT 0) rest).trans
          (triageTree_leaf (b ▲ rest) (prSuccAbs s (primRecT b s) ▲ rest) Δ))))

theorem primRecT_succ (b s rest : TreeTerm) (n : Nat) :
    TreeSteps (primRecT b s ▲ (Δ ▲ scottT (n + 1) ▲ rest))
      (s ▲ (Δ ▲ scottT n ▲ (Δ ▲ (primRecT b s ▲ (Δ ▲ scottT n ▲ rest)) ▲ rest))) :=
  (TreeSteps.appL (Δ ▲ scottT (n + 1) ▲ rest) (Theta_t_steps (primRecStep b s))).trans
    ((primRecStep_steps b s (primRecT b s) (Δ ▲ scottT (n + 1) ▲ rest)).trans
      ((forkCaseT_fork (prDispatch b s (primRecT b s)) (scottT (n + 1)) rest).trans
        ((prDispatch_steps b s (primRecT b s) (scottT (n + 1)) rest).trans
          ((triageTree_stem (scottT n) (b ▲ rest) (prSuccAbs s (primRecT b s) ▲ rest) Δ).trans
            (prSuccAbs_steps s (primRecT b s) rest (scottT n))))))

/-! ### Unbounded Minimization Combinator (`muT`) -/

/-- `muLoopStep f ▲ r ▲ k ▲ xsT →* triageTree ▲ (f ▲ (Δ ▲ k ▲ xsT)) ▲ k ▲ (K_t ▲ (r ▲ (Δ ▲ k) ▲ xsT)) ▲ Δ`. -/
def muStep1 (f r k xsT : TreeTerm) : TreeTerm :=
  triageTree ▲ (f ▲ (Δ ▲ k ▲ xsT)) ▲ k ▲ (K_t ▲ (r ▲ (Δ ▲ k) ▲ xsT)) ▲ Δ

/-- Helper: `muArgCombiner f r k xsT`:
`muLoopStep f ▲ r ▲ k ▲ xsT →* mkNatCase ▲ k ▲ (K_t ▲ (r ▲ (Δ ▲ k) ▲ xsT)) ▲ (f ▲ (Δ ▲ k ▲ xsT))`. -/
def muBody (f r k : TreeTerm) : TreeTerm :=
  S_t ▲ (B_t ▲ (mkNatCase ▲ k) ▲ (B_t ▲ K_t ▲ (r ▲ (Δ ▲ k)))) ▲ (B_t ▲ f ▲ (Δ ▲ k))

theorem muBody_steps (f r k xsT : TreeTerm) :
    TreeSteps (muBody f r k ▲ xsT) (muStep1 f r k xsT) :=
  (S_t_steps (B_t ▲ (mkNatCase ▲ k) ▲ (B_t ▲ K_t ▲ (r ▲ (Δ ▲ k)))) (B_t ▲ f ▲ (Δ ▲ k)) xsT).trans
    ((TreeSteps.app
      ((B_t_steps (mkNatCase ▲ k) (B_t ▲ K_t ▲ (r ▲ (Δ ▲ k))) xsT).trans
        (TreeSteps.appR (mkNatCase ▲ k) (B_t_steps K_t (r ▲ (Δ ▲ k)) xsT)))
      (B_t_steps f (Δ ▲ k) xsT)).trans
      (mkNatCase_steps k (K_t ▲ (r ▲ (Δ ▲ k) ▲ xsT)) (f ▲ (Δ ▲ k ▲ xsT))))

def muAbsK (f r : TreeTerm) : TreeTerm :=
  S_t ▲ (B_t ▲ S_t ▲ (S_t ▲ (B_t ▲ B_t ▲ mkNatCase) ▲ (B_t ▲ (B_t ▲ K_t) ▲ (B_t ▲ r ▲ Δ)))) ▲
    (B_t ▲ (B_t ▲ f) ▲ Δ)

theorem muAbsK_steps (f r k : TreeTerm) :
    TreeSteps (muAbsK f r ▲ k) (muBody f r k) :=
  (S_t_steps _ (B_t ▲ (B_t ▲ f) ▲ Δ) k).trans
    (TreeSteps.app
      ((B_t_steps S_t _ k).trans
        (TreeSteps.appR S_t
          ((S_t_steps (B_t ▲ B_t ▲ mkNatCase) (B_t ▲ (B_t ▲ K_t) ▲ (B_t ▲ r ▲ Δ)) k).trans
            (TreeSteps.app
              (B_t_steps B_t mkNatCase k)
              ((B_t_steps (B_t ▲ K_t) (B_t ▲ r ▲ Δ) k).trans
                (TreeSteps.appR (B_t ▲ K_t) (B_t_steps r Δ k)))))))
      (B_t_steps (B_t ▲ f) Δ k))

def muStep (f : TreeTerm) : TreeTerm :=
  B_t ▲ (C_t ▲ S_t ▲ (B_t ▲ (B_t ▲ f) ▲ Δ)) ▲
    (B_t ▲ (B_t ▲ S_t) ▲
      (B_t ▲ (S_t ▲ (B_t ▲ B_t ▲ mkNatCase)) ▲ (B_t ▲ (B_t ▲ (B_t ▲ K_t)) ▲ (C_t ▲ B_t ▲ Δ))))

theorem muStep_steps (f r : TreeTerm) : TreeSteps (muStep f ▲ r) (muAbsK f r) :=
  (B_t_steps (C_t ▲ S_t ▲ (B_t ▲ (B_t ▲ f) ▲ Δ)) _ r).trans
    ((TreeSteps.appR (C_t ▲ S_t ▲ (B_t ▲ (B_t ▲ f) ▲ Δ))
      ((B_t_steps (B_t ▲ S_t) _ r).trans
        (TreeSteps.appR (B_t ▲ S_t)
          ((B_t_steps (S_t ▲ (B_t ▲ B_t ▲ mkNatCase)) _ r).trans
            (TreeSteps.appR (S_t ▲ (B_t ▲ B_t ▲ mkNatCase))
              ((B_t_steps (B_t ▲ (B_t ▲ K_t)) (C_t ▲ B_t ▲ Δ) r).trans
                (TreeSteps.appR (B_t ▲ (B_t ▲ K_t)) (C_t_steps B_t Δ r)))))))).trans
      (C_t_steps S_t (B_t ▲ (B_t ▲ f) ▲ Δ) _))

/-- Unbounded minimization loop `muLoopT f := Theta_t ▲ muStep f`. -/
def muLoopT (f : TreeTerm) : TreeTerm := Theta_t ▲ muStep f

theorem muLoopT_unfold (f k xsT : TreeTerm) :
    TreeSteps (muLoopT f ▲ k ▲ xsT) (muStep1 f (muLoopT f) k xsT) :=
  (TreeSteps.appL xsT (TreeSteps.appL k (Theta_t_steps (muStep f)))).trans
    ((TreeSteps.appL xsT (TreeSteps.appL k (muStep_steps f (muLoopT f)))).trans
      ((TreeSteps.appL xsT (muAbsK_steps f (muLoopT f) k)).trans
        (muBody_steps f (muLoopT f) k xsT)))

/-- Unbounded minimization combinator `muT f := muLoopT f ▲ scottT 0`. -/
def muT (f : TreeTerm) : TreeTerm := muLoopT f ▲ scottT 0

/-! ### Compiler `compileMu : MuRec → TreeTerm` & Constructive Soundness (`compileMu_sound`, `{propext, Quot.sound}`) -/

mutual
  /-- Compile a `MuRec` function to a closed `TreeTerm` acting on fork-encoded chain-numeral lists. -/
  def compileMu : MuRec → TreeTerm
    | .zero => K_t ▲ Δ
    | .succ => B_t ▲ Δ ▲ headT
    | .proj i => projT i
    | .comp f gs => B_t ▲ compileMu f ▲ compileMuList gs
    | .primRec base step => primRecT (compileMu base) (compileMu step)
    | .mu f => muT (compileMu f)

  /-- Compile a list of `MuRec` functions to a closed `TreeTerm` returning their fork-encoded outputs. -/
  def compileMuList : List MuRec → TreeTerm
    | [] => K_t ▲ Δ
    | g :: gs => S_t ▲ (B_t ▲ Δ ▲ compileMu g) ▲ compileMuList gs
end

/-- Helper for `mu`: induction on `d = m - k`. -/
theorem muLoopT_sound {fT : TreeTerm} {xsT : TreeTerm} :
    ∀ (d k : Nat),
      (∀ j, k ≤ j → j < k + d → ∃ w, TreeSteps (fT ▲ (Δ ▲ scottT j ▲ xsT)) (scottT (w + 1))) →
      TreeSteps (fT ▲ (Δ ▲ scottT (k + d) ▲ xsT)) (scottT 0) →
      TreeSteps (muLoopT fT ▲ scottT k ▲ xsT) (scottT (k + d)) := by
  intro d
  induction d with
  | zero =>
    intro k _ hzero
    exact (muLoopT_unfold fT (scottT k) xsT).trans
      ((TreeSteps.appL Δ (TreeSteps.appL (K_t ▲ (muLoopT fT ▲ (Δ ▲ scottT k) ▲ xsT))
        (TreeSteps.appL (scottT k) (TreeSteps.appR triageTree hzero)))).trans
        (triageTree_leaf (scottT k) (K_t ▲ (muLoopT fT ▲ (Δ ▲ scottT k) ▲ xsT)) Δ))
  | succ d ih =>
    intro k hpos hzero
    obtain ⟨w, hw⟩ := hpos k (Nat.le_refl k) (by omega)
    have hstep1 : TreeSteps (muLoopT fT ▲ scottT k ▲ xsT) (muLoopT fT ▲ scottT (k + 1) ▲ xsT) :=
      (muLoopT_unfold fT (scottT k) xsT).trans
        ((TreeSteps.appL Δ (TreeSteps.appL (K_t ▲ (muLoopT fT ▲ scottT (k + 1) ▲ xsT))
          (TreeSteps.appL (scottT k) (TreeSteps.appR triageTree hw)))).trans
          ((triageTree_stem (scottT w) (scottT k) (K_t ▲ (muLoopT fT ▲ scottT (k + 1) ▲ xsT)) Δ).trans
            (K_t_steps (muLoopT fT ▲ scottT (k + 1) ▲ xsT) (scottT w))))
    have heq : k + (d + 1) = (k + 1) + d := by omega
    rw [heq] at hzero ⊢
    refine hstep1.trans (ih (k + 1) (fun j hj1 hj2 => hpos j (by omega) (by omega)) hzero)

mutual
  /-- **One-Directional Soundness of `compileMu` (`compileMu_sound`)**:
  computes every defined value of `f` on chain numerals (strictly constructive,
  `{propext, Quot.sound}` only; the converse is false for this non-strict compiler). -/
  theorem compileMu_sound {f : MuRec} {xs : List Nat} {v : Nat} :
      MuEval f xs v → TreeSteps (compileMu f ▲ listT (xs.map scottT)) (scottT v)
    | .zero xs =>
      K_t_steps Δ (listT (xs.map scottT))
    | .succ n xs =>
      (B_t_steps Δ headT (listT (scottT n :: xs.map scottT))).trans
        (TreeSteps.appR Δ (headT_cons (scottT n) (xs.map scottT)))
    | .proj i xs =>
      projT_spec i xs
    | .comp (f := f) (gs := gs) (xs := xs) hgs hf =>
      (B_t_steps (compileMu f) (compileMuList gs) (listT (xs.map scottT))).trans
        ((TreeSteps.appR (compileMu f) (compileMuList_sound hgs)).trans (compileMu_sound hf))
    | .primRec_zero (base := base) (step := step) (xs := xs) hb =>
      (primRecT_zero (compileMu base) (compileMu step) (listT (xs.map scottT))).trans
        (compileMu_sound hb)
    | .primRec_succ (base := base) (step := step) (n := n) (xs := xs) hr hs =>
      (primRecT_succ (compileMu base) (compileMu step) (listT (xs.map scottT)) n).trans
        ((TreeSteps.appR (compileMu step)
          (TreeSteps.appR (Δ ▲ scottT n)
            (TreeSteps.appL (listT (xs.map scottT)) (TreeSteps.appR Δ (compileMu_sound hr))))).trans
          (compileMu_sound hs))
    | .mu (f := f) (xs := xs) (m := m) (w := w) hpos hzero => by
      have hloop := muLoopT_sound (fT := compileMu f) (xsT := listT (xs.map scottT)) m 0
        (fun j _ hj => ⟨w j, compileMu_sound (hpos j (by simpa [Nat.zero_add] using hj))⟩)
        (by simpa [Nat.zero_add, listT] using compileMu_sound hzero)
      simpa [compileMu, muT, Nat.zero_add] using hloop

  /-- Pointwise soundness of `compileMuList` on fork-encoded chain-numeral lists. -/
  theorem compileMuList_sound {gs : List MuRec} {xs vs : List Nat} :
      MuEvalList gs xs vs →
      TreeSteps (compileMuList gs ▲ listT (xs.map scottT)) (listT (vs.map scottT))
    | .nil xs =>
      K_t_steps Δ (listT (xs.map scottT))
    | .cons (g := g) (gs := gs) (xs := xs) hg hgs =>
      (S_t_steps (B_t ▲ Δ ▲ compileMu g) (compileMuList gs) (listT (xs.map scottT))).trans
        (TreeSteps.app
          ((B_t_steps Δ (compileMu g) (listT (xs.map scottT))).trans
            (TreeSteps.appR Δ (compileMu_sound hg)))
          (compileMuList_sound hgs))
end

end TreeDataAndCombinators

/-! ## Part 2: Injective Gödel Encoding (`encTree`) & Internal Encoder (`astToNatT`) -/

section GodelEncoding

/-- Injective numbering `encTree : TreeTerm → Nat`:
`encTree Δ = 0`, `encTree (f ▲ a) = 2 ^ encTree f * (2 * encTree a + 1)`. -/
def encTree : TreeTerm → Nat
  | .node => 0
  | .app f a => 2 ^ encTree f * (2 * encTree a + 1)

theorem pairPow2_inj : ∀ {a₁ a₂ b₁ b₂ : Nat},
    2 ^ a₁ * (2 * b₁ + 1) = 2 ^ a₂ * (2 * b₂ + 1) → a₁ = a₂ ∧ b₁ = b₂ := by
  intro a₁
  induction a₁ with
  | zero =>
    intro a₂ b₁ b₂ h
    cases a₂ with
    | zero =>
      simp only [Nat.pow_zero, Nat.one_mul] at h
      exact ⟨rfl, by omega⟩
    | succ a₂ =>
      simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at h
      rw [Nat.mul_right_comm] at h
      exact False.elim (by omega)
  | succ a₁ ih =>
    intro a₂ b₁ b₂ h
    cases a₂ with
    | zero =>
      simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at h
      rw [Nat.mul_right_comm] at h
      exact False.elim (by omega)
    | succ a₂ =>
      simp only [Nat.pow_succ] at h
      rw [Nat.mul_right_comm (2 ^ a₁), Nat.mul_right_comm (2 ^ a₂)] at h
      have h' : 2 ^ a₁ * (2 * b₁ + 1) = 2 ^ a₂ * (2 * b₂ + 1) :=
        Nat.eq_of_mul_eq_mul_right (by omega) h
      obtain ⟨ha, hb⟩ := ih h'
      exact ⟨congrArg Nat.succ ha, hb⟩

theorem encTree_app_pos (f a : TreeTerm) : 0 < encTree (f ▲ a) := by
  simp only [encTree]
  have hp : 0 < 2 ^ encTree f := Nat.pow_pos (by omega)
  exact Nat.mul_pos hp (by omega)

/-- `encTree` is injective on all closed `TreeTerm`s. -/
theorem encTree_inj : ∀ {t u : TreeTerm}, encTree t = encTree u → t = u := by
  intro t
  induction t with
  | node =>
    intro u h
    cases u with
    | node => rfl
    | app f a =>
      have hp := encTree_app_pos f a
      simp only [encTree] at h hp
      exact False.elim (by omega)
  | app f a ihf iha =>
    intro u h
    cases u with
    | node =>
      have hp := encTree_app_pos f a
      simp only [encTree] at h hp
      exact False.elim (by omega)
    | app f' a' =>
      simp only [encTree] at h
      obtain ⟨hf, ha⟩ := pairPow2_inj h
      rw [ihf hf, iha ha]

/-! ### Arithmetic Combinators on Chain Numerals (`addT`, `doubleT`, `pow2T`, `mulT`) -/

/-- Addition on chain numerals: `addT := Theta_t ▲ addStepC` where
`addStepC ▲ r ▲ m →* mkNatCase ▲ I_t ▲ (B_t ▲ (B_t ▲ Δ) ▲ r) ▲ m`. -/
def addStepC : TreeTerm :=
  B_t ▲ (mkNatCase ▲ I_t) ▲ (B_t ▲ (B_t ▲ Δ))

def addT : TreeTerm := Theta_t ▲ addStepC

theorem addT_spec (m n : Nat) : TreeSteps (addT ▲ scottT m ▲ scottT n) (scottT (m + n)) := by
  induction m with
  | zero =>
    have h1 := TreeSteps.appL (scottT n) (TreeSteps.appL (scottT 0) (Theta_t_steps addStepC))
    have h2 := TreeSteps.appL (scottT n) (TreeSteps.appL (scottT 0) (B_t_steps (mkNatCase ▲ I_t) (B_t ▲ (B_t ▲ Δ)) addT))
    have h3 := TreeSteps.appL (scottT n) (mkNatCase_steps I_t (B_t ▲ (B_t ▲ Δ) ▲ addT) (scottT 0))
    have h4 := TreeSteps.appL (scottT n) (triageTree_leaf I_t (B_t ▲ (B_t ▲ Δ) ▲ addT) Δ)
    have h5 := I_t_steps (scottT n)
    simpa [addT, Nat.zero_add] using h1.trans (h2.trans (h3.trans (h4.trans h5)))
  | succ m ih =>
    have h1 := TreeSteps.appL (scottT n) (TreeSteps.appL (scottT (m + 1)) (Theta_t_steps addStepC))
    have h2 := TreeSteps.appL (scottT n) (TreeSteps.appL (scottT (m + 1)) (B_t_steps (mkNatCase ▲ I_t) (B_t ▲ (B_t ▲ Δ)) addT))
    have h3 := TreeSteps.appL (scottT n) (mkNatCase_steps I_t (B_t ▲ (B_t ▲ Δ) ▲ addT) (scottT (m + 1)))
    have h4 := TreeSteps.appL (scottT n) (triageTree_stem (scottT m) I_t (B_t ▲ (B_t ▲ Δ) ▲ addT) Δ)
    have h5 := TreeSteps.appL (scottT n) (B_t_steps (B_t ▲ Δ) addT (scottT m))
    have h6 := B_t_steps Δ (addT ▲ scottT m) (scottT n)
    have h7 := TreeSteps.appR Δ ih
    have heq : (m + 1) + n = (m + n) + 1 := by omega
    rw [heq]
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))

/-- Doubling on chain numerals: `doubleT ▲ scottT n →* scottT (2 * n)`. -/
def doubleT : TreeTerm := W_t ▲ addT

theorem doubleT_spec (n : Nat) : TreeSteps (doubleT ▲ scottT n) (scottT (2 * n)) := by
  have heq : 2 * n = n + n := by omega
  rw [heq]
  exact (W_t_steps addT (scottT n)).trans (addT_spec n n)

/-- Power of 2 on chain numerals: `pow2T ▲ scottT n →* scottT (2 ^ n)`. -/
def pow2Step : TreeTerm :=
  B_t ▲ (mkNatCase ▲ (Δ ▲ Δ)) ▲ (B_t ▲ doubleT)

def pow2T : TreeTerm := Theta_t ▲ pow2Step

theorem pow2T_spec (n : Nat) : TreeSteps (pow2T ▲ scottT n) (scottT (2 ^ n)) := by
  induction n with
  | zero =>
    exact (TreeSteps.appL (scottT 0) (Theta_t_steps pow2Step)).trans
      ((TreeSteps.appL (scottT 0) (B_t_steps (mkNatCase ▲ (Δ ▲ Δ)) (B_t ▲ doubleT) pow2T)).trans
        ((mkNatCase_steps (Δ ▲ Δ) (B_t ▲ doubleT ▲ pow2T) (scottT 0)).trans
          (triageTree_leaf (Δ ▲ Δ) (B_t ▲ doubleT ▲ pow2T) Δ)))
  | succ n ih =>
    have heq : 2 ^ (n + 1) = 2 * (2 ^ n) := by rw [Nat.pow_succ]; omega
    rw [heq]
    exact (TreeSteps.appL (scottT (n + 1)) (Theta_t_steps pow2Step)).trans
      ((TreeSteps.appL (scottT (n + 1)) (B_t_steps (mkNatCase ▲ (Δ ▲ Δ)) (B_t ▲ doubleT) pow2T)).trans
        ((mkNatCase_steps (Δ ▲ Δ) (B_t ▲ doubleT ▲ pow2T) (scottT (n + 1))).trans
          ((triageTree_stem (scottT n) (Δ ▲ Δ) (B_t ▲ doubleT ▲ pow2T) Δ).trans
            ((B_t_steps doubleT pow2T (scottT n)).trans
              ((TreeSteps.appR doubleT ih).trans (doubleT_spec (2 ^ n)))))))

/-- Multiplication on chain numerals: `mulT ▲ scottT m ▲ scottT n →* scottT (m * n)`. -/
def mulStep : TreeTerm :=
  B_t ▲ (mkNatCase ▲ (K_t ▲ Δ)) ▲ (B_t ▲ (S_t ▲ addT))

def mulT : TreeTerm := Theta_t ▲ mulStep

theorem mulT_spec (m n : Nat) : TreeSteps (mulT ▲ scottT m ▲ scottT n) (scottT (m * n)) := by
  induction m with
  | zero =>
    have h1 := TreeSteps.appL (scottT n) (TreeSteps.appL (scottT 0) (Theta_t_steps mulStep))
    have h2 := TreeSteps.appL (scottT n) (TreeSteps.appL (scottT 0) (B_t_steps (mkNatCase ▲ (K_t ▲ Δ)) (B_t ▲ (S_t ▲ addT)) mulT))
    have h3 := TreeSteps.appL (scottT n) (mkNatCase_steps (K_t ▲ Δ) (B_t ▲ (S_t ▲ addT) ▲ mulT) (scottT 0))
    have h4 := TreeSteps.appL (scottT n) (triageTree_leaf (K_t ▲ Δ) (B_t ▲ (S_t ▲ addT) ▲ mulT) Δ)
    have h5 := K_t_steps Δ (scottT n)
    simpa [mulT, scottT, Nat.zero_mul] using h1.trans (h2.trans (h3.trans (h4.trans h5)))
  | succ m ih =>
    have h1 := TreeSteps.appL (scottT n) (TreeSteps.appL (scottT (m + 1)) (Theta_t_steps mulStep))
    have h2 := TreeSteps.appL (scottT n) (TreeSteps.appL (scottT (m + 1)) (B_t_steps (mkNatCase ▲ (K_t ▲ Δ)) (B_t ▲ (S_t ▲ addT)) mulT))
    have h3 := TreeSteps.appL (scottT n) (mkNatCase_steps (K_t ▲ Δ) (B_t ▲ (S_t ▲ addT) ▲ mulT) (scottT (m + 1)))
    have h4 := TreeSteps.appL (scottT n) (triageTree_stem (scottT m) (K_t ▲ Δ) (B_t ▲ (S_t ▲ addT) ▲ mulT) Δ)
    have h5 := TreeSteps.appL (scottT n) (B_t_steps (S_t ▲ addT) mulT (scottT m))
    have h6 := S_t_steps addT (mulT ▲ scottT m) (scottT n)
    have h7 := (TreeSteps.appR (addT ▲ scottT n) ih).trans (addT_spec n (m * n))
    have heq : (m + 1) * n = n + m * n := by rw [Nat.succ_mul]; omega
    rw [heq]
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))

/-- Pairing on chain numerals: `pairEncT ▲ scottT a ▲ scottT b →* scottT (2 ^ a * (2 * b + 1))`. -/
def pairEncT : TreeTerm :=
  B_t ▲ (C_t ▲ B_t ▲ (B_t ▲ Δ ▲ doubleT)) ▲ (B_t ▲ mulT ▲ pow2T)

theorem pairEncT_spec (a b : Nat) :
    TreeSteps (pairEncT ▲ scottT a ▲ scottT b) (scottT (2 ^ a * (2 * b + 1))) :=
  (TreeSteps.appL (scottT b) (B_t_steps (C_t ▲ B_t ▲ (B_t ▲ Δ ▲ doubleT)) (B_t ▲ mulT ▲ pow2T) (scottT a))).trans
    ((TreeSteps.appL (scottT b) (C_t_steps B_t (B_t ▲ Δ ▲ doubleT) ((B_t ▲ mulT ▲ pow2T) ▲ scottT a))).trans
      ((B_t_steps ((B_t ▲ mulT ▲ pow2T) ▲ scottT a) (B_t ▲ Δ ▲ doubleT) (scottT b)).trans
        ((TreeSteps.app
          ((B_t_steps mulT pow2T (scottT a)).trans (TreeSteps.appR mulT (pow2T_spec a)))
          ((B_t_steps Δ doubleT (scottT b)).trans (TreeSteps.appR Δ (doubleT_spec b)))).trans
          (mulT_spec (2 ^ a) (2 * b + 1)))))

/-- Internal AST-to-Gödel-code encoder `astToNatT`:
`astTree Δ = Δ ▲ Δ` (stem!) → `scottT 0`;
`astTree (f ▲ a) = Δ ▲ astTree f ▲ astTree a` (fork!) → `pairEncT ▲ (r ▲ astTree f) ▲ (r ▲ astTree a)`. -/
def astToNatAppComb : TreeTerm :=
  S_t ▲ (B_t ▲ B_t ▲ (C_t ▲ (B_t ▲ B_t ▲ pairEncT))) ▲ I_t

theorem astToNatAppComb_steps (r qf qa : TreeTerm) :
    TreeSteps (astToNatAppComb ▲ r ▲ qf ▲ qa) (pairEncT ▲ (r ▲ qf) ▲ (r ▲ qa)) := by
  have h1 : TreeSteps (astToNatAppComb ▲ r)
      (B_t ▲ (C_t ▲ (B_t ▲ B_t ▲ pairEncT) ▲ r) ▲ r) :=
    (S_t_steps (B_t ▲ B_t ▲ (C_t ▲ (B_t ▲ B_t ▲ pairEncT))) I_t r).trans
      (TreeSteps.app (B_t_steps B_t (C_t ▲ (B_t ▲ B_t ▲ pairEncT)) r) (I_t_steps r))
  have h2 : TreeSteps (B_t ▲ (C_t ▲ (B_t ▲ B_t ▲ pairEncT) ▲ r) ▲ r ▲ qf ▲ qa)
      (pairEncT ▲ (r ▲ qf) ▲ (r ▲ qa)) :=
    (TreeSteps.appL qa (B_t_steps (C_t ▲ (B_t ▲ B_t ▲ pairEncT) ▲ r) r qf)).trans
      ((TreeSteps.appL qa (C_t_steps (B_t ▲ B_t ▲ pairEncT) r (r ▲ qf))).trans
        ((TreeSteps.appL qa (TreeSteps.appL r (B_t_steps B_t pairEncT (r ▲ qf)))).trans
          (B_t_steps (pairEncT ▲ (r ▲ qf)) r qa)))
  exact (TreeSteps.appL qa (TreeSteps.appL qf h1)).trans h2

def astToNatStep : TreeTerm :=
  B_t ▲ (triage3 ▲ Δ ▲ (K_t ▲ Δ)) ▲ astToNatAppComb

def astToNatT : TreeTerm := Theta_t ▲ astToNatStep

/-- **`astToNatT_spec`**: `astToNatT ▲ astTree t →* scottT (encTree t)` for EVERY closed
`TreeTerm` `t` (`{propext, Quot.sound}` only). -/
theorem astToNatT_spec (t : TreeTerm) :
    TreeSteps (astToNatT ▲ astTree t) (scottT (encTree t)) := by
  have hunf : ∀ q : TreeTerm,
      TreeSteps (astToNatT ▲ q) (triageTree ▲ q ▲ Δ ▲ (K_t ▲ Δ) ▲ (astToNatAppComb ▲ astToNatT)) :=
    fun q =>
      (TreeSteps.appL q (Theta_t_steps astToNatStep)).trans
        ((TreeSteps.appL q (B_t_steps (triage3 ▲ Δ ▲ (K_t ▲ Δ)) astToNatAppComb astToNatT)).trans
          (triage3_steps Δ (K_t ▲ Δ) (astToNatAppComb ▲ astToNatT) q))
  induction t with
  | node =>
    exact ((hunf (Δ ▲ Δ)).trans (triageTree_stem Δ Δ (K_t ▲ Δ) _)).trans (K_t_steps Δ Δ)
  | app f a ihf iha =>
    exact ((hunf (Δ ▲ astTree f ▲ astTree a)).trans
      (triageTree_fork (astTree f) (astTree a) Δ (K_t ▲ Δ) _)).trans
      ((astToNatAppComb_steps astToNatT (astTree f) (astTree a)).trans
        ((TreeSteps.app (TreeSteps.appR pairEncT ihf) iha).trans
          (pairEncT_spec (encTree f) (encTree a))))

end GodelEncoding

/-! ## Part 3: Scott–Curry & Normalizability / Convertibility Undecidability Relative to `MuRec` -/

section ClassicalUndecidability

/-- Convert chain numeral to Tree Calculus boolean: `0 ↦ falseT`, `n + 1 ↦ trueT`. -/
def scottToBoolT : TreeTerm := natCaseT falseT (K_t ▲ trueT)

theorem scottToBoolT_zero : TreeSteps (scottToBoolT ▲ scottT 0) falseT :=
  natCaseT_zero falseT (K_t ▲ trueT)

theorem scottToBoolT_succ (n : Nat) : TreeSteps (scottToBoolT ▲ scottT (n + 1)) trueT :=
  (natCaseT_succ falseT (K_t ▲ trueT) n).trans (K_t_steps trueT (scottT n))

/-- Singleton fork-list wrapper `singletonT ▲ x →* Δ ▲ x ▲ Δ = listT [x]`. -/
def singletonT : TreeTerm := C_t ▲ Δ ▲ Δ

theorem singletonT_steps (x : TreeTerm) : TreeSteps (singletonT ▲ x) (listT [x]) :=
  C_t_steps Δ Δ x

/-- **Scott–Curry Theorem for Tree Calculus Relative to `MuRec` (`tree_scott_curry_murec`)**:
for any non-trivial `TreeConv`-invariant predicate `P : TreeTerm → Prop`, no `MuRec` function
`f` decides `P` from the number `encTree t` (`{propext, Quot.sound}` only, zero
`Classical.choice`, zero `Classical.em`). -/
theorem tree_scott_curry_murec {P : TreeTerm → Prop}
    (hinv : ∀ x y : TreeTerm, TreeConv x y → (P x ↔ P y))
    (hpos : ∃ a : TreeTerm, P a) (hneg : ∃ b : TreeTerm, ¬ P b) :
    ¬ ∃ f : MuRec, ∀ t : TreeTerm,
      (P t → MuEval f [encTree t] 1) ∧ (¬ P t → MuEval f [encTree t] 0) := by
  rintro ⟨f, hf⟩
  let D : TreeTerm :=
    B_t ▲ scottToBoolT ▲ (B_t ▲ compileMu f ▲ (B_t ▲ singletonT ▲ astToNatT))
  have hD_step : ∀ t : TreeTerm,
      TreeSteps (D ▲ astTree t) (scottToBoolT ▲ (compileMu f ▲ listT [scottT (encTree t)])) := fun t =>
    (B_t_steps scottToBoolT _ (astTree t)).trans
      (TreeSteps.appR scottToBoolT
        ((B_t_steps (compileMu f) (B_t ▲ singletonT ▲ astToNatT) (astTree t)).trans
          (TreeSteps.appR (compileMu f)
            ((B_t_steps singletonT astToNatT (astTree t)).trans
              ((TreeSteps.appR singletonT (astToNatT_spec t)).trans
                (singletonT_steps (scottT (encTree t))))))))
  refine tree_no_internal_decider_on_codes hinv hpos hneg ⟨D, fun t => ⟨?_, ?_⟩⟩
  · intro hPt
    have hev := compileMu_sound ((hf t).1 hPt)
    exact treeConv_of_steps ((hD_step t).trans ((TreeSteps.appR scottToBoolT hev).trans (scottToBoolT_succ 0)))
  · intro hnPt
    have hev := compileMu_sound ((hf t).2 hnPt)
    exact treeConv_of_steps ((hD_step t).trans ((TreeSteps.appR scottToBoolT hev).trans scottToBoolT_zero))

/-- **Normalizability Undecidability for Tree Calculus Relative to `MuRec` (`tree_wn_murec_undecidable`)**:
no `MuRec` function decides `TreeWN` (having a normal form) from `encTree t`. -/
theorem tree_wn_murec_undecidable :
    ¬ ∃ f : MuRec, ∀ t : TreeTerm,
      (TreeWN t → MuEval f [encTree t] 1) ∧ (¬ TreeWN t → MuEval f [encTree t] 0) :=
  tree_scott_curry_murec (fun _ _ h => treeWN_conv_invariant h)
    ⟨Δ, ⟨Δ, .refl Δ, .leaf⟩⟩ ⟨omega11_a, omega11_a_not_WN⟩

/-- **Convertibility Undecidability for Tree Calculus Relative to `MuRec` (`tree_conv_murec_undecidable`)**:
for every `t₀ : TreeTerm`, no `MuRec` function decides `TreeConv t t₀` from `encTree t`. -/
theorem tree_conv_murec_undecidable (t₀ : TreeTerm) :
    ¬ ∃ f : MuRec, ∀ t : TreeTerm,
      (TreeConv t t₀ → MuEval f [encTree t] 1) ∧ (¬ TreeConv t t₀ → MuEval f [encTree t] 0) := by
  intro hdec
  have hinv : ∀ x y : TreeTerm, TreeConv x y → (TreeConv x t₀ ↔ TreeConv y t₀) :=
    fun _ _ hxy => ⟨fun h => hxy.symm.trans h, fun h => hxy.trans h⟩
  have hnn : ¬ ¬ TreeConv trueT t₀ :=
    fun hnt => tree_scott_curry_murec hinv ⟨t₀, .refl t₀⟩ ⟨trueT, hnt⟩ hdec
  have hnf : ¬ TreeConv falseT t₀ :=
    fun hf => hnn (fun ht => not_treeConv_true_false (ht.trans hf.symm))
  exact tree_scott_curry_murec hinv ⟨t₀, .refl t₀⟩ ⟨falseT, hnf⟩ hdec

end ClassicalUndecidability

end TreeRepresentability
