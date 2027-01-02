import Ski.TreeTheorem77

/-!
# Tree Calculus Reduction in `MuRec`, `wn_iff_defined`, Normal-Program Numbering (`p125`), & Bidirectional Model Equivalence (Tree-Calculus Analogue of Jay & Vergara's Theorem 77)

Building on `Ski/TreeCalc.lean`, `Ski/TreeIntensional.lean`, `Ski/TreeDynamics.lean`,
`Ski/TreeRepresentability.lean`, and `Ski/TreeTheorem77.lean` (citing B. Jay, *Reflective
Programs in Tree Calculus* (2020–2021), pp. 27, 37, 45–48, 66–67, 124–125, and Appendix A with
Vergara, pp. 141–148 — where Theorem 77 is stated in prose for the SF-calculus on p. 148 with no
tree-calculus version stated there — and Coq `https://github.com/barry-jay-personal/tree-calculus`,
`Extensional_Programs.v` l. 309–774; Kleene 1936; Barendregt 1984), this module formalizes the
reverse direction (trees → numbers) together with the sharper forward completeness theorem
(`wn_iff_defined`) and normal-program wrappers (`prog`, `quot_num`, `p125`), completing all four
ingredients of the tree-calculus analogue of Jay & Vergara's Theorem 77 — all strictly constructive
(`{propext, Quot.sound}` / `∅` only, zero `Classical.choice`, zero `Classical.em`, zero
`native_decide`):

## Part 1 — Total Primitive-Recursive `MuRec` Arithmetic & Pairing Library
- Total `MuRec` combinators for constants, addition, multiplication, predecessor, truncated
  subtraction, zero-branching (`ifZeroMu`), distance (`distMu`), powers of 2 (`pow2Mu`),
  `div2Mu`, `mod2Mu`, iterated halving (`div2IterMu`), bijective pairing
  `pairMu [a, b] = 2^a * (2*b + 1)` matching `TreeRepresentability.encTree`, and its projections
  `fstMu`, `sndMu` computing `TreeTheorem77.splitPow2`.
- Course-of-values primitive recursion (`covTableMu`, `covMu`, `nthMu`) packing `[g(k-1), ..., g(0)]`
  into a single natural number via `pairMu`, so any recursion whose recursive calls are strictly
  smaller than `k` compiles directly into a total primitive-recursive `MuRec` term.

## Part 2 — Primitive-Recursive `isNormMu` & `treedevMu` on Gödel Codes `encTree t`
- **`isNormMu`**: total `MuRec` function returning `0` if `TreeNorm t` and `1` otherwise
  (**`isNormMu_spec`**).
- **`treedevMu`**: total `MuRec` function simulating Takahashi's complete development `treedev` on
  `encTree` codes (**`treedevMu_spec`**: `MuEval treedevMu [encTree t] (encTree (treedev t))`).
- **`treedevIterMu`**: primitive-recursive iteration computing `encTree (treedevN k t)`
  (**`treedevIterMu_spec`**).

## Part 3 — Universal Tree Calculus Evaluator `evalTreeMu` & Two-Way Adequacy (`evalTreeMu_iff`)
- **`evalTreeMu`**: uses a single outer `.mu` search for the least `k` with
  `TreeNorm (treedevN k t)` and returns `encTree (treedevN k t)`.
- **`evalTreeMu_iff`**: for every closed `t : TreeTerm` and normal form `M` (`TreeNorm M`),
  `MuEval evalTreeMu [encTree t] (encTree M) ↔ TreeConv t M`.
- **`evalTreeMu_iff_exists`**: for every `t : TreeTerm` and `v : Nat`,
  `MuEval evalTreeMu [encTree t] v ↔ ∃ M, TreeSteps t M ∧ TreeNorm M ∧ encTree M = v`.

## Part 4 — Bidirectional Model Equivalence (`decompileTree_iff` & `tree_murec_model_equiv`)
- **`decompileTree p k : MuRec`**: for any `p : TreeTerm` and arity `k : Nat`, encodes `k` numeric
  inputs as `encTree (listT (xs.map scottT))`, runs `evalTreeMu`, and decodes the resulting chain
  `scottT v` (diverging on non-chain normal forms!).
- **`decompileTree_iff`**:
  `xs.length = k → (MuEval (decompileTree p k) xs v ↔ TreeConv (p ▲ listT (xs.map scottT)) (scottT v))`.
- **`tree_murec_model_equiv`**: combines `TreeTheorem77.compileMuStrict_norm` /
  `compileMuStrict_iff` (`MuRec →` normal `{Δ}` programs) with `decompileTree_iff` (normal `{Δ}`
  programs `→ MuRec`), completing the full bidirectional equivalence of `MuRec` and normal-program
  Tree Calculus.
-/

set_option autoImplicit false

namespace TreeReductionMuRec

open TreeCalc TreeIntensional TreeDynamics TreeComputability IntensionalCodeDiagonal
open TreeRepresentability TreeTheorem77

/-! ## Part 1: Total Primitive-Recursive `MuRec` Arithmetic, Pairing, & Course-of-Values Recursion -/

section MuRecArithmetic

/-- Shorthand unary composition `f(g(xs))`. -/
def comp1 (f g : MuRec) : MuRec := .comp f [g]

/-- Shorthand binary composition `f(g₁(xs), g₂(xs))`. -/
def comp2 (f g₁ g₂ : MuRec) : MuRec := .comp f [g₁, g₂]

/-- Shorthand ternary composition `f(g₁(xs), g₂(xs), g₃(xs))`. -/
def comp3 (f g₁ g₂ g₃ : MuRec) : MuRec := .comp f [g₁, g₂, g₃]

theorem muEval_comp1 {f g : MuRec} {xs : List Nat} {a v : Nat}
    (hg : MuEval g xs a) (hf : MuEval f [a] v) :
    MuEval (comp1 f g) xs v :=
  .comp (.cons hg (.nil xs)) hf

theorem muEval_comp2 {f g₁ g₂ : MuRec} {xs : List Nat} {a b v : Nat}
    (h1 : MuEval g₁ xs a) (h2 : MuEval g₂ xs b) (hf : MuEval f [a, b] v) :
    MuEval (comp2 f g₁ g₂) xs v :=
  .comp (.cons h1 (.cons h2 (.nil xs))) hf

theorem muEval_comp3 {f g₁ g₂ g₃ : MuRec} {xs : List Nat} {a b c v : Nat}
    (h1 : MuEval g₁ xs a) (h2 : MuEval g₂ xs b) (h3 : MuEval g₃ xs c)
    (hf : MuEval f [a, b, c] v) :
    MuEval (comp3 f g₁ g₂ g₃) xs v :=
  .comp (.cons h1 (.cons h2 (.cons h3 (.nil xs)))) hf

/-- Constant `MuRec` function returning `c` on any input list. -/
def constMu : Nat → MuRec
  | 0 => .zero
  | c + 1 => comp1 .succ (constMu c)

theorem constMu_spec (c : Nat) (xs : List Nat) : MuEval (constMu c) xs c := by
  induction c with
  | zero => exact .zero xs
  | succ c ih => exact muEval_comp1 ih (.succ c [])

/-- Addition `a + b` on `a :: b :: xs`. -/
def addMu : MuRec := .primRec (.proj 0) (comp1 .succ (.proj 1))

theorem addMu_spec (a b : Nat) (xs : List Nat) : MuEval addMu (a :: b :: xs) (a + b) := by
  induction a with
  | zero =>
    simpa [addMu, Nat.zero_add] using MuEval.primRec_zero (step := comp1 .succ (.proj 1)) (.proj 0 (b :: xs))
  | succ a ih =>
    have hstep : MuEval (comp1 .succ (.proj 1)) (a :: (a + b) :: b :: xs) (a + b + 1) :=
      muEval_comp1 (.proj 1 (a :: (a + b) :: b :: xs)) (.succ (a + b) [])
    have heq : a + b + 1 = (a + 1) + b := by omega
    rw [← heq]
    exact .primRec_succ ih hstep

/-- Multiplication `a * b` on `a :: b :: xs`. -/
def mulMu : MuRec := .primRec .zero (comp2 addMu (.proj 2) (.proj 1))

theorem mulMu_spec (a b : Nat) (xs : List Nat) : MuEval mulMu (a :: b :: xs) (a * b) := by
  induction a with
  | zero =>
    simpa [mulMu] using MuEval.primRec_zero (step := comp2 addMu (.proj 2) (.proj 1)) (.zero (b :: xs))
  | succ a ih =>
    have hstep : MuEval (comp2 addMu (.proj 2) (.proj 1)) (a :: (a * b) :: b :: xs) (b + a * b) :=
      muEval_comp2 (.proj 2 (a :: (a * b) :: b :: xs)) (.proj 1 (a :: (a * b) :: b :: xs))
        (addMu_spec b (a * b) [])
    have heq : b + a * b = (a + 1) * b := by rw [Nat.succ_mul]; omega
    rw [← heq]
    exact .primRec_succ ih hstep

/-- Predecessor `n - 1` on `n :: xs`. -/
def predMu : MuRec := .primRec .zero (.proj 0)

theorem predMu_eval (n : Nat) (xs : List Nat) : MuEval predMu (n :: xs) (n - 1) := by
  induction n with
  | zero => exact .primRec_zero (.zero xs)
  | succ n ih =>
    simpa [predMu] using MuEval.primRec_succ ih (.proj 0 (n :: (n - 1) :: xs))

/-- Reversed truncated subtraction `b - a` on `a :: b :: xs`. -/
def subRevMu : MuRec := .primRec (.proj 0) (comp1 predMu (.proj 1))

theorem subRevMu_spec (a b : Nat) (xs : List Nat) : MuEval subRevMu (a :: b :: xs) (b - a) := by
  induction a with
  | zero =>
    simpa [subRevMu] using MuEval.primRec_zero (step := comp1 predMu (.proj 1)) (.proj 0 (b :: xs))
  | succ a ih =>
    have hstep : MuEval (comp1 predMu (.proj 1)) (a :: (b - a) :: b :: xs) ((b - a) - 1) :=
      muEval_comp1 (.proj 1 (a :: (b - a) :: b :: xs)) (predMu_eval (b - a) [])
    have heq : (b - a) - 1 = b - (a + 1) := by omega
    rw [← heq]
    exact .primRec_succ ih hstep

/-- Truncated subtraction `a - b` on `a :: b :: xs`. -/
def subMu : MuRec := comp2 subRevMu (.proj 1) (.proj 0)

theorem subMu_spec (a b : Nat) (xs : List Nat) : MuEval subMu (a :: b :: xs) (a - b) :=
  muEval_comp2 (.proj 1 (a :: b :: xs)) (.proj 0 (a :: b :: xs)) (subRevMu_spec b a [])

/-- Zero-branching `if c = 0 then t else e` on `c :: t :: e :: xs`. -/
def ifZeroMu : MuRec := .primRec (.proj 0) (.proj 3)

theorem ifZeroMu_spec (c t e : Nat) (xs : List Nat) :
    MuEval ifZeroMu (c :: t :: e :: xs) (if c = 0 then t else e) := by
  induction c with
  | zero =>
    simpa [ifZeroMu] using MuEval.primRec_zero (step := .proj 3) (.proj 0 (t :: e :: xs))
  | succ c ih =>
    simpa [ifZeroMu] using MuEval.primRec_succ ih (.proj 3 (c :: (if c = 0 then t else e) :: t :: e :: xs))

/-- `notZeroMu [n] = if n = 0 then 1 else 0`. -/
def notZeroMu : MuRec := comp3 ifZeroMu (.proj 0) (constMu 1) .zero

theorem notZeroMu_spec (n : Nat) (xs : List Nat) :
    MuEval notZeroMu (n :: xs) (if n = 0 then 1 else 0) :=
  muEval_comp3 (.proj 0 (n :: xs)) (constMu_spec 1 (n :: xs)) (.zero (n :: xs))
    (ifZeroMu_spec n 1 0 [])

/-- `isZeroMu [n] = if n = 0 then 0 else 1`. -/
def isZeroMu : MuRec := comp3 ifZeroMu (.proj 0) .zero (constMu 1)

theorem isZeroMu_spec (n : Nat) (xs : List Nat) :
    MuEval isZeroMu (n :: xs) (if n = 0 then 0 else 1) :=
  muEval_comp3 (.proj 0 (n :: xs)) (.zero (n :: xs)) (constMu_spec 1 (n :: xs))
    (ifZeroMu_spec n 0 1 [])

/-- Symmetric distance `(a - b) + (b - a)` (equals `0` iff `a = b`). -/
def distMu : MuRec :=
  comp2 addMu (comp2 subMu (.proj 0) (.proj 1)) (comp2 subMu (.proj 1) (.proj 0))

theorem distMu_spec (a b : Nat) (xs : List Nat) :
    MuEval distMu (a :: b :: xs) ((a - b) + (b - a)) :=
  muEval_comp2
    (muEval_comp2 (.proj 0 (a :: b :: xs)) (.proj 1 (a :: b :: xs)) (subMu_spec a b []))
    (muEval_comp2 (.proj 1 (a :: b :: xs)) (.proj 0 (a :: b :: xs)) (subMu_spec b a []))
    (addMu_spec (a - b) (b - a) [])

/-- `pow2Mu [a] = 2 ^ a`. -/
def pow2Mu : MuRec := .primRec (constMu 1) (comp2 addMu (.proj 1) (.proj 1))

theorem pow2Mu_spec (a : Nat) (xs : List Nat) : MuEval pow2Mu (a :: xs) (2 ^ a) := by
  induction a with
  | zero =>
    simpa [pow2Mu] using MuEval.primRec_zero (step := comp2 addMu (.proj 1) (.proj 1)) (constMu_spec 1 xs)
  | succ a ih =>
    have hstep : MuEval (comp2 addMu (.proj 1) (.proj 1)) (a :: (2 ^ a) :: xs) (2 ^ a + 2 ^ a) :=
      muEval_comp2 (.proj 1 (a :: (2 ^ a) :: xs)) (.proj 1 (a :: (2 ^ a) :: xs))
        (addMu_spec (2 ^ a) (2 ^ a) [])
    have heq : 2 ^ a + 2 ^ a = 2 ^ (a + 1) := by rw [Nat.pow_succ]; omega
    rw [← heq]
    exact .primRec_succ ih hstep

/-- Bijective pairing `pairMu [a, b] = 2 ^ a * (2 * b + 1)` matching `encTree (f ▲ a)`. -/
def pairMu : MuRec :=
  comp2 mulMu (comp1 pow2Mu (.proj 0)) (comp1 .succ (comp2 addMu (.proj 1) (.proj 1)))

theorem pairMu_spec (a b : Nat) (xs : List Nat) :
    MuEval pairMu (a :: b :: xs) (2 ^ a * (2 * b + 1)) := by
  have h1 : MuEval (comp1 pow2Mu (.proj 0)) (a :: b :: xs) (2 ^ a) :=
    muEval_comp1 (.proj 0 (a :: b :: xs)) (pow2Mu_spec a [])
  have h2 : MuEval (comp1 .succ (comp2 addMu (.proj 1) (.proj 1))) (a :: b :: xs) (b + b + 1) :=
    muEval_comp1
      (muEval_comp2 (.proj 1 (a :: b :: xs)) (.proj 1 (a :: b :: xs)) (addMu_spec b b []))
      (.succ (b + b) [])
  have heq : b + b + 1 = 2 * b + 1 := by omega
  rw [heq] at h2
  exact muEval_comp2 h1 h2 (mulMu_spec (2 ^ a) (2 * b + 1) [])

/-- `mod2Mu [n] = n % 2`. -/
def mod2Mu : MuRec := .primRec .zero (comp1 notZeroMu (.proj 1))

theorem mod2Mu_spec (n : Nat) (xs : List Nat) : MuEval mod2Mu (n :: xs) (n % 2) := by
  induction n with
  | zero =>
    simpa [mod2Mu] using MuEval.primRec_zero (step := comp1 notZeroMu (.proj 1)) (.zero xs)
  | succ n ih =>
    have hstep : MuEval (comp1 notZeroMu (.proj 1)) (n :: (n % 2) :: xs)
        (if n % 2 = 0 then 1 else 0) :=
      muEval_comp1 (.proj 1 (n :: (n % 2) :: xs)) (notZeroMu_spec (n % 2) [])
    have heq : (if n % 2 = 0 then 1 else 0) = (n + 1) % 2 := by
      by_cases h : n % 2 = 0 <;> simp [h] <;> omega
    rw [heq] at hstep
    exact .primRec_succ ih hstep

/-- `div2Mu [n] = n / 2`. -/
def div2Mu : MuRec := .primRec .zero (comp2 addMu (.proj 1) (comp1 mod2Mu (.proj 0)))

theorem div2Mu_spec (n : Nat) (xs : List Nat) : MuEval div2Mu (n :: xs) (n / 2) := by
  induction n with
  | zero =>
    simpa [div2Mu] using MuEval.primRec_zero (step := comp2 addMu (.proj 1) (comp1 mod2Mu (.proj 0))) (.zero xs)
  | succ n ih =>
    have hstep : MuEval (comp2 addMu (.proj 1) (comp1 mod2Mu (.proj 0))) (n :: (n / 2) :: xs)
        (n / 2 + n % 2) :=
      muEval_comp2 (.proj 1 (n :: (n / 2) :: xs))
        (muEval_comp1 (.proj 0 (n :: (n / 2) :: xs)) (mod2Mu_spec n []))
        (addMu_spec (n / 2) (n % 2) [])
    have heq : n / 2 + n % 2 = (n + 1) / 2 := by omega
    rw [heq] at hstep
    exact .primRec_succ ih hstep

/-- `div2IterMu [k, n] = n / 2 ^ k`. -/
def div2IterMu : MuRec := .primRec (.proj 0) (comp1 div2Mu (.proj 1))

theorem div2IterMu_spec (k n : Nat) (xs : List Nat) :
    MuEval div2IterMu (k :: n :: xs) (n / 2 ^ k) := by
  induction k with
  | zero =>
    simpa [div2IterMu] using MuEval.primRec_zero (step := comp1 div2Mu (.proj 1)) (.proj 0 (n :: xs))
  | succ k ih =>
    have hstep : MuEval (comp1 div2Mu (.proj 1)) (k :: (n / 2 ^ k) :: n :: xs) ((n / 2 ^ k) / 2) :=
      muEval_comp1 (.proj 1 (k :: (n / 2 ^ k) :: n :: xs)) (div2Mu_spec (n / 2 ^ k) [])
    have heq : (n / 2 ^ k) / 2 = n / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    rw [heq] at hstep
    exact .primRec_succ ih hstep

/-- `divByPow2Mu [m, n]` is `0` iff `2 ^ m ∣ n` (i.e. `(n / 2 ^ m) * 2 ^ m = n`). -/
def divByPow2Mu : MuRec :=
  comp2 distMu
    (comp2 mulMu (comp2 div2IterMu (.proj 0) (.proj 1)) (comp1 pow2Mu (.proj 0)))
    (.proj 1)

theorem divByPow2Mu_spec (m n : Nat) (xs : List Nat) :
    MuEval divByPow2Mu (m :: n :: xs)
      (((n / 2 ^ m) * 2 ^ m - n) + (n - (n / 2 ^ m) * 2 ^ m)) :=
  muEval_comp2
    (muEval_comp2
      (muEval_comp2 (.proj 0 (m :: n :: xs)) (.proj 1 (m :: n :: xs)) (div2IterMu_spec m n []))
      (muEval_comp1 (.proj 0 (m :: n :: xs)) (pow2Mu_spec m []))
      (mulMu_spec (n / 2 ^ m) (2 ^ m) []))
    (.proj 1 (m :: n :: xs))
    (distMu_spec ((n / 2 ^ m) * 2 ^ m) n [])

/-- Helper arithmetic lemma: for `n = 2 ^ a * (2 * b + 1)`, `(n / 2 ^ m) * 2 ^ m = n ↔ m ≤ a`. -/
theorem mul_div_pow2_eq_iff (a b m : Nat) :
    ((2 ^ a * (2 * b + 1)) / 2 ^ m) * 2 ^ m = 2 ^ a * (2 * b + 1) ↔ m ≤ a := by
  constructor
  · intro heq
    if hle : m ≤ a then
      exact hle
    else
      have hgt : a + 1 ≤ m := by omega
      have hpow : 2 ^ m = 2 ^ a * 2 ^ (m - a) := by
        rw [← Nat.pow_add]; congr 1; omega
      have h2 : 2 ^ (m - a) = 2 * 2 ^ (m - a - 1) := by
        have hma : m - a = (m - a - 1) + 1 := by omega
        have h2' : 2 ^ (m - a) = 2 ^ ((m - a - 1) + 1) := congrArg (2 ^ ·) hma
        rw [Nat.pow_succ, Nat.mul_comm] at h2'
        exact h2'
      have hdiv : 2 ^ a * (2 * b + 1) = (2 ^ a * (2 * b + 1) / 2 ^ m) * (2 ^ a * (2 * 2 ^ (m - a - 1))) := by
        rw [← h2, ← hpow, heq]
      have hpos : 0 < 2 ^ a := Nat.pow_pos (by omega)
      have hmul : 2 ^ a * (2 * b + 1) = 2 ^ a * (2 * ((2 ^ a * (2 * b + 1) / 2 ^ m) * 2 ^ (m - a - 1))) := by
        let q := 2 ^ a * (2 * b + 1) / 2 ^ m
        let r := 2 ^ (m - a - 1)
        calc 2 ^ a * (2 * b + 1)
            = q * (2 ^ a * (2 * r)) := hdiv
          _ = (q * 2 ^ a) * (2 * r) := (Nat.mul_assoc q (2 ^ a) (2 * r)).symm
          _ = (2 ^ a * q) * (2 * r) := by rw [Nat.mul_comm q (2 ^ a)]
          _ = 2 ^ a * (q * (2 * r)) := Nat.mul_assoc (2 ^ a) q (2 * r)
          _ = 2 ^ a * (2 * (q * r)) := by rw [Nat.mul_left_comm q 2 r]
      have hodd : 2 * b + 1 = 2 * ((2 ^ a * (2 * b + 1) / 2 ^ m) * 2 ^ (m - a - 1)) :=
        Nat.eq_of_mul_eq_mul_left hpos hmul
      exact False.elim (by omega)
  · intro hle
    have hpow : 2 ^ a = 2 ^ m * 2 ^ (a - m) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
    rw [hpow, Nat.mul_assoc, Nat.mul_div_right _ hpos, Nat.mul_comm (2 ^ m)]

/-- `fstAuxMu [k, n]` counts `{j < k | 2 ^ (j + 1) ∣ n}`. -/
def fstAuxMu : MuRec :=
  .primRec .zero
    (comp2 addMu (.proj 1)
      (comp3 ifZeroMu (comp2 divByPow2Mu (comp1 .succ (.proj 0)) (.proj 2)) (constMu 1) .zero))

theorem fstAuxMu_spec_of_pos (a b : Nat) :
    ∀ k (xs : List Nat),
      MuEval fstAuxMu (k :: (2 ^ a * (2 * b + 1)) :: xs) (Nat.min k a) := by
  intro k
  induction k with
  | zero =>
    intro xs
    simpa [fstAuxMu] using MuEval.primRec_zero
      (step := comp2 addMu (.proj 1)
        (comp3 ifZeroMu (comp2 divByPow2Mu (comp1 .succ (.proj 0)) (.proj 2)) (constMu 1) .zero))
      (.zero ((2 ^ a * (2 * b + 1)) :: xs))
  | succ k ih =>
    intro xs
    let n := 2 ^ a * (2 * b + 1)
    have hdiv := muEval_comp2
      (muEval_comp1 (.proj 0 (k :: Nat.min k a :: n :: xs)) (.succ k []))
      (.proj 2 (k :: Nat.min k a :: n :: xs))
      (divByPow2Mu_spec (k + 1) n [])
    have hcond := muEval_comp3 hdiv
      (constMu_spec 1 (k :: Nat.min k a :: n :: xs))
      (.zero (k :: Nat.min k a :: n :: xs))
      (ifZeroMu_spec (((n / 2 ^ (k + 1)) * 2 ^ (k + 1) - n) + (n - (n / 2 ^ (k + 1)) * 2 ^ (k + 1))) 1 0 [])
    have hstep := muEval_comp2 (.proj 1 (k :: Nat.min k a :: n :: xs)) hcond
      (addMu_spec (Nat.min k a)
        (if (((n / 2 ^ (k + 1)) * 2 ^ (k + 1) - n) + (n - (n / 2 ^ (k + 1)) * 2 ^ (k + 1))) = 0 then 1 else 0) [])
    have hiff : (((n / 2 ^ (k + 1)) * 2 ^ (k + 1) - n) + (n - (n / 2 ^ (k + 1)) * 2 ^ (k + 1)) = 0) ↔ k + 1 ≤ a := by
      dsimp only [n]
      rw [← mul_div_pow2_eq_iff a b (k + 1)]
      exact ⟨fun h => by omega, fun h => by rw [h]; omega⟩
    have heq : Nat.min k a +
        (if (((n / 2 ^ (k + 1)) * 2 ^ (k + 1) - n) + (n - (n / 2 ^ (k + 1)) * 2 ^ (k + 1))) = 0 then 1 else 0) =
        Nat.min (k + 1) a := by
      by_cases h : k + 1 ≤ a
      · have h0 : (((n / 2 ^ (k + 1)) * 2 ^ (k + 1) - n) + (n - (n / 2 ^ (k + 1)) * 2 ^ (k + 1))) = 0 :=
          hiff.mpr h
        simp only [h0, ↓reduceIte, Nat.min_def]
        split <;> (try split) <;> omega
      · have hne : (((n / 2 ^ (k + 1)) * 2 ^ (k + 1) - n) + (n - (n / 2 ^ (k + 1)) * 2 ^ (k + 1))) ≠ 0 :=
          fun h0 => h (hiff.mp h0)
        simp only [hne, ↓reduceIte, Nat.min_def]
        split <;> (try split) <;> omega
    rw [heq] at hstep
    exact .primRec_succ (ih xs) hstep

/-- First projection `fstMu [n] = (splitPow2 n).1` for `n ≥ 1` (and `0` for `n = 0`). -/
def fstMu : MuRec := comp2 fstAuxMu (.proj 0) (.proj 0)

theorem fstMu_pair (a b : Nat) (xs : List Nat) :
    MuEval fstMu ((2 ^ a * (2 * b + 1)) :: xs) a := by
  let n := 2 ^ a * (2 * b + 1)
  have h1 : a < 2 ^ a := lt_two_pow a
  have h2 : 2 ^ a ≤ n := Nat.le_mul_of_pos_right _ (by omega)
  have hmin : Nat.min n a = a := by simp only [Nat.min_def]; split <;> omega
  have hev := muEval_comp2 (.proj 0 (n :: xs)) (.proj 0 (n :: xs)) (fstAuxMu_spec_of_pos a b n [])
  rw [hmin] at hev
  exact hev

theorem fstMu_spec {n : Nat} (hn : 0 < n) (xs : List Nat) :
    MuEval fstMu (n :: xs) (splitPow2 n).1 := by
  have h := fstMu_pair (splitPow2 n).1 (splitPow2 n).2 xs
  rwa [splitPow2_spec hn] at h

/-- Second projection `sndMu [n] = (splitPow2 n).2` for `n ≥ 1`. -/
def sndMu : MuRec := comp1 div2Mu (comp2 div2IterMu fstMu (.proj 0))

theorem sndMu_pair (a b : Nat) (xs : List Nat) :
    MuEval sndMu ((2 ^ a * (2 * b + 1)) :: xs) b := by
  let n := 2 ^ a * (2 * b + 1)
  have hpos : 0 < 2 ^ a := Nat.pow_pos (by omega)
  have hdiv : n / 2 ^ a = 2 * b + 1 := Nat.mul_div_right (2 * b + 1) hpos
  have h1 := muEval_comp2 (fstMu_pair a b xs) (.proj 0 (n :: xs)) (div2IterMu_spec a n [])
  rw [hdiv] at h1
  have h2 := muEval_comp1 h1 (div2Mu_spec (2 * b + 1) [])
  have hb : (2 * b + 1) / 2 = b := by omega
  rwa [hb] at h2

theorem sndMu_spec {n : Nat} (hn : 0 < n) (xs : List Nat) :
    MuEval sndMu (n :: xs) (splitPow2 n).2 := by
  have h := sndMu_pair (splitPow2 n).1 (splitPow2 n).2 xs
  rwa [splitPow2_spec hn] at h

/-- `fstMu [0] = 0` (also useful for uniform totality). -/
theorem fstMu_zero_aux (k : Nat) (xs : List Nat) : MuEval fstAuxMu (k :: 0 :: xs) k := by
  induction k with
  | zero =>
    simpa [fstAuxMu] using MuEval.primRec_zero
      (step := comp2 addMu (.proj 1)
        (comp3 ifZeroMu (comp2 divByPow2Mu (comp1 .succ (.proj 0)) (.proj 2)) (constMu 1) .zero))
      (.zero (0 :: xs))
  | succ k ih =>
    have hdiv := muEval_comp2
      (muEval_comp1 (.proj 0 (k :: k :: 0 :: xs)) (.succ k []))
      (.proj 2 (k :: k :: 0 :: xs))
      (divByPow2Mu_spec (k + 1) 0 [])
    have h0 : (((0 / 2 ^ (k + 1)) * 2 ^ (k + 1) - 0) + (0 - (0 / 2 ^ (k + 1)) * 2 ^ (k + 1))) = 0 := by
      simp
    rw [h0] at hdiv
    have hcond := muEval_comp3 hdiv
      (constMu_spec 1 (k :: k :: 0 :: xs))
      (.zero (k :: k :: 0 :: xs))
      (ifZeroMu_spec 0 1 0 [])
    simp only [↓reduceIte] at hcond
    have hstep := muEval_comp2 (.proj 1 (k :: k :: 0 :: xs)) hcond (addMu_spec k 1 [])
    exact .primRec_succ ih hstep

theorem fstMu_zero (xs : List Nat) : MuEval fstMu (0 :: xs) 0 :=
  muEval_comp2 (.proj 0 (0 :: xs)) (.proj 0 (0 :: xs)) (fstMu_zero_aux 0 [])

theorem sndMu_zero (xs : List Nat) : MuEval sndMu (0 :: xs) 0 := by
  have h1 := muEval_comp2 (fstMu_zero xs) (.proj 0 (0 :: xs)) (div2IterMu_spec 0 0 [])
  simp only [Nat.pow_zero, Nat.zero_div] at h1
  exact muEval_comp1 h1 (div2Mu_spec 0 [])

/-- Total helper `fstNat n := if n = 0 then 0 else (splitPow2 n).1`. -/
def fstNat (n : Nat) : Nat := if n = 0 then 0 else (splitPow2 n).1

/-- Total helper `sndNat n := if n = 0 then 0 else (splitPow2 n).2`. -/
def sndNat (n : Nat) : Nat := if n = 0 then 0 else (splitPow2 n).2

theorem fstMu_total (n : Nat) (xs : List Nat) : MuEval fstMu (n :: xs) (fstNat n) := by
  cases n with
  | zero => exact fstMu_zero xs
  | succ n =>
    simp only [fstNat, Nat.succ_ne_zero, ↓reduceIte]
    exact fstMu_spec (by omega) xs

theorem sndMu_total (n : Nat) (xs : List Nat) : MuEval sndMu (n :: xs) (sndNat n) := by
  cases n with
  | zero => exact sndMu_zero xs
  | succ n =>
    simp only [sndNat, Nat.succ_ne_zero, ↓reduceIte]
    exact sndMu_spec (by omega) xs

/-! ### Course-of-Values Recursion via `pairMu`-Encoded Lists -/

/-- Encode a list of natural numbers as a single natural number via `2^h * (2*t + 1)`. -/
def encNatList : List Nat → Nat
  | [] => 0
  | h :: t => 2 ^ h * (2 * encNatList t + 1)

/-- `dropMu [i, L]` applies `sndMu` `i` times to `L`. -/
def dropMu : MuRec := .primRec (.proj 0) (comp1 sndMu (.proj 1))

theorem dropMu_spec : ∀ (i : Nat) (L : List Nat) (xs : List Nat),
    MuEval dropMu (i :: encNatList L :: xs) (encNatList (L.drop i)) := by
  intro i
  induction i with
  | zero =>
    intro L xs
    simpa [dropMu] using MuEval.primRec_zero (step := comp1 sndMu (.proj 1)) (.proj 0 (encNatList L :: xs))
  | succ i ih =>
    intro L xs
    have hstep := muEval_comp1 (.proj 1 (i :: encNatList (L.drop i) :: encNatList L :: xs))
      (sndMu_total (encNatList (L.drop i)) [])
    have heq : sndNat (encNatList (L.drop i)) = encNatList (L.drop (i + 1)) := by
      cases hdrop : L.drop i with
      | nil =>
        have hnil : L.drop (i + 1) = [] := by
          rw [← List.drop_drop, hdrop]; rfl
        rw [hnil]; rfl
      | cons h t =>
        have hcons : L.drop (i + 1) = t := by
          rw [← List.drop_drop, hdrop]; rfl
        rw [hcons]
        simp only [encNatList, sndNat]
        have hpos : 0 < 2 ^ h * (2 * encNatList t + 1) :=
          Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
        have hne : 2 ^ h * (2 * encNatList t + 1) ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        have hsp := splitPow2_spec hpos
        obtain ⟨_, hb⟩ := pairPow2_inj hsp
        exact hb
    rw [heq] at hstep
    exact .primRec_succ (ih L xs) hstep

/-- `nthMu [i, L]` extracts the `i`-th element of a `pairMu`-encoded list `L` (or `0` out of bounds). -/
def nthMu : MuRec := comp1 fstMu dropMu

theorem nthMu_spec (i : Nat) (L : List Nat) (xs : List Nat) :
    MuEval nthMu (i :: encNatList L :: xs) (L.getD i 0) := by
  have h1 := dropMu_spec i L xs
  have h2 := muEval_comp1 h1 (fstMu_total (encNatList (L.drop i)) [])
  have heq : fstNat (encNatList (L.drop i)) = L.getD i 0 := by
    clear h1 h2
    induction L generalizing i with
    | nil =>
      simp [fstNat, encNatList]
    | cons h t ih =>
      cases i with
      | zero =>
        simp only [List.drop_zero, List.getD_cons_zero, encNatList, fstNat]
        have hpos : 0 < 2 ^ h * (2 * encNatList t + 1) :=
          Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
        have hne : 2 ^ h * (2 * encNatList t + 1) ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        have hsp := splitPow2_spec hpos
        obtain ⟨ha, _⟩ := pairPow2_inj hsp
        exact ha
      | succ i =>
        simpa [List.drop_succ_cons, List.getD_cons_succ] using ih i
  rwa [heq] at h2

/-- Reverse table `[g(k-1), g(k-2), ..., g(0)]` of length `k`. -/
def covList (g : Nat → Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => g k :: covList g k

theorem covList_getD (g : Nat → Nat) : ∀ (k j : Nat), j < k →
    (covList g k).getD ((k - 1) - j) 0 = g j := by
  intro k
  induction k with
  | zero => intro j hj; exact False.elim (by omega)
  | succ k ih =>
    intro j hj
    by_cases hjk : j = k
    · subst hjk
      have h0 : (j + 1 - 1) - j = 0 := by omega
      rw [h0]; rfl
    · have hlt : j < k := by omega
      have hidx : (k + 1 - 1) - j = ((k - 1) - j) + 1 := by omega
      rw [hidx]
      simpa [covList] using ih j hlt

/-- `lookupPrevMu jMu` evaluates `g(j)` from `[k, table]` where `table = encNatList (covList g k)`,
for any `j < k`. -/
def lookupPrevMu (jMu : MuRec) : MuRec :=
  comp2 nthMu (comp2 subMu (comp1 predMu (.proj 0)) jMu) (.proj 1)

theorem lookupPrevMu_spec {g : Nat → Nat} {jMu : MuRec} {k j : Nat} {xs : List Nat}
    (hj : MuEval jMu (k :: encNatList (covList g k) :: xs) j) (hlt : j < k) :
    MuEval (lookupPrevMu jMu) (k :: encNatList (covList g k) :: xs) (g j) := by
  have hp := muEval_comp1 (.proj 0 (k :: encNatList (covList g k) :: xs)) (predMu_eval k [])
  have hsub := muEval_comp2 hp hj (subMu_spec (k - 1) j [])
  have hnth := muEval_comp2 hsub (.proj 1 (k :: encNatList (covList g k) :: xs))
    (nthMu_spec ((k - 1) - j) (covList g k) [])
  rwa [covList_getD g k j hlt] at hnth

/-- Course-of-values table builder `covTableMu step [m] = encNatList (covList g m)`. -/
def covTableMu (step : MuRec) : MuRec :=
  .primRec .zero (comp2 pairMu (comp2 step (.proj 0) (.proj 1)) (.proj 1))

theorem covTableMu_spec {step : MuRec} {g : Nat → Nat}
    (hstep : ∀ k, MuEval step [k, encNatList (covList g k)] (g k)) :
    ∀ m (xs : List Nat), MuEval (covTableMu step) (m :: xs) (encNatList (covList g m)) := by
  intro m
  induction m with
  | zero =>
    intro xs
    simpa [covTableMu, covList, encNatList] using
      MuEval.primRec_zero (step := comp2 pairMu (comp2 step (.proj 0) (.proj 1)) (.proj 1)) (.zero xs)
  | succ m ih =>
    intro xs
    have hs := muEval_comp2
      (.proj 0 (m :: encNatList (covList g m) :: xs))
      (.proj 1 (m :: encNatList (covList g m) :: xs))
      (hstep m)
    have hp := muEval_comp2 hs (.proj 1 (m :: encNatList (covList g m) :: xs))
      (pairMu_spec (g m) (encNatList (covList g m)) [])
    exact .primRec_succ (ih xs) hp

/-- Course-of-values recursion `covMu step [n] = g n`. -/
def covMu (step : MuRec) : MuRec :=
  comp1 fstMu (comp1 (covTableMu step) (comp1 .succ (.proj 0)))

theorem covMu_spec {step : MuRec} {g : Nat → Nat}
    (hstep : ∀ k, MuEval step [k, encNatList (covList g k)] (g k))
    (n : Nat) (xs : List Nat) :
    MuEval (covMu step) (n :: xs) (g n) := by
  have h1 := muEval_comp1 (.proj 0 (n :: xs)) (.succ n [])
  have h2 := muEval_comp1 h1 (covTableMu_spec hstep (n + 1) [])
  have h3 := muEval_comp1 h2 (fstMu_pair (g n) (encNatList (covList g n)) [])
  exact h3

end MuRecArithmetic

/-! ## Part 2: Primitive-Recursive `isNormMu` & `treedevMu` on Gödel Codes `encTree t` -/

section TreeCodeOps

/-- Boolean normality predicate on `TreeTerm`. -/
def isNormB : TreeTerm → Bool
  | Δ => true
  | .app Δ b => isNormB b
  | .app (.app Δ w) b => isNormB w && isNormB b
  | .app (.app (.app _ _) _) _ => false

theorem isNormB_iff (t : TreeTerm) : isNormB t = true ↔ TreeNorm t := by
  induction t with
  | node =>
    exact ⟨fun _ => .leaf, fun _ => rfl⟩
  | app f a ihf iha =>
    cases f with
    | node =>
      simp only [isNormB]
      exact ⟨fun h => .stem (iha.mp h), fun h => by cases h with | stem ha => exact iha.mpr ha⟩
    | app f1 f2 =>
      cases f1 with
      | node =>
        simp only [isNormB, Bool.and_eq_true]
        constructor
        · rintro ⟨h2, ha⟩
          have hf2 : TreeNorm f2 := by
            have := ihf.mp (by simpa [isNormB] using h2)
            cases this with | stem h => exact h
          exact .fork hf2 (iha.mp ha)
        · intro h
          cases h with
          | fork h2 ha =>
            exact ⟨by
              have := ihf.mpr (.stem h2)
              simpa [isNormB] using this, iha.mpr ha⟩
      | app _ _ =>
        simp only [isNormB, Bool.false_eq_true, false_iff]
        intro h; cases h

/-- Numeric normality indicator on Gödel codes: `0` if `TreeNorm (decTree n)`, else `1`. -/
def isNormNat (n : Nat) : Nat := if isNormB (decTree n) then 0 else 1

/-- Step function for `isNormMu` via course-of-values recursion on `[k, table]`. -/
def isNormStepMu : MuRec :=
  let fMu := comp1 fstMu (.proj 0)
  let aMu := comp1 sndMu (.proj 0)
  let f1Mu := comp1 fstMu fMu
  let f2Mu := comp1 sndMu fMu
  comp3 ifZeroMu (.proj 0) .zero
    (comp3 ifZeroMu fMu
      (lookupPrevMu aMu)
      (comp3 ifZeroMu f1Mu
        (comp1 isZeroMu (comp2 addMu (lookupPrevMu f2Mu) (lookupPrevMu aMu)))
        (constMu 1)))

theorem isNormStepMu_spec (k : Nat) :
    MuEval isNormStepMu [k, encNatList (covList isNormNat k)] (isNormNat k) := by
  let tbl := encNatList (covList isNormNat k)
  let xs := [k, tbl]
  have hf : MuEval (comp1 fstMu (.proj 0)) xs (fstNat k) :=
    muEval_comp1 (.proj 0 xs) (fstMu_total k [])
  have ha : MuEval (comp1 sndMu (.proj 0)) xs (sndNat k) :=
    muEval_comp1 (.proj 0 xs) (sndMu_total k [])
  have hf1 : MuEval (comp1 fstMu (comp1 fstMu (.proj 0))) xs (fstNat (fstNat k)) :=
    muEval_comp1 hf (fstMu_total (fstNat k) [])
  have hf2 : MuEval (comp1 sndMu (comp1 fstMu (.proj 0))) xs (sndNat (fstNat k)) :=
    muEval_comp1 hf (sndMu_total (fstNat k) [])
  cases k with
  | zero =>
    -- When k = 0, `ifZeroMu 0 0 elseBranch` still evaluates `elseBranch` in `comp3`!
    -- All `lookupPrevMu` indices are `0 - 1 - 0 = 0`, returning `0` on empty list.
    have hla : MuEval (lookupPrevMu (comp1 sndMu (.proj 0))) xs 0 := by
      have hp := muEval_comp1 (.proj 0 xs) (predMu_eval 0 [])
      have hsub := muEval_comp2 hp ha (subMu_spec 0 0 [])
      exact muEval_comp2 hsub (.proj 1 xs) (nthMu_spec 0 [] [])
    have hlf2 : MuEval (lookupPrevMu (comp1 sndMu (comp1 fstMu (.proj 0)))) xs 0 := by
      have hp := muEval_comp1 (.proj 0 xs) (predMu_eval 0 [])
      have hsub := muEval_comp2 hp hf2 (subMu_spec 0 0 [])
      exact muEval_comp2 hsub (.proj 1 xs) (nthMu_spec 0 [] [])
    have hadd := muEval_comp2 hlf2 hla (addMu_spec 0 0 [])
    have hisz := muEval_comp1 hadd (isZeroMu_spec 0 [])
    have hbr2 := muEval_comp3 hf1 hisz (constMu_spec 1 xs) (ifZeroMu_spec 0 0 1 [])
    have hbr1 := muEval_comp3 hf hla hbr2 (ifZeroMu_spec 0 0 0 [])
    exact muEval_comp3 (.proj 0 xs) (.zero xs) hbr1 (ifZeroMu_spec 0 0 0 [])
  | succ k' =>
    have hpos : 0 < k' + 1 := by omega
    have hlt := splitPow2_lt hpos
    have hfk : fstNat (k' + 1) = (splitPow2 (k' + 1)).1 := by
      simp [fstNat]
    have hak : sndNat (k' + 1) = (splitPow2 (k' + 1)).2 := by
      simp [sndNat]
    have hflt : fstNat (k' + 1) < k' + 1 := hfk ▸ hlt.1
    have halt : sndNat (k' + 1) < k' + 1 := hak ▸ hlt.2
    have hf2lt : sndNat (fstNat (k' + 1)) < k' + 1 := by
      cases hfv : fstNat (k' + 1) with
      | zero => simp [sndNat]
      | succ f' =>
        have hltf := splitPow2_lt (n := f' + 1) (by omega)
        have : sndNat (f' + 1) = (splitPow2 (f' + 1)).2 := by simp [sndNat]
        omega
    have hla : MuEval (lookupPrevMu (comp1 sndMu (.proj 0))) xs (isNormNat (sndNat (k' + 1))) :=
      lookupPrevMu_spec ha halt
    have hlf2 : MuEval (lookupPrevMu (comp1 sndMu (comp1 fstMu (.proj 0)))) xs
        (isNormNat (sndNat (fstNat (k' + 1)))) :=
      lookupPrevMu_spec hf2 hf2lt
    have hadd := muEval_comp2 hlf2 hla
      (addMu_spec (isNormNat (sndNat (fstNat (k' + 1)))) (isNormNat (sndNat (k' + 1))) [])
    have hisz := muEval_comp1 hadd
      (isZeroMu_spec (isNormNat (sndNat (fstNat (k' + 1))) + isNormNat (sndNat (k' + 1))) [])
    have hbr2 := muEval_comp3 hf1 hisz (constMu_spec 1 xs)
      (ifZeroMu_spec (fstNat (fstNat (k' + 1)))
        (if isNormNat (sndNat (fstNat (k' + 1))) + isNormNat (sndNat (k' + 1)) = 0 then 0 else 1) 1 [])
    have hbr1 := muEval_comp3 hf hla hbr2
      (ifZeroMu_spec (fstNat (k' + 1)) (isNormNat (sndNat (k' + 1)))
        (if fstNat (fstNat (k' + 1)) = 0 then
          (if isNormNat (sndNat (fstNat (k' + 1))) + isNormNat (sndNat (k' + 1)) = 0 then 0 else 1)
         else 1) [])
    have hres := muEval_comp3 (.proj 0 xs) (.zero xs) hbr1
      (ifZeroMu_spec (k' + 1) 0
        (if fstNat (k' + 1) = 0 then isNormNat (sndNat (k' + 1))
         else if fstNat (fstNat (k' + 1)) = 0 then
           (if isNormNat (sndNat (fstNat (k' + 1))) + isNormNat (sndNat (k' + 1)) = 0 then 0 else 1)
         else 1) [])
    have hval : (if k' + 1 = 0 then 0
        else if fstNat (k' + 1) = 0 then isNormNat (sndNat (k' + 1))
        else if fstNat (fstNat (k' + 1)) = 0 then
          (if isNormNat (sndNat (fstNat (k' + 1))) + isNormNat (sndNat (k' + 1)) = 0 then 0 else 1)
        else 1) = isNormNat (k' + 1) := by
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [show isNormNat (k' + 1) = (if isNormB (decTree (k' + 1)) then 0 else 1) from rfl,
          decTree_succ, ← hfk, ← hak]
      cases hfv : fstNat (k' + 1) with
      | zero =>
        simp [decTree_zero, isNormB, isNormNat]
      | succ f' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [decTree_succ]
        have hf1e : fstNat (f' + 1) = (splitPow2 (f' + 1)).1 := by simp [fstNat]
        have hf2e : sndNat (f' + 1) = (splitPow2 (f' + 1)).2 := by simp [sndNat]
        rw [← hf1e, ← hf2e]
        cases hf1v : fstNat (f' + 1) with
        | zero =>
          simp only [↓reduceIte, decTree_zero, isNormB, isNormNat]
          have hbool : ∀ b1 b2 : Bool,
              (if (if b1 = true then 0 else 1) + (if b2 = true then 0 else 1) = 0 then 0 else 1) =
              if (b1 && b2) = true then 0 else 1 := by
            intro b1 b2; cases b1 <;> cases b2 <;> rfl
          exact hbool _ _
        | succ f1' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          rw [decTree_succ]
          rfl
    rwa [hval] at hres

/-- Total `MuRec` function deciding `TreeNorm` on `encTree` codes (`0` if normal, `1` if not). -/
def isNormMu : MuRec := covMu isNormStepMu

theorem isNormMu_eval (n : Nat) (xs : List Nat) : MuEval isNormMu (n :: xs) (isNormNat n) :=
  covMu_spec isNormStepMu_spec n xs

/-- **`isNormMu_spec`**: `isNormMu` computes `0` if `TreeNorm t` and `1` otherwise. -/
theorem isNormMu_spec (t : TreeTerm) (xs : List Nat) :
    MuEval isNormMu (encTree t :: xs) (if isNormB t then 0 else 1) := by
  have h := isNormMu_eval (encTree t) xs
  simpa [isNormNat, decTree_encTree] using h

/-! ### Primitive-Recursive `treedevMu` Simulating Takahashi's `treedev` -/

/-- Exact numeric `treedev` function on Gödel codes: `encTree (treedev (decTree n))`. -/
def treedevNat (n : Nat) : Nat := encTree (treedev (decTree n))

/-- Helper: `lookupPrevMu` is total on `[k, encNatList (covList g k)]` for ANY `j`
(returning `g j` when `j < k`, and some `Nat` even when `j ≥ k`). -/
theorem lookupPrevMu_total {g : Nat → Nat} {jMu : MuRec} {k j : Nat} {xs : List Nat}
    (hj : MuEval jMu (k :: encNatList (covList g k) :: xs) j) :
    MuEval (lookupPrevMu jMu) (k :: encNatList (covList g k) :: xs)
      ((covList g k).getD ((k - 1) - j) 0) := by
  have hp := muEval_comp1 (.proj 0 (k :: encNatList (covList g k) :: xs)) (predMu_eval k [])
  have hsub := muEval_comp2 hp hj (subMu_spec (k - 1) j [])
  exact muEval_comp2 hsub (.proj 1 (k :: encNatList (covList g k) :: xs))
    (nthMu_spec ((k - 1) - j) (covList g k) [])

/-- Step function for `treedevMu` via course-of-values recursion on `[k, table]`. -/
def treedevStepMu : MuRec :=
  let kMu := .proj 0
  let fMu := comp1 fstMu kMu
  let zMu := comp1 sndMu kMu
  let f1Mu := comp1 fstMu fMu
  let yMu := comp1 sndMu fMu
  let f11Mu := comp1 fstMu f1Mu
  let f12Mu := comp1 sndMu f1Mu
  let g1Mu := comp1 fstMu f12Mu
  let xMu := comp1 sndMu f12Mu
  let g11Mu := comp1 fstMu g1Mu
  let wMu := comp1 sndMu g1Mu
  let devF := lookupPrevMu fMu
  let devZ := lookupPrevMu zMu
  let devY := lookupPrevMu yMu
  let devX := lookupPrevMu xMu
  let devW := lookupPrevMu wMu
  let dflt := comp2 pairMu devF devZ
  let leafOut := devY
  let stemOut := comp2 pairMu (comp2 pairMu devY devZ) (comp2 pairMu devX devZ)
  let forkOut := comp2 pairMu (comp2 pairMu devZ devW) devX
  comp3 ifZeroMu kMu .zero
    (comp3 ifZeroMu fMu dflt
      (comp3 ifZeroMu f1Mu dflt
        (comp3 ifZeroMu f11Mu
          (comp3 ifZeroMu f12Mu leafOut
            (comp3 ifZeroMu g1Mu stemOut
              (comp3 ifZeroMu g11Mu forkOut dflt)))
          dflt)))

theorem treedevStepMu_spec (k : Nat) :
    MuEval treedevStepMu [k, encNatList (covList treedevNat k)] (treedevNat k) := by
  let tbl := encNatList (covList treedevNat k)
  let xs := [k, tbl]
  let f := fstNat k
  let z := sndNat k
  let f1 := fstNat f
  let y := sndNat f
  let f11 := fstNat f1
  let f12 := sndNat f1
  let g1 := fstNat f12
  let x := sndNat f12
  let g11 := fstNat g1
  let w := sndNat g1
  let L := covList treedevNat k
  let df := L.getD ((k - 1) - f) 0
  let dz := L.getD ((k - 1) - z) 0
  let dy := L.getD ((k - 1) - y) 0
  let dx := L.getD ((k - 1) - x) 0
  let dw := L.getD ((k - 1) - w) 0
  have hf : MuEval (comp1 fstMu (.proj 0)) xs f := muEval_comp1 (.proj 0 xs) (fstMu_total k [])
  have hz : MuEval (comp1 sndMu (.proj 0)) xs z := muEval_comp1 (.proj 0 xs) (sndMu_total k [])
  have hf1 : MuEval (comp1 fstMu (comp1 fstMu (.proj 0))) xs f1 := muEval_comp1 hf (fstMu_total f [])
  have hy : MuEval (comp1 sndMu (comp1 fstMu (.proj 0))) xs y := muEval_comp1 hf (sndMu_total f [])
  have hf11 : MuEval (comp1 fstMu (comp1 fstMu (comp1 fstMu (.proj 0)))) xs f11 :=
    muEval_comp1 hf1 (fstMu_total f1 [])
  have hf12 : MuEval (comp1 sndMu (comp1 fstMu (comp1 fstMu (.proj 0)))) xs f12 :=
    muEval_comp1 hf1 (sndMu_total f1 [])
  have hg1 : MuEval (comp1 fstMu (comp1 sndMu (comp1 fstMu (comp1 fstMu (.proj 0))))) xs g1 :=
    muEval_comp1 hf12 (fstMu_total f12 [])
  have hx : MuEval (comp1 sndMu (comp1 sndMu (comp1 fstMu (comp1 fstMu (.proj 0))))) xs x :=
    muEval_comp1 hf12 (sndMu_total f12 [])
  have hg11 : MuEval (comp1 fstMu (comp1 fstMu (comp1 sndMu (comp1 fstMu (comp1 fstMu (.proj 0)))))) xs g11 :=
    muEval_comp1 hg1 (fstMu_total g1 [])
  have hw : MuEval (comp1 sndMu (comp1 fstMu (comp1 sndMu (comp1 fstMu (comp1 fstMu (.proj 0)))))) xs w :=
    muEval_comp1 hg1 (sndMu_total g1 [])
  have hdf := lookupPrevMu_total (g := treedevNat) hf
  have hdz := lookupPrevMu_total (g := treedevNat) hz
  have hdy := lookupPrevMu_total (g := treedevNat) hy
  have hdx := lookupPrevMu_total (g := treedevNat) hx
  have hdw := lookupPrevMu_total (g := treedevNat) hw
  let dfltV := 2 ^ df * (2 * dz + 1)
  let stemV := 2 ^ (2 ^ dy * (2 * dz + 1)) * (2 * (2 ^ dx * (2 * dz + 1)) + 1)
  let forkV := 2 ^ (2 ^ dz * (2 * dw + 1)) * (2 * dx + 1)
  have hdflt : MuEval (comp2 pairMu (lookupPrevMu (comp1 fstMu (.proj 0)))
      (lookupPrevMu (comp1 sndMu (.proj 0)))) xs dfltV :=
    muEval_comp2 hdf hdz (pairMu_spec df dz [])
  have hstem : MuEval (comp2 pairMu
      (comp2 pairMu (lookupPrevMu (comp1 sndMu (comp1 fstMu (.proj 0)))) (lookupPrevMu (comp1 sndMu (.proj 0))))
      (comp2 pairMu (lookupPrevMu (comp1 sndMu (comp1 sndMu (comp1 fstMu (comp1 fstMu (.proj 0))))))
        (lookupPrevMu (comp1 sndMu (.proj 0))))) xs stemV :=
    muEval_comp2
      (muEval_comp2 hdy hdz (pairMu_spec dy dz []))
      (muEval_comp2 hdx hdz (pairMu_spec dx dz []))
      (pairMu_spec (2 ^ dy * (2 * dz + 1)) (2 ^ dx * (2 * dz + 1)) [])
  have hfork : MuEval (comp2 pairMu
      (comp2 pairMu (lookupPrevMu (comp1 sndMu (.proj 0)))
        (lookupPrevMu (comp1 sndMu (comp1 fstMu (comp1 sndMu (comp1 fstMu (comp1 fstMu (.proj 0))))))))
      (lookupPrevMu (comp1 sndMu (comp1 sndMu (comp1 fstMu (comp1 fstMu (.proj 0))))))) xs forkV :=
    muEval_comp2
      (muEval_comp2 hdz hdw (pairMu_spec dz dw []))
      hdx
      (pairMu_spec (2 ^ dz * (2 * dw + 1)) dx [])
  let b6 := if g11 = 0 then forkV else dfltV
  let b5 := if g1 = 0 then stemV else b6
  let b4 := if f12 = 0 then dy else b5
  let b3 := if f11 = 0 then b4 else dfltV
  let b2 := if f1 = 0 then dfltV else b3
  let b1 := if f = 0 then dfltV else b2
  let b0 := if k = 0 then 0 else b1
  have hb6 := muEval_comp3 hg11 hfork hdflt (ifZeroMu_spec g11 forkV dfltV [])
  have hb5 := muEval_comp3 hg1 hstem hb6 (ifZeroMu_spec g1 stemV b6 [])
  have hb4 := muEval_comp3 hf12 hdy hb5 (ifZeroMu_spec f12 dy b5 [])
  have hb3 := muEval_comp3 hf11 hb4 hdflt (ifZeroMu_spec f11 b4 dfltV [])
  have hb2 := muEval_comp3 hf1 hdflt hb3 (ifZeroMu_spec f1 dfltV b3 [])
  have hb1 := muEval_comp3 hf hdflt hb2 (ifZeroMu_spec f dfltV b2 [])
  have hb0 := muEval_comp3 (.proj 0 xs) (.zero xs) hb1 (ifZeroMu_spec k 0 b1 [])
  have hval : b0 = treedevNat k := by
    cases k with
    | zero => rfl
    | succ k' =>
      have hkpos : 0 < k' + 1 := by omega
      have hkf : f = (splitPow2 (k' + 1)).1 := by simp [f, fstNat]
      have hkz : z = (splitPow2 (k' + 1)).2 := by simp [z, sndNat]
      have hflt : f < k' + 1 := hkf ▸ (splitPow2_lt hkpos).1
      have hzlt : z < k' + 1 := hkz ▸ (splitPow2_lt hkpos).2
      have hdf_eq : df = treedevNat f := covList_getD treedevNat (k' + 1) f hflt
      have hdz_eq : dz = treedevNat z := covList_getD treedevNat (k' + 1) z hzlt
      have hdflt_eq : dfltV = encTree (treedev (decTree f) ▲ treedev (decTree z)) := by
        simp only [dfltV, hdf_eq, hdz_eq, treedevNat, encTree]
      simp only [b0, Nat.succ_ne_zero, ↓reduceIte]
      rw [treedevNat, decTree_succ, ← hkf, ← hkz]
      cases hfv : f with
      | zero =>
        simp only [b1, hfv, ↓reduceIte, decTree_zero, treedev]
        simpa [hfv, decTree_zero, treedev] using hdflt_eq
      | succ f' =>
        have hf1e : f1 = (splitPow2 (f' + 1)).1 := by simp [f1, hfv, fstNat]
        have hye : y = (splitPow2 (f' + 1)).2 := by simp [y, hfv, sndNat]
        have hf1lt : f1 < f' + 1 := hf1e ▸ (splitPow2_lt (n := f' + 1) (by omega)).1
        have hylt : y < f' + 1 := hye ▸ (splitPow2_lt (n := f' + 1) (by omega)).2
        have hdy_eq : dy = treedevNat y := covList_getD treedevNat (k' + 1) y (by omega)
        simp only [b1, hfv, Nat.succ_ne_zero, ↓reduceIte]
        rw [decTree_succ, ← hf1e, ← hye]
        cases hf1v : f1 with
        | zero =>
          simp only [b2, hf1v, ↓reduceIte, decTree_zero, treedev]
          simpa [hfv, decTree_succ, ← hf1e, ← hye, hf1v, decTree_zero, treedev] using hdflt_eq
        | succ f1' =>
          have hf11e : f11 = (splitPow2 (f1' + 1)).1 := by simp [f11, hf1v, fstNat]
          have hf12e : f12 = (splitPow2 (f1' + 1)).2 := by simp [f12, hf1v, sndNat]
          have hf12lt : f12 < f1' + 1 := hf12e ▸ (splitPow2_lt (n := f1' + 1) (by omega)).2
          simp only [b2, hf1v, Nat.succ_ne_zero, ↓reduceIte]
          rw [decTree_succ, ← hf11e, ← hf12e]
          cases hf11v : f11 with
          | succ f11' =>
            simp only [b3, hf11v, Nat.succ_ne_zero, ↓reduceIte]
            rw [decTree_succ]
            simpa [hfv, decTree_succ, ← hf1e, ← hye, hf1v, ← hf11e, ← hf12e, hf11v, treedev] using hdflt_eq
          | zero =>
            simp only [b3, hf11v, ↓reduceIte, decTree_zero]
            cases hf12v : f12 with
            | zero =>
              simp only [b4, hf12v, ↓reduceIte, decTree_zero, treedev]
              exact hdy_eq
            | succ f12' =>
              have hg1e : g1 = (splitPow2 (f12' + 1)).1 := by simp [g1, hf12v, fstNat]
              have hxe : x = (splitPow2 (f12' + 1)).2 := by simp [x, hf12v, sndNat]
              have hg1lt : g1 < f12' + 1 := hg1e ▸ (splitPow2_lt (n := f12' + 1) (by omega)).1
              have hxlt : x < f12' + 1 := hxe ▸ (splitPow2_lt (n := f12' + 1) (by omega)).2
              have hdx_eq : dx = treedevNat x := covList_getD treedevNat (k' + 1) x (by omega)
              simp only [b4, hf12v, Nat.succ_ne_zero, ↓reduceIte]
              rw [decTree_succ, ← hg1e, ← hxe]
              cases hg1v : g1 with
              | zero =>
                simp only [b5, hg1v, ↓reduceIte, decTree_zero, treedev, stemV, hdy_eq, hdz_eq, hdx_eq,
                  treedevNat, encTree]
              | succ g1' =>
                have hg11e : g11 = (splitPow2 (g1' + 1)).1 := by simp [g11, hg1v, fstNat]
                have hwe : w = (splitPow2 (g1' + 1)).2 := by simp [w, hg1v, sndNat]
                have hwlt : w < g1' + 1 := hwe ▸ (splitPow2_lt (n := g1' + 1) (by omega)).2
                have hdw_eq : dw = treedevNat w := covList_getD treedevNat (k' + 1) w (by omega)
                simp only [b5, hg1v, Nat.succ_ne_zero, ↓reduceIte]
                rw [decTree_succ, ← hg11e, ← hwe]
                cases hg11v : g11 with
                | zero =>
                  simp only [b6, hg11v, ↓reduceIte, decTree_zero, treedev, forkV, hdz_eq, hdw_eq, hdx_eq,
                    treedevNat, encTree]
                | succ g11' =>
                  simp only [b6, hg11v, Nat.succ_ne_zero, ↓reduceIte]
                  rw [decTree_succ]
                  simpa [hfv, decTree_succ, ← hf1e, ← hye, hf1v, ← hf11e, ← hf12e, hf11v,
                    decTree_zero, hf12v, ← hg1e, ← hxe, hg1v, ← hg11e, ← hwe, hg11v, treedev] using hdflt_eq
  change MuEval treedevStepMu xs b0 at hb0
  rwa [hval] at hb0

/-- Total `MuRec` function simulating Takahashi's complete development `treedev` on `encTree` codes. -/
def treedevMu : MuRec := covMu treedevStepMu

theorem treedevMu_eval (n : Nat) (xs : List Nat) : MuEval treedevMu (n :: xs) (treedevNat n) :=
  covMu_spec treedevStepMu_spec n xs

/-- **`treedevMu_spec`**: `MuEval treedevMu [encTree t] (encTree (treedev t))`. -/
theorem treedevMu_spec (t : TreeTerm) (xs : List Nat) :
    MuEval treedevMu (encTree t :: xs) (encTree (treedev t)) := by
  have h := treedevMu_eval (encTree t) xs
  simpa [treedevNat, decTree_encTree] using h

/-- Primitive-recursive iteration `treedevIterMu [N, encTree t] = encTree (treedevN N t)`. -/
def treedevIterMu : MuRec := .primRec (.proj 0) (comp1 treedevMu (.proj 1))

theorem treedevIterMu_spec (N : Nat) (t : TreeTerm) (xs : List Nat) :
    MuEval treedevIterMu (N :: encTree t :: xs) (encTree (treedevN N t)) := by
  induction N with
  | zero =>
    simpa [treedevIterMu, treedevN] using
      MuEval.primRec_zero (step := comp1 treedevMu (.proj 1)) (.proj 0 (encTree t :: xs))
  | succ N ih =>
    have hstep := muEval_comp1 (.proj 1 (N :: encTree (treedevN N t) :: encTree t :: xs))
      (treedevMu_spec (treedevN N t) [])
    have heq : treedev (treedevN N t) = treedevN (N + 1) t := by
      simpa [treedevN] using (TreeTheorem77.treedevN_add N 1 t).symm
    rw [heq] at hstep
    exact .primRec_succ ih hstep

end TreeCodeOps

/-! ## Part 3: Universal Tree Calculus Evaluator `evalTreeMu` & Two-Way Adequacy (`evalTreeMu_iff`) -/

section UniversalEvaluator

/-- Constructive least-witness search for a `Bool` predicate on `Nat` (zero `Classical.choice`). -/
theorem exists_least_bool_clean (P : Nat → Bool) :
    ∀ (N : Nat), (∃ k, k ≤ N ∧ P k = true) →
      ∃ m : Nat, m ≤ N ∧ P m = true ∧ ∀ j, j < m → P j = false := by
  intro N
  induction N with
  | zero =>
    rintro ⟨k, hk, hPk⟩
    have h0 : k = 0 := by omega
    subst h0
    exact ⟨0, Nat.le_refl 0, hPk, fun j hj => False.elim (by omega)⟩
  | succ N ih =>
    rintro ⟨k, hk, hPk⟩
    cases hprev : (List.range (N + 1)).any P with
    | true =>
      obtain ⟨j, hmem, hPj⟩ := List.any_eq_true.mp hprev
      have hjle : j ≤ N := by
        have := List.mem_range.mp hmem
        omega
      obtain ⟨m, hmle, hPm, hmin⟩ := ih ⟨j, hjle, hPj⟩
      exact ⟨m, by omega, hPm, hmin⟩
    | false =>
      have hkN : k = N + 1 := by
        by_cases hlt : k < N + 1
        · have hany : (List.range (N + 1)).any P = true :=
            List.any_eq_true.mpr ⟨k, List.mem_range.mpr hlt, hPk⟩
          rw [hprev] at hany
          exact False.elim (Bool.false_ne_true hany)
        · omega
      subst hkN
      refine ⟨N + 1, Nat.le_refl _, hPk, fun j hj => ?_⟩
      cases hPj : P j with
      | false => rfl
      | true =>
        have hany : (List.range (N + 1)).any P = true :=
          List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, hPj⟩
        rw [hprev] at hany
        exact False.elim (Bool.false_ne_true hany)

/-- Least number of `treedev` steps until `t` reaches a normal form. -/
def stepsToNormMu : MuRec := .mu (comp1 isNormMu treedevIterMu)

/-- Universal `MuRec` evaluator for Tree Calculus (`Δ`): finds the least `k` such that
`treedevN k t` is normal and returns `encTree (treedevN k t)`. -/
def evalTreeMu : MuRec := comp2 treedevIterMu stepsToNormMu (.proj 0)

/-- **`evalTreeMu_iff_exists`**: `evalTreeMu` on `[encTree t]` evaluates to `v` iff `t` reduces
to a normal form `M` with `encTree M = v`. -/
theorem evalTreeMu_iff_exists (t : TreeTerm) (v : Nat) :
    MuEval evalTreeMu [encTree t] v ↔
      ∃ M : TreeTerm, TreeSteps t M ∧ TreeNorm M ∧ encTree M = v := by
  constructor
  · intro hev
    cases hev with
    | comp hgs hiter =>
      cases hgs with
      | cons hm hgs1 =>
        cases hgs1 with
        | cons hp0 hnil =>
          cases hnil
          cases hp0
          cases hm with
          | mu _ hzero =>
            rename_i m _ _
            have hiter_eq : encTree (treedevN m t) = v :=
              muEval_det (treedevIterMu_spec m t []) hiter
            have hnorm0 : (if isNormB (treedevN m t) then 0 else 1) = 0 :=
              muEval_det (muEval_comp1 (treedevIterMu_spec m t []) (isNormMu_spec (treedevN m t) [])) hzero
            have hnormB : isNormB (treedevN m t) = true := by
              cases hb : isNormB (treedevN m t) with
              | true => rfl
              | false => simp [hb] at hnorm0
            exact ⟨treedevN m t, treedevN_steps m t, (isNormB_iff _).mp hnormB, hiter_eq⟩
  · rintro ⟨M, hsteps, hM, hv⟩
    obtain ⟨N, hN⟩ := treeSteps_to_treedevN hsteps hM
    have hPN : isNormB (treedevN N t) = true := hN ▸ (isNormB_iff M).mpr hM
    obtain ⟨m, _, hPm, hmin⟩ :=
      exists_least_bool_clean (fun k => isNormB (treedevN k t)) N ⟨N, Nat.le_refl N, hPN⟩
    have hm_norm : TreeNorm (treedevN m t) := (isNormB_iff _).mp hPm
    have hm_eq : treedevN m t = M :=
      treeConv_normal_eq hm_norm hM
        ((treeConv_of_steps (treedevN_steps m t)).symm.trans (treeConv_of_steps hsteps))
    have hpos : ∀ j, j < m → MuEval (comp1 isNormMu treedevIterMu) [j, encTree t] (0 + 1) := by
      intro j hj
      have h1 := muEval_comp1 (treedevIterMu_spec j t []) (isNormMu_spec (treedevN j t) [])
      rwa [hmin j hj] at h1
    have hzero : MuEval (comp1 isNormMu treedevIterMu) [m, encTree t] 0 := by
      have h1 := muEval_comp1 (treedevIterMu_spec m t []) (isNormMu_spec (treedevN m t) [])
      rwa [hPm] at h1
    have hmu : MuEval stepsToNormMu [encTree t] m := .mu (w := fun _ => 0) hpos hzero
    have hiter : MuEval treedevIterMu [m, encTree t] v := by
      rw [← hv, ← hm_eq]
      exact treedevIterMu_spec m t []
    exact muEval_comp2 hmu (.proj 0 [encTree t]) hiter

/-- **`evalTreeMu_iff`**: for every `t : TreeTerm` and every normal form `M` (`TreeNorm M`),
`MuEval evalTreeMu [encTree t] (encTree M) ↔ TreeConv t M`. -/
theorem evalTreeMu_iff (t M : TreeTerm) (hM : TreeNorm M) :
    MuEval evalTreeMu [encTree t] (encTree M) ↔ TreeConv t M := by
  rw [evalTreeMu_iff_exists]
  constructor
  · rintro ⟨M', hsteps, _, heq⟩
    have hMM' : M' = M := encTree_inj heq
    subst hMM'
    exact treeConv_of_steps hsteps
  · intro hc
    exact ⟨M, treeConv_to_normal hM hc, hM, rfl⟩

end UniversalEvaluator

/-! ## Part 4: Bidirectional Model Equivalence (`decompileTree_iff` & `tree_murec_model_equiv`) -/

section ModelEquivalence

/-- Primitive-recursive encoder of Jay's chains: `encChainMu [n] = encTree (scottT n)`. -/
def encChainMu : MuRec := .primRec .zero (comp1 .succ (comp2 addMu (.proj 1) (.proj 1)))

theorem encChainMu_spec (n : Nat) (xs : List Nat) :
    MuEval encChainMu (n :: xs) (encTree (scottT n)) := by
  induction n with
  | zero =>
    simpa [encChainMu, scottT, encTree] using
      MuEval.primRec_zero (step := comp1 .succ (comp2 addMu (.proj 1) (.proj 1))) (.zero xs)
  | succ n ih =>
    have hstep := muEval_comp1
      (muEval_comp2 (.proj 1 (n :: encTree (scottT n) :: xs))
        (.proj 1 (n :: encTree (scottT n) :: xs))
        (addMu_spec (encTree (scottT n)) (encTree (scottT n)) []))
      (.succ (encTree (scottT n) + encTree (scottT n)) [])
    have heq : encTree (scottT n) + encTree (scottT n) + 1 = encTree (scottT (n + 1)) := by
      simp only [scottT, encTree, Nat.pow_zero, Nat.one_mul]; omega
    rw [heq] at hstep
    exact .primRec_succ ih hstep

/-- Partial `MuRec` decoder of Jay's chains: `MuEval decChainMu [c] v ↔ c = encTree (scottT v)`
(diverges when `c` is not the code of any chain!). -/
def decChainMu : MuRec := .mu (comp2 distMu (comp1 encChainMu (.proj 0)) (.proj 1))

theorem decChainMu_iff (c v : Nat) :
    MuEval decChainMu [c] v ↔ encTree (scottT v) = c := by
  constructor
  · intro h
    cases h with
    | mu _ hz =>
      have h0 : (encTree (scottT v) - c) + (c - encTree (scottT v)) = 0 :=
        muEval_det
          (muEval_comp2 (muEval_comp1 (.proj 0 [v, c]) (encChainMu_spec v []))
            (.proj 1 [v, c]) (distMu_spec (encTree (scottT v)) c []))
          hz
      omega
  · intro heq
    have hstrict : ∀ a b : Nat, a < b → encTree (scottT a) < encTree (scottT b) := by
      intro a b hab
      induction hab with
      | refl =>
        simp only [scottT, encTree, Nat.pow_zero, Nat.one_mul]; omega
      | step _ ih =>
        simp only [scottT, encTree, Nat.pow_zero, Nat.one_mul] at ih ⊢; omega
    have hpos : ∀ j, j < v →
        MuEval (comp2 distMu (comp1 encChainMu (.proj 0)) (.proj 1)) [j, c]
          (((encTree (scottT j) - c) + (c - encTree (scottT j)) - 1) + 1) := by
      intro j hj
      have hlt : encTree (scottT j) < c := heq ▸ hstrict j v hj
      have h1 := muEval_comp2 (muEval_comp1 (.proj 0 [j, c]) (encChainMu_spec j []))
        (.proj 1 [j, c]) (distMu_spec (encTree (scottT j)) c [])
      have hsub : ((encTree (scottT j) - c) + (c - encTree (scottT j)) - 1) + 1 =
          (encTree (scottT j) - c) + (c - encTree (scottT j)) := by omega
      rwa [hsub]
    have hzero : MuEval (comp2 distMu (comp1 encChainMu (.proj 0)) (.proj 1)) [v, c] 0 := by
      have h1 := muEval_comp2 (muEval_comp1 (.proj 0 [v, c]) (encChainMu_spec v []))
        (.proj 1 [v, c]) (distMu_spec (encTree (scottT v)) c [])
      have h0 : (encTree (scottT v) - c) + (c - encTree (scottT v)) = 0 := by omega
      rwa [h0] at h1
    exact .mu (w := fun j => (encTree (scottT j) - c) + (c - encTree (scottT j)) - 1) hpos hzero

/-- Primitive-recursive encoder of `k` inputs starting at index `i` as
`encTree (listT ((xs.drop i).map scottT))`. -/
def encListFromMu : Nat → Nat → MuRec
  | _, 0 => .zero
  | i, len + 1 =>
    comp2 pairMu (comp2 pairMu .zero (comp1 encChainMu (.proj i))) (encListFromMu (i + 1) len)

theorem encListFromMu_spec : ∀ (len i : Nat) (xs : List Nat),
    xs.length = i + len →
    MuEval (encListFromMu i len) xs (encTree (listT ((xs.drop i).map scottT))) := by
  intro len
  induction len with
  | zero =>
    intro i xs hlen
    have hdrop : xs.drop i = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop]
    exact .zero xs
  | succ len ih =>
    intro i xs hlen
    have hlt : i < xs.length := by omega
    have hdrop : xs.drop i = xs.getD i 0 :: xs.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hlt]
      congr 1
      simp [List.getD, List.getElem?_eq_getElem hlt]
    rw [hdrop]
    simp only [List.map_cons, listT, encTree]
    have h1 := muEval_comp1 (.proj i xs) (encChainMu_spec (xs.getD i 0) [])
    have h2 := muEval_comp2 (.zero xs) h1 (pairMu_spec 0 (encTree (scottT (xs.getD i 0))) [])
    have h3 := ih (i + 1) xs (by omega)
    exact muEval_comp2 h2 h3
      (pairMu_spec (2 ^ 0 * (2 * encTree (scottT (xs.getD i 0)) + 1))
        (encTree (listT ((xs.drop (i + 1)).map scottT))) [])

/-- `decompileTree p k : MuRec`: for any Tree Calculus program `p` and arity `k`, computes the
exact partial `k`-ary numeric function realized by `p ▲ listT (xs.map scottT)` on Jay's chains. -/
def decompileTree (p : TreeTerm) (k : Nat) : MuRec :=
  comp1 decChainMu (comp1 evalTreeMu (comp2 pairMu (constMu (encTree p)) (encListFromMu 0 k)))

/-- **`decompileTree_iff`**: exact two-way adequacy of `decompileTree p k` on all `k`-tuples `xs`
(computing every chain output `scottT v` AND reflecting divergence / non-chain outputs!). -/
theorem decompileTree_iff (p : TreeTerm) (k : Nat) (xs : List Nat) (v : Nat)
    (hlen : xs.length = k) :
    MuEval (decompileTree p k) xs v ↔
      TreeConv (p ▲ listT (xs.map scottT)) (scottT v) := by
  have hlist : MuEval (encListFromMu 0 k) xs (encTree (listT (xs.map scottT))) := by
    have h := encListFromMu_spec k 0 xs (by omega)
    simpa using h
  have happ : MuEval (comp2 pairMu (constMu (encTree p)) (encListFromMu 0 k)) xs
      (encTree (p ▲ listT (xs.map scottT))) :=
    muEval_comp2 (constMu_spec (encTree p) xs) hlist
      (pairMu_spec (encTree p) (encTree (listT (xs.map scottT))) [])
  constructor
  · intro hev
    cases hev with
    | comp hgs hdec =>
      cases hgs with
      | cons heval hnil =>
        cases hnil
        cases heval with
        | comp hgs2 hrun =>
          cases hgs2 with
          | cons happ2 hnil2 =>
            cases hnil2
            have heq_app := muEval_det happ happ2
            subst heq_app
            have hchain : encTree (scottT v) = _ := (decChainMu_iff _ v).mp hdec
            rw [← hchain] at hrun
            exact (evalTreeMu_iff (p ▲ listT (xs.map scottT)) (scottT v) (scottT_norm v)).mp hrun
  · intro hc
    have hrun : MuEval evalTreeMu [encTree (p ▲ listT (xs.map scottT))] (encTree (scottT v)) :=
      (evalTreeMu_iff (p ▲ listT (xs.map scottT)) (scottT v) (scottT_norm v)).mpr hc
    have heval : MuEval (comp1 evalTreeMu (comp2 pairMu (constMu (encTree p)) (encListFromMu 0 k)))
        xs (encTree (scottT v)) :=
      muEval_comp1 happ hrun
    have hdec : MuEval decChainMu [encTree (scottT v)] v :=
      (decChainMu_iff (encTree (scottT v)) v).mpr rfl
    exact muEval_comp1 heval hdec

/-- **Bidirectional Model Equivalence (`tree_murec_model_equiv`, Tree-Calculus Analogue of Jay &
Vergara's Theorem 77)**:
1. Every `MuRec` function `f` is realized with two-way adequacy by a **normal Tree Calculus
   program** `p` (`TreeNorm p`).
2. Conversely, for every arity `k` and every normal Tree Calculus program `p` (`TreeNorm p`),
   there exists a `MuRec` function `f` realizing `p` with two-way adequacy on all `k`-tuples. -/
theorem tree_murec_model_equiv :
    (∀ f : MuRec, ∃ p : TreeTerm, TreeNorm p ∧
      ∀ (xs : List Nat) (v : Nat),
        TreeConv (p ▲ listT (xs.map scottT)) (scottT v) ↔ MuEval f xs v) ∧
    (∀ (p : TreeTerm) (k : Nat), TreeNorm p → ∃ f : MuRec,
      ∀ (xs : List Nat) (v : Nat), xs.length = k →
        (MuEval f xs v ↔ TreeConv (p ▲ listT (xs.map scottT)) (scottT v))) :=
  ⟨fun f => ⟨compileMuStrict f, compileMuStrict_norm f, fun xs v => compileMuStrict_iff f xs v⟩,
   fun p k _ => ⟨decompileTree p k, fun xs v hlen => decompileTree_iff p k xs v hlen⟩⟩

/-- Explicit numeric recoding formula (Ingredient 2 of Jay & Vergara's Theorem 77):
`encTree (scottT n) = 2 ^ n - 1` (computed by `encChainMu`, inverted by `decChainMu`). -/
theorem encTree_scottT_eq : ∀ n : Nat, encTree (scottT n) = 2 ^ n - 1
  | 0 => rfl
  | n + 1 => by
    have ih := encTree_scottT_eq n
    have hpos : 1 ≤ 2 ^ n := Nat.pow_pos (by omega)
    simp only [scottT, encTree, Nat.pow_zero, Nat.one_mul, ih, Nat.pow_succ]
    omega

end ModelEquivalence

/-! ## Part 5: Stronger Completeness (`wn_iff_defined`), Normal-Program Wrappers (`prog`, `p125`), & Unary Programs -/

section StrongerCompletenessAndPrograms

/-- General normal-form inversion for `muStrictLoop`: if `treedevN N (muStrictLoop fT ▲ scottT k ▲ xsT)`
reaches ANY normal form `M`, then `M` must be a chain `scottT v`. -/
theorem muLoop_norm_inv {fT : TreeTerm} (hfT : TreeNorm fT) :
    ∀ (B N k : Nat) (xsT M : TreeTerm), TreeNorm xsT → TreeNorm M → N ≤ B →
      treedevN N (muStrictLoop fT ▲ scottT k ▲ xsT) = M →
      ∃ v : Nat, M = scottT v := by
  intro B
  induction B with
  | zero =>
    intro N k xsT M _ hM hle hdev
    have h0 : N = 0 := by omega
    subst h0
    simp only [treedevN] at hdev
    have hnot : ¬ TreeNorm (muStrictLoop fT ▲ scottT k ▲ xsT) := by intro h; cases h
    exact False.elim (hnot (hdev ▸ hM))
  | succ B ih =>
    intro N k xsT M hxs hM hle hdev
    have hunf := treedevN_of_steps (muStrictLoop_unfold fT (scottT k) xsT) hM hdev
    obtain ⟨w, _, N', hlt, b', hb', hM'⟩ :=
      forceChain_treedevN_inv N N (fT ▲ (Δ ▲ scottT k ▲ xsT))
        (muBranch (muStrictLoop fT) (scottT k) xsT) M hM (Nat.le_refl N) hunf
    have hb_eq : b' = muBranch (muStrictLoop fT) (scottT k) xsT :=
      treeSteps_norm_eq (muBranch_norm (muStrictLoop_norm hfT) (scottT_norm k) hxs) hb'
    subst hb_eq
    cases w with
    | zero =>
      have hconv : TreeConv (scottT k) M :=
        (treeConv_of_steps (muBranch_zero (muStrictLoop fT) (scottT k) xsT)).symm.trans
          (hM' ▸ treeConv_of_steps (treedevN_steps N' (muBranch (muStrictLoop fT) (scottT k) xsT ▲ scottT 0)))
      exact ⟨k, (treeConv_normal_eq (scottT_norm k) hM hconv).symm⟩
    | succ w' =>
      have hM'' : treedevN N' (muStrictLoop fT ▲ scottT (k + 1) ▲ xsT) = M :=
        treedevN_of_steps (muBranch_succ (muStrictLoop fT) (scottT k) xsT w') hM hM'
      exact ih N' (k + 1) xsT M hxs hM (by omega) hM''

/-- Every normal form reached by `compileMuStrict f ▲ listT (xs.map scottT)` is a chain `scottT v`. -/
theorem compileMuStrict_norm_is_chain : ∀ (f : MuRec) (xs : List Nat) (M : TreeTerm),
    TreeNorm M →
    TreeConv (compileMuStrict f ▲ listT (xs.map scottT)) M →
    ∃ v : Nat, M = scottT v
  | .zero, xs, M, hM, hc => by
    have h := (treeConv_of_steps (TreeSteps.single (.leaf Δ (listT (xs.map scottT))))).symm.trans hc
    exact ⟨0, (treeConv_normal_eq (scottT_norm 0) hM h).symm⟩
  | .succ, xs, M, hM, hc => by
    cases xs with
    | nil =>
      have hwn : TreeWN (divNorm ▲ Δ) :=
        (treeWN_conv_invariant ((treeConv_of_steps succStrict_nil).symm.trans hc)).mpr ⟨M, .refl M, hM⟩
      exact False.elim (divNorm_app_not_WN Δ hwn)
    | cons n rest =>
      have h := (treeConv_of_steps (succStrict_cons (scottT n) (rest.map scottT))).symm.trans hc
      exact ⟨n + 1, (treeConv_normal_eq (scottT_norm (n + 1)) hM h).symm⟩
  | .proj i, xs, M, hM, hc => by
    have h := (treeConv_of_steps (projStrict_spec i xs)).symm.trans hc
    exact ⟨xs.getD i 0, (treeConv_normal_eq (scottT_norm (xs.getD i 0)) hM h).symm⟩
  | .comp f gs, xs, M, hM, hc => by
    have hc' : TreeConv (compileMuStrictList gs ▲ listT (xs.map scottT) ▲ compileMuStrict f) M :=
      (treeConv_of_steps (cNorm_steps (compileMuStrictList gs) (compileMuStrict f) (listT (xs.map scottT)))).symm.trans hc
    obtain ⟨vs, _, hf⟩ := compileMuStrictList_complete gs xs (compileMuStrict f) M hM hc'
    exact compileMuStrict_norm_is_chain f vs M hM hf
  | .primRec base step, xs, M, hM, hc => by
    cases xs with
    | nil =>
      have hwn : TreeWN (divNorm ▲ Δ) :=
        (treeWN_conv_invariant ((treeConv_of_steps (primRecStrict_nil (compileMuStrict base) (compileMuStrict step))).symm.trans hc)).mpr
          ⟨M, .refl M, hM⟩
      exact False.elim (divNorm_app_not_WN Δ hwn)
    | cons n rest =>
      cases n with
      | zero =>
        have hb : TreeConv (compileMuStrict base ▲ listT (rest.map scottT)) M :=
          (treeConv_of_steps (primRecStrict_zero (compileMuStrict base) (compileMuStrict step) (listT (rest.map scottT)))).symm.trans hc
        exact compileMuStrict_norm_is_chain base rest M hM hb
      | succ n =>
        have hstep : TreeConv
            (forceChain ▲ (primRecStrict (compileMuStrict base) (compileMuStrict step) ▲ (Δ ▲ scottT n ▲ listT (rest.map scottT))) ▲
              (bNorm (compileMuStrict step) (bNorm (Δ ▲ scottT n) (cNorm Δ (listT (rest.map scottT)))))) M :=
          (treeConv_of_steps (primRecStrict_succ (compileMuStrict base) (compileMuStrict step) (listT (rest.map scottT)) n)).symm.trans hc
        obtain ⟨r, _, hs⟩ := forceChain_conv_norm_inv hM hstep
        have hs' : TreeConv (compileMuStrict step ▲ listT ((n :: r :: rest).map scottT)) M :=
          (treeConv_of_steps ((bNorm_steps (compileMuStrict step) _ (scottT r)).trans
            (TreeSteps.appR (compileMuStrict step)
              ((bNorm_steps (Δ ▲ scottT n) (cNorm Δ (listT (rest.map scottT))) (scottT r)).trans
                (TreeSteps.appR (Δ ▲ scottT n) (cNorm_steps Δ (listT (rest.map scottT)) (scottT r))))))).symm.trans hs
        exact compileMuStrict_norm_is_chain step (n :: r :: rest) M hM hs'
  | .mu f, xs, M, hM, hc => by
    have hc' : TreeConv (muStrictLoop (compileMuStrict f) ▲ scottT 0 ▲ listT (xs.map scottT)) M :=
      (treeConv_of_steps (muStrict_steps (compileMuStrict f) (listT (xs.map scottT)))).symm.trans hc
    obtain ⟨N, hN⟩ := treeConv_to_treedevN hc' hM
    exact muLoop_norm_inv (compileMuStrict_norm f) N N 0 (listT (xs.map scottT)) M
      (listT_scottT_norm xs) hM (Nat.le_refl N) hN

/-- **Exact Normal-Form Completeness (`wn_iff_defined`)**:
`compileMuStrict f ▲ listT (xs.map scottT)` has a normal form (`TreeWN`) **if and only if**
`f` has a value on `xs` (`∃ v, MuEval f xs v`). Where `f` is undefined, the compiled program has
no normal form at all. -/
theorem wn_iff_defined (f : MuRec) (xs : List Nat) :
    TreeWN (compileMuStrict f ▲ listT (xs.map scottT)) ↔ ∃ v : Nat, MuEval f xs v := by
  constructor
  · rintro ⟨M, hsteps, hM⟩
    have hc := treeConv_of_steps hsteps
    obtain ⟨v, rfl⟩ := compileMuStrict_norm_is_chain f xs M hM hc
    exact ⟨v, (compileMuStrict_iff f xs v).mp hc⟩
  · rintro ⟨v, hv⟩
    exact ⟨scottT v, compileMuStrict_sound hv, scottT_norm v⟩

/-- Constant-returning normal thunk (`thunk t ▲ z →* t`, always `TreeNorm`, zero axioms). -/
def thunk : TreeTerm → TreeTerm
  | Δ => K_t ▲ Δ
  | .app f a => sNorm (thunk f) (thunk a)

theorem thunk_norm : ∀ t : TreeTerm, TreeNorm (thunk t)
  | Δ => .fork .leaf .leaf
  | .app f a => sNorm_norm (thunk_norm f) (thunk_norm a)

theorem thunk_steps : ∀ (t z : TreeTerm), TreeSteps (thunk t ▲ z) t
  | Δ, z => TreeSteps.single (.leaf Δ z)
  | .app f a, z =>
    (sNorm_steps (thunk f) (thunk a) z).trans (TreeSteps.app (thunk_steps f z) (thunk_steps a z))

/-- Normal-form wrapper `prog t := sNorm (thunk t) I_t` (implementing Jay's bracket `[z](t z)`,
book p. 45): `prog t` is ALWAYS a normal program (`TreeNorm`) and satisfies `prog t ▲ z →* t ▲ z`. -/
def prog (t : TreeTerm) : TreeTerm := sNorm (thunk t) I_t

theorem prog_norm (t : TreeTerm) : TreeNorm (prog t) :=
  sNorm_norm (thunk_norm t) I_t_norm

theorem prog_steps (t z : TreeTerm) : TreeSteps (prog t ▲ z) (t ▲ z) :=
  (sNorm_steps (thunk t) I_t z).trans (TreeSteps.app (thunk_steps t z) (I_t_steps z))

/-- Normal-program quotation-to-number encoder (`TreeNorm`). -/
def astToNatP : TreeTerm := prog astToNatT

/-- Normal-program number-to-quotation decoder (`TreeNorm`). -/
def natToAstP : TreeTerm := prog natToAstT

/-- **`quot_num`**: two normal programs convert bijectively between quotations `astTree t` and
chains `scottT (encTree t)` for all trees `t` and all `n : Nat`. -/
theorem quot_num :
    TreeNorm astToNatP ∧ TreeNorm natToAstP ∧
    (∀ t : TreeTerm, TreeSteps (astToNatP ▲ astTree t) (scottT (encTree t))) ∧
    (∀ n : Nat, TreeSteps (natToAstP ▲ scottT n) (astTree (decTree n))) :=
  ⟨prog_norm astToNatT, prog_norm natToAstT,
   fun t => (prog_steps astToNatT (astTree t)).trans (astToNatT_spec t),
   fun n => (prog_steps natToAstT (scottT n)).trans (natToAstT_spec n)⟩

/-- Normal-program encoder from normal programs `p` to chains `scottT (encTree p)`. -/
def progToNatP : TreeTerm := prog (bNorm astToNatT quoteTree)

/-- Normal-program decoder from chains `scottT (encTree t)` back to `t`. -/
def natToProgP : TreeTerm := prog evalNatT

/-- **`p125`** (mechanizing Jay's p. 125 assertion for normal programs):
`progToNatP` and `natToProgP` are both **normal programs** (`TreeNorm`); `progToNatP` maps every
normal program `p` to `scottT (encTree p)`, and `natToProgP` maps `scottT (encTree p)` back to `p`. -/
theorem p125 :
    TreeNorm progToNatP ∧ TreeNorm natToProgP ∧
    (∀ p : TreeTerm, TreeNorm p → TreeSteps (progToNatP ▲ p) (scottT (encTree p))) ∧
    (∀ p : TreeTerm, TreeNorm p → TreeSteps (natToProgP ▲ scottT (encTree p)) p) ∧
    (∀ p : TreeTerm, TreeNorm p → TreeSteps (natToProgP ▲ (progToNatP ▲ p)) p) :=
  ⟨prog_norm _, prog_norm _,
   fun p hp =>
     (prog_steps (bNorm astToNatT quoteTree) p).trans
       ((bNorm_steps astToNatT quoteTree p).trans
         ((TreeSteps.appR astToNatT (quoteTree_spec hp)).trans (astToNatT_spec p))),
   fun p _ => (prog_steps evalNatT (scottT (encTree p))).trans (evalNatT_spec p),
   fun p hp =>
     (TreeSteps.appR natToProgP
       ((prog_steps (bNorm astToNatT quoteTree) p).trans
         ((bNorm_steps astToNatT quoteTree p).trans
           ((TreeSteps.appR astToNatT (quoteTree_spec hp)).trans (astToNatT_spec p))))).trans
       ((prog_steps evalNatT (scottT (encTree p))).trans (evalNatT_spec p))⟩

/-- `encTree` is a bijection on *all* trees, not on normal programs alone: `4 = encTree (Δ ▲ Δ ▲ Δ ▲ Δ)`
and `Δ ▲ Δ ▲ Δ ▲ Δ` is not a normal program. -/
theorem encTree_four_not_program :
    encTree (Δ ▲ Δ ▲ Δ ▲ Δ) = 4 ∧ ¬ TreeNorm (Δ ▲ Δ ▲ Δ ▲ Δ) :=
  ⟨rfl, fun h => by cases h⟩

/-- Unary normal-program compiler: wraps `compileMuStrict f` to take a single chain `scottT n`
directly instead of a 1-element list. -/
def compileUnary (f : MuRec) : TreeTerm := bNorm (compileMuStrict f) (cNorm Δ Δ)

theorem compileUnary_norm (f : MuRec) : TreeNorm (compileUnary f) :=
  bNorm_norm (compileMuStrict_norm f) (cNorm_norm .leaf .leaf)

theorem compileUnary_steps (f : MuRec) (x : TreeTerm) :
    TreeSteps (compileUnary f ▲ x) (compileMuStrict f ▲ (Δ ▲ x ▲ Δ)) :=
  (bNorm_steps (compileMuStrict f) (cNorm Δ Δ) x).trans
    (TreeSteps.appR (compileMuStrict f) (cNorm_steps Δ Δ x))

/-- **`unary_murec_tree`**: for every `f : MuRec`, `compileUnary f` is a normal program taking
`scottT n` directly to `scottT v` iff `MuEval f [n] v`, and having a normal form iff `∃ v, MuEval f [n] v`. -/
theorem unary_murec_tree (f : MuRec) :
    TreeNorm (compileUnary f) ∧
    (∀ n v : Nat, TreeSteps (compileUnary f ▲ scottT n) (scottT v) ↔ MuEval f [n] v) ∧
    (∀ n : Nat, TreeWN (compileUnary f ▲ scottT n) ↔ ∃ v : Nat, MuEval f [n] v) := by
  refine ⟨compileUnary_norm f, fun n v => ?_, fun n => ?_⟩
  · constructor
    · intro hs
      have hc : TreeConv (compileMuStrict f ▲ listT ([n].map scottT)) (scottT v) :=
        (treeConv_of_steps (compileUnary_steps f (scottT n))).symm.trans (treeConv_of_steps hs)
      exact (compileMuStrict_iff f [n] v).mp hc
    · intro hv
      exact (compileUnary_steps f (scottT n)).trans (compileMuStrict_sound hv)
  · rw [treeWN_conv_invariant (treeConv_of_steps (compileUnary_steps f (scottT n)))]
    exact wn_iff_defined f [n]

end StrongerCompletenessAndPrograms

end TreeReductionMuRec
