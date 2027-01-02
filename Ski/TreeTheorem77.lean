import Ski.TreeRepresentability

/-!
# Bijective Tree Numbering (`encTree ↔ decTree`, `astToNatT ↔ natToAstT`) & Strict Normal-Program μ-Recursive Adequacy (`compileMuStrict_iff`) in Tree Calculus (`Δ`)

Building on Barry Jay's Tree Calculus (`Ski/TreeCalc.lean`, `Ski/TreeIntensional.lean`,
`Ski/TreeDynamics.lean`, `Ski/IntensionalCodeDiagonal.lean`, and `Ski/TreeRepresentability.lean`;
see B. Jay, *Reflective Programs in Tree Calculus* (2020–2021), pp. 27, 37, 45–48, 66–67, 86,
124–125, Appendix A with Vergara pp. 141–148, and Coq
`https://github.com/barry-jay-personal/tree-calculus`, `Extensional_Programs.v` l. 309–774),
Kleene (1936), and Barendregt (1984), this module formalizes the forward-direction components
(numbers → trees, bijective tree numbering, and strict normal-program compilation) — all strictly
constructive (`{propext, Quot.sound}` / `∅` only, zero `Classical.choice`, zero `Classical.em`,
zero `native_decide`). The converse direction (tree reduction as a `MuRec` function), `wn_iff_defined`,
and normal-program wrappers `prog`/`p125` are formalized in `Ski/TreeReductionMuRec.lean`; note
that Jay and Vergara state Theorem 77 in prose for the SF-calculus only (p. 148) and do not state
a tree-calculus version there.

## Part 1 — Determinism of `MuEval` & Explicit Bijection `encTree ↔ decTree`
- **`muEval_det`** & **`muEvalList_det`**: determinism of the inductive big-step evaluation
  relations `MuEval` and `MuEvalList` (`MuEval f xs v₁ → MuEval f xs v₂ → v₁ = v₂`).
- **`decTree : Nat → TreeTerm`**: explicit inverse to `TreeRepresentability.encTree`, defined via
  fuel-bounded 2-adic valuation / odd-part extraction `splitPow2`, with **`encTree_decTree`**
  (`∀ n, encTree (decTree n) = n`) and **`decTree_encTree`** (`∀ t, decTree (encTree t) = t`).
  Note: `encTree` is a bijection from **all** trees to `Nat`, not from normal programs alone
  (for example, `encTree (Δ ▲ Δ ▲ Δ ▲ Δ) = 4`, which is not a normal program).

## Part 2 — Internal Tree Decoder `natToAstT` & Round-Trip Bijection Inside `{Δ}`
Using Jay's **chains** `scottT n = Δ^n Δ` (book p. 27, Ex. 6 p. 37; identifier `scottT` from
`TreeRepresentability`):
- **`halveT`** (`halveT ▲ scottT n →* Δ ▲ scottT (n / 2) ▲ scottT (n % 2)`),
- **`splitPow2T`** (`n ≥ 1 → splitPow2T ▲ scottT n →* Δ ▲ scottT (splitPow2 n).1 ▲ scottT (splitPow2 n).2`),
- **`natToAstT`** & **`natToAstT_spec`**:
  `∀ n : Nat, TreeSteps (natToAstT ▲ scottT n) (astTree (decTree n))`.
- **Internal round-trip theorems on quotations** (note: `natToAstT`, `astToNatT`, `evalNatT` use
  `Theta_t` and are not themselves normal programs; see `Ski/TreeReductionMuRec.lean` for their
  normal-program versions via Jay's bracket `[z](t z)` and the p. 125 theorem for programs):
  - **`natToAstT_astToNatT`**: `∀ t, TreeSteps (natToAstT ▲ (astToNatT ▲ astTree t)) (astTree t)`
  - **`astToNatT_natToAstT`**: `∀ n, TreeSteps (astToNatT ▲ (natToAstT ▲ scottT n)) (scottT n)`
  - **`evalNatT_spec`**: `∀ t, TreeSteps (evalNatT ▲ scottT (encTree t)) t` and
    **`evalNatT_dec`**: `∀ n, TreeSteps (evalNatT ▲ scottT n) (decTree n)`.

## Part 3 — Strict Normal-Program Compiler `compileMuStrict` & Two-Way Adequacy (`compileMuStrict_iff`)
- Normal-form combinator toolkit (`bNorm`, `sNorm`, `cNorm`, `wait2` [Jay's `wait`, p. 45],
  `Y2_norm` [satisfying the law of Jay's `Z`, pp. 46–47], `divNorm`, `forceChain`) keeping every
  compiled `MuRec` function in **normal form** (`TreeNorm`).
- **`compileMuStrict : MuRec → TreeTerm`** & **`compileMuStrict_norm`**:
  `∀ f : MuRec, TreeNorm (compileMuStrict f)` — every compiled μ-recursive function is a normal
  program (Jay's Coq `Extensional_Programs.v` has `rf_to_tree_preserves_eval`, `minrec_red`,
  `mu_succ_program`, without a general normal-program theorem or strictness/converse; strictness
  via `forceChain` and `forceChain_conv_norm_inv` is new here as far as we found in Jay's sources).
- **`compileMuStrict_iff`** (two-way adequacy on chain outputs; upgraded to full `TreeWN`
  characterization `wn_iff_defined` in `Ski/TreeReductionMuRec.lean`):
  `∀ (f : MuRec) (xs : List Nat) (v : Nat), TreeConv (compileMuStrict f ▲ listT (xs.map scottT)) (scottT v) ↔ MuEval f xs v`.
-/

set_option autoImplicit false

namespace TreeTheorem77

open TreeCalc TreeIntensional TreeDynamics TreeComputability IntensionalCodeDiagonal
open TreeRepresentability

/-! ## Part 1: Determinism of `MuEval` & Explicit Bijection `encTree ↔ decTree` -/

section DeterminismAndBijection

mutual
  /-- Determinism of `MuEval`: every `MuRec` function has at most one value on `xs`. -/
  theorem muEval_det {f : MuRec} {xs : List Nat} {v₁ v₂ : Nat} :
      MuEval f xs v₁ → MuEval f xs v₂ → v₁ = v₂
    | .zero _, .zero _ => rfl
    | .succ _ _, .succ _ _ => rfl
    | .proj _ _, .proj _ _ => rfl
    | .comp hgs₁ hf₁, .comp hgs₂ hf₂ => by
      have hvs := muEvalList_det hgs₁ hgs₂
      subst hvs
      exact muEval_det hf₁ hf₂
    | .primRec_zero hb₁, .primRec_zero hb₂ =>
      muEval_det hb₁ hb₂
    | .primRec_succ hr₁ hs₁, .primRec_succ hr₂ hs₂ => by
      have hr := muEval_det hr₁ hr₂
      subst hr
      exact muEval_det hs₁ hs₂
    | .mu (m := m₁) hpos₁ hz₁, .mu (m := m₂) hpos₂ hz₂ => by
      if hlt : m₁ < m₂ then
        have h := muEval_det hz₁ (hpos₂ m₁ hlt)
        exact False.elim (by omega)
      else if hgt : m₂ < m₁ then
        have h := muEval_det (hpos₁ m₂ hgt) hz₂
        exact False.elim (by omega)
      else
        omega

  /-- Determinism of `MuEvalList`. -/
  theorem muEvalList_det {gs : List MuRec} {xs vs₁ vs₂ : List Nat} :
      MuEvalList gs xs vs₁ → MuEvalList gs xs vs₂ → vs₁ = vs₂
    | .nil _, .nil _ => rfl
    | .cons hg₁ hgs₁, .cons hg₂ hgs₂ => by
      rw [muEval_det hg₁ hg₂, muEvalList_det hgs₁ hgs₂]
end

/-- Fuel-bounded 2-adic decomposition: extracts `(a, b)` such that `n = 2 ^ a * (2 * b + 1)`
for `n ≥ 1`. -/
def splitPow2Aux : Nat → Nat → Nat → Nat × Nat
  | 0, a, m => (a, m / 2)
  | fuel + 1, a, m =>
    if m % 2 = 0 then
      splitPow2Aux fuel (a + 1) (m / 2)
    else
      (a, m / 2)

/-- Extract `(a, b)` with `2 ^ a * (2 * b + 1) = n` for any `n ≥ 1`. -/
def splitPow2 (n : Nat) : Nat × Nat := splitPow2Aux n 0 n

theorem splitPow2Aux_spec : ∀ (fuel a m : Nat), 0 < m → m ≤ fuel →
    2 ^ (splitPow2Aux fuel a m).1 * (2 * (splitPow2Aux fuel a m).2 + 1) = 2 ^ a * m := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hm hle; exact False.elim (by omega)
  | succ fuel ih =>
    intro a m hm hle
    unfold splitPow2Aux
    by_cases hev : m % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hm2 : 0 < m / 2 := by omega
      have hle2 : m / 2 ≤ fuel := by omega
      have hrec := ih (a + 1) (m / 2) hm2 hle2
      rw [hrec, Nat.pow_succ, Nat.mul_assoc]
      have h2m : 2 * (m / 2) = m := by omega
      rw [h2m]
    · simp only [hev, ↓reduceIte]
      have h2m : 2 * (m / 2) + 1 = m := by omega
      rw [h2m]

theorem splitPow2_spec {n : Nat} (hn : 0 < n) :
    2 ^ (splitPow2 n).1 * (2 * (splitPow2 n).2 + 1) = n := by
  have h := splitPow2Aux_spec n 0 n hn (Nat.le_refl n)
  simpa [splitPow2, Nat.pow_zero, Nat.one_mul] using h

theorem splitPow2_even {q : Nat} (hq : 0 < q) :
    splitPow2 (2 * q) = ((splitPow2 q).1 + 1, (splitPow2 q).2) := by
  have h1 := splitPow2_spec (n := 2 * q) (by omega)
  have h2 := splitPow2_spec hq
  have heq : 2 ^ (splitPow2 (2 * q)).1 * (2 * (splitPow2 (2 * q)).2 + 1) =
      2 ^ ((splitPow2 q).1 + 1) * (2 * (splitPow2 q).2 + 1) := by
    rw [h1, Nat.pow_succ, Nat.mul_right_comm, h2]; omega
  obtain ⟨ha, hb⟩ := pairPow2_inj heq
  exact Prod.ext ha hb

theorem splitPow2_odd (q : Nat) :
    splitPow2 (2 * q + 1) = (0, q) := by
  have h1 := splitPow2_spec (n := 2 * q + 1) (by omega)
  have heq : 2 ^ (splitPow2 (2 * q + 1)).1 * (2 * (splitPow2 (2 * q + 1)).2 + 1) =
      2 ^ 0 * (2 * q + 1) := by
    simpa [Nat.pow_zero, Nat.one_mul] using h1
  obtain ⟨ha, hb⟩ := pairPow2_inj heq
  exact Prod.ext ha hb

theorem lt_two_pow (a : Nat) : a < 2 ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.pow_succ]
    omega

theorem splitPow2_lt {n : Nat} (hn : 0 < n) :
    (splitPow2 n).1 < n ∧ (splitPow2 n).2 < n := by
  have h := splitPow2_spec hn
  have h1 : (splitPow2 n).1 < 2 ^ (splitPow2 n).1 := lt_two_pow _
  have h2 : 2 ^ (splitPow2 n).1 ≤ 2 ^ (splitPow2 n).1 * (2 * (splitPow2 n).2 + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h3 : 0 < 2 ^ (splitPow2 n).1 := Nat.pow_pos (by omega)
  have h4 : 2 * (splitPow2 n).2 + 1 ≤ 2 ^ (splitPow2 n).1 * (2 * (splitPow2 n).2 + 1) :=
    Nat.le_mul_of_pos_left _ h3
  exact ⟨by omega, by omega⟩

/-- Fuel-bounded explicit inverse to `encTree` (pure structural recursion, zero well-founded
recursion). -/
def decTreeFuel : Nat → Nat → TreeTerm
  | 0, _ => Δ
  | _ + 1, 0 => Δ
  | k + 1, n + 1 =>
    let p := splitPow2 (n + 1)
    decTreeFuel k p.1 ▲ decTreeFuel k p.2

/-- Explicit inverse `decTree : Nat → TreeTerm` to `TreeRepresentability.encTree`. -/
def decTree (n : Nat) : TreeTerm := decTreeFuel n n

theorem decTreeFuel_ge : ∀ (k₁ k₂ n : Nat), n ≤ k₁ → n ≤ k₂ →
    decTreeFuel k₁ n = decTreeFuel k₂ n := by
  intro k₁
  induction k₁ with
  | zero =>
    intro k₂ n h1 h2
    have hn : n = 0 := by omega
    subst hn
    cases k₂ <;> rfl
  | succ k₁ ih =>
    intro k₂ n h1 h2
    cases n with
    | zero =>
      cases k₂ <;> rfl
    | succ n =>
      cases k₂ with
      | zero => exact False.elim (by omega)
      | succ k₂ =>
        simp only [decTreeFuel]
        have ⟨ha, hb⟩ := splitPow2_lt (n := n + 1) (by omega)
        rw [ih k₂ _ (by omega) (by omega), ih k₂ _ (by omega) (by omega)]

theorem decTree_zero : decTree 0 = Δ := rfl

theorem decTree_succ (n : Nat) :
    decTree (n + 1) = decTree (splitPow2 (n + 1)).1 ▲ decTree (splitPow2 (n + 1)).2 := by
  unfold decTree
  simp only [decTreeFuel]
  have ⟨ha, hb⟩ := splitPow2_lt (n := n + 1) (by omega)
  rw [decTreeFuel_ge n (splitPow2 (n + 1)).1 (splitPow2 (n + 1)).1 (by omega) (Nat.le_refl _),
      decTreeFuel_ge n (splitPow2 (n + 1)).2 (splitPow2 (n + 1)).2 (by omega) (Nat.le_refl _)]

theorem encTree_decTreeFuel : ∀ (k n : Nat), n ≤ k → encTree (decTreeFuel k n) = n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have h0 : n = 0 := by omega
    subst h0; rfl
  | succ k ih =>
    intro n hn
    cases n with
    | zero => rfl
    | succ n =>
      simp only [decTreeFuel, encTree]
      have ⟨ha, hb⟩ := splitPow2_lt (n := n + 1) (by omega)
      rw [ih _ (by omega), ih _ (by omega)]
      exact splitPow2_spec (by omega)

/-- **`encTree_decTree`**: `encTree` is surjective with explicit right inverse `decTree`. -/
theorem encTree_decTree (n : Nat) : encTree (decTree n) = n :=
  encTree_decTreeFuel n n (Nat.le_refl n)

/-- **`decTree_encTree`**: `decTree` is also the left inverse to `encTree` (bijection `TreeTerm ≃ Nat`). -/
theorem decTree_encTree (t : TreeTerm) : decTree (encTree t) = t :=
  encTree_inj (encTree_decTree (encTree t))

end DeterminismAndBijection

/-! ## Part 2: Internal Tree Decoder `natToAstT` & Round-Trip Bijection Inside `{Δ}` -/

section InternalDecoder

/-- `incFst ▲ (Δ ▲ a ▲ b) →* Δ ▲ (Δ ▲ a) ▲ b` (increment the first component of a fork pair). -/
def incFst : TreeTerm := forkCaseT (B_t ▲ Δ ▲ Δ)

theorem incFst_steps (a b : TreeTerm) :
    TreeSteps (incFst ▲ (Δ ▲ a ▲ b)) (Δ ▲ (Δ ▲ a) ▲ b) :=
  (forkCaseT_fork (B_t ▲ Δ ▲ Δ) a b).trans (TreeSteps.appL b (B_t_steps Δ Δ a))

/-- `halveStep ▲ r ▲ n` dispatches on `0`, `1`, `n + 2`:
- `0 ↦ Δ ▲ Δ ▲ Δ` (`(0, 0)`),
- `1 ↦ Δ ▲ Δ ▲ (Δ ▲ Δ)` (`(0, 1)`),
- `n + 2 ↦ incFst ▲ (r ▲ n)`. -/
def halveStep : TreeTerm :=
  B_t ▲ (mkNatCase ▲ (Δ ▲ Δ ▲ Δ)) ▲
    (B_t ▲ (mkNatCase ▲ (Δ ▲ Δ ▲ (Δ ▲ Δ))) ▲ (B_t ▲ incFst))

/-- Division by 2 with remainder on Jay's chains:
`halveT ▲ scottT n →* Δ ▲ scottT (n / 2) ▲ scottT (n % 2)`. -/
def halveT : TreeTerm := Theta_t ▲ halveStep

theorem halveT_unfold (n : TreeTerm) :
    TreeSteps (halveT ▲ n)
      (triageTree ▲ n ▲ (Δ ▲ Δ ▲ Δ) ▲ (mkNatCase ▲ (Δ ▲ Δ ▲ (Δ ▲ Δ)) ▲ (B_t ▲ incFst ▲ halveT)) ▲ Δ) :=
  (TreeSteps.appL n (Theta_t_steps halveStep)).trans
    ((TreeSteps.appL n
      ((B_t_steps (mkNatCase ▲ (Δ ▲ Δ ▲ Δ)) _ halveT).trans
        (TreeSteps.appR (mkNatCase ▲ (Δ ▲ Δ ▲ Δ))
          (B_t_steps (mkNatCase ▲ (Δ ▲ Δ ▲ (Δ ▲ Δ))) (B_t ▲ incFst) halveT)))).trans
      (mkNatCase_steps (Δ ▲ Δ ▲ Δ) (mkNatCase ▲ (Δ ▲ Δ ▲ (Δ ▲ Δ)) ▲ (B_t ▲ incFst ▲ halveT)) n))

theorem halveT_spec : ∀ (n : Nat),
    TreeSteps (halveT ▲ scottT n) (Δ ▲ scottT (n / 2) ▲ scottT (n % 2)) := by
  intro n
  have hstrong : ∀ k m, m ≤ k → TreeSteps (halveT ▲ scottT m) (Δ ▲ scottT (m / 2) ▲ scottT (m % 2)) := by
    intro k
    induction k with
    | zero =>
      intro m hm
      have h0 : m = 0 := by omega
      subst h0
      exact (halveT_unfold (scottT 0)).trans (triageTree_leaf _ _ _)
    | succ k ih =>
      intro m hm
      match m with
      | 0 =>
        exact (halveT_unfold (scottT 0)).trans (triageTree_leaf _ _ _)
      | 1 =>
        exact (halveT_unfold (scottT 1)).trans
          ((triageTree_stem (scottT 0) _ _ _).trans
            ((mkNatCase_steps (Δ ▲ Δ ▲ (Δ ▲ Δ)) (B_t ▲ incFst ▲ halveT) (scottT 0)).trans
              (triageTree_leaf _ _ _)))
      | m + 2 =>
        have hrec := ih m (by omega)
        have hq : (m + 2) / 2 = m / 2 + 1 := by omega
        have hr : (m + 2) % 2 = m % 2 := by omega
        rw [hq, hr]
        exact (halveT_unfold (scottT (m + 2))).trans
          ((triageTree_stem (scottT (m + 1)) _ _ _).trans
            ((mkNatCase_steps (Δ ▲ Δ ▲ (Δ ▲ Δ)) (B_t ▲ incFst ▲ halveT) (scottT (m + 1))).trans
              ((triageTree_stem (scottT m) _ _ _).trans
                ((B_t_steps incFst halveT (scottT m)).trans
                  ((TreeSteps.appR incFst hrec).trans (incFst_steps (scottT (m / 2)) (scottT (m % 2))))))))
  exact hstrong n n (Nat.le_refl n)

/-- Branch handler for `splitPow2T`: given `r`, `q`, `rem`:
- if `rem = 0` (`even`): `incFst ▲ (r ▲ q)`
- if `rem = _ + 1` (`odd`): `Δ ▲ Δ ▲ q` (`(0, q)`). -/
def splitPow2Branch (r : TreeTerm) : TreeTerm :=
  S_t ▲ (B_t ▲ mkNatCase ▲ (B_t ▲ incFst ▲ r)) ▲ (B_t ▲ K_t ▲ (Δ ▲ Δ))

theorem splitPow2Branch_steps (r q rem : TreeTerm) :
    TreeSteps (splitPow2Branch r ▲ q ▲ rem)
      (triageTree ▲ rem ▲ (incFst ▲ (r ▲ q)) ▲ (K_t ▲ (Δ ▲ Δ ▲ q)) ▲ Δ) :=
  (TreeSteps.appL rem
    ((S_t_steps (B_t ▲ mkNatCase ▲ (B_t ▲ incFst ▲ r)) (B_t ▲ K_t ▲ (Δ ▲ Δ)) q).trans
      (TreeSteps.app
        ((B_t_steps mkNatCase (B_t ▲ incFst ▲ r) q).trans
          (TreeSteps.appR mkNatCase (B_t_steps incFst r q)))
        (B_t_steps K_t (Δ ▲ Δ) q)))).trans
    (mkNatCase_steps (incFst ▲ (r ▲ q)) (K_t ▲ (Δ ▲ Δ ▲ q)) rem)

def splitPow2Step : TreeTerm :=
  B_t ▲ (C_t ▲ B_t ▲ halveT) ▲
    (B_t ▲ (triage3 ▲ Δ ▲ Δ) ▲
      (B_t ▲ (C_t ▲ S_t ▲ (B_t ▲ K_t ▲ (Δ ▲ Δ))) ▲ (B_t ▲ (B_t ▲ mkNatCase) ▲ (B_t ▲ incFst))))

theorem splitPow2Step_steps (r n : TreeTerm) :
    TreeSteps (splitPow2Step ▲ r ▲ n) (forkCaseT (splitPow2Branch r) ▲ (halveT ▲ n)) := by
  have h1 : TreeSteps (splitPow2Step ▲ r) (B_t ▲ forkCaseT (splitPow2Branch r) ▲ halveT) :=
    (B_t_steps (C_t ▲ B_t ▲ halveT) _ r).trans
      ((TreeSteps.appR (C_t ▲ B_t ▲ halveT)
        ((B_t_steps (triage3 ▲ Δ ▲ Δ) _ r).trans
          (TreeSteps.appR (triage3 ▲ Δ ▲ Δ)
            ((B_t_steps (C_t ▲ S_t ▲ (B_t ▲ K_t ▲ (Δ ▲ Δ))) _ r).trans
              ((TreeSteps.appR (C_t ▲ S_t ▲ (B_t ▲ K_t ▲ (Δ ▲ Δ)))
                (B_t_steps (B_t ▲ mkNatCase) (B_t ▲ incFst) r)).trans
                (C_t_steps S_t (B_t ▲ K_t ▲ (Δ ▲ Δ)) _)))))).trans
        (C_t_steps B_t halveT _))
  exact (TreeSteps.appL n h1).trans (B_t_steps (forkCaseT (splitPow2Branch r)) halveT n)

/-- Internal 2-adic decomposition `splitPow2T := Theta_t ▲ splitPow2Step`. -/
def splitPow2T : TreeTerm := Theta_t ▲ splitPow2Step

theorem splitPow2T_spec : ∀ {n : Nat}, 0 < n →
    TreeSteps (splitPow2T ▲ scottT n)
      (Δ ▲ scottT (splitPow2 n).1 ▲ scottT (splitPow2 n).2) := by
  have hstrong : ∀ k n, 0 < n → n ≤ k →
      TreeSteps (splitPow2T ▲ scottT n)
        (Δ ▲ scottT (splitPow2 n).1 ▲ scottT (splitPow2 n).2) := by
    intro k
    induction k with
    | zero => intro _ hn hle; exact False.elim (by omega)
    | succ k ih =>
      intro n hn hle
      have hunf : TreeSteps (splitPow2T ▲ scottT n)
          (triageTree ▲ scottT (n % 2) ▲ (incFst ▲ (splitPow2T ▲ scottT (n / 2))) ▲
            (K_t ▲ (Δ ▲ Δ ▲ scottT (n / 2))) ▲ Δ) :=
        (TreeSteps.appL (scottT n) (Theta_t_steps splitPow2Step)).trans
          ((splitPow2Step_steps splitPow2T (scottT n)).trans
            ((TreeSteps.appR (forkCaseT (splitPow2Branch splitPow2T)) (halveT_spec n)).trans
              ((forkCaseT_fork (splitPow2Branch splitPow2T) (scottT (n / 2)) (scottT (n % 2))).trans
                (splitPow2Branch_steps splitPow2T (scottT (n / 2)) (scottT (n % 2))))))
      by_cases hev : n % 2 = 0
      · have hq : 0 < n / 2 := by omega
        have hqle : n / 2 ≤ k := by omega
        have h2q : n = 2 * (n / 2) := by omega
        have hrec := ih (n / 2) hq hqle
        have hsp : splitPow2 n = ((splitPow2 (n / 2)).1 + 1, (splitPow2 (n / 2)).2) := by
          have h := splitPow2_even hq
          rwa [← h2q] at h
        rw [hev] at hunf
        rw [hsp]
        exact hunf.trans
          ((triageTree_leaf _ _ _).trans
            ((TreeSteps.appR incFst hrec).trans
              (incFst_steps (scottT (splitPow2 (n / 2)).1) (scottT (splitPow2 (n / 2)).2))))
      · have hmod : n % 2 = 1 := by omega
        have h2q : n = 2 * (n / 2) + 1 := by omega
        have hsp : splitPow2 n = (0, n / 2) := by
          have h := splitPow2_odd (n / 2)
          rwa [← h2q] at h
        rw [hmod] at hunf
        rw [hsp]
        exact hunf.trans
          ((triageTree_stem (scottT 0) _ _ _).trans
            (K_t_steps (Δ ▲ Δ ▲ scottT (n / 2)) (scottT 0)))
  intro n hn
  exact hstrong n n hn (Nat.le_refl n)

/-- App-branch combiner for `natToAstT`: `natToAstPair ▲ r ▲ a ▲ b →* Δ ▲ (r ▲ a) ▲ (r ▲ b)`. -/
def natToAstPair : TreeTerm :=
  S_t ▲ (B_t ▲ B_t ▲ (C_t ▲ (B_t ▲ B_t ▲ Δ))) ▲ I_t

theorem natToAstPair_steps (r a b : TreeTerm) :
    TreeSteps (natToAstPair ▲ r ▲ a ▲ b) (Δ ▲ (r ▲ a) ▲ (r ▲ b)) := by
  have h1 : TreeSteps (natToAstPair ▲ r)
      (B_t ▲ (C_t ▲ (B_t ▲ B_t ▲ Δ) ▲ r) ▲ r) :=
    (S_t_steps (B_t ▲ B_t ▲ (C_t ▲ (B_t ▲ B_t ▲ Δ))) I_t r).trans
      (TreeSteps.app (B_t_steps B_t (C_t ▲ (B_t ▲ B_t ▲ Δ)) r) (I_t_steps r))
  have h2 : TreeSteps (B_t ▲ (C_t ▲ (B_t ▲ B_t ▲ Δ) ▲ r) ▲ r ▲ a ▲ b) (Δ ▲ (r ▲ a) ▲ (r ▲ b)) :=
    (TreeSteps.appL b (B_t_steps (C_t ▲ (B_t ▲ B_t ▲ Δ) ▲ r) r a)).trans
      ((TreeSteps.appL b (C_t_steps (B_t ▲ B_t ▲ Δ) r (r ▲ a))).trans
        ((TreeSteps.appL b (TreeSteps.appL r (B_t_steps B_t Δ (r ▲ a)))).trans
          (B_t_steps (Δ ▲ (r ▲ a)) r b)))
  exact (TreeSteps.appL b (TreeSteps.appL a h1)).trans h2

/-- Recursion step for `natToAstT`:
- `n = 0`: `astTree Δ = Δ ▲ Δ`
- `n = m + 1`: `forkCaseT (natToAstPair ▲ r) ▲ (splitPow2T ▲ (Δ ▲ m))`. -/
def natToAstStep : TreeTerm :=
  B_t ▲ (mkNatCase ▲ (Δ ▲ Δ)) ▲
    (B_t ▲ (C_t ▲ B_t ▲ (B_t ▲ splitPow2T ▲ Δ)) ▲ (B_t ▲ (triage3 ▲ Δ ▲ Δ) ▲ natToAstPair))

/-- Internal Gödel-number-to-AST decoder `natToAstT := Theta_t ▲ natToAstStep`. -/
def natToAstT : TreeTerm := Theta_t ▲ natToAstStep

theorem natToAstT_unfold (n : TreeTerm) :
    TreeSteps (natToAstT ▲ n)
      (triageTree ▲ n ▲ (Δ ▲ Δ) ▲
        (B_t ▲ forkCaseT (natToAstPair ▲ natToAstT) ▲ (B_t ▲ splitPow2T ▲ Δ)) ▲ Δ) := by
  have hstep : TreeSteps (natToAstStep ▲ natToAstT)
      (mkNatCase ▲ (Δ ▲ Δ) ▲ (B_t ▲ forkCaseT (natToAstPair ▲ natToAstT) ▲ (B_t ▲ splitPow2T ▲ Δ))) :=
    (B_t_steps (mkNatCase ▲ (Δ ▲ Δ)) _ natToAstT).trans
      (TreeSteps.appR (mkNatCase ▲ (Δ ▲ Δ))
        ((B_t_steps (C_t ▲ B_t ▲ (B_t ▲ splitPow2T ▲ Δ)) _ natToAstT).trans
          ((TreeSteps.appR (C_t ▲ B_t ▲ (B_t ▲ splitPow2T ▲ Δ))
            (B_t_steps (triage3 ▲ Δ ▲ Δ) natToAstPair natToAstT)).trans
            (C_t_steps B_t (B_t ▲ splitPow2T ▲ Δ) _))))
  exact (TreeSteps.appL n (Theta_t_steps natToAstStep)).trans
    ((TreeSteps.appL n hstep).trans (mkNatCase_steps (Δ ▲ Δ) _ n))

/-- **`natToAstT_spec`**: `natToAstT` decodes every chain numeral `scottT n` into the AST
quotation `astTree (decTree n)` (`{propext, Quot.sound}` only). -/
theorem natToAstT_spec (n : Nat) :
    TreeSteps (natToAstT ▲ scottT n) (astTree (decTree n)) := by
  have hstrong : ∀ k m, m ≤ k → TreeSteps (natToAstT ▲ scottT m) (astTree (decTree m)) := by
    intro k
    induction k with
    | zero =>
      intro m hm
      have h0 : m = 0 := by omega
      subst h0
      exact (natToAstT_unfold (scottT 0)).trans (triageTree_leaf _ _ _)
    | succ k ih =>
      intro m hm
      cases m with
      | zero =>
        exact (natToAstT_unfold (scottT 0)).trans (triageTree_leaf _ _ _)
      | succ m =>
        have ⟨ha, hb⟩ := splitPow2_lt (n := m + 1) (by omega)
        have hrecA := ih (splitPow2 (m + 1)).1 (by omega)
        have hrecB := ih (splitPow2 (m + 1)).2 (by omega)
        rw [decTree_succ m]
        exact (natToAstT_unfold (scottT (m + 1))).trans
          ((triageTree_stem (scottT m) _ _ _).trans
            ((B_t_steps (forkCaseT (natToAstPair ▲ natToAstT)) (B_t ▲ splitPow2T ▲ Δ) (scottT m)).trans
              ((TreeSteps.appR (forkCaseT (natToAstPair ▲ natToAstT))
                ((B_t_steps splitPow2T Δ (scottT m)).trans (splitPow2T_spec (n := m + 1) (by omega)))).trans
                ((forkCaseT_fork (natToAstPair ▲ natToAstT) _ _).trans
                  ((natToAstPair_steps natToAstT _ _).trans
                    (TreeSteps.app (TreeSteps.appR Δ hrecA) hrecB))))))
  exact hstrong n n (Nat.le_refl n)

/-- **Internal Round-Trip 1 (`natToAstT_astToNatT`)**: decoding the encoded quotation recovers
`astTree t` for EVERY closed `TreeTerm` `t`. -/
theorem natToAstT_astToNatT (t : TreeTerm) :
    TreeSteps (natToAstT ▲ (astToNatT ▲ astTree t)) (astTree t) := by
  have h1 := TreeSteps.appR natToAstT (astToNatT_spec t)
  have h2 := natToAstT_spec (encTree t)
  rw [decTree_encTree t] at h2
  exact h1.trans h2

/-- **Internal Round-Trip 2 (`astToNatT_natToAstT`)**: encoding the decoded chain numeral recovers
`scottT n` for EVERY `n : Nat`. -/
theorem astToNatT_natToAstT (n : Nat) :
    TreeSteps (astToNatT ▲ (natToAstT ▲ scottT n)) (scottT n) := by
  have h1 := TreeSteps.appR astToNatT (natToAstT_spec n)
  have h2 := astToNatT_spec (decTree n)
  rw [encTree_decTree n] at h2
  exact h1.trans h2

/-- Live closed `TreeTerm` decoding any chain numeral `scottT n` directly to its tree `decTree n`
(mechanizing the decoding half of Jay's p. 125 assertion). -/
def evalNatT : TreeTerm := B_t ▲ evalTree ▲ natToAstT

/-- **`evalNatT_dec`**: `evalNatT ▲ scottT n →* decTree n` for EVERY `n : Nat`. -/
theorem evalNatT_dec (n : Nat) : TreeSteps (evalNatT ▲ scottT n) (decTree n) :=
  (B_t_steps evalTree natToAstT (scottT n)).trans
    ((TreeSteps.appR evalTree (natToAstT_spec n)).trans (evalTree_spec (decTree n)))

/-- **`evalNatT_spec`**: `evalNatT ▲ scottT (encTree t) →* t` for EVERY closed `TreeTerm` `t`
(normal or non-normal!). -/
theorem evalNatT_spec (t : TreeTerm) : TreeSteps (evalNatT ▲ scottT (encTree t)) t := by
  have h := evalNatT_dec (encTree t)
  rwa [decTree_encTree t] at h

end InternalDecoder

/-! ## Part 3: Strict Normal-Program Compiler `compileMuStrict` & Two-Way Adequacy (`compileMuStrict_iff`) -/

section StrictNormalAdequacy

/-! ### 3A. Normal-Form Combinator Toolkit (`bNorm`, `sNorm`, `cNorm`, `wait2`, `Y2_norm`, `divNorm`) -/

theorem K_t_norm : TreeNorm K_t := .stem .leaf
theorem I_t_norm : TreeNorm I_t := .fork (.stem .leaf) (.stem .leaf)

theorem scottT_norm : ∀ n : Nat, TreeNorm (scottT n)
  | 0 => .leaf
  | n + 1 => .stem (scottT_norm n)

theorem scottT_inj : ∀ {m n : Nat}, scottT m = scottT n → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | m + 1, n + 1, h => by
    injection h with _ h'
    exact congrArg Nat.succ (scottT_inj h')

theorem scottT_conv_inj {m n : Nat} (h : TreeConv (scottT m) (scottT n)) : m = n :=
  scottT_inj (treeConv_normal_eq (scottT_norm m) (scottT_norm n) h)

/-- Normal-form composition: `bNorm f g ▲ z →* f ▲ (g ▲ z)`. -/
def bNorm (f g : TreeTerm) : TreeTerm := Δ ▲ (Δ ▲ g) ▲ (K_t ▲ f)

theorem bNorm_norm {f g : TreeTerm} (hf : TreeNorm f) (hg : TreeNorm g) : TreeNorm (bNorm f g) :=
  .fork (.stem hg) (.fork .leaf hf)

theorem bNorm_steps (f g z : TreeTerm) : TreeSteps (bNorm f g ▲ z) (f ▲ (g ▲ z)) :=
  .step (.stem g (K_t ▲ f) z) (.single (.appL (g ▲ z) (.leaf f z)))

/-- Normal-form Starling: `sNorm f g ▲ z → (f ▲ z) ▲ (g ▲ z)` in 1 `stem` step. -/
def sNorm (f g : TreeTerm) : TreeTerm := Δ ▲ (Δ ▲ g) ▲ f

theorem sNorm_norm {f g : TreeTerm} (hf : TreeNorm f) (hg : TreeNorm g) : TreeNorm (sNorm f g) :=
  .fork (.stem hg) hf

theorem sNorm_steps (f g z : TreeTerm) : TreeSteps (sNorm f g ▲ z) ((f ▲ z) ▲ (g ▲ z)) :=
  .single (.stem g f z)

/-- Normal-form right-constant application: `cNorm f y ▲ z →* (f ▲ z) ▲ y`. -/
def cNorm (f y : TreeTerm) : TreeTerm := Δ ▲ (Δ ▲ (K_t ▲ y)) ▲ f

theorem cNorm_norm {f y : TreeTerm} (hf : TreeNorm f) (hy : TreeNorm y) : TreeNorm (cNorm f y) :=
  .fork (.stem (.fork .leaf hy)) hf

theorem cNorm_steps (f y z : TreeTerm) : TreeSteps (cNorm f y ▲ z) ((f ▲ z) ▲ y) :=
  .step (.stem (K_t ▲ y) f z) (.single (.appR (f ▲ z) (.leaf y z)))

/-- Normal-form waiting application (Jay's `wait`, book p. 45; his `wait2` on p. 46 waits for two
further arguments): `wait2 f g ▲ z →* f ▲ g ▲ z` and `TreeNorm (wait2 f g)` whenever
`TreeNorm f ∧ TreeNorm g`. -/
def wait2 (f g : TreeTerm) : TreeTerm :=
  Δ ▲ (Δ ▲ I_t) ▲ (Δ ▲ (Δ ▲ (K_t ▲ g)) ▲ (K_t ▲ f))

theorem wait2_norm {f g : TreeTerm} (hf : TreeNorm f) (hg : TreeNorm g) : TreeNorm (wait2 f g) :=
  .fork (.stem I_t_norm) (.fork (.stem (.fork .leaf hg)) (.fork .leaf hf))

theorem wait2_steps (f g z : TreeTerm) : TreeSteps (wait2 f g ▲ z) (f ▲ g ▲ z) :=
  .step (.stem I_t (Δ ▲ (Δ ▲ (K_t ▲ g)) ▲ (K_t ▲ f)) z)
    (TreeSteps.app
      (.step (.stem (K_t ▲ g) (K_t ▲ f) z)
        (TreeSteps.app (.single (.leaf f z)) (.single (.leaf g z))))
      (I_t_steps z))

/-- Normal-form self-waiting builder: `mkWait2Self ▲ u →* wait2 u u`. -/
def mkWait2Self : TreeTerm :=
  bNorm (Δ ▲ (Δ ▲ I_t)) (sNorm (bNorm Δ (bNorm Δ K_t)) K_t)

theorem mkWait2Self_norm : TreeNorm mkWait2Self :=
  bNorm_norm (.stem (.stem I_t_norm))
    (sNorm_norm (bNorm_norm .leaf (bNorm_norm .leaf K_t_norm)) K_t_norm)

theorem mkWait2Self_steps (u : TreeTerm) : TreeSteps (mkWait2Self ▲ u) (wait2 u u) :=
  (bNorm_steps (Δ ▲ (Δ ▲ I_t)) (sNorm (bNorm Δ (bNorm Δ K_t)) K_t) u).trans
    (TreeSteps.appR (Δ ▲ (Δ ▲ I_t))
      ((sNorm_steps (bNorm Δ (bNorm Δ K_t)) K_t u).trans
        (TreeSteps.appL (K_t ▲ u)
          ((bNorm_steps Δ (bNorm Δ K_t) u).trans (TreeSteps.appR Δ (bNorm_steps Δ K_t u))))))

/-- Normal-form fixed-point combinator `Y2_norm` (satisfies the reduction law of Jay's `Z`,
book pp. 46–47, `Z{f} x = f Z{f} x`, rather than his `Y2`):
`TreeNorm step → TreeNorm (Y2_norm step)` and `Y2_norm step ▲ z →* step ▲ (Y2_norm step) ▲ z`. -/
def Y2_norm (step : TreeTerm) : TreeTerm :=
  wait2 (bNorm step mkWait2Self) (bNorm step mkWait2Self)

theorem Y2_norm_norm {step : TreeTerm} (hs : TreeNorm step) : TreeNorm (Y2_norm step) :=
  wait2_norm (bNorm_norm hs mkWait2Self_norm) (bNorm_norm hs mkWait2Self_norm)

theorem Y2_norm_steps (step z : TreeTerm) :
    TreeSteps (Y2_norm step ▲ z) (step ▲ (Y2_norm step) ▲ z) :=
  (wait2_steps (bNorm step mkWait2Self) (bNorm step mkWait2Self) z).trans
    (TreeSteps.appL z
      ((bNorm_steps step mkWait2Self (bNorm step mkWait2Self)).trans
        (TreeSteps.appR step (mkWait2Self_steps (bNorm step mkWait2Self)))))

/-- Normal-form list case dispatch (`[] = Δ`, `h :: t = Δ ▲ h ▲ t`):
`listCaseNorm fL fF ▲ xs →* Δ ▲ xs ▲ fL ▲ fF`. -/
def listCaseNorm (fL fF : TreeTerm) : TreeTerm := cNorm (cNorm Δ fL) fF

theorem listCaseNorm_norm {fL fF : TreeTerm} (hL : TreeNorm fL) (hF : TreeNorm fF) :
    TreeNorm (listCaseNorm fL fF) :=
  cNorm_norm (cNorm_norm .leaf hL) hF

theorem listCaseNorm_steps (fL fF xs : TreeTerm) :
    TreeSteps (listCaseNorm fL fF ▲ xs) (Δ ▲ xs ▲ fL ▲ fF) :=
  (cNorm_steps (cNorm Δ fL) fF xs).trans (TreeSteps.appL fF (cNorm_steps Δ fL xs))

/-- Normal-form diverging thunk built from Jay's `self_apply` / `DII` (`d{I} I`, book pp. 44, 46,
86; `omegaSelf ▲ omegaSelf` is `TreeAtlas2.omega24`):
`TreeNorm divNorm` and `divNorm ▲ z →* omegaSelf ▲ omegaSelf` (`¬ TreeWN`). -/
def omegaSelf : TreeTerm := Δ ▲ (Δ ▲ I_t) ▲ I_t

theorem omegaSelf_norm : TreeNorm omegaSelf := .fork (.stem I_t_norm) I_t_norm

def divNorm : TreeTerm := sNorm (K_t ▲ omegaSelf) (K_t ▲ omegaSelf)

theorem divNorm_norm : TreeNorm divNorm :=
  sNorm_norm (.fork .leaf omegaSelf_norm) (.fork .leaf omegaSelf_norm)

theorem divNorm_steps (z : TreeTerm) : TreeSteps (divNorm ▲ z) (omegaSelf ▲ omegaSelf) :=
  (sNorm_steps (K_t ▲ omegaSelf) (K_t ▲ omegaSelf) z).trans
    (TreeSteps.app (.single (.leaf omegaSelf z)) (.single (.leaf omegaSelf z)))

/-- `omegaSelf ▲ omegaSelf` has period 3 under `treedev` (`treedevN 3 (omegaSelf ▲ omegaSelf) = omegaSelf ▲ omegaSelf`),
and none of its 3 `treedev` iterates is `TreeNorm`, so `¬ TreeWN (omegaSelf ▲ omegaSelf)`. -/
theorem omegaSelf_treedev3 :
    treedevN 3 (omegaSelf ▲ omegaSelf) = omegaSelf ▲ omegaSelf := rfl

theorem omegaSelf_treedev_not_norm : ∀ r < 3, ¬ TreeNorm (treedevN r (omegaSelf ▲ omegaSelf)) := by
  intro r hr hnorm
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> cases hnorm

theorem treedevN_add (a b : Nat) (t : TreeTerm) :
    treedevN (a + b) t = treedevN b (treedevN a t) := by
  induction a generalizing t with
  | zero => simp [treedevN]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [treedevN]
    exact ih (treedev t)

theorem omegaSelf_treedevN_mod3 : ∀ (N : Nat),
    treedevN N (omegaSelf ▲ omegaSelf) = treedevN (N % 3) (omegaSelf ▲ omegaSelf) := by
  intro N
  have hstrong : ∀ k m, m ≤ k →
      treedevN m (omegaSelf ▲ omegaSelf) = treedevN (m % 3) (omegaSelf ▲ omegaSelf) := by
    intro k
    induction k with
    | zero =>
      intro m hm
      have h0 : m = 0 := by omega
      subst h0
      rfl
    | succ k ih =>
      intro m hm
      if hlt : m < 3 then
        rw [Nat.mod_eq_of_lt hlt]
      else
        have hsub : m = 3 + (m - 3) := by omega
        have hmod : m % 3 = (m - 3) % 3 := by omega
        have h1 : treedevN m (omegaSelf ▲ omegaSelf) = treedevN (m - 3) (omegaSelf ▲ omegaSelf) := by
          have h2 := treedevN_add 3 (m - 3) (omegaSelf ▲ omegaSelf)
          rw [omegaSelf_treedev3, ← hsub] at h2
          exact h2
        rw [h1, hmod]
        exact ih (m - 3) (by omega)
  exact hstrong N N (Nat.le_refl N)

/-! ### 3B. `treedevN` Convergence & Selector Inversion (`treedevN_delta_app3_inv`) -/

theorem treedev_norm {M : TreeTerm} (hM : TreeNorm M) : treedev M = M := by
  induction hM with
  | leaf => rfl
  | stem _ ih => simp [treedev, ih]
  | fork _ _ ih1 ih2 => simp [treedev, ih1, ih2]

theorem treePar_norm_eq {M u : TreeTerm} (hM : TreeNorm M) (hp : TreePar M u) : u = M := by
  induction hM generalizing u with
  | leaf => cases hp; rfl
  | stem hx ih =>
    cases hp with
    | app hf ha =>
      cases hf
      rw [ih ha]
  | fork hw hx ihw ihx =>
    cases hp with
    | app hf ha =>
      cases hf with
      | app h1 h2 =>
        cases h1
        rw [ihw h2, ihx ha]

theorem treeSteps_norm_eq {M u : TreeTerm} (hM : TreeNorm M) (hs : TreeSteps M u) : u = M := by
  induction hs with
  | refl _ => rfl
  | step h1 _ _ => exact False.elim ((treeNorm_iff_normal _).mp hM _ h1)

theorem treePar_treedevN {a b : TreeTerm} (N : Nat) (hp : TreePar a b) :
    TreePar (treedevN N a) (treedevN N b) := by
  induction N generalizing a b with
  | zero => exact hp
  | succ N ih =>
    simp only [treedevN]
    exact ih (treePar_dev (treePar_dev hp))

theorem treeSteps_to_treedevN {t M : TreeTerm} (hs : TreeSteps t M) (hM : TreeNorm M) :
    ∃ N : Nat, treedevN N t = M := by
  induction hs with
  | refl _ => exact ⟨0, rfl⟩
  | step h1 _ ih =>
    obtain ⟨N, hN⟩ := ih hM
    refine ⟨N + 1, ?_⟩
    have hp : TreePar _ (treedev _) := treePar_dev (treePar_of_step h1)
    have hpN := treePar_treedevN N hp
    rw [hN] at hpN
    exact treePar_norm_eq hM hpN

theorem treeConv_to_treedevN {t M : TreeTerm} (hc : TreeConv t M) (hM : TreeNorm M) :
    ∃ N : Nat, treedevN N t = M :=
  treeSteps_to_treedevN (treeConv_to_normal hM hc) hM

/-- **Key monotonicity of `treedevN` under `TreeSteps` (`treedevN_of_steps`)**:
if `TreeSteps u v` and `treedevN N u = M` with `TreeNorm M`, then `treedevN N v = M`
(with the exact same `N`!). -/
theorem treedevN_of_step {u v M : TreeTerm} {N : Nat}
    (h1 : TreeStep u v) (hM : TreeNorm M) (hN : treedevN N u = M) :
    treedevN N v = M := by
  cases N with
  | zero =>
    simp only [treedevN] at hN
    exact False.elim ((treeNorm_iff_normal M).mp hM v (hN ▸ h1))
  | succ N =>
    simp only [treedevN] at hN
    have hp : TreePar v (treedev u) := treePar_dev (treePar_of_step h1)
    have hpN : TreePar (treedevN N v) M := hN ▸ treePar_treedevN N hp
    have hpDev : TreePar M (treedev (treedevN N v)) := treePar_dev hpN
    have heq : treedev (treedevN N v) = M := treePar_norm_eq hM hpDev
    have hcomm : treedev (treedevN N v) = treedevN (N + 1) v := by
      have h := treedevN_add N 1 v
      simpa [treedevN, Nat.add_comm] using h.symm
    rw [← hcomm, heq]

theorem treedevN_of_steps {u v M : TreeTerm} {N : Nat}
    (hs : TreeSteps u v) (hM : TreeNorm M) (hN : treedevN N u = M) :
    treedevN N v = M := by
  induction hs with
  | refl _ => exact hN
  | step h1 _ ih => exact ih (treedevN_of_step h1 hM hN)

theorem omegaSelf_treedev_spineLen_ge3 : ∀ r < 3, spineLen (treedevN r (omegaSelf ▲ omegaSelf)) ≥ 3 := by
  intro r hr
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide +kernel

theorem treeSteps_spineLen_le2 {u v : TreeTerm} (huv : TreeSteps u v) (hle : spineLen u ≤ 2) :
    spineLen v ≤ 2 := by
  induction huv with
  | refl _ => exact hle
  | step h1 _ ih =>
    apply ih
    cases h1 with
    | leaf _ _ => simp [spineLen] at hle
    | stem _ _ _ => simp [spineLen] at hle
    | fork _ _ _ _ => simp [spineLen] at hle
    | appL _ hf =>
      cases hf with
      | leaf _ _ => simp [spineLen] at hle
      | stem _ _ _ => simp [spineLen] at hle
      | fork _ _ _ _ => simp [spineLen] at hle
      | appL _ hg =>
        cases hg with
        | leaf _ _ => simp [spineLen] at hle
        | stem _ _ _ => simp [spineLen] at hle
        | fork _ _ _ _ => simp [spineLen] at hle
        | appL _ hh => simp [spineLen] at hle
        | appR _ _ => simp [spineLen] at hle ⊢
      | appR _ _ => simp [spineLen] at hle ⊢; exact hle
    | appR _ _ => simp [spineLen] at hle ⊢; exact hle

theorem treeSteps_to_treedevN_right {t u : TreeTerm} (hs : TreeSteps t u) :
    ∃ N : Nat, TreeSteps u (treedevN N t) := by
  induction hs with
  | refl t => exact ⟨0, .refl t⟩
  | step h1 _ ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + 1, hN.trans ?_⟩
    exact treeSteps_of_par (treePar_treedevN N (treePar_dev (treePar_of_step h1)))

theorem omegaSelf_steps_spineLen_ge3 {v : TreeTerm} (hv : TreeSteps (omegaSelf ▲ omegaSelf) v) :
    spineLen v ≥ 3 := by
  obtain ⟨N, hN⟩ := treeSteps_to_treedevN_right hv
  if hle : spineLen v ≤ 2 then
    have hle2 := treeSteps_spineLen_le2 hN hle
    rw [omegaSelf_treedevN_mod3 N] at hle2
    have hge := omegaSelf_treedev_spineLen_ge3 (N % 3) (Nat.mod_lt N (by omega))
    exact False.elim (by omega)
  else
    omega

/-- `omegaSelf ▲ omegaSelf` has NO normal form (`¬ TreeWN`, zero `decide`!). -/
theorem omegaSelf_not_WN : ¬ TreeWN (omegaSelf ▲ omegaSelf) := by
  rintro ⟨M, hM, hMn⟩
  obtain ⟨N, hN⟩ := treeSteps_to_treedevN hM hMn
  rw [omegaSelf_treedevN_mod3 N] at hN
  exact omegaSelf_treedev_not_norm (N % 3) (Nat.mod_lt N (by omega)) (hN ▸ hMn)

theorem divNorm_app_not_WN (z : TreeTerm) : ¬ TreeWN (divNorm ▲ z) := by
  intro hwn
  exact omegaSelf_not_WN ((treeWN_conv_invariant (treeConv_of_steps (divNorm_steps z))).mp hwn)

theorem treedev_steps (t : TreeTerm) : TreeSteps t (treedev t) :=
  treeSteps_of_par (treePar_dev (TreePar.refl t))

theorem treedevN_steps (N : Nat) (t : TreeTerm) : TreeSteps t (treedevN N t) := by
  induction N generalizing t with
  | zero => exact .refl t
  | succ N ih => exact (treedev_steps t).trans (ih (treedev t))

theorem treedev_not_norm_app3 (x y z : TreeTerm) : ¬ TreeNorm (Δ ▲ x ▲ y ▲ z) := by
  intro h; cases h

/-- Selector inversion for `treedevN`: if `treedevN N (Δ ▲ x ▲ y ▲ z) = M` with `TreeNorm M`,
then `x` must reduce to a leaf, stem, or fork, and the corresponding branch reaches `M` in
**strictly fewer** `treedev` steps `N' < N`. -/
theorem treedevN_delta_app3_inv : ∀ (N : Nat) (x y z M : TreeTerm),
    TreeNorm M → treedevN N (Δ ▲ x ▲ y ▲ z) = M →
    (TreeSteps x Δ ∧ ∃ N' < N, ∃ y', TreeSteps y y' ∧ treedevN N' y' = M) ∨
    (∃ m, TreeSteps x (Δ ▲ m) ∧ ∃ N' < N, ∃ y' z',
      TreeSteps y y' ∧ TreeSteps z z' ∧ treedevN N' ((y' ▲ z') ▲ (m ▲ z')) = M) ∨
    (∃ w a, TreeSteps x (Δ ▲ w ▲ a) ∧ ∃ N' < N, ∃ z',
      TreeSteps z z' ∧ treedevN N' (z' ▲ w ▲ a) = M) := by
  intro N
  induction N with
  | zero =>
    intro x y z M hM heq
    simp only [treedevN] at heq
    exact False.elim (treedev_not_norm_app3 x y z (heq ▸ hM))
  | succ N ih =>
    intro x y z M hM heq
    simp only [treedevN] at heq
    cases x with
    | node =>
      simp only [treedev] at heq
      exact Or.inl ⟨.refl Δ, N, Nat.lt_succ_self N, treedev y, treedev_steps y, heq⟩
    | app x1 x2 =>
      cases x1 with
      | node =>
        simp only [treedev] at heq
        exact Or.inr (Or.inl ⟨treedev x2, TreeSteps.appR Δ (treedev_steps x2),
          N, Nat.lt_succ_self N, treedev y, treedev z, treedev_steps y, treedev_steps z, heq⟩)
      | app x11 x12 =>
        cases x11 with
        | node =>
          simp only [treedev] at heq
          exact Or.inr (Or.inr ⟨treedev x12, treedev x2,
            TreeSteps.app (TreeSteps.appR Δ (treedev_steps x12)) (treedev_steps x2),
            N, Nat.lt_succ_self N, treedev z, treedev_steps z, heq⟩)
        | app x111 x112 =>
          have hdev : treedev (Δ ▲ ((x111 ▲ x112) ▲ x12 ▲ x2) ▲ y ▲ z) =
              Δ ▲ treedev ((x111 ▲ x112) ▲ x12 ▲ x2) ▲ treedev y ▲ treedev z := rfl
          rw [hdev] at heq
          rcases ih _ _ _ M hM heq with
            ⟨hx, N', hlt, y', hy', hM'⟩ |
            ⟨m, hx, N', hlt, y', z', hy', hz', hM'⟩ |
            ⟨w, a, hx, N', hlt, z', hz', hM'⟩
          · exact Or.inl ⟨(treedev_steps _).trans hx, N', Nat.lt_succ_of_lt hlt, y',
              (treedev_steps y).trans hy', hM'⟩
          · exact Or.inr (Or.inl ⟨m, (treedev_steps _).trans hx, N', Nat.lt_succ_of_lt hlt,
              y', z', (treedev_steps y).trans hy', (treedev_steps z).trans hz', hM'⟩)
          · exact Or.inr (Or.inr ⟨w, a, (treedev_steps _).trans hx, N', Nat.lt_succ_of_lt hlt,
              z', (treedev_steps z).trans hz', hM'⟩)

theorem treedevN_app_delta_app3_inv : ∀ (N : Nat) (x y z arg M : TreeTerm),
    TreeNorm M → treedevN N ((Δ ▲ x ▲ y ▲ z) ▲ arg) = M →
    (TreeSteps x Δ ∧ ∃ N' < N, ∃ y' a', TreeSteps y y' ∧ TreeSteps arg a' ∧ treedevN N' (y' ▲ a') = M) ∨
    (∃ m, TreeSteps x (Δ ▲ m) ∧ ∃ N' < N, ∃ y' z' a',
      TreeSteps y y' ∧ TreeSteps z z' ∧ TreeSteps arg a' ∧ treedevN N' (((y' ▲ z') ▲ (m ▲ z')) ▲ a') = M) ∨
    (∃ w a, TreeSteps x (Δ ▲ w ▲ a) ∧ ∃ N' < N, ∃ z' a',
      TreeSteps z z' ∧ TreeSteps arg a' ∧ treedevN N' ((z' ▲ w ▲ a) ▲ a') = M) := by
  intro N
  induction N with
  | zero =>
    intro x y z arg M hM heq
    simp only [treedevN] at heq
    have hnot : ¬ TreeNorm ((Δ ▲ x ▲ y ▲ z) ▲ arg) := by intro h; cases h
    exact False.elim (hnot (heq ▸ hM))
  | succ N ih =>
    intro x y z arg M hM heq
    simp only [treedevN] at heq
    have htop : treedev ((Δ ▲ x ▲ y ▲ z) ▲ arg) = treedev (Δ ▲ x ▲ y ▲ z) ▲ treedev arg := rfl
    rw [htop] at heq
    cases x with
    | node =>
      simp only [treedev] at heq
      exact Or.inl ⟨.refl Δ, N, Nat.lt_succ_self N, treedev y, treedev arg,
        treedev_steps y, treedev_steps arg, heq⟩
    | app x1 x2 =>
      cases x1 with
      | node =>
        simp only [treedev] at heq
        exact Or.inr (Or.inl ⟨treedev x2, TreeSteps.appR Δ (treedev_steps x2),
          N, Nat.lt_succ_self N, treedev y, treedev z, treedev arg,
          treedev_steps y, treedev_steps z, treedev_steps arg, heq⟩)
      | app x11 x12 =>
        cases x11 with
        | node =>
          simp only [treedev] at heq
          exact Or.inr (Or.inr ⟨treedev x12, treedev x2,
            TreeSteps.app (TreeSteps.appR Δ (treedev_steps x12)) (treedev_steps x2),
            N, Nat.lt_succ_self N, treedev z, treedev arg,
            treedev_steps z, treedev_steps arg, heq⟩)
        | app x111 x112 =>
          have hdev : treedev (Δ ▲ ((x111 ▲ x112) ▲ x12 ▲ x2) ▲ y ▲ z) =
              Δ ▲ treedev ((x111 ▲ x112) ▲ x12 ▲ x2) ▲ treedev y ▲ treedev z := rfl
          rw [hdev] at heq
          rcases ih _ _ _ _ M hM heq with
            ⟨hx, N', hlt, y', a', hy', ha', hM'⟩ |
            ⟨m, hx, N', hlt, y', z', a', hy', hz', ha', hM'⟩ |
            ⟨w, a, hx, N', hlt, z', a', hz', ha', hM'⟩
          · exact Or.inl ⟨(treedev_steps _).trans hx, N', Nat.lt_succ_of_lt hlt, y', a',
              (treedev_steps y).trans hy', (treedev_steps arg).trans ha', hM'⟩
          · exact Or.inr (Or.inl ⟨m, (treedev_steps _).trans hx, N', Nat.lt_succ_of_lt hlt,
              y', z', a', (treedev_steps y).trans hy', (treedev_steps z).trans hz',
              (treedev_steps arg).trans ha', hM'⟩)
          · exact Or.inr (Or.inr ⟨w, a, (treedev_steps _).trans hx, N', Nat.lt_succ_of_lt hlt,
              z', a', (treedev_steps z).trans hz', (treedev_steps arg).trans ha', hM'⟩)

/-! ### 3C. Strict Chain Forcer (`forceChain`) & Constructive Inversion (`forceChain_conv_norm_inv`) -/

/-- Normal-form fork-detector tag:
- `tagChain ▲ Δ →* Δ ▲ Δ ▲ Δ` (fork)
- `tagChain ▲ (Δ ▲ m) →* Δ ▲ Δ` (stem)
- `tagChain ▲ (Δ ▲ w ▲ y) →* divNorm ▲ Δ` (diverges!). -/
def tagChain : TreeTerm :=
  cNorm (cNorm (cNorm Δ (K_t ▲ (K_t ▲ Δ))) (K_t ▲ (K_t ▲ divNorm))) Δ

theorem tagChain_norm : TreeNorm tagChain :=
  cNorm_norm (cNorm_norm (cNorm_norm .leaf (.fork .leaf (.fork .leaf .leaf)))
    (.fork .leaf (.fork .leaf divNorm_norm))) .leaf

theorem tagChain_steps (x : TreeTerm) :
    TreeSteps (tagChain ▲ x)
      (Δ ▲ x ▲ (K_t ▲ (K_t ▲ Δ)) ▲ (K_t ▲ (K_t ▲ divNorm)) ▲ Δ) :=
  (cNorm_steps _ Δ x).trans
    (TreeSteps.appL Δ ((cNorm_steps _ (K_t ▲ (K_t ▲ divNorm)) x).trans
      (TreeSteps.appL (K_t ▲ (K_t ▲ divNorm)) (cNorm_steps Δ (K_t ▲ (K_t ▲ Δ)) x))))

theorem tagChain_leaf : TreeSteps (tagChain ▲ Δ) (Δ ▲ Δ ▲ Δ) :=
  (tagChain_steps Δ).trans
    ((TreeSteps.appL Δ (.single (.leaf (K_t ▲ (K_t ▲ Δ)) (K_t ▲ (K_t ▲ divNorm))))).trans
      (.single (.leaf (K_t ▲ Δ) Δ)))

theorem tagChain_stem (m : TreeTerm) : TreeSteps (tagChain ▲ (Δ ▲ m)) (Δ ▲ Δ) :=
  (tagChain_steps (Δ ▲ m)).trans
    ((TreeSteps.appL Δ (.single (.stem m (K_t ▲ (K_t ▲ Δ)) (K_t ▲ (K_t ▲ divNorm))))).trans
      ((TreeSteps.appL Δ (TreeSteps.appL (m ▲ (K_t ▲ (K_t ▲ divNorm)))
        (.single (.leaf (K_t ▲ Δ) (K_t ▲ (K_t ▲ divNorm)))))).trans
        (TreeSteps.appL Δ (.single (.leaf Δ (m ▲ (K_t ▲ (K_t ▲ divNorm))))))))

theorem tagChain_fork (w y : TreeTerm) : TreeSteps (tagChain ▲ (Δ ▲ w ▲ y)) (divNorm ▲ Δ) :=
  (tagChain_steps (Δ ▲ w ▲ y)).trans
    ((TreeSteps.appL Δ (.single (.fork w y (K_t ▲ (K_t ▲ Δ)) (K_t ▲ (K_t ▲ divNorm))))).trans
      ((TreeSteps.appL Δ (TreeSteps.appL y (.single (.leaf (K_t ▲ divNorm) w)))).trans
        (TreeSteps.appL Δ (.single (.leaf divNorm y)))))

/-- Normal-form `unStem` extractor: `unStemNorm ▲ (Δ ▲ m) →* m`. -/
def unStemNorm : TreeTerm :=
  bNorm (cNorm (cNorm Δ Δ) K_t) (cNorm I_t Δ)

theorem unStemNorm_norm : TreeNorm unStemNorm :=
  bNorm_norm (cNorm_norm (cNorm_norm .leaf .leaf) K_t_norm) (cNorm_norm I_t_norm .leaf)

theorem unStemNorm_steps (x : TreeTerm) : TreeSteps (unStemNorm ▲ x) (Δ ▲ (x ▲ Δ) ▲ Δ ▲ K_t) :=
  (bNorm_steps (cNorm (cNorm Δ Δ) K_t) (cNorm I_t Δ) x).trans
    ((TreeSteps.appR (cNorm (cNorm Δ Δ) K_t)
      ((cNorm_steps I_t Δ x).trans (TreeSteps.appL Δ (I_t_steps x)))).trans
      ((cNorm_steps (cNorm Δ Δ) K_t (x ▲ Δ)).trans
        (TreeSteps.appL K_t (cNorm_steps Δ Δ (x ▲ Δ)))))

theorem unStemNorm_stem (m : TreeTerm) : TreeSteps (unStemNorm ▲ (Δ ▲ m)) m :=
  (unStemNorm_steps (Δ ▲ m)).trans
    ((TreeSteps.single (.fork m Δ Δ K_t)).trans (TreeSteps.single (.leaf m Δ)))

/-- `bNormRightΔ ▲ k →* bNorm k Δ = Δ ▲ (Δ ▲ Δ) ▲ (K_t ▲ k)`. -/
def bNormRightΔ : TreeTerm := bNorm (Δ ▲ (Δ ▲ Δ)) K_t

theorem bNormRightΔ_norm : TreeNorm bNormRightΔ :=
  bNorm_norm (.stem (.stem .leaf)) K_t_norm

theorem bNormRightΔ_steps (k : TreeTerm) : TreeSteps (bNormRightΔ ▲ k) (bNorm k Δ) :=
  bNorm_steps (Δ ▲ (Δ ▲ Δ)) K_t k

/-- `fcWrapB f ▲ g →* bNorm f g`. -/
def fcWrapB (f : TreeTerm) : TreeTerm := cNorm (bNorm Δ Δ) (K_t ▲ f)

theorem fcWrapB_norm {f : TreeTerm} (hf : TreeNorm f) : TreeNorm (fcWrapB f) :=
  cNorm_norm (bNorm_norm .leaf .leaf) (.fork .leaf hf)

theorem fcWrapB_steps (f g : TreeTerm) : TreeSteps (fcWrapB f ▲ g) (bNorm f g) :=
  (cNorm_steps (bNorm Δ Δ) (K_t ▲ f) g).trans (TreeSteps.appL (K_t ▲ f) (bNorm_steps Δ Δ g))

def fcLeafNorm : TreeTerm := K_t ▲ (K_t ▲ (K_t ▲ (cNorm I_t Δ)))

theorem fcLeafNorm_norm : TreeNorm fcLeafNorm :=
  .fork .leaf (.fork .leaf (.fork .leaf (cNorm_norm I_t_norm .leaf)))

def fcMkC (f : TreeTerm) : TreeTerm := bNorm (cNorm (bNorm Δ Δ) f) K_t

theorem fcMkC_norm {f : TreeTerm} (hf : TreeNorm f) : TreeNorm (fcMkC f) :=
  bNorm_norm (cNorm_norm (bNorm_norm .leaf .leaf) hf) K_t_norm

theorem fcMkC_steps (f y : TreeTerm) : TreeSteps (fcMkC f ▲ y) (cNorm f y) :=
  (bNorm_steps (cNorm (bNorm Δ Δ) f) K_t y).trans
    ((cNorm_steps (bNorm Δ Δ) f (K_t ▲ y)).trans
      (TreeSteps.appL f (bNorm_steps Δ Δ (K_t ▲ y))))

def fcMkB (g : TreeTerm) : TreeTerm := bNorm (Δ ▲ (Δ ▲ g)) K_t

theorem fcMkB_norm {g : TreeTerm} (hg : TreeNorm g) : TreeNorm (fcMkB g) :=
  bNorm_norm (.stem (.stem hg)) K_t_norm

theorem fcMkB_steps (g f : TreeTerm) : TreeSteps (fcMkB g ▲ f) (bNorm f g) :=
  bNorm_steps (Δ ▲ (Δ ▲ g)) K_t f

/-- Stem handler for `forceChain`: `fcStemHandler r := bNorm (fcMkB bNormRightΔ) r` (normal whenever `TreeNorm r`),
satisfying `fcStemHandler r ▲ u ▲ k →* r ▲ u ▲ (bNorm k Δ)`. -/
def fcStemHandler (r : TreeTerm) : TreeTerm := bNorm (fcMkB bNormRightΔ) r

theorem fcStemHandler_norm {r : TreeTerm} (hr : TreeNorm r) : TreeNorm (fcStemHandler r) :=
  bNorm_norm (fcMkB_norm bNormRightΔ_norm) hr

theorem fcStemHandler_steps (r u k : TreeTerm) :
    TreeSteps (fcStemHandler r ▲ u ▲ k) (r ▲ u ▲ (bNorm k Δ)) :=
  (TreeSteps.appL k ((bNorm_steps (fcMkB bNormRightΔ) r u).trans (fcMkB_steps bNormRightΔ (r ▲ u)))).trans
    ((bNorm_steps (r ▲ u) bNormRightΔ k).trans (TreeSteps.appR (r ▲ u) (bNormRightΔ_steps k)))

def fcDispatchX (r : TreeTerm) : TreeTerm :=
  sNorm (cNorm (cNorm (bNorm Δ tagChain) (K_t ▲ (K_t ▲ fcStemHandler r))) fcLeafNorm) unStemNorm

def fcStepClean : TreeTerm :=
  bNorm (Δ ▲ (Δ ▲ unStemNorm))
    (bNorm (Δ ▲ (Δ ▲ (K_t ▲ fcLeafNorm)))
      (bNorm (fcMkC (bNorm Δ tagChain))
        (bNorm K_t (bNorm K_t (fcWrapB (fcMkB bNormRightΔ))))))

theorem fcStepClean_norm : TreeNorm fcStepClean :=
  bNorm_norm (.stem (.stem unStemNorm_norm))
    (bNorm_norm (.stem (.stem (.fork .leaf fcLeafNorm_norm)))
      (bNorm_norm (fcMkC_norm (bNorm_norm .leaf tagChain_norm))
        (bNorm_norm K_t_norm (bNorm_norm K_t_norm (fcWrapB_norm (fcMkB_norm bNormRightΔ_norm))))))

theorem fcStepClean_steps (r x k : TreeTerm) :
    TreeSteps (fcStepClean ▲ r ▲ x ▲ k)
      ((Δ ▲ (tagChain ▲ x) ▲ (K_t ▲ (K_t ▲ fcStemHandler r)) ▲ fcLeafNorm) ▲ (unStemNorm ▲ x) ▲ k) := by
  have h1 : TreeSteps (fcStepClean ▲ r) (fcDispatchX r) :=
    (bNorm_steps (Δ ▲ (Δ ▲ unStemNorm)) _ r).trans
      (TreeSteps.appR (Δ ▲ (Δ ▲ unStemNorm))
        ((bNorm_steps (Δ ▲ (Δ ▲ (K_t ▲ fcLeafNorm))) _ r).trans
          (TreeSteps.appR (Δ ▲ (Δ ▲ (K_t ▲ fcLeafNorm)))
            ((bNorm_steps (fcMkC (bNorm Δ tagChain)) _ r).trans
              ((TreeSteps.appR (fcMkC (bNorm Δ tagChain))
                ((bNorm_steps K_t _ r).trans
                  (TreeSteps.appR K_t
                    ((bNorm_steps K_t (fcWrapB (fcMkB bNormRightΔ)) r).trans
                      (TreeSteps.appR K_t (fcWrapB_steps (fcMkB bNormRightΔ) r)))))).trans
                (fcMkC_steps (bNorm Δ tagChain) (K_t ▲ (K_t ▲ fcStemHandler r))))))))
  have h2 : TreeSteps (fcDispatchX r ▲ x)
      ((Δ ▲ (tagChain ▲ x) ▲ (K_t ▲ (K_t ▲ fcStemHandler r)) ▲ fcLeafNorm) ▲ (unStemNorm ▲ x)) :=
    (sNorm_steps _ unStemNorm x).trans
      (TreeSteps.appL (unStemNorm ▲ x)
        ((cNorm_steps _ fcLeafNorm x).trans
          (TreeSteps.appL fcLeafNorm
            ((cNorm_steps (bNorm Δ tagChain) (K_t ▲ (K_t ▲ fcStemHandler r)) x).trans
              (TreeSteps.appL (K_t ▲ (K_t ▲ fcStemHandler r)) (bNorm_steps Δ tagChain x))))))
  exact TreeSteps.appL k ((TreeSteps.appL x h1).trans h2)

/-- **Normal-form strict chain forcer `forceChain := Y2_norm fcStepClean`**:
- `TreeNorm forceChain`
- `forceChain ▲ scottT n ▲ k →* k ▲ scottT n`
- If `TreeConv (forceChain ▲ x ▲ k) M` with `TreeNorm M`, then `∃ n, TreeConv x (scottT n) ∧ TreeConv (k ▲ scottT n) M`! -/
def forceChain : TreeTerm := Y2_norm fcStepClean

theorem forceChain_norm : TreeNorm forceChain := Y2_norm_norm fcStepClean_norm

theorem forceChain_unfold (x k : TreeTerm) :
    TreeSteps (forceChain ▲ x ▲ k)
      ((Δ ▲ (tagChain ▲ x) ▲ (K_t ▲ (K_t ▲ fcStemHandler forceChain)) ▲ fcLeafNorm) ▲ (unStemNorm ▲ x) ▲ k) :=
  (TreeSteps.appL k (Y2_norm_steps fcStepClean x)).trans (fcStepClean_steps forceChain x k)

theorem forceChain_spec : ∀ (n : Nat) (k : TreeTerm),
    TreeSteps (forceChain ▲ scottT n ▲ k) (k ▲ scottT n) := by
  intro n
  induction n with
  | zero =>
    intro k
    exact (forceChain_unfold (scottT 0) k).trans
      ((TreeSteps.appL k
        (TreeSteps.appL (unStemNorm ▲ Δ)
          ((TreeSteps.appL fcLeafNorm (TreeSteps.appL (K_t ▲ (K_t ▲ fcStemHandler forceChain)) (TreeSteps.appR Δ tagChain_leaf))).trans
            (TreeSteps.single (.fork Δ Δ (K_t ▲ (K_t ▲ fcStemHandler forceChain)) fcLeafNorm))))).trans
        ((TreeSteps.appL k
          (TreeSteps.appL (unStemNorm ▲ Δ)
            ((TreeSteps.appL Δ (TreeSteps.single (.leaf (K_t ▲ (K_t ▲ (cNorm I_t Δ))) Δ))).trans
              (TreeSteps.single (.leaf (K_t ▲ (cNorm I_t Δ)) Δ))))).trans
          ((TreeSteps.appL k (TreeSteps.single (.leaf (cNorm I_t Δ) (unStemNorm ▲ Δ)))).trans
            ((cNorm_steps I_t Δ k).trans (TreeSteps.appL Δ (I_t_steps k))))))
  | succ n ih =>
    intro k
    exact (forceChain_unfold (scottT (n + 1)) k).trans
      ((TreeSteps.appL k
        (TreeSteps.appL (unStemNorm ▲ scottT (n + 1))
          ((TreeSteps.appL fcLeafNorm (TreeSteps.appL (K_t ▲ (K_t ▲ fcStemHandler forceChain)) (TreeSteps.appR Δ (tagChain_stem (scottT n))))).trans
            ((TreeSteps.single (.stem Δ (K_t ▲ (K_t ▲ fcStemHandler forceChain)) fcLeafNorm)).trans
              ((TreeSteps.appL (Δ ▲ fcLeafNorm) (TreeSteps.single (.leaf (K_t ▲ fcStemHandler forceChain) fcLeafNorm))).trans
                (TreeSteps.single (.leaf (fcStemHandler forceChain) (Δ ▲ fcLeafNorm)))))))).trans
        ((fcStemHandler_steps forceChain (unStemNorm ▲ scottT (n + 1)) k).trans
          ((TreeSteps.appL (bNorm k Δ) (TreeSteps.appR forceChain (unStemNorm_stem (scottT n)))).trans
            ((ih (bNorm k Δ)).trans (bNorm_steps k Δ (scottT n))))))

/-- `treedevN` inversion for `((Δ ▲ x ▲ y ▲ z) ▲ a₁) ▲ a₂ = M`. -/
theorem treedevN_app2_delta_app3_inv : ∀ (N : Nat) (x y z a₁ a₂ M : TreeTerm),
    TreeNorm M → treedevN N ((Δ ▲ x ▲ y ▲ z) ▲ a₁ ▲ a₂) = M →
    (TreeSteps x Δ ∧ ∃ N' < N, ∃ y' b₁ b₂, TreeSteps y y' ∧ TreeSteps a₁ b₁ ∧ TreeSteps a₂ b₂ ∧
      treedevN N' (y' ▲ b₁ ▲ b₂) = M) ∨
    (∃ m, TreeSteps x (Δ ▲ m) ∧ ∃ N' < N, ∃ y' z' b₁ b₂,
      TreeSteps y y' ∧ TreeSteps z z' ∧ TreeSteps a₁ b₁ ∧ TreeSteps a₂ b₂ ∧
      treedevN N' (((y' ▲ z') ▲ (m ▲ z')) ▲ b₁ ▲ b₂) = M) ∨
    (∃ w a, TreeSteps x (Δ ▲ w ▲ a) ∧ ∃ N' < N, ∃ z' b₁ b₂,
      TreeSteps z z' ∧ TreeSteps a₁ b₁ ∧ TreeSteps a₂ b₂ ∧
      treedevN N' ((z' ▲ w ▲ a) ▲ b₁ ▲ b₂) = M) := by
  intro N
  induction N with
  | zero =>
    intro x y z a₁ a₂ M hM heq
    simp only [treedevN] at heq
    have hnot : ¬ TreeNorm ((Δ ▲ x ▲ y ▲ z) ▲ a₁ ▲ a₂) := by intro h; cases h
    exact False.elim (hnot (heq ▸ hM))
  | succ N ih =>
    intro x y z a₁ a₂ M hM heq
    simp only [treedevN] at heq
    have htop : treedev ((Δ ▲ x ▲ y ▲ z) ▲ a₁ ▲ a₂) =
        treedev (Δ ▲ x ▲ y ▲ z) ▲ treedev a₁ ▲ treedev a₂ := rfl
    rw [htop] at heq
    cases x with
    | node =>
      simp only [treedev] at heq
      exact Or.inl ⟨.refl Δ, N, Nat.lt_succ_self N, treedev y, treedev a₁, treedev a₂,
        treedev_steps y, treedev_steps a₁, treedev_steps a₂, heq⟩
    | app x1 x2 =>
      cases x1 with
      | node =>
        simp only [treedev] at heq
        exact Or.inr (Or.inl ⟨treedev x2, TreeSteps.appR Δ (treedev_steps x2),
          N, Nat.lt_succ_self N, treedev y, treedev z, treedev a₁, treedev a₂,
          treedev_steps y, treedev_steps z, treedev_steps a₁, treedev_steps a₂, heq⟩)
      | app x11 x12 =>
        cases x11 with
        | node =>
          simp only [treedev] at heq
          exact Or.inr (Or.inr ⟨treedev x12, treedev x2,
            TreeSteps.app (TreeSteps.appR Δ (treedev_steps x12)) (treedev_steps x2),
            N, Nat.lt_succ_self N, treedev z, treedev a₁, treedev a₂,
            treedev_steps z, treedev_steps a₁, treedev_steps a₂, heq⟩)
        | app x111 x112 =>
          have hdev : treedev (Δ ▲ ((x111 ▲ x112) ▲ x12 ▲ x2) ▲ y ▲ z) =
              Δ ▲ treedev ((x111 ▲ x112) ▲ x12 ▲ x2) ▲ treedev y ▲ treedev z := rfl
          rw [hdev] at heq
          rcases ih _ _ _ _ _ M hM heq with
            ⟨hx, N', hlt, y', b₁, b₂, hy', hb₁, hb₂, hM'⟩ |
            ⟨m, hx, N', hlt, y', z', b₁, b₂, hy', hz', hb₁, hb₂, hM'⟩ |
            ⟨w, a, hx, N', hlt, z', b₁, b₂, hz', hb₁, hb₂, hM'⟩
          · exact Or.inl ⟨(treedev_steps _).trans hx, N', Nat.lt_succ_of_lt hlt, y', b₁, b₂,
              (treedev_steps y).trans hy', (treedev_steps a₁).trans hb₁,
              (treedev_steps a₂).trans hb₂, hM'⟩
          · exact Or.inr (Or.inl ⟨m, (treedev_steps _).trans hx, N', Nat.lt_succ_of_lt hlt,
              y', z', b₁, b₂, (treedev_steps y).trans hy', (treedev_steps z).trans hz',
              (treedev_steps a₁).trans hb₁, (treedev_steps a₂).trans hb₂, hM'⟩)
          · exact Or.inr (Or.inr ⟨w, a, (treedev_steps _).trans hx, N', Nat.lt_succ_of_lt hlt,
              z', b₁, b₂, (treedev_steps z).trans hz', (treedev_steps a₁).trans hb₁,
              (treedev_steps a₂).trans hb₂, hM'⟩)

/-- If `tagChain ▲ x` reduces to a leaf, stem, or fork, then `x` reduces to `Δ` or `Δ ▲ m`
(cannot be a fork, since `tagChain ▲ (Δ ▲ w ▲ y) →* divNorm ▲ Δ →* omegaSelf ▲ omegaSelf`
always has `spineLen ≥ 3`!). -/
theorem tagChain_to_head_inv {x t : TreeTerm} (hs : TreeSteps (tagChain ▲ x) t)
    (ht : t = Δ ∨ (∃ a, t = Δ ▲ a) ∨ (∃ w a, t = Δ ▲ w ▲ a)) :
    (TreeSteps x Δ ∧ TreeConv t (Δ ▲ Δ ▲ Δ)) ∨
    (∃ m, TreeSteps x (Δ ▲ m) ∧ TreeConv t (Δ ▲ Δ)) := by
  have hsp : ∀ {u v : TreeTerm}, TreeSteps u v → ∀ {x' y' z' a' : TreeTerm},
      u = (Δ ▲ x' ▲ y' ▲ z') ▲ a' → spineLen v ≤ 2 →
      TreeSteps x' Δ ∨ (∃ m, TreeSteps x' (Δ ▲ m)) ∨ (∃ w a, TreeSteps x' (Δ ▲ w ▲ a)) := by
    intro u v huv
    induction huv with
    | refl u =>
      intro x' y' z' a' heq hle
      subst heq; simp [spineLen] at hle
    | step h1 _ ih =>
      intro x' y' z' a' heq hle
      subst heq
      cases h1 with
      | appR _ _ => exact ih rfl hle
      | appL _ hf =>
        cases hf with
        | leaf _ _ => exact Or.inl (.refl Δ)
        | stem m _ _ => exact Or.inr (Or.inl ⟨m, .refl (Δ ▲ m)⟩)
        | fork w a _ _ => exact Or.inr (Or.inr ⟨w, a, .refl (Δ ▲ w ▲ a)⟩)
        | appR _ _ => exact ih rfl hle
        | appL _ hg =>
          cases hg with
          | appR _ _ => exact ih rfl hle
          | appL _ hh =>
            cases hh with
            | appL _ hd => cases hd
            | appR _ hx =>
              rcases ih rfl hle with h | ⟨m, h⟩ | ⟨w, a, h⟩
              · exact Or.inl (.step hx h)
              · exact Or.inr (Or.inl ⟨m, .step hx h⟩)
              · exact Or.inr (Or.inr ⟨w, a, .step hx h⟩)
  have hle : spineLen t ≤ 2 := by
    rcases ht with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [spineLen]
  obtain ⟨w, hw1, hw2⟩ := treeSteps_confluent (tagChain_steps x) hs
  have hspw : spineLen w ≤ 2 := treeSteps_spineLen_le2 hw2 hle
  rcases hsp hw1 rfl hspw with hx | ⟨m, hx⟩ | ⟨w1, w2, hx⟩
  · exact Or.inl ⟨hx, (treeConv_of_steps hs).symm.trans
      ((treeConv_of_steps (TreeSteps.appR tagChain hx)).trans (treeConv_of_steps tagChain_leaf))⟩
  · exact Or.inr ⟨m, hx, (treeConv_of_steps hs).symm.trans
      ((treeConv_of_steps (TreeSteps.appR tagChain hx)).trans (treeConv_of_steps (tagChain_stem m)))⟩
  · have hdiv : TreeSteps (tagChain ▲ x) (omegaSelf ▲ omegaSelf) :=
      (TreeSteps.appR tagChain hx).trans ((tagChain_fork w1 w2).trans (divNorm_steps Δ))
    obtain ⟨v, hv1, hv2⟩ := treeSteps_confluent hdiv hs
    have hge := omegaSelf_steps_spineLen_ge3 hv1
    have hle' := treeSteps_spineLen_le2 hv2 hle
    exact False.elim (by omega)

/-- **Strong `treedevN` Strict Chain Inversion (`forceChain_treedevN_inv`)**:
if `treedevN N (forceChain ▲ x ▲ k) = M` with `TreeNorm M`, then `x` converts to some chain
`scottT n` AND there exist `N' < N` and `k'` with `TreeSteps k k'` and `treedevN N' (k' ▲ scottT n) = M`! -/
theorem forceChain_treedevN_inv : ∀ (B N : Nat) (x k M : TreeTerm),
    TreeNorm M → N ≤ B → treedevN N (forceChain ▲ x ▲ k) = M →
    ∃ n : Nat, TreeConv x (scottT n) ∧ ∃ N' < N, ∃ k', TreeSteps k k' ∧ treedevN N' (k' ▲ scottT n) = M := by
  intro B
  induction B with
  | zero =>
    intro N x k M hM hle hdev
    have h0 : N = 0 := by omega
    subst h0
    simp only [treedevN] at hdev
    have hnot : ¬ TreeNorm (forceChain ▲ x ▲ k) := by intro h; cases h
    exact False.elim (hnot (hdev ▸ hM))
  | succ B ih =>
    intro N x k M hM hle hdev
    have hunf := treedevN_of_steps (forceChain_unfold x k) hM hdev
    rcases treedevN_app2_delta_app3_inv N (tagChain ▲ x) (K_t ▲ (K_t ▲ fcStemHandler forceChain)) fcLeafNorm
        (unStemNorm ▲ x) k M hM hunf with
      ⟨htag, N', hlt, y', b₁, b₂, hy', hb₁, hb₂, hM'⟩ |
      ⟨m, htag, N', hlt, y', z', b₁, b₂, hy', hz', hb₁, hb₂, hM'⟩ |
      ⟨w, a, htag, N', hlt, z', b₁, b₂, hz', hb₁, hb₂, hM'⟩
    · rcases tagChain_to_head_inv htag (Or.inl rfl) with ⟨_, hbad⟩ | ⟨_, _, hbad⟩
      · cases treeConv_normal_eq .leaf (.fork .leaf .leaf) hbad
      · cases treeConv_normal_eq .leaf (.stem .leaf) hbad
    · rcases tagChain_to_head_inv htag (Or.inr (Or.inl ⟨m, rfl⟩)) with ⟨_, hbad⟩ | ⟨xm, hxm, _⟩
      · have h1 : TreeSteps (Δ ▲ m) (Δ ▲ Δ ▲ Δ) := treeConv_to_normal (.fork .leaf .leaf) hbad
        have hstem : ∀ {u v : TreeTerm}, TreeSteps u v → ∀ a, u = Δ ▲ a → ∃ a', v = Δ ▲ a' := by
          intro u v huv; induction huv with
          | refl _ => intro a h; exact ⟨a, h⟩
          | step h1 _ ih =>
            intro a h; subst h
            cases h1 with
            | appL _ h0 => cases h0
            | appR _ ha => exact ih _ rfl
        obtain ⟨_, hcontra⟩ := hstem h1 m rfl
        cases hcontra
      · have hy_eq : y' = K_t ▲ (K_t ▲ fcStemHandler forceChain) :=
          treeSteps_norm_eq (.fork .leaf (.fork .leaf (fcStemHandler_norm forceChain_norm))) hy'
        subst hy_eq
        have hrec_steps : TreeSteps (((K_t ▲ (K_t ▲ fcStemHandler forceChain) ▲ z') ▲ (m ▲ z')) ▲ b₁ ▲ b₂)
            (forceChain ▲ b₁ ▲ (bNorm b₂ Δ)) :=
          (TreeSteps.appL b₂ (TreeSteps.appL b₁
            ((TreeSteps.appL (m ▲ z') (TreeSteps.single (.leaf (K_t ▲ fcStemHandler forceChain) z'))).trans
              (TreeSteps.single (.leaf (fcStemHandler forceChain) (m ▲ z')))))).trans
            (fcStemHandler_steps forceChain b₁ b₂)
        have hdev' : treedevN N' (forceChain ▲ b₁ ▲ (bNorm b₂ Δ)) = M :=
          treedevN_of_steps hrec_steps hM hM'
        obtain ⟨n, hn_conv, N'', hlt'', k', hk', hM''⟩ := ih N' b₁ (bNorm b₂ Δ) M hM (by omega) hdev'
        have hbNormInv : ∀ {u v : TreeTerm}, TreeSteps u v → ∀ b, u = bNorm b Δ →
            ∃ b', TreeSteps b b' ∧ v = bNorm b' Δ := by
          intro u v huv
          induction huv with
          | refl _ => intro b h; exact ⟨b, .refl b, h⟩
          | step h1 _ ih =>
            intro b h; subst h
            cases h1 with
            | appL _ h1' =>
              cases h1' with
              | appL _ h2' => cases h2'
              | appR _ h2' =>
                cases h2' with
                | appL _ h3' => cases h3'
                | appR _ h3' => cases h3'
            | appR _ h1' =>
              cases h1' with
              | appL _ h2' =>
                cases h2' with
                | appL _ h3' => cases h3'
                | appR _ h3' => cases h3'
              | appR _ h2' =>
                obtain ⟨b', hb', hv⟩ := ih _ rfl
                exact ⟨b', .step h2' hb', hv⟩
        obtain ⟨b₂', hb₂', hk'_eq⟩ := hbNormInv hk' b₂ rfl
        subst hk'_eq
        have hM''2 : treedevN N'' (b₂' ▲ scottT (n + 1)) = M :=
          treedevN_of_steps (bNorm_steps b₂' Δ (scottT n)) hM hM''
        refine ⟨n + 1, ?_, N'', Nat.lt_trans hlt'' hlt, b₂', hb₂.trans hb₂', hM''2⟩
        · have h1 : TreeConv b₁ xm :=
            (treeConv_of_steps hb₁).symm.trans
              ((treeConv_of_steps (TreeSteps.appR unStemNorm hxm)).trans
                (treeConv_of_steps (unStemNorm_stem xm)))
          exact (treeConv_of_steps hxm).trans (TreeConv.appR Δ (h1.symm.trans hn_conv))
    · rcases tagChain_to_head_inv htag (Or.inr (Or.inr ⟨w, a, rfl⟩)) with ⟨hx0, _⟩ | ⟨_, _, hbad⟩
      · have hz_eq : z' = fcLeafNorm := treeSteps_norm_eq fcLeafNorm_norm hz'
        subst hz_eq
        have hleaf_steps : TreeSteps ((fcLeafNorm ▲ w ▲ a) ▲ b₁ ▲ b₂) (b₂ ▲ Δ) :=
          (TreeSteps.appL b₂ (TreeSteps.appL b₁
            ((TreeSteps.appL a (TreeSteps.single (.leaf (K_t ▲ (K_t ▲ (cNorm I_t Δ))) w))).trans
              (TreeSteps.single (.leaf (K_t ▲ (cNorm I_t Δ)) a))))).trans
            ((TreeSteps.appL b₂ (TreeSteps.single (.leaf (cNorm I_t Δ) b₁))).trans
              ((cNorm_steps I_t Δ b₂).trans (TreeSteps.appL Δ (I_t_steps b₂))))
        have hdev' : treedevN N' (b₂ ▲ Δ) = M := treedevN_of_steps hleaf_steps hM hM'
        exact ⟨0, treeConv_of_steps hx0, N', hlt, b₂, hb₂, hdev'⟩
      · have h1 : TreeSteps (Δ ▲ w ▲ a) (Δ ▲ Δ) := treeConv_to_normal (.stem .leaf) hbad
        have hfork : ∀ {u v : TreeTerm}, TreeSteps u v → ∀ x1 x2, u = Δ ▲ x1 ▲ x2 → ∃ y1 y2, v = Δ ▲ y1 ▲ y2 := by
          intro u v huv; induction huv with
          | refl _ => intro x1 x2 h; exact ⟨x1, x2, h⟩
          | step h1 _ ih =>
            intro x1 x2 h; subst h
            cases h1 with
            | appR _ hb => exact ih _ _ rfl
            | appL _ hf =>
              cases hf with
              | appL _ h0 => cases h0
              | appR _ ha => exact ih _ _ rfl
        obtain ⟨_, _, hcontra⟩ := hfork h1 w a rfl
        cases hcontra

/-- Strict chain inversion (`forceChain_conv_norm_inv`):
if `TreeConv (forceChain ▲ x ▲ k) M` with `TreeNorm M`, then `x` converts to a chain
`scottT n` and `k ▲ scottT n` converts to `M` (strictly constructive, zero `Classical.em`). -/
theorem forceChain_conv_norm_inv {x k M : TreeTerm} (hM : TreeNorm M)
    (hc : TreeConv (forceChain ▲ x ▲ k) M) :
    ∃ n : Nat, TreeConv x (scottT n) ∧ TreeConv (k ▲ scottT n) M := by
  obtain ⟨N, hN⟩ := treeConv_to_treedevN hc hM
  obtain ⟨n, hxn, N', _, k', hk', hM'⟩ := forceChain_treedevN_inv N N x k M hM (Nat.le_refl N) hN
  exact ⟨n, hxn, (TreeConv.appL (scottT n) (treeConv_of_steps hk')).trans
    (hM' ▸ treeConv_of_steps (treedevN_steps N' (k' ▲ scottT n)))⟩

/-! ### 3D. Strict Normal-Program Compiler `compileMuStrict` & Two-Way Adequacy (`compileMuStrict_iff`) -/

/-- Normal-form `zero` (`K_t ▲ Δ`): returns `scottT 0` on every list. -/
def zeroStrict : TreeTerm := K_t ▲ Δ

theorem zeroStrict_norm : TreeNorm zeroStrict := .fork .leaf .leaf

/-- Normal-form `succ`: diverges (`divNorm ▲ Δ`) on `[]`, returns `scottT (n + 1)` on `n :: xs`. -/
def succStrict : TreeTerm := cNorm (listCaseNorm divNorm (bNorm K_t (bNorm K_t Δ))) Δ

theorem succStrict_norm : TreeNorm succStrict :=
  cNorm_norm (listCaseNorm_norm divNorm_norm (bNorm_norm K_t_norm (bNorm_norm K_t_norm .leaf))) .leaf

theorem succStrict_nil : TreeSteps (succStrict ▲ listT []) (divNorm ▲ Δ) :=
  (cNorm_steps _ Δ Δ).trans
    ((TreeSteps.appL Δ (listCaseNorm_steps divNorm (bNorm K_t (bNorm K_t Δ)) Δ)).trans
      (TreeSteps.appL Δ (TreeSteps.single (.leaf divNorm (bNorm K_t (bNorm K_t Δ))))))

theorem succStrict_cons (h : TreeTerm) (t : List TreeTerm) :
    TreeSteps (succStrict ▲ listT (h :: t)) (Δ ▲ h) :=
  (cNorm_steps _ Δ (Δ ▲ h ▲ listT t)).trans
    ((TreeSteps.appL Δ (listCaseNorm_steps divNorm (bNorm K_t (bNorm K_t Δ)) (Δ ▲ h ▲ listT t))).trans
      ((TreeSteps.appL Δ (TreeSteps.single (.fork h (listT t) divNorm (bNorm K_t (bNorm K_t Δ))))).trans
        ((TreeSteps.appL Δ (TreeSteps.appL (listT t) (bNorm_steps K_t (bNorm K_t Δ) h))).trans
          ((TreeSteps.appL Δ (TreeSteps.single (.leaf (bNorm K_t Δ ▲ h) (listT t)))).trans
            ((TreeSteps.appL Δ (bNorm_steps K_t Δ h)).trans
              (TreeSteps.single (.leaf (Δ ▲ h) Δ)))))))

/-- Normal-form list head & tail (`projStrict i`). -/
def headNorm : TreeTerm := listCaseNorm Δ K_t
def tailNorm : TreeTerm := listCaseNorm Δ (K_t ▲ I_t)

theorem headNorm_norm : TreeNorm headNorm := listCaseNorm_norm .leaf K_t_norm
theorem tailNorm_norm : TreeNorm tailNorm := listCaseNorm_norm .leaf (.fork .leaf I_t_norm)

theorem headNorm_nil : TreeSteps (headNorm ▲ listT []) Δ :=
  (listCaseNorm_steps Δ K_t Δ).trans (TreeSteps.single (.leaf Δ K_t))

theorem headNorm_cons (h : TreeTerm) (t : List TreeTerm) : TreeSteps (headNorm ▲ listT (h :: t)) h :=
  (listCaseNorm_steps Δ K_t (Δ ▲ h ▲ listT t)).trans
    ((TreeSteps.single (.fork h (listT t) Δ K_t)).trans (TreeSteps.single (.leaf h (listT t))))

theorem tailNorm_nil : TreeSteps (tailNorm ▲ listT []) (listT []) :=
  (listCaseNorm_steps Δ (K_t ▲ I_t) Δ).trans (TreeSteps.single (.leaf Δ (K_t ▲ I_t)))

theorem tailNorm_cons (h : TreeTerm) (t : List TreeTerm) :
    TreeSteps (tailNorm ▲ listT (h :: t)) (listT t) :=
  (listCaseNorm_steps Δ (K_t ▲ I_t) (Δ ▲ h ▲ listT t)).trans
    ((TreeSteps.single (.fork h (listT t) Δ (K_t ▲ I_t))).trans
      ((TreeSteps.appL (listT t) (TreeSteps.single (.leaf I_t h))).trans (I_t_steps (listT t))))

def projStrict : Nat → TreeTerm
  | 0 => headNorm
  | i + 1 => bNorm (projStrict i) tailNorm

theorem projStrict_norm : ∀ i : Nat, TreeNorm (projStrict i)
  | 0 => headNorm_norm
  | i + 1 => bNorm_norm (projStrict_norm i) tailNorm_norm

theorem projStrict_spec : ∀ (i : Nat) (xs : List Nat),
    TreeSteps (projStrict i ▲ listT (xs.map scottT)) (scottT (xs.getD i 0)) := by
  intro i
  induction i with
  | zero =>
    intro xs
    cases xs with
    | nil => exact headNorm_nil
    | cons x rest => exact headNorm_cons (scottT x) (rest.map scottT)
  | succ i ih =>
    intro xs
    cases xs with
    | nil =>
      exact (bNorm_steps (projStrict i) tailNorm (listT [])).trans
        ((TreeSteps.appR (projStrict i) tailNorm_nil).trans (ih []))
    | cons x rest =>
      exact (bNorm_steps (projStrict i) tailNorm (listT (scottT x :: rest.map scottT))).trans
        ((TreeSteps.appR (projStrict i) (tailNorm_cons (scottT x) (rest.map scottT))).trans (ih rest))

/-! #### Strict Composition (`compConsNorm`) -/

/-- `fcWrapBComb ▲ k →* fcWrapB k = cNorm (bNorm Δ Δ) (K_t ▲ k)`. -/
def fcWrapBComb : TreeTerm := bNorm (fcMkC (bNorm Δ Δ)) K_t

theorem fcWrapBComb_norm : TreeNorm fcWrapBComb :=
  bNorm_norm (fcMkC_norm (bNorm_norm .leaf .leaf)) K_t_norm

theorem fcWrapBComb_steps (k : TreeTerm) : TreeSteps (fcWrapBComb ▲ k) (fcWrapB k) :=
  (bNorm_steps (fcMkC (bNorm Δ Δ)) K_t k).trans (fcMkC_steps (bNorm Δ Δ) (K_t ▲ k))

/-- `compMkCont gsT ▲ xsT ▲ k →* bNorm (gsT ▲ xsT) (bNorm (fcWrapB k) Δ)`. -/
def compMkCont (gsT : TreeTerm) : TreeTerm :=
  bNorm (fcMkB (bNorm (fcMkB Δ) fcWrapBComb)) (bNorm fcWrapBComb gsT)

theorem compMkCont_norm {gsT : TreeTerm} (hgs : TreeNorm gsT) : TreeNorm (compMkCont gsT) :=
  bNorm_norm (fcMkB_norm (bNorm_norm (fcMkB_norm .leaf) fcWrapBComb_norm))
    (bNorm_norm fcWrapBComb_norm hgs)

theorem compMkCont_steps (gsT xsT k : TreeTerm) :
    TreeSteps (compMkCont gsT ▲ xsT ▲ k) (bNorm (gsT ▲ xsT) (bNorm (fcWrapB k) Δ)) :=
  (TreeSteps.appL k
    ((bNorm_steps (fcMkB (bNorm (fcMkB Δ) fcWrapBComb)) (bNorm fcWrapBComb gsT) xsT).trans
      ((TreeSteps.appR (fcMkB (bNorm (fcMkB Δ) fcWrapBComb))
        ((bNorm_steps fcWrapBComb gsT xsT).trans (fcWrapBComb_steps (gsT ▲ xsT)))).trans
        (fcMkB_steps (bNorm (fcMkB Δ) fcWrapBComb) (fcWrapB (gsT ▲ xsT)))))).trans
    ((bNorm_steps (fcWrapB (gsT ▲ xsT)) (bNorm (fcMkB Δ) fcWrapBComb) k).trans
      ((TreeSteps.appR (fcWrapB (gsT ▲ xsT))
        ((bNorm_steps (fcMkB Δ) fcWrapBComb k).trans
          ((TreeSteps.appR (fcMkB Δ) (fcWrapBComb_steps k)).trans (fcMkB_steps Δ (fcWrapB k))))).trans
        (fcWrapB_steps (gsT ▲ xsT) (bNorm (fcWrapB k) Δ))))

/-- `mkBnorm ▲ a ▲ b →* bNorm a b` (normal-form). -/
def mkBnorm : TreeTerm :=
  bNorm (cNorm (bNorm Δ Δ) (bNorm Δ Δ)) (bNorm K_t K_t)

theorem mkBnorm_norm : TreeNorm mkBnorm :=
  bNorm_norm (cNorm_norm (bNorm_norm .leaf .leaf) (bNorm_norm .leaf .leaf))
    (bNorm_norm K_t_norm K_t_norm)

theorem mkBnorm_steps (a b : TreeTerm) : TreeSteps (mkBnorm ▲ a ▲ b) (bNorm a b) :=
  (TreeSteps.appL b
    ((bNorm_steps (cNorm (bNorm Δ Δ) (bNorm Δ Δ)) (bNorm K_t K_t) a).trans
      ((TreeSteps.appR (cNorm (bNorm Δ Δ) (bNorm Δ Δ)) (bNorm_steps K_t K_t a)).trans
        ((cNorm_steps (bNorm Δ Δ) (bNorm Δ Δ) (K_t ▲ (K_t ▲ a))).trans
          (TreeSteps.appL (bNorm Δ Δ) (bNorm_steps Δ Δ (K_t ▲ (K_t ▲ a)))))))).trans
    ((TreeSteps.single (.stem (K_t ▲ (K_t ▲ a)) (bNorm Δ Δ) b)).trans
      (TreeSteps.app (bNorm_steps Δ Δ b) (TreeSteps.single (.leaf (K_t ▲ a) b))))

/-- Normal-form strict list-cons evaluator:
`compConsNorm gT gsT ▲ xsT ▲ k →* forceChain ▲ (gT ▲ xsT) ▲ (bNorm (gsT ▲ xsT) (bNorm (fcWrapB k) Δ))`. -/
def compConsNorm (gT gsT : TreeTerm) : TreeTerm :=
  sNorm (bNorm mkBnorm (bNorm forceChain gT)) (compMkCont gsT)

theorem compConsNorm_norm {gT gsT : TreeTerm} (hg : TreeNorm gT) (hgs : TreeNorm gsT) :
    TreeNorm (compConsNorm gT gsT) :=
  sNorm_norm (bNorm_norm mkBnorm_norm (bNorm_norm forceChain_norm hg)) (compMkCont_norm hgs)

theorem compConsNorm_steps (gT gsT xsT k : TreeTerm) :
    TreeSteps (compConsNorm gT gsT ▲ xsT ▲ k)
      (forceChain ▲ (gT ▲ xsT) ▲ (bNorm (gsT ▲ xsT) (bNorm (fcWrapB k) Δ))) :=
  (TreeSteps.appL k
    ((sNorm_steps (bNorm mkBnorm (bNorm forceChain gT)) (compMkCont gsT) xsT).trans
      ((TreeSteps.appL (compMkCont gsT ▲ xsT)
        ((bNorm_steps mkBnorm (bNorm forceChain gT) xsT).trans
          (TreeSteps.appR mkBnorm (bNorm_steps forceChain gT xsT)))).trans
        (mkBnorm_steps (forceChain ▲ (gT ▲ xsT)) (compMkCont gsT ▲ xsT))))).trans
    ((bNorm_steps (forceChain ▲ (gT ▲ xsT)) (compMkCont gsT ▲ xsT) k).trans
      (TreeSteps.appR (forceChain ▲ (gT ▲ xsT)) (compMkCont_steps gsT xsT k)))

/-! #### Strict Primitive Recursion (`primRecStrict`) -/

/-- `prSuccBodyN stepT r m ▲ rest →* forceChain ▲ (r ▲ (Δ ▲ m ▲ rest)) ▲ (bNorm stepT (bNorm (Δ ▲ m) (cNorm Δ rest)))`. -/
def prSuccBodyN (stepT r m : TreeTerm) : TreeTerm :=
  sNorm (bNorm forceChain (bNorm r (Δ ▲ m)))
    (bNorm (fcWrapB stepT) (bNorm (fcWrapB (Δ ▲ m)) (fcMkC Δ)))

theorem prSuccBodyN_steps (stepT r m rest : TreeTerm) :
    TreeSteps (prSuccBodyN stepT r m ▲ rest)
      (forceChain ▲ (r ▲ (Δ ▲ m ▲ rest)) ▲ (bNorm stepT (bNorm (Δ ▲ m) (cNorm Δ rest)))) :=
  (sNorm_steps _ _ rest).trans
    (TreeSteps.app
      ((bNorm_steps forceChain (bNorm r (Δ ▲ m)) rest).trans
        (TreeSteps.appR forceChain (bNorm_steps r (Δ ▲ m) rest)))
      ((bNorm_steps (fcWrapB stepT) (bNorm (fcWrapB (Δ ▲ m)) (fcMkC Δ)) rest).trans
        ((TreeSteps.appR (fcWrapB stepT)
          ((bNorm_steps (fcWrapB (Δ ▲ m)) (fcMkC Δ) rest).trans
            ((TreeSteps.appR (fcWrapB (Δ ▲ m)) (fcMkC_steps Δ rest)).trans
              (fcWrapB_steps (Δ ▲ m) (cNorm Δ rest))))).trans
          (fcWrapB_steps stepT (bNorm (Δ ▲ m) (cNorm Δ rest))))))

/-- Abstract `m` from `prSuccBodyN stepT r m`:
- `left(m) = bNorm forceChain (bNorm r (Δ ▲ m))` = `bNorm (fcWrapB forceChain) (bNorm (fcWrapB r) Δ) ▲ m`!
- `right(m) = bNorm (fcWrapB stepT) (bNorm (fcWrapB (Δ ▲ m)) (fcMkC Δ))` = `bNorm (fcWrapB (fcWrapB stepT)) (bNorm (fcMkB (fcMkC Δ)) (bNorm fcWrapBComb Δ)) ▲ m`!
- `sNorm (left m) (right m) = Δ ▲ (Δ ▲ right m) ▲ left m`! -/
def prRightAbsM (stepT : TreeTerm) : TreeTerm :=
  bNorm (fcWrapB (fcWrapB stepT)) (bNorm (fcMkB (fcMkC Δ)) (bNorm fcWrapBComb Δ))

theorem prRightAbsM_norm {stepT : TreeTerm} (hs : TreeNorm stepT) : TreeNorm (prRightAbsM stepT) :=
  bNorm_norm (fcWrapB_norm (fcWrapB_norm hs))
    (bNorm_norm (fcMkB_norm (fcMkC_norm .leaf)) (bNorm_norm fcWrapBComb_norm .leaf))

theorem prRightAbsM_steps (stepT m : TreeTerm) :
    TreeSteps (prRightAbsM stepT ▲ m) (bNorm (fcWrapB stepT) (bNorm (fcWrapB (Δ ▲ m)) (fcMkC Δ))) :=
  (bNorm_steps (fcWrapB (fcWrapB stepT)) _ m).trans
    ((TreeSteps.appR (fcWrapB (fcWrapB stepT))
      ((bNorm_steps (fcMkB (fcMkC Δ)) (bNorm fcWrapBComb Δ) m).trans
        ((TreeSteps.appR (fcMkB (fcMkC Δ))
          ((bNorm_steps fcWrapBComb Δ m).trans (fcWrapBComb_steps (Δ ▲ m)))).trans
          (fcMkB_steps (fcMkC Δ) (fcWrapB (Δ ▲ m)))))).trans
      (fcWrapB_steps (fcWrapB stepT) (bNorm (fcWrapB (Δ ▲ m)) (fcMkC Δ))))

def prLeftAbsM (r : TreeTerm) : TreeTerm :=
  bNorm (fcWrapB forceChain) (bNorm (fcWrapB r) Δ)

theorem prLeftAbsM_steps (r m : TreeTerm) :
    TreeSteps (prLeftAbsM r ▲ m) (bNorm forceChain (bNorm r (Δ ▲ m))) :=
  (bNorm_steps (fcWrapB forceChain) (bNorm (fcWrapB r) Δ) m).trans
    ((TreeSteps.appR (fcWrapB forceChain)
      ((bNorm_steps (fcWrapB r) Δ m).trans (fcWrapB_steps r (Δ ▲ m)))).trans
      (fcWrapB_steps forceChain (bNorm r (Δ ▲ m))))

def prSuccAbsM (stepT r : TreeTerm) : TreeTerm :=
  sNorm (bNorm Δ (bNorm Δ (prRightAbsM stepT))) (prLeftAbsM r)

theorem prSuccAbsM_steps (stepT r m rest : TreeTerm) :
    TreeSteps (prSuccAbsM stepT r ▲ m ▲ rest)
      (forceChain ▲ (r ▲ (Δ ▲ m ▲ rest)) ▲ (bNorm stepT (bNorm (Δ ▲ m) (cNorm Δ rest)))) :=
  (TreeSteps.appL rest
    ((sNorm_steps (bNorm Δ (bNorm Δ (prRightAbsM stepT))) (prLeftAbsM r) m).trans
      (TreeSteps.app
        ((bNorm_steps Δ (bNorm Δ (prRightAbsM stepT)) m).trans
          (TreeSteps.appR Δ ((bNorm_steps Δ (prRightAbsM stepT) m).trans
            (TreeSteps.appR Δ (prRightAbsM_steps stepT m)))))
        (prLeftAbsM_steps r m)))).trans
    (prSuccBodyN_steps stepT r m rest)

/-- Abstract `r` from `prLeftAbsM r`: `prLeftAbsR ▲ r →* prLeftAbsM r`. -/
def prLeftAbsR : TreeTerm :=
  bNorm (fcWrapB (fcWrapB forceChain)) (bNorm (fcMkB Δ) fcWrapBComb)

theorem prLeftAbsR_norm : TreeNorm prLeftAbsR :=
  bNorm_norm (fcWrapB_norm (fcWrapB_norm forceChain_norm))
    (bNorm_norm (fcMkB_norm .leaf) fcWrapBComb_norm)

theorem prLeftAbsR_steps (r : TreeTerm) : TreeSteps (prLeftAbsR ▲ r) (prLeftAbsM r) :=
  (bNorm_steps (fcWrapB (fcWrapB forceChain)) (bNorm (fcMkB Δ) fcWrapBComb) r).trans
    ((TreeSteps.appR (fcWrapB (fcWrapB forceChain))
      ((bNorm_steps (fcMkB Δ) fcWrapBComb r).trans
        ((TreeSteps.appR (fcMkB Δ) (fcWrapBComb_steps r)).trans (fcMkB_steps Δ (fcWrapB r))))).trans
      (fcWrapB_steps (fcWrapB forceChain) (bNorm (fcWrapB r) Δ)))

def prSuccAbsMR (stepT : TreeTerm) : TreeTerm :=
  bNorm (cNorm (bNorm Δ Δ) (bNorm Δ (bNorm Δ (prRightAbsM stepT)))) prLeftAbsR

theorem prSuccAbsMR_norm {stepT : TreeTerm} (hs : TreeNorm stepT) : TreeNorm (prSuccAbsMR stepT) :=
  bNorm_norm (cNorm_norm (bNorm_norm .leaf .leaf) (bNorm_norm .leaf (bNorm_norm .leaf (prRightAbsM_norm hs)))) prLeftAbsR_norm

theorem prSuccAbsMR_steps (stepT r : TreeTerm) :
    TreeSteps (prSuccAbsMR stepT ▲ r) (prSuccAbsM stepT r) :=
  (bNorm_steps (cNorm (bNorm Δ Δ) (bNorm Δ (bNorm Δ (prRightAbsM stepT)))) prLeftAbsR r).trans
    ((TreeSteps.appR (cNorm (bNorm Δ Δ) (bNorm Δ (bNorm Δ (prRightAbsM stepT)))) (prLeftAbsR_steps r)).trans
      ((cNorm_steps (bNorm Δ Δ) (bNorm Δ (bNorm Δ (prRightAbsM stepT))) (prLeftAbsM r)).trans
        (TreeSteps.appL (bNorm Δ (bNorm Δ (prRightAbsM stepT))) (bNorm_steps Δ Δ (prLeftAbsM r)))))

/-- Clean normal-form recursion step for `primRecStrict`: dispatches on `xsT` (`[] ↦ divNorm ▲ Δ`,
`0 :: rest ↦ baseT ▲ rest`, `(m + 1) :: rest ↦ forceChain ▲ (r ▲ (m :: rest)) ▲ ...`). -/
def prStepClean (baseT stepT : TreeTerm) : TreeTerm :=
  bNorm (Δ ▲ (Δ ▲ (K_t ▲ Δ)))
    (bNorm (fcMkC (cNorm Δ divNorm))
      (bNorm (fcMkB (cNorm I_t Δ))
        (bNorm (fcMkC (cNorm Δ (K_t ▲ (K_t ▲ (bNorm K_t baseT)))))
          (bNorm (fcWrapB K_t) (bNorm (fcWrapB (fcWrapB K_t)) (prSuccAbsMR stepT))))))

theorem prStepClean_norm {baseT stepT : TreeTerm} (hb : TreeNorm baseT) (hs : TreeNorm stepT) :
    TreeNorm (prStepClean baseT stepT) :=
  bNorm_norm (.stem (.stem (.fork .leaf .leaf)))
    (bNorm_norm (fcMkC_norm (cNorm_norm .leaf divNorm_norm))
      (bNorm_norm (fcMkB_norm (cNorm_norm I_t_norm .leaf))
        (bNorm_norm (fcMkC_norm (cNorm_norm .leaf (.fork .leaf (.fork .leaf (bNorm_norm K_t_norm hb)))))
          (bNorm_norm (fcWrapB_norm K_t_norm)
            (bNorm_norm (fcWrapB_norm (fcWrapB_norm K_t_norm)) (prSuccAbsMR_norm hs))))))

def primRecStrict (baseT stepT : TreeTerm) : TreeTerm := Y2_norm (prStepClean baseT stepT)

theorem primRecStrict_norm {baseT stepT : TreeTerm} (hb : TreeNorm baseT) (hs : TreeNorm stepT) :
    TreeNorm (primRecStrict baseT stepT) :=
  Y2_norm_norm (prStepClean_norm hb hs)

theorem prStepClean_steps (baseT stepT r xsT : TreeTerm) :
    TreeSteps (prStepClean baseT stepT ▲ r ▲ xsT)
      ((Δ ▲ xsT ▲ divNorm ▲
        bNorm (cNorm (cNorm Δ (K_t ▲ (K_t ▲ (bNorm K_t baseT))))
          (bNorm K_t (bNorm (fcWrapB K_t) (prSuccAbsM stepT r)))) (cNorm I_t Δ)) ▲ Δ) := by
  have h1 : TreeSteps (prStepClean baseT stepT ▲ r)
      (cNorm (listCaseNorm divNorm
        (bNorm (cNorm (cNorm Δ (K_t ▲ (K_t ▲ (bNorm K_t baseT))))
          (bNorm K_t (bNorm (fcWrapB K_t) (prSuccAbsM stepT r)))) (cNorm I_t Δ))) Δ) :=
    (bNorm_steps (Δ ▲ (Δ ▲ (K_t ▲ Δ))) _ r).trans
      (TreeSteps.appR (Δ ▲ (Δ ▲ (K_t ▲ Δ)))
        ((bNorm_steps (fcMkC (cNorm Δ divNorm)) _ r).trans
          ((TreeSteps.appR (fcMkC (cNorm Δ divNorm))
            ((bNorm_steps (fcMkB (cNorm I_t Δ)) _ r).trans
              ((TreeSteps.appR (fcMkB (cNorm I_t Δ))
                ((bNorm_steps (fcMkC (cNorm Δ (K_t ▲ (K_t ▲ (bNorm K_t baseT))))) _ r).trans
                  ((TreeSteps.appR (fcMkC (cNorm Δ (K_t ▲ (K_t ▲ (bNorm K_t baseT)))))
                    ((bNorm_steps (fcWrapB K_t) _ r).trans
                      ((TreeSteps.appR (fcWrapB K_t)
                        ((bNorm_steps (fcWrapB (fcWrapB K_t)) (prSuccAbsMR stepT) r).trans
                          ((TreeSteps.appR (fcWrapB (fcWrapB K_t)) (prSuccAbsMR_steps stepT r)).trans
                            (fcWrapB_steps (fcWrapB K_t) (prSuccAbsM stepT r))))).trans
                        (fcWrapB_steps K_t (bNorm (fcWrapB K_t) (prSuccAbsM stepT r)))))).trans
                    (fcMkC_steps (cNorm Δ (K_t ▲ (K_t ▲ (bNorm K_t baseT)))) _)))).trans
                (fcMkB_steps (cNorm I_t Δ) _)))).trans
            (fcMkC_steps (cNorm Δ divNorm) _))))
  exact (TreeSteps.appL xsT h1).trans
    ((cNorm_steps _ Δ xsT).trans (TreeSteps.appL Δ (listCaseNorm_steps divNorm _ xsT)))

theorem primRecStrict_nil (baseT stepT : TreeTerm) :
    TreeSteps (primRecStrict baseT stepT ▲ listT []) (divNorm ▲ Δ) :=
  (Y2_norm_steps (prStepClean baseT stepT) Δ).trans
    ((prStepClean_steps baseT stepT (primRecStrict baseT stepT) Δ).trans
      (TreeSteps.appL Δ (TreeSteps.single (.leaf divNorm _))))

theorem primRecStrict_zero (baseT stepT rest : TreeTerm) :
    TreeSteps (primRecStrict baseT stepT ▲ (Δ ▲ scottT 0 ▲ rest)) (baseT ▲ rest) := by
  have h1 := (Y2_norm_steps (prStepClean baseT stepT) (Δ ▲ Δ ▲ rest)).trans
    (prStepClean_steps baseT stepT (primRecStrict baseT stepT) (Δ ▲ Δ ▲ rest))
  have h2 : TreeSteps ((Δ ▲ (Δ ▲ Δ ▲ rest) ▲ divNorm ▲
      bNorm (cNorm (cNorm Δ (K_t ▲ (K_t ▲ (bNorm K_t baseT))))
        (bNorm K_t (bNorm (fcWrapB K_t) (prSuccAbsM stepT (primRecStrict baseT stepT))))) (cNorm I_t Δ)) ▲ Δ)
      (baseT ▲ rest) :=
    (TreeSteps.appL Δ (TreeSteps.single (.fork Δ rest divNorm _))).trans
      ((TreeSteps.appL Δ (TreeSteps.appL rest
        ((bNorm_steps _ (cNorm I_t Δ) Δ).trans
          ((TreeSteps.appR _ ((cNorm_steps I_t Δ Δ).trans (TreeSteps.appL Δ (I_t_steps Δ)))).trans
            ((cNorm_steps _ _ (Δ ▲ Δ)).trans
              (TreeSteps.appL _ (cNorm_steps Δ (K_t ▲ (K_t ▲ (bNorm K_t baseT))) (Δ ▲ Δ)))))))).trans
        ((TreeSteps.appL Δ (TreeSteps.appL rest
          ((TreeSteps.single (.stem Δ (K_t ▲ (K_t ▲ (bNorm K_t baseT))) _)).trans
            ((TreeSteps.appL _ (TreeSteps.single (.leaf (K_t ▲ (bNorm K_t baseT)) _))).trans
              (TreeSteps.single (.leaf (bNorm K_t baseT) _)))))).trans
          ((TreeSteps.appL Δ (bNorm_steps K_t baseT rest)).trans
            (TreeSteps.single (.leaf (baseT ▲ rest) Δ)))))
  exact h1.trans h2

theorem primRecStrict_succ (baseT stepT rest : TreeTerm) (n : Nat) :
    TreeSteps (primRecStrict baseT stepT ▲ (Δ ▲ scottT (n + 1) ▲ rest))
      (forceChain ▲ (primRecStrict baseT stepT ▲ (Δ ▲ scottT n ▲ rest)) ▲
        (bNorm stepT (bNorm (Δ ▲ scottT n) (cNorm Δ rest)))) := by
  have h1 := (Y2_norm_steps (prStepClean baseT stepT) (Δ ▲ scottT (n + 1) ▲ rest)).trans
    (prStepClean_steps baseT stepT (primRecStrict baseT stepT) (Δ ▲ scottT (n + 1) ▲ rest))
  have h2 : TreeSteps ((Δ ▲ (Δ ▲ scottT (n + 1) ▲ rest) ▲ divNorm ▲
      bNorm (cNorm (cNorm Δ (K_t ▲ (K_t ▲ (bNorm K_t baseT))))
        (bNorm K_t (bNorm (fcWrapB K_t) (prSuccAbsM stepT (primRecStrict baseT stepT))))) (cNorm I_t Δ)) ▲ Δ)
      (forceChain ▲ (primRecStrict baseT stepT ▲ (Δ ▲ scottT n ▲ rest)) ▲
        (bNorm stepT (bNorm (Δ ▲ scottT n) (cNorm Δ rest)))) :=
    (TreeSteps.appL Δ (TreeSteps.single (.fork (scottT (n + 1)) rest divNorm _))).trans
      ((TreeSteps.appL Δ (TreeSteps.appL rest
        ((bNorm_steps _ (cNorm I_t Δ) (scottT (n + 1))).trans
          ((TreeSteps.appR _ ((cNorm_steps I_t Δ (scottT (n + 1))).trans (TreeSteps.appL Δ (I_t_steps (scottT (n + 1)))))).trans
            ((cNorm_steps _ _ (Δ ▲ scottT n ▲ Δ)).trans
              (TreeSteps.appL _ (cNorm_steps Δ (K_t ▲ (K_t ▲ (bNorm K_t baseT))) (Δ ▲ scottT n ▲ Δ)))))))).trans
        ((TreeSteps.appL Δ (TreeSteps.appL rest
          ((TreeSteps.single (.fork (scottT n) Δ (K_t ▲ (K_t ▲ (bNorm K_t baseT))) _)).trans
            ((TreeSteps.appL Δ (bNorm_steps K_t (bNorm (fcWrapB K_t) (prSuccAbsM stepT (primRecStrict baseT stepT))) (scottT n))).trans
              ((TreeSteps.single (.leaf _ Δ)).trans
                ((bNorm_steps (fcWrapB K_t) (prSuccAbsM stepT (primRecStrict baseT stepT)) (scottT n)).trans
                  (fcWrapB_steps K_t (prSuccAbsM stepT (primRecStrict baseT stepT) ▲ scottT n)))))))).trans
          ((TreeSteps.appL Δ (bNorm_steps K_t (prSuccAbsM stepT (primRecStrict baseT stepT) ▲ scottT n) rest)).trans
            ((TreeSteps.single (.leaf (prSuccAbsM stepT (primRecStrict baseT stepT) ▲ scottT n ▲ rest) Δ)).trans
              (prSuccAbsM_steps stepT (primRecStrict baseT stepT) (scottT n) rest)))))
  exact h1.trans h2

/-! #### Strict Unbounded Minimization (`muStrict`) -/

/-- Branch combiner for `muStrictLoop`:
`muBranch r k xsT ▲ w →* (Δ ▲ (w ▲ Δ) ▲ (K_t ▲ (K_t ▲ K_t)) ▲ (K_t ▲ (K_t ▲ (bNorm r Δ)))) ▲ k ▲ xsT`!
- `w = scottT 0 = Δ`: `→* k`!
- `w = scottT (w' + 1) = Δ ▲ scottT w'`: `→* r ▲ (Δ ▲ k) ▲ xsT`! -/
def muBranch (r k xsT : TreeTerm) : TreeTerm :=
  cNorm (cNorm (bNorm (cNorm (cNorm Δ (K_t ▲ (K_t ▲ K_t))) (K_t ▲ (K_t ▲ (bNorm r Δ)))) (cNorm I_t Δ)) k) xsT

theorem muBranch_steps (r k xsT w : TreeTerm) :
    TreeSteps (muBranch r k xsT ▲ w)
      ((Δ ▲ (w ▲ Δ) ▲ (K_t ▲ (K_t ▲ K_t)) ▲ (K_t ▲ (K_t ▲ (bNorm r Δ)))) ▲ k ▲ xsT) :=
  (cNorm_steps _ xsT w).trans
    (TreeSteps.appL xsT
      ((cNorm_steps _ k w).trans
        (TreeSteps.appL k
          ((bNorm_steps _ (cNorm I_t Δ) w).trans
            ((TreeSteps.appR _ ((cNorm_steps I_t Δ w).trans (TreeSteps.appL Δ (I_t_steps w)))).trans
              ((cNorm_steps _ (K_t ▲ (K_t ▲ (bNorm r Δ))) (w ▲ Δ)).trans
                (TreeSteps.appL (K_t ▲ (K_t ▲ (bNorm r Δ))) (cNorm_steps Δ (K_t ▲ (K_t ▲ K_t)) (w ▲ Δ)))))))))

theorem muBranch_zero (r k xsT : TreeTerm) : TreeSteps (muBranch r k xsT ▲ scottT 0) k :=
  (muBranch_steps r k xsT (scottT 0)).trans
    ((TreeSteps.appL xsT (TreeSteps.appL k
      ((TreeSteps.single (.stem Δ (K_t ▲ (K_t ▲ K_t)) (K_t ▲ (K_t ▲ (bNorm r Δ))))).trans
        ((TreeSteps.appL (Δ ▲ (K_t ▲ (K_t ▲ (bNorm r Δ))))
          (TreeSteps.single (.leaf (K_t ▲ K_t) (K_t ▲ (K_t ▲ (bNorm r Δ)))))).trans
          (TreeSteps.single (.leaf K_t (Δ ▲ (K_t ▲ (K_t ▲ (bNorm r Δ)))))))))).trans
      (TreeSteps.single (.leaf k xsT)))

theorem muBranch_succ (r k xsT : TreeTerm) (w' : Nat) :
    TreeSteps (muBranch r k xsT ▲ scottT (w' + 1)) (r ▲ (Δ ▲ k) ▲ xsT) :=
  (muBranch_steps r k xsT (scottT (w' + 1))).trans
    ((TreeSteps.appL xsT (TreeSteps.appL k
      ((TreeSteps.single (.fork (scottT w') Δ (K_t ▲ (K_t ▲ K_t)) (K_t ▲ (K_t ▲ (bNorm r Δ))))).trans
        ((TreeSteps.appL Δ (TreeSteps.single (.leaf (K_t ▲ (bNorm r Δ)) (scottT w')))).trans
          (TreeSteps.single (.leaf (bNorm r Δ) Δ)))))).trans
      (TreeSteps.appL xsT (bNorm_steps r Δ k)))

/-- Abstract `xsT` from `muBranch r k xsT`: `fcMkC (cNorm (muCore r) k) ▲ xsT →* muBranch r k xsT`. -/
def muCore (r : TreeTerm) : TreeTerm :=
  bNorm (cNorm (cNorm Δ (K_t ▲ (K_t ▲ K_t))) (K_t ▲ (K_t ▲ (bNorm r Δ)))) (cNorm I_t Δ)

def muCoreAbsR : TreeTerm :=
  bNorm (fcMkB (cNorm I_t Δ))
    (bNorm (fcMkC (cNorm Δ (K_t ▲ (K_t ▲ K_t))))
      (bNorm K_t (bNorm K_t (fcMkB Δ))))

theorem muCoreAbsR_norm : TreeNorm muCoreAbsR :=
  bNorm_norm (fcMkB_norm (cNorm_norm I_t_norm .leaf))
    (bNorm_norm (fcMkC_norm (cNorm_norm .leaf (.fork .leaf (.fork .leaf K_t_norm))))
      (bNorm_norm K_t_norm (bNorm_norm K_t_norm (fcMkB_norm .leaf))))

theorem muCoreAbsR_steps (r : TreeTerm) : TreeSteps (muCoreAbsR ▲ r) (muCore r) :=
  (bNorm_steps (fcMkB (cNorm I_t Δ)) _ r).trans
    ((TreeSteps.appR (fcMkB (cNorm I_t Δ))
      ((bNorm_steps (fcMkC (cNorm Δ (K_t ▲ (K_t ▲ K_t)))) _ r).trans
        ((TreeSteps.appR (fcMkC (cNorm Δ (K_t ▲ (K_t ▲ K_t))))
          ((bNorm_steps K_t _ r).trans
            (TreeSteps.appR K_t
              ((bNorm_steps K_t (fcMkB Δ) r).trans (TreeSteps.appR K_t (fcMkB_steps Δ r)))))).trans
          (fcMkC_steps (cNorm Δ (K_t ▲ (K_t ▲ K_t))) (K_t ▲ (K_t ▲ (bNorm r Δ))))))).trans
      (fcMkB_steps (cNorm I_t Δ) _))

/-- `fcMkCComb ▲ f →* fcMkC f = bNorm (cNorm (bNorm Δ Δ) f) K_t`. -/
def fcMkCComb : TreeTerm := bNorm (fcMkB K_t) (fcMkC (bNorm Δ Δ))

theorem fcMkCComb_norm : TreeNorm fcMkCComb :=
  bNorm_norm (fcMkB_norm K_t_norm) (fcMkC_norm (bNorm_norm .leaf .leaf))

theorem fcMkCComb_steps (f : TreeTerm) : TreeSteps (fcMkCComb ▲ f) (fcMkC f) :=
  (bNorm_steps (fcMkB K_t) (fcMkC (bNorm Δ Δ)) f).trans
    ((TreeSteps.appR (fcMkB K_t) (fcMkC_steps (bNorm Δ Δ) f)).trans (fcMkB_steps K_t _))

/-- `muAofK fT ▲ k ▲ xsT →* forceChain ▲ (fT ▲ (Δ ▲ k ▲ xsT))`. -/
def muAofK (fT : TreeTerm) : TreeTerm :=
  bNorm (fcWrapB forceChain) (bNorm (fcWrapB fT) Δ)

theorem muAofK_norm {fT : TreeTerm} (hf : TreeNorm fT) : TreeNorm (muAofK fT) :=
  bNorm_norm (fcWrapB_norm forceChain_norm) (bNorm_norm (fcWrapB_norm hf) .leaf)

theorem muAofK_steps (fT k xsT : TreeTerm) :
    TreeSteps (muAofK fT ▲ k ▲ xsT) (forceChain ▲ (fT ▲ (Δ ▲ k ▲ xsT))) :=
  (TreeSteps.appL xsT
    ((bNorm_steps (fcWrapB forceChain) (bNorm (fcWrapB fT) Δ) k).trans
      ((TreeSteps.appR (fcWrapB forceChain)
        ((bNorm_steps (fcWrapB fT) Δ k).trans (fcWrapB_steps fT (Δ ▲ k)))).trans
        (fcWrapB_steps forceChain (bNorm fT (Δ ▲ k)))))).trans
    ((bNorm_steps forceChain (bNorm fT (Δ ▲ k)) xsT).trans
      (TreeSteps.appR forceChain (bNorm_steps fT (Δ ▲ k) xsT)))

def muStepClean (fT : TreeTerm) : TreeTerm :=
  bNorm (Δ ▲ (Δ ▲ muAofK fT))
    (bNorm (fcWrapB Δ)
      (bNorm (fcWrapB Δ)
        (bNorm (fcWrapB fcMkCComb) (bNorm fcMkCComb muCoreAbsR))))

theorem muStepClean_norm {fT : TreeTerm} (hf : TreeNorm fT) : TreeNorm (muStepClean fT) :=
  bNorm_norm (.stem (.stem (muAofK_norm hf)))
    (bNorm_norm (fcWrapB_norm .leaf)
      (bNorm_norm (fcWrapB_norm .leaf)
        (bNorm_norm (fcWrapB_norm fcMkCComb_norm) (bNorm_norm fcMkCComb_norm muCoreAbsR_norm))))

theorem muStepClean_steps (fT r k xsT : TreeTerm) :
    TreeSteps (muStepClean fT ▲ r ▲ k ▲ xsT)
      (forceChain ▲ (fT ▲ (Δ ▲ k ▲ xsT)) ▲ muBranch r k xsT) := by
  have h1 : TreeSteps (muStepClean fT ▲ r)
      (sNorm (bNorm Δ (bNorm Δ (bNorm fcMkCComb (fcMkC (muCore r))))) (muAofK fT)) :=
    (bNorm_steps (Δ ▲ (Δ ▲ muAofK fT)) _ r).trans
      (TreeSteps.appR (Δ ▲ (Δ ▲ muAofK fT))
        ((bNorm_steps (fcWrapB Δ) _ r).trans
          ((TreeSteps.appR (fcWrapB Δ)
            ((bNorm_steps (fcWrapB Δ) _ r).trans
              ((TreeSteps.appR (fcWrapB Δ)
                ((bNorm_steps (fcWrapB fcMkCComb) (bNorm fcMkCComb muCoreAbsR) r).trans
                  ((TreeSteps.appR (fcWrapB fcMkCComb)
                    ((bNorm_steps fcMkCComb muCoreAbsR r).trans
                      ((TreeSteps.appR fcMkCComb (muCoreAbsR_steps r)).trans (fcMkCComb_steps (muCore r))))).trans
                    (fcWrapB_steps fcMkCComb (fcMkC (muCore r)))))).trans
                (fcWrapB_steps Δ _)))).trans
            (fcWrapB_steps Δ _))))
  have h2 : TreeSteps (sNorm (bNorm Δ (bNorm Δ (bNorm fcMkCComb (fcMkC (muCore r))))) (muAofK fT) ▲ k)
      (sNorm (muAofK fT ▲ k) (fcMkC (cNorm (muCore r) k))) :=
    (sNorm_steps _ (muAofK fT) k).trans
      (TreeSteps.appL (muAofK fT ▲ k)
        ((bNorm_steps Δ _ k).trans
          (TreeSteps.appR Δ
            ((bNorm_steps Δ (bNorm fcMkCComb (fcMkC (muCore r))) k).trans
              (TreeSteps.appR Δ
                ((bNorm_steps fcMkCComb (fcMkC (muCore r)) k).trans
                  ((TreeSteps.appR fcMkCComb (fcMkC_steps (muCore r) k)).trans
                    (fcMkCComb_steps (cNorm (muCore r) k)))))))))
  have h3 : TreeSteps (sNorm (muAofK fT ▲ k) (fcMkC (cNorm (muCore r) k)) ▲ xsT)
      (forceChain ▲ (fT ▲ (Δ ▲ k ▲ xsT)) ▲ muBranch r k xsT) :=
    (sNorm_steps (muAofK fT ▲ k) (fcMkC (cNorm (muCore r) k)) xsT).trans
      (TreeSteps.app (muAofK_steps fT k xsT) (fcMkC_steps (cNorm (muCore r) k) xsT))
  exact (TreeSteps.appL xsT ((TreeSteps.appL k h1).trans h2)).trans h3

/-- Normal-form strict minimization loop `muStrictLoop fT := Y2_norm (muStepClean fT)`. -/
def muStrictLoop (fT : TreeTerm) : TreeTerm := Y2_norm (muStepClean fT)

theorem muStrictLoop_norm {fT : TreeTerm} (hf : TreeNorm fT) : TreeNorm (muStrictLoop fT) :=
  Y2_norm_norm (muStepClean_norm hf)

theorem muStrictLoop_unfold (fT k xsT : TreeTerm) :
    TreeSteps (muStrictLoop fT ▲ k ▲ xsT)
      (forceChain ▲ (fT ▲ (Δ ▲ k ▲ xsT)) ▲ muBranch (muStrictLoop fT) k xsT) :=
  (TreeSteps.appL xsT (Y2_norm_steps (muStepClean fT) k)).trans
    (muStepClean_steps fT (muStrictLoop fT) k xsT)

/-- Normal-form strict minimization `muStrict fT := wait2 (muStrictLoop fT) Δ`. -/
def muStrict (fT : TreeTerm) : TreeTerm := wait2 (muStrictLoop fT) Δ

theorem muStrict_norm {fT : TreeTerm} (hf : TreeNorm fT) : TreeNorm (muStrict fT) :=
  wait2_norm (muStrictLoop_norm hf) .leaf

theorem muStrict_steps (fT xsT : TreeTerm) :
    TreeSteps (muStrict fT ▲ xsT) (muStrictLoop fT ▲ scottT 0 ▲ xsT) :=
  wait2_steps (muStrictLoop fT) Δ xsT

/-! #### The Strict Normal-Program Compiler `compileMuStrict` & Two-Way Adequacy (`compileMuStrict_iff`) -/

mutual
  /-- Strict, normal-program compiler `compileMuStrict : MuRec → TreeTerm` (every compiled tree
  is `TreeNorm` by `compileMuStrict_norm` and reaches a chain iff `MuEval` holds). -/
  def compileMuStrict : MuRec → TreeTerm
    | .zero => zeroStrict
    | .succ => succStrict
    | .proj i => projStrict i
    | .comp f gs => cNorm (compileMuStrictList gs) (compileMuStrict f)
    | .primRec base step => primRecStrict (compileMuStrict base) (compileMuStrict step)
    | .mu f => muStrict (compileMuStrict f)

  /-- Strict, normal-program continuation-passing list compiler for `.comp`. -/
  def compileMuStrictList : List MuRec → TreeTerm
    | [] => K_t ▲ (cNorm I_t Δ)
    | g :: gs => compConsNorm (compileMuStrict g) (compileMuStrictList gs)
end

mutual
  /-- **`compileMuStrict_norm`**: EVERY compiled μ-recursive function is a **normal program**
  (`TreeNorm`, following Jay's normal-form program requirement, book pp. 8, 43–48). -/
  theorem compileMuStrict_norm : ∀ f : MuRec, TreeNorm (compileMuStrict f)
    | .zero => zeroStrict_norm
    | .succ => succStrict_norm
    | .proj i => projStrict_norm i
    | .comp f gs => cNorm_norm (compileMuStrictList_norm gs) (compileMuStrict_norm f)
    | .primRec base step => primRecStrict_norm (compileMuStrict_norm base) (compileMuStrict_norm step)
    | .mu f => muStrict_norm (compileMuStrict_norm f)

  theorem compileMuStrictList_norm : ∀ gs : List MuRec, TreeNorm (compileMuStrictList gs)
    | [] => .fork .leaf (cNorm_norm I_t_norm .leaf)
    | g :: gs => compConsNorm_norm (compileMuStrict_norm g) (compileMuStrictList_norm gs)
end

/-- Forward helper for `muStrictLoop`. -/
theorem muStrictLoop_sound {fT xsT : TreeTerm} :
    ∀ (d k : Nat),
      (∀ j, k ≤ j → j < k + d → ∃ w, TreeSteps (fT ▲ (Δ ▲ scottT j ▲ xsT)) (scottT (w + 1))) →
      TreeSteps (fT ▲ (Δ ▲ scottT (k + d) ▲ xsT)) (scottT 0) →
      TreeSteps (muStrictLoop fT ▲ scottT k ▲ xsT) (scottT (k + d)) := by
  intro d
  induction d with
  | zero =>
    intro k _ hzero
    exact (muStrictLoop_unfold fT (scottT k) xsT).trans
      ((TreeSteps.appL (muBranch (muStrictLoop fT) (scottT k) xsT)
        (TreeSteps.appR forceChain hzero)).trans
        ((forceChain_spec 0 (muBranch (muStrictLoop fT) (scottT k) xsT)).trans
          (muBranch_zero (muStrictLoop fT) (scottT k) xsT)))
  | succ d ih =>
    intro k hpos hzero
    obtain ⟨w, hw⟩ := hpos k (Nat.le_refl k) (by omega)
    have hstep1 : TreeSteps (muStrictLoop fT ▲ scottT k ▲ xsT)
        (muStrictLoop fT ▲ scottT (k + 1) ▲ xsT) :=
      (muStrictLoop_unfold fT (scottT k) xsT).trans
        ((TreeSteps.appL (muBranch (muStrictLoop fT) (scottT k) xsT)
          (TreeSteps.appR forceChain hw)).trans
          ((forceChain_spec (w + 1) (muBranch (muStrictLoop fT) (scottT k) xsT)).trans
            (muBranch_succ (muStrictLoop fT) (scottT k) xsT w)))
    have heq : k + (d + 1) = (k + 1) + d := by omega
    rw [heq] at hzero ⊢
    exact hstep1.trans (ih (k + 1) (fun j hj1 hj2 => hpos j (by omega) (by omega)) hzero)

theorem muBranch_norm {r k xsT : TreeTerm} (hr : TreeNorm r) (hk : TreeNorm k) (hxs : TreeNorm xsT) :
    TreeNorm (muBranch r k xsT) :=
  cNorm_norm (cNorm_norm (bNorm_norm
    (cNorm_norm (cNorm_norm .leaf (.fork .leaf (.fork .leaf K_t_norm)))
      (.fork .leaf (.fork .leaf (bNorm_norm hr .leaf))))
    (cNorm_norm I_t_norm .leaf)) hk) hxs

theorem listT_scottT_norm : ∀ xs : List Nat, TreeNorm (listT (xs.map scottT))
  | [] => .leaf
  | x :: xs => .fork (scottT_norm x) (listT_scottT_norm xs)

/-- Backward helper for `muStrictLoop` via strong induction on `treedevN` fuel `N`:
if `treedevN N (muStrictLoop fT ▲ scottT k ▲ xsT) = scottT v` with `TreeNorm fT` and `TreeNorm xsT`,
then `k ≤ v`, `fT ▲ (Δ ▲ scottT v ▲ xsT) ≃ scottT 0`, and there is a constructive witness function
`w : Nat → Nat` such that for every `j ∈ [k, v)`, `fT ▲ (Δ ▲ scottT j ▲ xsT) ≃ scottT (w j + 1)`! -/
theorem muStrictLoop_treedevN_inv {fT : TreeTerm} (hfT : TreeNorm fT) :
    ∀ (B N k v : Nat) (xsT : TreeTerm), TreeNorm xsT → N ≤ B →
      treedevN N (muStrictLoop fT ▲ scottT k ▲ xsT) = scottT v →
      k ≤ v ∧
      TreeConv (fT ▲ (Δ ▲ scottT v ▲ xsT)) (scottT 0) ∧
      ∃ w : Nat → Nat, ∀ j, k ≤ j → j < v →
        TreeConv (fT ▲ (Δ ▲ scottT j ▲ xsT)) (scottT (w j + 1)) := by
  intro B
  induction B with
  | zero =>
    intro N k v xsT _ hle hdev
    have h0 : N = 0 := by omega
    subst h0
    simp only [treedevN] at hdev
    have hnot : ¬ TreeNorm (muStrictLoop fT ▲ scottT k ▲ xsT) := by intro h; cases h
    exact False.elim (hnot (hdev ▸ scottT_norm v))
  | succ B ih =>
    intro N k v xsT hxs hle hdev
    have hunf := treedevN_of_steps (muStrictLoop_unfold fT (scottT k) xsT) (scottT_norm v) hdev
    obtain ⟨w, hfw, N', hlt, b', hb', hM'⟩ :=
      forceChain_treedevN_inv N N (fT ▲ (Δ ▲ scottT k ▲ xsT))
        (muBranch (muStrictLoop fT) (scottT k) xsT) (scottT v) (scottT_norm v) (Nat.le_refl N) hunf
    have hb_eq : b' = muBranch (muStrictLoop fT) (scottT k) xsT :=
      treeSteps_norm_eq (muBranch_norm (muStrictLoop_norm hfT) (scottT_norm k) hxs) hb'
    subst hb_eq
    cases w with
    | zero =>
      have hconv : TreeConv (scottT k) (scottT v) :=
        (treeConv_of_steps (muBranch_zero (muStrictLoop fT) (scottT k) xsT)).symm.trans
          (hM' ▸ treeConv_of_steps (treedevN_steps N' (muBranch (muStrictLoop fT) (scottT k) xsT ▲ scottT 0)))
      have hkv : k = v := scottT_conv_inj hconv
      subst hkv
      exact ⟨Nat.le_refl k, hfw, ⟨fun _ => 0, fun j h1 h2 => False.elim (by omega)⟩⟩
    | succ w' =>
      have hM'' : treedevN N' (muStrictLoop fT ▲ scottT (k + 1) ▲ xsT) = scottT v :=
        treedevN_of_steps (muBranch_succ (muStrictLoop fT) (scottT k) xsT w') (scottT_norm v) hM'
      obtain ⟨hle', hv0, wRest, hwRest⟩ := ih N' (k + 1) v xsT hxs (by omega) hM''
      refine ⟨by omega, hv0, ⟨fun j => if j = k then w' else wRest j, fun j hj1 hj2 => ?_⟩⟩
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte]; exact hfw
      · simp only [hjk, ↓reduceIte]; exact hwRest j (by omega) hj2

mutual
  /-- Forward soundness of `compileMuStrict`. -/
  theorem compileMuStrict_sound {f : MuRec} {xs : List Nat} {v : Nat} :
      MuEval f xs v → TreeSteps (compileMuStrict f ▲ listT (xs.map scottT)) (scottT v)
    | .zero xs =>
      TreeSteps.single (.leaf Δ (listT (xs.map scottT)))
    | .succ n xs =>
      succStrict_cons (scottT n) (xs.map scottT)
    | .proj i xs =>
      projStrict_spec i xs
    | .comp (f := f) (gs := gs) (xs := xs) hgs hf =>
      (cNorm_steps (compileMuStrictList gs) (compileMuStrict f) (listT (xs.map scottT))).trans
        ((compileMuStrictList_sound hgs (compileMuStrict f)).trans (compileMuStrict_sound hf))
    | .primRec_zero (base := base) (step := step) (xs := xs) hb =>
      (primRecStrict_zero (compileMuStrict base) (compileMuStrict step) (listT (xs.map scottT))).trans
        (compileMuStrict_sound hb)
    | .primRec_succ (base := base) (step := step) (n := n) (xs := xs) (r := r) hr hs =>
      (primRecStrict_succ (compileMuStrict base) (compileMuStrict step) (listT (xs.map scottT)) n).trans
        ((TreeSteps.appL _ (TreeSteps.appR forceChain (compileMuStrict_sound hr))).trans
          ((forceChain_spec r _).trans
            ((bNorm_steps (compileMuStrict step) _ (scottT r)).trans
              ((TreeSteps.appR (compileMuStrict step)
                ((bNorm_steps (Δ ▲ scottT n) (cNorm Δ (listT (xs.map scottT))) (scottT r)).trans
                  (TreeSteps.appR (Δ ▲ scottT n) (cNorm_steps Δ (listT (xs.map scottT)) (scottT r))))).trans
                (compileMuStrict_sound hs)))))
    | .mu (f := f) (xs := xs) (m := m) (w := w) hpos hzero => by
      have hloop := muStrictLoop_sound (fT := compileMuStrict f) (xsT := listT (xs.map scottT)) m 0
        (fun j _ hj => ⟨w j, compileMuStrict_sound (hpos j (by simpa [Nat.zero_add] using hj))⟩)
        (by simpa [Nat.zero_add, listT] using compileMuStrict_sound hzero)
      exact (muStrict_steps (compileMuStrict f) (listT (xs.map scottT))).trans
        (by simpa [Nat.zero_add] using hloop)

  theorem compileMuStrictList_sound {gs : List MuRec} {xs vs : List Nat} :
      MuEvalList gs xs vs → ∀ k : TreeTerm,
      TreeSteps (compileMuStrictList gs ▲ listT (xs.map scottT) ▲ k) (k ▲ listT (vs.map scottT))
    | .nil xs, k =>
      (TreeSteps.appL k (TreeSteps.single (.leaf (cNorm I_t Δ) (listT (xs.map scottT))))).trans
        ((cNorm_steps I_t Δ k).trans (TreeSteps.appL Δ (I_t_steps k)))
    | .cons (g := g) (gs := gs) (xs := xs) (v := v) hg hgs, k =>
      (compConsNorm_steps (compileMuStrict g) (compileMuStrictList gs) (listT (xs.map scottT)) k).trans
        ((TreeSteps.appL _ (TreeSteps.appR forceChain (compileMuStrict_sound hg))).trans
          ((forceChain_spec v _).trans
            ((bNorm_steps (compileMuStrictList gs ▲ listT (xs.map scottT)) (bNorm (fcWrapB k) Δ) (scottT v)).trans
              ((TreeSteps.appR (compileMuStrictList gs ▲ listT (xs.map scottT))
                ((bNorm_steps (fcWrapB k) Δ (scottT v)).trans (fcWrapB_steps k (Δ ▲ scottT v)))).trans
                ((compileMuStrictList_sound hgs (bNorm k (Δ ▲ scottT v))).trans
                  (bNorm_steps k (Δ ▲ scottT v) _))))))
end

mutual
  /-- Backward completeness of `compileMuStrict`: every chain-numeral value reached by
  `compileMuStrict f` comes from `MuEval f xs v`. -/
  theorem compileMuStrict_complete : ∀ (f : MuRec) (xs : List Nat) (v : Nat),
      TreeConv (compileMuStrict f ▲ listT (xs.map scottT)) (scottT v) → MuEval f xs v
    | .zero, xs, v, hc => by
      have hv : 0 = v := scottT_conv_inj
        ((treeConv_of_steps (TreeSteps.single (.leaf Δ (listT (xs.map scottT))))).symm.trans hc)
      subst hv
      exact .zero xs
    | .succ, xs, v, hc => by
      cases xs with
      | nil =>
        have hwn : TreeWN (divNorm ▲ Δ) :=
          (treeWN_conv_invariant ((treeConv_of_steps succStrict_nil).symm.trans hc)).mpr
            ⟨scottT v, .refl _, scottT_norm v⟩
        exact False.elim (divNorm_app_not_WN Δ hwn)
      | cons n rest =>
        have hv : n + 1 = v := scottT_conv_inj
          ((treeConv_of_steps (succStrict_cons (scottT n) (rest.map scottT))).symm.trans hc)
        subst hv
        exact .succ n rest
    | .proj i, xs, v, hc => by
      have hv : xs.getD i 0 = v := scottT_conv_inj
        ((treeConv_of_steps (projStrict_spec i xs)).symm.trans hc)
      subst hv
      exact .proj i xs
    | .comp f gs, xs, v, hc => by
      have hc' : TreeConv (compileMuStrictList gs ▲ listT (xs.map scottT) ▲ compileMuStrict f) (scottT v) :=
        (treeConv_of_steps (cNorm_steps (compileMuStrictList gs) (compileMuStrict f) (listT (xs.map scottT)))).symm.trans hc
      obtain ⟨vs, hgs, hf⟩ := compileMuStrictList_complete gs xs (compileMuStrict f) (scottT v) (scottT_norm v) hc'
      exact .comp hgs (compileMuStrict_complete f vs v hf)
    | .primRec base step, xs, v, hc => by
      cases xs with
      | nil =>
        have hwn : TreeWN (divNorm ▲ Δ) :=
          (treeWN_conv_invariant ((treeConv_of_steps (primRecStrict_nil (compileMuStrict base) (compileMuStrict step))).symm.trans hc)).mpr
            ⟨scottT v, .refl _, scottT_norm v⟩
        exact False.elim (divNorm_app_not_WN Δ hwn)
      | cons n rest =>
        induction n generalizing v with
        | zero =>
          have hb : TreeConv (compileMuStrict base ▲ listT (rest.map scottT)) (scottT v) :=
            (treeConv_of_steps (primRecStrict_zero (compileMuStrict base) (compileMuStrict step) (listT (rest.map scottT)))).symm.trans hc
          exact .primRec_zero (compileMuStrict_complete base rest v hb)
        | succ n ih =>
          have hstep : TreeConv
              (forceChain ▲ (primRecStrict (compileMuStrict base) (compileMuStrict step) ▲ (Δ ▲ scottT n ▲ listT (rest.map scottT))) ▲
                (bNorm (compileMuStrict step) (bNorm (Δ ▲ scottT n) (cNorm Δ (listT (rest.map scottT)))))) (scottT v) :=
            (treeConv_of_steps (primRecStrict_succ (compileMuStrict base) (compileMuStrict step) (listT (rest.map scottT)) n)).symm.trans hc
          obtain ⟨r, hr, hs⟩ := forceChain_conv_norm_inv (scottT_norm v) hstep
          have hr_eval : MuEval (.primRec base step) (n :: rest) r := ih r hr
          have hs' : TreeConv (compileMuStrict step ▲ listT ((n :: r :: rest).map scottT)) (scottT v) :=
            (treeConv_of_steps ((bNorm_steps (compileMuStrict step) _ (scottT r)).trans
              (TreeSteps.appR (compileMuStrict step)
                ((bNorm_steps (Δ ▲ scottT n) (cNorm Δ (listT (rest.map scottT))) (scottT r)).trans
                  (TreeSteps.appR (Δ ▲ scottT n) (cNorm_steps Δ (listT (rest.map scottT)) (scottT r))))))).symm.trans hs
          exact .primRec_succ hr_eval (compileMuStrict_complete step (n :: r :: rest) v hs')
    | .mu f, xs, v, hc => by
      have hc' : TreeConv (muStrictLoop (compileMuStrict f) ▲ scottT 0 ▲ listT (xs.map scottT)) (scottT v) :=
        (treeConv_of_steps (muStrict_steps (compileMuStrict f) (listT (xs.map scottT)))).symm.trans hc
      obtain ⟨N, hN⟩ := treeConv_to_treedevN hc' (scottT_norm v)
      obtain ⟨_, hv0, w, hw⟩ := muStrictLoop_treedevN_inv (compileMuStrict_norm f) N N 0 v
        (listT (xs.map scottT)) (listT_scottT_norm xs) (Nat.le_refl N) hN
      exact .mu (w := w)
        (fun j hj => compileMuStrict_complete f (j :: xs) (w j + 1) (hw j (Nat.zero_le j) hj))
        (compileMuStrict_complete f (v :: xs) 0 hv0)

  theorem compileMuStrictList_complete : ∀ (gs : List MuRec) (xs : List Nat) (k M : TreeTerm),
      TreeNorm M →
      TreeConv (compileMuStrictList gs ▲ listT (xs.map scottT) ▲ k) M →
      ∃ vs : List Nat, MuEvalList gs xs vs ∧ TreeConv (k ▲ listT (vs.map scottT)) M
    | [], xs, k, M, _, hc => by
      refine ⟨[], .nil xs, ?_⟩
      exact (treeConv_of_steps ((TreeSteps.appL k (TreeSteps.single (.leaf (cNorm I_t Δ) (listT (xs.map scottT))))).trans
        ((cNorm_steps I_t Δ k).trans (TreeSteps.appL Δ (I_t_steps k))))).symm.trans hc
    | g :: gs, xs, k, M, hM, hc => by
      have hc' : TreeConv (forceChain ▲ (compileMuStrict g ▲ listT (xs.map scottT)) ▲
          (bNorm (compileMuStrictList gs ▲ listT (xs.map scottT)) (bNorm (fcWrapB k) Δ))) M :=
        (treeConv_of_steps (compConsNorm_steps (compileMuStrict g) (compileMuStrictList gs) (listT (xs.map scottT)) k)).symm.trans hc
      obtain ⟨v, hv, hk⟩ := forceChain_conv_norm_inv hM hc'
      have hk' : TreeConv (compileMuStrictList gs ▲ listT (xs.map scottT) ▲ bNorm k (Δ ▲ scottT v)) M :=
        (treeConv_of_steps ((bNorm_steps (compileMuStrictList gs ▲ listT (xs.map scottT)) (bNorm (fcWrapB k) Δ) (scottT v)).trans
          (TreeSteps.appR (compileMuStrictList gs ▲ listT (xs.map scottT))
            ((bNorm_steps (fcWrapB k) Δ (scottT v)).trans (fcWrapB_steps k (Δ ▲ scottT v)))))).symm.trans hk
      obtain ⟨vs, hgs, hfin⟩ := compileMuStrictList_complete gs xs (bNorm k (Δ ▲ scottT v)) M hM hk'
      refine ⟨v :: vs, .cons (compileMuStrict_complete g xs v hv) hgs, ?_⟩
      exact (treeConv_of_steps (bNorm_steps k (Δ ▲ scottT v) (listT (vs.map scottT)))).symm.trans hfin
end

/-- **Two-Way Strict Chain Adequacy (`compileMuStrict_iff`)**:
for every `MuRec` function `f`, input list `xs`, and output `v`:
`TreeConv (compileMuStrict f ▲ listT (xs.map scottT)) (scottT v) ↔ MuEval f xs v`
(normality of `compileMuStrict f` is proved separately in `compileMuStrict_norm`; full
`TreeWN` characterization `wn_iff_defined` is proved in `Ski/TreeReductionMuRec.lean`). -/
theorem compileMuStrict_iff (f : MuRec) (xs : List Nat) (v : Nat) :
    TreeConv (compileMuStrict f ▲ listT (xs.map scottT)) (scottT v) ↔ MuEval f xs v :=
  ⟨compileMuStrict_complete f xs v, fun h => treeConv_of_steps (compileMuStrict_sound h)⟩

end StrictNormalAdequacy

end TreeTheorem77
