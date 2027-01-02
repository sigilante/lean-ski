import Ski.TreeMinSizes

/-!
# Code-Level Diagonal Fixed Points & Internal Scott–Curry on Quotations in Tree Calculus (`Δ`) and `{S, F}`

Extending `Ski/TreeComputability.lean` (live-term internal no-decider theorems), `Ski/TreeIntensional.lean`
(`astTree`, `quoteTree`, `evalTree`), and `Ski/SFReify.lean` (`astSF`, `mkAstAppComb`, `evalSF`; see
Barry Jay's Coq formalizations at `https://github.com/barry-jay-personal/tree-calculus` for B. Jay,
*Reflective Programs in Tree Calculus* (2020–2021), as well as
`https://github.com/Barry-Jay/Tree-calculus` (2019), `https://github.com/Barry-Jay/SF` (2015), and
B. Jay & T. Given-Wilson, J. Symbolic Logic 76(3) (2011), 807–826), this module formalizes the
strictly stronger **code-level** (quoted-input) diagonal fixed-point and internal Scott–Curry
theorems for BOTH `{Δ}` and `{S, F}`, all strictly constructive (`∅` / `{propext}` /
`{propext, Quot.sound}` only, zero `Classical.choice`, zero `Classical.em`, zero `native_decide`):

## Part 1 — Code-Level Diagonalization & Scott–Curry on Quotations in Tree Calculus (`Δ`)
- **`tree_code_fp_steps`** & **`tree_code_fp`** (zero axioms; Kleene second-recursion-theorem form
  on `astTree`): for every closed `g : TreeTerm`, there exists `t : TreeTerm` (`t := h ▲ astTree h`)
  such that `TreeSteps t (g ▲ astTree t)` (hence `TreeConv t (g ▲ astTree t)`).
- **`tree_no_internal_decider_on_codes`** (zero axioms): for any non-trivial `TreeConv`-invariant
  predicate `P : TreeTerm → Prop`, no closed `D : TreeTerm`, given the **quotation `astTree t`**,
  answers `trueT` when `P t` and `falseT` when `¬ P t`.
- **`tree_live_to_code_decider`**: any live-term decider `D` yields a code-level decider
  `B_t ▲ D ▲ evalTree`, so `tree_no_internal_decider_on_codes` strictly implies the live-term form.
- **Corollaries**: `tree_wn_no_internal_decider_on_codes`, `tree_conv_no_internal_decider_on_codes`,
  `tree_binary_conv_no_internal_decider_on_codes`, and the non-trivial live-term separator
  impossibility **`tree_no_internal_sn_vs_not_wn_separator`** (no closed `TreeTerm` answers `trueT`
  on every `TreeSN` tree and `falseT` on every `¬ TreeWN` tree).

## Part 2 — Code-Level Diagonalization & Scott–Curry on Quotations in `{S, F}`
- **`reQuoteSF`** (`reQuoteSF_spec`, zero axioms): closed `{S, F}` re-quoter satisfying
  `SFSteps (reQuoteSF ⋆ astSF M) (astSF (astSF M))` for EVERY `M : SFTerm` (normal or not,
  bypassing the fact that `astSF M` is not normal).
- **`sf_code_fp_steps`** & **`sf_code_fp`** (zero axioms): for every closed `g : SFTerm`, there
  exists `t : SFTerm` such that `SFSteps t (g ⋆ astSF t)` (hence `SFConv t (g ⋆ astSF t)`).
- **`sf_no_internal_decider_on_codes`** (zero axioms), **`sf_live_to_code_decider`**,
  **`sf_wn_no_internal_decider_on_codes`**, **`sf_conv_no_internal_decider_on_codes`**,
  **`sf_binary_conv_no_internal_decider_on_codes`**, and **`sf_no_internal_sn_vs_not_wn_separator`**.
-/

set_option autoImplicit false

namespace IntensionalCodeDiagonal

open TreeCalc TreeIntensional TreeDynamics TreeAtlas SFReify SFConfluence SFBasis
open SFTreeThresholds SFAtlas7 TreeComputability

/-! ## Part 1: Code-Level Diagonalization & Scott–Curry on Quotations in Tree Calculus (`Δ`) -/

section TreeCodeDiagonal

/-- Code-level diagonalizer `treeCodeDiag g ▲ q →* g ▲ (Δ ▲ q ▲ (quoteTree ▲ q))`. -/
def treeCodeDiag (g : TreeTerm) : TreeTerm :=
  B_t ▲ g ▲ (S_t ▲ Δ ▲ quoteTree)

theorem treeCodeDiag_steps (g q : TreeTerm) :
    TreeSteps (treeCodeDiag g ▲ q) (g ▲ (Δ ▲ q ▲ (quoteTree ▲ q))) :=
  (B_t_steps g (S_t ▲ Δ ▲ quoteTree) q).trans
    (TreeSteps.appR g (S_t_steps Δ quoteTree q))

/-- **Code-Level Diagonal Fixed-Point Theorem in `{Δ}` (`tree_code_fp_steps`)**:
for every closed `g : TreeTerm`, `t := treeCodeDiag g ▲ astTree (treeCodeDiag g)` satisfies
`TreeSteps t (g ▲ astTree t)` (zero axioms; works because `astTree h` is always normal). -/
theorem tree_code_fp_steps (g : TreeTerm) :
    ∃ t : TreeTerm, TreeSteps t (g ▲ astTree t) := by
  let h := treeCodeDiag g
  refine ⟨h ▲ astTree h, ?_⟩
  exact (treeCodeDiag_steps g (astTree h)).trans
    (TreeSteps.appR g (TreeSteps.appR (Δ ▲ astTree h) (quoteTree_spec (astTree_norm h))))

theorem tree_code_fp (g : TreeTerm) :
    ∃ t : TreeTerm, TreeConv t (g ▲ astTree t) := by
  obtain ⟨t, ht⟩ := tree_code_fp_steps g
  exact ⟨t, treeConv_of_steps ht⟩

/-- **Internal Scott–Curry Theorem on Quotations in Tree Calculus (`tree_no_internal_decider_on_codes`)**:
for any non-trivial `TreeConv`-invariant predicate `P : TreeTerm → Prop`, no closed `D : TreeTerm`,
given the quotation `astTree t`, answers `trueT` when `P t` and `falseT` when `¬ P t`
(zero axioms, zero `Classical.em`). -/
theorem tree_no_internal_decider_on_codes {P : TreeTerm → Prop}
    (hinv : ∀ x y : TreeTerm, TreeConv x y → (P x ↔ P y))
    (hpos : ∃ a : TreeTerm, P a) (hneg : ∃ b : TreeTerm, ¬ P b) :
    ¬ ∃ D : TreeTerm, ∀ t : TreeTerm,
      (P t → TreeConv (D ▲ astTree t) trueT) ∧ (¬ P t → TreeConv (D ▲ astTree t) falseT) := by
  rintro ⟨D, hD⟩
  obtain ⟨a, ha⟩ := hpos
  obtain ⟨b, hb⟩ := hneg
  obtain ⟨t, ht⟩ := tree_code_fp (treeDiagFlip D b a)
  have htu : TreeConv t (D ▲ astTree t ▲ b ▲ a) :=
    ht.trans (treeConv_of_steps (treeDiagFlip_steps D b a (astTree t)))
  have hnotPt : ¬ P t := by
    intro hPt
    have h1 : TreeConv t (trueT ▲ b ▲ a) :=
      htu.trans (TreeConv.app (TreeConv.app ((hD t).1 hPt) (.refl b)) (.refl a))
    have htb : TreeConv t b := h1.trans (treeConv_of_steps (trueT_steps b a))
    exact hb ((hinv t b htb).mp hPt)
  have h2 : TreeConv t (falseT ▲ b ▲ a) :=
    htu.trans (TreeConv.app (TreeConv.app ((hD t).2 hnotPt) (.refl b)) (.refl a))
  have hta : TreeConv t a := h2.trans (treeConv_of_steps (falseT_steps b a))
  exact hnotPt ((hinv t a hta).mpr ha)

/-- Any live-term internal decider `D` yields a code-level decider `B_t ▲ D ▲ evalTree`. -/
theorem tree_live_to_code_decider {P : TreeTerm → Prop} {D : TreeTerm}
    (hD : ∀ t : TreeTerm, (P t → TreeConv (D ▲ t) trueT) ∧ (¬ P t → TreeConv (D ▲ t) falseT)) :
    ∀ t : TreeTerm,
      (P t → TreeConv ((B_t ▲ D ▲ evalTree) ▲ astTree t) trueT) ∧
      (¬ P t → TreeConv ((B_t ▲ D ▲ evalTree) ▲ astTree t) falseT) := by
  intro t
  have hstep : TreeConv ((B_t ▲ D ▲ evalTree) ▲ astTree t) (D ▲ t) :=
    (treeConv_of_steps (B_t_steps D evalTree (astTree t))).trans
      (treeConv_of_steps (TreeSteps.appR D (evalTree_spec t)))
  exact ⟨fun h => hstep.trans ((hD t).1 h), fun h => hstep.trans ((hD t).2 h)⟩

/-- No closed `TreeTerm` internally decides `TreeWN t` from its quotation `astTree t`. -/
theorem tree_wn_no_internal_decider_on_codes :
    ¬ ∃ D : TreeTerm, ∀ t : TreeTerm,
      (TreeWN t → TreeConv (D ▲ astTree t) trueT) ∧ (¬ TreeWN t → TreeConv (D ▲ astTree t) falseT) :=
  tree_no_internal_decider_on_codes (fun _ _ h => treeWN_conv_invariant h)
    ⟨Δ, ⟨Δ, .refl Δ, .leaf⟩⟩ ⟨omega11_a, omega11_a_not_WN⟩

/-- For every `t₀ : TreeTerm`, no closed `TreeTerm` internally decides `TreeConv t t₀` from `astTree t`. -/
theorem tree_conv_no_internal_decider_on_codes (t₀ : TreeTerm) :
    ¬ ∃ D : TreeTerm, ∀ t : TreeTerm,
      (TreeConv t t₀ → TreeConv (D ▲ astTree t) trueT) ∧
      (¬ TreeConv t t₀ → TreeConv (D ▲ astTree t) falseT) := by
  intro hdec
  have hinv : ∀ x y : TreeTerm, TreeConv x y → (TreeConv x t₀ ↔ TreeConv y t₀) :=
    fun _ _ hxy => ⟨fun h => hxy.symm.trans h, fun h => hxy.trans h⟩
  have hnn : ¬ ¬ TreeConv trueT t₀ :=
    fun hnt => tree_no_internal_decider_on_codes hinv ⟨t₀, .refl t₀⟩ ⟨trueT, hnt⟩ hdec
  have hnf : ¬ TreeConv falseT t₀ :=
    fun hf => hnn (fun ht => not_treeConv_true_false (ht.trans hf.symm))
  exact tree_no_internal_decider_on_codes hinv ⟨t₀, .refl t₀⟩ ⟨falseT, hnf⟩ hdec

/-- No closed binary `TreeTerm` internally decides `TreeConv t u` from `(astTree t, astTree u)`. -/
theorem tree_binary_conv_no_internal_decider_on_codes :
    ¬ ∃ E : TreeTerm, ∀ t u : TreeTerm,
      (TreeConv t u → TreeConv (E ▲ astTree t ▲ astTree u) trueT) ∧
      (¬ TreeConv t u → TreeConv (E ▲ astTree t ▲ astTree u) falseT) := by
  rintro ⟨E, hE⟩
  refine tree_conv_no_internal_decider_on_codes Δ ⟨E ▲ astTree Δ, fun t => ?_⟩
  exact ⟨fun h => (hE Δ t).1 h.symm, fun h => (hE Δ t).2 (fun h' => h h'.symm)⟩

/-- Every normal `TreeTerm` is strongly normalizing. -/
theorem treeNorm_to_SN {M : TreeTerm} (hM : TreeNorm M) : TreeSN M := by
  induction hM with
  | leaf => exact treeSN_node
  | stem _ ih => exact treeSN_stem ih
  | fork _ _ ihw ihx => exact treeSN_fork ihw ihx

/-- **Non-Trivial `TreeSN` vs. `¬ TreeWN` Live-Term Separator Impossibility**:
no closed `TreeTerm` answers `trueT` on every strongly normalizing tree and `falseT` on every
tree without a normal form (unlike `tree_sn_undecidable`, two convertible terms cannot refute
such a separator). -/
theorem tree_no_internal_sn_vs_not_wn_separator :
    ¬ ∃ D : TreeTerm, ∀ t : TreeTerm,
      (TreeSN t → TreeConv (D ▲ t) trueT) ∧ (¬ TreeWN t → TreeConv (D ▲ t) falseT) := by
  rintro ⟨D, hD⟩
  refine tree_wn_undecidable ⟨D, fun t => ⟨?_, (hD t).2⟩⟩
  rintro ⟨M, hM, hMn⟩
  exact (treeConv_of_steps (TreeSteps.appR D hM)).trans ((hD M).1 (treeNorm_to_SN hMn))

end TreeCodeDiagonal

/-! ## Part 2: Code-Level Diagonalization & Scott–Curry on Quotations in `{S, F}` -/

section SFCodeDiagonal

/-- Helper: `reQ_inner ⋆ x →* mkAstApp (astSF C_sf) (mkAstApp (astSF (C_sf ⋆ I_sf)) x)`. -/
def reQ_inner : SFTerm :=
  B_sf ⋆ (mkAstAppComb ⋆ astSF C_sf) ⋆ (mkAstAppComb ⋆ astSF (C_sf ⋆ I_sf))

theorem reQ_inner_steps (x : SFTerm) :
    SFSteps (reQ_inner ⋆ x) (mkAstApp (astSF C_sf) (mkAstApp (astSF (C_sf ⋆ I_sf)) x)) :=
  (B_sf_steps (mkAstAppComb ⋆ astSF C_sf) (mkAstAppComb ⋆ astSF (C_sf ⋆ I_sf)) x).trans
    ((SFSteps.appR (mkAstAppComb ⋆ astSF C_sf) (mkAstAppComb_steps (astSF (C_sf ⋆ I_sf)) x)).trans
      (mkAstAppComb_steps (astSF C_sf) (mkAstApp (astSF (C_sf ⋆ I_sf)) x)))

/-- Helper: `reQ_outer ⋆ z →* mkAstApp (astSF K_sf) (mkAstApp (astSF K_sf) z)`. -/
def reQ_outer : SFTerm :=
  B_sf ⋆ (mkAstAppComb ⋆ astSF K_sf) ⋆ (mkAstAppComb ⋆ astSF K_sf)

theorem reQ_outer_steps (z : SFTerm) :
    SFSteps (reQ_outer ⋆ z) (mkAstApp (astSF K_sf) (mkAstApp (astSF K_sf) z)) :=
  (B_sf_steps (mkAstAppComb ⋆ astSF K_sf) (mkAstAppComb ⋆ astSF K_sf) z).trans
    ((SFSteps.appR (mkAstAppComb ⋆ astSF K_sf) (mkAstAppComb_steps (astSF K_sf) z)).trans
      (mkAstAppComb_steps (astSF K_sf) (mkAstApp (astSF K_sf) z)))

/-- Helper: `reQ_combine ⋆ (astSF qf) ⋆ (astSF qa) →* astSF (mkAstApp qf qa)`. -/
def reQ_combine : SFTerm :=
  B_sf ⋆ (B_sf ⋆ reQ_outer) ⋆ (B_sf ⋆ mkAstAppComb ⋆ reQ_inner)

theorem reQ_combine_steps (qf qa : SFTerm) :
    SFSteps (reQ_combine ⋆ astSF qf ⋆ astSF qa) (astSF (mkAstApp qf qa)) := by
  have h1 : SFSteps (reQ_combine ⋆ astSF qf ⋆ astSF qa)
      (reQ_outer ⋆ ((B_sf ⋆ mkAstAppComb ⋆ reQ_inner) ⋆ astSF qf ⋆ astSF qa)) :=
    (SFSteps.appL (astSF qa) (B_sf_steps (B_sf ⋆ reQ_outer) (B_sf ⋆ mkAstAppComb ⋆ reQ_inner) (astSF qf))).trans
      (B_sf_steps reQ_outer ((B_sf ⋆ mkAstAppComb ⋆ reQ_inner) ⋆ astSF qf) (astSF qa))
  have h2 : SFSteps ((B_sf ⋆ mkAstAppComb ⋆ reQ_inner) ⋆ astSF qf ⋆ astSF qa)
      (mkAstApp (mkAstApp (astSF C_sf) (mkAstApp (astSF (C_sf ⋆ I_sf)) (astSF qf))) (astSF qa)) :=
    (SFSteps.appL (astSF qa) (B_sf_steps mkAstAppComb reQ_inner (astSF qf))).trans
      ((SFSteps.appL (astSF qa) (SFSteps.appR mkAstAppComb (reQ_inner_steps (astSF qf)))).trans
        (mkAstAppComb_steps (mkAstApp (astSF C_sf) (mkAstApp (astSF (C_sf ⋆ I_sf)) (astSF qf))) (astSF qa)))
  exact h1.trans ((SFSteps.appR reQ_outer h2).trans (reQ_outer_steps _))

/-- Helper: `reQ_appComb ⋆ r ⋆ qf ⋆ qa →* reQ_combine ⋆ (r ⋆ qf) ⋆ (r ⋆ qa)`. -/
def reQ_appComb : SFTerm :=
  .S ⋆ (B_sf ⋆ B_sf ⋆ (C_sf ⋆ (B_sf ⋆ B_sf ⋆ reQ_combine))) ⋆ I_sf

theorem reQ_appComb_steps (r qf qa : SFTerm) :
    SFSteps (reQ_appComb ⋆ r ⋆ qf ⋆ qa) (reQ_combine ⋆ (r ⋆ qf) ⋆ (r ⋆ qa)) := by
  have h1 : SFSteps (reQ_appComb ⋆ r)
      (B_sf ⋆ (C_sf ⋆ (B_sf ⋆ B_sf ⋆ reQ_combine) ⋆ r) ⋆ r) :=
    (SFSteps.single (.S (B_sf ⋆ B_sf ⋆ (C_sf ⋆ (B_sf ⋆ B_sf ⋆ reQ_combine))) I_sf r)).trans
      (SFSteps.app (B_sf_steps B_sf (C_sf ⋆ (B_sf ⋆ B_sf ⋆ reQ_combine)) r) (I_sf_steps r))
  have h2 : SFSteps (B_sf ⋆ (C_sf ⋆ (B_sf ⋆ B_sf ⋆ reQ_combine) ⋆ r) ⋆ r ⋆ qf ⋆ qa)
      (reQ_combine ⋆ (r ⋆ qf) ⋆ (r ⋆ qa)) :=
    (SFSteps.appL qa (B_sf_steps (C_sf ⋆ (B_sf ⋆ B_sf ⋆ reQ_combine) ⋆ r) r qf)).trans
      ((SFSteps.appL qa (C_sf_steps (B_sf ⋆ B_sf ⋆ reQ_combine) r (r ⋆ qf))).trans
        ((SFSteps.appL qa (SFSteps.appL r (B_sf_steps B_sf reQ_combine (r ⋆ qf)))).trans
          (B_sf_steps (reQ_combine ⋆ (r ⋆ qf)) r qa)))
  exact (SFSteps.appL qa (SFSteps.appL qf h1)).trans h2

/-- Recursive step of `reQuoteSF`: `reQ_step ⋆ r ⋆ q →* q ⋆ astSF astS ⋆ astSF astF ⋆ (reQ_appComb ⋆ r)`. -/
def reQ_step : SFTerm :=
  B_sf ⋆ (C_sf ⋆ (C_sf ⋆ (C_sf ⋆ I_sf ⋆ astSF astS) ⋆ astSF astF)) ⋆ reQ_appComb

theorem reQ_step_steps (r q : SFTerm) :
    SFSteps (reQ_step ⋆ r ⋆ q) (q ⋆ astSF astS ⋆ astSF astF ⋆ (reQ_appComb ⋆ r)) :=
  (SFSteps.appL q (B_sf_steps (C_sf ⋆ (C_sf ⋆ (C_sf ⋆ I_sf ⋆ astSF astS) ⋆ astSF astF)) reQ_appComb r)).trans
    ((C_sf_steps (C_sf ⋆ (C_sf ⋆ I_sf ⋆ astSF astS) ⋆ astSF astF) (reQ_appComb ⋆ r) q).trans
      ((SFSteps.appL (reQ_appComb ⋆ r) (C_sf_steps (C_sf ⋆ I_sf ⋆ astSF astS) (astSF astF) q)).trans
        ((SFSteps.appL (reQ_appComb ⋆ r) (SFSteps.appL (astSF astF) (C_sf_steps I_sf (astSF astS) q))).trans
          (SFSteps.appL (reQ_appComb ⋆ r) (SFSteps.appL (astSF astF) (SFSteps.appL (astSF astS) (I_sf_steps q)))))))

/-- Closed `{S, F}` re-quoter on ASTs: `reQuoteSF := Theta_sf ⋆ reQ_step`. -/
def reQuoteSF : SFTerm := Theta_sf ⋆ reQ_step

/-- **`reQuoteSF_spec`**: `reQuoteSF ⋆ astSF M →* astSF (astSF M)` for EVERY `M : SFTerm`
(normal or divergent, zero axioms). -/
theorem reQuoteSF_spec (M : SFTerm) :
    SFSteps (reQuoteSF ⋆ astSF M) (astSF (astSF M)) := by
  have hunf : ∀ q : SFTerm,
      SFSteps (reQuoteSF ⋆ q) (q ⋆ astSF astS ⋆ astSF astF ⋆ (reQ_appComb ⋆ reQuoteSF)) := fun q =>
    (SFSteps.appL q (Theta_sf_steps reQ_step)).trans (reQ_step_steps reQuoteSF q)
  induction M with
  | S => exact (hunf astS).trans (astS_steps _ _ _)
  | F => exact (hunf astF).trans (astF_steps _ _ _)
  | app f a ihf iha =>
    exact ((hunf (mkAstApp (astSF f) (astSF a))).trans (mkAstApp_steps _ _ _ _ _)).trans
      ((reQ_appComb_steps reQuoteSF (astSF f) (astSF a)).trans
        ((SFSteps.app (SFSteps.appR reQ_combine ihf) iha).trans (reQ_combine_steps (astSF f) (astSF a))))

/-- Code-level diagonalizer `sfCodeDiag g ⋆ q →* g ⋆ (mkAstAppComb ⋆ q ⋆ (reQuoteSF ⋆ q))` in `{S, F}`. -/
def sfCodeDiag (g : SFTerm) : SFTerm :=
  B_sf ⋆ g ⋆ (.S ⋆ mkAstAppComb ⋆ reQuoteSF)

theorem sfCodeDiag_steps (g q : SFTerm) :
    SFSteps (sfCodeDiag g ⋆ q) (g ⋆ (mkAstAppComb ⋆ q ⋆ (reQuoteSF ⋆ q))) :=
  (B_sf_steps g (.S ⋆ mkAstAppComb ⋆ reQuoteSF) q).trans
    (SFSteps.appR g (.single (.S mkAstAppComb reQuoteSF q)))

/-- **Code-Level Diagonal Fixed-Point Theorem in `{S, F}` (`sf_code_fp_steps`)**:
for every closed `g : SFTerm`, `t := sfCodeDiag g ⋆ astSF (sfCodeDiag g)` satisfies
`SFSteps t (g ⋆ astSF t)` (zero axioms). -/
theorem sf_code_fp_steps (g : SFTerm) :
    ∃ t : SFTerm, SFSteps t (g ⋆ astSF t) := by
  let h := sfCodeDiag g
  refine ⟨h ⋆ astSF h, ?_⟩
  exact (sfCodeDiag_steps g (astSF h)).trans
    (SFSteps.appR g ((SFSteps.appR (mkAstAppComb ⋆ astSF h) (reQuoteSF_spec h)).trans
      (mkAstAppComb_steps (astSF h) (astSF (astSF h)))))

theorem sf_code_fp (g : SFTerm) :
    ∃ t : SFTerm, SFConv t (g ⋆ astSF t) := by
  obtain ⟨t, ht⟩ := sf_code_fp_steps g
  exact ⟨t, sfconv_of_sfsteps ht⟩

/-- **Internal Scott–Curry Theorem on Quotations in `{S, F}` (`sf_no_internal_decider_on_codes`)**:
for any non-trivial `SFConv`-invariant predicate `P : SFTerm → Prop`, no closed `D : SFTerm`,
given the quotation `astSF t`, answers `trueSF` when `P t` and `falseSF` when `¬ P t`
(zero axioms, zero `Classical.em`). -/
theorem sf_no_internal_decider_on_codes {P : SFTerm → Prop}
    (hinv : ∀ x y : SFTerm, SFConv x y → (P x ↔ P y))
    (hpos : ∃ a : SFTerm, P a) (hneg : ∃ b : SFTerm, ¬ P b) :
    ¬ ∃ D : SFTerm, ∀ t : SFTerm,
      (P t → SFConv (D ⋆ astSF t) trueSF) ∧ (¬ P t → SFConv (D ⋆ astSF t) falseSF) := by
  rintro ⟨D, hD⟩
  obtain ⟨a, ha⟩ := hpos
  obtain ⟨b, hb⟩ := hneg
  obtain ⟨t, ht⟩ := sf_code_fp (sfDiagFlip D b a)
  have htu : SFConv t (D ⋆ astSF t ⋆ b ⋆ a) :=
    ht.trans (sfconv_of_sfsteps (sfDiagFlip_steps D b a (astSF t)))
  have hnotPt : ¬ P t := by
    intro hPt
    have h1 : SFConv t (trueSF ⋆ b ⋆ a) :=
      htu.trans (SFConv.app (SFConv.app ((hD t).1 hPt) (.refl b)) (.refl a))
    have htb : SFConv t b := h1.trans (sfconv_of_sfsteps (trueSF_steps b a))
    exact hb ((hinv t b htb).mp hPt)
  have h2 : SFConv t (falseSF ⋆ b ⋆ a) :=
    htu.trans (SFConv.app (SFConv.app ((hD t).2 hnotPt) (.refl b)) (.refl a))
  have hta : SFConv t a := h2.trans (sfconv_of_sfsteps (falseSF_steps b a))
  exact hnotPt ((hinv t a hta).mpr ha)

/-- Any live-term internal decider `D` yields a code-level decider `B_sf ⋆ D ⋆ evalSF`. -/
theorem sf_live_to_code_decider {P : SFTerm → Prop} {D : SFTerm}
    (hD : ∀ t : SFTerm, (P t → SFConv (D ⋆ t) trueSF) ∧ (¬ P t → SFConv (D ⋆ t) falseSF)) :
    ∀ t : SFTerm,
      (P t → SFConv ((B_sf ⋆ D ⋆ evalSF) ⋆ astSF t) trueSF) ∧
      (¬ P t → SFConv ((B_sf ⋆ D ⋆ evalSF) ⋆ astSF t) falseSF) := by
  intro t
  have hstep : SFConv ((B_sf ⋆ D ⋆ evalSF) ⋆ astSF t) (D ⋆ t) :=
    (sfconv_of_sfsteps (B_sf_steps D evalSF (astSF t))).trans
      (sfconv_of_sfsteps (SFSteps.appR D (evalSF_spec t)))
  exact ⟨fun h => hstep.trans ((hD t).1 h), fun h => hstep.trans ((hD t).2 h)⟩

/-- No closed `SFTerm` internally decides `SFWN t` from its quotation `astSF t`. -/
theorem sf_wn_no_internal_decider_on_codes :
    ¬ ∃ D : SFTerm, ∀ t : SFTerm,
      (SFWN t → SFConv (D ⋆ astSF t) trueSF) ∧ (¬ SFWN t → SFConv (D ⋆ astSF t) falseSF) :=
  sf_no_internal_decider_on_codes (fun _ _ h => sfWN_conv_invariant h)
    ⟨.S, ⟨.S, .refl .S, .S⟩⟩ ⟨sf7, sf7_not_SFWN⟩

/-- For every `t₀ : SFTerm`, no closed `SFTerm` internally decides `SFConv t t₀` from `astSF t`. -/
theorem sf_conv_no_internal_decider_on_codes (t₀ : SFTerm) :
    ¬ ∃ D : SFTerm, ∀ t : SFTerm,
      (SFConv t t₀ → SFConv (D ⋆ astSF t) trueSF) ∧
      (¬ SFConv t t₀ → SFConv (D ⋆ astSF t) falseSF) := by
  intro hdec
  have hinv : ∀ x y : SFTerm, SFConv x y → (SFConv x t₀ ↔ SFConv y t₀) :=
    fun _ _ hxy => ⟨fun h => hxy.symm.trans h, fun h => hxy.trans h⟩
  have hnn : ¬ ¬ SFConv trueSF t₀ :=
    fun hnt => sf_no_internal_decider_on_codes hinv ⟨t₀, .refl t₀⟩ ⟨trueSF, hnt⟩ hdec
  have hnf : ¬ SFConv falseSF t₀ :=
    fun hf => hnn (fun ht => not_sfconv_true_false (ht.trans hf.symm))
  exact sf_no_internal_decider_on_codes hinv ⟨t₀, .refl t₀⟩ ⟨falseSF, hnf⟩ hdec

/-- No closed binary `SFTerm` internally decides `SFConv t u` from `(astSF t, astSF u)`. -/
theorem sf_binary_conv_no_internal_decider_on_codes :
    ¬ ∃ E : SFTerm, ∀ t u : SFTerm,
      (SFConv t u → SFConv (E ⋆ astSF t ⋆ astSF u) trueSF) ∧
      (¬ SFConv t u → SFConv (E ⋆ astSF t ⋆ astSF u) falseSF) := by
  rintro ⟨E, hE⟩
  refine sf_conv_no_internal_decider_on_codes .S ⟨E ⋆ astSF .S, fun t => ?_⟩
  exact ⟨fun h => (hE .S t).1 h.symm, fun h => (hE .S t).2 (fun h' => h h'.symm)⟩

/-- Every normal `SFTerm` is strongly normalizing. -/
theorem sfNorm_to_SFSN {M : SFTerm} (hM : SFNorm M) : SFSN M := by
  induction hM with
  | S => exact sfSN_atom .S
  | F => exact sfSN_atom .F
  | S1 _ ih => exact sfSN_app1 .S ih
  | F1 _ ih => exact sfSN_app1 .F ih
  | S2 _ _ ihx ihy => exact sfSN_app2 .S ihx ihy
  | F2 _ _ ihx ihy => exact sfSN_app2 .F ihx ihy

/-- **Non-Trivial `SFSN` vs. `¬ SFWN` Live-Term Separator Impossibility**:
no closed `SFTerm` answers `trueSF` on every strongly normalizing term and `falseSF` on every
term without a normal form (unlike `sf_sn_undecidable`, two convertible terms cannot refute
such a separator). -/
theorem sf_no_internal_sn_vs_not_wn_separator :
    ¬ ∃ D : SFTerm, ∀ t : SFTerm,
      (SFSN t → SFConv (D ⋆ t) trueSF) ∧ (¬ SFWN t → SFConv (D ⋆ t) falseSF) := by
  rintro ⟨D, hD⟩
  refine sf_wn_undecidable ⟨D, fun t => ⟨?_, (hD t).2⟩⟩
  rintro ⟨M, hM, hMn⟩
  exact (sfconv_of_sfsteps (SFSteps.appR D hM)).trans ((hD M).1 (sfNorm_to_SFSN hMn))

end SFCodeDiagonal

end IntensionalCodeDiagonal
