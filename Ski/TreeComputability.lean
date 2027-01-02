import Ski.SFExactPhase

/-!
# Intensional Computability & Undecidability in Tree Calculus (`Δ`) and `{S, F}`: Rice's Theorem, Halting/Convertibility Undecidability, No Total Quoter, & Expressiveness Hierarchy

Building on Barry Jay's Tree Calculus and `{S, F}` Calculus (`Ski/SFReify.lean`,
`Ski/SFConfluence.lean`, `Ski/SFNonEmbed.lean`, `Ski/TreeCalc.lean`, `Ski/TreeIntensional.lean`,
`Ski/TreeDynamics.lean`, `Ski/TreeAtlas.lean`, `Ski/SFTreeThresholds.lean`, `Ski/SFAtlas7.lean`,
and `Ski/SFExactPhase.lean`; see Barry Jay's Coq formalizations at
`https://github.com/barry-jay-personal/tree-calculus` for B. Jay, *Reflective Programs in Tree
Calculus* (2020–2021), as well as `https://github.com/Barry-Jay/Tree-calculus` (2019) and
`https://github.com/Barry-Jay/SF` (2015)) and `Ski/QuoteTwo.lean` (`sf_no_quote_all`), this
module formalizes constructive computability and undecidability boundaries for BOTH intensional
calculi (`{Δ}` and `{S, F}`), all strictly constructive (`{propext, Quot.sound}` only, zero
`Classical.choice`, zero `Classical.em`, zero `native_decide`):

## Part 1 — Constructive Diagonalization, Rice's Theorem, & Undecidability in Tree Calculus (`Δ`)
- **`tree_diagonal_fp`**: every closed `f : TreeTerm` has a `TreeConv`-fixed point (`Theta_t ▲ f`).
- **`tree_rice_theorem`** (classical Rice / Scott–Curry diagonalization, proved constructively
  without `Classical.em`): no non-trivial `TreeConv`-invariant predicate `P : TreeTerm → Prop`
  is internally decidable by a closed `TreeTerm` (returning `trueT` / `falseT`).
- **Constructive Undecidability Corollaries**:
  - **`tree_wn_undecidable`**: weak normalization / halting (`TreeWN`) is undecidable in `{Δ}`.
  - **`tree_sn_undecidable`**: strong normalization (`TreeSN`) is undecidable in `{Δ}` (proved
    directly via `K_t ▲ Δ ▲ omega11_a` vs. `Δ`, even though `TreeSN` is not `TreeConv`-invariant).
  - **`tree_conv_undecidable`** & **`tree_binary_conv_undecidable`**: for every `t₀ : TreeTerm`
    (normalizing or divergent, using a constructive double-negation argument without `em`),
    `fun t => TreeConv t t₀` is undecidable in `{Δ}`, hence binary `TreeConv` is undecidable.
  - **`tree_no_quote_all_conv`**: upgrades `TreeIntensional.tree_no_quote_all` from `TreeSteps`
    to full `TreeConv` (`¬ ∃ Q, ∀ M, TreeConv (Q ▲ M) (astTree M)`).

## Part 2 — Constructive Diagonalization, Rice's Theorem, & Undecidability in `{S, F}`
- **`sf_diagonal_fp`**, **`sf_rice_theorem`**, **`sf_wn_undecidable`**, **`sf_sn_undecidable`**,
  **`sf_conv_undecidable`**, **`sf_binary_conv_undecidable`**, and **`sf_no_quote_all_conv`**
  (upgrading `QuoteTwo.sf_no_quote_all` from `SFSteps` to full `SFConv`).

## Part 3 — Intensional vs. Extensional Dichotomy & Expressiveness Hierarchy
- **`tree_intensional_vs_extensional`** & **`sf_intensional_vs_extensional`**: on normal terms,
  structural equality (`eqTree`, `eqSF`) and live quotation (`quoteTree`, `quoteSF`) ARE
  internally computable in `{Δ}` and `{S, F}`, whereas over arbitrary closed terms, convertibility,
  weak/strong normalization, and total quotation are all internally impossible.
- **`intensional_hierarchy_summary`**: bundles the complete mechanized hierarchy
  `SKI → {Δ}`, `SKI → {S, F}`, `{Δ} ↔ {S, F}`, `{S, F} ↛ SKI` (`SFNonEmbed.no_F_in_SKI`), and
  `{Δ} ↛ SKI` (`TreeIntensional.no_Delta_on_SKI_normals`) together with halting undecidability
  (`tree_wn_undecidable`, `sf_wn_undecidable`) for both `{Δ}` and `{S, F}`.
-/

set_option autoImplicit false

namespace TreeComputability

open TreeCalc TreeIntensional TreeDynamics TreeAtlas SFReify SFConfluence SFBasis SFNonEmbed
open SFTreeThresholds SFAtlas7

/-! ## Part 1: Constructive Diagonalization, Rice's Theorem, & Undecidability in Tree Calculus (`Δ`) -/

section TreeRice

/-- **Constructive Diagonal Fixed-Point Theorem in `{Δ}` (`tree_diagonal_fp`)**:
every closed `TreeTerm` `f` has a `TreeConv`-fixed point `u := Theta_t ▲ f`. -/
theorem tree_diagonal_fp (f : TreeTerm) : ∃ u : TreeTerm, TreeConv (f ▲ u) u :=
  ⟨Theta_t ▲ f, (treeConv_of_steps (Theta_t_steps f)).symm⟩

/-- Diagonal flipper `treeDiagFlip D b a ▲ x →* D ▲ x ▲ b ▲ a` in `{Δ}`. -/
def treeDiagFlip (D b a : TreeTerm) : TreeTerm :=
  B_t ▲ (C_t ▲ (C_t ▲ I_t ▲ b) ▲ a) ▲ D

theorem treeDiagFlip_steps (D b a x : TreeTerm) :
    TreeSteps (treeDiagFlip D b a ▲ x) (D ▲ x ▲ b ▲ a) :=
  (B_t_steps (C_t ▲ (C_t ▲ I_t ▲ b) ▲ a) D x).trans
    ((C_t_steps (C_t ▲ I_t ▲ b) a (D ▲ x)).trans
      ((TreeSteps.appL a (C_t_steps I_t b (D ▲ x))).trans
        (TreeSteps.appL a (TreeSteps.appL b (I_t_steps (D ▲ x))))))

/-- **Rice's Theorem for Tree Calculus (`tree_rice_theorem`)**:
no non-trivial `TreeConv`-invariant predicate `P : TreeTerm → Prop` is internally decidable by
a closed `TreeTerm` `D` (strictly constructive, zero `Classical.em`). -/
theorem tree_rice_theorem {P : TreeTerm → Prop}
    (hinv : ∀ x y : TreeTerm, TreeConv x y → (P x ↔ P y))
    (hpos : ∃ a : TreeTerm, P a) (hneg : ∃ b : TreeTerm, ¬ P b) :
    ¬ ∃ D : TreeTerm, ∀ t : TreeTerm,
      (P t → TreeConv (D ▲ t) trueT) ∧ (¬ P t → TreeConv (D ▲ t) falseT) := by
  rintro ⟨D, hD⟩
  obtain ⟨a, ha⟩ := hpos
  obtain ⟨b, hb⟩ := hneg
  let F := treeDiagFlip D b a
  let u := Theta_t ▲ F
  have hu : TreeConv u (D ▲ u ▲ b ▲ a) :=
    (treeConv_of_steps (Theta_t_steps F)).trans (treeConv_of_steps (treeDiagFlip_steps D b a u))
  have hnotPu : ¬ P u := by
    intro hPu
    have h1 : TreeConv u (trueT ▲ b ▲ a) :=
      hu.trans (TreeConv.app (TreeConv.app ((hD u).1 hPu) (.refl b)) (.refl a))
    have hub : TreeConv u b := h1.trans (treeConv_of_steps (trueT_steps b a))
    exact hb ((hinv u b hub).mp hPu)
  have h2 : TreeConv u (falseT ▲ b ▲ a) :=
    hu.trans (TreeConv.app (TreeConv.app ((hD u).2 hnotPu) (.refl b)) (.refl a))
  have hua : TreeConv u a := h2.trans (treeConv_of_steps (falseT_steps b a))
  exact hnotPu ((hinv u a hua).mpr ha)

/-- `TreeWN` is invariant under `TreeConv` (by Church–Rosser). -/
theorem treeWN_conv_invariant {x y : TreeTerm} (h : TreeConv x y) : TreeWN x ↔ TreeWN y := by
  constructor
  · rintro ⟨M, hM, hMn⟩
    exact ⟨M, treeConv_to_normal hMn (h.symm.trans (treeConv_of_steps hM)), hMn⟩
  · rintro ⟨M, hM, hMn⟩
    exact ⟨M, treeConv_to_normal hMn (h.trans (treeConv_of_steps hM)), hMn⟩

/-- **`tree_wn_undecidable`**: weak normalization / halting (`TreeWN`) is not internally
decidable in Tree Calculus (`Δ`). -/
theorem tree_wn_undecidable :
    ¬ ∃ D : TreeTerm, ∀ t : TreeTerm,
      (TreeWN t → TreeConv (D ▲ t) trueT) ∧ (¬ TreeWN t → TreeConv (D ▲ t) falseT) :=
  tree_rice_theorem (fun _ _ h => treeWN_conv_invariant h)
    ⟨Δ, ⟨Δ, .refl Δ, .leaf⟩⟩ ⟨omega11_a, omega11_a_not_WN⟩

/-- **`tree_sn_undecidable`**: strong normalization (`TreeSN`) is not internally decidable in
Tree Calculus (`Δ`), witnessed directly by `K_t ▲ Δ ▲ omega11_a` vs. `Δ`. -/
theorem tree_sn_undecidable :
    ¬ ∃ D : TreeTerm, ∀ t : TreeTerm,
      (TreeSN t → TreeConv (D ▲ t) trueT) ∧ (¬ TreeSN t → TreeConv (D ▲ t) falseT) := by
  rintro ⟨D, hD⟩
  have hconv : TreeConv (K_t ▲ Δ ▲ omega11_a) Δ := treeConv_of_steps (K_t_steps Δ omega11_a)
  have hnotSN : ¬ TreeSN (K_t ▲ Δ ▲ omega11_a) := fun h => omega11_a_not_SN (treeSN_appR h)
  have hT : TreeConv (D ▲ Δ) trueT := (hD Δ).1 treeSN_node
  have hF : TreeConv (D ▲ (K_t ▲ Δ ▲ omega11_a)) falseT := (hD (K_t ▲ Δ ▲ omega11_a)).2 hnotSN
  have hEq : TreeConv (D ▲ (K_t ▲ Δ ▲ omega11_a)) (D ▲ Δ) := TreeConv.app (.refl D) hconv
  exact not_treeConv_true_false ((hT.symm.trans hEq.symm).trans hF)

/-- **`tree_conv_undecidable`**: for EVERY `t₀ : TreeTerm` (normalizing or divergent),
`fun t => TreeConv t t₀` is not internally decidable in Tree Calculus (`Δ`). -/
theorem tree_conv_undecidable (t₀ : TreeTerm) :
    ¬ ∃ D : TreeTerm, ∀ t : TreeTerm,
      (TreeConv t t₀ → TreeConv (D ▲ t) trueT) ∧ (¬ TreeConv t t₀ → TreeConv (D ▲ t) falseT) := by
  intro hdec
  have hinv : ∀ x y : TreeTerm, TreeConv x y → (TreeConv x t₀ ↔ TreeConv y t₀) :=
    fun _ _ hxy => ⟨fun h => hxy.symm.trans h, fun h => hxy.trans h⟩
  have hnn : ¬ ¬ TreeConv trueT t₀ :=
    fun hnt => tree_rice_theorem hinv ⟨t₀, .refl t₀⟩ ⟨trueT, hnt⟩ hdec
  have hnf : ¬ TreeConv falseT t₀ :=
    fun hf => hnn (fun ht => not_treeConv_true_false (ht.trans hf.symm))
  exact tree_rice_theorem hinv ⟨t₀, .refl t₀⟩ ⟨falseT, hnf⟩ hdec

/-- **`tree_binary_conv_undecidable`**: binary `TreeConv` is not internally decidable in `{Δ}`. -/
theorem tree_binary_conv_undecidable :
    ¬ ∃ E : TreeTerm, ∀ t u : TreeTerm,
      (TreeConv t u → TreeConv (E ▲ t ▲ u) trueT) ∧ (¬ TreeConv t u → TreeConv (E ▲ t ▲ u) falseT) := by
  rintro ⟨E, hE⟩
  refine tree_conv_undecidable Δ ⟨E ▲ Δ, fun t => ?_⟩
  exact ⟨fun h => (hE Δ t).1 h.symm, fun h => (hE Δ t).2 (fun h' => h h'.symm)⟩

/-- **`tree_no_quote_all_conv`**: no closed `TreeTerm` quotes all closed `TreeTerm`s even up to
full `TreeConv` (strengthening `TreeIntensional.tree_no_quote_all` from `TreeSteps` to `TreeConv`,
contrasting with `TreeIntensional.quoteTree_spec` on all normal trees). -/
theorem tree_no_quote_all_conv :
    ¬ ∃ Q : TreeTerm, ∀ M : TreeTerm, TreeConv (Q ▲ M) (astTree M) := by
  rintro ⟨Q, hQ⟩
  have h1 : TreeConv (Q ▲ (I_t ▲ Δ)) (astTree (I_t ▲ Δ)) := hQ (I_t ▲ Δ)
  have h2 : TreeConv (Q ▲ (I_t ▲ Δ)) (astTree Δ) :=
    (treeConv_of_steps (TreeSteps.appR Q (I_t_steps Δ))).trans (hQ Δ)
  have heq : astTree (I_t ▲ Δ) = astTree Δ :=
    treeConv_normal_eq (astTree_norm (I_t ▲ Δ)) (astTree_norm Δ) (h1.symm.trans h2)
  have hne : I_t ▲ Δ ≠ Δ := by intro h; cases h
  exact hne (astTree_inj heq)

end TreeRice

/-! ## Part 2: Constructive Diagonalization, Rice's Theorem, & Undecidability in `{S, F}` -/

section SFRice

/-- **Constructive Diagonal Fixed-Point Theorem in `{S, F}` (`sf_diagonal_fp`)**:
every closed `SFTerm` `f` has an `SFConv`-fixed point `u := Theta_sf ⋆ f`. -/
theorem sf_diagonal_fp (f : SFTerm) : ∃ u : SFTerm, SFConv (f ⋆ u) u :=
  ⟨Theta_sf ⋆ f, (sfconv_of_sfsteps (Theta_sf_steps f)).symm⟩

/-- Diagonal flipper `sfDiagFlip D b a ⋆ x →* D ⋆ x ⋆ b ⋆ a` in `{S, F}`. -/
def sfDiagFlip (D b a : SFTerm) : SFTerm :=
  B_sf ⋆ (C_sf ⋆ (C_sf ⋆ I_sf ⋆ b) ⋆ a) ⋆ D

theorem sfDiagFlip_steps (D b a x : SFTerm) :
    SFSteps (sfDiagFlip D b a ⋆ x) (D ⋆ x ⋆ b ⋆ a) :=
  (B_sf_steps (C_sf ⋆ (C_sf ⋆ I_sf ⋆ b) ⋆ a) D x).trans
    ((C_sf_steps (C_sf ⋆ I_sf ⋆ b) a (D ⋆ x)).trans
      ((SFSteps.appL a (C_sf_steps I_sf b (D ⋆ x))).trans
        (SFSteps.appL a (SFSteps.appL b (I_sf_steps (D ⋆ x))))))

/-- **Rice's Theorem for `{S, F}` (`sf_rice_theorem`)**:
no non-trivial `SFConv`-invariant predicate `P : SFTerm → Prop` is internally decidable by a
closed `SFTerm` `D` (strictly constructive, zero `Classical.em`). -/
theorem sf_rice_theorem {P : SFTerm → Prop}
    (hinv : ∀ x y : SFTerm, SFConv x y → (P x ↔ P y))
    (hpos : ∃ a : SFTerm, P a) (hneg : ∃ b : SFTerm, ¬ P b) :
    ¬ ∃ D : SFTerm, ∀ t : SFTerm,
      (P t → SFConv (D ⋆ t) trueSF) ∧ (¬ P t → SFConv (D ⋆ t) falseSF) := by
  rintro ⟨D, hD⟩
  obtain ⟨a, ha⟩ := hpos
  obtain ⟨b, hb⟩ := hneg
  let G := sfDiagFlip D b a
  let u := Theta_sf ⋆ G
  have hu : SFConv u (D ⋆ u ⋆ b ⋆ a) :=
    (sfconv_of_sfsteps (Theta_sf_steps G)).trans (sfconv_of_sfsteps (sfDiagFlip_steps D b a u))
  have hnotPu : ¬ P u := by
    intro hPu
    have h1 : SFConv u (trueSF ⋆ b ⋆ a) :=
      hu.trans (SFConv.app (SFConv.app ((hD u).1 hPu) (.refl b)) (.refl a))
    have hub : SFConv u b := h1.trans (sfconv_of_sfsteps (trueSF_steps b a))
    exact hb ((hinv u b hub).mp hPu)
  have h2 : SFConv u (falseSF ⋆ b ⋆ a) :=
    hu.trans (SFConv.app (SFConv.app ((hD u).2 hnotPu) (.refl b)) (.refl a))
  have hua : SFConv u a := h2.trans (sfconv_of_sfsteps (falseSF_steps b a))
  exact hnotPu ((hinv u a hua).mpr ha)

/-- `SFWN` is invariant under `SFConv` (by Church–Rosser). -/
theorem sfWN_conv_invariant {x y : SFTerm} (h : SFConv x y) : SFWN x ↔ SFWN y := by
  constructor
  · rintro ⟨M, hM, hMn⟩
    exact ⟨M, sfconv_to_normal hMn (h.symm.trans (sfconv_of_sfsteps hM)), hMn⟩
  · rintro ⟨M, hM, hMn⟩
    exact ⟨M, sfconv_to_normal hMn (h.trans (sfconv_of_sfsteps hM)), hMn⟩

/-- **`sf_wn_undecidable`**: weak normalization / halting (`SFWN`) is not internally decidable
in `{S, F}`. -/
theorem sf_wn_undecidable :
    ¬ ∃ D : SFTerm, ∀ t : SFTerm,
      (SFWN t → SFConv (D ⋆ t) trueSF) ∧ (¬ SFWN t → SFConv (D ⋆ t) falseSF) :=
  sf_rice_theorem (fun _ _ h => sfWN_conv_invariant h)
    ⟨.S, ⟨.S, .refl .S, .S⟩⟩ ⟨sf7, sf7_not_SFWN⟩

/-- **`sf_sn_undecidable`**: strong normalization (`SFSN`) is not internally decidable in
`{S, F}`, witnessed directly by `.F ⋆ .F ⋆ .S ⋆ sf7` vs. `.S`. -/
theorem sf_sn_undecidable :
    ¬ ∃ D : SFTerm, ∀ t : SFTerm,
      (SFSN t → SFConv (D ⋆ t) trueSF) ∧ (¬ SFSN t → SFConv (D ⋆ t) falseSF) := by
  rintro ⟨D, hD⟩
  have hconv : SFConv (.F ⋆ .F ⋆ .S ⋆ sf7) .S :=
    sfconv_of_sfsteps (.single (.F_atom .S sf7 .F))
  have hnotSN : ¬ SFSN (.F ⋆ .F ⋆ .S ⋆ sf7) := fun h => sf7_not_SFSN (sfSN_appR h)
  have hT : SFConv (D ⋆ .S) trueSF := (hD .S).1 (sfSN_atom .S)
  have hF : SFConv (D ⋆ (.F ⋆ .F ⋆ .S ⋆ sf7)) falseSF := (hD (.F ⋆ .F ⋆ .S ⋆ sf7)).2 hnotSN
  have hEq : SFConv (D ⋆ (.F ⋆ .F ⋆ .S ⋆ sf7)) (D ⋆ .S) := SFConv.app (.refl D) hconv
  exact not_sfconv_true_false ((hT.symm.trans hEq.symm).trans hF)

/-- **`sf_conv_undecidable`**: for EVERY `t₀ : SFTerm` (normalizing or divergent),
`fun t => SFConv t t₀` is not internally decidable in `{S, F}`. -/
theorem sf_conv_undecidable (t₀ : SFTerm) :
    ¬ ∃ D : SFTerm, ∀ t : SFTerm,
      (SFConv t t₀ → SFConv (D ⋆ t) trueSF) ∧ (¬ SFConv t t₀ → SFConv (D ⋆ t) falseSF) := by
  intro hdec
  have hinv : ∀ x y : SFTerm, SFConv x y → (SFConv x t₀ ↔ SFConv y t₀) :=
    fun _ _ hxy => ⟨fun h => hxy.symm.trans h, fun h => hxy.trans h⟩
  have hnn : ¬ ¬ SFConv trueSF t₀ :=
    fun hnt => sf_rice_theorem hinv ⟨t₀, .refl t₀⟩ ⟨trueSF, hnt⟩ hdec
  have hnf : ¬ SFConv falseSF t₀ :=
    fun hf => hnn (fun ht => not_sfconv_true_false (ht.trans hf.symm))
  exact sf_rice_theorem hinv ⟨t₀, .refl t₀⟩ ⟨falseSF, hnf⟩ hdec

/-- **`sf_binary_conv_undecidable`**: binary `SFConv` is not internally decidable in `{S, F}`. -/
theorem sf_binary_conv_undecidable :
    ¬ ∃ E : SFTerm, ∀ t u : SFTerm,
      (SFConv t u → SFConv (E ⋆ t ⋆ u) trueSF) ∧ (¬ SFConv t u → SFConv (E ⋆ t ⋆ u) falseSF) := by
  rintro ⟨E, hE⟩
  refine sf_conv_undecidable .S ⟨E ⋆ .S, fun t => ?_⟩
  exact ⟨fun h => (hE .S t).1 h.symm, fun h => (hE .S t).2 (fun h' => h h'.symm)⟩

/-- **`sf_no_quote_all_conv`**: no closed `SFTerm` quotes all closed `SFTerm`s even up to full
`SFConv` (strengthening `QuoteTwo.sf_no_quote_all` from `SFSteps` to `SFConv`, contrasting with
`SFReify.quoteSF_spec` on all normal `{S, F}` terms). -/
theorem sf_no_quote_all_conv :
    ¬ ∃ Q : SFTerm, ∀ M : SFTerm, SFConv (Q ⋆ M) (astSF M) := by
  rintro ⟨Q, hQ⟩
  have hconv : SFConv (astSF (I_sf ⋆ .S)) (astSF .S) :=
    (hQ (I_sf ⋆ .S)).symm.trans ((sfconv_of_sfsteps (SFSteps.appR Q (I_sf_steps .S))).trans (hQ .S))
  let P : SFTerm := K_sf ⋆ (K_sf ⋆ .F)
  have hctx : SFConv (astSF (I_sf ⋆ .S) ⋆ .S ⋆ .F ⋆ P) (astSF .S ⋆ .S ⋆ .F ⋆ P) :=
    SFConv.app (SFConv.app (SFConv.app hconv (.refl .S)) (.refl .F)) (.refl P)
  have hF : SFConv (astSF (I_sf ⋆ .S) ⋆ .S ⋆ .F ⋆ P) .F :=
    sfconv_of_sfsteps ((mkAstApp_steps _ _ _ _ _).trans ((SFSteps.appL _ (K_sf_steps _ _)).trans (K_sf_steps _ _)))
  have hS : SFConv (astSF .S ⋆ .S ⋆ .F ⋆ P) .S :=
    sfconv_of_sfsteps (astS_steps _ _ _)
  have hFS : SFConv .F .S := (hF.symm.trans hctx).trans hS
  have heq : SFTerm.F = SFTerm.S := sfconv_normal_eq .F .S hFS
  cases heq

end SFRice

/-! ## Part 3: Intensional vs. Extensional Dichotomy & Expressiveness Hierarchy -/

section DichotomyAndHierarchy

/-- **Intensional vs. Extensional Dichotomy in Tree Calculus (`tree_intensional_vs_extensional`)**:
on normal trees, structural equality (`eqTree`) and live quotation (`quoteTree`) are internally
computable, whereas over arbitrary closed `TreeTerm`s, `TreeConv`, `TreeWN`, `TreeSN`, and
total quotation are all internally impossible. -/
theorem tree_intensional_vs_extensional :
    ((∀ M N : TreeTerm, TreeNorm M → TreeNorm N → (TreeConv (eqTree ▲ M ▲ N) trueT ↔ M = N)) ∧
     (∀ M : TreeTerm, TreeNorm M → TreeSteps (quoteTree ▲ M) (astTree M))) ∧
    ((¬ ∃ E : TreeTerm, ∀ t u : TreeTerm,
        (TreeConv t u → TreeConv (E ▲ t ▲ u) trueT) ∧ (¬ TreeConv t u → TreeConv (E ▲ t ▲ u) falseT)) ∧
     (¬ ∃ D : TreeTerm, ∀ t : TreeTerm,
        (TreeWN t → TreeConv (D ▲ t) trueT) ∧ (¬ TreeWN t → TreeConv (D ▲ t) falseT)) ∧
     (¬ ∃ D : TreeTerm, ∀ t : TreeTerm,
        (TreeSN t → TreeConv (D ▲ t) trueT) ∧ (¬ TreeSN t → TreeConv (D ▲ t) falseT)) ∧
     (¬ ∃ Q : TreeTerm, ∀ M : TreeTerm, TreeConv (Q ▲ M) (astTree M))) :=
  ⟨⟨fun _ _ hM hN => eqTree_conv_true_iff hM hN, fun _ hM => quoteTree_spec hM⟩,
   ⟨tree_binary_conv_undecidable, tree_wn_undecidable, tree_sn_undecidable, tree_no_quote_all_conv⟩⟩

/-- **Intensional vs. Extensional Dichotomy in `{S, F}` (`sf_intensional_vs_extensional`)**:
on normal `{S, F}` terms, structural equality (`eqSF`) and live quotation (`quoteSF`) are
internally computable, whereas over arbitrary closed `SFTerm`s, `SFConv`, `SFWN`, `SFSN`, and
total quotation are all internally impossible. -/
theorem sf_intensional_vs_extensional :
    ((∀ M N : SFTerm, SFNorm M → SFNorm N → (SFConv (eqSF ⋆ M ⋆ N) trueSF ↔ M = N)) ∧
     (∀ M : SFTerm, SFNorm M → SFSteps (quoteSF ⋆ M) (astSF M))) ∧
    ((¬ ∃ E : SFTerm, ∀ t u : SFTerm,
        (SFConv t u → SFConv (E ⋆ t ⋆ u) trueSF) ∧ (¬ SFConv t u → SFConv (E ⋆ t ⋆ u) falseSF)) ∧
     (¬ ∃ D : SFTerm, ∀ t : SFTerm,
        (SFWN t → SFConv (D ⋆ t) trueSF) ∧ (¬ SFWN t → SFConv (D ⋆ t) falseSF)) ∧
     (¬ ∃ D : SFTerm, ∀ t : SFTerm,
        (SFSN t → SFConv (D ⋆ t) trueSF) ∧ (¬ SFSN t → SFConv (D ⋆ t) falseSF)) ∧
     (¬ ∃ Q : SFTerm, ∀ M : SFTerm, SFConv (Q ⋆ M) (astSF M))) :=
  ⟨⟨fun _ _ hM hN => eqSF_eq_true_iff hM hN, fun _ hM => quoteSF_spec hM⟩,
   ⟨sf_binary_conv_undecidable, sf_wn_undecidable, sf_sn_undecidable, sf_no_quote_all_conv⟩⟩

/-- **Complete Intensional Expressiveness & Computability Hierarchy (`intensional_hierarchy_summary`)**:
1. Sound simulations `SKI → {Δ}`, `SKI → {S, F}`, and mutual simulation `{Δ} ↔ {S, F}`,
2. Strict non-embeddability `{S, F} ↛ SKI` (`SFNonEmbed.no_F_in_SKI`) and `{Δ} ↛ SKI`
   (`TreeIntensional.no_Delta_on_SKI_normals`),
3. Constructive halting undecidability (`tree_wn_undecidable`, `sf_wn_undecidable`) in both
   `{Δ}` and `{S, F}`. -/
theorem intensional_hierarchy_summary :
    ((∀ t u : Term, Conv.Convertible t u → TreeConv (trSKI_tree t) (trSKI_tree u)) ∧
     (∀ t u : Term, Conv.Convertible t u → SFConv (trSKI t) (trSKI u)) ∧
     (∀ t u : TreeTerm, TreeConv t u → SFConv (trTree_SF t) (trTree_SF u)) ∧
     (∀ t u : SFTerm, SFConv t u → TreeConv (trSF_tree t) (trSF_tree u))) ∧
    ((¬ ∃ F_ski : Term,
        (∀ y z, Conv.Convertible (F_ski ⬝ .S ⬝ y ⬝ z) y) ∧
        (∀ y z, Conv.Convertible (F_ski ⬝ .K ⬝ y ⬝ z) y) ∧
        (∀ u v y z, (u = .S ∨ u = .K ∨ ∃ a, u = .S ⬝ a) →
          Conv.Convertible (F_ski ⬝ (u ⬝ v) ⬝ y ⬝ z) (z ⬝ u ⬝ v))) ∧
     (¬ ∃ D_ski : Term,
        (∀ y z, Conv.Convertible (D_ski ⬝ (.S ⬝ .K ⬝ .S) ⬝ y ⬝ z) (z ⬝ (.S ⬝ .K) ⬝ .S)) ∧
        (∀ y z, Conv.Convertible (D_ski ⬝ (.S ⬝ .K ⬝ .K) ⬝ y ⬝ z) (z ⬝ (.S ⬝ .K) ⬝ .K)))) ∧
    ((¬ ∃ D : TreeTerm, ∀ t : TreeTerm,
        (TreeWN t → TreeConv (D ▲ t) trueT) ∧ (¬ TreeWN t → TreeConv (D ▲ t) falseT)) ∧
     (¬ ∃ D : SFTerm, ∀ t : SFTerm,
        (SFWN t → SFConv (D ⋆ t) trueSF) ∧ (¬ SFWN t → SFConv (D ⋆ t) falseSF))) :=
  ⟨⟨fun _ _ h => trSKI_tree_conv h, fun _ _ h => trSKI_conv h,
    fun _ _ h => trTree_SF_conv h, fun _ _ h => trSF_tree_conv h⟩,
   ⟨no_F_in_SKI, no_Delta_on_SKI_normals⟩,
   ⟨tree_wn_undecidable, sf_wn_undecidable⟩⟩

end DichotomyAndHierarchy

end TreeComputability
