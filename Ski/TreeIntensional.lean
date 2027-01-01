import Ski.TreeCalc
import Ski.SFNonEmbed

/-!
# Tree Calculus Intensional Toolkit: Mutual Simulation `{S, F} ↔ {Δ}`, Live `eqTree` / `sizeTree` / `quoteTree`, Self-Evaluator `evalTree`, & `{Δ} ↛ SKI`

Extending `Ski/TreeCalc.lean`, `Ski/SFReify.lean`, `Ski/SFConfluence.lean`, `Ski/SFBasis.lean`,
and `Ski/SFNonEmbed.lean`, this module provides a Lean 4 re-mechanization (in our axiom-minimal
closed-term setting: `{propext}` / `{propext, Quot.sound}` only, zero `Classical.choice`, zero
`native_decide`) of core intensional theorems from Barry Jay's Coq formalization in
`https://github.com/barry-jay-personal/tree-calculus` accompanying B. Jay, *Reflective Programs in
Tree Calculus* (2020–2021) — see also `https://github.com/Barry-Jay/Tree-calculus` (2019),
`https://github.com/Barry-Jay/SF` (2015), and B. Jay & T. Given-Wilson, *A combinatory account of
internal structure*, J. Symbolic Logic 76(3) (2011), 807–826:

## Part 1 — Mutual Sound Simulation `{S, F} ↔ {Δ}` (`trTree_SF` & `trSF_tree`)
Lean 4 re-mechanization of Jay's `meaningful_translation_from_tree_to_sf` and
`meaningful_translation_from_sf_to_tree` (`Divide_and_Conquer_in_SF_Calculus.v`):
- **1A (`{Δ} → {S, F}`)**: Non-recursive closed `{S, F}` combinator `Delta_sf : SFTerm` simulating
  all three Tree Calculus reduction rules (`leaf`, `stem`, `fork`) universally for all `TreeTerm`s
  (`Delta_sf_leaf`, `Delta_sf_stem`, `Delta_sf_fork`), yielding **`trTree_SF_steps`** and
  **`trTree_SF_conv`**.
- **1B (`{S, F} → {Δ}`)**: Explicit `{Δ}` combinators `S_tr`, `F_tr` using tagged boxes (`boxT`)
  with 6 disjoint tree tags, simulating `S`, `F_atom`, and all 4 `SFCompound` cases of `F_comp`
  universally for all `SFTerm`s, yielding **`trSF_tree_steps`** and **`trSF_tree_conv`**.

## Part 2 — Live Intensional Structural Primitives in `{Δ}` (`eqTree`, `sizeTree`)
Lean 4 re-mechanization of Jay's `equality` and `size` (`Intensional_Programs.v`):
- **`eqTree`**: live structural equality deciding `M = N` on all normal trees `TreeNorm M, N`
  (`eqTree_eq`, `eqTree_ne`, plus equational iff upgrades `eqTree_conv_true_iff`,
  `eqTree_conv_false_iff` via `treeConv_normal_eq`).
- **`sizeTree`**: live node-count function computing `treeSize M` as a Church numeral on all
  normal trees (`sizeTree_spec`: `∀ M f x, TreeNorm M → TreeSteps (sizeTree ▲ M ▲ f ▲ x)
  (iterTree f (treeSize M) x)`).

## Part 3 — Live Quotation (`quoteTree`), Self-Evaluator (`evalTree`), Self-Quoter, & `{Δ} ↛ SKI`
Lean 4 re-mechanization of Jay's self-evaluators (`Reflective_Programs.v`) and a closed-`SKI`
counterpart to Jay's `no_separable_identities_in_SK` / `no_translation_tree_to_sk`
(`Incompleteness_of_Combinatory_Logic.v`, which works over open terms with `Ref`):
- **`astTree`** (`astTree_norm`, `astTree_inj`): canonical normal-tree AST encoding of arbitrary
  `TreeTerm`s.
- **`evalTree`** (`evalTree_spec`): closed `{Δ}` self-evaluator satisfying
  `TreeSteps (evalTree ▲ (astTree M)) M` for ALL `TreeTerm M` (even divergent terms!).
- **`quoteTree`** (`quoteTree_spec`, `evalTree_quoteTree`): live `{Δ}` quoter on all normal trees
  (`TreeNorm M → TreeSteps (quoteTree ▲ M) (astTree M)` and `evalTree ▲ (quoteTree ▲ M) →* M`).
- **`diagQuoteTree`** (`diagQuoteTree_spec`), **`selfQuoteTree`** (`selfQuoteTree_steps`), and
  **`tree_no_quote_all`** (no `{Δ}` term quotes ALL terms, contrasting with `quoteTree_spec` on
  normal trees).
- **`no_Delta_on_SKI_normals`**: no closed `SKI` term satisfies Tree Calculus's fork factorization
  rule on `SKI` normal compounds (`S ⬝ K ⬝ S`, `S ⬝ K ⬝ K`).
-/

set_option autoImplicit false

namespace TreeIntensional

open TreeCalc SFReify SFConfluence SFBasis SFNonEmbed

/-! ## Small Helper Combinators in `{S, F}` and `{Δ}` -/

section Helpers

/-- `mkS_I ⋆ u →* .S ⋆ u ⋆ I_sf`. -/
def mkS_I : SFTerm := C_sf ⋆ .S ⋆ I_sf

theorem mkS_I_steps (u : SFTerm) : SFSteps (mkS_I ⋆ u) (.S ⋆ u ⋆ I_sf) :=
  C_sf_steps .S I_sf u

/-- `mkAppK ⋆ u ⋆ v →* .S ⋆ u ⋆ (K_sf ⋆ v)`. -/
def mkAppK : SFTerm := B_sf ⋆ (C_sf ⋆ B_sf ⋆ K_sf) ⋆ .S

theorem mkAppK_steps (u v : SFTerm) : SFSteps (mkAppK ⋆ u ⋆ v) (.S ⋆ u ⋆ (K_sf ⋆ v)) :=
  (SFSteps.appL v (B_sf_steps (C_sf ⋆ B_sf ⋆ K_sf) .S u)).trans
    ((SFSteps.appL v (C_sf_steps B_sf K_sf (.S ⋆ u))).trans (B_sf_steps (.S ⋆ u) K_sf v))

/-- `sfPairApp ⋆ a ⋆ b ⋆ z →* z ⋆ a ⋆ b`. -/
def sfPairApp : SFTerm := B_sf ⋆ C_sf ⋆ (C_sf ⋆ I_sf)

theorem sfPairApp_steps (a b z : SFTerm) : SFSteps (sfPairApp ⋆ a ⋆ b ⋆ z) (z ⋆ a ⋆ b) :=
  (SFSteps.appL z (SFSteps.appL b (B_sf_steps C_sf (C_sf ⋆ I_sf) a))).trans
    ((C_sf_steps (C_sf ⋆ I_sf ⋆ a) b z).trans
      ((SFSteps.appL b (C_sf_steps I_sf a z)).trans (SFSteps.appL b (SFSteps.appL a (I_sf_steps z)))))

/-- `getForkR`: extracts the right child `x` of any `{Δ}` fork `Δ ▲ w ▲ x`. -/
def getForkR : TreeTerm := C_t ▲ (C_t ▲ Δ ▲ Δ) ▲ (K_t ▲ I_t)

theorem getForkR_fork (w x : TreeTerm) : TreeSteps (getForkR ▲ (Δ ▲ w ▲ x)) x :=
  ((C_t_steps (C_t ▲ Δ ▲ Δ) (K_t ▲ I_t) (Δ ▲ w ▲ x)).trans
    (TreeSteps.appL (K_t ▲ I_t) (C_t_steps Δ Δ (Δ ▲ w ▲ x)))).trans
    ((TreeSteps.single (.fork w x Δ (K_t ▲ I_t))).trans
      ((TreeSteps.appL x (K_t_steps I_t w)).trans (I_t_steps x)))

/-- `pairAppT ▲ a ▲ b ▲ z →* z ▲ a ▲ b`. -/
def pairAppT : TreeTerm := B_t ▲ C_t ▲ (C_t ▲ I_t)

theorem pairAppT_steps (a b z : TreeTerm) : TreeSteps (pairAppT ▲ a ▲ b ▲ z) (z ▲ a ▲ b) :=
  (TreeSteps.appL z (TreeSteps.appL b (B_t_steps C_t (C_t ▲ I_t) a))).trans
    ((C_t_steps (C_t ▲ I_t ▲ a) b z).trans
      ((TreeSteps.appL b (C_t_steps I_t a z)).trans
        (TreeSteps.appL b (TreeSteps.appL a (I_t_steps z)))))

/-- `triage3 ▲ bL ▲ bS ▲ bF ▲ t →* triageTree ▲ t ▲ bL ▲ bS ▲ bF`. -/
def triage3 : TreeTerm :=
  B_t ▲ (B_t ▲ C_t) ▲ (B_t ▲ C_t ▲ (C_t ▲ triageTree))

theorem triage3_steps (bL bS bF t : TreeTerm) :
    TreeSteps (triage3 ▲ bL ▲ bS ▲ bF ▲ t) (triageTree ▲ t ▲ bL ▲ bS ▲ bF) := by
  have h1 : TreeSteps (triage3 ▲ bL)
      (B_t ▲ C_t ▲ (C_t ▲ (C_t ▲ triageTree ▲ bL))) :=
    (B_t_steps (B_t ▲ C_t) (B_t ▲ C_t ▲ (C_t ▲ triageTree)) bL).trans
      (TreeSteps.appR (B_t ▲ C_t) (B_t_steps C_t (C_t ▲ triageTree) bL))
  have h2 : TreeSteps (triage3 ▲ bL ▲ bS)
      (C_t ▲ (C_t ▲ (C_t ▲ triageTree ▲ bL) ▲ bS)) :=
    (TreeSteps.appL bS h1).trans (B_t_steps C_t (C_t ▲ (C_t ▲ triageTree ▲ bL)) bS)
  exact ((TreeSteps.appL t (TreeSteps.appL bF h2)).trans
    (C_t_steps (C_t ▲ (C_t ▲ triageTree ▲ bL) ▲ bS) bF t)).trans
    ((TreeSteps.appL bF (C_t_steps (C_t ▲ triageTree ▲ bL) bS t)).trans
      (TreeSteps.appL bF (TreeSteps.appL bS (C_t_steps triageTree bL t))))

end Helpers

/-! ## Part 1A: Sound Simulation `{Δ} → {S, F}` (`trTree_SF`) -/

section TreeToSF

/-- `getQSF ⋆ (.S ⋆ q ⋆ I_sf) →* q`. -/
def getQSF : SFTerm := B_sf ⋆ rightSF ⋆ leftSF

theorem getQSF_steps (q : SFTerm) : SFSteps (getQSF ⋆ (.S ⋆ q ⋆ I_sf)) q :=
  (B_sf_steps rightSF leftSF (.S ⋆ q ⋆ I_sf)).trans
    ((SFSteps.appR rightSF (leftSF_spec (.S2 q I_sf))).trans
      (rightSF_spec (.S1 q)))

def getTag1SF : SFTerm := B_sf ⋆ leftSF ⋆ leftSF
def getTag2SF : SFTerm := B_sf ⋆ getTag1SF ⋆ getQSF
def getRRSF : SFTerm := B_sf ⋆ rightSF ⋆ rightSF
def getForkWSF : SFTerm := B_sf ⋆ getRRSF ⋆ getQSF

/-- `sfForkBody ⋆ q ⋆ z →* z ⋆ (getForkWSF ⋆ q) ⋆ (getRRSF ⋆ q)`. -/
def sfForkBody : SFTerm := .S ⋆ (B_sf ⋆ sfPairApp ⋆ getForkWSF) ⋆ getRRSF

theorem sfForkBody_steps (q z : SFTerm) :
    SFSteps (sfForkBody ⋆ q ⋆ z) (z ⋆ (getForkWSF ⋆ q) ⋆ (getRRSF ⋆ q)) :=
  (SFSteps.appL z
    ((SFSteps.single (.S (B_sf ⋆ sfPairApp ⋆ getForkWSF) getRRSF q)).trans
      (SFSteps.appL (getRRSF ⋆ q) (B_sf_steps sfPairApp getForkWSF q)))).trans
    (sfPairApp_steps (getForkWSF ⋆ q) (getRRSF ⋆ q) z)

/-- `sfStemBody ⋆ q ⋆ y ⋆ z →* (y ⋆ z) ⋆ (getRRSF ⋆ q ⋆ z)`. -/
def sfStemBody : SFTerm := B_sf ⋆ (C_sf ⋆ .S) ⋆ getRRSF

theorem sfStemBody_steps (q y z : SFTerm) :
    SFSteps (sfStemBody ⋆ q ⋆ y ⋆ z) ((y ⋆ z) ⋆ (getRRSF ⋆ q ⋆ z)) :=
  (SFSteps.appL z (SFSteps.appL y (B_sf_steps (C_sf ⋆ .S) getRRSF q))).trans
    ((SFSteps.appL z (C_sf_steps .S (getRRSF ⋆ q) y)).trans
      (SFSteps.single (.S y (getRRSF ⋆ q) z)))

/-- `dispStemFork ⋆ q →* caseSF ⋆ (getTag2SF ⋆ q) ⋆ (K_sf ⋆ (sfForkBody ⋆ q)) ⋆ (sfStemBody ⋆ q) ⋆ I_sf`. -/
def dispStemFork : SFTerm :=
  C_sf ⋆ (.S ⋆ (.S ⋆ (B_sf ⋆ caseSF ⋆ getTag2SF) ⋆ (B_sf ⋆ K_sf ⋆ sfForkBody)) ⋆ sfStemBody) ⋆ I_sf

theorem dispStemFork_steps (q : SFTerm) :
    SFSteps (dispStemFork ⋆ q)
      (caseSF ⋆ (getTag2SF ⋆ q) ⋆ (K_sf ⋆ (sfForkBody ⋆ q)) ⋆ (sfStemBody ⋆ q) ⋆ I_sf) := by
  have h1 := C_sf_steps
    (.S ⋆ (.S ⋆ (B_sf ⋆ caseSF ⋆ getTag2SF) ⋆ (B_sf ⋆ K_sf ⋆ sfForkBody)) ⋆ sfStemBody) I_sf q
  have h2 := SFSteps.appL I_sf
    (SFSteps.single (.S (.S ⋆ (B_sf ⋆ caseSF ⋆ getTag2SF) ⋆ (B_sf ⋆ K_sf ⋆ sfForkBody)) sfStemBody q))
  have h3 := SFSteps.appL I_sf (SFSteps.appL (sfStemBody ⋆ q)
    (SFSteps.single (.S (B_sf ⋆ caseSF ⋆ getTag2SF) (B_sf ⋆ K_sf ⋆ sfForkBody) q)))
  have h4 := SFSteps.appL I_sf (SFSteps.appL (sfStemBody ⋆ q)
    (SFSteps.app (B_sf_steps caseSF getTag2SF q) (B_sf_steps K_sf sfForkBody q)))
  exact ((h1.trans h2).trans h3).trans h4

/-- `dispTreeQ ⋆ q →* caseSF ⋆ (getTag1SF ⋆ q) ⋆ (dispStemFork ⋆ q) ⋆ K_sf ⋆ I_sf`. -/
def dispTreeQ : SFTerm :=
  C_sf ⋆ (C_sf ⋆ (.S ⋆ (B_sf ⋆ caseSF ⋆ getTag1SF) ⋆ dispStemFork) ⋆ K_sf) ⋆ I_sf

theorem dispTreeQ_steps (q : SFTerm) :
    SFSteps (dispTreeQ ⋆ q) (caseSF ⋆ (getTag1SF ⋆ q) ⋆ (dispStemFork ⋆ q) ⋆ K_sf ⋆ I_sf) := by
  have h1 := C_sf_steps (C_sf ⋆ (.S ⋆ (B_sf ⋆ caseSF ⋆ getTag1SF) ⋆ dispStemFork) ⋆ K_sf) I_sf q
  have h2 := SFSteps.appL I_sf (C_sf_steps (.S ⋆ (B_sf ⋆ caseSF ⋆ getTag1SF) ⋆ dispStemFork) K_sf q)
  have h3 := SFSteps.appL I_sf (SFSteps.appL K_sf
    (SFSteps.single (.S (B_sf ⋆ caseSF ⋆ getTag1SF) dispStemFork q)))
  have h4 := SFSteps.appL I_sf (SFSteps.appL K_sf
    (SFSteps.appL (dispStemFork ⋆ q) (B_sf_steps caseSF getTag1SF q)))
  exact ((h1.trans h2).trans h3).trans h4

/-- Non-recursive Tree Calculus dispatcher in `{S, F}`. -/
def dispTree : SFTerm := B_sf ⋆ dispTreeQ ⋆ getQSF

/-- Normal `{S, F}` representation of a Tree Calculus fork `Δ ▲ w ▲ x`. -/
def ForkSF (w x : SFTerm) : SFTerm :=
  .S ⋆ (.S ⋆ (.S ⋆ (K_sf ⋆ dispTree) ⋆ (K_sf ⋆ w)) ⋆ (K_sf ⋆ x)) ⋆ I_sf

/-- `mkFork ⋆ w ⋆ x →* ForkSF w x`. -/
def mkFork : SFTerm :=
  B_sf ⋆ (B_sf ⋆ mkS_I) ⋆ (B_sf ⋆ mkAppK ⋆ (mkAppK ⋆ (K_sf ⋆ dispTree)))

theorem mkFork_steps (w x : SFTerm) : SFSteps (mkFork ⋆ w ⋆ x) (ForkSF w x) := by
  have h1 : SFSteps (mkFork ⋆ w)
      (B_sf ⋆ mkS_I ⋆ (mkAppK ⋆ (mkAppK ⋆ (K_sf ⋆ dispTree) ⋆ w))) :=
    (B_sf_steps (B_sf ⋆ mkS_I) (B_sf ⋆ mkAppK ⋆ (mkAppK ⋆ (K_sf ⋆ dispTree))) w).trans
      (SFSteps.appR (B_sf ⋆ mkS_I) (B_sf_steps mkAppK (mkAppK ⋆ (K_sf ⋆ dispTree)) w))
  have h2 : SFSteps (mkFork ⋆ w ⋆ x)
      (mkS_I ⋆ (mkAppK ⋆ (mkAppK ⋆ (K_sf ⋆ dispTree) ⋆ w) ⋆ x)) :=
    (SFSteps.appL x h1).trans (B_sf_steps mkS_I (mkAppK ⋆ (mkAppK ⋆ (K_sf ⋆ dispTree) ⋆ w)) x)
  have h3 : SFSteps (mkAppK ⋆ (mkAppK ⋆ (K_sf ⋆ dispTree) ⋆ w) ⋆ x)
      (.S ⋆ (.S ⋆ (K_sf ⋆ dispTree) ⋆ (K_sf ⋆ w)) ⋆ (K_sf ⋆ x)) :=
    (SFSteps.appL x (SFSteps.appR mkAppK (mkAppK_steps (K_sf ⋆ dispTree) w))).trans
      (mkAppK_steps (.S ⋆ (K_sf ⋆ dispTree) ⋆ (K_sf ⋆ w)) x)
  exact (h2.trans (SFSteps.appR mkS_I h3)).trans
    (mkS_I_steps (.S ⋆ (.S ⋆ (K_sf ⋆ dispTree) ⋆ (K_sf ⋆ w)) ⋆ (K_sf ⋆ x)))

/-- Normal `{S, F}` representation of a Tree Calculus stem `Δ ▲ x`. -/
def StemSF (x : SFTerm) : SFTerm :=
  .S ⋆ (.S ⋆ (K_sf ⋆ mkFork) ⋆ (K_sf ⋆ x)) ⋆ I_sf

/-- `mkStem ⋆ x →* StemSF x`. -/
def mkStem : SFTerm := B_sf ⋆ mkS_I ⋆ (mkAppK ⋆ (K_sf ⋆ mkFork))

theorem mkStem_steps (x : SFTerm) : SFSteps (mkStem ⋆ x) (StemSF x) :=
  ((B_sf_steps mkS_I (mkAppK ⋆ (K_sf ⋆ mkFork)) x).trans
    (SFSteps.appR mkS_I (mkAppK_steps (K_sf ⋆ mkFork) x))).trans
    (mkS_I_steps (.S ⋆ (K_sf ⋆ mkFork) ⋆ (K_sf ⋆ x)))

/-- **Tree Calculus primitive `Δ` realized inside `{S, F}`** (non-recursive!). -/
def Delta_sf : SFTerm := .S ⋆ (K_sf ⋆ mkStem) ⋆ I_sf

theorem Delta_sf_app1 (x : SFTerm) : SFSteps (Delta_sf ⋆ x) (StemSF x) :=
  ((SFSteps.single (.S (K_sf ⋆ mkStem) I_sf x)).trans
    (SFSteps.app (K_sf_steps mkStem x) (I_sf_steps x))).trans (mkStem_steps x)

theorem StemSF_app (w x : SFTerm) : SFSteps (StemSF w ⋆ x) (ForkSF w x) := by
  have h1 : SFSteps (StemSF w ⋆ x)
      ((.S ⋆ (K_sf ⋆ mkFork) ⋆ (K_sf ⋆ w) ⋆ x) ⋆ (I_sf ⋆ x)) :=
    SFSteps.single (.S (.S ⋆ (K_sf ⋆ mkFork) ⋆ (K_sf ⋆ w)) I_sf x)
  have h2 : SFSteps (.S ⋆ (K_sf ⋆ mkFork) ⋆ (K_sf ⋆ w) ⋆ x) (mkFork ⋆ w) :=
    (SFSteps.single (.S (K_sf ⋆ mkFork) (K_sf ⋆ w) x)).trans
      (SFSteps.app (K_sf_steps mkFork x) (K_sf_steps w x))
  exact (h1.trans (SFSteps.app h2 (I_sf_steps x))).trans (mkFork_steps w x)

theorem ForkSF_app (p y z : SFTerm) : SFSteps (ForkSF p y ⋆ z) (dispTree ⋆ p ⋆ y ⋆ z) := by
  have h1 : SFSteps (ForkSF p y ⋆ z)
      ((.S ⋆ (.S ⋆ (K_sf ⋆ dispTree) ⋆ (K_sf ⋆ p)) ⋆ (K_sf ⋆ y) ⋆ z) ⋆ (I_sf ⋆ z)) :=
    SFSteps.single (.S (.S ⋆ (.S ⋆ (K_sf ⋆ dispTree) ⋆ (K_sf ⋆ p)) ⋆ (K_sf ⋆ y)) I_sf z)
  have h2 : SFSteps (.S ⋆ (.S ⋆ (K_sf ⋆ dispTree) ⋆ (K_sf ⋆ p)) ⋆ (K_sf ⋆ y) ⋆ z)
      ((.S ⋆ (K_sf ⋆ dispTree) ⋆ (K_sf ⋆ p) ⋆ z) ⋆ (K_sf ⋆ y ⋆ z)) :=
    SFSteps.single (.S (.S ⋆ (K_sf ⋆ dispTree) ⋆ (K_sf ⋆ p)) (K_sf ⋆ y) z)
  have h3 : SFSteps (.S ⋆ (K_sf ⋆ dispTree) ⋆ (K_sf ⋆ p) ⋆ z) (dispTree ⋆ p) :=
    (SFSteps.single (.S (K_sf ⋆ dispTree) (K_sf ⋆ p) z)).trans
      (SFSteps.app (K_sf_steps dispTree z) (K_sf_steps p z))
  exact h1.trans (SFSteps.app (h2.trans (SFSteps.app h3 (K_sf_steps y z))) (I_sf_steps z))

theorem Delta_sf_app3 (p y z : SFTerm) :
    SFSteps (Delta_sf ⋆ p ⋆ y ⋆ z) (dispTree ⋆ p ⋆ y ⋆ z) :=
  ((SFSteps.appL z (SFSteps.appL y (Delta_sf_app1 p))).trans
    (SFSteps.appL z (StemSF_app p y))).trans (ForkSF_app p y z)

theorem getTag1SF_K (u : SFTerm) : SFSteps (getTag1SF ⋆ (K_sf ⋆ u)) .F :=
  (B_sf_steps leftSF leftSF (K_sf ⋆ u)).trans
    ((SFSteps.appR leftSF (leftSF_spec (.F2 .F u))).trans
      (leftSF_spec (.F1 .F)))

theorem getTag1SF_S (a b : SFTerm) : SFSteps (getTag1SF ⋆ (.S ⋆ a ⋆ b)) .S :=
  (B_sf_steps leftSF leftSF (.S ⋆ a ⋆ b)).trans
    ((SFSteps.appR leftSF (leftSF_spec (.S2 a b))).trans
      (leftSF_spec (.S1 a)))

theorem getRRSF_SK (a x : SFTerm) : SFSteps (getRRSF ⋆ (.S ⋆ a ⋆ (K_sf ⋆ x))) x :=
  (B_sf_steps rightSF rightSF (.S ⋆ a ⋆ (K_sf ⋆ x))).trans
    ((SFSteps.appR rightSF (rightSF_spec (.S2 a (K_sf ⋆ x)))).trans
      (rightSF_spec (.F2 .F x)))

/-- **Tree Calculus `leaf` rule simulated in `{S, F}`**: `Delta_sf ⋆ Delta_sf ⋆ y ⋆ z →* y`. -/
theorem Delta_sf_leaf (y z : SFTerm) : SFSteps (Delta_sf ⋆ Delta_sf ⋆ y ⋆ z) y := by
  have h0 := Delta_sf_app3 Delta_sf y z
  have hq : SFSteps (dispTree ⋆ Delta_sf) (dispTreeQ ⋆ (K_sf ⋆ mkStem)) :=
    (B_sf_steps dispTreeQ getQSF Delta_sf).trans
      (SFSteps.appR dispTreeQ (getQSF_steps (K_sf ⋆ mkStem)))
  have hdisp : SFSteps (dispTree ⋆ Delta_sf) K_sf :=
    (hq.trans (dispTreeQ_steps (K_sf ⋆ mkStem))).trans
      ((SFSteps.appL I_sf (SFSteps.appL K_sf (SFSteps.appL _
        (SFSteps.appR caseSF (getTag1SF_K mkStem))))).trans (caseSF_F _ K_sf I_sf))
  exact (h0.trans (SFSteps.appL z (SFSteps.appL y hdisp))).trans (K_sf_steps y z)

/-- **Tree Calculus `stem` rule simulated in `{S, F}`**:
`Delta_sf ⋆ (Delta_sf ⋆ x) ⋆ y ⋆ z →* (y ⋆ z) ⋆ (x ⋆ z)`. -/
theorem Delta_sf_stem (x y z : SFTerm) :
    SFSteps (Delta_sf ⋆ (Delta_sf ⋆ x) ⋆ y ⋆ z) ((y ⋆ z) ⋆ (x ⋆ z)) := by
  have hinner : SFSteps (Delta_sf ⋆ (Delta_sf ⋆ x) ⋆ y ⋆ z) (Delta_sf ⋆ StemSF x ⋆ y ⋆ z) :=
    SFSteps.appL z (SFSteps.appL y (SFSteps.appR Delta_sf (Delta_sf_app1 x)))
  have h0 := hinner.trans (Delta_sf_app3 (StemSF x) y z)
  let q := .S ⋆ (K_sf ⋆ mkFork) ⋆ (K_sf ⋆ x)
  have hq : SFSteps (dispTree ⋆ StemSF x) (dispTreeQ ⋆ q) :=
    (B_sf_steps dispTreeQ getQSF (StemSF x)).trans (SFSteps.appR dispTreeQ (getQSF_steps q))
  have h1 : SFSteps (dispTreeQ ⋆ q) (dispStemFork ⋆ q) :=
    (dispTreeQ_steps q).trans
      ((SFSteps.appL I_sf (SFSteps.appL K_sf (SFSteps.appL (dispStemFork ⋆ q)
        (SFSteps.appR caseSF (getTag1SF_S (K_sf ⋆ mkFork) (K_sf ⋆ x)))))).trans
        (caseSF_S (dispStemFork ⋆ q) K_sf I_sf))
  have htag2 : SFSteps (getTag2SF ⋆ q) .F :=
    (B_sf_steps getTag1SF getQSF q).trans
      ((SFSteps.appR getTag1SF
        ((B_sf_steps rightSF leftSF q).trans
          ((SFSteps.appR rightSF (leftSF_spec (.S2 (K_sf ⋆ mkFork) (K_sf ⋆ x)))).trans
            (rightSF_spec (.S1 (K_sf ⋆ mkFork)))))).trans
        (getTag1SF_K mkFork))
  have h2 : SFSteps (dispStemFork ⋆ q) (sfStemBody ⋆ q) :=
    (dispStemFork_steps q).trans
      ((SFSteps.appL I_sf (SFSteps.appL (sfStemBody ⋆ q) (SFSteps.appL (K_sf ⋆ (sfForkBody ⋆ q))
        (SFSteps.appR caseSF htag2)))).trans (caseSF_F _ (sfStemBody ⋆ q) I_sf))
  have h3 : SFSteps (sfStemBody ⋆ q ⋆ y ⋆ z) ((y ⋆ z) ⋆ (x ⋆ z)) :=
    (sfStemBody_steps q y z).trans
      (SFSteps.appR (y ⋆ z) (SFSteps.appL z (getRRSF_SK (K_sf ⋆ mkFork) x)))
  exact (h0.trans (SFSteps.appL z (SFSteps.appL y ((hq.trans h1).trans h2)))).trans h3

/-- **Tree Calculus `fork` rule simulated in `{S, F}`**:
`Delta_sf ⋆ (Delta_sf ⋆ w ⋆ x) ⋆ y ⋆ z →* z ⋆ w ⋆ x`. -/
theorem Delta_sf_fork (w x y z : SFTerm) :
    SFSteps (Delta_sf ⋆ (Delta_sf ⋆ w ⋆ x) ⋆ y ⋆ z) (z ⋆ w ⋆ x) := by
  have hinner : SFSteps (Delta_sf ⋆ (Delta_sf ⋆ w ⋆ x) ⋆ y ⋆ z) (Delta_sf ⋆ ForkSF w x ⋆ y ⋆ z) :=
    SFSteps.appL z (SFSteps.appL y (SFSteps.appR Delta_sf
      ((SFSteps.appL x (Delta_sf_app1 w)).trans (StemSF_app w x))))
  have h0 := hinner.trans (Delta_sf_app3 (ForkSF w x) y z)
  let q0 := .S ⋆ (K_sf ⋆ dispTree) ⋆ (K_sf ⋆ w)
  let q := .S ⋆ q0 ⋆ (K_sf ⋆ x)
  have hq : SFSteps (dispTree ⋆ ForkSF w x) (dispTreeQ ⋆ q) :=
    (B_sf_steps dispTreeQ getQSF (ForkSF w x)).trans (SFSteps.appR dispTreeQ (getQSF_steps q))
  have h1 : SFSteps (dispTreeQ ⋆ q) (dispStemFork ⋆ q) :=
    (dispTreeQ_steps q).trans
      ((SFSteps.appL I_sf (SFSteps.appL K_sf (SFSteps.appL (dispStemFork ⋆ q)
        (SFSteps.appR caseSF (getTag1SF_S q0 (K_sf ⋆ x)))))).trans
        (caseSF_S (dispStemFork ⋆ q) K_sf I_sf))
  have hq0 : SFSteps (getQSF ⋆ q) q0 :=
    (B_sf_steps rightSF leftSF q).trans
      ((SFSteps.appR rightSF (leftSF_spec (.S2 q0 (K_sf ⋆ x)))).trans
        (rightSF_spec (.S1 q0)))
  have htag2 : SFSteps (getTag2SF ⋆ q) .S :=
    (B_sf_steps getTag1SF getQSF q).trans
      ((SFSteps.appR getTag1SF hq0).trans (getTag1SF_S (K_sf ⋆ dispTree) (K_sf ⋆ w)))
  have h2 : SFSteps (dispStemFork ⋆ q) (K_sf ⋆ (sfForkBody ⋆ q)) :=
    (dispStemFork_steps q).trans
      ((SFSteps.appL I_sf (SFSteps.appL (sfStemBody ⋆ q) (SFSteps.appL (K_sf ⋆ (sfForkBody ⋆ q))
        (SFSteps.appR caseSF htag2)))).trans (caseSF_S (K_sf ⋆ (sfForkBody ⋆ q)) _ I_sf))
  have hfw : SFSteps (getForkWSF ⋆ q) w :=
    (B_sf_steps getRRSF getQSF q).trans
      ((SFSteps.appR getRRSF hq0).trans (getRRSF_SK (K_sf ⋆ dispTree) w))
  have hfx : SFSteps (getRRSF ⋆ q) x := getRRSF_SK q0 x
  have h3 : SFSteps (K_sf ⋆ (sfForkBody ⋆ q) ⋆ y ⋆ z) (z ⋆ w ⋆ x) :=
    ((SFSteps.appL z (K_sf_steps (sfForkBody ⋆ q) y)).trans (sfForkBody_steps q z)).trans
      (SFSteps.app (SFSteps.appR z hfw) hfx)
  exact (h0.trans (SFSteps.appL z (SFSteps.appL y ((hq.trans h1).trans h2)))).trans h3

/-- Sound translation `{Δ} → {S, F}`. -/
def trTree_SF : TreeTerm → SFTerm
  | .node => Delta_sf
  | .app f a => trTree_SF f ⋆ trTree_SF a

theorem trTree_SF_step {t u : TreeTerm} (h : TreeStep t u) :
    SFSteps (trTree_SF t) (trTree_SF u) := by
  induction h with
  | leaf y z => exact Delta_sf_leaf (trTree_SF y) (trTree_SF z)
  | stem x y z => exact Delta_sf_stem (trTree_SF x) (trTree_SF y) (trTree_SF z)
  | fork w x y z => exact Delta_sf_fork (trTree_SF w) (trTree_SF x) (trTree_SF y) (trTree_SF z)
  | appL a _ ih => exact SFSteps.appL (trTree_SF a) ih
  | appR f _ ih => exact SFSteps.appR (trTree_SF f) ih

theorem trTree_SF_steps {t u : TreeTerm} (h : TreeSteps t u) :
    SFSteps (trTree_SF t) (trTree_SF u) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact (trTree_SF_step s).trans ih

theorem trTree_SF_conv {t u : TreeTerm} (h : TreeConv t u) :
    SFConv (trTree_SF t) (trTree_SF u) := by
  induction h with
  | refl => exact .refl _
  | fwd s _ ih => exact (sfconv_of_sfsteps (trTree_SF_step s)).trans ih
  | bwd s _ ih => exact (sfconv_of_sfsteps (trTree_SF_step s)).symm.trans ih

end TreeToSF

/-! ## Part 1B: Sound Simulation `{S, F} → {Δ}` (`trSF_tree`) -/

section SFToTree

/-- Tagged executable box in `{Δ}`:
`boxT tag payload runner ▲ z →* runner ▲ (Δ ▲ tag ▲ payload) ▲ z`,
while `boxTag` / `boxVal` extract `tag` and `payload` cleanly with zero collisions. -/
def boxT (tag payload runner : TreeTerm) : TreeTerm :=
  Δ ▲ (Δ ▲ (K_t ▲ (Δ ▲ tag ▲ payload))) ▲ (C_t ▲ runner)

theorem boxT_app (tag payload runner z : TreeTerm) :
    TreeSteps (boxT tag payload runner ▲ z) (runner ▲ (Δ ▲ tag ▲ payload) ▲ z) :=
  ((TreeSteps.single (.stem (K_t ▲ (Δ ▲ tag ▲ payload)) (C_t ▲ runner) z)).trans
    (TreeSteps.appR (C_t ▲ runner ▲ z) (K_t_steps (Δ ▲ tag ▲ payload) z))).trans
    (C_t_steps runner z (Δ ▲ tag ▲ payload))

/-- `mkBoxT ▲ tag ▲ payload ▲ runner →* boxT tag payload runner`. -/
def mkBoxT : TreeTerm :=
  B_t ▲ (B_t ▲ (C_t ▲ B_t ▲ C_t)) ▲
    (B_t ▲ (B_t ▲ (B_t ▲ Δ ▲ (B_t ▲ Δ ▲ K_t))) ▲ Δ)

theorem mkBoxT_steps (tag payload runner : TreeTerm) :
    TreeSteps (mkBoxT ▲ tag ▲ payload ▲ runner) (boxT tag payload runner) := by
  have h1 : TreeSteps (mkBoxT ▲ tag)
      (B_t ▲ (C_t ▲ B_t ▲ C_t) ▲ (B_t ▲ (B_t ▲ Δ ▲ (B_t ▲ Δ ▲ K_t)) ▲ (Δ ▲ tag))) :=
    (B_t_steps (B_t ▲ (C_t ▲ B_t ▲ C_t)) (B_t ▲ (B_t ▲ (B_t ▲ Δ ▲ (B_t ▲ Δ ▲ K_t))) ▲ Δ) tag).trans
      (TreeSteps.appR (B_t ▲ (C_t ▲ B_t ▲ C_t))
        (B_t_steps (B_t ▲ (B_t ▲ Δ ▲ (B_t ▲ Δ ▲ K_t))) Δ tag))
  have h2 : TreeSteps (mkBoxT ▲ tag ▲ payload)
      (C_t ▲ B_t ▲ C_t ▲ (Δ ▲ (Δ ▲ (K_t ▲ (Δ ▲ tag ▲ payload))))) :=
    (TreeSteps.appL payload h1).trans
      ((B_t_steps (C_t ▲ B_t ▲ C_t) (B_t ▲ (B_t ▲ Δ ▲ (B_t ▲ Δ ▲ K_t)) ▲ (Δ ▲ tag)) payload).trans
        (TreeSteps.appR (C_t ▲ B_t ▲ C_t)
          ((B_t_steps (B_t ▲ Δ ▲ (B_t ▲ Δ ▲ K_t)) (Δ ▲ tag) payload).trans
            ((B_t_steps Δ (B_t ▲ Δ ▲ K_t) (Δ ▲ tag ▲ payload)).trans
              (TreeSteps.appR Δ (B_t_steps Δ K_t (Δ ▲ tag ▲ payload)))))))
  exact (TreeSteps.appL runner h2).trans
    ((TreeSteps.appL runner (C_t_steps B_t C_t (Δ ▲ (Δ ▲ (K_t ▲ (Δ ▲ tag ▲ payload)))))).trans
      (B_t_steps (Δ ▲ (Δ ▲ (K_t ▲ (Δ ▲ tag ▲ payload)))) C_t runner))

/-- Extract `(Δ ▲ tag ▲ payload)`, `tag`, and `payload` from any `boxT tag payload runner`. -/
def boxPair : TreeTerm := B_t ▲ getForkR ▲ (B_t ▲ getStem ▲ getForkL)
def boxTag : TreeTerm := B_t ▲ getForkL ▲ boxPair
def boxVal : TreeTerm := B_t ▲ getForkR ▲ boxPair

theorem boxPair_steps (tag payload runner : TreeTerm) :
    TreeSteps (boxPair ▲ boxT tag payload runner) (Δ ▲ tag ▲ payload) :=
  (B_t_steps getForkR (B_t ▲ getStem ▲ getForkL) (boxT tag payload runner)).trans
    ((TreeSteps.appR getForkR
      ((B_t_steps getStem getForkL (boxT tag payload runner)).trans
        ((TreeSteps.appR getStem (getForkL_fork (Δ ▲ (K_t ▲ (Δ ▲ tag ▲ payload))) (C_t ▲ runner))).trans
          (getStem_stem (K_t ▲ (Δ ▲ tag ▲ payload)))))).trans
      (getForkR_fork Δ (Δ ▲ tag ▲ payload)))

theorem boxTag_steps (tag payload runner : TreeTerm) :
    TreeSteps (boxTag ▲ boxT tag payload runner) tag :=
  (B_t_steps getForkL boxPair (boxT tag payload runner)).trans
    ((TreeSteps.appR getForkL (boxPair_steps tag payload runner)).trans (getForkL_fork tag payload))

theorem boxVal_steps (tag payload runner : TreeTerm) :
    TreeSteps (boxVal ▲ boxT tag payload runner) payload :=
  (B_t_steps getForkR boxPair (boxT tag payload runner)).trans
    ((TreeSteps.appR getForkR (boxPair_steps tag payload runner)).trans (getForkR_fork tag payload))

/-- 6 disjoint normal tree tags for `S`, `F`, `S a`, `F a`, `S a b`, `F a b`. -/
def tagS0 : TreeTerm := Δ
def tagF0 : TreeTerm := Δ ▲ Δ
def tagS1 : TreeTerm := Δ ▲ (Δ ▲ Δ)
def tagF1 : TreeTerm := Δ ▲ (Δ ▲ Δ ▲ Δ)
def tagS2 : TreeTerm := Δ ▲ Δ ▲ Δ
def tagF2 : TreeTerm := Δ ▲ (Δ ▲ Δ) ▲ Δ

/-- `runS2 ▲ (Δ ▲ tagS2 ▲ (Δ ▲ x ▲ y)) ▲ z →* (x ▲ z) ▲ (y ▲ z)`. -/
def runS2 : TreeTerm :=
  B_t ▲ (S_t ▲ (B_t ▲ S_t ▲ getForkL) ▲ getForkR) ▲ getForkR

theorem runS2_steps (tag x y z : TreeTerm) :
    TreeSteps (runS2 ▲ (Δ ▲ tag ▲ (Δ ▲ x ▲ y)) ▲ z) ((x ▲ z) ▲ (y ▲ z)) := by
  have h1 : TreeSteps (runS2 ▲ (Δ ▲ tag ▲ (Δ ▲ x ▲ y)))
      (S_t ▲ (B_t ▲ S_t ▲ getForkL) ▲ getForkR ▲ (Δ ▲ x ▲ y)) :=
    (B_t_steps (S_t ▲ (B_t ▲ S_t ▲ getForkL) ▲ getForkR) getForkR (Δ ▲ tag ▲ (Δ ▲ x ▲ y))).trans
      (TreeSteps.appR _ (getForkR_fork tag (Δ ▲ x ▲ y)))
  have h2 : TreeSteps (S_t ▲ (B_t ▲ S_t ▲ getForkL) ▲ getForkR ▲ (Δ ▲ x ▲ y)) (S_t ▲ x ▲ y) :=
    (S_t_steps (B_t ▲ S_t ▲ getForkL) getForkR (Δ ▲ x ▲ y)).trans
      (TreeSteps.app
        ((B_t_steps S_t getForkL (Δ ▲ x ▲ y)).trans (TreeSteps.appR S_t (getForkL_fork x y)))
        (getForkR_fork x y))
  exact (TreeSteps.appL z (h1.trans h2)).trans (S_t_steps x y z)

/-- `runS1 ▲ (Δ ▲ tagS1 ▲ x) ▲ y →* boxT tagS2 (Δ ▲ x ▲ y) runS2`. -/
def runS1 : TreeTerm :=
  B_t ▲ (B_t ▲ (C_t ▲ (mkBoxT ▲ tagS2) ▲ runS2)) ▲ (B_t ▲ Δ ▲ getForkR)

theorem runS1_steps (tag x y : TreeTerm) :
    TreeSteps (runS1 ▲ (Δ ▲ tag ▲ x) ▲ y) (boxT tagS2 (Δ ▲ x ▲ y) runS2) := by
  have h1 : TreeSteps (runS1 ▲ (Δ ▲ tag ▲ x))
      (B_t ▲ (C_t ▲ (mkBoxT ▲ tagS2) ▲ runS2) ▲ (Δ ▲ x)) :=
    (B_t_steps (B_t ▲ (C_t ▲ (mkBoxT ▲ tagS2) ▲ runS2)) (B_t ▲ Δ ▲ getForkR) (Δ ▲ tag ▲ x)).trans
      (TreeSteps.appR _
        ((B_t_steps Δ getForkR (Δ ▲ tag ▲ x)).trans (TreeSteps.appR Δ (getForkR_fork tag x))))
  exact ((TreeSteps.appL y h1).trans
    (B_t_steps (C_t ▲ (mkBoxT ▲ tagS2) ▲ runS2) (Δ ▲ x) y)).trans
    ((C_t_steps (mkBoxT ▲ tagS2) runS2 (Δ ▲ x ▲ y)).trans (mkBoxT_steps tagS2 (Δ ▲ x ▲ y) runS2))

/-- `runS0 ▲ _ ▲ x →* boxT tagS1 x runS1`. -/
def runS0 : TreeTerm := K_t ▲ (C_t ▲ (mkBoxT ▲ tagS1) ▲ runS1)

theorem runS0_steps (p x : TreeTerm) :
    TreeSteps (runS0 ▲ p ▲ x) (boxT tagS1 x runS1) :=
  (TreeSteps.appL x (K_t_steps (C_t ▲ (mkBoxT ▲ tagS1) ▲ runS1) p)).trans
    ((C_t_steps (mkBoxT ▲ tagS1) runS1 x).trans (mkBoxT_steps tagS1 x runS1))

/-- `{S, F}`'s `S` combinator realized inside `{Δ}`. -/
def S_tr : TreeTerm := boxT tagS0 Δ runS0

theorem S_tr_app1 (x : TreeTerm) : TreeSteps (S_tr ▲ x) (boxT tagS1 x runS1) :=
  (boxT_app tagS0 Δ runS0 x).trans (runS0_steps (Δ ▲ tagS0 ▲ Δ) x)

theorem S_tr_app2 (x y : TreeTerm) : TreeSteps (S_tr ▲ x ▲ y) (boxT tagS2 (Δ ▲ x ▲ y) runS2) :=
  ((TreeSteps.appL y (S_tr_app1 x)).trans (boxT_app tagS1 x runS1 y)).trans
    (runS1_steps tagS1 x y)

theorem S_tr_app3 (x y z : TreeTerm) : TreeSteps (S_tr ▲ x ▲ y ▲ z) ((x ▲ z) ▲ (y ▲ z)) :=
  ((TreeSteps.appL z (S_tr_app2 x y)).trans (boxT_app tagS2 (Δ ▲ x ▲ y) runS2 z)).trans
    (runS2_steps tagS2 x y z)

/-- Helper `mkComp1 h p →* K_t ▲ (pairAppT ▲ h ▲ (boxVal ▲ p))`. -/
def mkComp1 : TreeTerm := B_t ▲ (B_t ▲ K_t) ▲ (B_t ▲ (C_t ▲ B_t ▲ boxVal) ▲ pairAppT)

theorem mkComp1_steps (h p : TreeTerm) :
    TreeSteps (mkComp1 ▲ h ▲ p) (K_t ▲ (pairAppT ▲ h ▲ (boxVal ▲ p))) :=
  ((TreeSteps.appL p (B_t_steps (B_t ▲ K_t) (B_t ▲ (C_t ▲ B_t ▲ boxVal) ▲ pairAppT) h)).trans
    (B_t_steps K_t (B_t ▲ (C_t ▲ B_t ▲ boxVal) ▲ pairAppT ▲ h) p)).trans
    (TreeSteps.appR K_t
      ((TreeSteps.appL p (B_t_steps (C_t ▲ B_t ▲ boxVal) pairAppT h)).trans
        ((TreeSteps.appL p (C_t_steps B_t boxVal (pairAppT ▲ h))).trans
          (B_t_steps (pairAppT ▲ h) boxVal p))))

/-- Helper `mkComp2Body h v →* pairAppT ▲ (h ▲ (getForkL ▲ v)) ▲ (getForkR ▲ v)`. -/
def mkComp2Body : TreeTerm :=
  B_t ▲ (C_t ▲ S_t ▲ getForkR) ▲ (B_t ▲ (B_t ▲ pairAppT) ▲ (C_t ▲ B_t ▲ getForkL))

theorem mkComp2Body_steps (h v : TreeTerm) :
    TreeSteps (mkComp2Body ▲ h ▲ v) (pairAppT ▲ (h ▲ (getForkL ▲ v)) ▲ (getForkR ▲ v)) := by
  have h1 : TreeSteps (mkComp2Body ▲ h)
      (S_t ▲ (B_t ▲ pairAppT ▲ (B_t ▲ h ▲ getForkL)) ▲ getForkR) :=
    (B_t_steps (C_t ▲ S_t ▲ getForkR) (B_t ▲ (B_t ▲ pairAppT) ▲ (C_t ▲ B_t ▲ getForkL)) h).trans
      ((C_t_steps S_t getForkR _).trans
        (TreeSteps.appL getForkR (TreeSteps.appR S_t
          ((B_t_steps (B_t ▲ pairAppT) (C_t ▲ B_t ▲ getForkL) h).trans
            (TreeSteps.appR (B_t ▲ pairAppT) (C_t_steps B_t getForkL h))))))
  exact ((TreeSteps.appL v h1).trans
    (S_t_steps (B_t ▲ pairAppT ▲ (B_t ▲ h ▲ getForkL)) getForkR v)).trans
    (TreeSteps.appL (getForkR ▲ v)
      ((B_t_steps pairAppT (B_t ▲ h ▲ getForkL) v).trans
        (TreeSteps.appR pairAppT (B_t_steps h getForkL v))))

def mkComp2 : TreeTerm := B_t ▲ (B_t ▲ K_t) ▲ (B_t ▲ (C_t ▲ B_t ▲ boxVal) ▲ mkComp2Body)

theorem mkComp2_steps (h p : TreeTerm) :
    TreeSteps (mkComp2 ▲ h ▲ p)
      (K_t ▲ (pairAppT ▲ (h ▲ (getForkL ▲ (boxVal ▲ p))) ▲ (getForkR ▲ (boxVal ▲ p)))) :=
  ((TreeSteps.appL p (B_t_steps (B_t ▲ K_t) (B_t ▲ (C_t ▲ B_t ▲ boxVal) ▲ mkComp2Body) h)).trans
    (B_t_steps K_t (B_t ▲ (C_t ▲ B_t ▲ boxVal) ▲ mkComp2Body ▲ h) p)).trans
    (TreeSteps.appR K_t
      ((TreeSteps.appL p (B_t_steps (C_t ▲ B_t ▲ boxVal) mkComp2Body h)).trans
        ((TreeSteps.appL p (C_t_steps B_t boxVal (mkComp2Body ▲ h))).trans
          ((B_t_steps (mkComp2Body ▲ h) boxVal p).trans (mkComp2Body_steps h (boxVal ▲ p))))))

/-- Stem sub-dispatcher for `F_tr`: handles `tagF0`, `tagS1`, `tagF1`. -/
def dispSF_stem_fn : TreeTerm :=
  B_t ▲ (S_t ▲ (B_t ▲ (triage3 ▲ K_t) ▲ (B_t ▲ K_t ▲ (mkComp1 ▲ S_tr)))) ▲
    (B_t ▲ (B_t ▲ (B_t ▲ K_t ▲ K_t)) ▲ mkComp1)

theorem dispSF_stem_fn_steps (F_self p : TreeTerm) :
    TreeSteps (dispSF_stem_fn ▲ F_self ▲ p)
      (triage3 ▲ K_t ▲ (K_t ▲ (mkComp1 ▲ S_tr ▲ p)) ▲ (K_t ▲ (K_t ▲ (mkComp1 ▲ F_self ▲ p)))) := by
  have h1 := B_t_steps (S_t ▲ (B_t ▲ (triage3 ▲ K_t) ▲ (B_t ▲ K_t ▲ (mkComp1 ▲ S_tr))))
    (B_t ▲ (B_t ▲ (B_t ▲ K_t ▲ K_t)) ▲ mkComp1) F_self
  have h2 := B_t_steps (B_t ▲ (B_t ▲ K_t ▲ K_t)) mkComp1 F_self
  have h3 := S_t_steps (B_t ▲ (triage3 ▲ K_t) ▲ (B_t ▲ K_t ▲ (mkComp1 ▲ S_tr)))
    (B_t ▲ (B_t ▲ K_t ▲ K_t) ▲ (mkComp1 ▲ F_self)) p
  have hL := (B_t_steps (triage3 ▲ K_t) (B_t ▲ K_t ▲ (mkComp1 ▲ S_tr)) p).trans
    (TreeSteps.appR (triage3 ▲ K_t) (B_t_steps K_t (mkComp1 ▲ S_tr) p))
  have hR := (B_t_steps (B_t ▲ K_t ▲ K_t) (mkComp1 ▲ F_self) p).trans
    (B_t_steps K_t K_t (mkComp1 ▲ F_self ▲ p))
  exact ((TreeSteps.appL p (h1.trans (TreeSteps.appR _ h2))).trans h3).trans
    (TreeSteps.app hL hR)

/-- Fork sub-dispatcher for `F_tr`: handles `tagS2`, `tagF2`. -/
def dispSF_fork_fn : TreeTerm :=
  B_t ▲ (B_t ▲ (B_t ▲ K_t)) ▲
    (B_t ▲ (C_t ▲ C_t ▲ (K_t ▲ (K_t ▲ K_t))) ▲
      (B_t ▲ (S_t ▲ (B_t ▲ triage3 ▲ (mkComp2 ▲ S_tr))) ▲ (B_t ▲ (B_t ▲ K_t) ▲ mkComp2)))

theorem dispSF_fork_fn_steps (F_self p : TreeTerm) :
    TreeSteps (dispSF_fork_fn ▲ F_self ▲ p)
      (B_t ▲ K_t ▲ (triage3 ▲ (mkComp2 ▲ S_tr ▲ p) ▲ (K_t ▲ (mkComp2 ▲ F_self ▲ p)) ▲ (K_t ▲ (K_t ▲ K_t)))) := by
  have hA : TreeSteps
      ((B_t ▲ (S_t ▲ (B_t ▲ triage3 ▲ (mkComp2 ▲ S_tr))) ▲ (B_t ▲ (B_t ▲ K_t) ▲ mkComp2)) ▲ F_self)
      (S_t ▲ (B_t ▲ triage3 ▲ (mkComp2 ▲ S_tr)) ▲ (B_t ▲ K_t ▲ (mkComp2 ▲ F_self))) :=
    (B_t_steps _ _ F_self).trans (TreeSteps.appR _ (B_t_steps (B_t ▲ K_t) mkComp2 F_self))
  have hB : TreeSteps
      ((B_t ▲ (C_t ▲ C_t ▲ (K_t ▲ (K_t ▲ K_t))) ▲
        (B_t ▲ (S_t ▲ (B_t ▲ triage3 ▲ (mkComp2 ▲ S_tr))) ▲ (B_t ▲ (B_t ▲ K_t) ▲ mkComp2))) ▲ F_self)
      (C_t ▲ (S_t ▲ (B_t ▲ triage3 ▲ (mkComp2 ▲ S_tr)) ▲ (B_t ▲ K_t ▲ (mkComp2 ▲ F_self))) ▲ (K_t ▲ (K_t ▲ K_t))) :=
    (B_t_steps _ _ F_self).trans
      ((TreeSteps.appR (C_t ▲ C_t ▲ (K_t ▲ (K_t ▲ K_t))) hA).trans
        (C_t_steps C_t (K_t ▲ (K_t ▲ K_t)) _))
  have hC : TreeSteps (dispSF_fork_fn ▲ F_self)
      (B_t ▲ (B_t ▲ K_t) ▲
        (C_t ▲ (S_t ▲ (B_t ▲ triage3 ▲ (mkComp2 ▲ S_tr)) ▲ (B_t ▲ K_t ▲ (mkComp2 ▲ F_self))) ▲ (K_t ▲ (K_t ▲ K_t)))) :=
    (B_t_steps (B_t ▲ (B_t ▲ K_t)) _ F_self).trans (TreeSteps.appR (B_t ▲ (B_t ▲ K_t)) hB)
  have hD : TreeSteps
      (C_t ▲ (S_t ▲ (B_t ▲ triage3 ▲ (mkComp2 ▲ S_tr)) ▲ (B_t ▲ K_t ▲ (mkComp2 ▲ F_self))) ▲ (K_t ▲ (K_t ▲ K_t)) ▲ p)
      (triage3 ▲ (mkComp2 ▲ S_tr ▲ p) ▲ (K_t ▲ (mkComp2 ▲ F_self ▲ p)) ▲ (K_t ▲ (K_t ▲ K_t))) :=
    (C_t_steps _ (K_t ▲ (K_t ▲ K_t)) p).trans
      (TreeSteps.appL (K_t ▲ (K_t ▲ K_t))
        ((S_t_steps (B_t ▲ triage3 ▲ (mkComp2 ▲ S_tr)) (B_t ▲ K_t ▲ (mkComp2 ▲ F_self)) p).trans
          (TreeSteps.app (B_t_steps triage3 (mkComp2 ▲ S_tr) p) (B_t_steps K_t (mkComp2 ▲ F_self) p))))
  exact ((TreeSteps.appL p hC).trans (B_t_steps (B_t ▲ K_t) _ p)).trans (TreeSteps.appR (B_t ▲ K_t) hD)

/-- Full 6-way dispatcher `dispSF_fn ▲ F_self ▲ p`. -/
def dispSF_fn : TreeTerm :=
  B_t ▲ (C_t ▲ S_t ▲ boxTag) ▲
    (S_t ▲ (B_t ▲ S_t ▲ (B_t ▲ (B_t ▲ (triage3 ▲ K_t)) ▲ dispSF_stem_fn)) ▲ dispSF_fork_fn)

theorem dispSF_fn_steps (F_self p : TreeTerm) :
    TreeSteps (dispSF_fn ▲ F_self ▲ p)
      (triageTree ▲ (boxTag ▲ p) ▲ K_t ▲
        (dispSF_stem_fn ▲ F_self ▲ p) ▲ (dispSF_fork_fn ▲ F_self ▲ p)) := by
  have h1 : TreeSteps (dispSF_fn ▲ F_self)
      (S_t ▲ (S_t ▲ (B_t ▲ (triage3 ▲ K_t) ▲ (dispSF_stem_fn ▲ F_self)) ▲ (dispSF_fork_fn ▲ F_self)) ▲ boxTag) :=
    (B_t_steps (C_t ▲ S_t ▲ boxTag) _ F_self).trans
      ((TreeSteps.appR (C_t ▲ S_t ▲ boxTag)
        ((S_t_steps _ dispSF_fork_fn F_self).trans
          (TreeSteps.appL (dispSF_fork_fn ▲ F_self)
            ((B_t_steps S_t (B_t ▲ (B_t ▲ (triage3 ▲ K_t)) ▲ dispSF_stem_fn) F_self).trans
              (TreeSteps.appR S_t (B_t_steps (B_t ▲ (triage3 ▲ K_t)) dispSF_stem_fn F_self)))))).trans
        (C_t_steps S_t boxTag _))
  have h2 : TreeSteps (dispSF_fn ▲ F_self ▲ p)
      (triage3 ▲ K_t ▲ (dispSF_stem_fn ▲ F_self ▲ p) ▲ (dispSF_fork_fn ▲ F_self ▲ p) ▲ (boxTag ▲ p)) :=
    ((TreeSteps.appL p h1).trans (S_t_steps _ boxTag p)).trans
      (TreeSteps.appL (boxTag ▲ p)
        ((S_t_steps (B_t ▲ (triage3 ▲ K_t) ▲ (dispSF_stem_fn ▲ F_self)) (dispSF_fork_fn ▲ F_self) p).trans
          (TreeSteps.appL (dispSF_fork_fn ▲ F_self ▲ p)
            (B_t_steps (triage3 ▲ K_t) (dispSF_stem_fn ▲ F_self) p))))
  exact h2.trans (triage3_steps K_t (dispSF_stem_fn ▲ F_self ▲ p) (dispSF_fork_fn ▲ F_self ▲ p) (boxTag ▲ p))

/-- `runF2_fn ▲ F_self ▲ (Δ ▲ tag ▲ (Δ ▲ p ▲ y)) ▲ z →* dispSF_fn ▲ F_self ▲ p ▲ y ▲ z`. -/
def runF2_fn : TreeTerm :=
  B_t ▲ (C_t ▲ B_t ▲ getForkR) ▲
    (B_t ▲ (C_t ▲ S_t ▲ getForkR) ▲ (B_t ▲ (C_t ▲ B_t ▲ getForkL) ▲ dispSF_fn))

theorem runF2_fn_steps (F_self tag p y z : TreeTerm) :
    TreeSteps (runF2_fn ▲ F_self ▲ (Δ ▲ tag ▲ (Δ ▲ p ▲ y)) ▲ z)
      (dispSF_fn ▲ F_self ▲ p ▲ y ▲ z) := by
  have h1 : TreeSteps (runF2_fn ▲ F_self)
      (B_t ▲ (S_t ▲ (B_t ▲ (dispSF_fn ▲ F_self) ▲ getForkL) ▲ getForkR) ▲ getForkR) :=
    (B_t_steps (C_t ▲ B_t ▲ getForkR) _ F_self).trans
      ((TreeSteps.appR (C_t ▲ B_t ▲ getForkR)
        ((B_t_steps (C_t ▲ S_t ▲ getForkR) _ F_self).trans
          ((TreeSteps.appR (C_t ▲ S_t ▲ getForkR)
            ((B_t_steps (C_t ▲ B_t ▲ getForkL) dispSF_fn F_self).trans
              (C_t_steps B_t getForkL (dispSF_fn ▲ F_self)))).trans
            (C_t_steps S_t getForkR _)))).trans
        (C_t_steps B_t getForkR _))
  have h2 : TreeSteps (runF2_fn ▲ F_self ▲ (Δ ▲ tag ▲ (Δ ▲ p ▲ y)))
      (dispSF_fn ▲ F_self ▲ p ▲ y) :=
    ((TreeSteps.appL _ h1).trans
      (B_t_steps (S_t ▲ (B_t ▲ (dispSF_fn ▲ F_self) ▲ getForkL) ▲ getForkR) getForkR (Δ ▲ tag ▲ (Δ ▲ p ▲ y)))).trans
      ((TreeSteps.appR _ (getForkR_fork tag (Δ ▲ p ▲ y))).trans
        ((S_t_steps (B_t ▲ (dispSF_fn ▲ F_self) ▲ getForkL) getForkR (Δ ▲ p ▲ y)).trans
          (TreeSteps.app
            ((B_t_steps (dispSF_fn ▲ F_self) getForkL (Δ ▲ p ▲ y)).trans
              (TreeSteps.appR (dispSF_fn ▲ F_self) (getForkL_fork p y)))
            (getForkR_fork p y))))
  exact TreeSteps.appL z h2

/-- `runF1_fn ▲ F_self ▲ (Δ ▲ tag ▲ x) ▲ y →* boxT tagF2 (Δ ▲ x ▲ y) (runF2_fn ▲ F_self)`. -/
def runF1_fn : TreeTerm :=
  B_t ▲ (C_t ▲ B_t ▲ (B_t ▲ Δ ▲ getForkR)) ▲
    (B_t ▲ B_t ▲ (B_t ▲ (C_t ▲ (mkBoxT ▲ tagF2)) ▲ runF2_fn))

theorem runF1_fn_steps (F_self tag x y : TreeTerm) :
    TreeSteps (runF1_fn ▲ F_self ▲ (Δ ▲ tag ▲ x) ▲ y)
      (boxT tagF2 (Δ ▲ x ▲ y) (runF2_fn ▲ F_self)) := by
  have h1 : TreeSteps (runF1_fn ▲ F_self)
      (B_t ▲ (B_t ▲ (C_t ▲ (mkBoxT ▲ tagF2) ▲ (runF2_fn ▲ F_self))) ▲ (B_t ▲ Δ ▲ getForkR)) :=
    (B_t_steps (C_t ▲ B_t ▲ (B_t ▲ Δ ▲ getForkR)) _ F_self).trans
      ((TreeSteps.appR (C_t ▲ B_t ▲ (B_t ▲ Δ ▲ getForkR))
        ((B_t_steps B_t (B_t ▲ (C_t ▲ (mkBoxT ▲ tagF2)) ▲ runF2_fn) F_self).trans
          (TreeSteps.appR B_t (B_t_steps (C_t ▲ (mkBoxT ▲ tagF2)) runF2_fn F_self)))).trans
        (C_t_steps B_t (B_t ▲ Δ ▲ getForkR) _))
  have h2 : TreeSteps (runF1_fn ▲ F_self ▲ (Δ ▲ tag ▲ x))
      (B_t ▲ (C_t ▲ (mkBoxT ▲ tagF2) ▲ (runF2_fn ▲ F_self)) ▲ (Δ ▲ x)) :=
    ((TreeSteps.appL _ h1).trans
      (B_t_steps (B_t ▲ (C_t ▲ (mkBoxT ▲ tagF2) ▲ (runF2_fn ▲ F_self))) (B_t ▲ Δ ▲ getForkR) (Δ ▲ tag ▲ x))).trans
      (TreeSteps.appR _ ((B_t_steps Δ getForkR (Δ ▲ tag ▲ x)).trans (TreeSteps.appR Δ (getForkR_fork tag x))))
  exact ((TreeSteps.appL y h2).trans
    (B_t_steps (C_t ▲ (mkBoxT ▲ tagF2) ▲ (runF2_fn ▲ F_self)) (Δ ▲ x) y)).trans
    ((C_t_steps (mkBoxT ▲ tagF2) (runF2_fn ▲ F_self) (Δ ▲ x ▲ y)).trans
      (mkBoxT_steps tagF2 (Δ ▲ x ▲ y) (runF2_fn ▲ F_self)))

/-- `runF0_fn ▲ F_self ▲ _ ▲ x →* boxT tagF1 x (runF1_fn ▲ F_self)`. -/
def runF0_fn : TreeTerm :=
  B_t ▲ K_t ▲ (B_t ▲ (C_t ▲ (mkBoxT ▲ tagF1)) ▲ runF1_fn)

theorem runF0_fn_steps (F_self p x : TreeTerm) :
    TreeSteps (runF0_fn ▲ F_self ▲ p ▲ x) (boxT tagF1 x (runF1_fn ▲ F_self)) := by
  have h1 : TreeSteps (runF0_fn ▲ F_self)
      (K_t ▲ (C_t ▲ (mkBoxT ▲ tagF1) ▲ (runF1_fn ▲ F_self))) :=
    (B_t_steps K_t (B_t ▲ (C_t ▲ (mkBoxT ▲ tagF1)) ▲ runF1_fn) F_self).trans
      (TreeSteps.appR K_t (B_t_steps (C_t ▲ (mkBoxT ▲ tagF1)) runF1_fn F_self))
  exact ((TreeSteps.appL x ((TreeSteps.appL p h1).trans (K_t_steps _ p))).trans
    (C_t_steps (mkBoxT ▲ tagF1) (runF1_fn ▲ F_self) x)).trans
    (mkBoxT_steps tagF1 x (runF1_fn ▲ F_self))

/-- Fixed-point step for `{S, F}`'s `F` combinator inside `{Δ}`. -/
def F_tr_step : TreeTerm := B_t ▲ (mkBoxT ▲ tagF0 ▲ Δ) ▲ runF0_fn

/-- `{S, F}`'s `F` combinator realized inside `{Δ}`. -/
def F_tr : TreeTerm := Theta_t ▲ F_tr_step

theorem F_tr_unfold : TreeSteps F_tr (boxT tagF0 Δ (runF0_fn ▲ F_tr)) :=
  (Theta_t_steps F_tr_step).trans
    ((B_t_steps (mkBoxT ▲ tagF0 ▲ Δ) runF0_fn F_tr).trans
      (mkBoxT_steps tagF0 Δ (runF0_fn ▲ F_tr)))

theorem F_tr_app1 (x : TreeTerm) : TreeSteps (F_tr ▲ x) (boxT tagF1 x (runF1_fn ▲ F_tr)) :=
  ((TreeSteps.appL x F_tr_unfold).trans (boxT_app tagF0 Δ (runF0_fn ▲ F_tr) x)).trans
    (runF0_fn_steps F_tr (Δ ▲ tagF0 ▲ Δ) x)

theorem F_tr_app2 (x y : TreeTerm) :
    TreeSteps (F_tr ▲ x ▲ y) (boxT tagF2 (Δ ▲ x ▲ y) (runF2_fn ▲ F_tr)) :=
  ((TreeSteps.appL y (F_tr_app1 x)).trans (boxT_app tagF1 x (runF1_fn ▲ F_tr) y)).trans
    (runF1_fn_steps F_tr tagF1 x y)

theorem F_tr_app3 (p y z : TreeTerm) :
    TreeSteps (F_tr ▲ p ▲ y ▲ z) (dispSF_fn ▲ F_tr ▲ p ▲ y ▲ z) :=
  ((TreeSteps.appL z (F_tr_app2 p y)).trans (boxT_app tagF2 (Δ ▲ p ▲ y) (runF2_fn ▲ F_tr) z)).trans
    (runF2_fn_steps F_tr tagF2 p y z)

theorem F_tr_atom_S (y z : TreeTerm) : TreeSteps (F_tr ▲ S_tr ▲ y ▲ z) y := by
  have h0 := F_tr_app3 S_tr y z
  have h1 : TreeSteps (dispSF_fn ▲ F_tr ▲ S_tr) K_t :=
    (dispSF_fn_steps F_tr S_tr).trans
      ((TreeSteps.appL _ (TreeSteps.appL _ (TreeSteps.appL K_t
        (TreeSteps.appR triageTree (boxTag_steps tagS0 Δ runS0))))).trans
        (triageTree_leaf K_t _ _))
  exact (h0.trans (TreeSteps.appL z (TreeSteps.appL y h1))).trans (K_t_steps y z)

theorem F_tr_atom_F (y z : TreeTerm) : TreeSteps (F_tr ▲ F_tr ▲ y ▲ z) y := by
  let bF := boxT tagF0 Δ (runF0_fn ▲ F_tr)
  have hinner : TreeSteps (F_tr ▲ F_tr ▲ y ▲ z) (F_tr ▲ bF ▲ y ▲ z) :=
    TreeSteps.appL z (TreeSteps.appL y (TreeSteps.appR F_tr F_tr_unfold))
  have h0 := hinner.trans (F_tr_app3 bF y z)
  have h1 : TreeSteps (dispSF_fn ▲ F_tr ▲ bF) (dispSF_stem_fn ▲ F_tr ▲ bF ▲ Δ) :=
    (dispSF_fn_steps F_tr bF).trans
      ((TreeSteps.appL _ (TreeSteps.appL _ (TreeSteps.appL K_t
        (TreeSteps.appR triageTree (boxTag_steps tagF0 Δ (runF0_fn ▲ F_tr)))))).trans
        (triageTree_stem Δ K_t _ _))
  have h2 : TreeSteps (dispSF_stem_fn ▲ F_tr ▲ bF ▲ Δ) K_t :=
    (TreeSteps.appL Δ (dispSF_stem_fn_steps F_tr bF)).trans
      ((triage3_steps K_t _ _ Δ).trans (triageTree_leaf K_t _ _))
  exact (h0.trans (TreeSteps.appL z (TreeSteps.appL y (h1.trans h2)))).trans (K_t_steps y z)

theorem F_tr_comp_S1 (x y z : TreeTerm) :
    TreeSteps (F_tr ▲ (S_tr ▲ x) ▲ y ▲ z) (z ▲ S_tr ▲ x) := by
  let b := boxT tagS1 x runS1
  have hinner : TreeSteps (F_tr ▲ (S_tr ▲ x) ▲ y ▲ z) (F_tr ▲ b ▲ y ▲ z) :=
    TreeSteps.appL z (TreeSteps.appL y (TreeSteps.appR F_tr (S_tr_app1 x)))
  have h0 := hinner.trans (F_tr_app3 b y z)
  have h1 : TreeSteps (dispSF_fn ▲ F_tr ▲ b) (dispSF_stem_fn ▲ F_tr ▲ b ▲ (Δ ▲ Δ)) :=
    (dispSF_fn_steps F_tr b).trans
      ((TreeSteps.appL _ (TreeSteps.appL _ (TreeSteps.appL K_t
        (TreeSteps.appR triageTree (boxTag_steps tagS1 x runS1))))).trans
        (triageTree_stem (Δ ▲ Δ) K_t _ _))
  have h2 : TreeSteps (dispSF_stem_fn ▲ F_tr ▲ b ▲ (Δ ▲ Δ)) (mkComp1 ▲ S_tr ▲ b) :=
    (TreeSteps.appL (Δ ▲ Δ) (dispSF_stem_fn_steps F_tr b)).trans
      ((triage3_steps K_t _ _ (Δ ▲ Δ)).trans
        ((triageTree_stem Δ K_t _ _).trans (K_t_steps (mkComp1 ▲ S_tr ▲ b) Δ)))
  have h3 : TreeSteps (mkComp1 ▲ S_tr ▲ b ▲ y ▲ z) (z ▲ S_tr ▲ x) :=
    ((TreeSteps.appL z (TreeSteps.appL y (mkComp1_steps S_tr b))).trans
      (TreeSteps.appL z (K_t_steps (pairAppT ▲ S_tr ▲ (boxVal ▲ b)) y))).trans
      ((pairAppT_steps S_tr (boxVal ▲ b) z).trans (TreeSteps.appR (z ▲ S_tr) (boxVal_steps tagS1 x runS1)))
  exact (h0.trans (TreeSteps.appL z (TreeSteps.appL y (h1.trans h2)))).trans h3

theorem F_tr_comp_F1 (x y z : TreeTerm) :
    TreeSteps (F_tr ▲ (F_tr ▲ x) ▲ y ▲ z) (z ▲ F_tr ▲ x) := by
  let b := boxT tagF1 x (runF1_fn ▲ F_tr)
  have hinner : TreeSteps (F_tr ▲ (F_tr ▲ x) ▲ y ▲ z) (F_tr ▲ b ▲ y ▲ z) :=
    TreeSteps.appL z (TreeSteps.appL y (TreeSteps.appR F_tr (F_tr_app1 x)))
  have h0 := hinner.trans (F_tr_app3 b y z)
  have h1 : TreeSteps (dispSF_fn ▲ F_tr ▲ b) (dispSF_stem_fn ▲ F_tr ▲ b ▲ (Δ ▲ Δ ▲ Δ)) :=
    (dispSF_fn_steps F_tr b).trans
      ((TreeSteps.appL _ (TreeSteps.appL _ (TreeSteps.appL K_t
        (TreeSteps.appR triageTree (boxTag_steps tagF1 x (runF1_fn ▲ F_tr)))))).trans
        (triageTree_stem (Δ ▲ Δ ▲ Δ) K_t _ _))
  have h2 : TreeSteps (dispSF_stem_fn ▲ F_tr ▲ b ▲ (Δ ▲ Δ ▲ Δ)) (mkComp1 ▲ F_tr ▲ b) :=
    (TreeSteps.appL (Δ ▲ Δ ▲ Δ) (dispSF_stem_fn_steps F_tr b)).trans
      ((triage3_steps K_t _ _ (Δ ▲ Δ ▲ Δ)).trans
        ((triageTree_fork Δ Δ K_t _ _).trans
          ((TreeSteps.appL Δ (K_t_steps (K_t ▲ (mkComp1 ▲ F_tr ▲ b)) Δ)).trans
            (K_t_steps (mkComp1 ▲ F_tr ▲ b) Δ))))
  have h3 : TreeSteps (mkComp1 ▲ F_tr ▲ b ▲ y ▲ z) (z ▲ F_tr ▲ x) :=
    ((TreeSteps.appL z (TreeSteps.appL y (mkComp1_steps F_tr b))).trans
      (TreeSteps.appL z (K_t_steps (pairAppT ▲ F_tr ▲ (boxVal ▲ b)) y))).trans
      ((pairAppT_steps F_tr (boxVal ▲ b) z).trans
        (TreeSteps.appR (z ▲ F_tr) (boxVal_steps tagF1 x (runF1_fn ▲ F_tr))))
  exact (h0.trans (TreeSteps.appL z (TreeSteps.appL y (h1.trans h2)))).trans h3

theorem F_tr_comp_S2 (a b y z : TreeTerm) :
    TreeSteps (F_tr ▲ (S_tr ▲ a ▲ b) ▲ y ▲ z) (z ▲ (S_tr ▲ a) ▲ b) := by
  let bx := boxT tagS2 (Δ ▲ a ▲ b) runS2
  have hinner : TreeSteps (F_tr ▲ (S_tr ▲ a ▲ b) ▲ y ▲ z) (F_tr ▲ bx ▲ y ▲ z) :=
    TreeSteps.appL z (TreeSteps.appL y (TreeSteps.appR F_tr (S_tr_app2 a b)))
  have h0 := hinner.trans (F_tr_app3 bx y z)
  have h1 : TreeSteps (dispSF_fn ▲ F_tr ▲ bx) (dispSF_fork_fn ▲ F_tr ▲ bx ▲ Δ ▲ Δ) :=
    (dispSF_fn_steps F_tr bx).trans
      ((TreeSteps.appL _ (TreeSteps.appL _ (TreeSteps.appL K_t
        (TreeSteps.appR triageTree (boxTag_steps tagS2 (Δ ▲ a ▲ b) runS2))))).trans
        (triageTree_fork Δ Δ K_t _ _))
  have h2 : TreeSteps (dispSF_fork_fn ▲ F_tr ▲ bx ▲ Δ ▲ Δ) (mkComp2 ▲ S_tr ▲ bx) :=
    (TreeSteps.appL Δ (TreeSteps.appL Δ (dispSF_fork_fn_steps F_tr bx))).trans
      ((TreeSteps.appL Δ (B_t_steps K_t _ Δ)).trans
        ((K_t_steps _ Δ).trans
          ((triage3_steps (mkComp2 ▲ S_tr ▲ bx) _ _ Δ).trans
            (triageTree_leaf (mkComp2 ▲ S_tr ▲ bx) _ _))))
  have hv := boxVal_steps tagS2 (Δ ▲ a ▲ b) runS2
  have hL : TreeSteps (getForkL ▲ (boxVal ▲ bx)) a :=
    (TreeSteps.appR getForkL hv).trans (getForkL_fork a b)
  have hR : TreeSteps (getForkR ▲ (boxVal ▲ bx)) b :=
    (TreeSteps.appR getForkR hv).trans (getForkR_fork a b)
  have h3 : TreeSteps (mkComp2 ▲ S_tr ▲ bx ▲ y ▲ z) (z ▲ (S_tr ▲ a) ▲ b) :=
    ((TreeSteps.appL z (TreeSteps.appL y (mkComp2_steps S_tr bx))).trans
      (TreeSteps.appL z (K_t_steps _ y))).trans
      ((pairAppT_steps (S_tr ▲ (getForkL ▲ (boxVal ▲ bx))) (getForkR ▲ (boxVal ▲ bx)) z).trans
        (TreeSteps.app (TreeSteps.appR z (TreeSteps.appR S_tr hL)) hR))
  exact (h0.trans (TreeSteps.appL z (TreeSteps.appL y (h1.trans h2)))).trans h3

theorem F_tr_comp_F2 (a b y z : TreeTerm) :
    TreeSteps (F_tr ▲ (F_tr ▲ a ▲ b) ▲ y ▲ z) (z ▲ (F_tr ▲ a) ▲ b) := by
  let bx := boxT tagF2 (Δ ▲ a ▲ b) (runF2_fn ▲ F_tr)
  have hinner : TreeSteps (F_tr ▲ (F_tr ▲ a ▲ b) ▲ y ▲ z) (F_tr ▲ bx ▲ y ▲ z) :=
    TreeSteps.appL z (TreeSteps.appL y (TreeSteps.appR F_tr (F_tr_app2 a b)))
  have h0 := hinner.trans (F_tr_app3 bx y z)
  have h1 : TreeSteps (dispSF_fn ▲ F_tr ▲ bx) (dispSF_fork_fn ▲ F_tr ▲ bx ▲ (Δ ▲ Δ) ▲ Δ) :=
    (dispSF_fn_steps F_tr bx).trans
      ((TreeSteps.appL _ (TreeSteps.appL _ (TreeSteps.appL K_t
        (TreeSteps.appR triageTree (boxTag_steps tagF2 (Δ ▲ a ▲ b) (runF2_fn ▲ F_tr)))))).trans
        (triageTree_fork (Δ ▲ Δ) Δ K_t _ _))
  have h2 : TreeSteps (dispSF_fork_fn ▲ F_tr ▲ bx ▲ (Δ ▲ Δ) ▲ Δ) (mkComp2 ▲ F_tr ▲ bx) :=
    (TreeSteps.appL Δ (TreeSteps.appL (Δ ▲ Δ) (dispSF_fork_fn_steps F_tr bx))).trans
      ((TreeSteps.appL Δ (B_t_steps K_t _ (Δ ▲ Δ))).trans
        ((K_t_steps _ Δ).trans
          ((triage3_steps (mkComp2 ▲ S_tr ▲ bx) (K_t ▲ (mkComp2 ▲ F_tr ▲ bx)) _ (Δ ▲ Δ)).trans
            ((triageTree_stem Δ (mkComp2 ▲ S_tr ▲ bx) (K_t ▲ (mkComp2 ▲ F_tr ▲ bx)) _).trans
              (K_t_steps (mkComp2 ▲ F_tr ▲ bx) Δ)))))
  have hv := boxVal_steps tagF2 (Δ ▲ a ▲ b) (runF2_fn ▲ F_tr)
  have hL : TreeSteps (getForkL ▲ (boxVal ▲ bx)) a :=
    (TreeSteps.appR getForkL hv).trans (getForkL_fork a b)
  have hR : TreeSteps (getForkR ▲ (boxVal ▲ bx)) b :=
    (TreeSteps.appR getForkR hv).trans (getForkR_fork a b)
  have h3 : TreeSteps (mkComp2 ▲ F_tr ▲ bx ▲ y ▲ z) (z ▲ (F_tr ▲ a) ▲ b) :=
    ((TreeSteps.appL z (TreeSteps.appL y (mkComp2_steps F_tr bx))).trans
      (TreeSteps.appL z (K_t_steps _ y))).trans
      ((pairAppT_steps (F_tr ▲ (getForkL ▲ (boxVal ▲ bx))) (getForkR ▲ (boxVal ▲ bx)) z).trans
        (TreeSteps.app (TreeSteps.appR z (TreeSteps.appR F_tr hL)) hR))
  exact (h0.trans (TreeSteps.appL z (TreeSteps.appL y (h1.trans h2)))).trans h3

/-- Sound translation `{S, F} → {Δ}`. -/
def trSF_tree : SFTerm → TreeTerm
  | .S => S_tr
  | .F => F_tr
  | .app f a => trSF_tree f ▲ trSF_tree a

theorem trSF_tree_step {t u : SFTerm} (h : SFStep t u) :
    TreeSteps (trSF_tree t) (trSF_tree u) := by
  induction h with
  | S x y z => exact S_tr_app3 (trSF_tree x) (trSF_tree y) (trSF_tree z)
  | F_atom y z ha =>
    cases ha with
    | S => exact F_tr_atom_S (trSF_tree y) (trSF_tree z)
    | F => exact F_tr_atom_F (trSF_tree y) (trSF_tree z)
  | F_comp y z hc =>
    cases hc with
    | S1 => exact F_tr_comp_S1 (trSF_tree _) (trSF_tree y) (trSF_tree z)
    | S2 => exact F_tr_comp_S2 (trSF_tree _) (trSF_tree _) (trSF_tree y) (trSF_tree z)
    | F1 => exact F_tr_comp_F1 (trSF_tree _) (trSF_tree y) (trSF_tree z)
    | F2 => exact F_tr_comp_F2 (trSF_tree _) (trSF_tree _) (trSF_tree y) (trSF_tree z)
  | appL a _ ih => exact TreeSteps.appL (trSF_tree a) ih
  | appR f _ ih => exact TreeSteps.appR (trSF_tree f) ih

theorem trSF_tree_steps {t u : SFTerm} (h : SFSteps t u) :
    TreeSteps (trSF_tree t) (trSF_tree u) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact (trSF_tree_step s).trans ih

theorem trSF_tree_conv {t u : SFTerm} (h : SFConv t u) :
    TreeConv (trSF_tree t) (trSF_tree u) := by
  induction h with
  | refl => exact .refl _
  | step s => exact treeConv_of_steps (trSF_tree_step s)
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end SFToTree

/-! ## Part 2: Live Intensional Structural Primitives in `{Δ}` (`eqTree`, `sizeTree`) -/

section StructuralPrimitives

/-! ### Live Structural Equality (`eqTree`) -/

/-- Boolean conjunction in `{Δ}`: `andTree ▲ b1 ▲ b2 →* b1 ▲ b2 ▲ falseT`. -/
def andTree : TreeTerm := B_t ▲ (C_t ▲ C_t ▲ falseT) ▲ I_t

theorem andTree_steps (b1 b2 : TreeTerm) : TreeSteps (andTree ▲ b1 ▲ b2) (b1 ▲ b2 ▲ falseT) :=
  ((TreeSteps.appL b2 (B_t_steps (C_t ▲ C_t ▲ falseT) I_t b1)).trans
    (TreeSteps.appL b2 (TreeSteps.appR (C_t ▲ C_t ▲ falseT) (I_t_steps b1)))).trans
    ((TreeSteps.appL b2 (C_t_steps C_t falseT b1)).trans (C_t_steps b1 falseT b2))

/-- `eqPair ▲ eqw ▲ eqx ▲ u ▲ v →* andTree ▲ (eqw ▲ u) ▲ (eqx ▲ v)`. -/
def eqPair : TreeTerm :=
  B_t ▲ (C_t ▲ B_t ▲ (C_t ▲ B_t)) ▲ (B_t ▲ (C_t ▲ B_t) ▲ (B_t ▲ andTree))

theorem eqPair_steps (eqw eqx u v : TreeTerm) :
    TreeSteps (eqPair ▲ eqw ▲ eqx ▲ u ▲ v) (andTree ▲ (eqw ▲ u) ▲ (eqx ▲ v)) := by
  have h1' : TreeSteps (eqPair ▲ eqw)
      (B_t ▲ (C_t ▲ B_t ▲ (B_t ▲ andTree ▲ eqw)) ▲ (C_t ▲ B_t)) :=
    (B_t_steps (C_t ▲ B_t ▲ (C_t ▲ B_t)) (B_t ▲ (C_t ▲ B_t) ▲ (B_t ▲ andTree)) eqw).trans
      ((TreeSteps.appR (C_t ▲ B_t ▲ (C_t ▲ B_t)) (B_t_steps (C_t ▲ B_t) (B_t ▲ andTree) eqw)).trans
        (C_t_steps B_t (C_t ▲ B_t) (C_t ▲ B_t ▲ (B_t ▲ andTree ▲ eqw))))
  have h2 : TreeSteps (eqPair ▲ eqw ▲ eqx)
      (B_t ▲ (C_t ▲ B_t ▲ eqx) ▲ (B_t ▲ andTree ▲ eqw)) :=
    ((TreeSteps.appL eqx h1').trans
      (B_t_steps (C_t ▲ B_t ▲ (B_t ▲ andTree ▲ eqw)) (C_t ▲ B_t) eqx)).trans
      (C_t_steps B_t (B_t ▲ andTree ▲ eqw) (C_t ▲ B_t ▲ eqx))
  have h3 : TreeSteps (eqPair ▲ eqw ▲ eqx ▲ u)
      (B_t ▲ (andTree ▲ (eqw ▲ u)) ▲ eqx) :=
    ((TreeSteps.appL u h2).trans (B_t_steps (C_t ▲ B_t ▲ eqx) (B_t ▲ andTree ▲ eqw) u)).trans
      ((TreeSteps.appR (C_t ▲ B_t ▲ eqx) (B_t_steps andTree eqw u)).trans
        (C_t_steps B_t eqx (andTree ▲ (eqw ▲ u))))
  exact (TreeSteps.appL v h3).trans (B_t_steps (andTree ▲ (eqw ▲ u)) eqx v)

/-- Leaf, stem, and fork branch combinators for `eqTree`. -/
def eqLeafT : TreeTerm := triage3 ▲ trueT ▲ (K_t ▲ falseT) ▲ (K_t ▲ (K_t ▲ falseT))

def eqStemT : TreeTerm :=
  B_t ▲ (B_t ▲ (C_t ▲ (triage3 ▲ falseT) ▲ (K_t ▲ (K_t ▲ falseT)))) ▲ I_t

theorem eqStemT_steps (eq x N : TreeTerm) :
    TreeSteps (eqStemT ▲ eq ▲ x ▲ N)
      (triageTree ▲ N ▲ falseT ▲ (eq ▲ x) ▲ (K_t ▲ (K_t ▲ falseT))) := by
  have h1 : TreeSteps (eqStemT ▲ eq ▲ x)
      (triage3 ▲ falseT ▲ (eq ▲ x) ▲ (K_t ▲ (K_t ▲ falseT))) :=
    ((TreeSteps.appL x ((B_t_steps (B_t ▲ (C_t ▲ (triage3 ▲ falseT) ▲ (K_t ▲ (K_t ▲ falseT)))) I_t eq).trans
      (TreeSteps.appR _ (I_t_steps eq)))).trans
      (B_t_steps (C_t ▲ (triage3 ▲ falseT) ▲ (K_t ▲ (K_t ▲ falseT))) eq x)).trans
      (C_t_steps (triage3 ▲ falseT) (K_t ▲ (K_t ▲ falseT)) (eq ▲ x))
  exact (TreeSteps.appL N h1).trans (triage3_steps falseT (eq ▲ x) (K_t ▲ (K_t ▲ falseT)) N)

def eqForkT : TreeTerm :=
  S_t ▲ (B_t ▲ B_t ▲ (C_t ▲ B_t)) ▲
    (B_t ▲ (B_t ▲ (B_t ▲ (triage3 ▲ falseT ▲ (K_t ▲ falseT)))) ▲ (B_t ▲ eqPair))

theorem eqForkT_steps (eq w x N : TreeTerm) :
    TreeSteps (eqForkT ▲ eq ▲ w ▲ x ▲ N)
      (triageTree ▲ N ▲ falseT ▲ (K_t ▲ falseT) ▲ (eqPair ▲ (eq ▲ w) ▲ (eq ▲ x))) := by
  let tF := triage3 ▲ falseT ▲ (K_t ▲ falseT)
  have h1 : TreeSteps (eqForkT ▲ eq)
      (B_t ▲ (C_t ▲ B_t ▲ eq) ▲ (B_t ▲ (B_t ▲ tF) ▲ (B_t ▲ eqPair ▲ eq))) :=
    (S_t_steps (B_t ▲ B_t ▲ (C_t ▲ B_t))
      (B_t ▲ (B_t ▲ (B_t ▲ tF)) ▲ (B_t ▲ eqPair)) eq).trans
      (TreeSteps.app
        (B_t_steps B_t (C_t ▲ B_t) eq)
        ((B_t_steps (B_t ▲ (B_t ▲ tF)) (B_t ▲ eqPair) eq).trans
          (TreeSteps.appR (B_t ▲ (B_t ▲ tF)) (TreeSteps.refl _))))
  have h2 : TreeSteps (eqForkT ▲ eq ▲ w)
      (B_t ▲ (B_t ▲ tF ▲ (eqPair ▲ (eq ▲ w))) ▲ eq) :=
    ((TreeSteps.appL w h1).trans
      (B_t_steps (C_t ▲ B_t ▲ eq) (B_t ▲ (B_t ▲ tF) ▲ (B_t ▲ eqPair ▲ eq)) w)).trans
      ((TreeSteps.appR (C_t ▲ B_t ▲ eq)
        ((B_t_steps (B_t ▲ tF) (B_t ▲ eqPair ▲ eq) w).trans
          (TreeSteps.appR (B_t ▲ tF) (B_t_steps eqPair eq w)))).trans
        (C_t_steps B_t eq (B_t ▲ tF ▲ (eqPair ▲ (eq ▲ w)))))
  have h3 : TreeSteps (eqForkT ▲ eq ▲ w ▲ x) (tF ▲ (eqPair ▲ (eq ▲ w) ▲ (eq ▲ x))) :=
    ((TreeSteps.appL x h2).trans (B_t_steps (B_t ▲ tF ▲ (eqPair ▲ (eq ▲ w))) eq x)).trans
      (B_t_steps tF (eqPair ▲ (eq ▲ w)) (eq ▲ x))
  exact (TreeSteps.appL N h3).trans
    (triage3_steps falseT (K_t ▲ falseT) (eqPair ▲ (eq ▲ w) ▲ (eq ▲ x)) N)

/-- Fixed-point step for live structural equality `eqTree`. -/
def eqStepT : TreeTerm :=
  S_t ▲ (B_t ▲ (triage3 ▲ eqLeafT) ▲ eqStemT) ▲ eqForkT

/-- **Live structural equality combinator in `{Δ}`**. -/
def eqTree : TreeTerm := Theta_t ▲ eqStepT

theorem eqTree_unfold (M N : TreeTerm) :
    TreeSteps (eqTree ▲ M ▲ N)
      (triageTree ▲ M ▲ eqLeafT ▲ (eqStemT ▲ eqTree) ▲ (eqForkT ▲ eqTree) ▲ N) := by
  have h0 : TreeSteps eqTree (eqStepT ▲ eqTree) := Theta_t_steps eqStepT
  have h1 : TreeSteps (eqStepT ▲ eqTree)
      (triage3 ▲ eqLeafT ▲ (eqStemT ▲ eqTree) ▲ (eqForkT ▲ eqTree)) :=
    (S_t_steps (B_t ▲ (triage3 ▲ eqLeafT) ▲ eqStemT) eqForkT eqTree).trans
      (TreeSteps.appL (eqForkT ▲ eqTree) (B_t_steps (triage3 ▲ eqLeafT) eqStemT eqTree))
  exact (TreeSteps.appL N (TreeSteps.appL M (h0.trans h1))).trans
    (TreeSteps.appL N (triage3_steps eqLeafT (eqStemT ▲ eqTree) (eqForkT ▲ eqTree) M))

/-- **`eqTree_spec`**: `eqTree` decides exact syntactic equality on ALL normal trees (`TreeNorm`). -/
theorem eqTree_spec {M N : TreeTerm} (hM : TreeNorm M) (hN : TreeNorm N) :
    (M = N → TreeSteps (eqTree ▲ M ▲ N) trueT) ∧
    (M ≠ N → TreeSteps (eqTree ▲ M ▲ N) falseT) := by
  induction hM generalizing N with
  | leaf =>
    cases hN with
    | leaf =>
      refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
      exact ((eqTree_unfold Δ Δ).trans
        (TreeSteps.appL Δ (triageTree_leaf eqLeafT (eqStemT ▲ eqTree) (eqForkT ▲ eqTree)))).trans
        ((triage3_steps trueT (K_t ▲ falseT) (K_t ▲ (K_t ▲ falseT)) Δ).trans
          (triageTree_leaf trueT (K_t ▲ falseT) (K_t ▲ (K_t ▲ falseT))))
    | @stem y _ =>
      refine ⟨(fun h => by cases h), fun _ => ?_⟩
      exact ((eqTree_unfold Δ (Δ ▲ y)).trans
        (TreeSteps.appL (Δ ▲ y) (triageTree_leaf eqLeafT (eqStemT ▲ eqTree) (eqForkT ▲ eqTree)))).trans
        ((triage3_steps trueT (K_t ▲ falseT) (K_t ▲ (K_t ▲ falseT)) (Δ ▲ y)).trans
          ((triageTree_stem y trueT (K_t ▲ falseT) (K_t ▲ (K_t ▲ falseT))).trans (K_t_steps falseT y)))
    | @fork u v _ _ =>
      refine ⟨(fun h => by cases h), fun _ => ?_⟩
      exact ((eqTree_unfold Δ (Δ ▲ u ▲ v)).trans
        (TreeSteps.appL (Δ ▲ u ▲ v) (triageTree_leaf eqLeafT (eqStemT ▲ eqTree) (eqForkT ▲ eqTree)))).trans
        ((triage3_steps trueT (K_t ▲ falseT) (K_t ▲ (K_t ▲ falseT)) (Δ ▲ u ▲ v)).trans
          ((triageTree_fork u v trueT (K_t ▲ falseT) (K_t ▲ (K_t ▲ falseT))).trans
            ((TreeSteps.appL v (K_t_steps (K_t ▲ falseT) u)).trans (K_t_steps falseT v))))
  | @stem x hx ihx =>
    have hst : TreeSteps (eqTree ▲ (Δ ▲ x) ▲ N)
        (triageTree ▲ N ▲ falseT ▲ (eqTree ▲ x) ▲ (K_t ▲ (K_t ▲ falseT))) :=
      ((eqTree_unfold (Δ ▲ x) N).trans
        (TreeSteps.appL N (triageTree_stem x eqLeafT (eqStemT ▲ eqTree) (eqForkT ▲ eqTree)))).trans
        (eqStemT_steps eqTree x N)
    cases hN with
    | leaf =>
      refine ⟨(fun h => by cases h), fun _ => ?_⟩
      exact hst.trans (triageTree_leaf falseT (eqTree ▲ x) (K_t ▲ (K_t ▲ falseT)))
    | @stem y hy =>
      have hrec := ihx hy
      refine ⟨fun heq => ?_, fun hne => ?_⟩
      · cases heq
        exact (hst.trans (triageTree_stem x falseT (eqTree ▲ x) (K_t ▲ (K_t ▲ falseT)))).trans
          (hrec.1 rfl)
      · have hxy : x ≠ y := fun h => hne (by rw [h])
        exact (hst.trans (triageTree_stem y falseT (eqTree ▲ x) (K_t ▲ (K_t ▲ falseT)))).trans
          (hrec.2 hxy)
    | @fork u v _ _ =>
      refine ⟨(fun h => by cases h), fun _ => ?_⟩
      exact (hst.trans (triageTree_fork u v falseT (eqTree ▲ x) (K_t ▲ (K_t ▲ falseT)))).trans
        ((TreeSteps.appL v (K_t_steps (K_t ▲ falseT) u)).trans (K_t_steps falseT v))
  | @fork w x hw hx ihw ihx =>
    have hfk : TreeSteps (eqTree ▲ (Δ ▲ w ▲ x) ▲ N)
        (triageTree ▲ N ▲ falseT ▲ (K_t ▲ falseT) ▲ (eqPair ▲ (eqTree ▲ w) ▲ (eqTree ▲ x))) :=
      ((eqTree_unfold (Δ ▲ w ▲ x) N).trans
        (TreeSteps.appL N (triageTree_fork w x eqLeafT (eqStemT ▲ eqTree) (eqForkT ▲ eqTree)))).trans
        (eqForkT_steps eqTree w x N)
    cases hN with
    | leaf =>
      refine ⟨(fun h => by cases h), fun _ => ?_⟩
      exact hfk.trans (triageTree_leaf falseT (K_t ▲ falseT) _)
    | @stem y _ =>
      refine ⟨(fun h => by cases h), fun _ => ?_⟩
      exact (hfk.trans (triageTree_stem y falseT (K_t ▲ falseT) _)).trans (K_t_steps falseT y)
    | @fork u v hu hv =>
      have hstep : TreeSteps (eqTree ▲ (Δ ▲ w ▲ x) ▲ (Δ ▲ u ▲ v))
          ((eqTree ▲ w ▲ u) ▲ (eqTree ▲ x ▲ v) ▲ falseT) :=
        ((hfk.trans (triageTree_fork u v falseT (K_t ▲ falseT) _)).trans
          (eqPair_steps (eqTree ▲ w) (eqTree ▲ x) u v)).trans
          (andTree_steps (eqTree ▲ w ▲ u) (eqTree ▲ x ▲ v))
      have rw_ := ihw hu
      have rx_ := ihx hv
      refine ⟨fun heq => ?_, fun hne => ?_⟩
      · cases heq
        exact (hstep.trans (TreeSteps.appL falseT (TreeSteps.app (rw_.1 rfl) (rx_.1 rfl)))).trans
          (trueT_steps trueT falseT)
      · by_cases hwu : w = u
        · subst hwu
          have hxv : x ≠ v := fun h => hne (by rw [h])
          exact (hstep.trans (TreeSteps.appL falseT (TreeSteps.app (rw_.1 rfl) (rx_.2 hxv)))).trans
            (trueT_steps falseT falseT)
        · exact (hstep.trans (TreeSteps.appL falseT (TreeSteps.appL (eqTree ▲ x ▲ v) (rw_.2 hwu)))).trans
            (falseT_steps (eqTree ▲ x ▲ v) falseT)

theorem eqTree_eq {M : TreeTerm} (hM : TreeNorm M) : TreeSteps (eqTree ▲ M ▲ M) trueT :=
  (eqTree_spec hM hM).1 rfl

theorem eqTree_ne {M N : TreeTerm} (hM : TreeNorm M) (hN : TreeNorm N) (hne : M ≠ N) :
    TreeSteps (eqTree ▲ M ▲ N) falseT :=
  (eqTree_spec hM hN).2 hne

/-- Equational iff upgrade: `TreeConv (eqTree ▲ M ▲ N) trueT ↔ M = N` on normal trees. -/
theorem eqTree_conv_true_iff {M N : TreeTerm} (hM : TreeNorm M) (hN : TreeNorm N) :
    TreeConv (eqTree ▲ M ▲ N) trueT ↔ M = N := by
  constructor
  · intro hc
    by_cases h : M = N
    · exact h
    · exact False.elim (not_treeConv_true_false (hc.symm.trans (treeConv_of_steps (eqTree_ne hM hN h))))
  · intro h; subst h; exact treeConv_of_steps (eqTree_eq hM)

/-- Equational iff upgrade: `TreeConv (eqTree ▲ M ▲ N) falseT ↔ M ≠ N` on normal trees. -/
theorem eqTree_conv_false_iff {M N : TreeTerm} (hM : TreeNorm M) (hN : TreeNorm N) :
    TreeConv (eqTree ▲ M ▲ N) falseT ↔ M ≠ N := by
  constructor
  · intro hc heq; subst heq
    exact not_treeConv_true_false ((treeConv_of_steps (eqTree_eq hM)).symm.trans hc)
  · intro hne; exact treeConv_of_steps (eqTree_ne hM hN hne)

/-! ### Live Structural Size (`sizeTree`) -/

/-- Node/leaf count of a `TreeTerm`. -/
def treeSize : TreeTerm → Nat
  | .node => 1
  | .app f a => treeSize f + treeSize a

/-- Iterated application `iterTree f n x` in `{Δ}` (Church numeral body). -/
def iterTree (f : TreeTerm) : Nat → TreeTerm → TreeTerm
  | 0, x => x
  | n + 1, x => f ▲ iterTree f n x

theorem iterTree_add (f : TreeTerm) (m n : Nat) (x : TreeTerm) :
    iterTree f (m + n) x = iterTree f m (iterTree f n x) := by
  induction m with
  | zero => simp [iterTree]
  | succ m ih => simp [Nat.succ_add, iterTree, ih]

/-- Stem branch for `sizeTree`: `szStem ▲ sz ▲ a ▲ f ▲ x →* f ▲ (sz ▲ a ▲ f ▲ x)`. -/
def szStem : TreeTerm := B_t ▲ (S_t ▲ B_t)

theorem szStem_steps (sz a f x : TreeTerm) :
    TreeSteps (szStem ▲ sz ▲ a ▲ f ▲ x) (f ▲ (sz ▲ a ▲ f ▲ x)) :=
  ((TreeSteps.appL x (TreeSteps.appL f (B_t_steps (S_t ▲ B_t) sz a))).trans
    (TreeSteps.appL x (S_t_steps B_t (sz ▲ a) f))).trans (B_t_steps f (sz ▲ a ▲ f) x)

/-- Fork branch for `sizeTree`:
`szFork ▲ sz ▲ w ▲ a ▲ f ▲ x →* f ▲ (sz ▲ w ▲ f ▲ (sz ▲ a ▲ f ▲ x))`. -/
def szFork : TreeTerm :=
  S_t ▲ (B_t ▲ B_t ▲ (C_t ▲ B_t)) ▲
    (B_t ▲ (B_t ▲ S_t) ▲ (B_t ▲ (B_t ▲ (B_t ▲ B_t)) ▲ szStem))

theorem szFork_steps (sz w a f x : TreeTerm) :
    TreeSteps (szFork ▲ sz ▲ w ▲ a ▲ f ▲ x) (f ▲ (sz ▲ w ▲ f ▲ (sz ▲ a ▲ f ▲ x))) := by
  have h1 : TreeSteps (szFork ▲ sz)
      (B_t ▲ (C_t ▲ B_t ▲ sz) ▲ (B_t ▲ S_t ▲ (B_t ▲ (B_t ▲ B_t) ▲ (szStem ▲ sz)))) :=
    (S_t_steps (B_t ▲ B_t ▲ (C_t ▲ B_t))
      (B_t ▲ (B_t ▲ S_t) ▲ (B_t ▲ (B_t ▲ (B_t ▲ B_t)) ▲ szStem)) sz).trans
      (TreeSteps.app
        (B_t_steps B_t (C_t ▲ B_t) sz)
        ((B_t_steps (B_t ▲ S_t) (B_t ▲ (B_t ▲ (B_t ▲ B_t)) ▲ szStem) sz).trans
          (TreeSteps.appR (B_t ▲ S_t) (B_t_steps (B_t ▲ (B_t ▲ B_t)) szStem sz))))
  have h2 : TreeSteps (szFork ▲ sz ▲ w)
      (B_t ▲ (S_t ▲ (B_t ▲ B_t ▲ (szStem ▲ sz ▲ w))) ▲ sz) :=
    ((TreeSteps.appL w h1).trans
      (B_t_steps (C_t ▲ B_t ▲ sz) (B_t ▲ S_t ▲ (B_t ▲ (B_t ▲ B_t) ▲ (szStem ▲ sz))) w)).trans
      ((TreeSteps.appR (C_t ▲ B_t ▲ sz)
        ((B_t_steps S_t (B_t ▲ (B_t ▲ B_t) ▲ (szStem ▲ sz)) w).trans
          (TreeSteps.appR S_t (B_t_steps (B_t ▲ B_t) (szStem ▲ sz) w)))).trans
        (C_t_steps B_t sz _))
  have h3 : TreeSteps (szFork ▲ sz ▲ w ▲ a)
      (S_t ▲ (B_t ▲ B_t ▲ (szStem ▲ sz ▲ w)) ▲ (sz ▲ a)) :=
    (TreeSteps.appL a h2).trans (B_t_steps (S_t ▲ (B_t ▲ B_t ▲ (szStem ▲ sz ▲ w))) sz a)
  have h4 : TreeSteps (szFork ▲ sz ▲ w ▲ a ▲ f ▲ x)
      (szStem ▲ sz ▲ w ▲ f ▲ (sz ▲ a ▲ f ▲ x)) :=
    ((TreeSteps.appL x ((TreeSteps.appL f h3).trans
      (S_t_steps (B_t ▲ B_t ▲ (szStem ▲ sz ▲ w)) (sz ▲ a) f))).trans
      (TreeSteps.appL x (TreeSteps.appL (sz ▲ a ▲ f) (B_t_steps B_t (szStem ▲ sz ▲ w) f)))).trans
      (B_t_steps (szStem ▲ sz ▲ w ▲ f) (sz ▲ a ▲ f) x)
  exact h4.trans (szStem_steps sz w f (sz ▲ a ▲ f ▲ x))

/-- Fixed-point step for `sizeTree`. -/
def sizeStepT : TreeTerm := S_t ▲ (B_t ▲ (triage3 ▲ I_t) ▲ szStem) ▲ szFork

/-- **Live syntactic size (node-count) combinator in `{Δ}`**. -/
def sizeTree : TreeTerm := Theta_t ▲ sizeStepT

theorem sizeTree_unfold (M f x : TreeTerm) :
    TreeSteps (sizeTree ▲ M ▲ f ▲ x)
      (triageTree ▲ M ▲ I_t ▲ (szStem ▲ sizeTree) ▲ (szFork ▲ sizeTree) ▲ f ▲ x) := by
  have h0 : TreeSteps sizeTree (sizeStepT ▲ sizeTree) := Theta_t_steps sizeStepT
  have h1 : TreeSteps (sizeStepT ▲ sizeTree)
      (triage3 ▲ I_t ▲ (szStem ▲ sizeTree) ▲ (szFork ▲ sizeTree)) :=
    (S_t_steps (B_t ▲ (triage3 ▲ I_t) ▲ szStem) szFork sizeTree).trans
      (TreeSteps.appL (szFork ▲ sizeTree) (B_t_steps (triage3 ▲ I_t) szStem sizeTree))
  exact (TreeSteps.appL x (TreeSteps.appL f (TreeSteps.appL M (h0.trans h1)))).trans
    (TreeSteps.appL x (TreeSteps.appL f (triage3_steps I_t (szStem ▲ sizeTree) (szFork ▲ sizeTree) M)))

/-- **`sizeTree_spec`**: `sizeTree` computes `treeSize M` as a Church numeral on ALL normal trees! -/
theorem sizeTree_spec {M : TreeTerm} (hM : TreeNorm M) (f x : TreeTerm) :
    TreeSteps (sizeTree ▲ M ▲ f ▲ x) (iterTree f (treeSize M) x) := by
  induction hM generalizing x with
  | leaf =>
    exact ((sizeTree_unfold Δ f x).trans
      (TreeSteps.appL x (TreeSteps.appL f (triageTree_leaf I_t (szStem ▲ sizeTree) (szFork ▲ sizeTree))))).trans
      (TreeSteps.appL x (I_t_steps f))
  | @stem a ha iha =>
    have h1 := ((sizeTree_unfold (Δ ▲ a) f x).trans
      (TreeSteps.appL x (TreeSteps.appL f (triageTree_stem a I_t (szStem ▲ sizeTree) (szFork ▲ sizeTree))))).trans
      (szStem_steps sizeTree a f x)
    have h2 : treeSize (Δ ▲ a) = 1 + treeSize a := rfl
    rw [h2, Nat.one_add]
    exact h1.trans (TreeSteps.appR f (iha x))
  | @fork w a hw ha ihw iha =>
    have h1 := ((sizeTree_unfold (Δ ▲ w ▲ a) f x).trans
      (TreeSteps.appL x (TreeSteps.appL f (triageTree_fork w a I_t (szStem ▲ sizeTree) (szFork ▲ sizeTree))))).trans
      (szFork_steps sizeTree w a f x)
    have h2 : treeSize (Δ ▲ w ▲ a) = (1 + treeSize w) + treeSize a := rfl
    rw [h2, Nat.add_assoc, Nat.one_add, iterTree, iterTree_add]
    exact h1.trans (TreeSteps.appR f
      ((TreeSteps.appR (sizeTree ▲ w ▲ f) (iha x)).trans (ihw (iterTree f (treeSize a) x))))

end StructuralPrimitives

/-! ## Part 3: Live Quotation (`quoteTree`), Self-Evaluator (`evalTree`), & `{Δ} ↛ SKI` -/

section QuotationAndSelfEval

/-- Canonical normal-tree AST encoding of ANY `TreeTerm`:
- leaf `Δ` ↦ stem `Δ ▲ Δ` (`K_t`),
- application `a ▲ b` ↦ fork `Δ ▲ (astTree a) ▲ (astTree b)`. -/
def astTree : TreeTerm → TreeTerm
  | .node => Δ ▲ Δ
  | .app a b => Δ ▲ astTree a ▲ astTree b

theorem astTree_norm (M : TreeTerm) : TreeNorm (astTree M) := by
  induction M with
  | node => exact .stem .leaf
  | app a b iha ihb => exact .fork iha ihb

theorem astTree_inj {M N : TreeTerm} (h : astTree M = astTree N) : M = N := by
  induction M generalizing N with
  | node =>
    cases N with
    | node => rfl
    | app _ _ => simp [astTree] at h
  | app a b iha ihb =>
    cases N with
    | node => simp [astTree] at h
    | app c d =>
      simp [astTree] at h
      rw [iha h.1, ihb h.2]

/-- Fork branch for `evalTree`: `evalFork ▲ ev ▲ u ▲ v →* (ev ▲ u) ▲ (ev ▲ v)`. -/
def evalFork : TreeTerm := S_t ▲ (B_t ▲ B_t ▲ (C_t ▲ B_t)) ▲ I_t

theorem evalFork_steps (ev u v : TreeTerm) :
    TreeSteps (evalFork ▲ ev ▲ u ▲ v) ((ev ▲ u) ▲ (ev ▲ v)) := by
  have h1 : TreeSteps (evalFork ▲ ev) (B_t ▲ (C_t ▲ B_t ▲ ev) ▲ ev) :=
    (S_t_steps (B_t ▲ B_t ▲ (C_t ▲ B_t)) I_t ev).trans
      (TreeSteps.app (B_t_steps B_t (C_t ▲ B_t) ev) (I_t_steps ev))
  exact (((TreeSteps.appL v (TreeSteps.appL u h1)).trans
    (TreeSteps.appL v (B_t_steps (C_t ▲ B_t ▲ ev) ev u))).trans
    (TreeSteps.appL v (C_t_steps B_t ev (ev ▲ u)))).trans (B_t_steps (ev ▲ u) ev v)

/-- Fixed-point step for the `{Δ}` self-evaluator `evalTree`. -/
def evalStepT : TreeTerm := B_t ▲ (triage3 ▲ Δ ▲ (K_t ▲ Δ)) ▲ evalFork

/-- **Self-evaluator `evalTree` in `{Δ}`**. -/
def evalTree : TreeTerm := Theta_t ▲ evalStepT

/-- **`evalTree_spec`**: `evalTree ▲ (astTree M) →* M` for ALL `TreeTerm M` (even divergent terms!). -/
theorem evalTree_spec (M : TreeTerm) : TreeSteps (evalTree ▲ astTree M) M := by
  have hunf : ∀ t : TreeTerm,
      TreeSteps (evalTree ▲ t) (triageTree ▲ t ▲ Δ ▲ (K_t ▲ Δ) ▲ (evalFork ▲ evalTree)) := fun t =>
    ((TreeSteps.appL t (Theta_t_steps evalStepT)).trans
      (TreeSteps.appL t (B_t_steps (triage3 ▲ Δ ▲ (K_t ▲ Δ)) evalFork evalTree))).trans
      (triage3_steps Δ (K_t ▲ Δ) (evalFork ▲ evalTree) t)
  induction M with
  | node =>
    exact ((hunf (Δ ▲ Δ)).trans (triageTree_stem Δ Δ (K_t ▲ Δ) (evalFork ▲ evalTree))).trans
      (K_t_steps Δ Δ)
  | app a b iha ihb =>
    exact (((hunf (Δ ▲ astTree a ▲ astTree b)).trans
      (triageTree_fork (astTree a) (astTree b) Δ (K_t ▲ Δ) (evalFork ▲ evalTree))).trans
      (evalFork_steps evalTree (astTree a) (astTree b))).trans (TreeSteps.app iha ihb)

/-- Stem branch for `quoteTree`: `qtStem ▲ qt ▲ x →* Δ ▲ (Δ ▲ Δ) ▲ (qt ▲ x)`. -/
def qtStem : TreeTerm := B_t ▲ (Δ ▲ (Δ ▲ Δ))

theorem qtStem_steps (qt x : TreeTerm) :
    TreeSteps (qtStem ▲ qt ▲ x) (Δ ▲ (Δ ▲ Δ) ▲ (qt ▲ x)) :=
  B_t_steps (Δ ▲ (Δ ▲ Δ)) qt x

/-- Fork branch for `quoteTree`:
`qtFork ▲ qt ▲ w ▲ x →* Δ ▲ (Δ ▲ (Δ ▲ Δ) ▲ (qt ▲ w)) ▲ (qt ▲ x)`. -/
def qtFork : TreeTerm :=
  S_t ▲ (B_t ▲ B_t ▲ (C_t ▲ B_t)) ▲ (B_t ▲ (B_t ▲ Δ) ▲ qtStem)

theorem qtFork_steps (qt w x : TreeTerm) :
    TreeSteps (qtFork ▲ qt ▲ w ▲ x) (Δ ▲ (Δ ▲ (Δ ▲ Δ) ▲ (qt ▲ w)) ▲ (qt ▲ x)) := by
  have h1 : TreeSteps (qtFork ▲ qt) (B_t ▲ (C_t ▲ B_t ▲ qt) ▲ (B_t ▲ Δ ▲ (qtStem ▲ qt))) :=
    (S_t_steps (B_t ▲ B_t ▲ (C_t ▲ B_t)) (B_t ▲ (B_t ▲ Δ) ▲ qtStem) qt).trans
      (TreeSteps.app (B_t_steps B_t (C_t ▲ B_t) qt) (B_t_steps (B_t ▲ Δ) qtStem qt))
  have h2 : TreeSteps (qtFork ▲ qt ▲ w) (B_t ▲ (Δ ▲ (Δ ▲ (Δ ▲ Δ) ▲ (qt ▲ w))) ▲ qt) :=
    ((TreeSteps.appL w h1).trans (B_t_steps (C_t ▲ B_t ▲ qt) (B_t ▲ Δ ▲ (qtStem ▲ qt)) w)).trans
      ((TreeSteps.appR (C_t ▲ B_t ▲ qt)
        ((B_t_steps Δ (qtStem ▲ qt) w).trans (TreeSteps.appR Δ (qtStem_steps qt w)))).trans
        (C_t_steps B_t qt (Δ ▲ (Δ ▲ (Δ ▲ Δ) ▲ (qt ▲ w)))))
  exact (TreeSteps.appL x h2).trans (B_t_steps (Δ ▲ (Δ ▲ (Δ ▲ Δ) ▲ (qt ▲ w))) qt x)

/-- Fixed-point step for the live `{Δ}` quoter `quoteTree`. -/
def quoteStepT : TreeTerm := S_t ▲ (B_t ▲ (triage3 ▲ (Δ ▲ Δ)) ▲ qtStem) ▲ qtFork

/-- **Live quoter `quoteTree` in `{Δ}`**. -/
def quoteTree : TreeTerm := Theta_t ▲ quoteStepT

/-- **`quoteTree_spec`**: `quoteTree` quotes EVERY normal tree `M` to its AST `astTree M`! -/
theorem quoteTree_spec {M : TreeTerm} (hM : TreeNorm M) :
    TreeSteps (quoteTree ▲ M) (astTree M) := by
  have hunf : ∀ t : TreeTerm,
      TreeSteps (quoteTree ▲ t)
        (triageTree ▲ t ▲ (Δ ▲ Δ) ▲ (qtStem ▲ quoteTree) ▲ (qtFork ▲ quoteTree)) := fun t =>
    ((TreeSteps.appL t (Theta_t_steps quoteStepT)).trans
      (TreeSteps.appL t
        ((S_t_steps (B_t ▲ (triage3 ▲ (Δ ▲ Δ)) ▲ qtStem) qtFork quoteTree).trans
          (TreeSteps.appL (qtFork ▲ quoteTree) (B_t_steps (triage3 ▲ (Δ ▲ Δ)) qtStem quoteTree))))).trans
      (triage3_steps (Δ ▲ Δ) (qtStem ▲ quoteTree) (qtFork ▲ quoteTree) t)
  induction hM with
  | leaf => exact (hunf Δ).trans (triageTree_leaf (Δ ▲ Δ) _ _)
  | @stem x hx ihx =>
    exact ((hunf (Δ ▲ x)).trans (triageTree_stem x (Δ ▲ Δ) _ _)).trans
      ((qtStem_steps quoteTree x).trans (TreeSteps.appR (Δ ▲ (Δ ▲ Δ)) ihx))
  | @fork w x hw hx ihw ihx =>
    exact ((hunf (Δ ▲ w ▲ x)).trans (triageTree_fork w x (Δ ▲ Δ) _ _)).trans
      ((qtFork_steps quoteTree w x).trans
        (TreeSteps.app (TreeSteps.appR Δ (TreeSteps.appR (Δ ▲ (Δ ▲ Δ)) ihw)) ihx))

/-- **Round-trip live self-interpretation in `{Δ}`**: `evalTree ▲ (quoteTree ▲ M) →* M`
for every normal tree `M`! -/
theorem evalTree_quoteTree {M : TreeTerm} (hM : TreeNorm M) :
    TreeSteps (evalTree ▲ (quoteTree ▲ M)) M :=
  (TreeSteps.appR evalTree (quoteTree_spec hM)).trans (evalTree_spec M)

/-- **Kleene intensional diagonalizer in `{Δ}`**: `diagQuoteTree ▲ M →* astTree (M ▲ M)`. -/
def diagQuoteTree : TreeTerm := B_t ▲ (W_t ▲ Δ) ▲ quoteTree

theorem diagQuoteTree_spec {M : TreeTerm} (hM : TreeNorm M) :
    TreeSteps (diagQuoteTree ▲ M) (astTree (M ▲ M)) :=
  (B_t_steps (W_t ▲ Δ) quoteTree M).trans
    ((W_t_steps Δ (quoteTree ▲ M)).trans (TreeSteps.app (TreeSteps.appR Δ (quoteTree_spec hM)) (quoteTree_spec hM)))

/-- **Intensional self-quoter (fixed point of `quoteTree`) in `{Δ}`**:
`selfQuoteTree →* quoteTree ▲ selfQuoteTree`. -/
def selfQuoteTree : TreeTerm := Theta_t ▲ quoteTree

theorem selfQuoteTree_steps : TreeSteps selfQuoteTree (quoteTree ▲ selfQuoteTree) :=
  Theta_t_steps quoteTree

/-- **No Universal Quoter on All `{Δ}` Terms (`tree_no_quote_all`)**:
analog of `QuoteTwo.sf_no_quote_all` — no closed `{Δ}` term quotes ALL `TreeTerm`s
(since `I_t ▲ Δ →* Δ` while `astTree (I_t ▲ Δ) ≠ astTree Δ`), contrasting sharply with
`quoteTree_spec` on all normal trees! -/
theorem tree_no_quote_all : ¬ ∃ Q : TreeTerm, ∀ M : TreeTerm, TreeSteps (Q ▲ M) (astTree M) := by
  rintro ⟨Q, hQ⟩
  have h1 : TreeConv (Q ▲ (I_t ▲ Δ)) (astTree (I_t ▲ Δ)) := treeConv_of_steps (hQ (I_t ▲ Δ))
  have h2 : TreeConv (Q ▲ (I_t ▲ Δ)) (astTree Δ) :=
    (treeConv_of_steps (TreeSteps.appR Q (I_t_steps Δ))).trans (treeConv_of_steps (hQ Δ))
  have heq : astTree (I_t ▲ Δ) = astTree Δ :=
    treeConv_normal_eq (astTree_norm (I_t ▲ Δ)) (astTree_norm Δ) (h1.symm.trans h2)
  have hne : I_t ▲ Δ ≠ Δ := by intro h; cases h
  exact hne (astTree_inj heq)

/-- **Strict Non-Embeddability `{Δ} ↛ SKI` on `SKI` Normal Compounds (`no_Delta_on_SKI_normals`)**:
no closed `SKI` term `D_ski` satisfies Tree Calculus's fork factorization rule on `SKI`'s own
normal compounds (`S ⬝ K ⬝ S`, `S ⬝ K ⬝ K`), because such a `D_ski` immediately yields a closed
`SKI` right-destructor separating `S ⬝ K ⬝ S` from `S ⬝ K ⬝ K`, contradicting
`SFNonEmbed.no_right_destructor_in_SKI`. -/
theorem no_Delta_on_SKI_normals :
    ¬ ∃ D_ski : Term,
      (∀ y z, Conv.Convertible (D_ski ⬝ (.S ⬝ .K ⬝ .S) ⬝ y ⬝ z) (z ⬝ (.S ⬝ .K) ⬝ .S)) ∧
      (∀ y z, Conv.Convertible (D_ski ⬝ (.S ⬝ .K ⬝ .K) ⬝ y ⬝ z) (z ⬝ (.S ⬝ .K) ⬝ .K)) := by
  rintro ⟨D_ski, hS, hK⟩
  let R : Term := .S ⬝ (.S ⬝ (.S ⬝ (.K ⬝ D_ski) ⬝ .I) ⬝ (.K ⬝ .I)) ⬝ (.K ⬝ (.K ⬝ .I))
  have hR : ∀ t : Term, WSteps (R ⬝ t) (D_ski ⬝ t ⬝ .I ⬝ (.K ⬝ .I)) := fun t =>
    WSteps.step (.S _ _ t)
      (WSteps.app
        (WSteps.step (.S _ _ t)
          (WSteps.app
            (WSteps.step (.S _ _ t)
              (WSteps.app (WSteps.single (.K D_ski t)) (WSteps.single (.I t))))
            (WSteps.single (.K .I t))))
        (WSteps.single (.K (.K ⬝ .I) t)))
  have hRS : Conv.Convertible (R ⬝ (.S ⬝ .K ⬝ .S)) .S :=
    (Conv.Convertible.of_wsteps (hR (.S ⬝ .K ⬝ .S))).trans
      ((hS .I (.K ⬝ .I)).trans
        (Conv.Convertible.of_wsteps
          ((WSteps.left .S (WSteps.single (.K .I (.S ⬝ .K)))).trans (WSteps.single (.I .S)))))
  have hRK : Conv.Convertible (R ⬝ (.S ⬝ .K ⬝ .K)) .K :=
    (Conv.Convertible.of_wsteps (hR (.S ⬝ .K ⬝ .K))).trans
      ((hK .I (.K ⬝ .I)).trans
        (Conv.Convertible.of_wsteps
          ((WSteps.left .K (WSteps.single (.K .I (.S ⬝ .K)))).trans (WSteps.single (.I .K)))))
  exact no_right_destructor_in_SKI ⟨R, hRS, hRK⟩

/-- Combined summary theorem of `Ski.TreeIntensional`. -/
theorem treeIntensional_summary :
    -- 1. Mutual sound simulation `{Δ} ↔ {S, F}`
    ((∀ t u, TreeConv t u → SFConv (trTree_SF t) (trTree_SF u)) ∧
     (∀ t u, SFConv t u → TreeConv (trSF_tree t) (trSF_tree u))) ∧
    -- 2. Live structural equality & live node-count on all normal trees
    ((∀ M N, TreeNorm M → TreeNorm N → (TreeConv (eqTree ▲ M ▲ N) trueT ↔ M = N)) ∧
     (∀ M f x, TreeNorm M → TreeSteps (sizeTree ▲ M ▲ f ▲ x) (iterTree f (treeSize M) x))) ∧
    -- 3. Live quotation, universal self-evaluator, & Kleene self-quoter
    ((∀ M, TreeSteps (evalTree ▲ astTree M) M) ∧
     (∀ M, TreeNorm M → TreeSteps (quoteTree ▲ M) (astTree M)) ∧
     TreeSteps selfQuoteTree (quoteTree ▲ selfQuoteTree)) ∧
    -- 4. Sharp impossibility boundaries (`tree_no_quote_all` & `no_Delta_on_SKI_normals`)
    ((¬ ∃ Q : TreeTerm, ∀ M : TreeTerm, TreeSteps (Q ▲ M) (astTree M)) ∧
     (¬ ∃ D_ski : Term,
       (∀ y z, Conv.Convertible (D_ski ⬝ (.S ⬝ .K ⬝ .S) ⬝ y ⬝ z) (z ⬝ (.S ⬝ .K) ⬝ .S)) ∧
       (∀ y z, Conv.Convertible (D_ski ⬝ (.S ⬝ .K ⬝ .K) ⬝ y ⬝ z) (z ⬝ (.S ⬝ .K) ⬝ .K)))) :=
  ⟨⟨fun _ _ h => trTree_SF_conv h, fun _ _ h => trSF_tree_conv h⟩,
   ⟨fun _ _ hM hN => eqTree_conv_true_iff hM hN, fun _ f x hM => sizeTree_spec hM f x⟩,
   ⟨evalTree_spec, fun _ hM => quoteTree_spec hM, selfQuoteTree_steps⟩,
   ⟨tree_no_quote_all, no_Delta_on_SKI_normals⟩⟩

end QuotationAndSelfEval

end TreeIntensional
