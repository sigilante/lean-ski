import Ski.Conv

/-!
# Barry Jay's 1-Combinator Tree Calculus (`Δ`): Normal Forms, Confluence, `SKI` Simulation, & Live Intensional Triage

This module is a Lean 4 re-mechanization of Barry Jay's single-combinator intensional Tree
Calculus (`Δ`) in our axiom-minimal closed-term setting (`{propext}` / zero axioms, zero
`Classical.choice`, zero `native_decide`), corresponding to Jay's Coq formalization in
`https://github.com/barry-jay-personal/tree-calculus` (`Rewriting_partI.v`,
`Rewriting_theorems.v`, `Intensional_Programs.v`) accompanying B. Jay, *Reflective Programs in
Tree Calculus* (2020–2021), as well as `https://github.com/Barry-Jay/Tree-calculus` (2019) and
`https://github.com/Barry-Jay/SF` (2015):

## Part 1 — Tree Calculus (`TreeTerm`, `TreeNorm`, `TreeStep`, `TreeSteps`) & Exact Normal Forms
- `TreeTerm`: single primitive atom `node` (`Δ`) and binary application `app` (infix `▲`).
- `TreeNorm`: hereditarily normal unlabelled binary trees — leaves (`Δ`), stems (`Δ ▲ x`),
  and forks (`Δ ▲ w ▲ x`).
- `TreeStep`: Jay's 3 reduction rules (`leaf`: `Δ ▲ Δ ▲ y ▲ z → y`, `stem`:
  `Δ ▲ (Δ ▲ x) ▲ y ▲ z → (y ▲ z) ▲ (x ▲ z)`, `fork`: `Δ ▲ (Δ ▲ w ▲ x) ▲ y ▲ z → z ▲ w ▲ x`),
  plus congruence rules `appL`, `appR`.
- **`treeNorm_iff_normal`**: `TreeNorm M ↔ (∀ u, ¬ TreeStep M u)` — normal forms are literally
  the unlabelled binary trees.

## Part 2 — Church–Rosser Confluence (`treeSteps_confluent`) & Unique Normal Forms (`treeConv_normal_eq`)
- `TreePar` (parallel reduction) and `treedev` (Takahashi's complete development).
- **`treePar_dev`** (triangle property), **`treePar_diamond`**, **`treeSteps_confluent`**,
  **`treeConv_iff_join`**, and **`treeConv_normal_eq`** (`TreeNorm M → TreeNorm N → TreeConv M N → M = N`).

## Part 3 — `SKI` Simulation (`trSKI_tree`), Live 3-Way Triage (`triageTree`), & Non-Extensionality
- Explicit `{Δ}` combinators `K_t`, `I_t`, `S_t`, `B_t`, `C_t`, `W_t`, `M_t`, `Theta_t` with exact
  `TreeSteps` specifications.
- **`trSKI_tree_wsteps`** & **`trSKI_tree_conv`**: sound simulation of `SKI` reduction and
  convertibility inside `{Δ}`.
- **`isStemTree`** & **`triageTree`**: exact live 3-way structural dispatch on leaves (`Δ`),
  stems (`Δ ▲ x`), and forks (`Δ ▲ w ▲ x`).
- **`discSKS_tree_sep`** & **`not_treeConv_SKS_SKK`**: `S_t ▲ K_t ▲ S_t` and `S_t ▲ K_t ▲ K_t`
  are extensionally equal (`∀ x, TreeConv (SKS_t ▲ x) (SKK_t ▲ x)`) yet separated by a live `{Δ}`
  discriminator (`discSKS_tree`) and strictly non-convertible (`¬ TreeConv SKS_t SKK_t`).
-/

namespace TreeCalc
open Term Conv

/-! ## Part 1: Tree Calculus (`TreeTerm`, `TreeNorm`, `TreeStep`, `TreeSteps`) -/

section Part1TreeCalc

/-- Closed terms of Barry Jay's single-combinator Tree Calculus (`Δ`). -/
inductive TreeTerm
  | node
  | app (f a : TreeTerm)
  deriving DecidableEq, Repr

scoped notation "Δ" => TreeTerm.node
infixl:70 " ▲ " => TreeTerm.app

/-- Hereditarily normal unlabelled binary trees: leaves `Δ`, stems `Δ ▲ x`, forks `Δ ▲ w ▲ x`. -/
inductive TreeNorm : TreeTerm → Prop
  | leaf : TreeNorm Δ
  | stem {x : TreeTerm} : TreeNorm x → TreeNorm (Δ ▲ x)
  | fork {w x : TreeTerm} : TreeNorm w → TreeNorm x → TreeNorm (Δ ▲ w ▲ x)

/-- One-step reduction in Barry Jay's Tree Calculus. -/
inductive TreeStep : TreeTerm → TreeTerm → Prop
  | leaf (y z : TreeTerm) : TreeStep (Δ ▲ Δ ▲ y ▲ z) y
  | stem (x y z : TreeTerm) : TreeStep (Δ ▲ (Δ ▲ x) ▲ y ▲ z) ((y ▲ z) ▲ (x ▲ z))
  | fork (w x y z : TreeTerm) : TreeStep (Δ ▲ (Δ ▲ w ▲ x) ▲ y ▲ z) (z ▲ w ▲ x)
  | appL {f f' : TreeTerm} (a : TreeTerm) : TreeStep f f' → TreeStep (f ▲ a) (f' ▲ a)
  | appR (f : TreeTerm) {a a' : TreeTerm} : TreeStep a a' → TreeStep (f ▲ a) (f ▲ a')

/-- Reflexive-transitive closure of `TreeStep`. -/
inductive TreeSteps : TreeTerm → TreeTerm → Prop
  | refl (t : TreeTerm) : TreeSteps t t
  | step {a b c : TreeTerm} : TreeStep a b → TreeSteps b c → TreeSteps a c

theorem TreeSteps.single {a b : TreeTerm} (h : TreeStep a b) : TreeSteps a b :=
  .step h (.refl b)

theorem TreeSteps.trans {a b c : TreeTerm} (h1 : TreeSteps a b) (h2 : TreeSteps b c) :
    TreeSteps a c := by
  induction h1 with
  | refl => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem TreeSteps.appL {f f' : TreeTerm} (a : TreeTerm) (h : TreeSteps f f') :
    TreeSteps (f ▲ a) (f' ▲ a) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step (.appL a s) ih

theorem TreeSteps.appR (f : TreeTerm) {a a' : TreeTerm} (h : TreeSteps a a') :
    TreeSteps (f ▲ a) (f ▲ a') := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step (.appR f s) ih

theorem TreeSteps.app {f f' a a' : TreeTerm} (hf : TreeSteps f f') (ha : TreeSteps a a') :
    TreeSteps (f ▲ a) (f' ▲ a') :=
  (TreeSteps.appL a hf).trans (TreeSteps.appR f' ha)

/-- Soundness: every `TreeNorm` term has no outgoing `TreeStep`. -/
theorem treeNorm_normal {M : TreeTerm} (h : TreeNorm M) : ∀ u, ¬ TreeStep M u := by
  induction h with
  | leaf => intro u s; cases s
  | stem _ ih =>
    intro u s
    cases s with
    | appL _ s1 => cases s1
    | appR _ s2 => exact ih _ s2
  | fork _ _ ihw ihx =>
    intro u s
    cases s with
    | appL _ s1 =>
      cases s1 with
      | appL _ s2 => cases s2
      | appR _ s2 => exact ihw _ s2
    | appR _ s2 => exact ihx _ s2

/-- Completeness: every term with no outgoing `TreeStep` is a `TreeNorm` binary tree. -/
theorem treeNorm_of_normal : ∀ {M : TreeTerm}, (∀ u, ¬ TreeStep M u) → TreeNorm M
  | Δ, _ => .leaf
  | .app f a, hn => by
    have hnf : ∀ u, ¬ TreeStep f u := fun u s => hn (u ▲ a) (.appL a s)
    have hna : ∀ u, ¬ TreeStep a u := fun u s => hn (f ▲ u) (.appR f s)
    have hf : TreeNorm f := treeNorm_of_normal hnf
    have ha : TreeNorm a := treeNorm_of_normal hna
    cases hf with
    | leaf => exact .stem ha
    | stem hw => exact .fork hw ha
    | @fork p q hp hq =>
      cases hp with
      | leaf => exact False.elim (hn q (.leaf q a))
      | stem _ => exact False.elim (hn ((q ▲ a) ▲ (_ ▲ a)) (.stem _ q a))
      | fork _ _ => exact False.elim (hn (a ▲ _ ▲ _) (.fork _ _ q a))

/-- Exact characterization of Tree Calculus normal forms: `TreeNorm M ↔ ∀ u, ¬ TreeStep M u`. -/
theorem treeNorm_iff_normal (M : TreeTerm) : TreeNorm M ↔ ∀ u, ¬ TreeStep M u :=
  ⟨treeNorm_normal, treeNorm_of_normal⟩

end Part1TreeCalc

/-! ## Part 2: Parallel Reduction (`TreePar`), Complete Development (`treedev`), & Church–Rosser -/

section Part2Confluence

/-- Parallel reduction in Barry Jay's Tree Calculus. -/
inductive TreePar : TreeTerm → TreeTerm → Prop
  | node : TreePar Δ Δ
  | app {f f' a a' : TreeTerm} : TreePar f f' → TreePar a a' → TreePar (f ▲ a) (f' ▲ a')
  | redLeaf {y y' z : TreeTerm} : TreePar y y' → TreePar (Δ ▲ Δ ▲ y ▲ z) y'
  | redStem {x x' y y' z z' : TreeTerm} :
      TreePar x x' → TreePar y y' → TreePar z z' →
      TreePar (Δ ▲ (Δ ▲ x) ▲ y ▲ z) ((y' ▲ z') ▲ (x' ▲ z'))
  | redFork {w w' x x' y z z' : TreeTerm} :
      TreePar w w' → TreePar x x' → TreePar z z' →
      TreePar (Δ ▲ (Δ ▲ w ▲ x) ▲ y ▲ z) (z' ▲ w' ▲ x')

theorem TreePar.refl : ∀ t : TreeTerm, TreePar t t
  | Δ => .node
  | .app f a => .app (TreePar.refl f) (TreePar.refl a)

theorem treePar_of_step {t u : TreeTerm} (h : TreeStep t u) : TreePar t u := by
  induction h with
  | leaf y z => exact .redLeaf (.refl y)
  | stem x y z => exact .redStem (.refl x) (.refl y) (.refl z)
  | fork w x y z => exact .redFork (.refl w) (.refl x) (.refl z)
  | appL a _ ih => exact .app ih (.refl a)
  | appR f _ ih => exact .app (.refl f) ih

theorem treeSteps_of_par {t u : TreeTerm} (h : TreePar t u) : TreeSteps t u := by
  induction h with
  | node => exact .refl _
  | app _ _ ihf iha => exact TreeSteps.app ihf iha
  | redLeaf _ ihy => exact .step (.leaf _ _) ihy
  | redStem _ _ _ ihx ihy ihz =>
    exact .step (.stem _ _ _) (TreeSteps.app (TreeSteps.app ihy ihz) (TreeSteps.app ihx ihz))
  | redFork _ _ _ ihw ihx ihz =>
    exact .step (.fork _ _ _ _) (TreeSteps.app (TreeSteps.app ihz ihw) ihx)

/-- Takahashi's complete development for Tree Calculus: contracts all present redexes at once. -/
def treedev : TreeTerm → TreeTerm
  | Δ => Δ
  | .app (.app (.app Δ Δ) y) _ => treedev y
  | .app (.app (.app Δ (.app Δ x)) y) z => (treedev y ▲ treedev z) ▲ (treedev x ▲ treedev z)
  | .app (.app (.app Δ (.app (.app Δ w) x)) _) z => treedev z ▲ treedev w ▲ treedev x
  | .app f a => treedev f ▲ treedev a

/-- **Triangle Property (`treePar_dev`)**: `TreePar t u → TreePar u (treedev t)`. -/
theorem treePar_dev : ∀ {t u : TreeTerm}, TreePar t u → TreePar u (treedev t)
  | _, _, .node => .node
  | _, _, @TreePar.redLeaf y _ _ hy => @treePar_dev y _ hy
  | _, _, .redStem hx hy hz =>
    .app (.app (@treePar_dev _ _ hy) (@treePar_dev _ _ hz))
      (.app (@treePar_dev _ _ hx) (@treePar_dev _ _ hz))
  | _, _, .redFork hw hx hz =>
    .app (.app (@treePar_dev _ _ hz) (@treePar_dev _ _ hw)) (@treePar_dev _ _ hx)
  | .app f a, _, .app hf ha => by
    -- Split on whether `f ▲ a` is a root redex!
    cases f with
    | node =>
      cases hf
      exact .app .node (@treePar_dev _ _ ha)
    | app f1 f2 =>
      cases f1 with
      | node =>
        cases hf with
        | app hf1 hf2 =>
          cases hf1
          exact .app (.app .node (@treePar_dev _ _ hf2)) (@treePar_dev _ _ ha)
      | app f11 f12 =>
        cases f11 with
        | node =>
          cases f12 with
          | node =>
            -- `Δ ▲ Δ ▲ f2 ▲ a`: `treedev = treedev f2`!
            cases hf with
            | app h1 hy =>
              cases h1 with
              | app h2 h3 =>
                cases h2; cases h3
                exact .redLeaf (@treePar_dev f2 _ hy)
          | app g1 g2 =>
            cases g1 with
            | node =>
              -- `Δ ▲ (Δ ▲ g2) ▲ f2 ▲ a`: stem redex!
              cases hf with
              | app h1 hy =>
                cases h1 with
                | app h2 h3 =>
                  cases h2
                  cases h3 with
                  | app h4 hx =>
                    cases h4
                    exact .redStem (@treePar_dev _ _ hx) (@treePar_dev _ _ hy) (@treePar_dev _ _ ha)
            | app g11 g12 =>
              cases g11 with
              | node =>
                -- `Δ ▲ (Δ ▲ g12 ▲ g2) ▲ f2 ▲ a`: fork redex!
                cases hf with
                | app h1 _ =>
                  cases h1 with
                  | app h2 h3 =>
                    cases h2
                    cases h3 with
                    | app h4 hx =>
                      cases h4 with
                      | app h5 hw =>
                        cases h5
                        exact .redFork (@treePar_dev _ _ hw) (@treePar_dev _ _ hx) (@treePar_dev _ _ ha)
              | app _ _ =>
                exact .app (@treePar_dev _ _ hf) (@treePar_dev _ _ ha)
        | app _ _ =>
          exact .app (@treePar_dev _ _ hf) (@treePar_dev _ _ ha)

/-- Diamond property of `TreePar`. -/
theorem treePar_diamond {t u v : TreeTerm} (h1 : TreePar t u) (h2 : TreePar t v) :
    ∃ w, TreePar u w ∧ TreePar v w :=
  ⟨treedev t, treePar_dev h1, treePar_dev h2⟩

/-- Reflexive-transitive closure of `TreePar`. -/
inductive TreePars : TreeTerm → TreeTerm → Prop
  | refl (t : TreeTerm) : TreePars t t
  | step {a b c : TreeTerm} : TreePar a b → TreePars b c → TreePars a c

theorem TreePars.trans {a b c : TreeTerm} (h1 : TreePars a b) (h2 : TreePars b c) :
    TreePars a c := by
  induction h1 with
  | refl => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem treePars_strip {t u v : TreeTerm} (h1 : TreePar t u) (h2 : TreePars t v) :
    ∃ w, TreePars u w ∧ TreePar v w := by
  induction h2 generalizing u with
  | refl => exact ⟨u, .refl u, h1⟩
  | step s _ ih =>
    obtain ⟨w1, hw1u, hw1b⟩ := treePar_diamond h1 s
    obtain ⟨w2, hw2, hw2v⟩ := ih hw1b
    exact ⟨w2, .step hw1u hw2, hw2v⟩

theorem treePars_confluent {t u v : TreeTerm} (h1 : TreePars t u) (h2 : TreePars t v) :
    ∃ w, TreePars u w ∧ TreePars v w := by
  induction h1 generalizing v with
  | refl => exact ⟨v, h2, .refl v⟩
  | step s _ ih =>
    obtain ⟨w1, hw1b, hw1v⟩ := treePars_strip s h2
    obtain ⟨w2, hw2u, hw2w1⟩ := ih hw1b
    exact ⟨w2, hw2u, .step hw1v hw2w1⟩

theorem treePars_of_steps {t u : TreeTerm} (h : TreeSteps t u) : TreePars t u := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step (treePar_of_step s) ih

theorem treeSteps_of_pars {t u : TreeTerm} (h : TreePars t u) : TreeSteps t u := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact (treeSteps_of_par s).trans ih

/-- **Church–Rosser Confluence of Barry Jay's Tree Calculus (`treeSteps_confluent`)**. -/
theorem treeSteps_confluent {t u v : TreeTerm} (h1 : TreeSteps t u) (h2 : TreeSteps t v) :
    ∃ w, TreeSteps u w ∧ TreeSteps v w := by
  obtain ⟨w, hw1, hw2⟩ := treePars_confluent (treePars_of_steps h1) (treePars_of_steps h2)
  exact ⟨w, treeSteps_of_pars hw1, treeSteps_of_pars hw2⟩

/-- Full equational convertibility in Tree Calculus (RST closure of `TreeStep`). -/
inductive TreeConv : TreeTerm → TreeTerm → Prop
  | refl (t : TreeTerm) : TreeConv t t
  | fwd {a b c : TreeTerm} : TreeStep a b → TreeConv b c → TreeConv a c
  | bwd {a b c : TreeTerm} : TreeStep b a → TreeConv b c → TreeConv a c

theorem TreeConv.trans {a b c : TreeTerm} (h1 : TreeConv a b) (h2 : TreeConv b c) :
    TreeConv a c := by
  induction h1 with
  | refl => exact h2
  | fwd s _ ih => exact .fwd s (ih h2)
  | bwd s _ ih => exact .bwd s (ih h2)

theorem TreeConv.symm {a b : TreeTerm} (h : TreeConv a b) : TreeConv b a := by
  induction h with
  | refl => exact .refl _
  | fwd s _ ih => exact ih.trans (.bwd s (.refl _))
  | bwd s _ ih => exact ih.trans (.fwd s (.refl _))

theorem treeConv_of_steps {a b : TreeTerm} (h : TreeSteps a b) : TreeConv a b := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .fwd s ih

theorem TreeConv.appL {f f' : TreeTerm} (a : TreeTerm) (h : TreeConv f f') :
    TreeConv (f ▲ a) (f' ▲ a) := by
  induction h with
  | refl => exact .refl _
  | fwd s _ ih => exact .fwd (.appL a s) ih
  | bwd s _ ih => exact .bwd (.appL a s) ih

theorem TreeConv.appR (f : TreeTerm) {a a' : TreeTerm} (h : TreeConv a a') :
    TreeConv (f ▲ a) (f ▲ a') := by
  induction h with
  | refl => exact .refl _
  | fwd s _ ih => exact .fwd (.appR f s) ih
  | bwd s _ ih => exact .bwd (.appR f s) ih

theorem TreeConv.app {f f' a a' : TreeTerm} (hf : TreeConv f f') (ha : TreeConv a a') :
    TreeConv (f ▲ a) (f' ▲ a') :=
  (TreeConv.appL a hf).trans (TreeConv.appR f' ha)

/-- Church–Rosser joinability equivalence for Tree Calculus. -/
theorem treeConv_iff_join {t u : TreeTerm} :
    TreeConv t u ↔ ∃ w, TreeSteps t w ∧ TreeSteps u w := by
  constructor
  · intro h
    induction h with
    | refl t => exact ⟨t, .refl t, .refl t⟩
    | fwd s _ ih =>
      obtain ⟨w, hw1, hw2⟩ := ih
      exact ⟨w, .step s hw1, hw2⟩
    | bwd s _ ih =>
      obtain ⟨w, hw1, hw2⟩ := ih
      obtain ⟨w', h1, h2⟩ := treeSteps_confluent (.single s) hw1
      exact ⟨w', h1, hw2.trans h2⟩
  · rintro ⟨w, h1, h2⟩
    exact (treeConv_of_steps h1).trans (treeConv_of_steps h2).symm

theorem treeNorm_steps_eq {M u : TreeTerm} (hM : TreeNorm M) (h : TreeSteps M u) : u = M := by
  cases h with
  | refl => rfl
  | step s _ => exact False.elim (treeNorm_normal hM _ s)

/-- **Unique Normal Forms in Tree Calculus (`treeConv_normal_eq`)**. -/
theorem treeConv_normal_eq {M N : TreeTerm} (hM : TreeNorm M) (hN : TreeNorm N)
    (hc : TreeConv M N) : M = N := by
  obtain ⟨w, h1, h2⟩ := treeConv_iff_join.mp hc
  exact (treeNorm_steps_eq hM h1).symm.trans (treeNorm_steps_eq hN h2)

theorem treeConv_to_normal {t N : TreeTerm} (hN : TreeNorm N) (hc : TreeConv t N) :
    TreeSteps t N := by
  obtain ⟨w, h1, h2⟩ := treeConv_iff_join.mp hc
  rw [treeNorm_steps_eq hN h2] at h1
  exact h1

end Part2Confluence

/-! ## Part 3: `SKI` Simulation, Live 3-Way Triage (`triageTree`), & Non-Extensionality -/

section Part3Introspection

/-- Standard combinators in Barry Jay's Tree Calculus (`Δ`). -/
def K_t : TreeTerm := Δ ▲ Δ
def I_t : TreeTerm := Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ Δ)
def stemWrap : TreeTerm := Δ ▲ (Δ ▲ Δ) ▲ (K_t ▲ Δ)
def S_step : TreeTerm := Δ ▲ (Δ ▲ K_t) ▲ (K_t ▲ stemWrap)
def S_t : TreeTerm := Δ ▲ (Δ ▲ (K_t ▲ stemWrap)) ▲ S_step

theorem K_t_steps (x y : TreeTerm) : TreeSteps (K_t ▲ x ▲ y) x :=
  .single (.leaf x y)

theorem I_t_steps (x : TreeTerm) : TreeSteps (I_t ▲ x) x :=
  .step (.stem Δ (Δ ▲ Δ) x) (.single (.leaf x (Δ ▲ x)))

theorem stemWrap_steps (y : TreeTerm) : TreeSteps (stemWrap ▲ y) (Δ ▲ (Δ ▲ y)) :=
  .step (.stem Δ (K_t ▲ Δ) y) (TreeSteps.appL (Δ ▲ y) (K_t_steps Δ y))

theorem S_step_steps (x : TreeTerm) : TreeSteps (S_step ▲ x) (Δ ▲ (Δ ▲ (K_t ▲ x))) :=
  .step (.stem K_t (K_t ▲ stemWrap) x)
    ((TreeSteps.appL (K_t ▲ x) (K_t_steps stemWrap x)).trans (stemWrap_steps (K_t ▲ x)))

theorem S_t_steps (x y z : TreeTerm) : TreeSteps (S_t ▲ x ▲ y ▲ z) ((x ▲ z) ▲ (y ▲ z)) := by
  have h1 : TreeSteps (S_t ▲ x) ((S_step ▲ x) ▲ (K_t ▲ stemWrap ▲ x)) :=
    .single (.stem (K_t ▲ stemWrap) S_step x)
  have h2 : TreeSteps ((S_step ▲ x) ▲ (K_t ▲ stemWrap ▲ x)) (Δ ▲ (Δ ▲ (K_t ▲ x)) ▲ stemWrap) :=
    TreeSteps.app (S_step_steps x) (K_t_steps stemWrap x)
  have h3 : TreeSteps (Δ ▲ (Δ ▲ (K_t ▲ x)) ▲ stemWrap ▲ y) ((stemWrap ▲ y) ▲ (K_t ▲ x ▲ y)) :=
    .single (.stem (K_t ▲ x) stemWrap y)
  have h4 : TreeSteps ((stemWrap ▲ y) ▲ (K_t ▲ x ▲ y)) (Δ ▲ (Δ ▲ y) ▲ x) :=
    TreeSteps.app (stemWrap_steps y) (K_t_steps x y)
  have h5 : TreeSteps (Δ ▲ (Δ ▲ y) ▲ x ▲ z) ((x ▲ z) ▲ (y ▲ z)) :=
    .single (.stem y x z)
  exact (((TreeSteps.appL z (TreeSteps.appL y (h1.trans h2))).trans (TreeSteps.appL z h3)).trans
    (TreeSteps.appL z h4)).trans h5

/-- `B_t`, `C_t`, `W_t`, `M_t`, and Turing's fixed-point combinator `Theta_t` in `{Δ}`. -/
def B_t : TreeTerm := S_t ▲ (K_t ▲ S_t) ▲ K_t
def C_t : TreeTerm := S_t ▲ (B_t ▲ B_t ▲ S_t) ▲ (K_t ▲ K_t)
def W_t : TreeTerm := C_t ▲ S_t ▲ I_t
def M_t : TreeTerm := S_t ▲ I_t ▲ I_t
def thetaA_t : TreeTerm := B_t ▲ (S_t ▲ I_t) ▲ M_t
def Theta_t : TreeTerm := thetaA_t ▲ thetaA_t

theorem B_t_steps (x y z : TreeTerm) : TreeSteps (B_t ▲ x ▲ y ▲ z) (x ▲ (y ▲ z)) := by
  have h1 : TreeSteps (B_t ▲ x) ((K_t ▲ S_t ▲ x) ▲ (K_t ▲ x)) := S_t_steps (K_t ▲ S_t) K_t x
  have h2 : TreeSteps ((K_t ▲ S_t ▲ x) ▲ (K_t ▲ x)) (S_t ▲ (K_t ▲ x)) :=
    TreeSteps.appL (K_t ▲ x) (K_t_steps S_t x)
  have h3 : TreeSteps (S_t ▲ (K_t ▲ x) ▲ y ▲ z) ((K_t ▲ x ▲ z) ▲ (y ▲ z)) :=
    S_t_steps (K_t ▲ x) y z
  have h4 : TreeSteps ((K_t ▲ x ▲ z) ▲ (y ▲ z)) (x ▲ (y ▲ z)) :=
    TreeSteps.appL (y ▲ z) (K_t_steps x z)
  exact ((TreeSteps.appL z (TreeSteps.appL y (h1.trans h2))).trans h3).trans h4

theorem C_t_steps (x y z : TreeTerm) : TreeSteps (C_t ▲ x ▲ y ▲ z) (x ▲ z ▲ y) := by
  have h1 : TreeSteps (C_t ▲ x) ((B_t ▲ B_t ▲ S_t ▲ x) ▲ (K_t ▲ K_t ▲ x)) :=
    S_t_steps (B_t ▲ B_t ▲ S_t) (K_t ▲ K_t) x
  have h2 : TreeSteps ((B_t ▲ B_t ▲ S_t ▲ x) ▲ (K_t ▲ K_t ▲ x)) ((B_t ▲ (S_t ▲ x)) ▲ K_t) :=
    TreeSteps.app (B_t_steps B_t S_t x) (K_t_steps K_t x)
  have h3 : TreeSteps ((B_t ▲ (S_t ▲ x)) ▲ K_t ▲ y) (S_t ▲ x ▲ (K_t ▲ y)) :=
    B_t_steps (S_t ▲ x) K_t y
  have h4 : TreeSteps (S_t ▲ x ▲ (K_t ▲ y) ▲ z) ((x ▲ z) ▲ (K_t ▲ y ▲ z)) :=
    S_t_steps x (K_t ▲ y) z
  have h5 : TreeSteps ((x ▲ z) ▲ (K_t ▲ y ▲ z)) (x ▲ z ▲ y) :=
    TreeSteps.appR (x ▲ z) (K_t_steps y z)
  exact (((TreeSteps.appL z (TreeSteps.appL y (h1.trans h2))).trans (TreeSteps.appL z h3)).trans h4).trans h5

theorem W_t_steps (x y : TreeTerm) : TreeSteps (W_t ▲ x ▲ y) (x ▲ y ▲ y) :=
  ((TreeSteps.appL y (C_t_steps S_t I_t x)).trans (S_t_steps x I_t y)).trans
    (TreeSteps.appR (x ▲ y) (I_t_steps y))

theorem M_t_steps (x : TreeTerm) : TreeSteps (M_t ▲ x) (x ▲ x) :=
  (S_t_steps I_t I_t x).trans (TreeSteps.app (I_t_steps x) (I_t_steps x))

theorem Theta_t_steps (f : TreeTerm) : TreeSteps (Theta_t ▲ f) (f ▲ (Theta_t ▲ f)) := by
  have h1 : TreeSteps (thetaA_t ▲ thetaA_t) ((S_t ▲ I_t) ▲ (M_t ▲ thetaA_t)) :=
    B_t_steps (S_t ▲ I_t) M_t thetaA_t
  have h2 : TreeSteps ((S_t ▲ I_t) ▲ (M_t ▲ thetaA_t) ▲ f) ((I_t ▲ f) ▲ (M_t ▲ thetaA_t ▲ f)) :=
    S_t_steps I_t (M_t ▲ thetaA_t) f
  have h3 : TreeSteps ((I_t ▲ f) ▲ (M_t ▲ thetaA_t ▲ f)) (f ▲ (Theta_t ▲ f)) :=
    TreeSteps.app (I_t_steps f) (TreeSteps.appL f (M_t_steps thetaA_t))
  exact ((TreeSteps.appL f h1).trans h2).trans h3

/-! ### Sound Simulation `SKI → {Δ}` (`trSKI_tree`) -/

def trSKI_tree : Term → TreeTerm
  | .S => S_t
  | .K => K_t
  | .I => I_t
  | .app f a => trSKI_tree f ▲ trSKI_tree a

theorem trSKI_tree_wstep {t u : Term} (h : WStep t u) : TreeSteps (trSKI_tree t) (trSKI_tree u) := by
  induction h with
  | S x y z => exact S_t_steps (trSKI_tree x) (trSKI_tree y) (trSKI_tree z)
  | K x y => exact K_t_steps (trSKI_tree x) (trSKI_tree y)
  | I x => exact I_t_steps (trSKI_tree x)
  | left a _ ih => exact TreeSteps.appL (trSKI_tree a) ih
  | right f _ ih => exact TreeSteps.appR (trSKI_tree f) ih

theorem trSKI_tree_wsteps {t u : Term} (h : WSteps t u) : TreeSteps (trSKI_tree t) (trSKI_tree u) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact (trSKI_tree_wstep s).trans ih

theorem trSKI_tree_conv {t u : Term} (h : Convertible t u) :
    TreeConv (trSKI_tree t) (trSKI_tree u) := by
  induction h with
  | refl => exact .refl _
  | fwd s _ ih => exact (treeConv_of_steps (trSKI_tree_wstep s)).trans ih
  | bwd s _ ih => exact (treeConv_of_steps (trSKI_tree_wstep s)).symm.trans ih

/-! ### Booleans, `isStemTree`, & Live 3-Way Structural Triage (`triageTree`) -/

def trueT : TreeTerm := K_t
def falseT : TreeTerm := K_t ▲ I_t

theorem trueT_steps (x y : TreeTerm) : TreeSteps (trueT ▲ x ▲ y) x := K_t_steps x y
theorem falseT_steps (x y : TreeTerm) : TreeSteps (falseT ▲ x ▲ y) y :=
  (TreeSteps.appL y (K_t_steps I_t x)).trans (I_t_steps y)

theorem trueT_norm : TreeNorm trueT := .stem .leaf
theorem falseT_norm : TreeNorm falseT := .fork .leaf (.fork (.stem .leaf) (.stem .leaf))
theorem trueT_ne_falseT : trueT ≠ falseT := by decide

theorem not_treeConv_true_false : ¬ TreeConv trueT falseT :=
  fun hc => trueT_ne_falseT (treeConv_normal_eq trueT_norm falseT_norm hc)

/-- `tagStem`: maps `Δ` to `Δ`, fork `Δ ▲ w ▲ x` to `Δ`, and stem `Δ ▲ x` to a fork `Δ ▲ z ▲ (x ▲ z)`. -/
def tagStem : TreeTerm := C_t ▲ (C_t ▲ Δ ▲ Δ) ▲ (K_t ▲ (K_t ▲ Δ))

theorem tagStem_steps (t : TreeTerm) :
    TreeSteps (tagStem ▲ t) (Δ ▲ t ▲ Δ ▲ (K_t ▲ (K_t ▲ Δ))) :=
  (C_t_steps (C_t ▲ Δ ▲ Δ) (K_t ▲ (K_t ▲ Δ)) t).trans
    (TreeSteps.appL (K_t ▲ (K_t ▲ Δ)) (C_t_steps Δ Δ t))

/-- `isStemTree`: returns `trueT` on any stem `Δ ▲ x`, and `falseT` on leaf `Δ` or fork `Δ ▲ w ▲ x`. -/
def isStemTree : TreeTerm :=
  B_t ▲ (C_t ▲ (C_t ▲ Δ ▲ falseT) ▲ (K_t ▲ (K_t ▲ trueT))) ▲ tagStem

theorem isStemTree_apply (t : TreeTerm) :
    TreeSteps (isStemTree ▲ t) (Δ ▲ (tagStem ▲ t) ▲ falseT ▲ (K_t ▲ (K_t ▲ trueT))) :=
  (B_t_steps (C_t ▲ (C_t ▲ Δ ▲ falseT) ▲ (K_t ▲ (K_t ▲ trueT))) tagStem t).trans
    ((C_t_steps (C_t ▲ Δ ▲ falseT) (K_t ▲ (K_t ▲ trueT)) (tagStem ▲ t)).trans
      (TreeSteps.appL (K_t ▲ (K_t ▲ trueT)) (C_t_steps Δ falseT (tagStem ▲ t))))

theorem isStemTree_leaf : TreeSteps (isStemTree ▲ Δ) falseT := by
  have h0 := isStemTree_apply Δ
  have h1 : TreeSteps (tagStem ▲ Δ) Δ :=
    (tagStem_steps Δ).trans (.single (.leaf Δ (K_t ▲ (K_t ▲ Δ))))
  have h2 := TreeSteps.appL (K_t ▲ (K_t ▲ trueT)) (TreeSteps.appL falseT (TreeSteps.appR Δ h1))
  exact (h0.trans h2).trans (.single (.leaf falseT (K_t ▲ (K_t ▲ trueT))))

theorem isStemTree_stem (x : TreeTerm) : TreeSteps (isStemTree ▲ (Δ ▲ x)) trueT := by
  have h0 := isStemTree_apply (Δ ▲ x)
  have h1 : TreeSteps (tagStem ▲ (Δ ▲ x)) (Δ ▲ (K_t ▲ (K_t ▲ Δ)) ▲ (x ▲ (K_t ▲ (K_t ▲ Δ)))) :=
    (tagStem_steps (Δ ▲ x)).trans (.single (.stem x Δ (K_t ▲ (K_t ▲ Δ))))
  have h2 := TreeSteps.appL (K_t ▲ (K_t ▲ trueT)) (TreeSteps.appL falseT (TreeSteps.appR Δ h1))
  have h3 : TreeSteps (Δ ▲ (Δ ▲ (K_t ▲ (K_t ▲ Δ)) ▲ (x ▲ (K_t ▲ (K_t ▲ Δ)))) ▲ falseT ▲ (K_t ▲ (K_t ▲ trueT)))
      (K_t ▲ (K_t ▲ trueT) ▲ (K_t ▲ (K_t ▲ Δ)) ▲ (x ▲ (K_t ▲ (K_t ▲ Δ)))) :=
    .single (.fork (K_t ▲ (K_t ▲ Δ)) (x ▲ (K_t ▲ (K_t ▲ Δ))) falseT (K_t ▲ (K_t ▲ trueT)))
  have h4 : TreeSteps (K_t ▲ (K_t ▲ trueT) ▲ (K_t ▲ (K_t ▲ Δ)) ▲ (x ▲ (K_t ▲ (K_t ▲ Δ)))) trueT :=
    (TreeSteps.appL _ (K_t_steps (K_t ▲ trueT) _)).trans (K_t_steps trueT _)
  exact ((h0.trans h2).trans h3).trans h4

theorem isStemTree_fork (w x : TreeTerm) : TreeSteps (isStemTree ▲ (Δ ▲ w ▲ x)) falseT := by
  have h0 := isStemTree_apply (Δ ▲ w ▲ x)
  have h1 : TreeSteps (tagStem ▲ (Δ ▲ w ▲ x)) Δ :=
    ((tagStem_steps (Δ ▲ w ▲ x)).trans (.single (.fork w x Δ (K_t ▲ (K_t ▲ Δ))))).trans
      ((TreeSteps.appL x (K_t_steps (K_t ▲ Δ) w)).trans (K_t_steps Δ x))
  have h2 := TreeSteps.appL (K_t ▲ (K_t ▲ trueT)) (TreeSteps.appL falseT (TreeSteps.appR Δ h1))
  exact (h0.trans h2).trans (.single (.leaf falseT (K_t ▲ (K_t ▲ trueT))))

/-- Extract the inner child of a stem `Δ ▲ x`: `unStem ▲ (Δ ▲ x) ▲ bStem →* bStem ▲ x`. -/
def unStem : TreeTerm :=
  C_t ▲ (B_t ▲ B_t ▲ (C_t ▲ (B_t ▲ Δ ▲ (C_t ▲ I_t ▲ Δ)) ▲ Δ)) ▲ (B_t ▲ K_t)

theorem unStem_steps (t bStem : TreeTerm) :
    TreeSteps (unStem ▲ t ▲ bStem) (Δ ▲ (t ▲ Δ) ▲ Δ ▲ (B_t ▲ K_t ▲ bStem)) := by
  have h1 : TreeSteps (unStem ▲ t)
      (B_t ▲ B_t ▲ (C_t ▲ (B_t ▲ Δ ▲ (C_t ▲ I_t ▲ Δ)) ▲ Δ) ▲ t ▲ (B_t ▲ K_t)) :=
    C_t_steps (B_t ▲ B_t ▲ (C_t ▲ (B_t ▲ Δ ▲ (C_t ▲ I_t ▲ Δ)) ▲ Δ)) (B_t ▲ K_t) t
  have h2 : TreeSteps (B_t ▲ B_t ▲ (C_t ▲ (B_t ▲ Δ ▲ (C_t ▲ I_t ▲ Δ)) ▲ Δ) ▲ t)
      (B_t ▲ (C_t ▲ (B_t ▲ Δ ▲ (C_t ▲ I_t ▲ Δ)) ▲ Δ ▲ t)) :=
    B_t_steps B_t (C_t ▲ (B_t ▲ Δ ▲ (C_t ▲ I_t ▲ Δ)) ▲ Δ) t
  have h3 : TreeSteps (C_t ▲ (B_t ▲ Δ ▲ (C_t ▲ I_t ▲ Δ)) ▲ Δ ▲ t) (Δ ▲ (t ▲ Δ) ▲ Δ) :=
    (C_t_steps (B_t ▲ Δ ▲ (C_t ▲ I_t ▲ Δ)) Δ t).trans
      (TreeSteps.appL Δ ((B_t_steps Δ (C_t ▲ I_t ▲ Δ) t).trans
        (TreeSteps.appR Δ ((C_t_steps I_t Δ t).trans (TreeSteps.appL Δ (I_t_steps t))))))
  have h123 : TreeSteps (unStem ▲ t) (B_t ▲ (Δ ▲ (t ▲ Δ) ▲ Δ) ▲ (B_t ▲ K_t)) :=
    h1.trans (TreeSteps.appL (B_t ▲ K_t) (h2.trans (TreeSteps.appR B_t h3)))
  exact (TreeSteps.appL bStem h123).trans (B_t_steps (Δ ▲ (t ▲ Δ) ▲ Δ) (B_t ▲ K_t) bStem)

theorem unStem_stem (x bStem : TreeTerm) : TreeSteps (unStem ▲ (Δ ▲ x) ▲ bStem) (bStem ▲ x) :=
  ((unStem_steps (Δ ▲ x) bStem).trans (.single (.fork x Δ Δ (B_t ▲ K_t ▲ bStem)))).trans
    ((TreeSteps.appL Δ (B_t_steps K_t bStem x)).trans (K_t_steps (bStem ▲ x) Δ))

/-- Live 3-way structural triage combinator in `{Δ}`:
`triageTree ▲ t ▲ bLeaf ▲ bStem ▲ bFork` dispatches directly on leaf `Δ`, stem `Δ ▲ x`,
and fork `Δ ▲ w ▲ x`. -/
def triageHead : TreeTerm := S_t ▲ (B_t ▲ B_t ▲ isStemTree) ▲ unStem

def triageTree : TreeTerm :=
  S_t ▲ (B_t ▲ B_t ▲ (B_t ▲ C_t ▲ (B_t ▲ (B_t ▲ B_t) ▲ triageHead))) ▲ Δ

theorem triageHead_steps (t bStem : TreeTerm) :
    TreeSteps (triageHead ▲ t ▲ bStem) (isStemTree ▲ t ▲ (unStem ▲ t ▲ bStem)) := by
  have h1 : TreeSteps (triageHead ▲ t) ((B_t ▲ B_t ▲ isStemTree ▲ t) ▲ (unStem ▲ t)) :=
    S_t_steps (B_t ▲ B_t ▲ isStemTree) unStem t
  have h2 : TreeSteps (B_t ▲ B_t ▲ isStemTree ▲ t) (B_t ▲ (isStemTree ▲ t)) :=
    B_t_steps B_t isStemTree t
  exact (TreeSteps.appL bStem (h1.trans (TreeSteps.appL (unStem ▲ t) h2))).trans
    (B_t_steps (isStemTree ▲ t) (unStem ▲ t) bStem)

theorem triageTree_steps (t bLeaf bStem bFork : TreeTerm) :
    TreeSteps (triageTree ▲ t ▲ bLeaf ▲ bStem ▲ bFork)
      (isStemTree ▲ t ▲ (unStem ▲ t ▲ bStem) ▲ (Δ ▲ t ▲ bLeaf ▲ bFork)) := by
  have h1 : TreeSteps (triageTree ▲ t)
      ((B_t ▲ B_t ▲ (B_t ▲ C_t ▲ (B_t ▲ (B_t ▲ B_t) ▲ triageHead)) ▲ t) ▲ (Δ ▲ t)) :=
    S_t_steps (B_t ▲ B_t ▲ (B_t ▲ C_t ▲ (B_t ▲ (B_t ▲ B_t) ▲ triageHead))) Δ t
  have h2 : TreeSteps (B_t ▲ B_t ▲ (B_t ▲ C_t ▲ (B_t ▲ (B_t ▲ B_t) ▲ triageHead)) ▲ t)
      (B_t ▲ (C_t ▲ (B_t ▲ B_t ▲ (triageHead ▲ t)))) :=
    (B_t_steps B_t (B_t ▲ C_t ▲ (B_t ▲ (B_t ▲ B_t) ▲ triageHead)) t).trans
      (TreeSteps.appR B_t
        ((B_t_steps C_t (B_t ▲ (B_t ▲ B_t) ▲ triageHead) t).trans
          (TreeSteps.appR C_t (B_t_steps (B_t ▲ B_t) triageHead t))))
  have ht : TreeSteps (triageTree ▲ t) (B_t ▲ (C_t ▲ (B_t ▲ B_t ▲ (triageHead ▲ t))) ▲ (Δ ▲ t)) :=
    h1.trans (TreeSteps.appL (Δ ▲ t) h2)
  have hL : TreeSteps (triageTree ▲ t ▲ bLeaf)
      (C_t ▲ (B_t ▲ B_t ▲ (triageHead ▲ t)) ▲ (Δ ▲ t ▲ bLeaf)) :=
    (TreeSteps.appL bLeaf ht).trans
      (B_t_steps (C_t ▲ (B_t ▲ B_t ▲ (triageHead ▲ t))) (Δ ▲ t) bLeaf)
  have hS : TreeSteps (triageTree ▲ t ▲ bLeaf ▲ bStem)
      (B_t ▲ (triageHead ▲ t ▲ bStem) ▲ (Δ ▲ t ▲ bLeaf)) :=
    ((TreeSteps.appL bStem hL).trans
      (C_t_steps (B_t ▲ B_t ▲ (triageHead ▲ t)) (Δ ▲ t ▲ bLeaf) bStem)).trans
      (TreeSteps.appL (Δ ▲ t ▲ bLeaf) (B_t_steps B_t (triageHead ▲ t) bStem))
  have hF : TreeSteps (triageTree ▲ t ▲ bLeaf ▲ bStem ▲ bFork)
      (triageHead ▲ t ▲ bStem ▲ (Δ ▲ t ▲ bLeaf ▲ bFork)) :=
    (TreeSteps.appL bFork hS).trans (B_t_steps (triageHead ▲ t ▲ bStem) (Δ ▲ t ▲ bLeaf) bFork)
  exact hF.trans (TreeSteps.appL (Δ ▲ t ▲ bLeaf ▲ bFork) (triageHead_steps t bStem))

theorem triageTree_leaf (bLeaf bStem bFork : TreeTerm) :
    TreeSteps (triageTree ▲ Δ ▲ bLeaf ▲ bStem ▲ bFork) bLeaf :=
  ((triageTree_steps Δ bLeaf bStem bFork).trans
    (TreeSteps.appL _ (TreeSteps.appL _ isStemTree_leaf))).trans
    ((falseT_steps _ _).trans (.single (.leaf bLeaf bFork)))

theorem triageTree_stem (x bLeaf bStem bFork : TreeTerm) :
    TreeSteps (triageTree ▲ (Δ ▲ x) ▲ bLeaf ▲ bStem ▲ bFork) (bStem ▲ x) :=
  ((triageTree_steps (Δ ▲ x) bLeaf bStem bFork).trans
    (TreeSteps.appL _ (TreeSteps.appL _ (isStemTree_stem x)))).trans
    ((trueT_steps _ _).trans (unStem_stem x bStem))

theorem triageTree_fork (w x bLeaf bStem bFork : TreeTerm) :
    TreeSteps (triageTree ▲ (Δ ▲ w ▲ x) ▲ bLeaf ▲ bStem ▲ bFork) (bFork ▲ w ▲ x) :=
  ((triageTree_steps (Δ ▲ w ▲ x) bLeaf bStem bFork).trans
    (TreeSteps.appL _ (TreeSteps.appL _ (isStemTree_fork w x)))).trans
    ((falseT_steps _ _).trans (.single (.fork w x bLeaf bFork)))

/-! ### Equational Non-Extensionality (`S_t ▲ K_t ▲ S_t` vs `S_t ▲ K_t ▲ K_t`) -/

def SKS_t : TreeTerm := S_t ▲ K_t ▲ S_t
def SKK_t : TreeTerm := S_t ▲ K_t ▲ K_t

theorem SKS_t_ext (x : TreeTerm) : TreeSteps (SKS_t ▲ x) x :=
  (S_t_steps K_t S_t x).trans (K_t_steps x (S_t ▲ x))

theorem SKK_t_ext (x : TreeTerm) : TreeSteps (SKK_t ▲ x) x :=
  (S_t_steps K_t K_t x).trans (K_t_steps x (K_t ▲ x))

theorem SKS_SKK_ext_conv (x : TreeTerm) : TreeConv (SKS_t ▲ x) (SKK_t ▲ x) :=
  (treeConv_of_steps (SKS_t_ext x)).trans (treeConv_of_steps (SKK_t_ext x)).symm

theorem S_t_two_args (x y : TreeTerm) : TreeSteps (S_t ▲ x ▲ y) (Δ ▲ (Δ ▲ y) ▲ x) := by
  have h1 : TreeSteps (S_t ▲ x) ((S_step ▲ x) ▲ (K_t ▲ stemWrap ▲ x)) :=
    .single (.stem (K_t ▲ stemWrap) S_step x)
  have h2 : TreeSteps ((S_step ▲ x) ▲ (K_t ▲ stemWrap ▲ x)) (Δ ▲ (Δ ▲ (K_t ▲ x)) ▲ stemWrap) :=
    TreeSteps.app (S_step_steps x) (K_t_steps stemWrap x)
  have h3 : TreeSteps (Δ ▲ (Δ ▲ (K_t ▲ x)) ▲ stemWrap ▲ y) ((stemWrap ▲ y) ▲ (K_t ▲ x ▲ y)) :=
    .single (.stem (K_t ▲ x) stemWrap y)
  have h4 : TreeSteps ((stemWrap ▲ y) ▲ (K_t ▲ x ▲ y)) (Δ ▲ (Δ ▲ y) ▲ x) :=
    TreeSteps.app (stemWrap_steps y) (K_t_steps x y)
  exact ((TreeSteps.appL y (h1.trans h2)).trans h3).trans h4

/-- Live `{Δ}` discriminator separating extensionally equal `S_t K_t S_t` from `S_t K_t K_t`. -/
def getForkL : TreeTerm := C_t ▲ (C_t ▲ Δ ▲ Δ) ▲ K_t
def getStem : TreeTerm := C_t ▲ unStem ▲ I_t
def discSKS_tree : TreeTerm := B_t ▲ isStemTree ▲ (B_t ▲ getStem ▲ getForkL)

theorem getForkL_fork (w x : TreeTerm) : TreeSteps (getForkL ▲ (Δ ▲ w ▲ x)) w :=
  ((C_t_steps (C_t ▲ Δ ▲ Δ) K_t (Δ ▲ w ▲ x)).trans
    (TreeSteps.appL K_t (C_t_steps Δ Δ (Δ ▲ w ▲ x)))).trans
    ((TreeSteps.single (.fork w x Δ K_t)).trans (K_t_steps w x))

theorem getStem_stem (x : TreeTerm) : TreeSteps (getStem ▲ (Δ ▲ x)) x :=
  (C_t_steps unStem I_t (Δ ▲ x)).trans ((unStem_stem x I_t).trans (I_t_steps x))

theorem discSKS_tree_sep :
    TreeSteps (discSKS_tree ▲ SKS_t) falseT ∧ TreeSteps (discSKS_tree ▲ SKK_t) trueT := by
  have step_disc : ∀ u : TreeTerm,
      TreeSteps (discSKS_tree ▲ (S_t ▲ K_t ▲ u)) (isStemTree ▲ u) := fun u =>
    (TreeSteps.appR discSKS_tree (S_t_two_args K_t u)).trans
      ((B_t_steps isStemTree (B_t ▲ getStem ▲ getForkL) (Δ ▲ (Δ ▲ u) ▲ K_t)).trans
        (TreeSteps.appR isStemTree
          ((B_t_steps getStem getForkL (Δ ▲ (Δ ▲ u) ▲ K_t)).trans
            ((TreeSteps.appR getStem (getForkL_fork (Δ ▲ u) K_t)).trans (getStem_stem u)))))
  exact ⟨(step_disc S_t).trans (isStemTree_fork (Δ ▲ (K_t ▲ stemWrap)) S_step),
         (step_disc K_t).trans (isStemTree_stem Δ)⟩

/-- **Equational Non-Extensionality of Tree Calculus (`not_treeConv_SKS_SKK`)**:
`S_t ▲ K_t ▲ S_t` and `S_t ▲ K_t ▲ K_t` agree on every argument yet are strictly non-convertible! -/
theorem not_treeConv_SKS_SKK : ¬ TreeConv SKS_t SKK_t := by
  intro hc
  have h1 : TreeConv (discSKS_tree ▲ SKS_t) (discSKS_tree ▲ SKK_t) := TreeConv.appR discSKS_tree hc
  have h2 : TreeConv trueT falseT :=
    (treeConv_of_steps discSKS_tree_sep.2).symm.trans
      (h1.symm.trans (treeConv_of_steps discSKS_tree_sep.1))
  exact not_treeConv_true_false h2

/-- Combined summary theorem of `Ski.TreeCalc`. -/
theorem treeCalc_summary :
    -- 1. Exact normal-form characterization (unlabelled binary trees)
    (∀ M, TreeNorm M ↔ ∀ u, ¬ TreeStep M u) ∧
    -- 2. Church–Rosser confluence & unique normal forms
    ((∀ t u v, TreeSteps t u → TreeSteps t v → ∃ w, TreeSteps u w ∧ TreeSteps v w) ∧
     (∀ M N, TreeNorm M → TreeNorm N → TreeConv M N → M = N)) ∧
    -- 3. Sound `SKI` simulation & Turing's fixed-point combinator `Theta_t`
    ((∀ t u, Convertible t u → TreeConv (trSKI_tree t) (trSKI_tree u)) ∧
     (∀ f, TreeSteps (Theta_t ▲ f) (f ▲ (Theta_t ▲ f)))) ∧
    -- 4. Live 3-way structural triage (`triageTree`)
    ((∀ bL bS bF, TreeSteps (triageTree ▲ Δ ▲ bL ▲ bS ▲ bF) bL) ∧
     (∀ x bL bS bF, TreeSteps (triageTree ▲ (Δ ▲ x) ▲ bL ▲ bS ▲ bF) (bS ▲ x)) ∧
     (∀ w x bL bS bF, TreeSteps (triageTree ▲ (Δ ▲ w ▲ x) ▲ bL ▲ bS ▲ bF) (bF ▲ w ▲ x))) ∧
    -- 5. Equational non-extensionality (`S_t K_t S_t` vs `S_t K_t K_t`)
    ((∀ x, TreeConv (SKS_t ▲ x) (SKK_t ▲ x)) ∧ ¬ TreeConv SKS_t SKK_t) :=
  ⟨treeNorm_iff_normal,
   ⟨fun _ _ _ h1 h2 => treeSteps_confluent h1 h2, fun _ _ hM hN hc => treeConv_normal_eq hM hN hc⟩,
   ⟨fun _ _ h => trSKI_tree_conv h, Theta_t_steps⟩,
   ⟨triageTree_leaf, triageTree_stem, triageTree_fork⟩,
   ⟨SKS_SKK_ext_conv, not_treeConv_SKS_SKK⟩⟩

end Part3Introspection

end TreeCalc
