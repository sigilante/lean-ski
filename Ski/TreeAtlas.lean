import Ski.TreeDynamics

/-!
# Minimal Atlas of Tree Calculus (`Δ`): Size-11 Dichotomy, Head-Reduction `SN`, Non-Atomic Basis, & `{stem, fork}` Divergence

Building on Barry Jay's Tree Calculus (`Ski/TreeCalc.lean`, `Ski/TreeIntensional.lean`, and
`Ski/TreeDynamics.lean`; see Barry Jay's Coq formalizations at
`https://github.com/barry-jay-personal/tree-calculus` for B. Jay, *Reflective Programs in Tree
Calculus* (2020–2021), as well as `https://github.com/Barry-Jay/Tree-calculus` (2019) and
`https://github.com/Barry-Jay/SF` (2015)), this module formalizes size-10/11 normalization
classification, a 3-node non-atomic generator, and `{stem, fork}` divergence for Tree Calculus
(`Δ`), all strictly constructive (`{propext, Quot.sound}` only, zero `Classical.choice`, zero
`native_decide`). Throughout, `treeSize` counts **nodes** (not leaves in Jay's book p. 27 sense).

## Part 1 — Head-Reduction Strong Normalization (`treeSN_headCtx_leaf/stem/fork`) & Size-10 Full `SN`
- **Head-context perpetuality**: following Barry Jay's head reduction (*Reflective Programs in
  Tree Calculus*, p. 87; Coq `Rewriting_theorems.v`: `hap1`) and staged reduction (p. 87), for
  any head context `C : HeadCtx` (`hole`, `appL C a`, or `arg0 C y z := Δ ▲ (C[·]) ▲ y ▲ z`),
  contracting the head redex preserves `TreeSN` backwards once any erased argument is `TreeSN`
  (instances of a standard fact about orthogonal rewriting, proved directly here for head
  redexes):
  - `treeSN_headCtx_leaf`: `TreeSN (C.plug y) → TreeSN z → TreeSN (C.plug (Δ ▲ Δ ▲ y ▲ z))`
  - `treeSN_headCtx_stem`: `TreeSN (C.plug ((y ▲ z) ▲ (x ▲ z))) → TreeSN (C.plug (Δ ▲ (Δ ▲ x) ▲ y ▲ z))`
  - `treeSN_headCtx_fork`: `TreeSN (C.plug (z ▲ w ▲ x)) → TreeSN y → TreeSN (C.plug (Δ ▲ (Δ ▲ w ▲ x) ▲ y ▲ z))`
- **Sound head-reduction SN evaluator (`snPerp`)** based on staged reduction with erased-argument
  checks, certifying:
  - **`tree_le_10_SN`**: every closed `TreeTerm` of `treeSize t ≤ 10` (evaluated Catalan count:
    6,918 trees) is **Strongly Normalizing** (upgrading `TreeDynamics.tree_le_9_SN` to size 10,
    proving **11 nodes** is the exact minimal divergence threshold for both `TreeWN` and
    `TreeSN`).

## Part 2 — Complete Exact Size-11 Classification & `WN ↔ SN` Through Size 11
- **All 4 non-normalizing 11-node witnesses**:
  1. `TreeDynamics.omega11_a` (proved `¬ TreeWN` in `TreeDynamics`),
  2. `TreeDynamics.omega11_b` (`omega11_b_not_WN`: `treedev` head cycle at entry 23, period 18),
  3. `omega11_c := Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ Δ)) ▲ (Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ Δ))))` (`omega11_c_not_WN`:
     `treedev` head cycle at entry 76, period 12; evaluated `+3` spine args/cycle),
  4. `omega11_d := Δ ▲ (Δ ▲ Δ) ▲ Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ Δ))))` (`omega11_d_not_WN`:
     reduces in 1 `stem` step to `omega11_c`).
- **`tree_sz11_exact_SN_dichotomy`** & **`tree_sz11_exact_WN_dichotomy`**: across all closed
  `TreeTerm`s of `treeSize t = 11` (evaluated count: 16,796 trees), all except the 4 named trees
  (evaluated count: 16,792) are Strongly Normalizing (`TreeSN`, hence `TreeWN`), while exactly
  `omega11_a`, `omega11_b`, `omega11_c`, and `omega11_d` fail to normalize (`¬ TreeWN`, hence
  `¬ TreeSN`).
- **`tree_le_11_wn_iff_sn`**: for every closed `TreeTerm` of `treeSize t ≤ 11` (evaluated count:
  23,714 trees), `TreeWN t ↔ TreeSN t`. In contrast, **`wn_not_sn_sz14`** instantiates Barry
  Jay's `K D (ω ω)` example (*Reflective Programs in Tree Calculus*, p. 68, 27 nodes) with our
  11-node `omega11_a` in place of `ω ω`: `Δ ▲ Δ ▲ Δ ▲ omega11_a` (14 nodes) is `TreeWN` via
  `leaf` yet `¬ TreeSN` (sizes 12 and 13 remain open in this module).

## Part 3 — Minimal Non-Atomic Generator Size (`min_nonatom_gen_size_3`)
- **`delta3 := Δ ▲ Δ ▲ Δ`** (3 nodes): generates `Δ` in 1 `leaf` step (`(K Δ) (K Δ) → Δ`, an
  immediate corollary of the kernel rule, cf. Jay p. 78), hence generates every `TreeTerm` by
  congruence (`delta3_is_basis`).
- **`delta2 := Δ ▲ Δ`** (the unique 2-node `TreeTerm`): `TreeGen delta2` is closed under
  `TreeStep` and contains only `.app` terms, so `delta2` cannot generate `Δ` (`delta2_not_basis`).
- **`min_nonatom_gen_size_3`**: **3 nodes** is the minimal size of a non-atomic single-combinator
  basis for Tree Calculus (proving existence at 3 nodes via `delta3`; `Δ ▲ (Δ ▲ Δ)` is not
  addressed here).

## Part 4 — `{stem, fork}` (`StepSF`) Divergence Without the Kernel (`leaf`) Rule (`stepSF_not_SN`)
- Following the self-embedding pattern of Jay's `Y f = f (Y f) = ...` (*Reflective Programs in
  Tree Calculus*, pp. 44, 81), a 22-node tree **`s22`** (which uses `Δ ▲ Δ = K` as a subtree;
  only the kernel/`leaf` reduction rule is absent) reduces in **5 `StepSF` steps** to `c13 ▲ s22`
  (`s22_self_embed_SF`), giving a direct structural proof of **`s22_not_SF_SN`** and
  **`stepSF_not_SN`** (`∃ t, ¬ Acc (fun u t => StepSF t u) t`) — contrasting with
  `TreeDynamics.stepLF_SN` (`{leaf, fork}` is unconditionally SN, whereas `{stem, fork}` diverges
  even without the `leaf` rule).
-/

set_option autoImplicit false

namespace TreeAtlas

open TreeCalc TreeIntensional TreeDynamics

/-! ## Part 1: Perpetual Strong Normalization Strategy & Size-10 Full `SN` -/

section PerpetualSN

/-- Multi-step `TreeStep` with at least one step. -/
inductive TreeStepsPlus : TreeTerm → TreeTerm → Prop
  | single {t u : TreeTerm} : TreeStep t u → TreeStepsPlus t u
  | step {t u v : TreeTerm} : TreeStep t u → TreeStepsPlus u v → TreeStepsPlus t v

theorem treeSN_to_accPlus {t : TreeTerm} (h : TreeSN t) :
    Acc (fun u t => TreeStepsPlus t u) t := by
  induction h with
  | intro t _ ih =>
    refine Acc.intro t fun u hu => ?_
    cases hu with
    | single h1 => exact ih u h1
    | step h1 hrest => exact (ih _ h1).inv hrest

theorem treeSN_node : TreeSN Δ :=
  Acc.intro Δ fun _ hu => by cases hu

theorem treeSN_stem {x : TreeTerm} (hx : TreeSN x) : TreeSN (Δ ▲ x) := by
  induction hx with
  | intro x _ ih =>
    refine Acc.intro (Δ ▲ x) fun u hu => ?_
    cases hu with
    | appL _ h1 => cases h1
    | appR _ h1 => exact ih _ h1

theorem treeSN_fork {w x : TreeTerm} (hw : TreeSN w) (hx : TreeSN x) : TreeSN (Δ ▲ w ▲ x) := by
  induction hw generalizing x with
  | intro w _ ihw =>
    induction hx with
    | intro x hacc ihx =>
      refine Acc.intro (Δ ▲ w ▲ x) fun u hu => ?_
      cases hu with
      | appL _ h1 =>
        cases h1 with
        | appL _ h2 => cases h2
        | appR _ h2 => exact ihw _ h2 (Acc.intro x hacc)
      | appR _ h1 => exact ihx _ h1

theorem treeSN_appR {f a : TreeTerm} (h : TreeSN (f ▲ a)) : TreeSN a := by
  generalize heq : f ▲ a = t at h
  induction h generalizing f a with
  | intro t _ ih =>
    subst heq
    exact Acc.intro a fun a' ha' => ih (f ▲ a') (.appR f ha') rfl

/-- Head-reduction contexts `C` in Tree Calculus:
- `hole`: `[]`
- `appL C a`: `C[·] ▲ a`
- `arg0 C y z`: `Δ ▲ C[·] ▲ y ▲ z` (head redex inside the selector argument of `Δ`). -/
inductive HeadCtx : Type
  | hole : HeadCtx
  | appL (C : HeadCtx) (a : TreeTerm) : HeadCtx
  | arg0 (C : HeadCtx) (y z : TreeTerm) : HeadCtx

/-- Plug a term `r` into a head context `C`. -/
def HeadCtx.plug : HeadCtx → TreeTerm → TreeTerm
  | .hole, r => r
  | .appL C a, r => C.plug r ▲ a
  | .arg0 C y z, r => Δ ▲ C.plug r ▲ y ▲ z

/-- Compose two head contexts (`(C.comp D).plug r = C.plug (D.plug r)`). -/
def HeadCtx.comp : HeadCtx → HeadCtx → HeadCtx
  | .hole, D => D
  | .appL C a, D => .appL (C.comp D) a
  | .arg0 C y z, D => .arg0 (C.comp D) y z

theorem HeadCtx.comp_plug (C D : HeadCtx) (r : TreeTerm) :
    (C.comp D).plug r = C.plug (D.plug r) := by
  induction C with
  | hole => rfl
  | appL C a ih => simp [HeadCtx.comp, HeadCtx.plug, ih]
  | arg0 C y z ih => simp [HeadCtx.comp, HeadCtx.plug, ih]

/-- One-step reduction strictly inside a head context `C`. -/
inductive HeadCtxStep : HeadCtx → HeadCtx → Prop
  | appL_ctx {C C' : HeadCtx} (a : TreeTerm) : HeadCtxStep C C' → HeadCtxStep (.appL C a) (.appL C' a)
  | appL_arg (C : HeadCtx) {a a' : TreeTerm} : TreeStep a a' → HeadCtxStep (.appL C a) (.appL C a')
  | arg0_ctx {C C' : HeadCtx} (y z : TreeTerm) : HeadCtxStep C C' → HeadCtxStep (.arg0 C y z) (.arg0 C' y z)
  | arg0_y (C : HeadCtx) {y y' : TreeTerm} (z : TreeTerm) : TreeStep y y' → HeadCtxStep (.arg0 C y z) (.arg0 C y' z)
  | arg0_z (C : HeadCtx) (y : TreeTerm) {z z' : TreeTerm} : TreeStep z z' → HeadCtxStep (.arg0 C y z) (.arg0 C y z')

theorem headCtx_step_lift {C C' : HeadCtx} (h : HeadCtxStep C C') (t : TreeTerm) :
    TreeStep (C.plug t) (C'.plug t) := by
  induction h with
  | appL_ctx a _ ih => exact .appL a ih
  | appL_arg C ha => exact .appR (C.plug t) ha
  | arg0_ctx y z _ ih => exact .appL z (.appL y (.appR Δ ih))
  | arg0_y C z hy => exact .appL z (.appR (Δ ▲ C.plug t) hy)
  | arg0_z C y hz => exact .appR (Δ ▲ C.plug t ▲ y) hz

theorem headCtx_plug_step {C : HeadCtx} {r r' : TreeTerm} (h : TreeStep r r') :
    TreeStep (C.plug r) (C.plug r') := by
  induction C with
  | hole => exact h
  | appL C a ih => exact .appL a ih
  | arg0 C y z ih => exact .appL z (.appL y (.appR Δ ih))

theorem headCtx_plug_spineLen_ge3 (C : HeadCtx) {r : TreeTerm} (hr : spineLen r ≥ 3) :
    spineLen (C.plug r) ≥ 3 := by
  induction C with
  | hole => exact hr
  | appL C a ih => simp [HeadCtx.plug, spineLen]; omega
  | arg0 C y z _ => simp [HeadCtx.plug, spineLen]

/-- Every `TreeStep` out of `C.plug r` (when `spineLen r ≥ 3`) either steps inside `r`
or steps strictly inside `C` — NO outer root redex can fire before `r` drops below spine length 3! -/
theorem headCtx_plug_step_inv (C : HeadCtx) {r u : TreeTerm} (hr : spineLen r ≥ 3)
    (hs : TreeStep (C.plug r) u) :
    (∃ r', TreeStep r r' ∧ u = C.plug r') ∨ (∃ C', HeadCtxStep C C' ∧ u = C'.plug r) := by
  induction C generalizing u with
  | hole => exact Or.inl ⟨u, hs, rfl⟩
  | appL C a ih =>
    have hsp : spineLen (C.plug r) ≥ 3 := headCtx_plug_spineLen_ge3 C hr
    simp only [HeadCtx.plug] at hs
    generalize heq : C.plug r ▲ a = t at hs
    cases hs with
    | leaf y z =>
      injection heq with h1 _
      rw [h1] at hsp; simp [spineLen] at hsp
    | stem x y z =>
      injection heq with h1 _
      rw [h1] at hsp; simp [spineLen] at hsp
    | fork w x y z =>
      injection heq with h1 _
      rw [h1] at hsp; simp [spineLen] at hsp
    | appL _ h1 =>
      injection heq with h1' h2'
      subst h2'; rw [← h1'] at h1
      rcases ih h1 with ⟨r', hr', hu⟩ | ⟨C', hC', hu⟩
      · exact Or.inl ⟨r', hr', by rw [hu]; rfl⟩
      · exact Or.inr ⟨.appL C' a, .appL_ctx a hC', by rw [hu]; rfl⟩
    | appR _ h1 =>
      injection heq with h1' h2'
      rw [← h2'] at h1; rw [← h1']
      exact Or.inr ⟨.appL C _, .appL_arg C h1, rfl⟩
  | arg0 C y z ih =>
    have hsp : spineLen (C.plug r) ≥ 3 := headCtx_plug_spineLen_ge3 C hr
    simp only [HeadCtx.plug] at hs
    generalize heq : Δ ▲ C.plug r ▲ y ▲ z = t at hs
    cases hs with
    | leaf y' z' =>
      injection heq with h1 _; injection h1 with h2 _; injection h2 with _ h3
      rw [h3] at hsp; simp [spineLen] at hsp
    | stem x' y' z' =>
      injection heq with h1 _; injection h1 with h2 _; injection h2 with _ h3
      rw [h3] at hsp; simp [spineLen] at hsp
    | fork w' x' y' z' =>
      injection heq with h1 _; injection h1 with h2 _; injection h2 with _ h3
      rw [h3] at hsp; simp [spineLen] at hsp
    | appR _ hz =>
      injection heq with h1 h2
      rw [← h2] at hz; rw [← h1]
      exact Or.inr ⟨.arg0 C y _, .arg0_z C y hz, rfl⟩
    | appL _ h1 =>
      injection heq with h1' h2'
      subst h2'; rw [← h1'] at h1
      cases h1 with
      | appR _ hy => exact Or.inr ⟨.arg0 C _ z, .arg0_y C z hy, rfl⟩
      | appL _ h2 =>
        cases h2 with
        | appL _ h3 => cases h3
        | appR _ h3 =>
          rcases ih h3 with ⟨r', hr', hu⟩ | ⟨C', hC', hu⟩
          · exact Or.inl ⟨r', hr', by rw [hu]; rfl⟩
          · exact Or.inr ⟨.arg0 C' y z, .arg0_ctx y z hC', by rw [hu]; rfl⟩

/-- **Perpetual SN — `leaf` rule (`treeSN_headCtx_leaf`)**:
if `C[y]` and the erased argument `z` are both strongly normalizing, then `C[Δ ▲ Δ ▲ y ▲ z]` is `TreeSN`. -/
theorem treeSN_headCtx_leaf {C : HeadCtx} {y z : TreeTerm}
    (hres : TreeSN (C.plug y)) (hz : TreeSN z) :
    TreeSN (C.plug (Δ ▲ Δ ▲ y ▲ z)) := by
  generalize heq : C.plug y = res at hres
  induction hres generalizing C y z with
  | intro res haccRes ihRes =>
    subst heq
    induction hz with
    | intro z haccZ ihZ =>
      refine Acc.intro (C.plug (Δ ▲ Δ ▲ y ▲ z)) fun u hu => ?_
      have hsp : spineLen (Δ ▲ Δ ▲ y ▲ z) ≥ 3 := by simp [spineLen]
      rcases headCtx_plug_step_inv C hsp hu with ⟨r', hr', rfl⟩ | ⟨C', hC', rfl⟩
      · cases hr' with
        | leaf _ _ => exact Acc.intro (C.plug y) haccRes
        | appR _ hz' => exact ihZ _ hz'
        | appL _ h1 =>
          cases h1 with
          | appL _ h2 =>
            cases h2 with
            | appL _ h3 => cases h3
            | appR _ h3 => cases h3
          | appR _ hy' =>
            exact ihRes (C.plug _) (headCtx_plug_step hy') (Acc.intro z haccZ) rfl
      · exact ihRes (C'.plug y) (headCtx_step_lift hC' y) (Acc.intro z haccZ) rfl

/-- **Perpetual SN — `stem` rule (`treeSN_headCtx_stem`)**:
since `stem` is non-erasing, `TreeSN C[(y ▲ z) ▲ (x ▲ z)]` alone implies `TreeSN C[Δ ▲ (Δ ▲ x) ▲ y ▲ z]`! -/
theorem treeSN_headCtx_stem {C : HeadCtx} {x y z : TreeTerm}
    (hres : TreeSN (C.plug ((y ▲ z) ▲ (x ▲ z)))) :
    TreeSN (C.plug (Δ ▲ (Δ ▲ x) ▲ y ▲ z)) := by
  have hplus := treeSN_to_accPlus hres
  generalize heq : C.plug ((y ▲ z) ▲ (x ▲ z)) = res at hplus
  induction hplus generalizing C x y z with
  | intro res _ ihRes =>
    subst heq
    refine Acc.intro (C.plug (Δ ▲ (Δ ▲ x) ▲ y ▲ z)) fun u hu => ?_
    have hsp : spineLen (Δ ▲ (Δ ▲ x) ▲ y ▲ z) ≥ 3 := by simp [spineLen]
    rcases headCtx_plug_step_inv C hsp hu with ⟨r', hr', rfl⟩ | ⟨C', hC', rfl⟩
    · cases hr' with
      | stem _ _ _ => exact hres
      | @appR _ _ z' hz' =>
        have hs1 : TreeStep (C.plug ((y ▲ z) ▲ (x ▲ z))) (C.plug ((y ▲ z') ▲ (x ▲ z))) :=
          headCtx_plug_step (.appL (x ▲ z) (.appR y hz'))
        have hs2 : TreeStep (C.plug ((y ▲ z') ▲ (x ▲ z))) (C.plug ((y ▲ z') ▲ (x ▲ z'))) :=
          headCtx_plug_step (.appR (y ▲ z') (.appR x hz'))
        exact ihRes _ (.step hs1 (.single hs2)) ((hres.inv hs1).inv hs2) rfl
      | appL _ h1 =>
        cases h1 with
        | appR _ hy' =>
          have hs := headCtx_plug_step (C := C) (.appL (x ▲ z) (.appL z hy'))
          exact ihRes _ (.single hs) (hres.inv hs) rfl
        | appL _ h2 =>
          cases h2 with
          | appL _ h3 => cases h3
          | appR _ h3 =>
            cases h3 with
            | appL _ h4 => cases h4
            | appR _ hx' =>
              have hs := headCtx_plug_step (C := C) (.appR (y ▲ z) (.appL z hx'))
              exact ihRes _ (.single hs) (hres.inv hs) rfl
    · have hs := headCtx_step_lift hC' ((y ▲ z) ▲ (x ▲ z))
      exact ihRes _ (.single hs) (hres.inv hs) rfl

/-- **Perpetual SN — `fork` rule (`treeSN_headCtx_fork`)**:
if `C[z ▲ w ▲ x]` and the erased argument `y` are both strongly normalizing, then
`C[Δ ▲ (Δ ▲ w ▲ x) ▲ y ▲ z]` is `TreeSN`. -/
theorem treeSN_headCtx_fork {C : HeadCtx} {w x y z : TreeTerm}
    (hres : TreeSN (C.plug (z ▲ w ▲ x))) (hy : TreeSN y) :
    TreeSN (C.plug (Δ ▲ (Δ ▲ w ▲ x) ▲ y ▲ z)) := by
  generalize heq : C.plug (z ▲ w ▲ x) = res at hres
  induction hres generalizing C w x y z with
  | intro res haccRes ihRes =>
    subst heq
    induction hy with
    | intro y haccY ihY =>
      refine Acc.intro (C.plug (Δ ▲ (Δ ▲ w ▲ x) ▲ y ▲ z)) fun u hu => ?_
      have hsp : spineLen (Δ ▲ (Δ ▲ w ▲ x) ▲ y ▲ z) ≥ 3 := by simp [spineLen]
      rcases headCtx_plug_step_inv C hsp hu with ⟨r', hr', rfl⟩ | ⟨C', hC', rfl⟩
      · cases hr' with
        | fork _ _ _ _ => exact Acc.intro (C.plug (z ▲ w ▲ x)) haccRes
        | appR _ hz' =>
          exact ihRes _ (headCtx_plug_step (.appL x (.appL w hz'))) (Acc.intro y haccY) rfl
        | appL _ h1 =>
          cases h1 with
          | appR _ hy' => exact ihY _ hy'
          | appL _ h2 =>
            cases h2 with
            | appL _ h3 => cases h3
            | appR _ h3 =>
              cases h3 with
              | appR _ hx' =>
                exact ihRes _ (headCtx_plug_step (.appR (z ▲ w) hx')) (Acc.intro y haccY) rfl
              | appL _ h4 =>
                cases h4 with
                | appL _ h5 => cases h5
                | appR _ hw' =>
                  exact ihRes _ (headCtx_plug_step (.appL x (.appR z hw'))) (Acc.intro y haccY) rfl
      · exact ihRes _ (headCtx_step_lift hC' (z ▲ w ▲ x)) (Acc.intro y haccY) rfl

/-! ### Sound Perpetual Strong Normalization Checker (`snPerp`) -/

/-- Return `(contracted, optional erased argument)` for the leftmost head redex
in head context `C` (Jay's head-reduction position, book p. 87; Coq `hap1`). -/
def headPerpStep? : TreeTerm → Option (TreeTerm × Option TreeTerm)
  | .node => none
  | .app .node _ => none
  | .app (.app .node _) _ => none
  | .app (.app (.app .node .node) y) z => some (y, some z)
  | .app (.app (.app .node (.app .node x)) y) z => some ((y ▲ z) ▲ (x ▲ z), none)
  | .app (.app (.app .node (.app (.app .node w) x)) y) z => some (z ▲ w ▲ x, some y)
  | .app (.app (.app .node u) y) z =>
    match headPerpStep? u with
    | some (u', er) => some (Δ ▲ u' ▲ y ▲ z, er)
    | none => none
  | .app f a =>
    match headPerpStep? f with
    | some (f', er) => some (f' ▲ a, er)
    | none => none

/-- Soundness of `headPerpStep?` by strong recursion on `treeSize t`. -/
theorem headPerpStep?_sound_sz : ∀ (n : Nat) (C : HeadCtx) (t t' : TreeTerm) (er : Option TreeTerm),
    treeSize t = n → headPerpStep? t = some (t', er) →
    TreeSN (C.plug t') → (∀ e, er = some e → TreeSN e) → TreeSN (C.plug t) := by
  intro n
  refine Nat.strongRecOn n fun n ih => ?_
  intro C t t' er hn h ht' her
  cases t with
  | node => cases h
  | app f a =>
    cases f with
    | node => cases h
    | app f1 f2 =>
      cases f1 with
      | node => cases h
      | app f11 f12 =>
        cases f11 with
        | node =>
          cases f12 with
          | node =>
            simp only [headPerpStep?, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact treeSN_headCtx_leaf ht' (her a rfl)
          | app u1 u2 =>
            cases u1 with
            | node =>
              simp only [headPerpStep?, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact treeSN_headCtx_stem ht'
            | app u11 u12 =>
              cases u11 with
              | node =>
                simp only [headPerpStep?, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                exact treeSN_headCtx_fork ht' (her f2 rfl)
              | app u111 u112 =>
                simp only [headPerpStep?] at h
                cases hsub : headPerpStep? ((u111 ▲ u112) ▲ u12 ▲ u2) with
                | none => rw [hsub] at h; cases h
                | some p =>
                  rw [hsub] at h
                  rcases p with ⟨u', er'⟩
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have hlt : treeSize ((u111 ▲ u112) ▲ u12 ▲ u2) < n := by
                    have h1 := treeSize_pos f2
                    have h2 := treeSize_pos a
                    simp only [treeSize] at hn ⊢; omega
                  have ht'' : TreeSN ((HeadCtx.comp C (.arg0 .hole f2 a)).plug u') := by
                    rw [HeadCtx.comp_plug]; exact ht'
                  have hres := ih _ hlt (HeadCtx.comp C (.arg0 .hole f2 a)) _ u' er' rfl hsub ht'' her
                  rw [HeadCtx.comp_plug] at hres
                  exact hres
        | app f111 f112 =>
          simp only [headPerpStep?] at h
          cases hsub : headPerpStep? ((f111 ▲ f112) ▲ f12 ▲ f2) with
          | none => rw [hsub] at h; cases h
          | some p =>
            rw [hsub] at h
            rcases p with ⟨f', er'⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hlt : treeSize ((f111 ▲ f112) ▲ f12 ▲ f2) < n := by
              have ha := treeSize_pos a
              simp only [treeSize] at hn ⊢; omega
            have ht'' : TreeSN ((HeadCtx.comp C (.appL .hole a)).plug f') := by
              rw [HeadCtx.comp_plug]; exact ht'
            have hres := ih _ hlt (HeadCtx.comp C (.appL .hole a)) _ f' er' rfl hsub ht'' her
            rw [HeadCtx.comp_plug] at hres
            exact hres

/-- Head-reduction Strong Normalization evaluator (following Jay's staged reduction, p. 87,
with erased-argument checks). -/
def snPerp : Nat → TreeTerm → Bool
  | 0, _ => false
  | _, .node => true
  | k + 1, .app .node x => snPerp k x
  | k + 1, .app (.app .node w) x => snPerp k w && snPerp k x
  | k + 1, t =>
    match headPerpStep? t with
    | none => false
    | some (t', none) => snPerp k t'
    | some (t', some e) => snPerp k e && snPerp k t'

theorem snPerp_sound : ∀ (k : Nat) (t : TreeTerm), snPerp k t = true → TreeSN t := by
  intro k
  induction k with
  | zero => intro t h; cases h
  | succ k ih =>
    intro t h
    cases t with
    | node => exact treeSN_node
    | app f a =>
      cases f with
      | node =>
        simp only [snPerp] at h
        exact treeSN_stem (ih a h)
      | app f1 f2 =>
        cases f1 with
        | node =>
          simp only [snPerp, Bool.and_eq_true] at h
          exact treeSN_fork (ih f2 h.1) (ih a h.2)
        | app f11 f12 =>
          simp only [snPerp] at h
          cases hs : headPerpStep? (((f11 ▲ f12) ▲ f2) ▲ a) with
          | none => rw [hs] at h; cases h
          | some p =>
            rw [hs] at h
            rcases p with ⟨t', er⟩
            cases er with
            | none =>
              exact headPerpStep?_sound_sz _ .hole _ t' none rfl hs (ih t' h) (fun _ hc => by cases hc)
            | some e =>
              rw [Bool.and_eq_true] at h
              refine headPerpStep?_sound_sz _ .hole _ t' (some e) rfl hs (ih t' h.2) ?_
              intro e' he'
              simp only [Option.some.injEq] at he'
              subst he'
              exact ih e h.1

/-! ### Complete Size-10 Full Strong Normalization (`tree_le_10_SN`) -/

theorem tree_sz10_1_9_SN : allPairs (snPerp 30) (enumTrees 1) (enumTrees 9) = true := by decide +kernel
theorem tree_sz10_2_8_SN : allPairs (snPerp 30) (enumTrees 2) (enumTrees 8) = true := by decide +kernel
theorem tree_sz10_3_7_SN : allPairs (snPerp 30) (enumTrees 3) (enumTrees 7) = true := by decide +kernel
theorem tree_sz10_4_6_SN : allPairs (snPerp 30) (enumTrees 4) (enumTrees 6) = true := by decide +kernel
theorem tree_sz10_5_5_SN : allPairs (snPerp 30) (enumTrees 5) (enumTrees 5) = true := by decide +kernel
theorem tree_sz10_6_4_SN : allPairs (snPerp 60) (enumTrees 6) (enumTrees 4) = true := by decide +kernel
theorem tree_sz10_7_3_SN : allPairs (snPerp 30) (enumTrees 7) (enumTrees 3) = true := by decide +kernel
theorem tree_sz10_8_2_SN : allPairs (snPerp 30) (enumTrees 8) (enumTrees 2) = true := by decide +kernel
theorem tree_sz10_9_1_SN : allPairs (snPerp 30) (enumTrees 9) (enumTrees 1) = true := by decide +kernel

theorem tree_sz10_all_SN {t : TreeTerm} (hsz : treeSize t = 10) : TreeSN t := by
  cases t with
  | node => simp [treeSize] at hsz
  | app f a =>
    have hf1 := treeSize_pos f
    have ha1 := treeSize_pos a
    simp only [treeSize] at hsz
    have hcases : treeSize f = 1 ∨ treeSize f = 2 ∨ treeSize f = 3 ∨ treeSize f = 4 ∨
        treeSize f = 5 ∨ treeSize f = 6 ∨ treeSize f = 7 ∨ treeSize f = 8 ∨ treeSize f = 9 := by
      omega
    rcases hcases with hf | hf | hf | hf | hf | hf | hf | hf | hf
    · exact snPerp_sound 30 _ (allPairs_sound tree_sz10_1_9_SN (mem_enumTrees 1 f hf) (mem_enumTrees 9 a (by omega)))
    · exact snPerp_sound 30 _ (allPairs_sound tree_sz10_2_8_SN (mem_enumTrees 2 f hf) (mem_enumTrees 8 a (by omega)))
    · exact snPerp_sound 30 _ (allPairs_sound tree_sz10_3_7_SN (mem_enumTrees 3 f hf) (mem_enumTrees 7 a (by omega)))
    · exact snPerp_sound 30 _ (allPairs_sound tree_sz10_4_6_SN (mem_enumTrees 4 f hf) (mem_enumTrees 6 a (by omega)))
    · exact snPerp_sound 30 _ (allPairs_sound tree_sz10_5_5_SN (mem_enumTrees 5 f hf) (mem_enumTrees 5 a (by omega)))
    · exact snPerp_sound 60 _ (allPairs_sound tree_sz10_6_4_SN (mem_enumTrees 6 f hf) (mem_enumTrees 4 a (by omega)))
    · exact snPerp_sound 30 _ (allPairs_sound tree_sz10_7_3_SN (mem_enumTrees 7 f hf) (mem_enumTrees 3 a (by omega)))
    · exact snPerp_sound 30 _ (allPairs_sound tree_sz10_8_2_SN (mem_enumTrees 8 f hf) (mem_enumTrees 2 a (by omega)))
    · exact snPerp_sound 30 _ (allPairs_sound tree_sz10_9_1_SN (mem_enumTrees 9 f hf) (mem_enumTrees 1 a (by omega)))

/-- All closed `TreeTerm`s of `treeSize t ≤ 10` (evaluated count: 6,918) are Strongly Normalizing. -/
theorem tree_le_10_SN {t : TreeTerm} (hsz : treeSize t ≤ 10) : TreeSN t := by
  if h10 : treeSize t = 10 then
    exact tree_sz10_all_SN h10
  else
    exact tree_le_9_SN (by omega)

/-- **Exact Minimal Divergence Threshold for BOTH `TreeSN` and `TreeWN`**:
every closed `TreeTerm` of size `≤ 10` is strongly normalizing, while `omega11_a` of size `11`
has no normal form at all! -/
theorem tree_divergence_threshold_11_SN :
    (∀ t, treeSize t ≤ 10 → TreeSN t) ∧ (∃ t, treeSize t = 11 ∧ ¬ TreeWN t) :=
  ⟨fun _ h => tree_le_10_SN h, ⟨omega11_a, omega11_a_size, omega11_a_not_WN⟩⟩

end PerpetualSN

/-! ## Part 2: Complete Exact Size-11 Classification & `WN ↔ SN` Through Size 11 -/

section Size11Atlas

/-- Helper lemma: `appList (splitSpine k t).1 (splitSpine k t).2 = t` for every `k, t`! -/
theorem appList_splitSpineAux (t : TreeTerm) (acc : List TreeTerm) :
    appList Δ (splitSpineAux t acc) = appList t acc := by
  induction t generalizing acc with
  | node => rfl
  | app f a ihf _ =>
    simp only [splitSpineAux]
    rw [ihf (a :: acc)]
    rfl

theorem appList_splitSpine (k : Nat) (t : TreeTerm) :
    appList (splitSpine k t).1 (splitSpine k t).2 = t := by
  unfold splitSpine
  rw [← appList_append, List.take_append_drop, appList_splitSpineAux]
  rfl

/-- Third minimal non-normalizing closed `TreeTerm` (11 nodes):
`omega11_c := Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ Δ)) ▲ (Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ Δ))))`. -/
def omega11_c : TreeTerm :=
  Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ Δ)) ▲ (Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ Δ))))

/-- Fourth minimal non-normalizing closed `TreeTerm` (11 nodes), reducing in 1 `stem` step
to `omega11_c`:
`omega11_d := Δ ▲ (Δ ▲ Δ) ▲ Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ Δ))))`. -/
def omega11_d : TreeTerm :=
  Δ ▲ (Δ ▲ Δ) ▲ Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ Δ))))

theorem omega11_c_size : treeSize omega11_c = 11 := rfl
theorem omega11_d_size : treeSize omega11_d = 11 := rfl

/-- `omega11_d` reduces to `omega11_c` in a single `stem` step! -/
theorem omega11_d_step_c : TreeStep omega11_d omega11_c :=
  .appL _ (.stem Δ Δ (Δ ▲ Δ))

/-! ### `omega11_b_not_WN` (Entry 23, Period 18) -/

def headB : TreeTerm := (splitSpine 3 (treedevN 23 omega11_b)).1

theorem omega11_b_init_eq :
    treedevN 23 omega11_b = appList headB (splitSpine 3 (treedevN 23 omega11_b)).2 :=
  (appList_splitSpine 3 (treedevN 23 omega11_b)).symm

theorem omega11_b_cycle_head : (splitSpine 3 (treedevN 18 headB)).1 = headB := by decide +kernel

theorem omega11_b_cycle_eq :
    treedevN 18 headB = appList headB (splitSpine 3 (treedevN 18 headB)).2 := by
  have h := appList_splitSpine 3 (treedevN 18 headB)
  rw [omega11_b_cycle_head] at h
  exact h.symm

theorem omega11_b_cycle_ge3 : allSpineGe3 18 headB = true := by decide +kernel

/-- **`omega11_b_not_WN`**: `omega11_b` (11 nodes) has NO normal form! -/
theorem omega11_b_not_WN : ¬ TreeWN omega11_b :=
  treedev_head_cycle_not_WN (by omega) omega11_b_init_eq omega11_b_cycle_eq
    (allSpineGe3_sound omega11_b_cycle_ge3)

theorem omega11_b_not_SN : ¬ TreeSN omega11_b :=
  fun h => omega11_b_not_WN (treeSN_imp_WN h)

/-! ### `omega11_c_not_WN` (Entry 76, Period 12) & `omega11_d_not_WN` (1-step to `omega11_c`) -/

def headC : TreeTerm := (splitSpine 3 (treedevN 76 omega11_c)).1

theorem omega11_c_init_eq :
    treedevN 76 omega11_c = appList headC (splitSpine 3 (treedevN 76 omega11_c)).2 :=
  (appList_splitSpine 3 (treedevN 76 omega11_c)).symm

theorem omega11_c_cycle_head : (splitSpine 3 (treedevN 12 headC)).1 = headC := by decide +kernel

theorem omega11_c_cycle_eq :
    treedevN 12 headC = appList headC (splitSpine 3 (treedevN 12 headC)).2 := by
  have h := appList_splitSpine 3 (treedevN 12 headC)
  rw [omega11_c_cycle_head] at h
  exact h.symm

theorem omega11_c_cycle_ge3 : allSpineGe3 12 headC = true := by decide +kernel

/-- **`omega11_c_not_WN`**: `omega11_c` (11 nodes) has NO normal form! -/
theorem omega11_c_not_WN : ¬ TreeWN omega11_c :=
  treedev_head_cycle_not_WN (by omega) omega11_c_init_eq omega11_c_cycle_eq
    (allSpineGe3_sound omega11_c_cycle_ge3)

theorem omega11_c_not_SN : ¬ TreeSN omega11_c :=
  fun h => omega11_c_not_WN (treeSN_imp_WN h)

/-- **`omega11_d_not_WN`**: `omega11_d` (11 nodes) has NO normal form (since `omega11_d → omega11_c`,
and by Church–Rosser any normal form of `omega11_d` is also a normal form of `omega11_c`)! -/
theorem omega11_d_not_WN : ¬ TreeWN omega11_d := by
  rintro ⟨M, hM, hMn⟩
  have hconv : TreeConv omega11_c M :=
    .trans (.symm (treeConv_of_steps (.single omega11_d_step_c))) (treeConv_of_steps hM)
  exact omega11_c_not_WN ⟨M, treeConv_to_normal hMn hconv, hMn⟩

theorem omega11_d_not_SN : ¬ TreeSN omega11_d :=
  fun h => omega11_d_not_WN (treeSN_imp_WN h)

/-! ### Complete Size-11 Classification (`tree_sz11_exact_SN_dichotomy`) -/

/-- Checker: either `t` is one of the 4 non-normalizing size-11 terms, or `snPerp fuel t = true`. -/
def snPerpOrFour (fuel : Nat) (t : TreeTerm) : Bool :=
  (t == omega11_a) || (t == omega11_b) || (t == omega11_c) || (t == omega11_d) || snPerp fuel t

theorem tree_sz11_1_10_SN : allPairs (snPerp 65) (enumTrees 1) (enumTrees 10) = true := by decide +kernel
theorem tree_sz11_2_9_SN  : allPairs (snPerp 30) (enumTrees 2) (enumTrees 9)  = true := by decide +kernel
theorem tree_sz11_3_8_SN  : allPairs (snPerp 30) (enumTrees 3) (enumTrees 8)  = true := by decide +kernel
theorem tree_sz11_4_7_SN  : allPairs (snPerp 30) (enumTrees 4) (enumTrees 7)  = true := by decide +kernel
theorem tree_sz11_5_6_SN  : allPairs (snPerp 30) (enumTrees 5) (enumTrees 6)  = true := by decide +kernel
theorem tree_sz11_6_5_SN  : allPairs (snPerpOrFour 30) (enumTrees 6) (enumTrees 5) = true := by decide +kernel
theorem tree_sz11_7_4_SN  : allPairs (snPerpOrFour 65) (enumTrees 7) (enumTrees 4) = true := by decide +kernel
theorem tree_sz11_8_3_SN  : allPairs (snPerpOrFour 30) (enumTrees 8) (enumTrees 3) = true := by decide +kernel
theorem tree_sz11_9_2_SN  : allPairs (snPerp 30) (enumTrees 9) (enumTrees 2)  = true := by decide +kernel
theorem tree_sz11_10_1_SN : allPairs (snPerp 65) (enumTrees 10) (enumTrees 1) = true := by decide +kernel

theorem snPerpOrFour_sound {fuel : Nat} {t : TreeTerm} (h : snPerpOrFour fuel t = true)
    (hne : t ≠ omega11_a ∧ t ≠ omega11_b ∧ t ≠ omega11_c ∧ t ≠ omega11_d) : TreeSN t := by
  unfold snPerpOrFour at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((h1 | h2) | h3) | h4) | hsn
  · exact False.elim (hne.1 h1)
  · exact False.elim (hne.2.1 h2)
  · exact False.elim (hne.2.2.1 h3)
  · exact False.elim (hne.2.2.2 h4)
  · exact snPerp_sound fuel t hsn

theorem tree_sz11_other_SN {t : TreeTerm} (hsz : treeSize t = 11)
    (hne : t ≠ omega11_a ∧ t ≠ omega11_b ∧ t ≠ omega11_c ∧ t ≠ omega11_d) : TreeSN t := by
  cases t with
  | node => simp [treeSize] at hsz
  | app f a =>
    have hf1 := treeSize_pos f
    have ha1 := treeSize_pos a
    simp only [treeSize] at hsz
    have hcases : treeSize f = 1 ∨ treeSize f = 2 ∨ treeSize f = 3 ∨ treeSize f = 4 ∨
        treeSize f = 5 ∨ treeSize f = 6 ∨ treeSize f = 7 ∨ treeSize f = 8 ∨
        treeSize f = 9 ∨ treeSize f = 10 := by omega
    rcases hcases with hf | hf | hf | hf | hf | hf | hf | hf | hf | hf
    · exact snPerp_sound 65 _ (allPairs_sound tree_sz11_1_10_SN (mem_enumTrees 1 f hf) (mem_enumTrees 10 a (by omega)))
    · exact snPerp_sound 30 _ (allPairs_sound tree_sz11_2_9_SN  (mem_enumTrees 2 f hf) (mem_enumTrees 9 a (by omega)))
    · exact snPerp_sound 30 _ (allPairs_sound tree_sz11_3_8_SN  (mem_enumTrees 3 f hf) (mem_enumTrees 8 a (by omega)))
    · exact snPerp_sound 30 _ (allPairs_sound tree_sz11_4_7_SN  (mem_enumTrees 4 f hf) (mem_enumTrees 7 a (by omega)))
    · exact snPerp_sound 30 _ (allPairs_sound tree_sz11_5_6_SN  (mem_enumTrees 5 f hf) (mem_enumTrees 6 a (by omega)))
    · exact snPerpOrFour_sound (allPairs_sound tree_sz11_6_5_SN (mem_enumTrees 6 f hf) (mem_enumTrees 5 a (by omega))) hne
    · exact snPerpOrFour_sound (allPairs_sound tree_sz11_7_4_SN (mem_enumTrees 7 f hf) (mem_enumTrees 4 a (by omega))) hne
    · exact snPerpOrFour_sound (allPairs_sound tree_sz11_8_3_SN (mem_enumTrees 8 f hf) (mem_enumTrees 3 a (by omega))) hne
    · exact snPerp_sound 30 _ (allPairs_sound tree_sz11_9_2_SN  (mem_enumTrees 9 f hf) (mem_enumTrees 2 a (by omega)))
    · exact snPerp_sound 65 _ (allPairs_sound tree_sz11_10_1_SN (mem_enumTrees 10 f hf) (mem_enumTrees 1 a (by omega)))

/-- **Complete Exact Size-11 Strong Normalization Dichotomy**:
across all closed `TreeTerm`s of `treeSize t = 11` (evaluated count: 16,796), all except
`omega11_a`, `omega11_b`, `omega11_c`, `omega11_d` (evaluated count: 16,792) are Strongly
Normalizing, while those 4 diverge. -/
theorem tree_sz11_exact_SN_dichotomy {t : TreeTerm} (hsz : treeSize t = 11) :
    TreeSN t ↔ (t ≠ omega11_a ∧ t ≠ omega11_b ∧ t ≠ omega11_c ∧ t ≠ omega11_d) := by
  constructor
  · intro hsn
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl; exact omega11_a_not_SN hsn
    · rintro rfl; exact omega11_b_not_SN hsn
    · rintro rfl; exact omega11_c_not_SN hsn
    · rintro rfl; exact omega11_d_not_SN hsn
  · exact tree_sz11_other_SN hsz

/-- **Complete Exact Size-11 Weak Normalization Dichotomy**. -/
theorem tree_sz11_exact_WN_dichotomy {t : TreeTerm} (hsz : treeSize t = 11) :
    TreeWN t ↔ (t ≠ omega11_a ∧ t ≠ omega11_b ∧ t ≠ omega11_c ∧ t ≠ omega11_d) := by
  constructor
  · intro hwn
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl; exact omega11_a_not_WN hwn
    · rintro rfl; exact omega11_b_not_WN hwn
    · rintro rfl; exact omega11_c_not_WN hwn
    · rintro rfl; exact omega11_d_not_WN hwn
  · intro hne
    exact treeSN_imp_WN (tree_sz11_other_SN hsz hne)

/-- **`WN ↔ SN` Through Size 11 (`tree_le_11_wn_iff_sn`)**:
across all closed `TreeTerm`s of `treeSize t ≤ 11` (evaluated count: 23,714), weak normalization
coincides with strong normalization. -/
theorem tree_le_11_wn_iff_sn {t : TreeTerm} (hsz : treeSize t ≤ 11) :
    TreeWN t ↔ TreeSN t := by
  if h11 : treeSize t = 11 then
    rw [tree_sz11_exact_WN_dichotomy h11, tree_sz11_exact_SN_dichotomy h11]
  else
    have hsn : TreeSN t := tree_le_10_SN (by omega)
    exact ⟨fun _ => hsn, fun _ => treeSN_imp_WN hsn⟩

/-- **14-Node `WN ∧ ¬SN` Witness (`wn_not_sn_sz14`)**:
instantiating Barry Jay's `K D (ω ω)` example (book p. 68, 27 nodes) with our 11-node
`omega11_a` gives `Δ ▲ Δ ▲ Δ ▲ omega11_a` (14 nodes), which weakly normalizes to `Δ` in 1
`leaf` step yet is NOT strongly normalizing because `omega11_a` diverges (sizes 12 and 13
remain open in this module). -/
theorem wn_not_sn_sz14 :
    ∃ t, treeSize t = 14 ∧ TreeWN t ∧ ¬ TreeSN t := by
  refine ⟨Δ ▲ Δ ▲ Δ ▲ omega11_a, rfl, ?_, ?_⟩
  · exact ⟨Δ, .single (.leaf Δ omega11_a), .leaf⟩
  · intro hsn
    exact omega11_a_not_SN (treeSN_appR hsn)

end Size11Atlas

/-! ## Part 3: Exact Minimal Non-Atomic Generator of Tree Calculus (`min_nonatom_gen_size_3`) -/

section MinimalNonAtomicBasis

/-- Applicative closure generated by a single `TreeTerm` `X`. -/
inductive TreeGen (X : TreeTerm) : TreeTerm → Prop
  | gen : TreeGen X X
  | app {a b : TreeTerm} : TreeGen X a → TreeGen X b → TreeGen X (a ▲ b)

/-- `X` is a complete single-combinator basis for Tree Calculus if every `TreeTerm` is
`TreeConv`-convertible to a term in `TreeGen X`. -/
def IsTreeBasis (X : TreeTerm) : Prop :=
  ∀ t : TreeTerm, ∃ e, TreeGen X e ∧ TreeConv e t

/-- `delta2 := Δ ▲ Δ` (`K_t`, the unique size-2 `TreeTerm`). -/
def delta2 : TreeTerm := Δ ▲ Δ

/-- `delta3 := Δ ▲ Δ ▲ Δ` (3 nodes): generates `Δ` in 1 `leaf` step (`(K Δ) (K Δ) → Δ`,
cf. Jay p. 78). -/
def delta3 : TreeTerm := Δ ▲ Δ ▲ Δ

theorem delta3_size : treeSize delta3 = 3 := rfl

theorem delta3_step_delta : TreeStep (delta3 ▲ delta3) Δ :=
  .leaf Δ delta3

theorem delta3_generates_delta : ∃ e, TreeGen delta3 e ∧ TreeConv e Δ :=
  ⟨delta3 ▲ delta3, .app .gen .gen, treeConv_of_steps (.single delta3_step_delta)⟩

/-- **`delta3_is_basis`**: `Δ ▲ Δ ▲ Δ` (3 nodes) is a complete single-combinator basis for
all of Tree Calculus (corollary of `(K Δ) (K Δ) → Δ` plus congruence). -/
theorem delta3_is_basis : IsTreeBasis delta3 := by
  intro t
  induction t with
  | node => exact delta3_generates_delta
  | app f a ihf iha =>
    obtain ⟨ef, hgf, hcf⟩ := ihf
    obtain ⟨ea, hga, hca⟩ := iha
    exact ⟨ef ▲ ea, .app hgf hga, TreeConv.app hcf hca⟩

/-- Every term in `TreeGen delta2` is an application (`≠ Δ`). -/
theorem treeGen_delta2_ne_node {t : TreeTerm} (h : TreeGen delta2 t) : t ≠ Δ := by
  cases h with
  | gen => decide
  | app _ _ => intro hc; cases hc

/-- `TreeGen delta2` is strictly closed under `TreeStep` (only `leaf` can ever fire, returning
a `TreeGen delta2` subterm; `stem` and `fork` can never form)! -/
theorem treeGen_delta2_step {t u : TreeTerm} (ht : TreeGen delta2 t) (hs : TreeStep t u) :
    TreeGen delta2 u := by
  induction hs with
  | leaf y z =>
    cases ht with
    | app hf _ =>
      cases hf with
      | app _ hy => exact hy
  | stem x y z =>
    cases ht with
    | app hf _ =>
      cases hf with
      | app hff _ =>
        cases hff with
        | app h1 _ => exact False.elim (treeGen_delta2_ne_node h1 rfl)
  | fork w x y z =>
    cases ht with
    | app hf _ =>
      cases hf with
      | app hff _ =>
        cases hff with
        | app h1 _ => exact False.elim (treeGen_delta2_ne_node h1 rfl)
  | appL a _ ih =>
    cases ht with
    | gen => cases ‹TreeStep Δ _›
    | app hf ha => exact .app (ih hf) ha
  | appR f _ ih =>
    cases ht with
    | gen => cases ‹TreeStep Δ _›
    | app hf ha => exact .app hf (ih ha)

theorem treeGen_delta2_steps {t u : TreeTerm} (ht : TreeGen delta2 t) (hs : TreeSteps t u) :
    TreeGen delta2 u := by
  induction hs with
  | refl => exact ht
  | step h1 _ ih => exact ih (treeGen_delta2_step ht h1)

/-- **`delta2_not_basis`**: `Δ ▲ Δ` (size 2) CANNOT generate `Δ`, hence is not a Tree Calculus basis! -/
theorem delta2_not_basis : ¬ IsTreeBasis delta2 := by
  intro hb
  obtain ⟨e, hge, hce⟩ := hb Δ
  exact treeGen_delta2_ne_node (treeGen_delta2_steps hge (treeConv_to_normal .leaf hce)) rfl

/-- Any non-atomic `TreeTerm` of size `≤ 2` is literally `delta2 = Δ ▲ Δ`. -/
theorem nonatom_le_2_eq_delta2 {X : TreeTerm} (hne : X ≠ Δ) (hsz : treeSize X ≤ 2) :
    X = delta2 := by
  cases X with
  | node => exact False.elim (hne rfl)
  | app f a =>
    have hf1 := treeSize_pos f
    have ha1 := treeSize_pos a
    simp only [treeSize] at hsz
    cases f with
    | app f1 f2 =>
      have := treeSize_pos f1; have := treeSize_pos f2
      simp only [treeSize] at hsz; omega
    | node =>
      cases a with
      | app a1 a2 =>
        have := treeSize_pos a1; have := treeSize_pos a2
        simp only [treeSize] at hsz; omega
      | node => rfl

/-- **Exact Minimal Non-Atomic Generator Size (`min_nonatom_gen_size_3`)**:
NO non-atomic `TreeTerm` of size `≤ 2` generates Tree Calculus, while `delta3 = Δ ▲ Δ ▲ Δ`
of size `3` generates all of Tree Calculus! -/
theorem min_nonatom_gen_size_3 :
    (∀ X, X ≠ Δ → treeSize X ≤ 2 → ¬ IsTreeBasis X) ∧
    (∃ X, X ≠ Δ ∧ treeSize X = 3 ∧ IsTreeBasis X) := by
  refine ⟨fun X hne hsz => ?_, ⟨delta3, by decide, delta3_size, delta3_is_basis⟩⟩
  rw [nonatom_le_2_eq_delta2 hne hsz]
  exact delta2_not_basis

end MinimalNonAtomicBasis

/-! ## Part 4: `{stem, fork}` (`StepSF`) Divergence Without the Kernel (`leaf`) Rule (`stepSF_not_SN`) -/

section StepSFDivergence

/-- Strong normalization under `{stem, fork}` (`StepSF`). -/
def StepSFSN (t : TreeTerm) : Prop := Acc (fun u t => StepSF t u) t

/-- Non-empty multi-step `StepSF` reduction. -/
inductive StepsSFPlus : TreeTerm → TreeTerm → Prop
  | single {t u : TreeTerm} : StepSF t u → StepsSFPlus t u
  | step {t u v : TreeTerm} : StepSF t u → StepsSFPlus u v → StepsSFPlus t v

theorem stepSFSN_of_stepsPlus {t u : TreeTerm} (h : StepSFSN t) (hs : StepsSFPlus t u) :
    StepSFSN u := by
  induction hs with
  | single h1 => exact h.inv h1
  | step h1 _ ih => exact ih (h.inv h1)

theorem stepSFSN_appR {f a : TreeTerm} (h : StepSFSN (f ▲ a)) : StepSFSN a := by
  generalize heq : f ▲ a = t at h
  induction h generalizing f a with
  | intro t _ ih =>
    subst heq
    exact Acc.intro a fun a' ha' => ih (f ▲ a') (.appR f ha') rfl

/-- Combined relation: one `StepSF` step OR passing to the right immediate subterm. -/
inductive StepSFOrSubR : TreeTerm → TreeTerm → Prop
  | step {t u : TreeTerm} : StepSF t u → StepSFOrSubR t u
  | subR (f a : TreeTerm) : StepSFOrSubR (f ▲ a) a

/-- Transitive closure of `StepSFOrSubR`. -/
inductive StepSFOrSubRPlus : TreeTerm → TreeTerm → Prop
  | single {t u : TreeTerm} : StepSFOrSubR t u → StepSFOrSubRPlus t u
  | step {t u v : TreeTerm} : StepSFOrSubR t u → StepSFOrSubRPlus u v → StepSFOrSubRPlus t v

theorem stepSFOrSubRPlus_trans {t u v : TreeTerm}
    (h1 : StepSFOrSubRPlus t u) (h2 : StepSFOrSubRPlus u v) : StepSFOrSubRPlus t v := by
  induction h1 with
  | single hs => exact .step hs h2
  | step hs _ ih => exact .step hs (ih h2)

theorem stepsSFPlus_to_subRPlus {t u : TreeTerm} (h : StepsSFPlus t u) : StepSFOrSubRPlus t u := by
  induction h with
  | single h1 => exact .single (.step h1)
  | step h1 _ ih => exact .step (.step h1) ih

theorem stepSFSN_acc_subR {t : TreeTerm} (h : StepSFSN t) :
    Acc (fun u t => StepSFOrSubR t u) t := by
  induction h with
  | intro t hacc ih =>
    induction t with
    | node =>
      refine Acc.intro Δ fun u hu => ?_
      cases hu with
      | step hs => cases hs
    | app f a _ iha =>
      refine Acc.intro (f ▲ a) fun u hu => ?_
      cases hu with
      | step hs => exact ih u hs
      | subR _ _ =>
        exact iha (fun v hv => (stepSFSN_appR (Acc.intro (f ▲ a) hacc)).inv hv)
          (fun v hv => ih (f ▲ v) (.appR f hv) |> fun hfv => hfv.inv (.subR f v))

/-- Any `Acc` relation has no non-empty cycle in its transitive closure `StepSFOrSubRPlus`. -/
theorem acc_subR_no_cycle {x : TreeTerm} (h : Acc (fun u t => StepSFOrSubR t u) x) :
    ¬ StepSFOrSubRPlus x x := by
  have hplus : Acc (fun u t => StepSFOrSubRPlus t u) x := by
    induction h with
    | intro t _ ih =>
      refine Acc.intro t fun u hu => ?_
      cases hu with
      | single h1 => exact ih u h1
      | step h1 hrest => exact (ih _ h1).inv hrest
  have haux : ∀ t, Acc (fun u t => StepSFOrSubRPlus t u) t → ¬ StepSFOrSubRPlus t t := by
    intro t ht
    induction ht with
    | intro t _ ih =>
      intro hcyc
      exact ih t hcyc hcyc
  exact haux x hplus

/-- Any term `s` that reduces in `≥ 1` `StepSF` steps to `c ▲ s` is NOT strongly normalizing
under `StepSF` (cf. Jay's self-embedding expansion `Y f = f (Y f) = ...`, book pp. 44, 81). -/
theorem not_stepSFSN_of_self_embed {s c : TreeTerm} (h : StepsSFPlus s (c ▲ s)) :
    ¬ StepSFSN s := by
  intro hsn
  have hcyc : StepSFOrSubRPlus s s :=
    stepSFOrSubRPlus_trans (stepsSFPlus_to_subRPlus h) (.single (.subR c s))
  exact acc_subR_no_cycle (stepSFSN_acc_subR hsn) hcyc

/-- Root 1-step evaluator for `{stem, fork}` (`StepSF`). -/
def rootStepSF? : TreeTerm → Option TreeTerm
  | .app (.app (.app .node (.app .node x)) y) z => some ((y ▲ z) ▲ (x ▲ z))
  | .app (.app (.app .node (.app (.app .node w) x)) _) z => some (z ▲ w ▲ x)
  | _ => none

theorem rootStepSF?_sound {t u : TreeTerm} (h : rootStepSF? t = some u) : StepSF t u := by
  cases t with
  | node => cases h
  | app f z =>
    cases f with
    | node => cases h
    | app f1 y =>
      cases f1 with
      | node => cases h
      | app f11 f12 =>
        cases f11 with
        | app _ _ => cases h
        | node =>
          cases f12 with
          | node => cases h
          | app u1 u2 =>
            cases u1 with
            | node =>
              simp only [rootStepSF?, Option.some.injEq] at h
              subst h; exact .stem u2 y z
            | app u11 u12 =>
              cases u11 with
              | node =>
                simp only [rootStepSF?, Option.some.injEq] at h
                subst h; exact .fork u12 u2 y z
              | app _ _ => cases h

/-- Leftmost-outermost 1-step evaluator for `{stem, fork}` (`StepSF`). -/
def loStepSF? : TreeTerm → Option TreeTerm
  | .node => none
  | .app f a =>
    match rootStepSF? (f ▲ a) with
    | some r => some r
    | none =>
      match loStepSF? f with
      | some f' => some (f' ▲ a)
      | none =>
        match loStepSF? a with
        | some a' => some (f ▲ a')
        | none => none

theorem loStepSF?_sound {t u : TreeTerm} (h : loStepSF? t = some u) : StepSF t u := by
  induction t generalizing u with
  | node => cases h
  | app f a ihf iha =>
    simp only [loStepSF?] at h
    cases hr : rootStepSF? (f ▲ a) with
    | some r =>
      rw [hr] at h; simp only [Option.some.injEq] at h; subst h
      exact rootStepSF?_sound hr
    | none =>
      rw [hr] at h
      cases hf : loStepSF? f with
      | some f' =>
        rw [hf] at h; simp only [Option.some.injEq] at h; subst h
        exact .appL a (ihf hf)
      | none =>
        rw [hf] at h
        cases ha : loStepSF? a with
        | none => rw [ha] at h; cases h
        | some a' =>
          rw [ha] at h; simp only [Option.some.injEq] at h; subst h
          exact .appR f (iha ha)

def loStepSFN : Nat → TreeTerm → Option TreeTerm
  | 0, t => some t
  | n + 1, t =>
    match loStepSF? t with
    | none => none
    | some u => loStepSFN n u

theorem loStepSFN_sound_plus : ∀ (n : Nat) {t u : TreeTerm},
    loStepSFN (n + 1) t = some u → StepsSFPlus t u := by
  intro n
  induction n with
  | zero =>
    intro t u h
    simp only [loStepSFN] at h
    cases hs : loStepSF? t with
    | none => rw [hs] at h; cases h
    | some v =>
      rw [hs] at h; simp only [Option.some.injEq] at h; subst h
      exact .single (loStepSF?_sound hs)
  | succ n ih =>
    intro t u h
    simp only [loStepSFN] at h
    cases hs : loStepSF? t with
    | none => rw [hs] at h; cases h
    | some v =>
      rw [hs] at h
      exact .step (loStepSF?_sound hs) (ih h)

/-- 22-node `{stem, fork}` self-embedding witness `s22` (`s22 →⁵_SF c13 ▲ s22`, no minimality
claimed here; note `Δ ▲ Δ = K` appears as a subtree and only the `leaf` reduction rule is absent). -/
def sfCoreA : TreeTerm := Δ ▲ (Δ ▲ (Δ ▲ Δ)) ▲ (Δ ▲ (Δ ▲ Δ))
def sfCoreB : TreeTerm := Δ ▲ sfCoreA
def sfCoreC : TreeTerm := Δ ▲ (Δ ▲ Δ ▲ (Δ ▲ sfCoreB))
def s22 : TreeTerm := Δ ▲ sfCoreB ▲ Δ ▲ sfCoreC
def c13 : TreeTerm := Δ ▲ sfCoreC

theorem s22_size : treeSize s22 = 22 := rfl

theorem s22_five_steps_SF : loStepSFN 5 s22 = some (c13 ▲ s22) := by decide +kernel

/-- **`s22_self_embed_SF`**: `s22` reduces in 5 `{stem, fork}` steps to `c13 ▲ s22`! -/
theorem s22_self_embed_SF : StepsSFPlus s22 (c13 ▲ s22) :=
  loStepSFN_sound_plus 4 s22_five_steps_SF

/-- **`s22_not_SF_SN`**: `s22` diverges under `{stem, fork}` (zero `leaf` rules)! -/
theorem s22_not_SF_SN : ¬ StepSFSN s22 :=
  not_stepSFSN_of_self_embed s22_self_embed_SF

/-- **`stepSF_not_SN`**: `{stem, fork}` is NOT strongly normalizing — contrasting sharply
with `TreeDynamics.stepLF_SN` (`{leaf, fork}` is unconditionally SN)! -/
theorem stepSF_not_SN : ∃ t : TreeTerm, ¬ StepSFSN t :=
  ⟨s22, s22_not_SF_SN⟩

/-- **Combined Headline Summary (`treeAtlas_summary`)**:
1. Exact 11-node minimal divergence threshold for both `TreeSN` and `TreeWN`,
2. Exact size-11 `TreeSN` dichotomy (all but 4 named trees SN; evaluated: 16,792 vs. 4 of 16,796),
3. `WN ↔ SN` through size 11 vs. 14-node `WN ∧ ¬SN` witness (`K D omega11_a`, instantiating Jay p. 68),
4. Minimal non-atomic generator size 3 (`Δ ▲ Δ ▲ Δ`),
5. `{stem, fork}` divergence without the `leaf` rule (`s22`). -/
theorem treeAtlas_summary :
    ((∀ t, treeSize t ≤ 10 → TreeSN t) ∧ (∃ t, treeSize t = 11 ∧ ¬ TreeWN t)) ∧
    (∀ t, treeSize t = 11 → (TreeSN t ↔ t ≠ omega11_a ∧ t ≠ omega11_b ∧ t ≠ omega11_c ∧ t ≠ omega11_d)) ∧
    (∀ t, treeSize t ≤ 11 → (TreeWN t ↔ TreeSN t)) ∧
    (∃ t, treeSize t = 14 ∧ TreeWN t ∧ ¬ TreeSN t) ∧
    ((∀ X, X ≠ Δ → treeSize X ≤ 2 → ¬ IsTreeBasis X) ∧ (∃ X, X ≠ Δ ∧ treeSize X = 3 ∧ IsTreeBasis X)) ∧
    (∃ t : TreeTerm, ¬ StepSFSN t) :=
  ⟨tree_divergence_threshold_11_SN, fun _ h => tree_sz11_exact_SN_dichotomy h,
   fun _ h => tree_le_11_wn_iff_sn h, wn_not_sn_sz14, min_nonatom_gen_size_3, stepSF_not_SN⟩

end StepSFDivergence

end TreeAtlas
