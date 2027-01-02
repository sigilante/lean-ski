import Ski.SFTreeThresholds

/-!
# Size-7 `{S, F}` Atlas, `F`-Essential Divergence, & Exponential Size Growth in Tree Calculus (`Δ`)

Building on Barry Jay's `{S, F}` Calculus and Tree Calculus (`Ski/SFReify.lean`,
`Ski/SFConfluence.lean`, `Ski/SFBasis.lean`, `Ski/TreeCalc.lean`, `Ski/TreeAtlas.lean`,
`Ski/TreeAtlas2.lean`, and `Ski/SFTreeThresholds.lean`; see Barry Jay's Coq formalizations at
`https://github.com/barry-jay-personal/tree-calculus` for B. Jay, *Reflective Programs in Tree
Calculus* (2020–2021), as well as `https://github.com/Barry-Jay/Tree-calculus` (2019) and
`https://github.com/Barry-Jay/SF` (2015)), this module formalizes the exhaustive size-7 `{S, F}`
normalization dichotomy, `F`-essential divergence, and exponential size growth in Tree Calculus,
all strictly constructive (`{propext, Quot.sound}` only, zero `Classical.choice`, zero
`native_decide`). In Parts 1–2, `sfSize` counts **atoms** (`S` and `F`); in Part 3, `treeSize`
counts **nodes** of a `TreeTerm`.

## Part 1 — Head-Reduction Strong Normalization for `{S, F}` & Complete Size-7 Atlas
- **Head-context perpetuality (`sfSN_headCtx_S`, `sfSN_headCtx_F_atom`, `sfSN_headCtx_F_comp`)**:
  instances of the standard orthogonal-rewriting perpetuality principle proved directly for
  `{S, F}` head contexts `C : SFHeadCtx` (`hole`, `appL C a`, or
  `fArg0 C y z := .F ⋆ C[·] ⋆ y ⋆ z`): contracting the head redex preserves `SFSN` backwards
  once any erased argument is `SFSN`, giving the sound head-reduction evaluator **`snPerpSFCalc`**.
- **`sf7_b := .S ⋆ (.S ⋆ .S) ⋆ .S ⋆ .S ⋆ .S ⋆ .S`** (7 atoms) and `SFTreeThresholds.sf7` are
  the **classical smallest pure-`S` non-normalizing terms** (Waldmann / our `S`-series), with
  `sf7_b → sf7` in 1 `SFStep.S` step (`sf7_b_not_SFWN`, `sf7_b_not_SFSN`, `sfConv_sf7b_sf7`).
- **New exhaustive size-7 `{S, F}` results**:
  - **`sf_sz7_exact_SN_dichotomy`** & **`sf_sz7_exact_WN_dichotomy`**: across all closed
    `SFTerm`s of `sfSize t = 7` (evaluated count: 16,896 terms), all except `sf7` and `sf7_b`
    (evaluated count: 16,894) are Strongly Normalizing (`SFSN`, hence `SFWN`), while exactly
    `sf7` and `sf7_b` (1 `SFConv` class) fail to normalize.
  - **Pure-`S` Rigidity (`sf_le_7_div_pureS`)**: every diverging closed `{S, F}` term of
    `sfSize ≤ 7` is purely `S` (`PureS_SF t` — no `F`-using term of `sfSize ≤ 7` diverges).
  - **`WN ↔ SN` Through Size 7 (`sf_le_7_wn_iff_sn`)**: across all closed `{S, F}` terms of
    `sfSize ≤ 7` (evaluated count: 20,134 terms), `SFWN t ↔ SFSN t`, contrasted with
    **`sf_wn_not_sn_sz10`** (`F ⋆ F ⋆ S ⋆ sf7`, 10 atoms: `SFWN ∧ ¬ SFSN` via `F_atom` erasure).

## Part 2 — `F`-Essential Divergence in `{S, F}` (`omegaSF22`)
- **`omegaSF22 := M_sf ⋆ M_sf`** (22 atoms, where `I_sf = .S ⋆ (.F ⋆ .F) ⋆ (.F ⋆ .F)` [5 atoms]
  and `M_sf = .S ⋆ I_sf ⋆ I_sf` [11 atoms]) is the **standard `ω ω = (S I I)(S I I)`** loop
  instantiated in `{S, F}`:
  - **`omegaSF22_pure_cycle`**: `SFStepsPlus omegaSF22 omegaSF22` (5 explicit `SFStep` steps),
  - **`omegaSF22_not_SFSN`** & **`omegaSF22_not_SFWN`** (`sfdevN 3 omegaSF22 = omegaSF22`),
  - **New result (`omegaSF22_SOnly_SN` & `sf_f_essential_divergence`)**: `omegaSF22` is strongly
    normalizing under `S`-only reduction (`StepSOnly`), proving `∃ t, ¬ SFWN t ∧ SOnlySN t`.

## Part 3 — Unbounded Self-Doubling Reducts in Tree Calculus (`Δ`)
- Using `TreeCalc.Theta_t` (Turing's shape), `TreeCalc.B_t`, `TreeCalc.C_t`, and Barry Jay's
  `TreeAtlas2.M_cycle` (`ω`, book p. 86):
  `D_exp := Theta_t ▲ (C_t ▲ B_t ▲ M_cycle)` satisfies `D_exp ▲ x →* D_exp ▲ (x ▲ x)` for every
  `x : TreeTerm` (**`D_exp_step`**), hence **`D_exp_iter`** (`D_exp ▲ Δ →* D_exp ▲ doubleN k Δ`)
  and **`tree_exponential_size_growth`**: `∃ t, ∀ k, ∃ u, TreeSteps t u ∧ treeSize u ≥ 2 ^ k`
  (unbounded reduct node-size; no step-count bound is stated).
-/

set_option autoImplicit false

namespace SFAtlas7

open SFReify SFConfluence SFBasis TreeCalc TreeIntensional TreeDynamics TreeAtlas TreeAtlas2 SFTreeThresholds

/-! ## Part 1: Head-Reduction Strong Normalization for `{S, F}` & Complete Size-7 Atlas -/

section SFPerpetualSN

/-- Multi-step `SFStep` with at least one step. -/
inductive SFStepsPlus : SFTerm → SFTerm → Prop
  | single {t u : SFTerm} : SFStep t u → SFStepsPlus t u
  | step {t u v : SFTerm} : SFStep t u → SFStepsPlus u v → SFStepsPlus t v

theorem sfSN_to_accPlus {t : SFTerm} (h : SFSN t) : Acc (fun u t => SFStepsPlus t u) t := by
  induction h with
  | intro t _ ih =>
    refine Acc.intro t fun u hu => ?_
    cases hu with
    | single h1 => exact ih u h1
    | step h1 hrest => exact (ih _ h1).inv hrest

theorem sfSN_atom {a : SFTerm} (ha : SFAtom a) : SFSN a := by
  cases ha <;> exact Acc.intro _ fun _ hu => by cases hu

theorem sfSN_app1 {a x : SFTerm} (ha : SFAtom a) (hx : SFSN x) : SFSN (a ⋆ x) := by
  cases ha with
  | S =>
    induction hx with
    | intro x _ ih =>
      refine Acc.intro (.S ⋆ x) fun u hu => ?_
      cases hu with
      | appL _ h1 => cases h1
      | appR _ h1 => exact ih _ h1
  | F =>
    induction hx with
    | intro x _ ih =>
      refine Acc.intro (.F ⋆ x) fun u hu => ?_
      cases hu with
      | appL _ h1 => cases h1
      | appR _ h1 => exact ih _ h1

theorem sfSN_app2 {a x y : SFTerm} (ha : SFAtom a) (hx : SFSN x) (hy : SFSN y) :
    SFSN (a ⋆ x ⋆ y) := by
  cases ha with
  | S =>
    induction hx generalizing y with
    | intro x _ ihx =>
      induction hy with
      | intro y haccY ihy =>
        refine Acc.intro (.S ⋆ x ⋆ y) fun u hu => ?_
        cases hu with
        | appL _ h1 =>
          cases h1 with
          | appL _ h2 => cases h2
          | appR _ h2 => exact ihx _ h2 (Acc.intro y haccY)
        | appR _ h1 => exact ihy _ h1
  | F =>
    induction hx generalizing y with
    | intro x _ ihx =>
      induction hy with
      | intro y haccY ihy =>
        refine Acc.intro (.F ⋆ x ⋆ y) fun u hu => ?_
        cases hu with
        | appL _ h1 =>
          cases h1 with
          | appL _ h2 => cases h2
          | appR _ h2 => exact ihx _ h2 (Acc.intro y haccY)
        | appR _ h1 => exact ihy _ h1

theorem sfSN_appR {f a : SFTerm} (h : SFSN (f ⋆ a)) : SFSN a := by
  generalize heq : f ⋆ a = t at h
  induction h generalizing f a with
  | intro t _ ih =>
    subst heq
    exact Acc.intro a fun a' ha' => ih (f ⋆ a') (.appR f ha') rfl

/-- Leftmost spine length of an `SFTerm`. -/
def sfSpineLen : SFTerm → Nat
  | .S => 0
  | .F => 0
  | .app f _ => sfSpineLen f + 1

/-- Head-reduction contexts `C` in `{S, F}`:
- `hole`: `[]`
- `appL C a`: `C[·] ⋆ a`
- `fArg0 C y z`: `.F ⋆ C[·] ⋆ y ⋆ z` (head redex inside the scrutinized first argument of `F`). -/
inductive SFHeadCtx : Type
  | hole : SFHeadCtx
  | appL (C : SFHeadCtx) (a : SFTerm) : SFHeadCtx
  | fArg0 (C : SFHeadCtx) (y z : SFTerm) : SFHeadCtx

def SFHeadCtx.plug : SFHeadCtx → SFTerm → SFTerm
  | .hole, r => r
  | .appL C a, r => C.plug r ⋆ a
  | .fArg0 C y z, r => .F ⋆ C.plug r ⋆ y ⋆ z

def SFHeadCtx.comp : SFHeadCtx → SFHeadCtx → SFHeadCtx
  | .hole, D => D
  | .appL C a, D => .appL (C.comp D) a
  | .fArg0 C y z, D => .fArg0 (C.comp D) y z

theorem SFHeadCtx.comp_plug (C D : SFHeadCtx) (r : SFTerm) :
    (C.comp D).plug r = C.plug (D.plug r) := by
  induction C with
  | hole => rfl
  | appL C a ih => simp [SFHeadCtx.comp, SFHeadCtx.plug, ih]
  | fArg0 C y z ih => simp [SFHeadCtx.comp, SFHeadCtx.plug, ih]

inductive SFHeadCtxStep : SFHeadCtx → SFHeadCtx → Prop
  | appL_ctx {C C' : SFHeadCtx} (a : SFTerm) : SFHeadCtxStep C C' → SFHeadCtxStep (.appL C a) (.appL C' a)
  | appL_arg (C : SFHeadCtx) {a a' : SFTerm} : SFStep a a' → SFHeadCtxStep (.appL C a) (.appL C a')
  | fArg0_ctx {C C' : SFHeadCtx} (y z : SFTerm) : SFHeadCtxStep C C' → SFHeadCtxStep (.fArg0 C y z) (.fArg0 C' y z)
  | fArg0_y (C : SFHeadCtx) {y y' : SFTerm} (z : SFTerm) : SFStep y y' → SFHeadCtxStep (.fArg0 C y z) (.fArg0 C y' z)
  | fArg0_z (C : SFHeadCtx) (y : SFTerm) {z z' : SFTerm} : SFStep z z' → SFHeadCtxStep (.fArg0 C y z) (.fArg0 C y z')

theorem sfHeadCtx_step_lift {C C' : SFHeadCtx} (h : SFHeadCtxStep C C') (t : SFTerm) :
    SFStep (C.plug t) (C'.plug t) := by
  induction h with
  | appL_ctx a _ ih => exact .appL a ih
  | appL_arg C ha => exact .appR (C.plug t) ha
  | fArg0_ctx y z _ ih => exact .appL z (.appL y (.appR .F ih))
  | fArg0_y C z hy => exact .appL z (.appR (.F ⋆ C.plug t) hy)
  | fArg0_z C y hz => exact .appR (.F ⋆ C.plug t ⋆ y) hz

theorem sfHeadCtx_plug_step {C : SFHeadCtx} {r r' : SFTerm} (h : SFStep r r') :
    SFStep (C.plug r) (C.plug r') := by
  induction C with
  | hole => exact h
  | appL C a ih => exact .appL a ih
  | fArg0 C y z ih => exact .appL z (.appL y (.appR .F ih))

theorem sfHeadCtx_plug_spineLen_ge3 (C : SFHeadCtx) {r : SFTerm} (hr : sfSpineLen r ≥ 3) :
    sfSpineLen (C.plug r) ≥ 3 := by
  induction C with
  | hole => exact hr
  | appL C a ih => simp [SFHeadCtx.plug, sfSpineLen]; omega
  | fArg0 C y z _ => simp [SFHeadCtx.plug, sfSpineLen]

theorem sfCompound_spineLen_le_two {u v : SFTerm} (hc : SFCompound u v) :
    sfSpineLen (u ⋆ v) ≤ 2 := by
  cases hc <;> simp [sfSpineLen]

theorem sfAtom_spineLen_zero {a : SFTerm} (ha : SFAtom a) : sfSpineLen a = 0 := by
  cases ha <;> rfl

theorem sfHeadCtx_plug_step_inv (C : SFHeadCtx) {r u : SFTerm} (hr : sfSpineLen r ≥ 3)
    (hs : SFStep (C.plug r) u) :
    (∃ r', SFStep r r' ∧ u = C.plug r') ∨ (∃ C', SFHeadCtxStep C C' ∧ u = C'.plug r) := by
  induction C generalizing u with
  | hole => exact Or.inl ⟨u, hs, rfl⟩
  | appL C a ih =>
    have hsp : sfSpineLen (C.plug r) ≥ 3 := sfHeadCtx_plug_spineLen_ge3 C hr
    simp only [SFHeadCtx.plug] at hs
    generalize heq : C.plug r ⋆ a = t at hs
    cases hs with
    | S _ _ _ =>
      injection heq with h1 _; rw [h1] at hsp; simp [sfSpineLen] at hsp
    | F_atom _ _ _ =>
      injection heq with h1 _; rw [h1] at hsp; simp [sfSpineLen] at hsp
    | F_comp _ _ _ =>
      injection heq with h1 _; rw [h1] at hsp; simp [sfSpineLen] at hsp
    | appL _ h1 =>
      injection heq with h1' h2'; subst h2'; rw [← h1'] at h1
      rcases ih h1 with ⟨r', hr', hu⟩ | ⟨C', hC', hu⟩
      · exact Or.inl ⟨r', hr', by rw [hu]; rfl⟩
      · exact Or.inr ⟨.appL C' a, .appL_ctx a hC', by rw [hu]; rfl⟩
    | appR _ h1 =>
      injection heq with h1' h2'; rw [← h2'] at h1; rw [← h1']
      exact Or.inr ⟨.appL C _, .appL_arg C h1, rfl⟩
  | fArg0 C y z ih =>
    have hsp : sfSpineLen (C.plug r) ≥ 3 := sfHeadCtx_plug_spineLen_ge3 C hr
    simp only [SFHeadCtx.plug] at hs
    generalize heq : .F ⋆ C.plug r ⋆ y ⋆ z = t at hs
    cases hs with
    | S _ _ _ =>
      injection heq with h1 _; injection h1 with h2 _; injection h2 with h3 _; cases h3
    | F_atom _ _ ha =>
      injection heq with h1 _; injection h1 with h2 _; injection h2 with _ h3
      rw [h3, sfAtom_spineLen_zero ha] at hsp
      exact False.elim (by omega)
    | F_comp _ _ hc =>
      injection heq with h1 _; injection h1 with h2 _; injection h2 with _ h3
      have hle := sfCompound_spineLen_le_two hc
      rw [h3] at hsp
      exact False.elim (by omega)
    | appR _ hz =>
      injection heq with h1 h2; rw [← h2] at hz; rw [← h1]
      exact Or.inr ⟨.fArg0 C y _, .fArg0_z C y hz, rfl⟩
    | appL _ h1 =>
      injection heq with h1' h2'; subst h2'; rw [← h1'] at h1
      cases h1 with
      | appR _ hy => exact Or.inr ⟨.fArg0 C _ z, .fArg0_y C z hy, rfl⟩
      | appL _ h2 =>
        cases h2 with
        | appL _ h3 => cases h3
        | appR _ h3 =>
          rcases ih h3 with ⟨r', hr', hu⟩ | ⟨C', hC', hu⟩
          · exact Or.inl ⟨r', hr', by rw [hu]; rfl⟩
          · exact Or.inr ⟨.fArg0 C' y z, .fArg0_ctx y z hC', by rw [hu]; rfl⟩

/-- **Perpetual SN — `S` rule (`sfSN_headCtx_S`)**:
since `S` is non-erasing, `SFSN C[(x ⋆ z) ⋆ (y ⋆ z)]` alone implies `SFSN C[S ⋆ x ⋆ y ⋆ z]`! -/
theorem sfSN_headCtx_S {C : SFHeadCtx} {x y z : SFTerm}
    (hres : SFSN (C.plug ((x ⋆ z) ⋆ (y ⋆ z)))) :
    SFSN (C.plug (.S ⋆ x ⋆ y ⋆ z)) := by
  have hplus := sfSN_to_accPlus hres
  generalize heq : C.plug ((x ⋆ z) ⋆ (y ⋆ z)) = res at hplus
  induction hplus generalizing C x y z with
  | intro res _ ihRes =>
    subst heq
    refine Acc.intro (C.plug (.S ⋆ x ⋆ y ⋆ z)) fun u hu => ?_
    have hsp : sfSpineLen (.S ⋆ x ⋆ y ⋆ z) ≥ 3 := by simp [sfSpineLen]
    rcases sfHeadCtx_plug_step_inv C hsp hu with ⟨r', hr', rfl⟩ | ⟨C', hC', rfl⟩
    · cases hr' with
      | S _ _ _ => exact hres
      | @appR _ _ z' hz' =>
        have hs1 : SFStep (C.plug ((x ⋆ z) ⋆ (y ⋆ z))) (C.plug ((x ⋆ z') ⋆ (y ⋆ z))) :=
          sfHeadCtx_plug_step (.appL (y ⋆ z) (.appR x hz'))
        have hs2 : SFStep (C.plug ((x ⋆ z') ⋆ (y ⋆ z))) (C.plug ((x ⋆ z') ⋆ (y ⋆ z'))) :=
          sfHeadCtx_plug_step (.appR (x ⋆ z') (.appR y hz'))
        exact ihRes _ (.step hs1 (.single hs2)) ((hres.inv hs1).inv hs2) rfl
      | appL _ h1 =>
        cases h1 with
        | appR _ hy' =>
          have hs := sfHeadCtx_plug_step (C := C) (.appR (x ⋆ z) (.appL z hy'))
          exact ihRes _ (.single hs) (hres.inv hs) rfl
        | appL _ h2 =>
          cases h2 with
          | appL _ h3 => cases h3
          | appR _ hx' =>
            have hs := sfHeadCtx_plug_step (C := C) (.appL (y ⋆ z) (.appL z hx'))
            exact ihRes _ (.single hs) (hres.inv hs) rfl
    · have hs := sfHeadCtx_step_lift hC' ((x ⋆ z) ⋆ (y ⋆ z))
      exact ihRes _ (.single hs) (hres.inv hs) rfl

/-- **Perpetual SN — `F_atom` rule (`sfSN_headCtx_F_atom`)**:
for any atom `a ∈ {S, F}`, if `C[y]` and the erased argument `z` are both `SFSN`, then
`C[F ⋆ a ⋆ y ⋆ z]` is `SFSN`! -/
theorem sfSN_headCtx_F_atom {C : SFHeadCtx} {a y z : SFTerm} (ha : SFAtom a)
    (hres : SFSN (C.plug y)) (hz : SFSN z) :
    SFSN (C.plug (.F ⋆ a ⋆ y ⋆ z)) := by
  generalize heq : C.plug y = res at hres
  induction hres generalizing C y z with
  | intro res haccRes ihRes =>
    subst heq
    induction hz with
    | intro z haccZ ihZ =>
      refine Acc.intro (C.plug (.F ⋆ a ⋆ y ⋆ z)) fun u hu => ?_
      have hsp : sfSpineLen (.F ⋆ a ⋆ y ⋆ z) ≥ 3 := by simp [sfSpineLen]
      rcases sfHeadCtx_plug_step_inv C hsp hu with ⟨r', hr', rfl⟩ | ⟨C', hC', rfl⟩
      · cases hr' with
        | F_atom _ _ _ => exact Acc.intro (C.plug y) haccRes
        | F_comp _ _ hc => cases ha <;> cases hc
        | appR _ hz' => exact ihZ _ hz'
        | appL _ h1 =>
          cases h1 with
          | appR _ hy' =>
            exact ihRes (C.plug _) (sfHeadCtx_plug_step hy') (Acc.intro z haccZ) rfl
          | appL _ h2 =>
            cases h2 with
            | appL _ h3 => cases h3
            | appR _ ha' => cases ha <;> cases ha'
      · exact ihRes (C'.plug y) (sfHeadCtx_step_lift hC' y) (Acc.intro z haccZ) rfl

/-- **Perpetual SN — `F_comp` rule (`sfSN_headCtx_F_comp`)**:
for any factorable compound `u ⋆ v`, if `C[z ⋆ u ⋆ v]` and the erased argument `y` are both `SFSN`,
then `C[F ⋆ (u ⋆ v) ⋆ y ⋆ z]` is `SFSN`! -/
theorem sfSN_headCtx_F_comp {C : SFHeadCtx} {u v y z : SFTerm} (hc : SFCompound u v)
    (hres : SFSN (C.plug (z ⋆ u ⋆ v))) (hy : SFSN y) :
    SFSN (C.plug (.F ⋆ (u ⋆ v) ⋆ y ⋆ z)) := by
  generalize heq : C.plug (z ⋆ u ⋆ v) = res at hres
  induction hres generalizing C u v y z with
  | intro res haccRes ihRes =>
    subst heq
    induction hy with
    | intro y haccY ihY =>
      refine Acc.intro (C.plug (.F ⋆ (u ⋆ v) ⋆ y ⋆ z)) fun w hw => ?_
      have hsp : sfSpineLen (.F ⋆ (u ⋆ v) ⋆ y ⋆ z) ≥ 3 := by simp [sfSpineLen]
      rcases sfHeadCtx_plug_step_inv C hsp hw with ⟨r', hr', rfl⟩ | ⟨C', hC', rfl⟩
      · cases hr' with
        | F_atom _ _ ha => cases ha
        | F_comp _ _ _ => exact Acc.intro (C.plug (z ⋆ u ⋆ v)) haccRes
        | appR _ hz' =>
          exact ihRes _ (sfHeadCtx_plug_step (.appL v (.appL u hz'))) hc (Acc.intro y haccY) rfl
        | appL _ h1 =>
          cases h1 with
          | appR _ hy' => exact ihY _ hy'
          | appL _ h2 =>
            cases h2 with
            | appL _ h3 => cases h3
            | appR _ huv' =>
              cases hc with
              | S1 x =>
                cases huv' with
                | appL _ h4 => cases h4
                | appR _ hx' =>
                  exact ihRes _ (sfHeadCtx_plug_step (.appR (z ⋆ .S) hx')) (.S1 _) (Acc.intro y haccY) rfl
              | F1 x =>
                cases huv' with
                | appL _ h4 => cases h4
                | appR _ hx' =>
                  exact ihRes _ (sfHeadCtx_plug_step (.appR (z ⋆ .F) hx')) (.F1 _) (Acc.intro y haccY) rfl
              | S2 x1 =>
                cases huv' with
                | appR _ hx2' =>
                  exact ihRes _ (sfHeadCtx_plug_step (.appR (z ⋆ (.S ⋆ x1)) hx2')) (.S2 x1 _) (Acc.intro y haccY) rfl
                | appL _ h4 =>
                  cases h4 with
                  | appL _ h5 => cases h5
                  | appR _ hx1' =>
                    exact ihRes _ (sfHeadCtx_plug_step (.appL v (.appR z (.appR .S hx1')))) (.S2 _ v) (Acc.intro y haccY) rfl
              | F2 x1 =>
                cases huv' with
                | appR _ hx2' =>
                  exact ihRes _ (sfHeadCtx_plug_step (.appR (z ⋆ (.F ⋆ x1)) hx2')) (.F2 x1 _) (Acc.intro y haccY) rfl
                | appL _ h4 =>
                  cases h4 with
                  | appL _ h5 => cases h5
                  | appR _ hx1' =>
                    exact ihRes _ (sfHeadCtx_plug_step (.appL v (.appR z (.appR .F hx1')))) (.F2 _ v) (Acc.intro y haccY) rfl
      · exact ihRes _ (sfHeadCtx_step_lift hC' (z ⋆ u ⋆ v)) hc (Acc.intro y haccY) rfl

/-- Return `(contracted, optional erased argument)` for the leftmost head redex in `{S, F}`. -/
def headPerpStepSFCalc? : SFTerm → Option (SFTerm × Option SFTerm)
  | .S => none
  | .F => none
  | .app .S _ => none
  | .app .F _ => none
  | .app (.app .S _) _ => none
  | .app (.app .F _) _ => none
  | .app (.app (.app .S x) y) z => some ((x ⋆ z) ⋆ (y ⋆ z), none)
  | .app (.app (.app .F .S) y) z => some (y, some z)
  | .app (.app (.app .F .F) y) z => some (y, some z)
  | .app (.app (.app .F (.app u v)) y) z =>
    if isSFCompoundB (u ⋆ v) then some (z ⋆ u ⋆ v, some y)
    else
      match headPerpStepSFCalc? (u ⋆ v) with
      | some (uv', er) => some (.F ⋆ uv' ⋆ y ⋆ z, er)
      | none => none
  | .app f a =>
    match headPerpStepSFCalc? f with
    | some (f', er) => some (f' ⋆ a, er)
    | none => none

theorem headPerpStepSFCalc?_sound_sz :
    ∀ (n : Nat) (C : SFHeadCtx) (t t' : SFTerm) (er : Option SFTerm),
      sfSize t = n → headPerpStepSFCalc? t = some (t', er) →
      SFSN (C.plug t') → (∀ e, er = some e → SFSN e) → SFSN (C.plug t) := by
  intro n
  refine Nat.strongRecOn n fun n ih => ?_
  intro C t t' er hn h ht' her
  cases t with
  | S => cases h
  | F => cases h
  | app f a =>
    cases f with
    | S => cases h
    | F => cases h
    | app f1 f2 =>
      cases f1 with
      | S => cases h
      | F => cases h
      | app f11 f12 =>
        cases f11 with
        | S =>
          simp only [headPerpStepSFCalc?, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact sfSN_headCtx_S ht'
        | F =>
          cases f12 with
          | S =>
            simp only [headPerpStepSFCalc?, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact sfSN_headCtx_F_atom .S ht' (her a rfl)
          | F =>
            simp only [headPerpStepSFCalc?, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact sfSN_headCtx_F_atom .F ht' (her a rfl)
          | app u v =>
            simp only [headPerpStepSFCalc?] at h
            cases hc : isSFCompoundB (u ⋆ v) with
            | true =>
              rw [hc] at h
              simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact sfSN_headCtx_F_comp (isSFCompoundB_sound hc) ht' (her f2 rfl)
            | false =>
              rw [hc] at h
              simp only [Bool.false_eq_true, ite_false] at h
              cases hsub : headPerpStepSFCalc? (u ⋆ v) with
              | none => rw [hsub] at h; cases h
              | some p =>
                rw [hsub] at h; rcases p with ⟨uv', er'⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have hlt : sfSize (u ⋆ v) < n := by
                  have := SFBasis.sfSize_pos f2; have := SFBasis.sfSize_pos a
                  simp only [sfSize] at hn ⊢; omega
                have ht'' : SFSN ((SFHeadCtx.comp C (.fArg0 .hole f2 a)).plug uv') := by
                  rw [SFHeadCtx.comp_plug]; exact ht'
                have hres := ih _ hlt (SFHeadCtx.comp C (.fArg0 .hole f2 a)) _ uv' er' rfl hsub ht'' her
                rw [SFHeadCtx.comp_plug] at hres
                exact hres
        | app f111 f112 =>
          simp only [headPerpStepSFCalc?] at h
          cases hsub : headPerpStepSFCalc? ((f111 ⋆ f112) ⋆ f12 ⋆ f2) with
          | none => rw [hsub] at h; cases h
          | some p =>
            rw [hsub] at h; rcases p with ⟨f', er'⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hlt : sfSize ((f111 ⋆ f112) ⋆ f12 ⋆ f2) < n := by
              have := SFBasis.sfSize_pos a
              simp only [sfSize] at hn ⊢; omega
            have ht'' : SFSN ((SFHeadCtx.comp C (.appL .hole a)).plug f') := by
              rw [SFHeadCtx.comp_plug]; exact ht'
            have hres := ih _ hlt (SFHeadCtx.comp C (.appL .hole a)) _ f' er' rfl hsub ht'' her
            rw [SFHeadCtx.comp_plug] at hres
            exact hres

/-- Head-reduction Strong Normalization evaluator for `{S, F}`. -/
def snPerpSFCalc : Nat → SFTerm → Bool
  | 0, _ => false
  | _, .S => true
  | _, .F => true
  | k + 1, .app .S x => snPerpSFCalc k x
  | k + 1, .app .F x => snPerpSFCalc k x
  | k + 1, .app (.app .S x) y => snPerpSFCalc k x && snPerpSFCalc k y
  | k + 1, .app (.app .F x) y => snPerpSFCalc k x && snPerpSFCalc k y
  | k + 1, t =>
    match headPerpStepSFCalc? t with
    | none => false
    | some (t', none) => snPerpSFCalc k t'
    | some (t', some e) => snPerpSFCalc k e && snPerpSFCalc k t'

theorem snPerpSFCalc_sound : ∀ (k : Nat) (t : SFTerm), snPerpSFCalc k t = true → SFSN t := by
  intro k
  induction k with
  | zero => intro t h; cases h
  | succ k ih =>
    intro t h
    cases t with
    | S => exact sfSN_atom .S
    | F => exact sfSN_atom .F
    | app f a =>
      cases f with
      | S => simp only [snPerpSFCalc] at h; exact sfSN_app1 .S (ih a h)
      | F => simp only [snPerpSFCalc] at h; exact sfSN_app1 .F (ih a h)
      | app f1 f2 =>
        cases f1 with
        | S => simp only [snPerpSFCalc, Bool.and_eq_true] at h; exact sfSN_app2 .S (ih f2 h.1) (ih a h.2)
        | F => simp only [snPerpSFCalc, Bool.and_eq_true] at h; exact sfSN_app2 .F (ih f2 h.1) (ih a h.2)
        | app f11 f12 =>
          simp only [snPerpSFCalc] at h
          cases hs : headPerpStepSFCalc? (((f11 ⋆ f12) ⋆ f2) ⋆ a) with
          | none => rw [hs] at h; cases h
          | some p =>
            rw [hs] at h; rcases p with ⟨t', er⟩
            cases er with
            | none =>
              exact headPerpStepSFCalc?_sound_sz _ .hole _ t' none rfl hs (ih t' h) (fun _ hc => by cases hc)
            | some e =>
              rw [Bool.and_eq_true] at h
              refine headPerpStepSFCalc?_sound_sz _ .hole _ t' (some e) rfl hs (ih t' h.2) ?_
              intro e' he'; simp only [Option.some.injEq] at he'; subst he'; exact ih e h.1

/-! ### Complete Size-7 `{S, F}` Exact Dichotomy -/

/-- Second classical 7-atom pure-`S` diverging term: `sf7_b := S ⋆ (S ⋆ S) ⋆ S ⋆ S ⋆ S ⋆ S`,
which reduces in 1 `SFStep.S` step to `sf7` (Waldmann / our `S`-series). -/
def sf7_b : SFTerm := .S ⋆ (.S ⋆ .S) ⋆ .S ⋆ .S ⋆ .S ⋆ .S

theorem sf7_b_size : sfSize sf7_b = 7 := rfl

theorem sf7_b_step_sf7 : SFStep sf7_b sf7 :=
  .appL .S (.appL .S (.S (.S ⋆ .S) .S .S))

theorem sfConv_sf7b_sf7 : SFConv sf7_b sf7 :=
  sfconv_of_sfsteps (.single sf7_b_step_sf7)

theorem sf7_b_not_SFWN : ¬ SFWN sf7_b := by
  rintro ⟨M, hM, hMn⟩
  have hconv : SFConv sf7 M := .trans (.symm sfConv_sf7b_sf7) (sfconv_of_sfsteps hM)
  exact sf7_not_SFWN ⟨M, sfconv_to_normal hMn hconv, hMn⟩

theorem sf7_b_not_SFSN : ¬ SFSN sf7_b :=
  fun h => sf7_b_not_SFWN (sfSN_imp_SFWN h)

def snPerpSFCalcOrTwo (fuel : Nat) (t : SFTerm) : Bool :=
  (t == sf7) || (t == sf7_b) || snPerpSFCalc fuel t

theorem sf_sz7_1_6_SN : allPairsSF (snPerpSFCalc 35) (enumSF 1) (enumSF 6) = true := by decide +kernel
theorem sf_sz7_2_5_SN : allPairsSF (snPerpSFCalc 35) (enumSF 2) (enumSF 5) = true := by decide +kernel
theorem sf_sz7_3_4_SN : allPairsSF (snPerpSFCalc 35) (enumSF 3) (enumSF 4) = true := by decide +kernel
theorem sf_sz7_4_3_SN : allPairsSF (snPerpSFCalc 35) (enumSF 4) (enumSF 3) = true := by decide +kernel
theorem sf_sz7_5_2_SN : allPairsSF (snPerpSFCalc 35) (enumSF 5) (enumSF 2) = true := by decide +kernel
theorem sf_sz7_6_1_SN : allPairsSF (snPerpSFCalcOrTwo 35) (enumSF 6) (enumSF 1) = true := by decide +kernel

theorem snPerpSFCalcOrTwo_sound {fuel : Nat} {t : SFTerm} (h : snPerpSFCalcOrTwo fuel t = true)
    (hne : t ≠ sf7 ∧ t ≠ sf7_b) : SFSN t := by
  unfold snPerpSFCalcOrTwo at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h1 | h2) | hsn
  · exact False.elim (hne.1 h1)
  · exact False.elim (hne.2 h2)
  · exact snPerpSFCalc_sound fuel t hsn

theorem sf_sz7_other_SN {t : SFTerm} (hsz : sfSize t = 7) (hne : t ≠ sf7 ∧ t ≠ sf7_b) : SFSN t := by
  cases t with
  | S => simp [sfSize] at hsz
  | F => simp [sfSize] at hsz
  | app f a =>
    have hf1 := SFBasis.sfSize_pos f
    have ha1 := SFBasis.sfSize_pos a
    simp only [sfSize] at hsz
    have hcases : sfSize f = 1 ∨ sfSize f = 2 ∨ sfSize f = 3 ∨ sfSize f = 4 ∨
        sfSize f = 5 ∨ sfSize f = 6 := by omega
    rcases hcases with hf | hf | hf | hf | hf | hf
    · exact snPerpSFCalc_sound 35 _ (allPairsSF_sound sf_sz7_1_6_SN (mem_enumSF 1 f hf) (mem_enumSF 6 a (by omega)))
    · exact snPerpSFCalc_sound 35 _ (allPairsSF_sound sf_sz7_2_5_SN (mem_enumSF 2 f hf) (mem_enumSF 5 a (by omega)))
    · exact snPerpSFCalc_sound 35 _ (allPairsSF_sound sf_sz7_3_4_SN (mem_enumSF 3 f hf) (mem_enumSF 4 a (by omega)))
    · exact snPerpSFCalc_sound 35 _ (allPairsSF_sound sf_sz7_4_3_SN (mem_enumSF 4 f hf) (mem_enumSF 3 a (by omega)))
    · exact snPerpSFCalc_sound 35 _ (allPairsSF_sound sf_sz7_5_2_SN (mem_enumSF 5 f hf) (mem_enumSF 2 a (by omega)))
    · exact snPerpSFCalcOrTwo_sound (allPairsSF_sound sf_sz7_6_1_SN (mem_enumSF 6 f hf) (mem_enumSF 1 a (by omega))) hne

/-- **Complete Size-7 `{S, F}` Strong Normalization Dichotomy**:
across all closed `{S, F}` terms of `sfSize t = 7` (evaluated count: 16,896), all except the two
classical pure-`S` terms `sf7` and `sf7_b` (evaluated count: 16,894) are Strongly Normalizing,
while `sf7` and `sf7_b` (1 `SFConv` class) diverge. -/
theorem sf_sz7_exact_SN_dichotomy {t : SFTerm} (hsz : sfSize t = 7) :
    SFSN t ↔ (t ≠ sf7 ∧ t ≠ sf7_b) := by
  constructor
  · intro hsn
    refine ⟨?_, ?_⟩
    · rintro rfl; exact sf7_not_SFSN hsn
    · rintro rfl; exact sf7_b_not_SFSN hsn
  · exact sf_sz7_other_SN hsz

/-- **Complete Size-7 `{S, F}` Weak Normalization Dichotomy**. -/
theorem sf_sz7_exact_WN_dichotomy {t : SFTerm} (hsz : sfSize t = 7) :
    SFWN t ↔ (t ≠ sf7 ∧ t ≠ sf7_b) := by
  constructor
  · intro hwn
    refine ⟨?_, ?_⟩
    · rintro rfl; exact sf7_not_SFWN hwn
    · rintro rfl; exact sf7_b_not_SFWN hwn
  · intro hne
    exact sfSN_imp_SFWN (sf_sz7_other_SN hsz hne)

theorem sf7_pureS : PureS_SF sf7 := by repeat constructor
theorem sf7_b_pureS : PureS_SF sf7_b := by repeat constructor

/-- **Pure-`S` Rigidity Through Size 7 (`sf_le_7_div_pureS`)**:
EVERY diverging closed `{S, F}` term of size `≤ 7` is purely `S` (zero `F`-using term of size
`≤ 7` diverges)! -/
theorem sf_le_7_div_pureS {t : SFTerm} (hsz : sfSize t ≤ 7) (hdiv : ¬ SFSN t) : PureS_SF t := by
  if h7 : sfSize t = 7 then
    if h1 : t = sf7 then subst h1; exact sf7_pureS
    else if h2 : t = sf7_b then subst h2; exact sf7_b_pureS
    else exact False.elim (hdiv (sf_sz7_other_SN h7 ⟨h1, h2⟩))
  else
    exact False.elim (hdiv (sf_le_6_SN (by omega)))

/-- **`WN ↔ SN` Through Size 7 (`sf_le_7_wn_iff_sn`)**:
across all closed `{S, F}` terms of `sfSize t ≤ 7` (evaluated count: 20,134), `SFWN t ↔ SFSN t`. -/
theorem sf_le_7_wn_iff_sn {t : SFTerm} (hsz : sfSize t ≤ 7) : SFWN t ↔ SFSN t := by
  if h7 : sfSize t = 7 then
    rw [sf_sz7_exact_WN_dichotomy h7, sf_sz7_exact_SN_dichotomy h7]
  else
    have hsn := sf_le_6_SN (t := t) (by omega)
    exact ⟨fun _ => hsn, fun _ => sfSN_imp_SFWN hsn⟩

/-- **10-Atom `WN ∧ ¬SN` Witness (`sf_wn_not_sn_sz10`)**:
`.F ⋆ .F ⋆ .S ⋆ sf7` (10 atoms) weakly normalizes to `.S` in 1 `F_atom` step, yet is NOT
strongly normalizing because its erased argument `sf7` diverges. -/
theorem sf_wn_not_sn_sz10 : ∃ t : SFTerm, sfSize t = 10 ∧ SFWN t ∧ ¬ SFSN t := by
  refine ⟨.F ⋆ .F ⋆ .S ⋆ sf7, rfl, ?_, ?_⟩
  · exact ⟨.S, .single (.F_atom .S sf7 .F), .S⟩
  · intro hsn
    exact sf7_not_SFSN (sfSN_appR hsn)

end SFPerpetualSN

/-! ## Part 2: `F`-Essential Divergence in `{S, F}` (`omegaSF22`) -/

section FEssentialDivergence

/-- `S`-only reduction on `SFTerm` (dropping both `F_atom` and `F_comp`). -/
inductive StepSOnly : SFTerm → SFTerm → Prop
  | S (x y z : SFTerm) : StepSOnly (.S ⋆ x ⋆ y ⋆ z) ((x ⋆ z) ⋆ (y ⋆ z))
  | appL {f f' : SFTerm} (a : SFTerm) : StepSOnly f f' → StepSOnly (f ⋆ a) (f' ⋆ a)
  | appR (f : SFTerm) {a a' : SFTerm} : StepSOnly a a' → StepSOnly (f ⋆ a) (f ⋆ a')

def SOnlySN (t : SFTerm) : Prop := Acc (fun u t => StepSOnly t u) t

def rootStepSOnly? : SFTerm → Option SFTerm
  | .app (.app (.app .S x) y) z => some ((x ⋆ z) ⋆ (y ⋆ z))
  | _ => none

def allStepsSOnly : SFTerm → List SFTerm
  | .S => []
  | .F => []
  | .app f a =>
    (match rootStepSOnly? (f ⋆ a) with | some r => [r] | none => []) ++
    (allStepsSOnly f).map (· ⋆ a) ++
    (allStepsSOnly a).map (f ⋆ ·)

theorem allStepsSOnly_complete {t u : SFTerm} (h : StepSOnly t u) : u ∈ allStepsSOnly t := by
  induction h with
  | S x y z => simp [allStepsSOnly, rootStepSOnly?]
  | appL a _ ih =>
    simp only [allStepsSOnly, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨_, ih, rfl⟩)
  | appR f _ ih =>
    simp only [allStepsSOnly, List.mem_append, List.mem_map]
    exact Or.inr ⟨_, ih, rfl⟩

def snFuelSOnly : Nat → SFTerm → Bool
  | 0, t => (allStepsSOnly t).isEmpty
  | k + 1, t => (allStepsSOnly t).all (snFuelSOnly k)

theorem snFuelSOnly_sound {k : Nat} {t : SFTerm} (h : snFuelSOnly k t = true) : SOnlySN t := by
  induction k generalizing t with
  | zero =>
    unfold snFuelSOnly at h
    refine Acc.intro t fun u hu => ?_
    have hmem := allStepsSOnly_complete hu
    cases he : allStepsSOnly t with
    | nil => rw [he] at hmem; cases hmem
    | cons _ _ => rw [he] at h; simp at h
  | succ k ih =>
    unfold snFuelSOnly at h
    rw [List.all_eq_true] at h
    exact Acc.intro t fun u hu => ih (h u (allStepsSOnly_complete hu))

/-- Standard self-application combinator `M_sf := .S ⋆ I_sf ⋆ I_sf` (11 atoms, where
`I_sf = .S ⋆ (.F ⋆ .F) ⋆ (.F ⋆ .F)` has 5 atoms). -/
def M_sf : SFTerm := .S ⋆ I_sf ⋆ I_sf

/-- Standard `ω ω = (S I I)(S I I)` loop instantiated in `{S, F}` (`omegaSF22 := M_sf ⋆ M_sf`,
22 atoms). -/
def omegaSF22 : SFTerm := M_sf ⋆ M_sf

theorem omegaSF22_size : sfSize omegaSF22 = 22 := rfl

/-- **`omegaSF22_pure_cycle`**: `omegaSF22` reduces back to itself in 5 explicit `SFStep` steps. -/
theorem omegaSF22_pure_cycle : SFStepsPlus omegaSF22 omegaSF22 := by
  have h1 : SFStep (M_sf ⋆ M_sf) ((I_sf ⋆ M_sf) ⋆ (I_sf ⋆ M_sf)) := .S I_sf I_sf M_sf
  have h2 : SFStep ((I_sf ⋆ M_sf) ⋆ (I_sf ⋆ M_sf))
      (((.F ⋆ .F ⋆ M_sf) ⋆ (.F ⋆ .F ⋆ M_sf)) ⋆ (I_sf ⋆ M_sf)) :=
    .appL (I_sf ⋆ M_sf) (.S (.F ⋆ .F) (.F ⋆ .F) M_sf)
  have h3 : SFStep (((.F ⋆ .F ⋆ M_sf) ⋆ (.F ⋆ .F ⋆ M_sf)) ⋆ (I_sf ⋆ M_sf))
      (M_sf ⋆ (I_sf ⋆ M_sf)) :=
    .appL (I_sf ⋆ M_sf) (.F_atom M_sf (.F ⋆ .F ⋆ M_sf) .F)
  have h4 : SFStep (M_sf ⋆ (I_sf ⋆ M_sf))
      (M_sf ⋆ ((.F ⋆ .F ⋆ M_sf) ⋆ (.F ⋆ .F ⋆ M_sf))) :=
    .appR M_sf (.S (.F ⋆ .F) (.F ⋆ .F) M_sf)
  have h5 : SFStep (M_sf ⋆ ((.F ⋆ .F ⋆ M_sf) ⋆ (.F ⋆ .F ⋆ M_sf))) (M_sf ⋆ M_sf) :=
    .appR M_sf (.F_atom M_sf (.F ⋆ .F ⋆ M_sf) .F)
  exact .step h1 (.step h2 (.step h3 (.step h4 (.single h5))))

theorem omegaSF22_not_SFSN : ¬ SFSN omegaSF22 := by
  intro hsn
  have hplus := sfSN_to_accPlus hsn
  have haux : ∀ t, Acc (fun u t => SFStepsPlus t u) t → ¬ SFStepsPlus t t := by
    intro t ht
    induction ht with
    | intro t _ ih => intro hcyc; exact ih t hcyc hcyc
  exact haux omegaSF22 hplus omegaSF22_pure_cycle

def sfdevN : Nat → SFTerm → SFTerm
  | 0, t => t
  | n + 1, t => sfdevN n (sfdev t)

theorem sfdevN_add (a b : Nat) (t : SFTerm) : sfdevN (a + b) t = sfdevN b (sfdevN a t) := by
  induction a generalizing t with
  | zero => simp [sfdevN]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (sfdev t)

theorem sfPar_normal_eq {M u : SFTerm} (hM : SFNorm M) (hp : SFPar M u) : u = M := by
  induction hp with
  | S => rfl
  | F => rfl
  | app _ _ ihf iha =>
    cases hM with
    | S1 hx => rw [ihf .S, iha hx]
    | F1 hx => rw [ihf .F, iha hx]
    | S2 hx hy => rw [ihf (.S1 hx), iha hy]
    | F2 hx hy => rw [ihf (.F1 hx), iha hy]
  | redS _ _ _ => cases hM
  | redF_atom _ _ _ => cases hM
  | redF_comp _ _ _ _ => cases hM

theorem sfPars_normal_eq {M u : SFTerm} (hM : SFNorm M) (hp : SFPars M u) : u = M := by
  induction hp with
  | refl => rfl
  | step h1 _ ih =>
    have heq := sfPar_normal_eq hM h1
    subst heq; exact ih hM

theorem sfPars_to_sfdevN {t u : SFTerm} (hp : SFPars t u) : ∃ k, SFPars u (sfdevN k t) := by
  induction hp with
  | refl => exact ⟨0, .refl _⟩
  | step h1 _ ih =>
    obtain ⟨k, hk⟩ := ih
    have hdev : SFPar _ (sfdev _) := sfpar_dev h1
    have hlift : ∀ (n : Nat) {x y : SFTerm}, SFPar x y → SFPar (sfdevN n x) (sfdevN n y) := by
      intro n
      induction n with
      | zero => intro _ _ h; exact h
      | succ n ihn => intro _ _ h; exact ihn (sfpar_dev (sfpar_dev h))
    exact ⟨k + 1, SFPars.trans hk (.step (hlift k hdev) (.refl _))⟩

theorem sfdevN_complete_norm {t M : SFTerm} (hs : SFSteps t M) (hM : SFNorm M) :
    ∃ k, sfdevN k t = M := by
  obtain ⟨k, hk⟩ := sfPars_to_sfdevN (sfpars_of_sfsteps hs)
  exact ⟨k, sfPars_normal_eq hM hk⟩

theorem omegaSF22_sfdev3 : sfdevN 3 omegaSF22 = omegaSF22 := by decide +kernel

theorem omegaSF22_sfdev_mul3 (q : Nat) : sfdevN (q * 3) omegaSF22 = omegaSF22 := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.succ_mul, sfdevN_add, ih, omegaSF22_sfdev3]

theorem omegaSF22_not_norm : ¬ SFNorm omegaSF22 := by
  intro h; cases h

/-- **`omegaSF22_not_SFWN`**: `omegaSF22` has NO `{S, F}` normal form! -/
theorem omegaSF22_not_SFWN : ¬ SFWN omegaSF22 := by
  rintro ⟨M, hM, hMn⟩
  obtain ⟨k, hk⟩ := sfdevN_complete_norm hM hMn
  have h3 : sfdevN ((k + 1) * 3) omegaSF22 = M := by
    have hsplit : (k + 1) * 3 = k + (2 * k + 3) := by omega
    rw [hsplit, sfdevN_add, hk]
    clear hsplit hk hM
    induction (2 * k + 3) with
    | zero => rfl
    | succ n ih =>
      simp only [sfdevN]
      rw [sfPar_normal_eq hMn (sfpar_dev (SFPar.refl M))]
      exact ih
  rw [omegaSF22_sfdev_mul3 (k + 1)] at h3
  exact omegaSF22_not_norm (h3 ▸ hMn)

theorem omegaSF22_SOnly_SN_check : snFuelSOnly 5 omegaSF22 = true := by decide +kernel

/-- **`omegaSF22_SOnly_SN`**: `omegaSF22` is Strongly Normalizing under `S`-only reduction! -/
theorem omegaSF22_SOnly_SN : SOnlySN omegaSF22 :=
  snFuelSOnly_sound omegaSF22_SOnly_SN_check

/-- **`sf_f_essential_divergence`**: `F` genuinely creates new divergence mechanisms in `{S, F}`
(contrasting with `sf_le_7_div_pureS` where zero `F`-using term of size `≤ 7` diverges)! -/
theorem sf_f_essential_divergence : ∃ t : SFTerm, ¬ SFWN t ∧ SOnlySN t :=
  ⟨omegaSF22, omegaSF22_not_SFWN, omegaSF22_SOnly_SN⟩

end FEssentialDivergence

/-! ## Part 3: Unbounded Reduct Node-Size Growth (`≥ 2^k`) in Tree Calculus (`Δ`) -/

section TreeExponentialGrowth

/-- Self-duplication law for `M_cycle`: `M_cycle ▲ x →* x ▲ x`. -/
theorem M_cycle_dup (x : TreeTerm) : TreeSteps (M_cycle ▲ x) (x ▲ x) :=
  .trans (.single (.stem I_t I_t x)) (TreeSteps.app (I_t_steps x) (I_t_steps x))

/-- Step body `E_body := C_t ▲ B_t ▲ M_cycle` satisfying `E_body ▲ f ▲ x →* f ▲ (x ▲ x)`. -/
def E_body : TreeTerm := C_t ▲ B_t ▲ M_cycle

theorem E_body_step (f x : TreeTerm) : TreeSteps (E_body ▲ f ▲ x) (f ▲ (x ▲ x)) := by
  have h1 : TreeSteps (E_body ▲ f ▲ x) (B_t ▲ f ▲ M_cycle ▲ x) :=
    TreeSteps.appL x (C_t_steps B_t M_cycle f)
  have h2 : TreeSteps (B_t ▲ f ▲ M_cycle ▲ x) (f ▲ (M_cycle ▲ x)) :=
    B_t_steps f M_cycle x
  have h3 : TreeSteps (f ▲ (M_cycle ▲ x)) (f ▲ (x ▲ x)) :=
    TreeSteps.appR f (M_cycle_dup x)
  exact h1.trans (h2.trans h3)

/-- Exponential-growth Tree Calculus driver `D_exp := Theta_t ▲ E_body`. -/
def D_exp : TreeTerm := Theta_t ▲ E_body

/-- Exact exponential doubling step: `D_exp ▲ x →* D_exp ▲ (x ▲ x)` for EVERY `x : TreeTerm`! -/
theorem D_exp_step (x : TreeTerm) : TreeSteps (D_exp ▲ x) (D_exp ▲ (x ▲ x)) :=
  (TreeSteps.appL x (Theta_t_steps E_body)).trans (E_body_step D_exp x)

/-- `k`-fold balanced self-application: `doubleN k Δ` has exact `treeSize = 2 ^ k`. -/
def doubleN : Nat → TreeTerm → TreeTerm
  | 0, x => x
  | k + 1, x => doubleN k x ▲ doubleN k x

theorem treeSize_doubleN (k : Nat) : treeSize (doubleN k Δ) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [doubleN, treeSize, ih, Nat.pow_succ]
    omega

theorem D_exp_iter (k : Nat) : TreeSteps (D_exp ▲ Δ) (D_exp ▲ doubleN k Δ) := by
  induction k with
  | zero => exact .refl _
  | succ k ih => exact ih.trans (D_exp_step (doubleN k Δ))

/-- **Unbounded Reduct Node-Size via `D_exp_iter` (`tree_exponential_size_growth`)**:
`D_exp ▲ Δ` reaches a reduct of `treeSize ≥ 2 ^ k` for every `k` (no step-count bound is stated). -/
theorem tree_exponential_size_growth :
    ∃ t : TreeTerm, ∀ k : Nat, ∃ u : TreeTerm, TreeSteps t u ∧ treeSize u ≥ 2 ^ k := by
  refine ⟨D_exp ▲ Δ, fun k => ⟨D_exp ▲ doubleN k Δ, D_exp_iter k, ?_⟩⟩
  simp only [treeSize, treeSize_doubleN]
  omega

/-- **Combined Headline Summary (`sfAtlas7_summary`)**:
1. Complete size-7 `{S, F}` exact SN dichotomy (all but classical `sf7`/`sf7_b` SN; evaluated: 16,894 vs. 2 of 16,896),
2. Pure-`S` rigidity through size 7 (`sf_le_7_div_pureS`),
3. `WN ↔ SN` through size 7 (evaluated: 20,134 terms) vs. 10-atom `WN ∧ ¬SN` witness (`sf_wn_not_sn_sz10`),
4. `F`-essential divergence in `{S, F}` via `ω ω` (`sf_f_essential_divergence`),
5. Unbounded reduct node-size growth (`≥ 2^k` via `D_exp_iter`, without a step-count bound) in Tree Calculus (`tree_exponential_size_growth`). -/
theorem sfAtlas7_summary :
    (∀ t, sfSize t = 7 → (SFSN t ↔ t ≠ sf7 ∧ t ≠ sf7_b)) ∧
    (∀ t, sfSize t ≤ 7 → ¬ SFSN t → PureS_SF t) ∧
    (∀ t, sfSize t ≤ 7 → (SFWN t ↔ SFSN t)) ∧
    (∃ t : SFTerm, sfSize t = 10 ∧ SFWN t ∧ ¬ SFSN t) ∧
    (∃ t : SFTerm, ¬ SFWN t ∧ SOnlySN t) ∧
    (∃ t : TreeTerm, ∀ k : Nat, ∃ u : TreeTerm, TreeSteps t u ∧ treeSize u ≥ 2 ^ k) :=
  ⟨fun _ h => sf_sz7_exact_SN_dichotomy h, fun _ h => sf_le_7_div_pureS h,
   fun _ h => sf_le_7_wn_iff_sn h, sf_wn_not_sn_sz10,
   sf_f_essential_divergence, tree_exponential_size_growth⟩

end TreeExponentialGrowth

end SFAtlas7
