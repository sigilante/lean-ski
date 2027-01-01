import Ski.TreeAtlas

/-!
# Size-11 Inconvertibility, Jay's `ω ω`, Minimal Identity Size, & Exact `{stem, fork}` Divergence Threshold (`N_SF = 12`)

Building on Barry Jay's Tree Calculus (`Ski/TreeCalc.lean`, `Ski/TreeIntensional.lean`,
`Ski/TreeDynamics.lean`, and `Ski/TreeAtlas.lean`; see Barry Jay's Coq formalizations at
`https://github.com/barry-jay-personal/tree-calculus` for B. Jay, *Reflective Programs in Tree
Calculus* (2020–2021), as well as `https://github.com/Barry-Jay/Tree-calculus` (2019) and
`https://github.com/Barry-Jay/SF` (2015)), this module formalizes three parts for Tree Calculus
(`Δ`), all strictly constructive (`{propext, Quot.sound}` only, zero `Classical.choice`, zero
`native_decide`). Throughout, `treeSize` counts **nodes** (not leaves in Jay's book p. 27 sense).

## Part 1 — Inconvertibility of the Four 11-Node Diverging Trees (`tree_sz11_div_exact_three_classes`)
- **Rightmost Normal Argument Persistence (`treedev_head_cycle_not_conv`)**: more generally than
  head cycles, if `t₁ →* f₁ ▲ a₁` and `t₂ →* f₂ ▲ a₂` where every `TreeSteps`-reduct of `f₁`
  and `f₂` keeps `spineLen ≥ 3` and `a₁ ≠ a₂` are normal (`TreeNorm`), then by Church–Rosser
  (Jay's Thm 33) `¬ TreeConv t₁ t₂`.
- Applied to the 4 diverging 11-node trees (`omega11_a`, `omega11_b`, `omega11_c`, `omega11_d`,
  whose late reducts after 5, 23, and 76 complete developments have normal rightmost arguments
  `lastA`, `lastB`, `lastC` of evaluated sizes `14`, `10`, and `19`, while `omega11_d → omega11_c`
  in 1 `stem` step):
  - **`not_treeConv_omega11_ab`**, **`not_treeConv_omega11_ac`**, **`not_treeConv_omega11_bc`**,
  - **`treeConv_omega11_dc`**,
  - **`tree_sz11_div_exact_three_classes`**: the 4 diverging 11-node trees partition into
    **exact 3 `TreeConv` classes**: `{omega11_a}`, `{omega11_b}`, `{omega11_c, omega11_d}`.

## Part 2 — Barry Jay's `ω ω` (`omega24`) & Minimal Closed-Term Identity Size (`min_identity_size_5`)
- **`omega24 := M_cycle ▲ M_cycle`** (24 nodes, where `I_t := Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ Δ)` [5 nodes]
  and `M_cycle := Δ ▲ (Δ ▲ I_t) ▲ I_t` [12 nodes]) is **Barry Jay's `ω ω`** (`ω = Δ(Δ I)I`,
  *Reflective Programs in Tree Calculus*, p. 86; written out as `(D I I)(D I I)` on p. 44).
  - **`omega24_pure_cycle`**: `TreeStepsPlus omega24 omega24` (5 explicit `TreeStep` steps;
    Jay pp. 44, 86),
  - **`omega24_not_SN`** (`¬ TreeSN omega24`),
  - **`omega24_not_WN`** (`¬ TreeWN omega24`; Jay's Coq `Rewriting_theorems.v`:
    `omega_omega_has_no_value`, and the stronger `omega_omega_doesn't_halt`),
  - **`omega24_treedev3`**: `treedevN 3 omega24 = omega24` (three complete developments return
    the same tree; periods 1–2 are not excluded by a theorem here).
- **`no_identity_le_4`** & **`min_identity_size_5`**: no closed `TreeTerm` of `treeSize ≤ 4` is
  a closed-term identity combinator (`∀ x, TreeConv (t ▲ x) x`), whereas Barry Jay's 5-node `I`
  (book pp. 29, 42; note our closed-term identity law is implied by Jay's variable/program notion,
  p. 95, Coq `identity_programT`) satisfies `I_t ▲ x →* x` — establishing **5 nodes** as the
  minimal closed-term identity size (uniqueness at 5 nodes is not proved).

## Part 3 — Exact Minimal `{stem, fork}` (`StepSF`) Divergence Threshold (`N_SF = 12`)
- **`treeSN_to_stepSFSN`**: every `TreeSN` term is `StepSFSN`, lifting `TreeAtlas.tree_le_10_SN`
  (evaluated count: 6,918 trees) and `TreeAtlas.tree_sz11_other_SN` (evaluated count: 16,792 of
  16,796 size-11 trees) to `StepSFSN`.
- **Head-reduction `StepSF` SN evaluator (`snPerpSF`)** with `headDeadSF` certifies the
  remaining 4 size-11 trees (`omega11_a`, `omega11_b`, `omega11_c`, `omega11_d`) as `StepSFSN` →
  **`stepSF_le_11_SN`**: every closed `TreeTerm` of `treeSize ≤ 11` (evaluated count: 23,714
  trees) is strongly normalizing under `{stem, fork}`.
- **`sf12 := Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ Δ)))) ▲ (Δ ▲ (Δ ▲ Δ)) ▲ (Δ ▲ (Δ ▲ Δ))`** (12 nodes):
  reduces via 16 simultaneous stem/fork steps (`treedevSF`) to a term containing `TreeAtlas.s22`
  → **`sf12_not_SF_SN`**.
- **`stepSF_divergence_threshold_12`**: **12 nodes** is the exact minimal divergence threshold
  of `{stem, fork}`.
- **`omega11_a_div_needs_leaf`**: `omega11_a` diverges in full `{leaf, stem, fork}` (`¬ TreeWN`),
  yet is strongly normalizing in both `{leaf, fork}` (`stepLF_SN`) and `{stem, fork}`
  (`omega11_a_SF_SN`; note the fork-free calculus `StepLS` is treated in `Ski/SFTreeThresholds.lean`,
  and kernel-free SN holds for all four 11-node trees as well as Jay's `ω ω`).
-/

set_option autoImplicit false

namespace TreeAtlas2

open TreeCalc TreeIntensional TreeDynamics TreeAtlas

/-! ## Part 1: Inconvertibility of the Four 11-Node Diverging Trees (`tree_sz11_div_exact_three_classes`) -/

section WordProblem11

/-- Parallel reduction `TreePar` preserves exact `spineLen` whenever `spineLen u ≤ 2`. -/
theorem treePar_preserves_spineLen_le_two {u v : TreeTerm} (hu : spineLen u ≤ 2)
    (hp : TreePar u v) : spineLen v = spineLen u := by
  induction hp with
  | node => rfl
  | app _ _ ihf _ =>
    simp only [spineLen] at hu ⊢
    rw [ihf (by omega)]
  | redLeaf _ => simp [spineLen] at hu
  | redStem _ _ _ => simp [spineLen] at hu
  | redFork _ _ _ _ => simp [spineLen] at hu

theorem treePars_preserves_spineLen_le_two {u v : TreeTerm} (hu : spineLen u ≤ 2)
    (hp : TreePars u v) : spineLen v = spineLen u := by
  induction hp with
  | refl => rfl
  | step h1 _ ih =>
    have heq := treePar_preserves_spineLen_le_two hu h1
    rw [ih (by omega), heq]

/-- If `h` enters a self-contained `treedev` head cycle of period `P > 0` with `spineLen ≥ 3`
throughout the cycle, then `spineLen (treedevN k (appList h args)) ≥ 3` for ALL `k` and `args`! -/
theorem treedev_head_cycle_all_ge3 {h : TreeTerm} {P : Nat} {extra : List TreeTerm}
    (hP : P > 0)
    (hcyc : treedevN P h = appList h extra)
    (hge3 : ∀ i, i < P → spineLen (treedevN i h) ≥ 3) :
    ∀ (k : Nat) (args : List TreeTerm), spineLen (treedevN k (appList h args)) ≥ 3 := by
  have hmain : ∀ (q : Nat) (r : Nat) (args : List TreeTerm), r < P →
      spineLen (treedevN (q * P + r) (appList h args)) ≥ 3 := by
    intro q
    induction q with
    | zero =>
      intro r args hr
      simp only [Nat.zero_mul, Nat.zero_add]
      rw [treedevN_appList_of_ge3 r h (fun i hi => hge3 i (by omega))]
      rw [spineLen_appList]
      have := hge3 r hr
      omega
    | succ q ih =>
      intro r args hr
      have hsplit : (q + 1) * P + r = P + (q * P + r) := by
        rw [Nat.succ_mul]; omega
      rw [hsplit, treedevN_add]
      rw [treedevN_appList_of_ge3 P h (fun i hi => hge3 i hi), hcyc, ← appList_append]
      exact ih r (extra ++ args.map (treedevN P)) hr
  intro k args
  have hdiv : k = (k / P) * P + k % P := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod k P).symm
  rw [hdiv]
  exact hmain (k / P) (k % P) args (Nat.mod_lt k hP)

/-- Every `TreeSteps`-reduct of `appList h args` (for a head-cycling `h`) keeps `spineLen ≥ 3`! -/
theorem treedev_head_cycle_steps_ge3 {h : TreeTerm} {P : Nat} {extra args : List TreeTerm}
    (hP : P > 0)
    (hcyc : treedevN P h = appList h extra)
    (hge3 : ∀ i, i < P → spineLen (treedevN i h) ≥ 3)
    {f' : TreeTerm} (hs : TreeSteps (appList h args) f') :
    spineLen f' ≥ 3 := by
  have hp : TreePars (appList h args) f' := treePars_of_steps hs
  obtain ⟨k, hk⟩ := treePars_to_treedevN hp
  if hlt : spineLen f' ≤ 2 then
    have heq := treePars_preserves_spineLen_le_two hlt hk
    have hge := treedev_head_cycle_all_ge3 hP hcyc hge3 k args
    omega
  else
    omega

/-- If every `TreeSteps`-reduct of `f` has `spineLen ≥ 3` and `a` is normal (`TreeNorm a`),
then EVERY `TreeSteps`-reduct of `f ▲ a` keeps the EXACT same rightmost argument `a`! -/
theorem steps_app_of_ge3_norm {f a : TreeTerm}
    (hge3 : ∀ f', TreeSteps f f' → spineLen f' ≥ 3)
    (ha : TreeNorm a) :
    ∀ {u : TreeTerm}, TreeSteps (f ▲ a) u → ∃ f', TreeSteps f f' ∧ u = f' ▲ a := by
  intro u hu
  generalize heq : f ▲ a = s at hu
  induction hu generalizing f with
  | refl =>
    subst heq
    exact ⟨f, .refl f, rfl⟩
  | step h1 _ ih =>
    subst heq
    have hf3 : spineLen f ≥ 3 := hge3 f (.refl f)
    cases h1 with
    | leaf _ _ => simp [spineLen] at hf3
    | stem _ _ _ => simp [spineLen] at hf3
    | fork _ _ _ _ => simp [spineLen] at hf3
    | appR _ ha' => exact False.elim ((treeNorm_iff_normal a).mp ha _ ha')
    | appL _ hf' =>
      have hge3' : ∀ f'', TreeSteps _ f'' → spineLen f'' ≥ 3 :=
        fun f'' hf'' => hge3 f'' (.step hf' hf'')
      obtain ⟨f'', hf'', hu'⟩ := ih hge3' rfl
      exact ⟨f'', .step hf' hf'', hu'⟩

/-- **General Non-Convertibility Criterion for Head-Cycling Terms (`treedev_head_cycle_not_conv`)**:
if `t →* f₁ ▲ a₁` and `u →* f₂ ▲ a₂` where `f₁, f₂` preserve `spineLen ≥ 3` under `TreeSteps`,
`a₁` and `a₂` are normal (`TreeNorm`), and `a₁ ≠ a₂`, then `¬ TreeConv t u`! -/
theorem treedev_head_cycle_not_conv {t u f₁ f₂ a₁ a₂ : TreeTerm}
    (ht : TreeSteps t (f₁ ▲ a₁))
    (hu : TreeSteps u (f₂ ▲ a₂))
    (hf₁ : ∀ f', TreeSteps f₁ f' → spineLen f' ≥ 3)
    (hf₂ : ∀ f', TreeSteps f₂ f' → spineLen f' ≥ 3)
    (ha₁ : TreeNorm a₁) (ha₂ : TreeNorm a₂) (hne : a₁ ≠ a₂) :
    ¬ TreeConv t u := by
  intro hconv
  have hconv' : TreeConv (f₁ ▲ a₁) (f₂ ▲ a₂) :=
    .trans (.symm (treeConv_of_steps ht)) (.trans hconv (treeConv_of_steps hu))
  obtain ⟨w, hw1, hw2⟩ := treeConv_iff_join.mp hconv'
  obtain ⟨f₁', _, heq1⟩ := steps_app_of_ge3_norm hf₁ ha₁ hw1
  obtain ⟨f₂', _, heq2⟩ := steps_app_of_ge3_norm hf₂ ha₂ hw2
  rw [heq1] at heq2
  injection heq2 with _ haeq
  exact hne haeq

theorem treeSteps_treedevN (n : Nat) (t : TreeTerm) : TreeSteps t (treedevN n t) := by
  induction n generalizing t with
  | zero => exact .refl t
  | succ n ih => exact .trans (treeSteps_of_par (treePar_dev (TreePar.refl t))) (ih (treedev t))

/-- Boolean `TreeNorm` checker with soundness lemma. -/
def isTreeNormB : TreeTerm → Bool
  | .node => true
  | .app .node x => isTreeNormB x
  | .app (.app .node w) x => isTreeNormB w && isTreeNormB x
  | _ => false

theorem isTreeNormB_sound : ∀ t, isTreeNormB t = true → TreeNorm t := by
  intro t
  induction t with
  | node => intro _; exact .leaf
  | app f a ihf iha =>
    cases f with
    | node =>
      intro h; simp only [isTreeNormB] at h
      exact .stem (iha h)
    | app f1 f2 =>
      cases f1 with
      | node =>
        intro h; simp only [isTreeNormB, Bool.and_eq_true] at h
        have hstem : TreeNorm (Δ ▲ f2) := ihf (by simp [isTreeNormB, h.1])
        cases hstem with
        | stem hw => exact .fork hw (iha h.2)
      | app _ _ => intro h; cases h

/-- Split a non-empty list into `(init, last)` so `appList h (init ++ [last]) = appList h init ▲ last`. -/
theorem appList_snoc (h : TreeTerm) (xs : List TreeTerm) (a : TreeTerm) :
    appList h (xs ++ [a]) = appList h xs ▲ a := by
  rw [appList_append]; rfl

/-! ### Exact 3-Class Separation of `{omega11_a, omega11_b, omega11_c, omega11_d}` -/

def argsA : List TreeTerm := initArgsA
def lastA : TreeTerm := argsA.getLastD Δ
def prefA : List TreeTerm := argsA.dropLast

def argsB : List TreeTerm := (splitSpine 3 (treedevN 23 omega11_b)).2
def lastB : TreeTerm := argsB.getLastD Δ
def prefB : List TreeTerm := argsB.dropLast

def argsC : List TreeTerm := (splitSpine 3 (treedevN 76 omega11_c)).2
def lastC : TreeTerm := argsC.getLastD Δ
def prefC : List TreeTerm := argsC.dropLast

theorem argsA_eq : argsA = prefA ++ [lastA] := by decide +kernel
theorem argsB_eq : argsB = prefB ++ [lastB] := by decide +kernel
theorem argsC_eq : argsC = prefC ++ [lastC] := by decide +kernel

theorem lastA_normB : isTreeNormB lastA = true := by decide +kernel
theorem lastB_normB : isTreeNormB lastB = true := by decide +kernel
theorem lastC_normB : isTreeNormB lastC = true := by decide +kernel

theorem lastA_ne_lastB : lastA ≠ lastB := by decide +kernel
theorem lastA_ne_lastC : lastA ≠ lastC := by decide +kernel
theorem lastB_ne_lastC : lastB ≠ lastC := by decide +kernel

theorem omega11_a_to_last : TreeSteps omega11_a (appList headA prefA ▲ lastA) := by
  have h := treeSteps_treedevN 5 omega11_a
  rw [omega11_a_init_eq] at h
  change TreeSteps omega11_a (appList headA argsA) at h
  rw [argsA_eq, appList_snoc] at h
  exact h

theorem omega11_b_to_last : TreeSteps omega11_b (appList headB prefB ▲ lastB) := by
  have h := treeSteps_treedevN 23 omega11_b
  rw [omega11_b_init_eq] at h
  change TreeSteps omega11_b (appList headB argsB) at h
  rw [argsB_eq, appList_snoc] at h
  exact h

theorem omega11_c_to_last : TreeSteps omega11_c (appList headC prefC ▲ lastC) := by
  have h := treeSteps_treedevN 76 omega11_c
  rw [omega11_c_init_eq] at h
  change TreeSteps omega11_c (appList headC argsC) at h
  rw [argsC_eq, appList_snoc] at h
  exact h

theorem not_treeConv_omega11_ab : ¬ TreeConv omega11_a omega11_b :=
  treedev_head_cycle_not_conv omega11_a_to_last omega11_b_to_last
    (fun _ hs => treedev_head_cycle_steps_ge3 (by omega) omega11_a_cycle_eq
      (allSpineGe3_sound omega11_a_cycle_ge3) hs)
    (fun _ hs => treedev_head_cycle_steps_ge3 (by omega) omega11_b_cycle_eq
      (allSpineGe3_sound omega11_b_cycle_ge3) hs)
    (isTreeNormB_sound lastA lastA_normB) (isTreeNormB_sound lastB lastB_normB) lastA_ne_lastB

theorem not_treeConv_omega11_ac : ¬ TreeConv omega11_a omega11_c :=
  treedev_head_cycle_not_conv omega11_a_to_last omega11_c_to_last
    (fun _ hs => treedev_head_cycle_steps_ge3 (by omega) omega11_a_cycle_eq
      (allSpineGe3_sound omega11_a_cycle_ge3) hs)
    (fun _ hs => treedev_head_cycle_steps_ge3 (by omega) omega11_c_cycle_eq
      (allSpineGe3_sound omega11_c_cycle_ge3) hs)
    (isTreeNormB_sound lastA lastA_normB) (isTreeNormB_sound lastC lastC_normB) lastA_ne_lastC

theorem not_treeConv_omega11_bc : ¬ TreeConv omega11_b omega11_c :=
  treedev_head_cycle_not_conv omega11_b_to_last omega11_c_to_last
    (fun _ hs => treedev_head_cycle_steps_ge3 (by omega) omega11_b_cycle_eq
      (allSpineGe3_sound omega11_b_cycle_ge3) hs)
    (fun _ hs => treedev_head_cycle_steps_ge3 (by omega) omega11_c_cycle_eq
      (allSpineGe3_sound omega11_c_cycle_ge3) hs)
    (isTreeNormB_sound lastB lastB_normB) (isTreeNormB_sound lastC lastC_normB) lastB_ne_lastC

theorem treeConv_omega11_dc : TreeConv omega11_d omega11_c :=
  treeConv_of_steps (.single omega11_d_step_c)

/-- **Inconvertibility Classification of the Four 11-Node Diverging Trees (`tree_sz11_div_exact_three_classes`)**:
the 4 diverging 11-node trees partition into **exact 3 `TreeConv` classes**:
`{omega11_a}`, `{omega11_b}`, and `{omega11_c, omega11_d}`. -/
theorem tree_sz11_div_exact_three_classes :
    ¬ TreeConv omega11_a omega11_b ∧
    ¬ TreeConv omega11_a omega11_c ∧
    ¬ TreeConv omega11_b omega11_c ∧
    TreeConv omega11_d omega11_c :=
  ⟨not_treeConv_omega11_ab, not_treeConv_omega11_ac, not_treeConv_omega11_bc, treeConv_omega11_dc⟩

end WordProblem11

/-! ## Part 2: Barry Jay's `ω ω` (`omega24`) & Minimal Closed-Term Identity (`min_identity_size_5`) -/

section PureCycleAndIdentity

/-- Barry Jay's self-application combinator `ω = Δ ▲ (Δ ▲ I_t) ▲ I_t` (12 nodes, where
`I_t = Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ Δ)` has 5 nodes; Jay, *Reflective Programs in Tree Calculus*,
pp. 44, 86). -/
def M_cycle : TreeTerm := Δ ▲ (Δ ▲ I_t) ▲ I_t

/-- Barry Jay's 24-node self-reproducing tree `ω ω = M_cycle ▲ M_cycle` (book pp. 44, 86;
Coq `Rewriting_theorems.v`: `omega_omega_has_no_value`). -/
def omega24 : TreeTerm := M_cycle ▲ M_cycle

theorem omega24_size : treeSize omega24 = 24 := rfl

/-- **`omega24_pure_cycle`**: Jay's `ω ω` reduces back to itself in 5 explicit `TreeStep` steps
(book pp. 44, 86). -/
theorem omega24_pure_cycle : TreeStepsPlus omega24 omega24 := by
  -- 1. M_cycle ▲ M_cycle → (I_t ▲ M_cycle) ▲ (I_t ▲ M_cycle)
  have h1 : TreeStep (M_cycle ▲ M_cycle) ((I_t ▲ M_cycle) ▲ (I_t ▲ M_cycle)) :=
    .stem I_t I_t M_cycle
  -- 2-3. Left I_t ▲ M_cycle → (Δ ▲ Δ ▲ M_cycle) ▲ (Δ ▲ M_cycle) → M_cycle
  have h2 : TreeStep ((I_t ▲ M_cycle) ▲ (I_t ▲ M_cycle))
      (((Δ ▲ Δ ▲ M_cycle) ▲ (Δ ▲ M_cycle)) ▲ (I_t ▲ M_cycle)) :=
    .appL (I_t ▲ M_cycle) (.stem Δ (Δ ▲ Δ) M_cycle)
  have h3 : TreeStep (((Δ ▲ Δ ▲ M_cycle) ▲ (Δ ▲ M_cycle)) ▲ (I_t ▲ M_cycle))
      (M_cycle ▲ (I_t ▲ M_cycle)) :=
    .appL (I_t ▲ M_cycle) (.leaf M_cycle (Δ ▲ M_cycle))
  -- 4-5. Right I_t ▲ M_cycle → (Δ ▲ Δ ▲ M_cycle) ▲ (Δ ▲ M_cycle) → M_cycle
  have h4 : TreeStep (M_cycle ▲ (I_t ▲ M_cycle))
      (M_cycle ▲ ((Δ ▲ Δ ▲ M_cycle) ▲ (Δ ▲ M_cycle))) :=
    .appR M_cycle (.stem Δ (Δ ▲ Δ) M_cycle)
  have h5 : TreeStep (M_cycle ▲ ((Δ ▲ Δ ▲ M_cycle) ▲ (Δ ▲ M_cycle))) (M_cycle ▲ M_cycle) :=
    .appR M_cycle (.leaf M_cycle (Δ ▲ M_cycle))
  exact .step h1 (.step h2 (.step h3 (.step h4 (.single h5))))

/-- **`omega24_not_SN`**: `omega24` is not strongly normalizing! -/
theorem omega24_not_SN : ¬ TreeSN omega24 := by
  intro hsn
  have hplus := treeSN_to_accPlus hsn
  have haux : ∀ t, Acc (fun u t => TreeStepsPlus t u) t → ¬ TreeStepsPlus t t := by
    intro t ht
    induction ht with
    | intro t _ ih => intro hcyc; exact ih t hcyc hcyc
  exact haux omega24 hplus omega24_pure_cycle

theorem omega24_treedev3 : treedevN 3 omega24 = omega24 := by decide +kernel

theorem omega24_treedev_mul3 (q : Nat) : treedevN (q * 3) omega24 = omega24 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Nat.succ_mul, treedevN_add, ih, omega24_treedev3]

theorem omega24_not_norm : ¬ TreeNorm omega24 := by
  intro h; cases h

/-- **`omega24_not_WN`**: Jay's `ω ω` has no normal form (Jay's Coq `Rewriting_theorems.v`:
`omega_omega_has_no_value`, proved here via `omega24_treedev3`). -/
theorem omega24_not_WN : ¬ TreeWN omega24 := by
  rintro ⟨M, hM, hMn⟩
  obtain ⟨k, hk⟩ := treedevN_complete_norm hM hMn
  have h3 : treedevN ((k + 1) * 3) omega24 = M := by
    have hsplit : (k + 1) * 3 = k + (2 * k + 3) := by omega
    rw [hsplit, treedevN_add, hk]
    clear hsplit hk hM
    induction (2 * k + 3) with
    | zero => rfl
    | succ n ih =>
      simp only [treedevN]
      rw [treePar_normal_eq hMn (treePar_dev (TreePar.refl M))]
      exact ih
  rw [omega24_treedev_mul3 (k + 1)] at h3
  exact omega24_not_norm (h3 ▸ hMn)

/-! ### Exact Minimal Identity Combinator Size (`min_identity_size_5`) -/

/-- Run `loStep?` for up to `fuel` steps to obtain a normal form (if reached). -/
def evalLo? : Nat → TreeTerm → Option TreeTerm
  | 0, t => match loStep? t with | none => some t | some _ => none
  | k + 1, t =>
    match loStep? t with
    | none => some t
    | some u => evalLo? k u

theorem evalLo?_sound : ∀ (k : Nat) {t M : TreeTerm},
    evalLo? k t = some M → TreeSteps t M ∧ TreeNorm M := by
  intro k
  induction k with
  | zero =>
    intro t M h
    simp only [evalLo?] at h
    cases hs : loStep? t with
    | some _ => rw [hs] at h; cases h
    | none =>
      rw [hs] at h; simp only [Option.some.injEq] at h; subst h
      exact ⟨.refl t, loStep?_none_norm hs⟩
  | succ k ih =>
    intro t M h
    simp only [evalLo?] at h
    cases hs : loStep? t with
    | none =>
      rw [hs] at h; simp only [Option.some.injEq] at h; subst h
      exact ⟨.refl t, loStep?_none_norm hs⟩
    | some u =>
      rw [hs] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨.step (loStep?_sound hs) h1, h2⟩

/-- Check that `t` fails the identity law on either `Δ` or `Δ ▲ Δ`. -/
def failsIdB (t : TreeTerm) : Bool :=
  (match evalLo? 10 (t ▲ Δ) with
   | some m => m != Δ
   | none => false) ||
  (match evalLo? 10 (t ▲ (Δ ▲ Δ)) with
   | some m => m != (Δ ▲ Δ)
   | none => false)

theorem failsIdB_sound {t : TreeTerm} (h : failsIdB t = true) :
    ¬ (∀ x : TreeTerm, TreeConv (t ▲ x) x) := by
  intro hid
  unfold failsIdB at h
  rw [Bool.or_eq_true] at h
  rcases h with h1 | h2
  · cases he : evalLo? 10 (t ▲ Δ) with
    | none => rw [he] at h1; cases h1
    | some m =>
      rw [he] at h1
      obtain ⟨hs, hmn⟩ := evalLo?_sound 10 he
      have hconv : TreeConv m Δ := .trans (.symm (treeConv_of_steps hs)) (hid Δ)
      have heq : m = Δ := treeConv_normal_eq hmn .leaf hconv
      subst heq; simp at h1
  · cases he : evalLo? 10 (t ▲ (Δ ▲ Δ)) with
    | none => rw [he] at h2; cases h2
    | some m =>
      rw [he] at h2
      obtain ⟨hs, hmn⟩ := evalLo?_sound 10 he
      have hconv : TreeConv m (Δ ▲ Δ) := .trans (.symm (treeConv_of_steps hs)) (hid (Δ ▲ Δ))
      have heq : m = Δ ▲ Δ := treeConv_normal_eq hmn (.stem .leaf) hconv
      subst heq; simp at h2

theorem sz1_failsId : (enumTrees 1).all failsIdB = true := by decide +kernel
theorem sz2_failsId : (enumTrees 2).all failsIdB = true := by decide +kernel
theorem sz3_failsId : (enumTrees 3).all failsIdB = true := by decide +kernel
theorem sz4_failsId : (enumTrees 4).all failsIdB = true := by decide +kernel

/-- **`no_identity_le_4`**: NO closed `TreeTerm` of size `≤ 4` is an identity combinator! -/
theorem no_identity_le_4 {t : TreeTerm} (hsz : treeSize t ≤ 4) :
    ¬ (∀ x : TreeTerm, TreeConv (t ▲ x) x) := by
  have hpos := treeSize_pos t
  have hcases : treeSize t = 1 ∨ treeSize t = 2 ∨ treeSize t = 3 ∨ treeSize t = 4 := by omega
  rcases hcases with h | h | h | h
  · exact failsIdB_sound (List.all_eq_true.mp sz1_failsId t (mem_enumTrees 1 t h))
  · exact failsIdB_sound (List.all_eq_true.mp sz2_failsId t (mem_enumTrees 2 t h))
  · exact failsIdB_sound (List.all_eq_true.mp sz3_failsId t (mem_enumTrees 3 t h))
  · exact failsIdB_sound (List.all_eq_true.mp sz4_failsId t (mem_enumTrees 4 t h))

theorem I_t_size : treeSize I_t = 5 := rfl

/-- **Minimal Closed-Term Identity Combinator Size (`min_identity_size_5`)**:
no closed `TreeTerm` of `treeSize ≤ 4` satisfies `∀ x, TreeConv (t ▲ x) x`, whereas Barry Jay's
5-node `I_t = Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ Δ)` (book pp. 29, 42; cf. `identity_programT` p. 95) does
(uniqueness at 5 nodes is not proved here). -/
theorem min_identity_size_5 :
    (∀ t, treeSize t ≤ 4 → ¬ (∀ x, TreeConv (t ▲ x) x)) ∧
    (∃ t, treeSize t = 5 ∧ ∀ x, TreeConv (t ▲ x) x) :=
  ⟨fun _ h => no_identity_le_4 h, ⟨I_t, I_t_size, fun x => treeConv_of_steps (I_t_steps x)⟩⟩

end PureCycleAndIdentity

/-! ## Part 3: Exact Minimal `{stem, fork}` Divergence Threshold (`stepSF_divergence_threshold_12`) -/

section StepSFThreshold

theorem stepSF_to_treeStep {t u : TreeTerm} (h : StepSF t u) : TreeStep t u := by
  induction h with
  | stem x y z => exact .stem x y z
  | fork w x y z => exact .fork w x y z
  | appL a _ ih => exact .appL a ih
  | appR f _ ih => exact .appR f ih

/-- Every `TreeSN` term is automatically `StepSFSN` (since `StepSF ⊆ TreeStep`)! -/
theorem treeSN_to_stepSFSN {t : TreeTerm} (h : TreeSN t) : StepSFSN t := by
  induction h with
  | intro t _ ih => exact Acc.intro t fun u hu => ih u (stepSF_to_treeStep hu)

theorem stepSFSN_to_accPlus {t : TreeTerm} (h : StepSFSN t) :
    Acc (fun u t => StepsSFPlus t u) t := by
  induction h with
  | intro t _ ih =>
    refine Acc.intro t fun u hu => ?_
    cases hu with
    | single h1 => exact ih u h1
    | step h1 hrest => exact (ih _ h1).inv hrest

theorem stepSFSN_node : StepSFSN Δ :=
  Acc.intro Δ fun _ hu => by cases hu

theorem stepSFSN_stem {x : TreeTerm} (hx : StepSFSN x) : StepSFSN (Δ ▲ x) := by
  induction hx with
  | intro x _ ih =>
    refine Acc.intro (Δ ▲ x) fun u hu => ?_
    cases hu with
    | appL _ h1 => cases h1
    | appR _ h1 => exact ih _ h1

theorem stepSFSN_fork {w x : TreeTerm} (hw : StepSFSN w) (hx : StepSFSN x) :
    StepSFSN (Δ ▲ w ▲ x) := by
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

/-- Head-dead terms under `StepSF`: terms whose head is blocked by `Δ ▲ Δ ▲ y ▲ z` (no `leaf`
rule!) so NO `StepSF` root redex can ever fire at the top! -/
def headDeadSF : TreeTerm → Bool
  | .node => false
  | .app .node _ => false
  | .app (.app .node _) _ => false
  | .app (.app (.app .node .node) _) _ => true
  | .app (.app (.app .node u) _) _ => headDeadSF u
  | .app f _ => headDeadSF f

theorem headDeadSF_spineLen_ge3 : ∀ t, headDeadSF t = true → spineLen t ≥ 3 := by
  intro t h
  cases t with
  | node => cases h
  | app f a =>
    cases f with
    | node => cases h
    | app f1 f2 =>
      cases f1 with
      | node => cases h
      | app f11 f12 => simp [spineLen]

theorem headDeadSF_app_of_ge3 {f a : TreeTerm} (hsp : spineLen f ≥ 3) :
    headDeadSF (f ▲ a) = headDeadSF f := by
  cases f with
  | node => simp [spineLen] at hsp
  | app f1 f2 =>
    cases f1 with
    | node => simp [spineLen] at hsp
    | app f11 f12 =>
      cases f11 with
      | node => simp [spineLen] at hsp
      | app _ _ => rfl

theorem headDeadSF_arg0_of_ge3 {u y z : TreeTerm} (hsp : spineLen u ≥ 3) :
    headDeadSF (Δ ▲ u ▲ y ▲ z) = headDeadSF u := by
  cases u with
  | node => simp [spineLen] at hsp
  | app u1 u2 =>
    cases u1 with
    | node => simp [spineLen] at hsp
    | app u11 u12 =>
      cases u11 with
      | node => simp [spineLen] at hsp
      | app _ _ => rfl

theorem headDeadSF_preserves_sz : ∀ (n : Nat) (t u : TreeTerm),
    treeSize t = n → headDeadSF t = true → StepSF t u → headDeadSF u = true := by
  intro n
  refine Nat.strongRecOn n fun n ih => ?_
  intro t u hn h hs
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
            cases hs with
            | appR _ _ => rfl
            | appL _ h1 =>
              cases h1 with
              | appR _ _ => rfl
              | appL _ h2 =>
                cases h2 with
                | appL _ h3 => cases h3
                | appR _ h3 => cases h3
          | app u1 u2 =>
            cases u1 with
            | node => cases h
            | app u11 u12 =>
              cases u11 with
              | node => cases h
              | app u111 u112 =>
                have hdead : headDeadSF ((u111 ▲ u112) ▲ u12 ▲ u2) = true := h
                cases hs with
                | appR _ _ => exact hdead
                | appL _ h1 =>
                  cases h1 with
                  | appR _ _ => exact hdead
                  | appL _ h2 =>
                    cases h2 with
                    | appL _ h3 => cases h3
                    | appR _ h3 =>
                      have hlt : treeSize ((u111 ▲ u112) ▲ u12 ▲ u2) < n := by
                        have := treeSize_pos f2; have := treeSize_pos a
                        simp only [treeSize] at hn ⊢; omega
                      have h' := ih _ hlt _ _ rfl hdead h3
                      rw [headDeadSF_arg0_of_ge3 (headDeadSF_spineLen_ge3 _ h')]
                      exact h'
        | app f111 f112 =>
          cases hs with
          | appR _ _ => exact h
          | appL _ h1 =>
            have hlt : treeSize ((f111 ▲ f112) ▲ f12 ▲ f2) < n := by
              have := treeSize_pos a
              simp only [treeSize] at hn ⊢; omega
            have h' := ih _ hlt _ _ rfl h h1
            rw [headDeadSF_app_of_ge3 (headDeadSF_spineLen_ge3 _ h')]
            exact h'

theorem headDeadSF_preserves {t u : TreeTerm} (h : headDeadSF t = true) (hs : StepSF t u) :
    headDeadSF u = true :=
  headDeadSF_preserves_sz (treeSize t) t u rfl h hs

theorem stepSFSN_leaf_dead {y z : TreeTerm} (hy : StepSFSN y) (hz : StepSFSN z) :
    StepSFSN (Δ ▲ Δ ▲ y ▲ z) := by
  induction hy generalizing z with
  | intro y _ ihy =>
    induction hz with
    | intro z haccZ ihz =>
      refine Acc.intro (Δ ▲ Δ ▲ y ▲ z) fun u hu => ?_
      cases hu with
      | appR _ hz' => exact ihz _ hz'
      | appL _ h1 =>
        cases h1 with
        | appR _ hy' => exact ihy _ hy' (Acc.intro z haccZ)
        | appL _ h2 =>
          cases h2 with
          | appL _ h3 => cases h3
          | appR _ h3 => cases h3

theorem stepSFSN_app_of_headDeadSF {f a : TreeTerm} (hd : headDeadSF f = true)
    (hf : StepSFSN f) (ha : StepSFSN a) : StepSFSN (f ▲ a) := by
  induction hf generalizing a with
  | intro f _ ihf =>
    induction ha with
    | intro a haccA iha =>
      refine Acc.intro (f ▲ a) fun u hu => ?_
      have hsp := headDeadSF_spineLen_ge3 f hd
      generalize heq : f ▲ a = s at hu
      cases hu with
      | stem _ _ _ =>
        injection heq with h1 _; rw [h1] at hsp; simp [spineLen] at hsp
      | fork _ _ _ _ =>
        injection heq with h1 _; rw [h1] at hsp; simp [spineLen] at hsp
      | appL _ hf' =>
        injection heq with h1 h2; subst h2; rw [← h1] at hf'
        exact ihf _ hf' (headDeadSF_preserves hd hf') (Acc.intro a haccA)
      | appR _ ha' =>
        injection heq with h1 h2; rw [← h2] at ha'; rw [← h1]
        exact iha _ ha'

theorem stepSFSN_arg0_of_headDeadSF {u y z : TreeTerm} (hd : headDeadSF u = true)
    (hu : StepSFSN u) (hy : StepSFSN y) (hz : StepSFSN z) :
    StepSFSN (Δ ▲ u ▲ y ▲ z) := by
  induction hu generalizing y z with
  | intro u _ ihu =>
    induction hy generalizing z with
    | intro y haccY ihy =>
      induction hz with
      | intro z haccZ ihz =>
        refine Acc.intro (Δ ▲ u ▲ y ▲ z) fun v hv => ?_
        have hsp := headDeadSF_spineLen_ge3 u hd
        generalize heq : Δ ▲ u ▲ y ▲ z = s at hv
        cases hv with
        | stem _ _ _ =>
          injection heq with h1 _; injection h1 with h2 _; injection h2 with _ h3
          rw [h3] at hsp; simp [spineLen] at hsp
        | fork _ _ _ _ =>
          injection heq with h1 _; injection h1 with h2 _; injection h2 with _ h3
          rw [h3] at hsp; simp [spineLen] at hsp
        | appR _ hz' =>
          injection heq with h1 h2; rw [← h2] at hz'; rw [← h1]
          exact ihz _ hz'
        | appL _ h1 =>
          injection heq with h1' h2'; subst h2'; rw [← h1'] at h1
          cases h1 with
          | appR _ hy' => exact ihy _ hy' (Acc.intro z haccZ)
          | appL _ h2 =>
            cases h2 with
            | appL _ h3 => cases h3
            | appR _ hu' =>
              exact ihu _ hu' (headDeadSF_preserves hd hu') (Acc.intro y haccY) (Acc.intro z haccZ)

/-- One-step `StepSF` reduction strictly inside a `HeadCtx`. -/
inductive HeadCtxStepSF : HeadCtx → HeadCtx → Prop
  | appL_ctx {C C' : HeadCtx} (a : TreeTerm) : HeadCtxStepSF C C' → HeadCtxStepSF (.appL C a) (.appL C' a)
  | appL_arg (C : HeadCtx) {a a' : TreeTerm} : StepSF a a' → HeadCtxStepSF (.appL C a) (.appL C a')
  | arg0_ctx {C C' : HeadCtx} (y z : TreeTerm) : HeadCtxStepSF C C' → HeadCtxStepSF (.arg0 C y z) (.arg0 C' y z)
  | arg0_y (C : HeadCtx) {y y' : TreeTerm} (z : TreeTerm) : StepSF y y' → HeadCtxStepSF (.arg0 C y z) (.arg0 C y' z)
  | arg0_z (C : HeadCtx) (y : TreeTerm) {z z' : TreeTerm} : StepSF z z' → HeadCtxStepSF (.arg0 C y z) (.arg0 C y z')

theorem headCtx_stepSF_lift {C C' : HeadCtx} (h : HeadCtxStepSF C C') (t : TreeTerm) :
    StepSF (C.plug t) (C'.plug t) := by
  induction h with
  | appL_ctx a _ ih => exact .appL a ih
  | appL_arg C ha => exact .appR (C.plug t) ha
  | arg0_ctx y z _ ih => exact .appL z (.appL y (.appR Δ ih))
  | arg0_y C z hy => exact .appL z (.appR (Δ ▲ C.plug t) hy)
  | arg0_z C y hz => exact .appR (Δ ▲ C.plug t ▲ y) hz

theorem headCtx_plug_stepSF {C : HeadCtx} {r r' : TreeTerm} (h : StepSF r r') :
    StepSF (C.plug r) (C.plug r') := by
  induction C with
  | hole => exact h
  | appL C a ih => exact .appL a ih
  | arg0 C y z ih => exact .appL z (.appL y (.appR Δ ih))

theorem headCtx_plug_stepSF_inv (C : HeadCtx) {r u : TreeTerm} (hr : spineLen r ≥ 3)
    (hs : StepSF (C.plug r) u) :
    (∃ r', StepSF r r' ∧ u = C.plug r') ∨ (∃ C', HeadCtxStepSF C C' ∧ u = C'.plug r) := by
  induction C generalizing u with
  | hole => exact Or.inl ⟨u, hs, rfl⟩
  | appL C a ih =>
    have hsp : spineLen (C.plug r) ≥ 3 := headCtx_plug_spineLen_ge3 C hr
    simp only [HeadCtx.plug] at hs
    generalize heq : C.plug r ▲ a = t at hs
    cases hs with
    | stem _ _ _ =>
      injection heq with h1 _; rw [h1] at hsp; simp [spineLen] at hsp
    | fork _ _ _ _ =>
      injection heq with h1 _; rw [h1] at hsp; simp [spineLen] at hsp
    | appL _ h1 =>
      injection heq with h1' h2'; subst h2'; rw [← h1'] at h1
      rcases ih h1 with ⟨r', hr', hu⟩ | ⟨C', hC', hu⟩
      · exact Or.inl ⟨r', hr', by rw [hu]; rfl⟩
      · exact Or.inr ⟨.appL C' a, .appL_ctx a hC', by rw [hu]; rfl⟩
    | appR _ h1 =>
      injection heq with h1' h2'; rw [← h2'] at h1; rw [← h1']
      exact Or.inr ⟨.appL C _, .appL_arg C h1, rfl⟩
  | arg0 C y z ih =>
    have hsp : spineLen (C.plug r) ≥ 3 := headCtx_plug_spineLen_ge3 C hr
    simp only [HeadCtx.plug] at hs
    generalize heq : Δ ▲ C.plug r ▲ y ▲ z = t at hs
    cases hs with
    | stem _ _ _ =>
      injection heq with h1 _; injection h1 with h2 _; injection h2 with _ h3
      rw [h3] at hsp; simp [spineLen] at hsp
    | fork _ _ _ _ =>
      injection heq with h1 _; injection h1 with h2 _; injection h2 with _ h3
      rw [h3] at hsp; simp [spineLen] at hsp
    | appR _ hz =>
      injection heq with h1 h2; rw [← h2] at hz; rw [← h1]
      exact Or.inr ⟨.arg0 C y _, .arg0_z C y hz, rfl⟩
    | appL _ h1 =>
      injection heq with h1' h2'; subst h2'; rw [← h1'] at h1
      cases h1 with
      | appR _ hy => exact Or.inr ⟨.arg0 C _ z, .arg0_y C z hy, rfl⟩
      | appL _ h2 =>
        cases h2 with
        | appL _ h3 => cases h3
        | appR _ h3 =>
          rcases ih h3 with ⟨r', hr', hu⟩ | ⟨C', hC', hu⟩
          · exact Or.inl ⟨r', hr', by rw [hu]; rfl⟩
          · exact Or.inr ⟨.arg0 C' y z, .arg0_ctx y z hC', by rw [hu]; rfl⟩

theorem stepSFSN_headCtx_stem {C : HeadCtx} {x y z : TreeTerm}
    (hres : StepSFSN (C.plug ((y ▲ z) ▲ (x ▲ z)))) :
    StepSFSN (C.plug (Δ ▲ (Δ ▲ x) ▲ y ▲ z)) := by
  have hplus := stepSFSN_to_accPlus hres
  generalize heq : C.plug ((y ▲ z) ▲ (x ▲ z)) = res at hplus
  induction hplus generalizing C x y z with
  | intro res _ ihRes =>
    subst heq
    refine Acc.intro (C.plug (Δ ▲ (Δ ▲ x) ▲ y ▲ z)) fun u hu => ?_
    have hsp : spineLen (Δ ▲ (Δ ▲ x) ▲ y ▲ z) ≥ 3 := by simp [spineLen]
    rcases headCtx_plug_stepSF_inv C hsp hu with ⟨r', hr', rfl⟩ | ⟨C', hC', rfl⟩
    · cases hr' with
      | stem _ _ _ => exact hres
      | @appR _ _ z' hz' =>
        have hs1 : StepSF (C.plug ((y ▲ z) ▲ (x ▲ z))) (C.plug ((y ▲ z') ▲ (x ▲ z))) :=
          headCtx_plug_stepSF (.appL (x ▲ z) (.appR y hz'))
        have hs2 : StepSF (C.plug ((y ▲ z') ▲ (x ▲ z))) (C.plug ((y ▲ z') ▲ (x ▲ z'))) :=
          headCtx_plug_stepSF (.appR (y ▲ z') (.appR x hz'))
        exact ihRes _ (.step hs1 (.single hs2)) ((hres.inv hs1).inv hs2) rfl
      | appL _ h1 =>
        cases h1 with
        | appR _ hy' =>
          have hs := headCtx_plug_stepSF (C := C) (.appL (x ▲ z) (.appL z hy'))
          exact ihRes _ (.single hs) (hres.inv hs) rfl
        | appL _ h2 =>
          cases h2 with
          | appL _ h3 => cases h3
          | appR _ h3 =>
            cases h3 with
            | appL _ h4 => cases h4
            | appR _ hx' =>
              have hs := headCtx_plug_stepSF (C := C) (.appR (y ▲ z) (.appL z hx'))
              exact ihRes _ (.single hs) (hres.inv hs) rfl
    · have hs := headCtx_stepSF_lift hC' ((y ▲ z) ▲ (x ▲ z))
      exact ihRes _ (.single hs) (hres.inv hs) rfl

theorem stepSFSN_headCtx_fork {C : HeadCtx} {w x y z : TreeTerm}
    (hres : StepSFSN (C.plug (z ▲ w ▲ x))) (hy : StepSFSN y) :
    StepSFSN (C.plug (Δ ▲ (Δ ▲ w ▲ x) ▲ y ▲ z)) := by
  generalize heq : C.plug (z ▲ w ▲ x) = res at hres
  induction hres generalizing C w x y z with
  | intro res haccRes ihRes =>
    subst heq
    induction hy with
    | intro y haccY ihY =>
      refine Acc.intro (C.plug (Δ ▲ (Δ ▲ w ▲ x) ▲ y ▲ z)) fun u hu => ?_
      have hsp : spineLen (Δ ▲ (Δ ▲ w ▲ x) ▲ y ▲ z) ≥ 3 := by simp [spineLen]
      rcases headCtx_plug_stepSF_inv C hsp hu with ⟨r', hr', rfl⟩ | ⟨C', hC', rfl⟩
      · cases hr' with
        | fork _ _ _ _ => exact Acc.intro (C.plug (z ▲ w ▲ x)) haccRes
        | appR _ hz' =>
          exact ihRes _ (headCtx_plug_stepSF (.appL x (.appL w hz'))) (Acc.intro y haccY) rfl
        | appL _ h1 =>
          cases h1 with
          | appR _ hy' => exact ihY _ hy'
          | appL _ h2 =>
            cases h2 with
            | appL _ h3 => cases h3
            | appR _ h3 =>
              cases h3 with
              | appR _ hx' =>
                exact ihRes _ (headCtx_plug_stepSF (.appR (z ▲ w) hx')) (Acc.intro y haccY) rfl
              | appL _ h4 =>
                cases h4 with
                | appL _ h5 => cases h5
                | appR _ hw' =>
                  exact ihRes _ (headCtx_plug_stepSF (.appL x (.appR z hw'))) (Acc.intro y haccY) rfl
      · exact ihRes _ (headCtx_stepSF_lift hC' (z ▲ w ▲ x)) (Acc.intro y haccY) rfl

def headPerpStepSF? : TreeTerm → Option (TreeTerm × Option TreeTerm)
  | .node => none
  | .app .node _ => none
  | .app (.app .node _) _ => none
  | .app (.app (.app .node .node) _) _ => none
  | .app (.app (.app .node (.app .node x)) y) z => some ((y ▲ z) ▲ (x ▲ z), none)
  | .app (.app (.app .node (.app (.app .node w) x)) y) z => some (z ▲ w ▲ x, some y)
  | .app (.app (.app .node u) y) z =>
    match headPerpStepSF? u with
    | some (u', er) => some (Δ ▲ u' ▲ y ▲ z, er)
    | none => none
  | .app f a =>
    match headPerpStepSF? f with
    | some (f', er) => some (f' ▲ a, er)
    | none => none

theorem headPerpStepSF?_sound_sz : ∀ (n : Nat) (C : HeadCtx) (t t' : TreeTerm) (er : Option TreeTerm),
    treeSize t = n → headPerpStepSF? t = some (t', er) →
    StepSFSN (C.plug t') → (∀ e, er = some e → StepSFSN e) → StepSFSN (C.plug t) := by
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
          | node => cases h
          | app u1 u2 =>
            cases u1 with
            | node =>
              simp only [headPerpStepSF?, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact stepSFSN_headCtx_stem ht'
            | app u11 u12 =>
              cases u11 with
              | node =>
                simp only [headPerpStepSF?, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                exact stepSFSN_headCtx_fork ht' (her f2 rfl)
              | app u111 u112 =>
                simp only [headPerpStepSF?] at h
                cases hsub : headPerpStepSF? ((u111 ▲ u112) ▲ u12 ▲ u2) with
                | none => rw [hsub] at h; cases h
                | some p =>
                  rw [hsub] at h; rcases p with ⟨u', er'⟩
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have hlt : treeSize ((u111 ▲ u112) ▲ u12 ▲ u2) < n := by
                    have := treeSize_pos f2; have := treeSize_pos a
                    simp only [treeSize] at hn ⊢; omega
                  have ht'' : StepSFSN ((HeadCtx.comp C (.arg0 .hole f2 a)).plug u') := by
                    rw [HeadCtx.comp_plug]; exact ht'
                  have hres := ih _ hlt (HeadCtx.comp C (.arg0 .hole f2 a)) _ u' er' rfl hsub ht'' her
                  rw [HeadCtx.comp_plug] at hres
                  exact hres
        | app f111 f112 =>
          simp only [headPerpStepSF?] at h
          cases hsub : headPerpStepSF? ((f111 ▲ f112) ▲ f12 ▲ f2) with
          | none => rw [hsub] at h; cases h
          | some p =>
            rw [hsub] at h; rcases p with ⟨f', er'⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hlt : treeSize ((f111 ▲ f112) ▲ f12 ▲ f2) < n := by
              have := treeSize_pos a
              simp only [treeSize] at hn ⊢; omega
            have ht'' : StepSFSN ((HeadCtx.comp C (.appL .hole a)).plug f') := by
              rw [HeadCtx.comp_plug]; exact ht'
            have hres := ih _ hlt (HeadCtx.comp C (.appL .hole a)) _ f' er' rfl hsub ht'' her
            rw [HeadCtx.comp_plug] at hres
            exact hres

/-- Perpetual Strong Normalization checker for `{stem, fork}` (`StepSF`)! -/
def snPerpSF : Nat → TreeTerm → Bool
  | 0, _ => false
  | _, .node => true
  | k + 1, .app .node x => snPerpSF k x
  | k + 1, .app (.app .node w) x => snPerpSF k w && snPerpSF k x
  | k + 1, .app (.app (.app .node .node) y) z => snPerpSF k y && snPerpSF k z
  | k + 1, t =>
    match headPerpStepSF? t with
    | some (t', none) => snPerpSF k t'
    | some (t', some e) => snPerpSF k e && snPerpSF k t'
    | none =>
      match t with
      | .app (.app (.app .node u) y) z =>
        headDeadSF u && snPerpSF k u && snPerpSF k y && snPerpSF k z
      | .app f a =>
        headDeadSF f && snPerpSF k f && snPerpSF k a
      | _ => false

theorem snPerpSF_sound : ∀ (k : Nat) (t : TreeTerm), snPerpSF k t = true → StepSFSN t := by
  intro k
  induction k with
  | zero => intro t h; cases h
  | succ k ih =>
    intro t h
    cases t with
    | node => exact stepSFSN_node
    | app f a =>
      cases f with
      | node =>
        simp only [snPerpSF] at h
        exact stepSFSN_stem (ih a h)
      | app f1 f2 =>
        cases f1 with
        | node =>
          simp only [snPerpSF, Bool.and_eq_true] at h
          exact stepSFSN_fork (ih f2 h.1) (ih a h.2)
        | app f11 f12 =>
          cases f11 with
          | node =>
            cases f12 with
            | node =>
              simp only [snPerpSF, Bool.and_eq_true] at h
              exact stepSFSN_leaf_dead (ih f2 h.1) (ih a h.2)
            | app u1 u2 =>
              simp only [snPerpSF] at h
              cases hs : headPerpStepSF? (Δ ▲ (u1 ▲ u2) ▲ f2 ▲ a) with
              | some p =>
                rw [hs] at h; rcases p with ⟨t', er⟩
                cases er with
                | none =>
                  exact headPerpStepSF?_sound_sz _ .hole _ t' none rfl hs (ih t' h) (fun _ hc => by cases hc)
                | some e =>
                  rw [Bool.and_eq_true] at h
                  refine headPerpStepSF?_sound_sz _ .hole _ t' (some e) rfl hs (ih t' h.2) ?_
                  intro e' he'; simp only [Option.some.injEq] at he'; subst he'; exact ih e h.1
              | none =>
                rw [hs] at h
                simp only [Bool.and_eq_true] at h
                exact stepSFSN_arg0_of_headDeadSF h.1.1.1 (ih _ h.1.1.2) (ih _ h.1.2) (ih _ h.2)
          | app f111 f112 =>
            simp only [snPerpSF] at h
            cases hs : headPerpStepSF? (((f111 ▲ f112) ▲ f12 ▲ f2) ▲ a) with
            | some p =>
              rw [hs] at h; rcases p with ⟨t', er⟩
              cases er with
              | none =>
                exact headPerpStepSF?_sound_sz _ .hole _ t' none rfl hs (ih t' h) (fun _ hc => by cases hc)
              | some e =>
                rw [Bool.and_eq_true] at h
                refine headPerpStepSF?_sound_sz _ .hole _ t' (some e) rfl hs (ih t' h.2) ?_
                intro e' he'; simp only [Option.some.injEq] at he'; subst he'; exact ih e h.1
            | none =>
              rw [hs] at h
              simp only [Bool.and_eq_true] at h
              exact stepSFSN_app_of_headDeadSF h.1.1 (ih _ h.1.2) (ih _ h.2)

theorem omega11_a_SF_SN_check : snPerpSF 50 omega11_a = true := by decide +kernel
theorem omega11_b_SF_SN_check : snPerpSF 50 omega11_b = true := by decide +kernel
theorem omega11_c_SF_SN_check : snPerpSF 50 omega11_c = true := by decide +kernel
theorem omega11_d_SF_SN_check : snPerpSF 50 omega11_d = true := by decide +kernel

theorem omega11_a_SF_SN : StepSFSN omega11_a := snPerpSF_sound 50 omega11_a omega11_a_SF_SN_check
theorem omega11_b_SF_SN : StepSFSN omega11_b := snPerpSF_sound 50 omega11_b omega11_b_SF_SN_check
theorem omega11_c_SF_SN : StepSFSN omega11_c := snPerpSF_sound 50 omega11_c omega11_c_SF_SN_check
theorem omega11_d_SF_SN : StepSFSN omega11_d := snPerpSF_sound 50 omega11_d omega11_d_SF_SN_check

/-- Every closed `TreeTerm` of `treeSize ≤ 11` (evaluated count: 23,714) is Strongly Normalizing
under `{stem, fork}`. -/
theorem stepSF_le_11_SN {t : TreeTerm} (hsz : treeSize t ≤ 11) : StepSFSN t := by
  if h11 : treeSize t = 11 then
    if ha : t = omega11_a then subst ha; exact omega11_a_SF_SN
    else if hb : t = omega11_b then subst hb; exact omega11_b_SF_SN
    else if hc : t = omega11_c then subst hc; exact omega11_c_SF_SN
    else if hd : t = omega11_d then subst hd; exact omega11_d_SF_SN
    else exact treeSN_to_stepSFSN (tree_sz11_other_SN h11 ⟨ha, hb, hc, hd⟩)
  else
    exact treeSN_to_stepSFSN (tree_le_10_SN (by omega))

/-! ### Minimal 12-Node `{stem, fork}` Diverging Witness (`sf12`) -/

/-- Minimal 12-node `{stem, fork}` diverging term:
`sf12 := Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ Δ)))) ▲ (Δ ▲ (Δ ▲ Δ)) ▲ (Δ ▲ (Δ ▲ Δ))`. -/
def sf12 : TreeTerm :=
  Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ Δ)))) ▲ (Δ ▲ (Δ ▲ Δ)) ▲ (Δ ▲ (Δ ▲ Δ))

theorem sf12_size : treeSize sf12 = 12 := rfl

/-- Simultaneous stem/fork reduction step for `StepSF` (only soundness `StepsSF t (treedevSF t)`
is proved here, not a triangle lemma). -/
def treedevSF : TreeTerm → TreeTerm
  | .node => .node
  | .app (.app (.app .node (.app .node x)) y) z =>
    let x' := treedevSF x
    let y' := treedevSF y
    let z' := treedevSF z
    (y' ▲ z') ▲ (x' ▲ z')
  | .app (.app (.app .node (.app (.app .node w) x)) _) z =>
    let w' := treedevSF w
    let x' := treedevSF x
    let z' := treedevSF z
    (z' ▲ w') ▲ x'
  | .app f a => treedevSF f ▲ treedevSF a

def treedevSFN : Nat → TreeTerm → TreeTerm
  | 0, t => t
  | n + 1, t => treedevSFN n (treedevSF t)

theorem stepsSF_trans {a b c : TreeTerm} (h1 : StepsSF a b) (h2 : StepsSF b c) : StepsSF a c := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact .step hs (ih h2)

theorem stepsSF_appL {f f' : TreeTerm} (a : TreeTerm) (h : StepsSF f f') :
    StepsSF (f ▲ a) (f' ▲ a) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.appL a hs) ih

theorem stepsSF_appR (f : TreeTerm) {a a' : TreeTerm} (h : StepsSF a a') :
    StepsSF (f ▲ a) (f ▲ a') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.appR f hs) ih

theorem stepsSF_app {f f' a a' : TreeTerm} (hf : StepsSF f f') (ha : StepsSF a a') :
    StepsSF (f ▲ a) (f' ▲ a') :=
  stepsSF_trans (stepsSF_appL a hf) (stepsSF_appR f' ha)

theorem stepsSF_treedevSF_sz : ∀ (n : Nat) (t : TreeTerm), treeSize t = n → StepsSF t (treedevSF t) := by
  intro n
  refine Nat.strongRecOn n fun n ih => ?_
  intro t hn
  cases t with
  | node => exact .refl Δ
  | app f a =>
    have ha_lt : treeSize a < n := by have := treeSize_pos f; simp only [treeSize] at hn ⊢; omega
    have hf_lt : treeSize f < n := by have := treeSize_pos a; simp only [treeSize] at hn ⊢; omega
    cases f with
    | node => exact stepsSF_appR Δ (ih _ ha_lt a rfl)
    | app f1 f2 =>
      cases f1 with
      | node =>
        exact stepsSF_app (ih _ hf_lt _ rfl) (ih _ ha_lt a rfl)
      | app f11 f12 =>
        cases f11 with
        | app _ _ => exact stepsSF_app (ih _ hf_lt _ rfl) (ih _ ha_lt a rfl)
        | node =>
          cases f12 with
          | node => exact stepsSF_app (ih _ hf_lt _ rfl) (ih _ ha_lt a rfl)
          | app u1 u2 =>
            cases u1 with
            | node =>
              have hu2 : treeSize u2 < n := by
                have := treeSize_pos f2; have := treeSize_pos a; simp only [treeSize] at hn ⊢; omega
              have hf2 : treeSize f2 < n := by
                have := treeSize_pos u2; have := treeSize_pos a; simp only [treeSize] at hn ⊢; omega
              have hx := ih _ hu2 u2 rfl
              have hy := ih _ hf2 f2 rfl
              have hz := ih _ ha_lt a rfl
              have h1 : StepsSF (Δ ▲ (Δ ▲ u2) ▲ f2 ▲ a) (Δ ▲ (Δ ▲ treedevSF u2) ▲ treedevSF f2 ▲ treedevSF a) :=
                stepsSF_app (stepsSF_app (stepsSF_appR Δ (stepsSF_appR Δ hx)) hy) hz
              exact stepsSF_trans h1 (.step (.stem _ _ _) (.refl _))
            | app u11 u12 =>
              cases u11 with
              | node =>
                have hu12 : treeSize u12 < n := by
                  have := treeSize_pos u2; have := treeSize_pos f2; have := treeSize_pos a
                  simp only [treeSize] at hn ⊢; omega
                have hu2 : treeSize u2 < n := by
                  have := treeSize_pos u12; have := treeSize_pos f2; have := treeSize_pos a
                  simp only [treeSize] at hn ⊢; omega
                have hw := ih _ hu12 u12 rfl
                have hx := ih _ hu2 u2 rfl
                have hz := ih _ ha_lt a rfl
                have h1 : StepsSF (Δ ▲ (Δ ▲ u12 ▲ u2) ▲ f2 ▲ a)
                    (Δ ▲ (Δ ▲ treedevSF u12 ▲ treedevSF u2) ▲ f2 ▲ treedevSF a) :=
                  stepsSF_app (stepsSF_appL f2 (stepsSF_appR Δ (stepsSF_app (stepsSF_appR Δ hw) hx))) hz
                exact stepsSF_trans h1 (.step (.fork _ _ _ _) (.refl _))
              | app _ _ => exact stepsSF_app (ih _ hf_lt _ rfl) (ih _ ha_lt a rfl)

theorem stepsSF_treedevSFN (k : Nat) (t : TreeTerm) : StepsSF t (treedevSFN k t) := by
  induction k generalizing t with
  | zero => exact .refl t
  | succ k ih => exact stepsSF_trans (stepsSF_treedevSF_sz _ t rfl) (ih (treedevSF t))

theorem stepSFSN_of_stepsSF {t u : TreeTerm} (h : StepSFSN t) (hs : StepsSF t u) : StepSFSN u := by
  induction hs with
  | refl => exact h
  | step h1 _ ih => exact ih (h.inv h1)

theorem stepSFSN_appL {f a : TreeTerm} (h : StepSFSN (f ▲ a)) : StepSFSN f := by
  generalize heq : f ▲ a = t at h
  induction h generalizing f a with
  | intro t _ ih =>
    subst heq
    exact Acc.intro f fun f' hf' => ih (f' ▲ a) (.appL a hf') rfl

/-- Boolean subterm check `containsTerm needle hay` (structurally recursive for `decide +kernel`). -/
def containsTerm (needle : TreeTerm) : TreeTerm → Bool
  | .node => .node == needle
  | .app f a => ((f ▲ a) == needle) || containsTerm needle f || containsTerm needle a

theorem stepSFSN_of_contains {s t : TreeTerm} (ht : StepSFSN t) (hc : containsTerm s t = true) :
    StepSFSN s := by
  induction t with
  | node =>
    simp only [containsTerm, beq_iff_eq] at hc
    subst hc; exact ht
  | app f a ihf iha =>
    simp only [containsTerm, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with (heq | hf) | ha
    · subst heq; exact ht
    · exact ihf (stepSFSN_appL ht) hf
    · exact iha (stepSFSN_appR ht) ha

theorem sf12_reaches_s22 : containsTerm s22 (treedevSFN 16 sf12) = true := by decide +kernel

/-- **`sf12_not_SF_SN`**: `sf12` (12 nodes) diverges under `{stem, fork}` (zero `leaf` rules). -/
theorem sf12_not_SF_SN : ¬ StepSFSN sf12 := by
  intro hsn
  have h16 : StepSFSN (treedevSFN 16 sf12) := stepSFSN_of_stepsSF hsn (stepsSF_treedevSFN 16 sf12)
  exact s22_not_SF_SN (stepSFSN_of_contains h16 sf12_reaches_s22)

/-- **Exact Minimal `{stem, fork}` Divergence Threshold (`stepSF_divergence_threshold_12`)**:
every closed `TreeTerm` of `treeSize ≤ 11` (evaluated count: 23,714) is strongly normalizing
under `{stem, fork}`, while `sf12` of size `12` diverges. -/
theorem stepSF_divergence_threshold_12 :
    (∀ t, treeSize t ≤ 11 → StepSFSN t) ∧ (∃ t, treeSize t = 12 ∧ ¬ StepSFSN t) :=
  ⟨fun _ h => stepSF_le_11_SN h, ⟨sf12, sf12_size, sf12_not_SF_SN⟩⟩

/-- **Divergence of `omega11_a` Requires Both `stem` and `leaf` (`omega11_a_div_needs_leaf`)**:
`omega11_a` diverges in full `{leaf, stem, fork}`, yet is strongly normalizing in both
`{leaf, fork}` (`StepLF`) and `{stem, fork}` (`StepSF`; fork-free `StepLS` is proved in
`Ski/SFTreeThresholds.lean`, and kernel-free SN holds for all four 11-node trees and Jay's `ω ω`). -/
theorem omega11_a_div_needs_leaf :
    ¬ TreeWN omega11_a ∧ Acc (fun u t => StepLF t u) omega11_a ∧ StepSFSN omega11_a :=
  ⟨omega11_a_not_WN, stepLF_SN omega11_a, omega11_a_SF_SN⟩

/-- **Combined Headline Summary (`treeAtlas2_summary`)**:
1. Exact 3-class `TreeConv` partition of all 4 diverging 11-node trees,
2. Barry Jay's 24-node `ω ω` (`TreeStepsPlus omega24 omega24`, `¬ TreeSN`, `¬ TreeWN`),
3. Minimal closed-term identity combinator size 5 (`I_t`, Jay pp. 29, 42),
4. Exact minimal `{stem, fork}` divergence threshold 12 (`sf12`),
5. `omega11_a` diverges in full `TreeStep` yet is SN in both `StepLF` and `StepSF`. -/
theorem treeAtlas2_summary :
    (¬ TreeConv omega11_a omega11_b ∧ ¬ TreeConv omega11_a omega11_c ∧
      ¬ TreeConv omega11_b omega11_c ∧ TreeConv omega11_d omega11_c) ∧
    (TreeStepsPlus omega24 omega24 ∧ ¬ TreeSN omega24 ∧ ¬ TreeWN omega24) ∧
    ((∀ t, treeSize t ≤ 4 → ¬ (∀ x, TreeConv (t ▲ x) x)) ∧
      (∃ t, treeSize t = 5 ∧ ∀ x, TreeConv (t ▲ x) x)) ∧
    ((∀ t, treeSize t ≤ 11 → StepSFSN t) ∧ (∃ t, treeSize t = 12 ∧ ¬ StepSFSN t)) ∧
    (¬ TreeWN omega11_a ∧ Acc (fun u t => StepLF t u) omega11_a ∧ StepSFSN omega11_a) :=
  ⟨tree_sz11_div_exact_three_classes, ⟨omega24_pure_cycle, omega24_not_SN, omega24_not_WN⟩,
   min_identity_size_5, stepSF_divergence_threshold_12, omega11_a_div_needs_leaf⟩

end StepSFThreshold

end TreeAtlas2
