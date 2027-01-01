import Ski.TreeAtlas2
import Ski.SFBasis
import Ski.HnfS

/-!
# Complete 3-Rule Subcalculus Threshold Table of Tree Calculus (`11 / 12 / 12 / ∞`) & Exact Minimal Divergence Threshold of `{S, F}` (`N_{S,F} = 7`)

Building on Barry Jay's Tree Calculus and `{S, F}` Calculus (`Ski/SFReify.lean`,
`Ski/SFConfluence.lean`, `Ski/TreeCalc.lean`, `Ski/TreeIntensional.lean`,
`Ski/TreeDynamics.lean`, `Ski/TreeAtlas.lean`, and `Ski/TreeAtlas2.lean`; see Barry Jay's Coq
formalizations at `https://github.com/barry-jay-personal/tree-calculus` for B. Jay,
*Reflective Programs in Tree Calculus* (2020–2021), as well as
`https://github.com/Barry-Jay/Tree-calculus` (2019) and `https://github.com/Barry-Jay/SF` (2015)),
and `Ski/HnfS.lean`, this module completes the 3-rule subcalculus threshold table of Tree
Calculus and determines the minimal divergence threshold of `{S, F}`, all strictly constructive
(`{propext, Quot.sound}` only, zero `Classical.choice`, zero `native_decide`). In Part 1,
`treeSize` counts **nodes**; in Part 2, `sfSize` counts **atoms** (`S` and `F`).

## Part 1 — Strict Triple-Rule Cooperation & Exact `{leaf, stem}` (`StepLS`) Divergence Threshold (`N_LS = 12`)
- **`all_sz11_div_strict_triple_cooperation`**: all 4 minimal diverging 11-node trees
  (`omega11_a`, `omega11_b`, `omega11_c`, `omega11_d`) diverge in full `{leaf, stem, fork}`
  (`¬ TreeWN`), yet every one of them is **Strongly Normalizing in all three 2-rule subcalculi**
  (`StepLF`, `StepSF`, and `StepLS`). Every single rule of Tree Calculus is strictly required for
  minimal 11-node divergence.
- **`stepLS_le_11_SN`**: combining `treeSN_to_stepLSSN` with `snFuelLS 15` on `omega11_a/b/c/d`,
  every closed `TreeTerm` of `treeSize ≤ 11` (evaluated count: 23,714 trees) is strongly
  normalizing under `{leaf, stem}`.
- **Parametric Tower Divergence in `{leaf, stem}`**:
  With `H_ls := Δ ▲ (Δ ▲ (Δ ▲ Δ)) ▲ (Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ Δ)))))`,
  `F_ls x := Δ ▲ (Δ ▲ (Δ ▲ Δ)) ▲ (Δ ▲ Δ ▲ x)`, and
  `base_ls := Δ ▲ Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ Δ)) ▲ H_ls)`,
  we prove the exact inductive recurrence
  `H_ls ▲ (F_ls^[n + 1] base_ls) →⁺_LS (H_ls ▲ (F_ls^[n + 2] base_ls)) ▲ (Δ ▲ Δ ▲ F_ls^[n + 2] base_ls)`
  → **`H_ls_F_not_LS_SN`** (`∀ n, ¬ StepLSSN (H_ls ▲ (F_ls^[n + 1] base_ls))`).
- **`ls12_c := Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ Δ) ▲ Δ) ▲ (Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ Δ))))`** (12 nodes):
  reduces via 12 `devLS` steps to a term containing `H_ls ▲ (F_ls base_ls)` → **`ls12_c_not_LS_SN`**.
- **`stepLS_divergence_threshold_12`** & **`tree_three_rule_phase_table`**: completes the exact
  3-rule subcalculus divergence threshold table of Tree Calculus:
  - `{leaf, stem, fork}` (`TreeStep`): **11 nodes**
  - `{stem, fork}` (`StepSF`): **12 nodes**
  - `{leaf, stem}` (`StepLS`): **12 nodes**
  - `{leaf, fork}` (`StepLF`): **∞** (unconditionally SN).

## Part 2 — Exact Minimal Divergence Threshold of Barry Jay's `{S, F}` Calculus (`N_{S,F} = 7`)
- **`sf_le_6_SN`**: kernel-verified across all closed `SFTerm`s of `sfSize t ≤ 6` (evaluated
  count: 3,238 terms; every term of `sfSize ≤ 6` is **Strongly Normalizing** in `≤ 5` `SFStep`
  steps).
- **`sf7 := .S ⋆ .S ⋆ .S ⋆ (.S ⋆ .S) ⋆ .S ⋆ .S`** (7 atoms) is the **classical smallest pure-`S`
  term without a normal form** (long known in combinatory logic; cf. Waldmann / our `S`-series),
  not a newly discovered witness. Here it reduces in 8 explicit `SFStep.S` steps to
  `.S ⋆ sf7A ⋆ sf7B`, where `sf7B` is pure `S` with `HnfS.fold (sfToSki sf7B) = 36` (hence
  HNF-less by `HnfS.no_hnf_of_bot`), yielding **`sf7_not_SFWN`** and **`sf7_not_SFSN`**.
- **`sf_divergence_threshold_7`**: combining the new `sf_le_6_SN` bound with the classical 7-atom
  pure-`S` witness `sf7`, **7 atoms** is the exact minimal divergence threshold of `{S, F}` for
  both `SFWN` and `SFSN` — showing that adding `F` (which unlocks `K`, `I`, `B`, `C`, `W`, and
  intensional factorization) does not lower pure `S`'s classical 7-atom non-normalization
  threshold.
-/

set_option autoImplicit false

namespace SFTreeThresholds

open TreeCalc TreeIntensional TreeDynamics TreeAtlas TreeAtlas2 SFReify SFConfluence SFBasis

/-! ## Part 1: Strict Triple-Rule Cooperation & Exact `{leaf, stem}` (`StepLS`) Threshold (`N_LS = 12`) -/

section StepLSThreshold

/-- Strong normalization under `{leaf, stem}` (`StepLS`). -/
def StepLSSN (t : TreeTerm) : Prop := Acc (fun u t => StepLS t u) t

/-- Non-empty multi-step `StepLS` reduction. -/
inductive StepsLSPlus : TreeTerm → TreeTerm → Prop
  | single {t u : TreeTerm} : StepLS t u → StepsLSPlus t u
  | step {t u v : TreeTerm} : StepLS t u → StepsLSPlus u v → StepsLSPlus t v

theorem stepsLSPlus_trans {a b c : TreeTerm} (h1 : StepsLSPlus a b) (h2 : StepsLSPlus b c) :
    StepsLSPlus a c := by
  induction h1 with
  | single hs => exact .step hs h2
  | step hs _ ih => exact .step hs (ih h2)

theorem stepsLS_trans_plus {a b c : TreeTerm} (h1 : StepsLS a b) (h2 : StepsLSPlus b c) :
    StepsLSPlus a c := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact .step hs (ih h2)

theorem stepLSSN_of_stepsLS {t u : TreeTerm} (h : StepLSSN t) (hs : StepsLS t u) : StepLSSN u := by
  induction hs with
  | refl => exact h
  | step h1 _ ih => exact ih (h.inv h1)

theorem stepLSSN_of_stepsLSPlus {t u : TreeTerm} (h : StepLSSN t) (hs : StepsLSPlus t u) :
    StepLSSN u := by
  induction hs with
  | single h1 => exact h.inv h1
  | step h1 _ ih => exact ih (h.inv h1)

theorem stepLSSN_appL {f a : TreeTerm} (h : StepLSSN (f ▲ a)) : StepLSSN f := by
  generalize heq : f ▲ a = t at h
  induction h generalizing f a with
  | intro t _ ih =>
    subst heq
    exact Acc.intro f fun f' hf' => ih (f' ▲ a) (.appL a hf') rfl

theorem stepLSSN_appR {f a : TreeTerm} (h : StepLSSN (f ▲ a)) : StepLSSN a := by
  generalize heq : f ▲ a = t at h
  induction h generalizing f a with
  | intro t _ ih =>
    subst heq
    exact Acc.intro a fun a' ha' => ih (f ▲ a') (.appR f ha') rfl

theorem stepLSSN_of_contains {s t : TreeTerm} (ht : StepLSSN t) (hc : containsTerm s t = true) :
    StepLSSN s := by
  induction t with
  | node =>
    simp only [containsTerm, beq_iff_eq] at hc
    subst hc; exact ht
  | app f a ihf iha =>
    simp only [containsTerm, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with (heq | hf) | ha
    · subst heq; exact ht
    · exact ihf (stepLSSN_appL ht) hf
    · exact iha (stepLSSN_appR ht) ha

/-- Every `TreeSN` term is automatically `StepLSSN` (since `StepLS ⊆ TreeStep`)! -/
theorem treeSN_to_stepLSSN {t : TreeTerm} (h : TreeSN t) : StepLSSN t := by
  induction h with
  | intro t _ ih => exact Acc.intro t fun u hu => ih u (stepLS_to_treeStep hu)

/-- Root 1-step evaluator for `{leaf, stem}` (`StepLS`). -/
def rootStepLS? : TreeTerm → Option TreeTerm
  | .app (.app (.app .node .node) y) _ => some y
  | .app (.app (.app .node (.app .node x)) y) z => some ((y ▲ z) ▲ (x ▲ z))
  | _ => none

/-- Complete list of 1-step `StepLS` reducts of `t`. -/
def allStepsLS : TreeTerm → List TreeTerm
  | .node => []
  | .app f a =>
    (match rootStepLS? (f ▲ a) with | some r => [r] | none => []) ++
    (allStepsLS f).map (· ▲ a) ++
    (allStepsLS a).map (f ▲ ·)

theorem allStepsLS_complete {t u : TreeTerm} (h : StepLS t u) : u ∈ allStepsLS t := by
  induction h with
  | leaf y z => simp [allStepsLS, rootStepLS?]
  | stem x y z => simp [allStepsLS, rootStepLS?]
  | appL a _ ih =>
    simp only [allStepsLS, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨_, ih, rfl⟩)
  | appR f _ ih =>
    simp only [allStepsLS, List.mem_append, List.mem_map]
    exact Or.inr ⟨_, ih, rfl⟩

def snFuelLS : Nat → TreeTerm → Bool
  | 0, t => (allStepsLS t).isEmpty
  | k + 1, t => (allStepsLS t).all (snFuelLS k)

theorem snFuelLS_sound {k : Nat} {t : TreeTerm} (h : snFuelLS k t = true) : StepLSSN t := by
  induction k generalizing t with
  | zero =>
    unfold snFuelLS at h
    refine Acc.intro t fun u hu => ?_
    have hmem := allStepsLS_complete hu
    cases he : allStepsLS t with
    | nil => rw [he] at hmem; cases hmem
    | cons _ _ => rw [he] at h; simp at h
  | succ k ih =>
    unfold snFuelLS at h
    rw [List.all_eq_true] at h
    exact Acc.intro t fun u hu => ih (h u (allStepsLS_complete hu))

theorem omega11_a_LS_SN_check : snFuelLS 15 omega11_a = true := by decide +kernel
theorem omega11_b_LS_SN_check : snFuelLS 15 omega11_b = true := by decide +kernel
theorem omega11_c_LS_SN_check : snFuelLS 15 omega11_c = true := by decide +kernel
theorem omega11_d_LS_SN_check : snFuelLS 15 omega11_d = true := by decide +kernel

theorem omega11_a_LS_SN : StepLSSN omega11_a := snFuelLS_sound omega11_a_LS_SN_check
theorem omega11_b_LS_SN : StepLSSN omega11_b := snFuelLS_sound omega11_b_LS_SN_check
theorem omega11_c_LS_SN : StepLSSN omega11_c := snFuelLS_sound omega11_c_LS_SN_check
theorem omega11_d_LS_SN : StepLSSN omega11_d := snFuelLS_sound omega11_d_LS_SN_check

/-- **Strict Triple-Rule Cooperation for ALL 4 Minimal Diverging Size-11 `Δ`-Terms**:
every single one of `omega11_a`, `omega11_b`, `omega11_c`, `omega11_d` diverges in full
`{leaf, stem, fork}` (`¬ TreeWN`), yet is **Strongly Normalizing in ALL THREE 2-rule subcalculi**
(`StepLF`, `StepSF`, and `StepLS`)! -/
theorem all_sz11_div_strict_triple_cooperation :
    (¬ TreeWN omega11_a ∧ Acc (fun u t => StepLF t u) omega11_a ∧ StepSFSN omega11_a ∧ StepLSSN omega11_a) ∧
    (¬ TreeWN omega11_b ∧ Acc (fun u t => StepLF t u) omega11_b ∧ StepSFSN omega11_b ∧ StepLSSN omega11_b) ∧
    (¬ TreeWN omega11_c ∧ Acc (fun u t => StepLF t u) omega11_c ∧ StepSFSN omega11_c ∧ StepLSSN omega11_c) ∧
    (¬ TreeWN omega11_d ∧ Acc (fun u t => StepLF t u) omega11_d ∧ StepSFSN omega11_d ∧ StepLSSN omega11_d) :=
  ⟨⟨omega11_a_not_WN, stepLF_SN _, omega11_a_SF_SN, omega11_a_LS_SN⟩,
   ⟨omega11_b_not_WN, stepLF_SN _, omega11_b_SF_SN, omega11_b_LS_SN⟩,
   ⟨omega11_c_not_WN, stepLF_SN _, omega11_c_SF_SN, omega11_c_LS_SN⟩,
   ⟨omega11_d_not_WN, stepLF_SN _, omega11_d_SF_SN, omega11_d_LS_SN⟩⟩

/-- Every closed `TreeTerm` of `treeSize ≤ 11` (evaluated count: 23,714) is Strongly Normalizing
under `{leaf, stem}`. -/
theorem stepLS_le_11_SN {t : TreeTerm} (hsz : treeSize t ≤ 11) : StepLSSN t := by
  if h11 : treeSize t = 11 then
    if ha : t = omega11_a then subst ha; exact omega11_a_LS_SN
    else if hb : t = omega11_b then subst hb; exact omega11_b_LS_SN
    else if hc : t = omega11_c then subst hc; exact omega11_c_LS_SN
    else if hd : t = omega11_d then subst hd; exact omega11_d_LS_SN
    else exact treeSN_to_stepLSSN (tree_sz11_other_SN h11 ⟨ha, hb, hc, hd⟩)
  else
    exact treeSN_to_stepLSSN (tree_le_10_SN (by omega))

/-! ### Minimal 12-Node `{leaf, stem}` Diverging Witness (`ls12_c`) via Parametric Tower -/

def d1 : TreeTerm := Δ ▲ Δ
def d2 : TreeTerm := Δ ▲ d1
def d3 : TreeTerm := Δ ▲ d2
def d4 : TreeTerm := Δ ▲ d3
def d5 : TreeTerm := Δ ▲ d4

/-- Active head `H_ls := Δ ▲ d2 ▲ d5` of the 12-node `{leaf, stem}` diverging tower. -/
def H_ls : TreeTerm := Δ ▲ d2 ▲ d5

/-- Tower constructor `F_ls x := d3 ▲ (d1 ▲ x)`. -/
def F_ls (x : TreeTerm) : TreeTerm := d3 ▲ (d1 ▲ x)

def F_lsIter : Nat → TreeTerm → TreeTerm
  | 0, x => x
  | n + 1, x => F_ls (F_lsIter n x)

def d1Iter : Nat → TreeTerm → TreeTerm
  | 0, x => x
  | n + 1, x => d1 ▲ d1Iter n x

/-- Base of the parametric tower: `base_ls := d1 ▲ (d3 ▲ H_ls)`. -/
def base_ls : TreeTerm := d1 ▲ (d3 ▲ H_ls)

/-- 2-step peel lemma: `F_ls z ▲ a ▲ b →²_LS z ▲ (d1 ▲ a) ▲ b`. -/
theorem F_ls_peel (z a b : TreeTerm) : StepsLS (F_ls z ▲ a ▲ b) (z ▲ (d1 ▲ a) ▲ b) := by
  have h1 : StepLS (F_ls z ▲ a ▲ b) (((d1 ▲ z ▲ a) ▲ (d1 ▲ a)) ▲ b) :=
    .appL b (.stem d1 (d1 ▲ z) a)
  have h2 : StepLS (((d1 ▲ z ▲ a) ▲ (d1 ▲ a)) ▲ b) (z ▲ (d1 ▲ a) ▲ b) :=
    .appL b (.appL (d1 ▲ a) (.leaf z a))
  exact .step h1 (.step h2 (.refl _))

/-- Iterated peel lemma: `F_ls^[n] z ▲ a ▲ b →*_LS z ▲ (d1^[n] a) ▲ b`. -/
theorem F_lsIter_peel : ∀ (n : Nat) (z a b : TreeTerm),
    StepsLS (F_lsIter n z ▲ a ▲ b) (z ▲ (d1Iter n a) ▲ b) := by
  intro n
  induction n with
  | zero => intro z a b; exact .refl _
  | succ n ih =>
    intro z a b
    have h1 := F_ls_peel (F_lsIter n z) a b
    have h2 := ih z (d1 ▲ a) b
    have hd : ∀ (k : Nat) (x : TreeTerm), d1Iter k (d1 ▲ x) = d1Iter (k + 1) x := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ihk => intro x; simp only [d1Iter, ihk x]
    rw [hd n a] at h2
    exact h1.trans h2

theorem stepsLS_of_step_steps {a b c : TreeTerm} (h1 : StepLS a b) (h2 : StepsLS b c) :
    StepsLSPlus a c := by
  induction h2 generalizing a with
  | refl => exact .single h1
  | step hs _ ih => exact .step h1 (ih hs)

/-- 4-step head unfolding: `H_ls ▲ (F_ls x) →⁺_LS x ▲ (d1 ▲ (d1 ▲ F_ls x)) ▲ F_ls (F_ls x)`. -/
theorem H_ls_F_step (x : TreeTerm) :
    StepsLSPlus (H_ls ▲ F_ls x) (x ▲ (d1 ▲ (d1 ▲ F_ls x)) ▲ F_ls (F_ls x)) := by
  have h1 : StepLS (H_ls ▲ F_ls x) ((d5 ▲ F_ls x) ▲ (d1 ▲ F_ls x)) :=
    .stem d1 d5 (F_ls x)
  have h2 : StepLS ((d5 ▲ F_ls x) ▲ (d1 ▲ F_ls x))
      ((F_ls x ▲ (d1 ▲ F_ls x)) ▲ F_ls (F_ls x)) :=
    .stem d3 (F_ls x) (d1 ▲ F_ls x)
  have h3 := F_ls_peel x (d1 ▲ F_ls x) (F_ls (F_ls x))
  exact .step h1 (stepsLS_of_step_steps h2 h3)

/-- 2-step base reset: `base_ls ▲ a ▲ b →²_LS (H_ls ▲ b) ▲ (d1 ▲ b)`. -/
theorem base_ls_step (a b : TreeTerm) : StepsLS (base_ls ▲ a ▲ b) ((H_ls ▲ b) ▲ (d1 ▲ b)) := by
  have h1 : StepLS (base_ls ▲ a ▲ b) ((d3 ▲ H_ls) ▲ b) :=
    .appL b (.leaf (d3 ▲ H_ls) a)
  have h2 : StepLS ((d3 ▲ H_ls) ▲ b) ((H_ls ▲ b) ▲ (d1 ▲ b)) :=
    .stem d1 H_ls b
  exact .step h1 (.step h2 (.refl _))

theorem stepsLSPlus_to_stepsLS {a b : TreeTerm} (h : StepsLSPlus a b) : StepsLS a b := by
  induction h with
  | single hs => exact .single hs
  | step hs _ ih => exact .step hs ih

/-- **Exact Parametric Tower Recurrence in `{leaf, stem}`**:
for EVERY `n : Nat`, `H_ls ▲ F_ls^[n + 1] base_ls →⁺_LS (H_ls ▲ F_ls^[n + 2] base_ls) ▲ (d1 ▲ F_ls^[n + 2] base_ls)`! -/
theorem H_ls_F_iter_step_plus (n : Nat) :
    StepsLSPlus (H_ls ▲ F_lsIter (n + 1) base_ls)
      ((H_ls ▲ F_lsIter (n + 2) base_ls) ▲ (d1 ▲ F_lsIter (n + 2) base_ls)) := by
  have h1 := H_ls_F_step (F_lsIter n base_ls)
  have h2 := F_lsIter_peel n base_ls (d1 ▲ (d1 ▲ F_lsIter (n + 1) base_ls)) (F_lsIter (n + 2) base_ls)
  have h3 := base_ls_step (d1Iter n (d1 ▲ (d1 ▲ F_lsIter (n + 1) base_ls))) (F_lsIter (n + 2) base_ls)
  have h23 : StepsLS (F_lsIter n base_ls ▲ (d1 ▲ (d1 ▲ F_lsIter (n + 1) base_ls)) ▲ F_lsIter (n + 2) base_ls)
      ((H_ls ▲ F_lsIter (n + 2) base_ls) ▲ (d1 ▲ F_lsIter (n + 2) base_ls)) :=
    h2.trans h3
  cases h1 with
  | single hs => exact stepsLS_of_step_steps hs h23
  | step hs hrest => exact stepsLS_of_step_steps hs ((stepsLSPlus_to_stepsLS hrest).trans h23)

/-- Combined relation: one `StepLS` step OR passing to the left immediate subterm. -/
inductive StepLSOrSubL : TreeTerm → TreeTerm → Prop
  | step {t u : TreeTerm} : StepLS t u → StepLSOrSubL t u
  | subL (f a : TreeTerm) : StepLSOrSubL (f ▲ a) f

inductive StepLSOrSubLPlus : TreeTerm → TreeTerm → Prop
  | single {t u : TreeTerm} : StepLSOrSubL t u → StepLSOrSubLPlus t u
  | step {t u v : TreeTerm} : StepLSOrSubL t u → StepLSOrSubLPlus u v → StepLSOrSubLPlus t v

theorem stepLSOrSubLPlus_trans {a b c : TreeTerm}
    (h1 : StepLSOrSubLPlus a b) (h2 : StepLSOrSubLPlus b c) : StepLSOrSubLPlus a c := by
  induction h1 with
  | single hs => exact .step hs h2
  | step hs _ ih => exact .step hs (ih h2)

theorem stepsLSPlus_to_subLPlus {t u : TreeTerm} (h : StepsLSPlus t u) : StepLSOrSubLPlus t u := by
  induction h with
  | single h1 => exact .single (.step h1)
  | step h1 _ ih => exact .step (.step h1) ih

theorem stepLSSN_acc_subL {t : TreeTerm} (h : StepLSSN t) :
    Acc (fun u t => StepLSOrSubL t u) t := by
  induction h with
  | intro t hacc ih =>
    induction t with
    | node =>
      refine Acc.intro Δ fun u hu => ?_
      cases hu with
      | step hs => cases hs
    | app f a ihf _ =>
      refine Acc.intro (f ▲ a) fun u hu => ?_
      cases hu with
      | step hs => exact ih u hs
      | subL _ _ =>
        exact ihf (fun v hv => (stepLSSN_appL (Acc.intro (f ▲ a) hacc)).inv hv)
          (fun v hv => (ih (v ▲ a) (.appL a hv)).inv (.subL v a))

theorem acc_subL_to_plus {x : TreeTerm} (h : Acc (fun u t => StepLSOrSubL t u) x) :
    Acc (fun u t => StepLSOrSubLPlus t u) x := by
  induction h with
  | intro t _ ih =>
    refine Acc.intro t fun u hu => ?_
    cases hu with
    | single h1 => exact ih u h1
    | step h1 hrest => exact (ih _ h1).inv hrest

/-- **`H_ls_F_not_LS_SN`**: none of the parametric tower states `H_ls ▲ F_ls^[n + 1] base_ls`
is strongly normalizing under `{leaf, stem}`! -/
theorem H_ls_F_not_LS_SN : ∀ n : Nat, ¬ StepLSSN (H_ls ▲ F_lsIter (n + 1) base_ls) := by
  intro n hsn
  have hplus := acc_subL_to_plus (stepLSSN_acc_subL hsn)
  have haux : ∀ t, Acc (fun u t => StepLSOrSubLPlus t u) t →
      ∀ k, t = H_ls ▲ F_lsIter (k + 1) base_ls → False := by
    intro t ht
    induction ht with
    | intro t _ ih =>
      intro k hk
      subst hk
      have hstep : StepLSOrSubLPlus (H_ls ▲ F_lsIter (k + 1) base_ls)
          (H_ls ▲ F_lsIter (k + 2) base_ls) :=
        stepLSOrSubLPlus_trans (stepsLSPlus_to_subLPlus (H_ls_F_iter_step_plus k))
          (.single (.subL _ _))
      exact ih _ hstep (k + 1) rfl
  exact haux _ hplus n rfl

/-- Minimal 12-node `{leaf, stem}` diverging witness:
`ls12_c := Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ Δ) ▲ Δ) ▲ (Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ Δ))))`. -/
def ls12_c : TreeTerm := Δ ▲ d1 ▲ (d2 ▲ Δ) ▲ d4

theorem ls12_c_size : treeSize ls12_c = 12 := rfl

def devLSN : Nat → TreeTerm → TreeTerm
  | 0, t => t
  | n + 1, t => devLSN n (devLS t)

theorem stepsLS_devLSN (k : Nat) (t : TreeTerm) : StepsLS t (devLSN k t) := by
  induction k generalizing t with
  | zero => exact .refl t
  | succ k ih =>
    have h1 : StepsLS t (devLS t) := stepsLS_of_parLS (parLS_dev (ParLS.refl t))
    exact h1.trans (ih (devLS t))

theorem ls12_c_reaches_tower : containsTerm (H_ls ▲ F_lsIter 1 base_ls) (devLSN 12 ls12_c) = true := by
  decide +kernel

/-- **`ls12_c_not_LS_SN`**: `ls12_c` (12 nodes) diverges under `{leaf, stem}` (zero `fork` rules). -/
theorem ls12_c_not_LS_SN : ¬ StepLSSN ls12_c := by
  intro hsn
  have h12 : StepLSSN (devLSN 12 ls12_c) := stepLSSN_of_stepsLS hsn (stepsLS_devLSN 12 ls12_c)
  exact H_ls_F_not_LS_SN 0 (stepLSSN_of_contains h12 ls12_c_reaches_tower)

/-- **Exact Minimal `{leaf, stem}` Divergence Threshold (`stepLS_divergence_threshold_12`)**:
every closed `TreeTerm` of `treeSize ≤ 11` (evaluated count: 23,714) is strongly normalizing
under `{leaf, stem}`, while `ls12_c` of size `12` diverges. -/
theorem stepLS_divergence_threshold_12 :
    (∀ t, treeSize t ≤ 11 → StepLSSN t) ∧ (∃ t, treeSize t = 12 ∧ ¬ StepLSSN t) :=
  ⟨fun _ h => stepLS_le_11_SN h, ⟨ls12_c, ls12_c_size, ls12_c_not_LS_SN⟩⟩

/-- **Complete 3-Rule Subcalculus Divergence Threshold Table of Tree Calculus (`11 / 12 / 12 / ∞`)**:
1. Full `{leaf, stem, fork}`: exact threshold **11** (`TreeAtlas.tree_divergence_threshold_11_SN`),
2. `{stem, fork}` (drop `leaf`): exact threshold **12** (`TreeAtlas2.stepSF_divergence_threshold_12`),
3. `{leaf, stem}` (drop `fork`): exact threshold **12** (`stepLS_divergence_threshold_12`),
4. `{leaf, fork}` (drop `stem`): **∞** (`TreeDynamics.stepLF_SN`, unconditionally SN). -/
theorem tree_three_rule_phase_table :
    ((∀ t, treeSize t ≤ 10 → TreeSN t) ∧ (∃ t, treeSize t = 11 ∧ ¬ TreeWN t)) ∧
    ((∀ t, treeSize t ≤ 11 → StepSFSN t) ∧ (∃ t, treeSize t = 12 ∧ ¬ StepSFSN t)) ∧
    ((∀ t, treeSize t ≤ 11 → StepLSSN t) ∧ (∃ t, treeSize t = 12 ∧ ¬ StepLSSN t)) ∧
    (∀ t, Acc (fun u t => StepLF t u) t) :=
  ⟨tree_divergence_threshold_11_SN, stepSF_divergence_threshold_12,
   stepLS_divergence_threshold_12, stepLF_SN⟩

end StepLSThreshold

/-! ## Part 2: Exact Minimal Divergence Threshold of Barry Jay's `{S, F}` Calculus (`N_{S,F} = 7`) -/

section SFCalcThreshold

/-- Weak normalization in `{S, F}` (`SFStep`). -/
def SFWN (t : SFTerm) : Prop := ∃ M, SFSteps t M ∧ SFNorm M

/-- Strong normalization in `{S, F}` (`SFStep`). -/
def SFSN (t : SFTerm) : Prop := Acc (fun u t => SFStep t u) t

/-- Boolean check for `SFCompound u v` (`S x`, `S x y`, `F x`, `F x y`). -/
def isSFCompoundB : SFTerm → Bool
  | .app .S _ => true
  | .app .F _ => true
  | .app (.app .S _) _ => true
  | .app (.app .F _) _ => true
  | _ => false

/-- Root 1-step evaluator for `{S, F}` (`SFStep`). -/
def rootStepSFCalc? : SFTerm → Option SFTerm
  | .app (.app (.app .S x) y) z => some ((x ⋆ z) ⋆ (y ⋆ z))
  | .app (.app (.app .F .S) y) _ => some y
  | .app (.app (.app .F .F) y) _ => some y
  | .app (.app (.app .F (.app u v)) _) z =>
    if isSFCompoundB (u ⋆ v) then some ((z ⋆ u) ⋆ v) else none
  | _ => none

/-- Complete list of 1-step `SFStep` reducts of `t`. -/
def allStepsSFCalc : SFTerm → List SFTerm
  | .S => []
  | .F => []
  | .app f a =>
    (match rootStepSFCalc? (f ⋆ a) with | some r => [r] | none => []) ++
    (allStepsSFCalc f).map (· ⋆ a) ++
    (allStepsSFCalc a).map (f ⋆ ·)

theorem isSFCompoundB_of_compound {u v : SFTerm} (hc : SFCompound u v) :
    isSFCompoundB (u ⋆ v) = true := by
  cases hc <;> rfl

theorem allStepsSFCalc_complete {t u : SFTerm} (h : SFStep t u) : u ∈ allStepsSFCalc t := by
  induction h with
  | S x y z => simp [allStepsSFCalc, rootStepSFCalc?]
  | F_atom y z ha =>
    cases ha <;> simp [allStepsSFCalc, rootStepSFCalc?]
  | F_comp y z hc =>
    simp [allStepsSFCalc, rootStepSFCalc?, isSFCompoundB_of_compound hc]
  | appL a _ ih =>
    simp only [allStepsSFCalc, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨_, ih, rfl⟩)
  | appR f _ ih =>
    simp only [allStepsSFCalc, List.mem_append, List.mem_map]
    exact Or.inr ⟨_, ih, rfl⟩

def snFuelSFCalc : Nat → SFTerm → Bool
  | 0, t => (allStepsSFCalc t).isEmpty
  | k + 1, t => (allStepsSFCalc t).all (snFuelSFCalc k)

theorem snFuelSFCalc_sound {k : Nat} {t : SFTerm} (h : snFuelSFCalc k t = true) : SFSN t := by
  induction k generalizing t with
  | zero =>
    unfold snFuelSFCalc at h
    refine Acc.intro t fun u hu => ?_
    have hmem := allStepsSFCalc_complete hu
    cases he : allStepsSFCalc t with
    | nil => rw [he] at hmem; cases hmem
    | cons _ _ => rw [he] at h; simp at h
  | succ k ih =>
    unfold snFuelSFCalc at h
    rw [List.all_eq_true] at h
    exact Acc.intro t fun u hu => ih (h u (allStepsSFCalc_complete hu))

/-- Structurally recursive bottom-up table of all closed `SFTerm`s of `sfSize` `0..n`. -/
def enumSFTable : Nat → List (List SFTerm)
  | 0 => [[]]
  | n + 1 =>
    let prev := enumSFTable n
    let cur : List SFTerm :=
      match n with
      | 0 => [.S, .F]
      | m + 1 =>
        (List.range (m + 1)).flatMap fun i =>
          let ls := prev.getD (i + 1) []
          let rs := prev.getD (m + 1 - i) []
          ls.flatMap fun l => rs.map fun r => l ⋆ r
    prev ++ [cur]

def enumSF (n : Nat) : List SFTerm :=
  (enumSFTable n).getD n []

theorem enumSFTable_length (n : Nat) : (enumSFTable n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [enumSFTable, ih]

theorem enumSFTable_getD_lt {k n : Nat} (hk : k ≤ n) :
    (enumSFTable n).getD k [] = (enumSFTable k).getD k [] := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    if hkn : k ≤ n then
      simp only [enumSFTable, List.getD_eq_getElem?_getD]
      have hlen : k < (enumSFTable n).length := by rw [enumSFTable_length]; omega
      rw [List.getElem?_append_left hlen, ← List.getD_eq_getElem?_getD]
      exact ih hkn
    else
      have hkeq : k = n + 1 := by omega
      subst hkeq; rfl

theorem enumSF_succ_succ (m : Nat) :
    enumSF (m + 2) =
      (List.range (m + 1)).flatMap fun i =>
        let ls := enumSF (i + 1)
        let rs := enumSF (m + 1 - i)
        ls.flatMap fun l => rs.map fun r => l ⋆ r := by
  unfold enumSF
  have hstep : enumSFTable (m + 2) = enumSFTable (m + 1) ++
      [(List.range (m + 1)).flatMap fun i =>
        let ls := (enumSFTable (m + 1)).getD (i + 1) []
        let rs := (enumSFTable (m + 1)).getD (m + 1 - i) []
        ls.flatMap fun l => rs.map fun r => l ⋆ r] := rfl
  rw [hstep, List.getD_eq_getElem?_getD]
  have hlen : (enumSFTable (m + 1)).length = m + 2 := enumSFTable_length (m + 1)
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  have hflat : ∀ (l : List Nat) (f g : Nat → List SFTerm),
      (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := by
    intro l f g hfg
    induction l with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.flatMap_cons]
      rw [hfg a List.mem_cons_self, ih fun x hx => hfg x (List.mem_cons_of_mem a hx)]
  refine hflat (List.range (m + 1)) _ _ fun i hi => ?_
  rw [List.mem_range] at hi
  have h1 : (enumSFTable (m + 1)).getD (i + 1) [] = (enumSFTable (i + 1)).getD (i + 1) [] :=
    enumSFTable_getD_lt (by omega)
  have h2 : (enumSFTable (m + 1)).getD (m + 1 - i) [] =
      (enumSFTable (m + 1 - i)).getD (m + 1 - i) [] :=
    enumSFTable_getD_lt (by omega)
  rw [h1, h2]

theorem sfSize_pos (t : SFTerm) : 1 ≤ sfSize t := by
  induction t with
  | S => exact Nat.le_refl 1
  | F => exact Nat.le_refl 1
  | app f a ihf iha => simp [sfSize]; omega

theorem mem_enumSF : ∀ (n : Nat) (t : SFTerm), sfSize t = n → t ∈ enumSF n := by
  intro n
  refine Nat.strongRecOn n fun n ih => ?_
  intro t ht
  cases t with
  | S => simp [sfSize] at ht; subst ht; simp [enumSF, enumSFTable]
  | F => simp [sfSize] at ht; subst ht; simp [enumSF, enumSFTable]
  | app f a =>
    have hf1 := sfSize_pos f
    have ha1 := sfSize_pos a
    simp only [sfSize] at ht
    match n with
    | 0 => omega
    | 1 => omega
    | m + 2 =>
      rw [enumSF_succ_succ m, List.mem_flatMap]
      refine ⟨sfSize f - 1, ?_, ?_⟩
      · rw [List.mem_range]; omega
      · rw [List.mem_flatMap]
        have hfl : sfSize f - 1 + 1 = sfSize f := by omega
        have har : m + 1 - (sfSize f - 1) = sfSize a := by omega
        rw [hfl, har]
        refine ⟨f, ih (sfSize f) (by omega) f rfl, ?_⟩
        rw [List.mem_map]
        exact ⟨a, ih (sfSize a) (by omega) a rfl, rfl⟩

def allPairsSF (p : SFTerm → Bool) (ls rs : List SFTerm) : Bool :=
  ls.all fun l => rs.all fun r => p (l ⋆ r)

theorem allPairsSF_sound {p : SFTerm → Bool} {ls rs : List SFTerm}
    (h : allPairsSF p ls rs = true) {l r : SFTerm} (hl : l ∈ ls) (hr : r ∈ rs) :
    p (l ⋆ r) = true := by
  unfold allPairsSF at h
  rw [List.all_eq_true] at h
  have h1 := h l hl
  rw [List.all_eq_true] at h1
  exact h1 r hr

theorem sf_sz1_SN : (enumSF 1).all (snFuelSFCalc 0) = true := by decide +kernel
theorem sf_sz2_SN : (enumSF 2).all (snFuelSFCalc 0) = true := by decide +kernel
theorem sf_sz3_SN : (enumSF 3).all (snFuelSFCalc 0) = true := by decide +kernel
theorem sf_sz4_SN : (enumSF 4).all (snFuelSFCalc 1) = true := by decide +kernel
theorem sf_sz5_SN : (enumSF 5).all (snFuelSFCalc 2) = true := by decide +kernel
theorem sf_sz6_1_5_SN : allPairsSF (snFuelSFCalc 5) (enumSF 1) (enumSF 5) = true := by decide +kernel
theorem sf_sz6_2_4_SN : allPairsSF (snFuelSFCalc 5) (enumSF 2) (enumSF 4) = true := by decide +kernel
theorem sf_sz6_3_3_SN : allPairsSF (snFuelSFCalc 5) (enumSF 3) (enumSF 3) = true := by decide +kernel
theorem sf_sz6_4_2_SN : allPairsSF (snFuelSFCalc 5) (enumSF 4) (enumSF 2) = true := by decide +kernel
theorem sf_sz6_5_1_SN : allPairsSF (snFuelSFCalc 5) (enumSF 5) (enumSF 1) = true := by decide +kernel

theorem sf_sz6_all_SN {t : SFTerm} (hsz : sfSize t = 6) : SFSN t := by
  cases t with
  | S => simp [sfSize] at hsz
  | F => simp [sfSize] at hsz
  | app f a =>
    have hf1 := sfSize_pos f
    have ha1 := sfSize_pos a
    simp only [sfSize] at hsz
    have hcases : sfSize f = 1 ∨ sfSize f = 2 ∨ sfSize f = 3 ∨ sfSize f = 4 ∨ sfSize f = 5 := by
      omega
    rcases hcases with hf | hf | hf | hf | hf
    · exact snFuelSFCalc_sound (allPairsSF_sound sf_sz6_1_5_SN (mem_enumSF 1 f hf) (mem_enumSF 5 a (by omega)))
    · exact snFuelSFCalc_sound (allPairsSF_sound sf_sz6_2_4_SN (mem_enumSF 2 f hf) (mem_enumSF 4 a (by omega)))
    · exact snFuelSFCalc_sound (allPairsSF_sound sf_sz6_3_3_SN (mem_enumSF 3 f hf) (mem_enumSF 3 a (by omega)))
    · exact snFuelSFCalc_sound (allPairsSF_sound sf_sz6_4_2_SN (mem_enumSF 4 f hf) (mem_enumSF 2 a (by omega)))
    · exact snFuelSFCalc_sound (allPairsSF_sound sf_sz6_5_1_SN (mem_enumSF 5 f hf) (mem_enumSF 1 a (by omega)))

/-- Every closed `{S, F}` term of `sfSize t ≤ 6` (evaluated count: 3,238) is Strongly Normalizing. -/
theorem sf_le_6_SN {t : SFTerm} (hsz : sfSize t ≤ 6) : SFSN t := by
  have hpos := sfSize_pos t
  have hcases : sfSize t = 1 ∨ sfSize t = 2 ∨ sfSize t = 3 ∨ sfSize t = 4 ∨
      sfSize t = 5 ∨ sfSize t = 6 := by omega
  rcases hcases with h | h | h | h | h | h
  · exact snFuelSFCalc_sound (List.all_eq_true.mp sf_sz1_SN t (mem_enumSF 1 t h))
  · exact snFuelSFCalc_sound (List.all_eq_true.mp sf_sz2_SN t (mem_enumSF 2 t h))
  · exact snFuelSFCalc_sound (List.all_eq_true.mp sf_sz3_SN t (mem_enumSF 3 t h))
  · exact snFuelSFCalc_sound (List.all_eq_true.mp sf_sz4_SN t (mem_enumSF 4 t h))
  · exact snFuelSFCalc_sound (List.all_eq_true.mp sf_sz5_SN t (mem_enumSF 5 t h))
  · exact sf_sz6_all_SN h

/-! ### Classical 7-Atom Pure-`S` Diverging Witness Inside `{S, F}` (`sf7 := S S S (S S) S S`) -/

/-- Pure-`S` predicate inside `SFTerm` (zero `F` atoms). -/
def PureS_SF : SFTerm → Prop
  | .S => True
  | .F => False
  | .app f a => PureS_SF f ∧ PureS_SF a

/-- Map a `SFTerm` into `Ski.Term` (sending `.S ↦ .S`, `.F ↦ .K`). -/
def sfToSki : SFTerm → Term
  | .S => .S
  | .F => .K
  | .app f a => sfToSki f ⬝ sfToSki a

theorem pureS_SF_to_pureS {t : SFTerm} (ht : PureS_SF t) : HnfS.PureS (sfToSki t) := by
  induction t with
  | S => exact .S
  | F => exact False.elim ht
  | app f a ihf iha => exact .app (ihf ht.1) (iha ht.2)

theorem sfStep_preserves_pureS {t u : SFTerm} (ht : PureS_SF t) (hs : SFStep t u) :
    PureS_SF u := by
  induction hs with
  | S x y z => exact ⟨⟨ht.1.1.2, ht.2⟩, ⟨ht.1.2, ht.2⟩⟩
  | F_atom _ _ _ => exact False.elim ht.1.1.1
  | F_comp _ _ _ => exact False.elim ht.1.1.1
  | appL a _ ih => exact ⟨ih ht.1, ht.2⟩
  | appR f _ ih => exact ⟨ht.1, ih ht.2⟩

theorem sfStep_pureS_to_wstep {t u : SFTerm} (ht : PureS_SF t) (hs : SFStep t u) :
    WStep (sfToSki t) (sfToSki u) := by
  induction hs with
  | S x y z => exact .S (sfToSki x) (sfToSki y) (sfToSki z)
  | F_atom _ _ _ => exact False.elim ht.1.1.1
  | F_comp _ _ _ => exact False.elim ht.1.1.1
  | appL a _ ih => exact .left (sfToSki a) (ih ht.1)
  | appR f _ ih => exact .right (sfToSki f) (ih ht.2)

theorem sfSteps_pureS_to_wsteps {t u : SFTerm} (ht : PureS_SF t) (hs : SFSteps t u) :
    WSteps (sfToSki t) (sfToSki u) := by
  induction hs with
  | refl => exact .refl _
  | step h1 _ ih =>
    exact .step (sfStep_pureS_to_wstep ht h1) (ih (sfStep_preserves_pureS ht h1))

theorem sfSteps_preserves_pureS {t u : SFTerm} (ht : PureS_SF t) (hs : SFSteps t u) :
    PureS_SF u := by
  induction hs with
  | refl => exact ht
  | step h1 _ ih => exact ih (sfStep_preserves_pureS ht h1)

theorem sfNorm_pureS_isHnf {M : SFTerm} (hp : PureS_SF M) (hn : SFNorm M) :
    HnfS.IsHnf (sfToSki M) := by
  cases hn with
  | S => exact Or.inl rfl
  | F => exact False.elim hp
  | S1 _ => exact Or.inr (Or.inl ⟨_, rfl⟩)
  | S2 _ _ => exact Or.inr (Or.inr ⟨_, _, rfl⟩)
  | F1 _ => exact False.elim hp.1
  | F2 _ _ => exact False.elim hp.1.1

/-- Any pure-`S` `SFTerm` with `HnfS.fold (sfToSki u) = 36` has NO `{S, F}` normal form! -/
theorem pureS_bot_not_SFWN {u : SFTerm} (hp : PureS_SF u) (hbot : HnfS.fold (sfToSki u) = 36) :
    ¬ SFWN u := by
  rintro ⟨M, hM, hMn⟩
  have hpM : PureS_SF M := sfSteps_preserves_pureS hp hM
  have hhnf : HnfS.HasHnf (sfToSki u) :=
    ⟨sfToSki M, sfSteps_pureS_to_wsteps hp hM, sfNorm_pureS_isHnf hpM hMn⟩
  exact HnfS.no_hnf_of_bot (pureS_SF_to_pureS hp) hbot hhnf

/-- Any `SFSteps`-reduct of `.S ⋆ A ⋆ B` keeps the shape `.S ⋆ A' ⋆ B'` with `SFSteps B B'`. -/
theorem sfSteps_S_two_args {A B M : SFTerm} (h : SFSteps (.S ⋆ A ⋆ B) M) :
    ∃ A' B', M = .S ⋆ A' ⋆ B' ∧ SFSteps A A' ∧ SFSteps B B' := by
  generalize heq : .S ⋆ A ⋆ B = t at h
  induction h generalizing A B with
  | refl => subst heq; exact ⟨A, B, rfl, .refl A, .refl B⟩
  | step h1 _ ih =>
    subst heq
    cases h1 with
    | appR _ hb =>
      obtain ⟨A', B', rfl, hA, hB⟩ := ih rfl
      exact ⟨A', B', rfl, hA, .step hb hB⟩
    | appL _ h2 =>
      cases h2 with
      | appL _ h3 => cases h3
      | appR _ ha =>
        obtain ⟨A', B', rfl, hA, hB⟩ := ih rfl
        exact ⟨A', B', rfl, .step ha hA, hB⟩

/-- Classical smallest pure-`S` non-normalizing term `sf7 := S ⋆ S ⋆ S ⋆ (S ⋆ S) ⋆ S ⋆ S`
(7 atoms; long known in combinatory logic, cf. Waldmann / our `S`-series), viewed inside `{S, F}`. -/
def sf7 : SFTerm := .S ⋆ .S ⋆ .S ⋆ (.S ⋆ .S) ⋆ .S ⋆ .S

theorem sf7_size : sfSize sf7 = 7 := rfl

def sf7U1 : SFTerm := .S ⋆ (.S ⋆ .S) ⋆ .S
def sf7U2 : SFTerm := .S ⋆ sf7U1 ⋆ .S
def sf7A : SFTerm := .S ⋆ (.S ⋆ .S) ⋆ sf7U2
def sf7B : SFTerm := sf7U2 ⋆ sf7A

/-- 8 explicit `SFStep.S` steps from `sf7` to `.S ⋆ sf7A ⋆ sf7B`. -/
theorem sf7_to_S_A_B : SFSteps sf7 (.S ⋆ sf7A ⋆ sf7B) := by
  -- 1. (S S S (S S)) S S → ((S (S S)) (S (S S))) S S
  have h1 : SFStep sf7 (.S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ (.S ⋆ .S)) ⋆ .S ⋆ .S) :=
    .appL .S (.appL .S (.S .S .S (.S ⋆ .S)))
  -- 2. (S (S S) (S (S S)) S) S → ((S S S) (S (S S) S)) S
  have h2 : SFStep (.S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ (.S ⋆ .S)) ⋆ .S ⋆ .S)
      (.S ⋆ .S ⋆ .S ⋆ sf7U1 ⋆ .S) :=
    .appL .S (.S (.S ⋆ .S) (.S ⋆ (.S ⋆ .S)) .S)
  -- 3. (S S S sf7U1) S → (S sf7U1 (S sf7U1)) S
  have h3 : SFStep (.S ⋆ .S ⋆ .S ⋆ sf7U1 ⋆ .S)
      (.S ⋆ sf7U1 ⋆ (.S ⋆ sf7U1) ⋆ .S) :=
    .appL .S (.S .S .S sf7U1)
  -- 4. S sf7U1 (S sf7U1) S → (sf7U1 S) (sf7U2) = (S (S S) S S) sf7U2
  have h4 : SFStep (.S ⋆ sf7U1 ⋆ (.S ⋆ sf7U1) ⋆ .S)
      (sf7U1 ⋆ .S ⋆ sf7U2) :=
    .S sf7U1 (.S ⋆ sf7U1) .S
  -- 5. (S (S S) S S) sf7U2 → (S S S (S S)) sf7U2
  have h5 : SFStep (sf7U1 ⋆ .S ⋆ sf7U2)
      (.S ⋆ .S ⋆ .S ⋆ (.S ⋆ .S) ⋆ sf7U2) :=
    .appL sf7U2 (.S (.S ⋆ .S) .S .S)
  -- 6. (S S S (S S)) sf7U2 → (S (S S) (S (S S))) sf7U2
  have h6 : SFStep (.S ⋆ .S ⋆ .S ⋆ (.S ⋆ .S) ⋆ sf7U2)
      (.S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ (.S ⋆ .S)) ⋆ sf7U2) :=
    .appL sf7U2 (.S .S .S (.S ⋆ .S))
  -- 7. S (S S) (S (S S)) sf7U2 → (S S sf7U2) sf7A
  have h7 : SFStep (.S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ (.S ⋆ .S)) ⋆ sf7U2)
      (.S ⋆ .S ⋆ sf7U2 ⋆ sf7A) :=
    .S (.S ⋆ .S) (.S ⋆ (.S ⋆ .S)) sf7U2
  -- 8. S S sf7U2 sf7A → (S sf7A) (sf7U2 sf7A) = S sf7A sf7B
  have h8 : SFStep (.S ⋆ .S ⋆ sf7U2 ⋆ sf7A) (.S ⋆ sf7A ⋆ sf7B) :=
    .S .S sf7U2 sf7A
  exact .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6 (.step h7 (.step h8 (.refl _))))))))

theorem sf7B_pureS : PureS_SF sf7B := by
  repeat constructor

theorem sf7B_fold_36 : HnfS.fold (sfToSki sf7B) = 36 := by decide +kernel

/-- **`sf7_not_SFWN`**: `sf7` (7 atoms) has no `{S, F}` normal form. -/
theorem sf7_not_SFWN : ¬ SFWN sf7 := by
  rintro ⟨M, hM, hMn⟩
  have hconv : SFConv (.S ⋆ sf7A ⋆ sf7B) M :=
    .trans (.symm (sfconv_of_sfsteps sf7_to_S_A_B)) (sfconv_of_sfsteps hM)
  have hred : SFSteps (.S ⋆ sf7A ⋆ sf7B) M := sfconv_to_normal hMn hconv
  obtain ⟨A', B', rfl, _, hB⟩ := sfSteps_S_two_args hred
  cases hMn with
  | S2 _ hBn =>
    exact pureS_bot_not_SFWN sf7B_pureS sf7B_fold_36 ⟨B', hB, hBn⟩

/-- Leftmost-outermost 1-step evaluator for `{S, F}` (`SFStep`). -/
def loStepSFCalc? : SFTerm → Option SFTerm
  | .S => none
  | .F => none
  | .app f a =>
    match rootStepSFCalc? (f ⋆ a) with
    | some r => some r
    | none =>
      match loStepSFCalc? f with
      | some f' => some (f' ⋆ a)
      | none =>
        match loStepSFCalc? a with
        | some a' => some (f ⋆ a')
        | none => none

theorem isSFCompoundB_sound {u v : SFTerm} (h : isSFCompoundB (u ⋆ v) = true) : SFCompound u v := by
  cases u with
  | S => exact .S1 v
  | F => exact .F1 v
  | app u1 u2 =>
    cases u1 with
    | S => exact .S2 u2 v
    | F => exact .F2 u2 v
    | app _ _ => cases h

theorem rootStepSFCalc?_sound {t u : SFTerm} (h : rootStepSFCalc? t = some u) : SFStep t u := by
  cases t with
  | S => cases h
  | F => cases h
  | app f z =>
    cases f with
    | S => cases h
    | F => cases h
    | app f1 y =>
      cases f1 with
      | S => cases h
      | F => cases h
      | app f11 f12 =>
        cases f11 with
        | S =>
          simp only [rootStepSFCalc?, Option.some.injEq] at h
          subst h; exact .S f12 y z
        | F =>
          cases f12 with
          | S => simp only [rootStepSFCalc?, Option.some.injEq] at h; subst h; exact .F_atom y z .S
          | F => simp only [rootStepSFCalc?, Option.some.injEq] at h; subst h; exact .F_atom y z .F
          | app u1 u2 =>
            simp only [rootStepSFCalc?] at h
            cases hc : isSFCompoundB (u1 ⋆ u2) with
            | false => rw [hc] at h; cases h
            | true =>
              rw [hc] at h; simp only [ite_true, Option.some.injEq] at h; subst h
              exact .F_comp y z (isSFCompoundB_sound hc)
        | app _ _ => cases h

theorem loStepSFCalc?_sound {t u : SFTerm} (h : loStepSFCalc? t = some u) : SFStep t u := by
  induction t generalizing u with
  | S => cases h
  | F => cases h
  | app f a ihf iha =>
    simp only [loStepSFCalc?] at h
    cases hr : rootStepSFCalc? (f ⋆ a) with
    | some r => rw [hr] at h; simp only [Option.some.injEq] at h; subst h; exact rootStepSFCalc?_sound hr
    | none =>
      rw [hr] at h
      cases hf : loStepSFCalc? f with
      | some f' => rw [hf] at h; simp only [Option.some.injEq] at h; subst h; exact .appL a (ihf hf)
      | none =>
        rw [hf] at h
        cases ha : loStepSFCalc? a with
        | none => rw [ha] at h; cases h
        | some a' => rw [ha] at h; simp only [Option.some.injEq] at h; subst h; exact .appR f (iha ha)

theorem loStepSFCalc?_none_norm : ∀ {t : SFTerm}, loStepSFCalc? t = none → SFNorm t := by
  intro t
  induction t with
  | S => intro _; exact .S
  | F => intro _; exact .F
  | app f a ihf iha =>
    intro h
    simp only [loStepSFCalc?] at h
    cases hr : rootStepSFCalc? (f ⋆ a) with
    | some _ => rw [hr] at h; cases h
    | none =>
      rw [hr] at h
      cases hf : loStepSFCalc? f with
      | some _ => rw [hf] at h; cases h
      | none =>
        rw [hf] at h
        cases ha : loStepSFCalc? a with
        | some _ => rw [ha] at h; cases h
        | none =>
          have hfn : SFNorm f := ihf hf
          have han : SFNorm a := iha ha
          cases hfn with
          | S => exact .S1 han
          | F => exact .F1 han
          | S1 hx => exact .S2 hx han
          | F1 hx => exact .F2 hx han
          | S2 _ _ => simp [rootStepSFCalc?] at hr
          | F2 hx _ =>
            cases hx <;> simp [rootStepSFCalc?, isSFCompoundB] at hr

theorem sfSN_imp_SFWN {t : SFTerm} (h : SFSN t) : SFWN t := by
  induction h with
  | intro t _ ih =>
    cases hs : loStepSFCalc? t with
    | none => exact ⟨t, .refl t, loStepSFCalc?_none_norm hs⟩
    | some u =>
      obtain ⟨M, hM, hMn⟩ := ih u (loStepSFCalc?_sound hs)
      exact ⟨M, .step (loStepSFCalc?_sound hs) hM, hMn⟩

theorem sf7_not_SFSN : ¬ SFSN sf7 :=
  fun h => sf7_not_SFWN (sfSN_imp_SFWN h)

/-- **Exact Minimal Divergence Threshold of Barry Jay's `{S, F}` Calculus (`sf_divergence_threshold_7`)**:
every closed `{S, F}` term of `sfSize t ≤ 6` (evaluated count: 3,238) is Strongly Normalizing
(`SFSN`), while the classical 7-atom pure-`S` term `sf7` has no normal form (`¬ SFWN sf7`). -/
theorem sf_divergence_threshold_7 :
    (∀ t, sfSize t ≤ 6 → SFSN t) ∧ (∃ t, sfSize t = 7 ∧ ¬ SFWN t) :=
  ⟨fun _ h => sf_le_6_SN h, ⟨sf7, sf7_size, sf7_not_SFWN⟩⟩

/-- **Combined Headline Summary (`sfTreeThresholds_summary`)**:
1. Strict triple-rule cooperation on ALL 4 minimal diverging size-11 `Δ`-terms,
2. Complete 3-rule subcalculus divergence threshold table of Tree Calculus (`11 / 12 / 12 / ∞`),
3. Exact minimal divergence threshold `7` of Barry Jay's `{S, F}` calculus. -/
theorem sfTreeThresholds_summary :
    ((¬ TreeWN omega11_a ∧ Acc (fun u t => StepLF t u) omega11_a ∧ StepSFSN omega11_a ∧ StepLSSN omega11_a) ∧
     (¬ TreeWN omega11_b ∧ Acc (fun u t => StepLF t u) omega11_b ∧ StepSFSN omega11_b ∧ StepLSSN omega11_b) ∧
     (¬ TreeWN omega11_c ∧ Acc (fun u t => StepLF t u) omega11_c ∧ StepSFSN omega11_c ∧ StepLSSN omega11_c) ∧
     (¬ TreeWN omega11_d ∧ Acc (fun u t => StepLF t u) omega11_d ∧ StepSFSN omega11_d ∧ StepLSSN omega11_d)) ∧
    (((∀ t, treeSize t ≤ 10 → TreeSN t) ∧ (∃ t, treeSize t = 11 ∧ ¬ TreeWN t)) ∧
     ((∀ t, treeSize t ≤ 11 → StepSFSN t) ∧ (∃ t, treeSize t = 12 ∧ ¬ StepSFSN t)) ∧
     ((∀ t, treeSize t ≤ 11 → StepLSSN t) ∧ (∃ t, treeSize t = 12 ∧ ¬ StepLSSN t)) ∧
     (∀ t, Acc (fun u t => StepLF t u) t)) ∧
    ((∀ t, sfSize t ≤ 6 → SFSN t) ∧ (∃ t, sfSize t = 7 ∧ ¬ SFWN t)) :=
  ⟨all_sz11_div_strict_triple_cooperation, tree_three_rule_phase_table, sf_divergence_threshold_7⟩

end SFCalcThreshold

end SFTreeThresholds
