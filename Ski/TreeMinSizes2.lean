import Ski.TreeMinSizes
import Ski.TreeRepresentability

/-!
# Least Self-Application Size (`t x ≃ x x`, 12 Nodes), 10-Node `B/C/S` Lower Bounds, 19-Node Pure Cycle (`omega19`), & μ-Recursive Undecidability in `{S, F}`

Building on Barry Jay's Tree Calculus and `{S, F}` Calculus (`Ski/TreeCalc.lean`,
`Ski/TreeIntensional.lean`, `Ski/TreeDynamics.lean`, `Ski/TreeAtlas.lean`, `Ski/TreeMinSizes.lean`,
`Ski/IntensionalCodeDiagonal.lean`, and `Ski/TreeRepresentability.lean`; see B. Jay, *Reflective
Programs in Tree Calculus* (2020–2021), pp. 27, 29, 30, 37, 40, 44–48, 86, 124–125, Coq
`https://github.com/barry-jay-personal/tree-calculus` (`Extensional_Programs.v` l. 309–774 for
μ-recursive representability), `https://github.com/Barry-Jay/Tree-calculus` (2019), and
`https://github.com/Barry-Jay/SF` (2015)), Kleene (1936), and Barendregt (1984), this module
establishes three groups of results — all strictly constructive (`{propext, Quot.sound}` / `∅`
only, zero `Classical.choice`, zero `Classical.em`, zero `native_decide`):

Throughout, `treeSize` counts **nodes** (for `TreeTerm`) and `sfSize` counts **atoms** (for
`SFTerm`).

## Part 1 — Least Node Size for Self-Application `t x ≃ x x` (`12` Nodes, Jay's `self_apply` / `ω = d{I} I`)
- **`omega11_{a,b,c,d}_app_not_WN`**: all four 11-node non-normalizing trees (`omega11_a/b/c/d`
  from `TreeDynamics`/`TreeAtlas`) remain non-normalizing when applied to any argument `z`
  (`∀ z, ¬ TreeWN (omega11_x ▲ z)`), via `treedev_app_of_spineLen_ge3` and
  `treedev_head_cycle_not_WN`.
- **`no_M_le_11`**: no closed `TreeTerm` of `treeSize t ≤ 11` (evaluated Catalan count: 23,714
  trees across sizes 1..11) satisfies `∀ x, TreeConv (t ▲ x) (x ▲ x)` — extending
  `TreeMinSizes.no_M_le_9` across all 4,862 size-10 and all 16,796 size-11 trees.
- **`M_12 := W_min ▲ I_t`** (`Δ ▲ (Δ ▲ I_t) ▲ I_t`, 12 nodes; Barry Jay's `self_apply` p. 46 /
  `ω = d{I} I` pp. 44, 86): satisfies `M_12 ▲ x →* x ▲ x` (`M_12_steps`), proving
  **`min_M_size_12`**: **12 nodes** is the least node size of a closed `TreeTerm` satisfying
  `t x ≃ x x` (uniqueness at 12 nodes is not proved here).

## Part 2 — 10-Node Lower Bounds for `B`/`C`/`S` & 19-Node Non-Normalizing Pure Cycle (`omega19`)
- **`no_B_le_10`**, **`no_C_le_10`**, **`no_S_le_10`**: lower bounds only — no closed `TreeTerm`
  of `treeSize t ≤ 10` (evaluated count: 6,918 trees across sizes 1..10) satisfies
  `t x y z ≃ x (y z)`, `x z y`, or `(x z) (y z)` (tightening `TreeMinSizes.no_B/C/S_le_9` from 9
  to 10 nodes; smallest known remain 28, 28, 22).
- **`omega19`** (`sfCoreA ▲ (Δ ▲ (K_t ▲ (K_t ▲ sfCoreA)))`, **19 nodes**): **`omega19_cycle_steps`**
  proves `TreeStepsPlus omega19 omega19` in 5 `TreeStep`s (`stem`, `stem`, `fork`, `fork`,
  `kernel`/`leaf`), and **`omega19_not_WN`** proves `¬ TreeWN omega19` (each of the 5 trees in
  the cycle has a unique 1-step reduct), alongside **`no_pure_cycle_le_10`** (immediate corollary
  of `TreeAtlas.tree_le_10_SN`).

## Part 3 — μ-Recursive Undecidability in `{S, F}`
- Lifting `TreeRepresentability.compileMu` into `{S, F}` via the applicative homomorphism
  `TreeIntensional.trTree_SF` (`compileMuSF f := trTree_SF (compileMu f)`, **`compileMuSF_sound`**
  — one-directional soundness only: computes every defined value of `f`, converse false as in
  `TreeRepresentability`; μ-recursive representability in tree calculus is Jay's, book p. 48 &
  Coq `Extensional_Programs.v` l. 309–774; `scottT n = Δ^n Δ` are Jay's **chains**, book p. 27 &
  Ex. 6 p. 37, and their lifted `{S, F}` images `scottSF n` are not normal `SFTerm`s), paired
  with an injective numbering **`encSF : SFTerm → Nat`** (**`encSF_inj`**) and internal
  AST-to-chain encoder **`astToNatSF`** (**`astToNatSF_spec`**):
  - **`sf_scott_curry_murec`**: no `MuRec` function decides any non-trivial `SFConv`-invariant
    predicate `P : SFTerm → Prop` on codes `encSF t` (relative to `MuRec`; Church–Turing relates
    this to algorithms).
  - **`sf_wn_murec_undecidable`**: no `MuRec` function decides `SFWN` (having a normal form) on
    codes `encSF t`.
  - **`sf_conv_murec_undecidable`**: for every `t₀ : SFTerm`, no `MuRec` function decides
    `SFConv t t₀` on codes `encSF t`.
-/

set_option autoImplicit false

namespace TreeMinSizes2

open TreeCalc TreeIntensional TreeDynamics TreeAtlas TreeAtlas2 TreeComputability TreeMinSizes
open SFReify SFConfluence SFTreeThresholds IntensionalCodeDiagonal TreeRepresentability

/-! ## Part 1: Least Node Size for Self-Application `t x ≃ x x` (`12` Nodes) -/

section MinMockingbird

/-- If `allSpineGe3 e t = true`, then `treedevN e (t ▲ z) = treedevN e t ▲ treedevN e z`. -/
theorem treedevN_app_of_allSpineGe3 : ∀ {e : Nat} {t z : TreeTerm},
    (∀ j, j < e → spineLen (treedevN j t) ≥ 3) →
    treedevN e (t ▲ z) = treedevN e t ▲ treedevN e z := by
  intro e
  induction e with
  | zero => intro _ _ _; rfl
  | succ e ih =>
    intro t z hge
    have h0 : spineLen t ≥ 3 := hge 0 (Nat.zero_lt_succ e)
    simp only [treedevN]
    rw [treedev_app_of_spineLen_ge3 h0 z]
    exact ih (fun j hj => hge (j + 1) (Nat.succ_lt_succ hj))

/-- General head-cycle persistence under right application: if `t` enters a `treedev` head cycle
`h` at step `e` while keeping `spineLen ≥ 3` throughout `0..e-1`, then `t ▲ z` has NO normal form
for ANY `z : TreeTerm`. -/
theorem treedev_head_cycle_app_not_WN {t h z : TreeTerm} {e P : Nat}
    {initArgs extra : List TreeTerm}
    (hP : P > 0)
    (hpre : allSpineGe3 e t = true)
    (hinit : treedevN e t = appList h initArgs)
    (hcyc : treedevN P h = appList h extra)
    (hge : ∀ k, k < P → spineLen (treedevN k h) ≥ 3) :
    ¬ TreeWN (t ▲ z) := by
  have happ : treedevN e (t ▲ z) = appList h (initArgs ++ [treedevN e z]) := by
    rw [treedevN_app_of_allSpineGe3 (allSpineGe3_sound hpre), hinit, appList_append]
    rfl
  exact treedev_head_cycle_not_WN hP happ hcyc hge

theorem omega11_a_pre_ge3 : allSpineGe3 5 omega11_a = true := by decide +kernel
theorem omega11_b_pre_ge3 : allSpineGe3 23 omega11_b = true := by decide +kernel
theorem omega11_c_pre_ge3 : allSpineGe3 76 omega11_c = true := by decide +kernel

theorem omega11_a_app_not_WN (z : TreeTerm) : ¬ TreeWN (omega11_a ▲ z) :=
  treedev_head_cycle_app_not_WN (by omega) omega11_a_pre_ge3 omega11_a_init_eq omega11_a_cycle_eq
    (allSpineGe3_sound omega11_a_cycle_ge3)

theorem omega11_b_app_not_WN (z : TreeTerm) : ¬ TreeWN (omega11_b ▲ z) :=
  treedev_head_cycle_app_not_WN (by omega) omega11_b_pre_ge3 omega11_b_init_eq omega11_b_cycle_eq
    (allSpineGe3_sound omega11_b_cycle_ge3)

theorem omega11_c_app_not_WN (z : TreeTerm) : ¬ TreeWN (omega11_c ▲ z) :=
  treedev_head_cycle_app_not_WN (by omega) omega11_c_pre_ge3 omega11_c_init_eq omega11_c_cycle_eq
    (allSpineGe3_sound omega11_c_cycle_ge3)

theorem omega11_d_app_not_WN (z : TreeTerm) : ¬ TreeWN (omega11_d ▲ z) := by
  rintro ⟨M, hM, hMn⟩
  have hconv : TreeConv (omega11_c ▲ z) M :=
    .trans (.symm (treeConv_of_steps (.single (.appL z omega11_d_step_c)))) (treeConv_of_steps hM)
  exact omega11_c_app_not_WN z ⟨M, treeConv_to_normal hMn hconv, hMn⟩

/-- 3-probe Mockingbird falsifier (probes `Δ`, `Δ ▲ Δ`, `Δ ▲ (Δ ▲ Δ)`). -/
def failsM3B (fuel : Nat) (t : TreeTerm) : Bool :=
  (match evalLo? fuel (t ▲ Δ) with | some m => m != (Δ ▲ Δ) | none => false) ||
  (match evalLo? fuel (t ▲ (Δ ▲ Δ)) with | some m => m != ((Δ ▲ Δ) ▲ (Δ ▲ Δ)) | none => false) ||
  (match evalLo? fuel (t ▲ (Δ ▲ (Δ ▲ Δ))) with
   | some m => m != ((Δ ▲ (Δ ▲ Δ)) ▲ (Δ ▲ (Δ ▲ Δ))) | none => false)

theorem failsM3B_sound {fuel : Nat} {t : TreeTerm} (h : failsM3B fuel t = true) :
    ¬ (∀ x : TreeTerm, TreeConv (t ▲ x) (x ▲ x)) := by
  intro hM
  unfold failsM3B at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | h3
  · cases he : evalLo? fuel (t ▲ Δ) with
    | none => rw [he] at h1; cases h1
    | some m =>
      rw [he] at h1
      exact not_treeConv_of_evalLo he (.stem .leaf) (by simp at h1; exact h1) (hM Δ)
  · cases he : evalLo? fuel (t ▲ (Δ ▲ Δ)) with
    | none => rw [he] at h2; cases h2
    | some m =>
      rw [he] at h2
      exact not_treeConv_of_evalLo he (.fork .leaf (.stem .leaf)) (by simp at h2; exact h2)
        (hM (Δ ▲ Δ))
  · cases he : evalLo? fuel (t ▲ (Δ ▲ (Δ ▲ Δ))) with
    | none => rw [he] at h3; cases h3
    | some m =>
      rw [he] at h3
      exact not_treeConv_of_evalLo he (.fork (.stem .leaf) (.stem (.stem .leaf)))
        (by simp at h3; exact h3) (hM (Δ ▲ (Δ ▲ Δ)))

/-- Size-10 Mockingbird falsification sharded across the 9 `(size l, size r)` splits (4,862 trees). -/
theorem sz10_1_9_failsM : allPairs (failsM3B 30) (enumTrees 1) (enumTrees 9) = true := by decide +kernel
theorem sz10_2_8_failsM : allPairs (failsM3B 30) (enumTrees 2) (enumTrees 8) = true := by decide +kernel
theorem sz10_3_7_failsM : allPairs (failsM3B 30) (enumTrees 3) (enumTrees 7) = true := by decide +kernel
theorem sz10_4_6_failsM : allPairs (failsM3B 30) (enumTrees 4) (enumTrees 6) = true := by decide +kernel
theorem sz10_5_5_failsM : allPairs (failsM3B 30) (enumTrees 5) (enumTrees 5) = true := by decide +kernel
theorem sz10_6_4_failsM : allPairs (failsM3B 65) (enumTrees 6) (enumTrees 4) = true := by decide +kernel
theorem sz10_7_3_failsM : allPairs (failsM3B 30) (enumTrees 7) (enumTrees 3) = true := by decide +kernel
theorem sz10_8_2_failsM : allPairs (failsM3B 30) (enumTrees 8) (enumTrees 2) = true := by decide +kernel
theorem sz10_9_1_failsM : allPairs (failsM3B 30) (enumTrees 9) (enumTrees 1) = true := by decide +kernel

theorem no_M_sz10 {t : TreeTerm} (hsz : treeSize t = 10) :
    ¬ (∀ x : TreeTerm, TreeConv (t ▲ x) (x ▲ x)) := by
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
    · exact failsM3B_sound (allPairs_sound sz10_1_9_failsM (mem_enumTrees 1 f hf) (mem_enumTrees 9 a (by omega)))
    · exact failsM3B_sound (allPairs_sound sz10_2_8_failsM (mem_enumTrees 2 f hf) (mem_enumTrees 8 a (by omega)))
    · exact failsM3B_sound (allPairs_sound sz10_3_7_failsM (mem_enumTrees 3 f hf) (mem_enumTrees 7 a (by omega)))
    · exact failsM3B_sound (allPairs_sound sz10_4_6_failsM (mem_enumTrees 4 f hf) (mem_enumTrees 6 a (by omega)))
    · exact failsM3B_sound (allPairs_sound sz10_5_5_failsM (mem_enumTrees 5 f hf) (mem_enumTrees 5 a (by omega)))
    · exact failsM3B_sound (allPairs_sound sz10_6_4_failsM (mem_enumTrees 6 f hf) (mem_enumTrees 4 a (by omega)))
    · exact failsM3B_sound (allPairs_sound sz10_7_3_failsM (mem_enumTrees 7 f hf) (mem_enumTrees 3 a (by omega)))
    · exact failsM3B_sound (allPairs_sound sz10_8_2_failsM (mem_enumTrees 8 f hf) (mem_enumTrees 2 a (by omega)))
    · exact failsM3B_sound (allPairs_sound sz10_9_1_failsM (mem_enumTrees 9 f hf) (mem_enumTrees 1 a (by omega)))

/-- Checker for size 11: either `t ∈ {omega11_a, omega11_b, omega11_c, omega11_d}` or `failsM3B fuel t = true`. -/
def failsMOrFour (fuel : Nat) (t : TreeTerm) : Bool :=
  (t == omega11_a) || (t == omega11_b) || (t == omega11_c) || (t == omega11_d) || failsM3B fuel t

theorem failsMOrFour_sound {fuel : Nat} {t : TreeTerm} (h : failsMOrFour fuel t = true) :
    ¬ (∀ x : TreeTerm, TreeConv (t ▲ x) (x ▲ x)) := by
  intro hM
  unfold failsMOrFour at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((rfl | rfl) | rfl) | rfl) | hfail
  · exact omega11_a_app_not_WN Δ ⟨Δ ▲ Δ, treeConv_to_normal (.stem .leaf) (hM Δ), .stem .leaf⟩
  · exact omega11_b_app_not_WN Δ ⟨Δ ▲ Δ, treeConv_to_normal (.stem .leaf) (hM Δ), .stem .leaf⟩
  · exact omega11_c_app_not_WN Δ ⟨Δ ▲ Δ, treeConv_to_normal (.stem .leaf) (hM Δ), .stem .leaf⟩
  · exact omega11_d_app_not_WN Δ ⟨Δ ▲ Δ, treeConv_to_normal (.stem .leaf) (hM Δ), .stem .leaf⟩
  · exact failsM3B_sound hfail hM

/-- Size-11 Mockingbird falsification: `(1, 10)` and `(10, 1)` sub-sharded by the 9 size-10 splits
so every `decide +kernel` call stays well under default `maxRecDepth`! -/
theorem sz11_1_10_a_failsM : allPairs (fun a => failsM3B 30 (Δ ▲ a)) (enumTrees 1) (enumTrees 9) = true := by decide +kernel
theorem sz11_1_10_b_failsM : allPairs (fun a => failsM3B 30 (Δ ▲ a)) (enumTrees 2) (enumTrees 8) = true := by decide +kernel
theorem sz11_1_10_c_failsM : allPairs (fun a => failsM3B 30 (Δ ▲ a)) (enumTrees 3) (enumTrees 7) = true := by decide +kernel
theorem sz11_1_10_d_failsM : allPairs (fun a => failsM3B 30 (Δ ▲ a)) (enumTrees 4) (enumTrees 6) = true := by decide +kernel
theorem sz11_1_10_e_failsM : allPairs (fun a => failsM3B 30 (Δ ▲ a)) (enumTrees 5) (enumTrees 5) = true := by decide +kernel
theorem sz11_1_10_f_failsM : allPairs (fun a => failsM3B 65 (Δ ▲ a)) (enumTrees 6) (enumTrees 4) = true := by decide +kernel
theorem sz11_1_10_g_failsM : allPairs (fun a => failsM3B 30 (Δ ▲ a)) (enumTrees 7) (enumTrees 3) = true := by decide +kernel
theorem sz11_1_10_h_failsM : allPairs (fun a => failsM3B 30 (Δ ▲ a)) (enumTrees 8) (enumTrees 2) = true := by decide +kernel
theorem sz11_1_10_i_failsM : allPairs (fun a => failsM3B 30 (Δ ▲ a)) (enumTrees 9) (enumTrees 1) = true := by decide +kernel

theorem sz11_2_9_failsM  : allPairs (failsM3B 30) (enumTrees 2) (enumTrees 9)  = true := by decide +kernel
theorem sz11_3_8_failsM  : allPairs (failsM3B 30) (enumTrees 3) (enumTrees 8)  = true := by decide +kernel
theorem sz11_4_7_failsM  : allPairs (failsM3B 30) (enumTrees 4) (enumTrees 7)  = true := by decide +kernel
theorem sz11_5_6_failsM  : allPairs (failsM3B 30) (enumTrees 5) (enumTrees 6)  = true := by decide +kernel
theorem sz11_6_5_failsM  : allPairs (failsMOrFour 30) (enumTrees 6) (enumTrees 5) = true := by decide +kernel
theorem sz11_7_4_failsM  : allPairs (failsMOrFour 65) (enumTrees 7) (enumTrees 4) = true := by decide +kernel
theorem sz11_8_3_failsM  : allPairs (failsMOrFour 30) (enumTrees 8) (enumTrees 3) = true := by decide +kernel
theorem sz11_9_2_failsM  : allPairs (failsM3B 30) (enumTrees 9) (enumTrees 2)  = true := by decide +kernel

theorem sz11_10_1_a_failsM : allPairs (fun f => failsM3B 30 (f ▲ Δ)) (enumTrees 1) (enumTrees 9) = true := by decide +kernel
theorem sz11_10_1_b_failsM : allPairs (fun f => failsM3B 30 (f ▲ Δ)) (enumTrees 2) (enumTrees 8) = true := by decide +kernel
theorem sz11_10_1_c_failsM : allPairs (fun f => failsM3B 30 (f ▲ Δ)) (enumTrees 3) (enumTrees 7) = true := by decide +kernel
theorem sz11_10_1_d_failsM : allPairs (fun f => failsM3B 30 (f ▲ Δ)) (enumTrees 4) (enumTrees 6) = true := by decide +kernel
theorem sz11_10_1_e_failsM : allPairs (fun f => failsM3B 30 (f ▲ Δ)) (enumTrees 5) (enumTrees 5) = true := by decide +kernel
theorem sz11_10_1_f_failsM : allPairs (fun f => failsM3B 65 (f ▲ Δ)) (enumTrees 6) (enumTrees 4) = true := by decide +kernel
theorem sz11_10_1_g_failsM : allPairs (fun f => failsM3B 30 (f ▲ Δ)) (enumTrees 7) (enumTrees 3) = true := by decide +kernel
theorem sz11_10_1_h_failsM : allPairs (fun f => failsM3B 30 (f ▲ Δ)) (enumTrees 8) (enumTrees 2) = true := by decide +kernel
theorem sz11_10_1_i_failsM : allPairs (fun f => failsM3B 30 (f ▲ Δ)) (enumTrees 9) (enumTrees 1) = true := by decide +kernel

theorem no_M_sz11 {t : TreeTerm} (hsz : treeSize t = 11) :
    ¬ (∀ x : TreeTerm, TreeConv (t ▲ x) (x ▲ x)) := by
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
    · have hfΔ : f = Δ := by
        cases f with
        | node => rfl
        | app x y => have := treeSize_pos x; have := treeSize_pos y; simp [treeSize] at hf; omega
      subst hfΔ
      cases a with
      | node => simp [treeSize] at hsz
      | app a1 a2 =>
        have ha1p := treeSize_pos a1; have ha2p := treeSize_pos a2
        simp only [treeSize] at hsz
        have hsub : treeSize a1 = 1 ∨ treeSize a1 = 2 ∨ treeSize a1 = 3 ∨ treeSize a1 = 4 ∨
            treeSize a1 = 5 ∨ treeSize a1 = 6 ∨ treeSize a1 = 7 ∨ treeSize a1 = 8 ∨
            treeSize a1 = 9 := by omega
        rcases hsub with hs | hs | hs | hs | hs | hs | hs | hs | hs
        · exact failsM3B_sound (allPairs_sound sz11_1_10_a_failsM (mem_enumTrees 1 a1 hs) (mem_enumTrees 9 a2 (by omega)))
        · exact failsM3B_sound (allPairs_sound sz11_1_10_b_failsM (mem_enumTrees 2 a1 hs) (mem_enumTrees 8 a2 (by omega)))
        · exact failsM3B_sound (allPairs_sound sz11_1_10_c_failsM (mem_enumTrees 3 a1 hs) (mem_enumTrees 7 a2 (by omega)))
        · exact failsM3B_sound (allPairs_sound sz11_1_10_d_failsM (mem_enumTrees 4 a1 hs) (mem_enumTrees 6 a2 (by omega)))
        · exact failsM3B_sound (allPairs_sound sz11_1_10_e_failsM (mem_enumTrees 5 a1 hs) (mem_enumTrees 5 a2 (by omega)))
        · exact failsM3B_sound (allPairs_sound sz11_1_10_f_failsM (mem_enumTrees 6 a1 hs) (mem_enumTrees 4 a2 (by omega)))
        · exact failsM3B_sound (allPairs_sound sz11_1_10_g_failsM (mem_enumTrees 7 a1 hs) (mem_enumTrees 3 a2 (by omega)))
        · exact failsM3B_sound (allPairs_sound sz11_1_10_h_failsM (mem_enumTrees 8 a1 hs) (mem_enumTrees 2 a2 (by omega)))
        · exact failsM3B_sound (allPairs_sound sz11_1_10_i_failsM (mem_enumTrees 9 a1 hs) (mem_enumTrees 1 a2 (by omega)))
    · exact failsM3B_sound (allPairs_sound sz11_2_9_failsM (mem_enumTrees 2 f hf) (mem_enumTrees 9 a (by omega)))
    · exact failsM3B_sound (allPairs_sound sz11_3_8_failsM (mem_enumTrees 3 f hf) (mem_enumTrees 8 a (by omega)))
    · exact failsM3B_sound (allPairs_sound sz11_4_7_failsM (mem_enumTrees 4 f hf) (mem_enumTrees 7 a (by omega)))
    · exact failsM3B_sound (allPairs_sound sz11_5_6_failsM (mem_enumTrees 5 f hf) (mem_enumTrees 6 a (by omega)))
    · exact failsMOrFour_sound (allPairs_sound sz11_6_5_failsM (mem_enumTrees 6 f hf) (mem_enumTrees 5 a (by omega)))
    · exact failsMOrFour_sound (allPairs_sound sz11_7_4_failsM (mem_enumTrees 7 f hf) (mem_enumTrees 4 a (by omega)))
    · exact failsMOrFour_sound (allPairs_sound sz11_8_3_failsM (mem_enumTrees 8 f hf) (mem_enumTrees 3 a (by omega)))
    · exact failsM3B_sound (allPairs_sound sz11_9_2_failsM (mem_enumTrees 9 f hf) (mem_enumTrees 2 a (by omega)))
    · have haΔ : a = Δ := by
        cases a with
        | node => rfl
        | app x y => have := treeSize_pos x; have := treeSize_pos y; simp [treeSize] at hsz; omega
      subst haΔ
      cases f with
      | node => simp [treeSize] at hf
      | app f1 f2 =>
        have hf1p := treeSize_pos f1; have hf2p := treeSize_pos f2
        simp only [treeSize] at hf
        have hsub : treeSize f1 = 1 ∨ treeSize f1 = 2 ∨ treeSize f1 = 3 ∨ treeSize f1 = 4 ∨
            treeSize f1 = 5 ∨ treeSize f1 = 6 ∨ treeSize f1 = 7 ∨ treeSize f1 = 8 ∨
            treeSize f1 = 9 := by omega
        rcases hsub with hs | hs | hs | hs | hs | hs | hs | hs | hs
        · exact failsM3B_sound (allPairs_sound sz11_10_1_a_failsM (mem_enumTrees 1 f1 hs) (mem_enumTrees 9 f2 (by omega)))
        · exact failsM3B_sound (allPairs_sound sz11_10_1_b_failsM (mem_enumTrees 2 f1 hs) (mem_enumTrees 8 f2 (by omega)))
        · exact failsM3B_sound (allPairs_sound sz11_10_1_c_failsM (mem_enumTrees 3 f1 hs) (mem_enumTrees 7 f2 (by omega)))
        · exact failsM3B_sound (allPairs_sound sz11_10_1_d_failsM (mem_enumTrees 4 f1 hs) (mem_enumTrees 6 f2 (by omega)))
        · exact failsM3B_sound (allPairs_sound sz11_10_1_e_failsM (mem_enumTrees 5 f1 hs) (mem_enumTrees 5 f2 (by omega)))
        · exact failsM3B_sound (allPairs_sound sz11_10_1_f_failsM (mem_enumTrees 6 f1 hs) (mem_enumTrees 4 f2 (by omega)))
        · exact failsM3B_sound (allPairs_sound sz11_10_1_g_failsM (mem_enumTrees 7 f1 hs) (mem_enumTrees 3 f2 (by omega)))
        · exact failsM3B_sound (allPairs_sound sz11_10_1_h_failsM (mem_enumTrees 8 f1 hs) (mem_enumTrees 2 f2 (by omega)))
        · exact failsM3B_sound (allPairs_sound sz11_10_1_i_failsM (mem_enumTrees 9 f1 hs) (mem_enumTrees 1 f2 (by omega)))

/-- No closed `TreeTerm` of `treeSize t ≤ 11` (evaluated count: 23,714 trees across sizes 1..11)
satisfies `∀ x, TreeConv (t ▲ x) (x ▲ x)`. -/
theorem no_M_le_11 {t : TreeTerm} (hsz : treeSize t ≤ 11) :
    ¬ (∀ x : TreeTerm, TreeConv (t ▲ x) (x ▲ x)) := by
  have hcases : treeSize t ≤ 9 ∨ treeSize t = 10 ∨ treeSize t = 11 := by omega
  rcases hcases with h | h | h
  · exact no_M_le_9 h
  · exact no_M_sz10 h
  · exact no_M_sz11 h

/-- Barry Jay's 12-node self-application combinator `self_apply` (p. 46) / `ω = d{I} I = W_min ▲ I_t`
(pp. 44, 86; equals `M_cycle` definitionally). -/
def M_12 : TreeTerm := W_min ▲ I_t

theorem M_12_size : treeSize M_12 = 12 := rfl

theorem M_12_steps (x : TreeTerm) : TreeSteps (M_12 ▲ x) (x ▲ x) :=
  (W_min_steps I_t x).trans (TreeSteps.appL x (I_t_steps x))

/-- **Least Node Size for Self-Application `t x ≃ x x` in Tree Calculus (`min_M_size_12`)**:
no closed `TreeTerm` of `treeSize ≤ 11` (evaluated count: 23,714 trees) satisfies
`∀ x, TreeConv (t ▲ x) (x ▲ x)`, and Barry Jay's 12-node `M_12 = d{I} I` (pp. 44, 46, 86)
achieves size 12 (uniqueness at size 12 is not proved here). -/
theorem min_M_size_12 :
    (∀ t : TreeTerm, treeSize t ≤ 11 → ¬ (∀ x, TreeConv (t ▲ x) (x ▲ x))) ∧
    (treeSize M_12 = 12 ∧ ∀ x, TreeConv (M_12 ▲ x) (x ▲ x)) :=
  ⟨fun _ h => no_M_le_11 h, ⟨M_12_size, fun x => treeConv_of_steps (M_12_steps x)⟩⟩

end MinMockingbird

/-! ## Part 2: 10-Node Lower Bounds for `B`, `C`, `S` & Improved 19-Node Pure Cycle (`omega19`) -/

section TighterBoundsAndCycle

/-- 2-probe `B` falsifier. -/
def failsB10 (fuel : Nat) (t : TreeTerm) : Bool :=
  (match evalLo? fuel (t ▲ Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ Δ))) with
   | some m => m != (Δ ▲ ((Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ Δ)))) | none => false) ||
  (match evalLo? fuel (t ▲ Δ ▲ (Δ ▲ (Δ ▲ Δ)) ▲ (Δ ▲ Δ)) with
   | some m => m != (Δ ▲ ((Δ ▲ (Δ ▲ Δ)) ▲ (Δ ▲ Δ))) | none => false)

theorem failsB10_sound {fuel : Nat} {t : TreeTerm} (h : failsB10 fuel t = true) :
    ¬ (∀ x y z : TreeTerm, TreeConv (t ▲ x ▲ y ▲ z) (x ▲ (y ▲ z))) := by
  intro hB
  unfold failsB10 at h
  rw [Bool.or_eq_true] at h
  rcases h with h1 | h2
  · cases he : evalLo? fuel (t ▲ Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ Δ))) with
    | none => rw [he] at h1; cases h1
    | some m =>
      rw [he] at h1
      exact not_treeConv_of_evalLo he (.stem (.fork .leaf (.stem (.stem .leaf))))
        (by simp at h1; exact h1) (hB Δ (Δ ▲ Δ) (Δ ▲ (Δ ▲ Δ)))
  · cases he : evalLo? fuel (t ▲ Δ ▲ (Δ ▲ (Δ ▲ Δ)) ▲ (Δ ▲ Δ)) with
    | none => rw [he] at h2; cases h2
    | some m =>
      rw [he] at h2
      exact not_treeConv_of_evalLo he (.stem (.fork (.stem .leaf) (.stem .leaf)))
        (by simp at h2; exact h2) (hB Δ (Δ ▲ (Δ ▲ Δ)) (Δ ▲ Δ))

/-- 2-probe `C` falsifier. -/
def failsC10 (fuel : Nat) (t : TreeTerm) : Bool :=
  (match evalLo? fuel (t ▲ Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ Δ))) with
   | some m => m != (Δ ▲ (Δ ▲ (Δ ▲ Δ)) ▲ (Δ ▲ Δ)) | none => false) ||
  (match evalLo? fuel (t ▲ Δ ▲ (Δ ▲ (Δ ▲ Δ)) ▲ (Δ ▲ Δ)) with
   | some m => m != (Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ Δ))) | none => false)

theorem failsC10_sound {fuel : Nat} {t : TreeTerm} (h : failsC10 fuel t = true) :
    ¬ (∀ x y z : TreeTerm, TreeConv (t ▲ x ▲ y ▲ z) (x ▲ z ▲ y)) := by
  intro hC
  unfold failsC10 at h
  rw [Bool.or_eq_true] at h
  rcases h with h1 | h2
  · cases he : evalLo? fuel (t ▲ Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ Δ))) with
    | none => rw [he] at h1; cases h1
    | some m =>
      rw [he] at h1
      exact not_treeConv_of_evalLo he (.fork (.stem (.stem .leaf)) (.stem .leaf))
        (by simp at h1; exact h1) (hC Δ (Δ ▲ Δ) (Δ ▲ (Δ ▲ Δ)))
  · cases he : evalLo? fuel (t ▲ Δ ▲ (Δ ▲ (Δ ▲ Δ)) ▲ (Δ ▲ Δ)) with
    | none => rw [he] at h2; cases h2
    | some m =>
      rw [he] at h2
      exact not_treeConv_of_evalLo he (.fork (.stem .leaf) (.stem (.stem .leaf)))
        (by simp at h2; exact h2) (hC Δ (Δ ▲ (Δ ▲ Δ)) (Δ ▲ Δ))

/-- 2-probe `S` falsifier. -/
def failsS10 (fuel : Nat) (t : TreeTerm) : Bool :=
  (match evalLo? fuel (t ▲ Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ Δ))) with
   | some m => m != ((Δ ▲ (Δ ▲ (Δ ▲ Δ))) ▲ ((Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ Δ)))) | none => false) ||
  (match evalLo? fuel (t ▲ Δ ▲ (Δ ▲ (Δ ▲ Δ)) ▲ (Δ ▲ Δ)) with
   | some m => m != ((Δ ▲ (Δ ▲ Δ)) ▲ ((Δ ▲ (Δ ▲ Δ)) ▲ (Δ ▲ Δ))) | none => false)

theorem failsS10_sound {fuel : Nat} {t : TreeTerm} (h : failsS10 fuel t = true) :
    ¬ (∀ x y z : TreeTerm, TreeConv (t ▲ x ▲ y ▲ z) ((x ▲ z) ▲ (y ▲ z))) := by
  intro hS
  unfold failsS10 at h
  rw [Bool.or_eq_true] at h
  rcases h with h1 | h2
  · cases he : evalLo? fuel (t ▲ Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ Δ))) with
    | none => rw [he] at h1; cases h1
    | some m =>
      rw [he] at h1
      exact not_treeConv_of_evalLo he
        (.fork (.stem (.stem .leaf)) (.fork .leaf (.stem (.stem .leaf))))
        (by simp at h1; exact h1) (hS Δ (Δ ▲ Δ) (Δ ▲ (Δ ▲ Δ)))
  · cases he : evalLo? fuel (t ▲ Δ ▲ (Δ ▲ (Δ ▲ Δ)) ▲ (Δ ▲ Δ)) with
    | none => rw [he] at h2; cases h2
    | some m =>
      rw [he] at h2
      exact not_treeConv_of_evalLo he
        (.fork (.stem .leaf) (.fork (.stem .leaf) (.stem .leaf)))
        (by simp at h2; exact h2) (hS Δ (Δ ▲ (Δ ▲ Δ)) (Δ ▲ Δ))

theorem sz10_1_9_failsB : allPairs (failsB10 30) (enumTrees 1) (enumTrees 9) = true := by decide +kernel
theorem sz10_2_8_failsB : allPairs (failsB10 30) (enumTrees 2) (enumTrees 8) = true := by decide +kernel
theorem sz10_3_7_failsB : allPairs (failsB10 30) (enumTrees 3) (enumTrees 7) = true := by decide +kernel
theorem sz10_4_6_failsB : allPairs (failsB10 30) (enumTrees 4) (enumTrees 6) = true := by decide +kernel
theorem sz10_5_5_failsB : allPairs (failsB10 30) (enumTrees 5) (enumTrees 5) = true := by decide +kernel
theorem sz10_6_4_failsB : allPairs (failsB10 65) (enumTrees 6) (enumTrees 4) = true := by decide +kernel
theorem sz10_7_3_failsB : allPairs (failsB10 30) (enumTrees 7) (enumTrees 3) = true := by decide +kernel
theorem sz10_8_2_failsB : allPairs (failsB10 30) (enumTrees 8) (enumTrees 2) = true := by decide +kernel
theorem sz10_9_1_failsB : allPairs (failsB10 30) (enumTrees 9) (enumTrees 1) = true := by decide +kernel

theorem sz10_1_9_failsC : allPairs (failsC10 30) (enumTrees 1) (enumTrees 9) = true := by decide +kernel
theorem sz10_2_8_failsC : allPairs (failsC10 30) (enumTrees 2) (enumTrees 8) = true := by decide +kernel
theorem sz10_3_7_failsC : allPairs (failsC10 30) (enumTrees 3) (enumTrees 7) = true := by decide +kernel
theorem sz10_4_6_failsC : allPairs (failsC10 30) (enumTrees 4) (enumTrees 6) = true := by decide +kernel
theorem sz10_5_5_failsC : allPairs (failsC10 30) (enumTrees 5) (enumTrees 5) = true := by decide +kernel
theorem sz10_6_4_failsC : allPairs (failsC10 65) (enumTrees 6) (enumTrees 4) = true := by decide +kernel
theorem sz10_7_3_failsC : allPairs (failsC10 30) (enumTrees 7) (enumTrees 3) = true := by decide +kernel
theorem sz10_8_2_failsC : allPairs (failsC10 30) (enumTrees 8) (enumTrees 2) = true := by decide +kernel
theorem sz10_9_1_failsC : allPairs (failsC10 30) (enumTrees 9) (enumTrees 1) = true := by decide +kernel

theorem sz10_1_9_failsS : allPairs (failsS10 30) (enumTrees 1) (enumTrees 9) = true := by decide +kernel
theorem sz10_2_8_failsS : allPairs (failsS10 30) (enumTrees 2) (enumTrees 8) = true := by decide +kernel
theorem sz10_3_7_failsS : allPairs (failsS10 30) (enumTrees 3) (enumTrees 7) = true := by decide +kernel
theorem sz10_4_6_failsS : allPairs (failsS10 30) (enumTrees 4) (enumTrees 6) = true := by decide +kernel
theorem sz10_5_5_failsS : allPairs (failsS10 30) (enumTrees 5) (enumTrees 5) = true := by decide +kernel
theorem sz10_6_4_failsS : allPairs (failsS10 65) (enumTrees 6) (enumTrees 4) = true := by decide +kernel
theorem sz10_7_3_failsS : allPairs (failsS10 30) (enumTrees 7) (enumTrees 3) = true := by decide +kernel
theorem sz10_8_2_failsS : allPairs (failsS10 30) (enumTrees 8) (enumTrees 2) = true := by decide +kernel
theorem sz10_9_1_failsS : allPairs (failsS10 30) (enumTrees 9) (enumTrees 1) = true := by decide +kernel

/-- No closed `TreeTerm` of `treeSize t ≤ 10` (evaluated count: 6,918 trees) satisfies
`t x y z ≃ x (y z)` (lower bound only; Jay's `B` on p. 40 is `f y x`). -/
theorem no_B_le_10 {t : TreeTerm} (hsz : treeSize t ≤ 10) :
    ¬ (∀ x y z : TreeTerm, TreeConv (t ▲ x ▲ y ▲ z) (x ▲ (y ▲ z))) := by
  have hcases : treeSize t ≤ 9 ∨ treeSize t = 10 := by omega
  rcases hcases with h | h
  · exact no_B_le_9 h
  · cases t with
    | node => simp [treeSize] at h
    | app f a =>
      have hf1 := treeSize_pos f; have ha1 := treeSize_pos a; simp only [treeSize] at h
      have hsub : treeSize f = 1 ∨ treeSize f = 2 ∨ treeSize f = 3 ∨ treeSize f = 4 ∨
          treeSize f = 5 ∨ treeSize f = 6 ∨ treeSize f = 7 ∨ treeSize f = 8 ∨ treeSize f = 9 := by omega
      rcases hsub with hf | hf | hf | hf | hf | hf | hf | hf | hf
      · exact failsB10_sound (allPairs_sound sz10_1_9_failsB (mem_enumTrees 1 f hf) (mem_enumTrees 9 a (by omega)))
      · exact failsB10_sound (allPairs_sound sz10_2_8_failsB (mem_enumTrees 2 f hf) (mem_enumTrees 8 a (by omega)))
      · exact failsB10_sound (allPairs_sound sz10_3_7_failsB (mem_enumTrees 3 f hf) (mem_enumTrees 7 a (by omega)))
      · exact failsB10_sound (allPairs_sound sz10_4_6_failsB (mem_enumTrees 4 f hf) (mem_enumTrees 6 a (by omega)))
      · exact failsB10_sound (allPairs_sound sz10_5_5_failsB (mem_enumTrees 5 f hf) (mem_enumTrees 5 a (by omega)))
      · exact failsB10_sound (allPairs_sound sz10_6_4_failsB (mem_enumTrees 6 f hf) (mem_enumTrees 4 a (by omega)))
      · exact failsB10_sound (allPairs_sound sz10_7_3_failsB (mem_enumTrees 7 f hf) (mem_enumTrees 3 a (by omega)))
      · exact failsB10_sound (allPairs_sound sz10_8_2_failsB (mem_enumTrees 8 f hf) (mem_enumTrees 2 a (by omega)))
      · exact failsB10_sound (allPairs_sound sz10_9_1_failsB (mem_enumTrees 9 f hf) (mem_enumTrees 1 a (by omega)))

/-- No closed `TreeTerm` of `treeSize t ≤ 10` (evaluated count: 6,918 trees) satisfies
`t x y z ≃ x z y` (lower bound only; Jay's `C` on p. 40 is `g (f x)`). -/
theorem no_C_le_10 {t : TreeTerm} (hsz : treeSize t ≤ 10) :
    ¬ (∀ x y z : TreeTerm, TreeConv (t ▲ x ▲ y ▲ z) (x ▲ z ▲ y)) := by
  have hcases : treeSize t ≤ 9 ∨ treeSize t = 10 := by omega
  rcases hcases with h | h
  · exact no_C_le_9 h
  · cases t with
    | node => simp [treeSize] at h
    | app f a =>
      have hf1 := treeSize_pos f; have ha1 := treeSize_pos a; simp only [treeSize] at h
      have hsub : treeSize f = 1 ∨ treeSize f = 2 ∨ treeSize f = 3 ∨ treeSize f = 4 ∨
          treeSize f = 5 ∨ treeSize f = 6 ∨ treeSize f = 7 ∨ treeSize f = 8 ∨ treeSize f = 9 := by omega
      rcases hsub with hf | hf | hf | hf | hf | hf | hf | hf | hf
      · exact failsC10_sound (allPairs_sound sz10_1_9_failsC (mem_enumTrees 1 f hf) (mem_enumTrees 9 a (by omega)))
      · exact failsC10_sound (allPairs_sound sz10_2_8_failsC (mem_enumTrees 2 f hf) (mem_enumTrees 8 a (by omega)))
      · exact failsC10_sound (allPairs_sound sz10_3_7_failsC (mem_enumTrees 3 f hf) (mem_enumTrees 7 a (by omega)))
      · exact failsC10_sound (allPairs_sound sz10_4_6_failsC (mem_enumTrees 4 f hf) (mem_enumTrees 6 a (by omega)))
      · exact failsC10_sound (allPairs_sound sz10_5_5_failsC (mem_enumTrees 5 f hf) (mem_enumTrees 5 a (by omega)))
      · exact failsC10_sound (allPairs_sound sz10_6_4_failsC (mem_enumTrees 6 f hf) (mem_enumTrees 4 a (by omega)))
      · exact failsC10_sound (allPairs_sound sz10_7_3_failsC (mem_enumTrees 7 f hf) (mem_enumTrees 3 a (by omega)))
      · exact failsC10_sound (allPairs_sound sz10_8_2_failsC (mem_enumTrees 8 f hf) (mem_enumTrees 2 a (by omega)))
      · exact failsC10_sound (allPairs_sound sz10_9_1_failsC (mem_enumTrees 9 f hf) (mem_enumTrees 1 a (by omega)))

/-- No closed `TreeTerm` of `treeSize t ≤ 10` (evaluated count: 6,918 trees) satisfies
`t x y z ≃ (x z) (y z)` (lower bound only; Jay's `S` (3.1) p. 30 has 22 nodes). -/
theorem no_S_le_10 {t : TreeTerm} (hsz : treeSize t ≤ 10) :
    ¬ (∀ x y z : TreeTerm, TreeConv (t ▲ x ▲ y ▲ z) ((x ▲ z) ▲ (y ▲ z))) := by
  have hcases : treeSize t ≤ 9 ∨ treeSize t = 10 := by omega
  rcases hcases with h | h
  · exact no_S_le_9 h
  · cases t with
    | node => simp [treeSize] at h
    | app f a =>
      have hf1 := treeSize_pos f; have ha1 := treeSize_pos a; simp only [treeSize] at h
      have hsub : treeSize f = 1 ∨ treeSize f = 2 ∨ treeSize f = 3 ∨ treeSize f = 4 ∨
          treeSize f = 5 ∨ treeSize f = 6 ∨ treeSize f = 7 ∨ treeSize f = 8 ∨ treeSize f = 9 := by omega
      rcases hsub with hf | hf | hf | hf | hf | hf | hf | hf | hf
      · exact failsS10_sound (allPairs_sound sz10_1_9_failsS (mem_enumTrees 1 f hf) (mem_enumTrees 9 a (by omega)))
      · exact failsS10_sound (allPairs_sound sz10_2_8_failsS (mem_enumTrees 2 f hf) (mem_enumTrees 8 a (by omega)))
      · exact failsS10_sound (allPairs_sound sz10_3_7_failsS (mem_enumTrees 3 f hf) (mem_enumTrees 7 a (by omega)))
      · exact failsS10_sound (allPairs_sound sz10_4_6_failsS (mem_enumTrees 4 f hf) (mem_enumTrees 6 a (by omega)))
      · exact failsS10_sound (allPairs_sound sz10_5_5_failsS (mem_enumTrees 5 f hf) (mem_enumTrees 5 a (by omega)))
      · exact failsS10_sound (allPairs_sound sz10_6_4_failsS (mem_enumTrees 6 f hf) (mem_enumTrees 4 a (by omega)))
      · exact failsS10_sound (allPairs_sound sz10_7_3_failsS (mem_enumTrees 7 f hf) (mem_enumTrees 3 a (by omega)))
      · exact failsS10_sound (allPairs_sound sz10_8_2_failsS (mem_enumTrees 8 f hf) (mem_enumTrees 2 a (by omega)))
      · exact failsS10_sound (allPairs_sound sz10_9_1_failsS (mem_enumTrees 9 f hf) (mem_enumTrees 1 a (by omega)))

/-! ### 19-Node, 5-Step Non-Normalizing Pure Self-Reproducing Cycle (`omega19`) -/

/-- Head component of `omega19` (7 nodes; equals `TreeAtlas.sfCoreA` definitionally):
`Δ ▲ (Δ ▲ (Δ ▲ Δ)) ▲ (Δ ▲ (Δ ▲ Δ))`. -/
def omega19Head : TreeTerm := Δ ▲ (Δ ▲ (Δ ▲ Δ)) ▲ (Δ ▲ (Δ ▲ Δ))

/-- Argument component of `omega19` (12 nodes): `Δ ▲ (Δ ▲ Δ ▲ (Δ ▲ Δ ▲ omega19Head))`. -/
def omega19Arg : TreeTerm := Δ ▲ (Δ ▲ Δ ▲ (Δ ▲ Δ ▲ omega19Head))

/-- **19-node pure self-reproducing cycle (`omega19`)** in Tree Calculus (`Δ`):
`omega19 = sfCoreA ▲ (Δ ▲ (K_t ▲ (K_t ▲ sfCoreA)))`, returning literally to itself in 5 steps. -/
def omega19 : TreeTerm := omega19Head ▲ omega19Arg

theorem omega19_size : treeSize omega19 = 19 := rfl

/-- **`omega19_cycle_steps`**: `omega19` reduces literally to `omega19` in 5 `TreeStep`s
(`stem`, `stem`, `fork`, `fork`, `kernel`/`leaf`). -/
theorem omega19_cycle_steps : TreeStepsPlus omega19 omega19 := by
  have s1 : TreeStep omega19
      (((Δ ▲ (Δ ▲ Δ)) ▲ omega19Arg) ▲ ((Δ ▲ Δ) ▲ omega19Arg)) :=
    .stem (Δ ▲ Δ) (Δ ▲ (Δ ▲ Δ)) omega19Arg
  have s2 : TreeStep (((Δ ▲ (Δ ▲ Δ)) ▲ omega19Arg) ▲ ((Δ ▲ Δ) ▲ omega19Arg))
      ((omega19Arg ▲ ((Δ ▲ Δ) ▲ omega19Arg)) ▲ (Δ ▲ ((Δ ▲ Δ) ▲ omega19Arg))) :=
    .stem Δ omega19Arg ((Δ ▲ Δ) ▲ omega19Arg)
  have s3 : TreeStep ((omega19Arg ▲ ((Δ ▲ Δ) ▲ omega19Arg)) ▲ (Δ ▲ ((Δ ▲ Δ) ▲ omega19Arg)))
      (((Δ ▲ ((Δ ▲ Δ) ▲ omega19Arg)) ▲ Δ) ▲ (Δ ▲ Δ ▲ omega19Head)) :=
    .fork Δ (Δ ▲ Δ ▲ omega19Head) ((Δ ▲ Δ) ▲ omega19Arg) (Δ ▲ ((Δ ▲ Δ) ▲ omega19Arg))
  have s4 : TreeStep (((Δ ▲ ((Δ ▲ Δ) ▲ omega19Arg)) ▲ Δ) ▲ (Δ ▲ Δ ▲ omega19Head))
      (((Δ ▲ Δ ▲ omega19Head) ▲ Δ) ▲ omega19Arg) :=
    .fork Δ omega19Arg Δ (Δ ▲ Δ ▲ omega19Head)
  have s5 : TreeStep (((Δ ▲ Δ ▲ omega19Head) ▲ Δ) ▲ omega19Arg) omega19 :=
    .appL omega19Arg (.leaf omega19Head Δ)
  exact .step s1 (.step s2 (.step s3 (.step s4 (.single s5))))

/-- The 5 trees forming the deterministic cycle of `omega19`. -/
def omega19Orbit : List TreeTerm :=
  [ omega19,
    ((Δ ▲ (Δ ▲ Δ)) ▲ omega19Arg) ▲ ((Δ ▲ Δ) ▲ omega19Arg),
    (omega19Arg ▲ ((Δ ▲ Δ) ▲ omega19Arg)) ▲ (Δ ▲ ((Δ ▲ Δ) ▲ omega19Arg)),
    ((Δ ▲ ((Δ ▲ Δ) ▲ omega19Arg)) ▲ Δ) ▲ (Δ ▲ Δ ▲ omega19Head),
    ((Δ ▲ Δ ▲ omega19Head) ▲ Δ) ▲ omega19Arg ]

theorem omega19Orbit_closed :
    omega19Orbit.all (fun t => !(allSteps t).isEmpty && (allSteps t).all (fun u => omega19Orbit.contains u)) = true := by
  decide +kernel

/-- **`omega19_not_WN`**: `omega19` has NO normal form (every 1-step reduct of every tree in
`omega19Orbit` stays inside `omega19Orbit` and has a further step). -/
theorem omega19_not_WN : ¬ TreeWN omega19 := by
  have hstep : ∀ {t u : TreeTerm}, t ∈ omega19Orbit → TreeStep t u → u ∈ omega19Orbit := by
    intro t u ht htu
    have hall := List.all_eq_true.mp omega19Orbit_closed t ht
    rw [Bool.and_eq_true] at hall
    have hmem := List.all_eq_true.mp hall.2 u (allSteps_complete htu)
    simpa [List.contains_iff_mem] using hmem
  have hsteps : ∀ {t u : TreeTerm}, t ∈ omega19Orbit → TreeSteps t u → u ∈ omega19Orbit := by
    intro t u ht hts
    induction hts with
    | refl _ => exact ht
    | step h1 _ ih => exact ih (hstep ht h1)
  rintro ⟨M, hM, hMn⟩
  have hMin : M ∈ omega19Orbit := hsteps (by simp [omega19Orbit]) hM
  have hall := List.all_eq_true.mp omega19Orbit_closed M hMin
  rw [Bool.and_eq_true] at hall
  have hne : (allSteps M).isEmpty = false := by simpa using hall.1
  have hlo : loStep? M = none := by
    cases h : loStep? M with
    | none => rfl
    | some u => exact False.elim ((treeNorm_iff_normal M).mp hMn u (loStep?_sound h))
  cases hlist : allSteps M with
  | nil => rw [hlist] at hne; cases hne
  | cons u _ =>
    have hstepM : TreeStep M u := by
      -- Since `loStep? M = none`, `TreeNorm M`, so `M` has no `TreeStep`; contradict via `allSteps_sound`!
      have : loStep? M ≠ none := by
        cases h2 : loStep? M with
        | none =>
          have hnorm : TreeNorm M := loStep?_none_norm h2
          -- Every normal tree has `allSteps M = []`
          have hnil : allSteps M = [] := by
            clear hlist hne hMin hall hM hMn hlo h2
            induction hnorm with
            | leaf => rfl
            | stem _ ih => simp [allSteps, rootStep?, ih]
            | fork _ _ ih1 ih2 => simp [allSteps, rootStep?, ih1, ih2]
          rw [hnil] at hlist; cases hlist
        | some _ => simp
      exact False.elim (this hlo)
    exact (treeNorm_iff_normal M).mp hMn u hstepM

/-- No closed `TreeTerm` of `treeSize t ≤ 10` (evaluated count: 6,918 trees) has a pure cycle
`TreeStepsPlus t t` (immediate from `TreeAtlas.tree_le_10_SN`). -/
theorem no_pure_cycle_le_10 {t : TreeTerm} (hsz : treeSize t ≤ 10) : ¬ TreeStepsPlus t t := by
  intro hcyc
  have hacc : Acc (fun u v => TreeStepsPlus v u) t := treeSN_to_accPlus (tree_le_10_SN hsz)
  have hloop : ∀ u, Acc (fun a b => TreeStepsPlus b a) u → TreeStepsPlus u u → False := by
    intro u ha
    induction ha with
    | intro x _ ih => intro hx; exact ih x hx hx
  exact hloop t hacc hcyc

end TighterBoundsAndCycle

/-! ## Part 3: μ-Recursive Undecidability in `{S, F}` -/

section SFClassicalUndecidability

/-- Injective numbering `encSF : SFTerm → Nat`:
`encSF .S = 0`, `encSF .F = 1`, `encSF (f ⋆ a) = 2 ^ encSF f * (2 * encSF a + 1) + 1` (`≥ 2`). -/
def encSF : SFTerm → Nat
  | .S => 0
  | .F => 1
  | .app f a => 2 ^ encSF f * (2 * encSF a + 1) + 1

theorem encSF_app_ge2 (f a : SFTerm) : 2 ≤ encSF (f ⋆ a) := by
  simp only [encSF]
  have hp : 0 < 2 ^ encSF f := Nat.pow_pos (by omega)
  have hm : 0 < 2 ^ encSF f * (2 * encSF a + 1) := Nat.mul_pos hp (by omega)
  omega

/-- `encSF` is injective on all closed `SFTerm`s. -/
theorem encSF_inj : ∀ {t u : SFTerm}, encSF t = encSF u → t = u := by
  intro t
  induction t with
  | S =>
    intro u h
    cases u with
    | S => rfl
    | F => simp [encSF] at h
    | app f a =>
      have hg := encSF_app_ge2 f a
      simp only [encSF] at h hg; exact False.elim (by omega)
  | F =>
    intro u h
    cases u with
    | S => simp [encSF] at h
    | F => rfl
    | app f a =>
      have hg := encSF_app_ge2 f a
      simp only [encSF] at h hg; exact False.elim (by omega)
  | app f a ihf iha =>
    intro u h
    cases u with
    | S =>
      have hg := encSF_app_ge2 f a
      simp only [encSF] at h hg; exact False.elim (by omega)
    | F =>
      have hg := encSF_app_ge2 f a
      simp only [encSF] at h hg; exact False.elim (by omega)
    | app f' a' =>
      simp only [encSF] at h
      have h' : 2 ^ encSF f * (2 * encSF a + 1) = 2 ^ encSF f' * (2 * encSF a' + 1) := by omega
      obtain ⟨hf, ha⟩ := pairPow2_inj h'
      rw [ihf hf, iha ha]

/-- Jay's chain numerals (`Δ^n Δ`, book p. 27, Ex. 6 p. 37) lifted into `{S, F}` via
`TreeIntensional.trTree_SF` (note: these lifted `{S, F}` terms are not normal `SFTerm`s). -/
def scottSF (n : Nat) : SFTerm := trTree_SF (scottT n)

/-- Fork-encoded argument lists lifted into `{S, F}` via `TreeIntensional.trTree_SF`. -/
def listSF (xs : List Nat) : SFTerm := trTree_SF (listT (xs.map scottT))

/-- Compile any `MuRec` function `f` into `{S, F}` via `trTree_SF ∘ compileMu`. -/
def compileMuSF (f : MuRec) : SFTerm := trTree_SF (compileMu f)

/-- **One-Directional Soundness of `compileMuSF` (`compileMuSF_sound`)**:
computes every defined value of `f` (lifted from `TreeRepresentability.compileMu_sound` via
`TreeIntensional.trTree_SF_steps`; converse is false for non-strict composition / empty `succ`,
as in `TreeRepresentability`). -/
theorem compileMuSF_sound {f : MuRec} {xs : List Nat} {v : Nat} (hev : MuEval f xs v) :
    SFSteps (compileMuSF f ⋆ listSF xs) (scottSF v) :=
  trTree_SF_steps (compileMu_sound hev)

/-- `{S, F}` pairing combinator for `encSF`: `pairEncSF ⋆ scottSF a ⋆ scottSF b →* scottSF (2 ^ a * (2 * b + 1) + 1)`. -/
def pairEncSF : SFTerm := trTree_SF (B_t ▲ (B_t ▲ Δ) ▲ pairEncT)

theorem pairEncSF_spec (a b : Nat) :
    SFSteps (pairEncSF ⋆ scottSF a ⋆ scottSF b) (scottSF (2 ^ a * (2 * b + 1) + 1)) := by
  have ht : TreeSteps ((B_t ▲ (B_t ▲ Δ) ▲ pairEncT) ▲ scottT a ▲ scottT b)
      (scottT (2 ^ a * (2 * b + 1) + 1)) :=
    (TreeSteps.appL (scottT b) (B_t_steps (B_t ▲ Δ) pairEncT (scottT a))).trans
      ((B_t_steps Δ (pairEncT ▲ scottT a) (scottT b)).trans
        (TreeSteps.appR Δ (pairEncT_spec a b)))
  exact trTree_SF_steps ht

/-- Helper for `astToNatSF` app branch: `astToNatSFApp ⋆ r ⋆ qf ⋆ qa →* pairEncSF ⋆ (r ⋆ qf) ⋆ (r ⋆ qa)`. -/
def astToNatSFApp : SFTerm :=
  .S ⋆ (B_sf ⋆ B_sf ⋆ (C_sf ⋆ (B_sf ⋆ B_sf ⋆ pairEncSF))) ⋆ I_sf

theorem astToNatSFApp_steps (r qf qa : SFTerm) :
    SFSteps (astToNatSFApp ⋆ r ⋆ qf ⋆ qa) (pairEncSF ⋆ (r ⋆ qf) ⋆ (r ⋆ qa)) := by
  have h1 : SFSteps (astToNatSFApp ⋆ r)
      (B_sf ⋆ (C_sf ⋆ (B_sf ⋆ B_sf ⋆ pairEncSF) ⋆ r) ⋆ r) :=
    (SFSteps.single (.S (B_sf ⋆ B_sf ⋆ (C_sf ⋆ (B_sf ⋆ B_sf ⋆ pairEncSF))) I_sf r)).trans
      (SFSteps.app (B_sf_steps B_sf (C_sf ⋆ (B_sf ⋆ B_sf ⋆ pairEncSF)) r) (I_sf_steps r))
  have h2 : SFSteps (B_sf ⋆ (C_sf ⋆ (B_sf ⋆ B_sf ⋆ pairEncSF) ⋆ r) ⋆ r ⋆ qf ⋆ qa)
      (pairEncSF ⋆ (r ⋆ qf) ⋆ (r ⋆ qa)) :=
    (SFSteps.appL qa (B_sf_steps (C_sf ⋆ (B_sf ⋆ B_sf ⋆ pairEncSF) ⋆ r) r qf)).trans
      ((SFSteps.appL qa (C_sf_steps (B_sf ⋆ B_sf ⋆ pairEncSF) r (r ⋆ qf))).trans
        ((SFSteps.appL qa (SFSteps.appL r (B_sf_steps B_sf pairEncSF (r ⋆ qf)))).trans
          (B_sf_steps (pairEncSF ⋆ (r ⋆ qf)) r qa)))
  exact (SFSteps.appL qa (SFSteps.appL qf h1)).trans h2

/-- One-step recursion body for `astToNatSF`:
`astToNatSFStep ⋆ r ⋆ q →* q ⋆ scottSF 0 ⋆ scottSF 1 ⋆ (astToNatSFApp ⋆ r)`. -/
def astToNatSFStep : SFTerm :=
  B_sf ⋆ (C_sf ⋆ (C_sf ⋆ (C_sf ⋆ I_sf ⋆ scottSF 0) ⋆ scottSF 1)) ⋆ astToNatSFApp

theorem astToNatSFStep_steps (r q : SFTerm) :
    SFSteps (astToNatSFStep ⋆ r ⋆ q) (q ⋆ scottSF 0 ⋆ scottSF 1 ⋆ (astToNatSFApp ⋆ r)) :=
  (SFSteps.appL q (B_sf_steps (C_sf ⋆ (C_sf ⋆ (C_sf ⋆ I_sf ⋆ scottSF 0) ⋆ scottSF 1)) astToNatSFApp r)).trans
    ((C_sf_steps (C_sf ⋆ (C_sf ⋆ I_sf ⋆ scottSF 0) ⋆ scottSF 1) (astToNatSFApp ⋆ r) q).trans
      (SFSteps.appL (astToNatSFApp ⋆ r)
        ((C_sf_steps (C_sf ⋆ I_sf ⋆ scottSF 0) (scottSF 1) q).trans
          (SFSteps.appL (scottSF 1)
            ((C_sf_steps I_sf (scottSF 0) q).trans (SFSteps.appL (scottSF 0) (I_sf_steps q)))))))

/-- Internal `{S, F}` AST-to-Gödel-code encoder `astToNatSF := Theta_sf ⋆ astToNatSFStep`. -/
def astToNatSF : SFTerm := Theta_sf ⋆ astToNatSFStep

/-- **`astToNatSF_spec`**: `astToNatSF ⋆ astSF t →* scottSF (encSF t)` for EVERY closed `SFTerm` `t`. -/
theorem astToNatSF_spec (t : SFTerm) :
    SFSteps (astToNatSF ⋆ astSF t) (scottSF (encSF t)) := by
  have hunf : ∀ q : SFTerm,
      SFSteps (astToNatSF ⋆ q) (q ⋆ scottSF 0 ⋆ scottSF 1 ⋆ (astToNatSFApp ⋆ astToNatSF)) :=
    fun q =>
      (SFSteps.appL q (Theta_sf_steps astToNatSFStep)).trans (astToNatSFStep_steps astToNatSF q)
  induction t with
  | S =>
    exact (hunf astS).trans (astS_steps (scottSF 0) (scottSF 1) (astToNatSFApp ⋆ astToNatSF))
  | F =>
    exact (hunf astF).trans (astF_steps (scottSF 0) (scottSF 1) (astToNatSFApp ⋆ astToNatSF))
  | app f a ihf iha =>
    exact ((hunf (mkAstApp (astSF f) (astSF a))).trans
      (mkAstApp_steps (astSF f) (astSF a) (scottSF 0) (scottSF 1) (astToNatSFApp ⋆ astToNatSF))).trans
      ((astToNatSFApp_steps astToNatSF (astSF f) (astSF a)).trans
        ((SFSteps.app (SFSteps.appR pairEncSF ihf) iha).trans
          (pairEncSF_spec (encSF f) (encSF a))))

/-- Convert `scottSF n` into `{S, F}` booleans `trueSF := K_sf` / `falseSF := K_sf ⋆ I_sf`. -/
def scottToBoolSF : SFTerm :=
  B_sf ⋆ (C_sf ⋆ (C_sf ⋆ I_sf ⋆ K_sf) ⋆ (K_sf ⋆ I_sf)) ⋆ trTree_SF scottToBoolT

theorem scottToBoolSF_zero : SFSteps (scottToBoolSF ⋆ scottSF 0) (K_sf ⋆ I_sf) := by
  have h1 := B_sf_steps (C_sf ⋆ (C_sf ⋆ I_sf ⋆ K_sf) ⋆ (K_sf ⋆ I_sf)) (trTree_SF scottToBoolT) (scottSF 0)
  have h2 := SFSteps.appR (C_sf ⋆ (C_sf ⋆ I_sf ⋆ K_sf) ⋆ (K_sf ⋆ I_sf)) (trTree_SF_steps scottToBoolT_zero)
  have h3 := (C_sf_steps (C_sf ⋆ I_sf ⋆ K_sf) (K_sf ⋆ I_sf) (trTree_SF falseT)).trans
    (SFSteps.appL (K_sf ⋆ I_sf) ((C_sf_steps I_sf K_sf (trTree_SF falseT)).trans
      (SFSteps.appL K_sf (I_sf_steps (trTree_SF falseT)))))
  have h4 : SFSteps (trTree_SF falseT ⋆ K_sf ⋆ (K_sf ⋆ I_sf)) (K_sf ⋆ I_sf) :=
    (SFSteps.appL (K_sf ⋆ I_sf) (Delta_sf_leaf (trTree_SF I_t) K_sf)).trans
      ((Delta_sf_stem Delta_sf (Delta_sf ⋆ Delta_sf) (K_sf ⋆ I_sf)).trans
        (Delta_sf_leaf (K_sf ⋆ I_sf) (Delta_sf ⋆ (K_sf ⋆ I_sf))))
  exact h1.trans (h2.trans (h3.trans h4))

theorem scottToBoolSF_succ (n : Nat) : SFSteps (scottToBoolSF ⋆ scottSF (n + 1)) K_sf := by
  have h1 := B_sf_steps (C_sf ⋆ (C_sf ⋆ I_sf ⋆ K_sf) ⋆ (K_sf ⋆ I_sf)) (trTree_SF scottToBoolT) (scottSF (n + 1))
  have h2 := SFSteps.appR (C_sf ⋆ (C_sf ⋆ I_sf ⋆ K_sf) ⋆ (K_sf ⋆ I_sf)) (trTree_SF_steps (scottToBoolT_succ n))
  have h3 := (C_sf_steps (C_sf ⋆ I_sf ⋆ K_sf) (K_sf ⋆ I_sf) (trTree_SF trueT)).trans
    (SFSteps.appL (K_sf ⋆ I_sf) ((C_sf_steps I_sf K_sf (trTree_SF trueT)).trans
      (SFSteps.appL K_sf (I_sf_steps (trTree_SF trueT)))))
  have h4 : SFSteps (trTree_SF trueT ⋆ K_sf ⋆ (K_sf ⋆ I_sf)) K_sf :=
    Delta_sf_leaf K_sf (K_sf ⋆ I_sf)
  exact h1.trans (h2.trans (h3.trans h4))

/-- Singleton list wrapper lifted into `{S, F}`: `singletonSF ⋆ scottSF n →* listSF [n]`. -/
def singletonSF : SFTerm := trTree_SF singletonT

theorem singletonSF_steps (n : Nat) : SFSteps (singletonSF ⋆ scottSF n) (listSF [n]) :=
  trTree_SF_steps (singletonT_steps (scottT n))

/-- **Scott–Curry Theorem for `{S, F}` Relative to `MuRec` (`sf_scott_curry_murec`)**:
for any non-trivial `SFConv`-invariant predicate `P : SFTerm → Prop`, no `MuRec` function
`f` decides `P` on codes `encSF t` (`{propext, Quot.sound}` only, zero `Classical.choice`,
zero `Classical.em`). -/
theorem sf_scott_curry_murec {P : SFTerm → Prop}
    (hinv : ∀ x y : SFTerm, SFConv x y → (P x ↔ P y))
    (hpos : ∃ a : SFTerm, P a) (hneg : ∃ b : SFTerm, ¬ P b) :
    ¬ ∃ f : MuRec, ∀ t : SFTerm,
      (P t → MuEval f [encSF t] 1) ∧ (¬ P t → MuEval f [encSF t] 0) := by
  rintro ⟨f, hf⟩
  let D : SFTerm :=
    B_sf ⋆ scottToBoolSF ⋆ (B_sf ⋆ compileMuSF f ⋆ (B_sf ⋆ singletonSF ⋆ astToNatSF))
  have hD_step : ∀ t : SFTerm,
      SFSteps (D ⋆ astSF t) (scottToBoolSF ⋆ (compileMuSF f ⋆ listSF [encSF t])) := fun t =>
    (B_sf_steps scottToBoolSF _ (astSF t)).trans
      (SFSteps.appR scottToBoolSF
        ((B_sf_steps (compileMuSF f) (B_sf ⋆ singletonSF ⋆ astToNatSF) (astSF t)).trans
          (SFSteps.appR (compileMuSF f)
            ((B_sf_steps singletonSF astToNatSF (astSF t)).trans
              ((SFSteps.appR singletonSF (astToNatSF_spec t)).trans
                (singletonSF_steps (encSF t)))))))
  refine sf_no_internal_decider_on_codes hinv hpos hneg ⟨D, fun t => ⟨?_, ?_⟩⟩
  · intro hPt
    have hev := compileMuSF_sound ((hf t).1 hPt)
    exact sfconv_of_sfsteps ((hD_step t).trans ((SFSteps.appR scottToBoolSF hev).trans (scottToBoolSF_succ 0)))
  · intro hnPt
    have hev := compileMuSF_sound ((hf t).2 hnPt)
    exact sfconv_of_sfsteps ((hD_step t).trans ((SFSteps.appR scottToBoolSF hev).trans scottToBoolSF_zero))

/-- **Normalizability Undecidability for `{S, F}` Relative to `MuRec` (`sf_wn_murec_undecidable`)**:
no `MuRec` function decides `SFWN` on codes `encSF t`. -/
theorem sf_wn_murec_undecidable :
    ¬ ∃ f : MuRec, ∀ t : SFTerm,
      (SFWN t → MuEval f [encSF t] 1) ∧ (¬ SFWN t → MuEval f [encSF t] 0) :=
  sf_scott_curry_murec (fun _ _ h => sfWN_conv_invariant h)
    ⟨.S, ⟨.S, .refl .S, .S⟩⟩ ⟨sf7, sf7_not_SFWN⟩

/-- **Convertibility Undecidability for `{S, F}` Relative to `MuRec` (`sf_conv_murec_undecidable`)**:
for every `t₀ : SFTerm`, no `MuRec` function decides `SFConv t t₀` on codes `encSF t`. -/
theorem sf_conv_murec_undecidable (t₀ : SFTerm) :
    ¬ ∃ f : MuRec, ∀ t : SFTerm,
      (SFConv t t₀ → MuEval f [encSF t] 1) ∧ (¬ SFConv t t₀ → MuEval f [encSF t] 0) := by
  intro hdec
  have hinv : ∀ x y : SFTerm, SFConv x y → (SFConv x t₀ ↔ SFConv y t₀) :=
    fun _ _ hxy => ⟨fun h => hxy.symm.trans h, fun h => hxy.trans h⟩
  have hnn : ¬ ¬ SFConv trueSF t₀ :=
    fun hnt => sf_scott_curry_murec hinv ⟨t₀, .refl t₀⟩ ⟨trueSF, hnt⟩ hdec
  have hnf : ¬ SFConv falseSF t₀ :=
    fun hf => hnn (fun ht => not_sfconv_true_false (ht.trans hf.symm))
  exact sf_scott_curry_murec hinv ⟨t₀, .refl t₀⟩ ⟨falseSF, hnf⟩ hdec

end SFClassicalUndecidability

end TreeMinSizes2
