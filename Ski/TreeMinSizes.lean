import Ski.TreeComputability

/-!
# No Finite Normalizability Algebra for `{Δ}` & `{S, F}` and Minimal Combinator Sizes in Tree Calculus (`Δ`)

Building on Barry Jay's Tree Calculus and `{S, F}` Calculus (`Ski/SFReify.lean`,
`Ski/SFConfluence.lean`, `Ski/TreeCalc.lean`, `Ski/TreeIntensional.lean`,
`Ski/TreeDynamics.lean`, `Ski/TreeAtlas.lean`, `Ski/TreeAtlas2.lean`,
`Ski/SFTreeThresholds.lean`, `Ski/SFAtlas7.lean`, `Ski/SFExactPhase.lean`, and
`Ski/TreeComputability.lean`; see Barry Jay's Coq formalizations at
`https://github.com/barry-jay-personal/tree-calculus` for B. Jay, *Reflective Programs in Tree
Calculus* (2020–2021) — in particular `K = Δ Δ` (2 nodes, p. 29), `I = Δ (Δ Δ) (Δ Δ)` (5 nodes,
pp. 29, 42), `K I = Δ Δ I` (7 nodes, pp. 32, 40, 42), `d{I} = Δ (Δ I)` (7 nodes, pp. 29, 42,
45, 46), `ω = Δ (Δ I) I` (12 nodes, p. 86), and equality of programs `equal` (Theorems 11–12,
p. 55) — as well as `https://github.com/Barry-Jay/Tree-calculus` (2019) and
`https://github.com/Barry-Jay/SF` (2015)), this module establishes two groups of results, all
strictly constructive (`{propext, Quot.sound}` only, zero `Classical.choice`, zero
`native_decide`). Throughout, `treeSize` counts **nodes** of a `TreeTerm` and `sfSize` counts
**atoms** of an `SFTerm`.

## Part 1 — No Finite Applicative Algebra Deciding Normalizability for `{Δ}` and `{S, F}`
- **Constructive Pigeonhole (`fin_pigeonhole`)**: for any `N : Nat` and `f : Nat → Fin N`,
  `∃ i j, i < j ∧ f i = f j` (proved constructively without `Classical.choice`).
- **`no_finite_wn_algebra_tree`** & **`no_finite_wn_algebra_sf`**: short corollaries of Barry
  Jay's equality program on normal forms (Theorems 11–12, p. 55; JGW 2011 Thm 4.3 for `{S, F}`)
  plus a term without a normal form: no finite applicative homomorphism `φ : TreeTerm → Fin N`
  decides `TreeWN` (and no finite `φ : SFTerm → Fin N` decides `SFWN`). In contrast, for pure `S`
  alone, the normalizing terms form a regular tree language (Waldmann; cf. `Ski/HnfIndexS.lean`,
  which gives a 35-state algebra for head normal forms).

## Part 2 — Least Node Sizes & Uniqueness for `K`, `K I`, `d{I}` and 9-Node Lower Bounds in Tree Calculus (`Δ`)
Combined with `SFExactPhase.tree_sz5_identity_unique` (uniqueness of Jay's 5-node `I_t`), this
establishes least closed-term node sizes and uniqueness at the minimum for three laws in `{Δ}`,
plus 9-node lower bounds for four further laws (note: Jay's `B` and `C` on p. 40 are the reverse
of standard `B x y z = x (y z)` / `C x y z = x z y`, and his `W` on p. 45 is a 57-node waiting
program rather than a duplicator; we state each law explicitly):
- **`K`** (`∀ x y, TreeConv (t ▲ x ▲ y) x`): **2 nodes**, **unique** (Jay's `K_t = Δ ▲ Δ`,
  p. 29; `min_K_size_2_unique`).
- **`K I`** (`∀ x y, TreeConv (t ▲ x ▲ y) y`): **7 nodes**, **unique** (Jay's `K I`, whose tree,
  law, and size 7 are in Jay pp. 32, 40, 42; leastness and uniqueness were not found in his book or Coq files:
  `min_KI_size_7_unique`, 0 in sizes `≤ 6`, 1 of evaluated 132 at size 7).
- **Duplicator `x y y`** (`∀ x y, TreeConv (t ▲ x ▲ y) (x ▲ y ▲ y)`): **7 nodes**, **unique**
  (Jay's `d{I} = Δ ▲ (Δ ▲ I_t)`, pp. 29, 42, 45, 46, whose law is his `d`-equation at `x = I`;
  leastness and uniqueness were not found in his book or Coq files: `min_W_size_7_unique`, 0 in sizes `≤ 6`, 1 of evaluated
  132 at size 7).
- **9-Node Lower Bounds (`no_B_le_9`, `no_C_le_9`, `no_S_le_9`, `no_M_le_9`)**: across all closed
  `TreeTerm`s of `treeSize ≤ 9` (evaluated Catalan count: 2,056 trees), **zero** closed
  `TreeTerm`s satisfy `x (y z)`, `x z y`, `(x z) (y z)`, or `x x` (lower bounds only; no upper
  bound is proved in this module — smallest known trees include Jay's 12-node `ω = d{I} I` for
  `x x` and his 22-node `S` (3.1) p. 30 for `(x z) (y z)`).
-/

set_option autoImplicit false

namespace TreeMinSizes

open TreeCalc TreeIntensional TreeDynamics TreeAtlas TreeAtlas2 SFReify SFConfluence SFBasis
open SFTreeThresholds SFAtlas7 SFExactPhase TreeComputability

/-! ## Part 1: Constructive Pigeonhole & No Finite `WN` Algebra for `{Δ}` and `{S, F}` -/

section InfiniteWNIndex

/-- Decidable search for a hit `f k = v` below `n` (constructive, zero `Classical.choice`). -/
theorem exists_hit_fin {m : Nat} : ∀ (n : Nat) (f : Nat → Fin m) (v : Fin m),
    (∃ k, k < n ∧ f k = v) ∨ (∀ k, k < n → f k ≠ v) := by
  intro n
  induction n with
  | zero =>
    intro _ _
    exact Or.inr fun k hk => False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
    intro f v
    rcases ih f v with ⟨k, hk, heq⟩ | hnone
    · exact Or.inl ⟨k, Nat.lt_succ_of_lt hk, heq⟩
    · if h : f n = v then
        exact Or.inl ⟨n, Nat.lt_succ_self n, h⟩
      else
        refine Or.inr fun k hk => ?_
        if hkn : k = n then
          exact hkn ▸ h
        else
          exact hnone k (by omega)

/-- Constructive bounded pigeonhole principle on `Fin N`. -/
theorem fin_pigeonhole_bound : ∀ (N : Nat) (f : Nat → Fin N),
    ∃ i j : Nat, i < j ∧ j ≤ N ∧ f i = f j := by
  intro N
  induction N with
  | zero =>
    intro f
    exact Fin.elim0 (f 0)
  | succ N ih =>
    intro f
    rcases exists_hit_fin (N + 1) (fun k => f (k + 1)) (f 0) with ⟨k, hk, heq⟩ | hnone
    · exact ⟨0, k + 1, Nat.zero_lt_succ k, hk, heq.symm⟩
    · have hNpos : 0 < N := by
        have h1 := hnone 0 (Nat.zero_lt_succ N)
        have hlt0 := (f 0).isLt
        have hlt1 := (f 1).isLt
        if hN0 : N = 0 then
          subst hN0
          have heq : f 1 = f 0 := Fin.ext (by omega)
          exact False.elim (h1 heq)
        else
          omega
      let g : Nat → Fin N := fun k =>
        if hk : k < N + 1 then
          if hlt : (f (k + 1)).val < (f 0).val then
            ⟨(f (k + 1)).val, by have := (f 0).isLt; omega⟩
          else
            ⟨(f (k + 1)).val - 1, by
              have hne := hnone k hk
              have hval : (f (k + 1)).val ≠ (f 0).val := fun h => hne (Fin.ext h)
              have := (f (k + 1)).isLt
              omega⟩
        else
          ⟨0, hNpos⟩
      obtain ⟨i, j, hij, hjle, hgeq⟩ := ih g
      have hi_lt : i < N + 1 := by omega
      have hj_lt : j < N + 1 := by omega
      have hne_i : (f (i + 1)).val ≠ (f 0).val := fun h => hnone i hi_lt (Fin.ext h)
      have hne_j : (f (j + 1)).val ≠ (f 0).val := fun h => hnone j hj_lt (Fin.ext h)
      have hval_eq : (g i).val = (g j).val := congrArg Fin.val hgeq
      simp only [g, dif_pos hi_lt, dif_pos hj_lt] at hval_eq
      have hf_eq : f (i + 1) = f (j + 1) := by
        apply Fin.ext
        split at hval_eq <;> split at hval_eq <;> (simp only at hval_eq; omega)
      exact ⟨i + 1, j + 1, Nat.succ_lt_succ hij, Nat.succ_le_succ hjle, hf_eq⟩

/-- Constructive pigeonhole principle: any `f : Nat → Fin N` collides on some `i < j`. -/
theorem fin_pigeonhole {N : Nat} (f : Nat → Fin N) :
    ∃ i j : Nat, i < j ∧ f i = f j := by
  obtain ⟨i, j, hij, _, heq⟩ := fin_pigeonhole_bound N f
  exact ⟨i, j, hij, heq⟩

/-- Infinite family of distinct normal `TreeTerm`s: `iterStem k = Δ ▲ (Δ ▲ ... Δ)`. -/
def iterStem : Nat → TreeTerm
  | 0 => Δ
  | k + 1 => Δ ▲ iterStem k

theorem iterStem_norm (k : Nat) : TreeNorm (iterStem k) := by
  induction k with
  | zero => exact .leaf
  | succ k ih => exact .stem ih

theorem iterStem_inj : ∀ {i j : Nat}, iterStem i = iterStem j → i = j := by
  intro i
  induction i with
  | zero =>
    intro j h
    cases j with
    | zero => rfl
    | succ _ => cases h
  | succ i ih =>
    intro j h
    cases j with
    | zero => cases h
    | succ j =>
      simp only [iterStem, TreeTerm.app.injEq] at h
      exact congrArg Nat.succ (ih h.2)

/-- Distinguishing `{Δ}` context separating `iterStem i` from `iterStem j` (`i ≠ j`) by `TreeWN`. -/
def ctxTree (i : Nat) (x : TreeTerm) : TreeTerm :=
  eqTree ▲ x ▲ iterStem i ▲ Δ ▲ omega11_a

theorem ctxTree_self_WN (i : Nat) : TreeWN (ctxTree i (iterStem i)) := by
  have heq : TreeConv (eqTree ▲ iterStem i ▲ iterStem i) trueT :=
    (eqTree_conv_true_iff (iterStem_norm i) (iterStem_norm i)).mpr rfl
  have hc : TreeConv (ctxTree i (iterStem i)) Δ :=
    (TreeConv.app (TreeConv.app heq (.refl Δ)) (.refl omega11_a)).trans
      (treeConv_of_steps (trueT_steps Δ omega11_a))
  exact (treeWN_conv_invariant hc).mpr ⟨Δ, .refl Δ, .leaf⟩

theorem ctxTree_ne_not_WN {i j : Nat} (hne : i ≠ j) : ¬ TreeWN (ctxTree i (iterStem j)) := by
  have hneT : iterStem j ≠ iterStem i := fun h => hne (iterStem_inj h).symm
  have hfalse : TreeConv (eqTree ▲ iterStem j ▲ iterStem i) falseT :=
    (eqTree_conv_false_iff (iterStem_norm j) (iterStem_norm i)).mpr hneT
  have hc : TreeConv (ctxTree i (iterStem j)) omega11_a :=
    (TreeConv.app (TreeConv.app hfalse (.refl Δ)) (.refl omega11_a)).trans
      (treeConv_of_steps (falseT_steps Δ omega11_a))
  intro hwn
  exact omega11_a_not_WN ((treeWN_conv_invariant hc).mp hwn)

/-- **No Finite Normalizability Algebra for Tree Calculus (`no_finite_wn_algebra_tree`)**:
no finite applicative homomorphism `φ : TreeTerm → Fin N` can decide `TreeWN` (short corollary
of Jay's equality program, Theorems 11–12 p. 55, plus a non-normalizing tree). -/
theorem no_finite_wn_algebra_tree :
    ¬ ∃ (N : Nat) (mul : Fin N → Fin N → Fin N) (φ : TreeTerm → Fin N) (acc : Fin N → Bool),
      (∀ a b : TreeTerm, φ (a ▲ b) = mul (φ a) (φ b)) ∧
      (∀ t : TreeTerm, TreeWN t ↔ acc (φ t) = true) := by
  rintro ⟨N, mul, φ, acc, hmul, hacc⟩
  obtain ⟨i, j, hij, hφ⟩ := fin_pigeonhole (fun k => φ (iterStem k))
  have hctx : φ (ctxTree i (iterStem i)) = φ (ctxTree i (iterStem j)) := by
    simp only [ctxTree, hmul, hφ]
  have hwn_j : TreeWN (ctxTree i (iterStem j)) :=
    (hacc _).mpr (hctx ▸ (hacc _).mp (ctxTree_self_WN i))
  exact ctxTree_ne_not_WN (Nat.ne_of_lt hij) hwn_j

/-- Infinite family of distinct normal `SFTerm`s: `iterSF k = .S ⋆ (.S ⋆ ... .S)`. -/
def iterSF : Nat → SFTerm
  | 0 => .S
  | k + 1 => .S ⋆ iterSF k

theorem iterSF_norm (k : Nat) : SFNorm (iterSF k) := by
  induction k with
  | zero => exact .S
  | succ k ih => exact .S1 ih

theorem iterSF_inj : ∀ {i j : Nat}, iterSF i = iterSF j → i = j := by
  intro i
  induction i with
  | zero =>
    intro j h
    cases j with
    | zero => rfl
    | succ _ => cases h
  | succ i ih =>
    intro j h
    cases j with
    | zero => cases h
    | succ j =>
      simp only [iterSF, SFTerm.app.injEq] at h
      exact congrArg Nat.succ (ih h.2)

/-- Distinguishing `{S, F}` context separating `iterSF i` from `iterSF j` (`i ≠ j`) by `SFWN`. -/
def ctxSF (i : Nat) (x : SFTerm) : SFTerm :=
  eqSF ⋆ x ⋆ iterSF i ⋆ .S ⋆ sf7

theorem ctxSF_self_WN (i : Nat) : SFWN (ctxSF i (iterSF i)) := by
  have heq : SFConv (eqSF ⋆ iterSF i ⋆ iterSF i) trueSF :=
    (eqSF_eq_true_iff (iterSF_norm i) (iterSF_norm i)).mpr rfl
  have hc : SFConv (ctxSF i (iterSF i)) .S :=
    (SFConv.app (SFConv.app heq (.refl .S)) (.refl sf7)).trans
      (sfconv_of_sfsteps (trueSF_steps .S sf7))
  exact (sfWN_conv_invariant hc).mpr ⟨.S, .refl .S, .S⟩

theorem ctxSF_ne_not_WN {i j : Nat} (hne : i ≠ j) : ¬ SFWN (ctxSF i (iterSF j)) := by
  have hneT : iterSF j ≠ iterSF i := fun h => hne (iterSF_inj h).symm
  have hfalse : SFConv (eqSF ⋆ iterSF j ⋆ iterSF i) falseSF :=
    (eqSF_eq_false_iff (iterSF_norm j) (iterSF_norm i)).mpr hneT
  have hc : SFConv (ctxSF i (iterSF j)) sf7 :=
    (SFConv.app (SFConv.app hfalse (.refl .S)) (.refl sf7)).trans
      (sfconv_of_sfsteps (falseSF_steps .S sf7))
  intro hwn
  exact sf7_not_SFWN ((sfWN_conv_invariant hc).mp hwn)

/-- **No Finite Normalizability Algebra for `{S, F}` (`no_finite_wn_algebra_sf`)**:
no finite applicative homomorphism `φ : SFTerm → Fin N` can decide `SFWN`. -/
theorem no_finite_wn_algebra_sf :
    ¬ ∃ (N : Nat) (mul : Fin N → Fin N → Fin N) (φ : SFTerm → Fin N) (acc : Fin N → Bool),
      (∀ a b : SFTerm, φ (a ⋆ b) = mul (φ a) (φ b)) ∧
      (∀ t : SFTerm, SFWN t ↔ acc (φ t) = true) := by
  rintro ⟨N, mul, φ, acc, hmul, hacc⟩
  obtain ⟨i, j, hij, hφ⟩ := fin_pigeonhole (fun k => φ (iterSF k))
  have hctx : φ (ctxSF i (iterSF i)) = φ (ctxSF i (iterSF j)) := by
    simp only [ctxSF, hmul, hφ]
  have hwn_j : SFWN (ctxSF i (iterSF j)) :=
    (hacc _).mpr (hctx ▸ (hacc _).mp (ctxSF_self_WN i))
  exact ctxSF_ne_not_WN (Nat.ne_of_lt hij) hwn_j

end InfiniteWNIndex

/-! ## Part 2: Least Node Sizes & Uniqueness for `K`, `K I`, `d{I}` and 9-Node Lower Bounds in Tree Calculus (`Δ`) -/

section ExactMinimalCombinators

/-- Helper: if `evalLo? fuel lhs = some m` with `m ≠ expected` and `TreeNorm expected`,
then `¬ TreeConv lhs expected`. -/
theorem not_treeConv_of_evalLo {fuel : Nat} {lhs m expected : TreeTerm}
    (he : evalLo? fuel lhs = some m) (hexp : TreeNorm expected) (hne : m ≠ expected) :
    ¬ TreeConv lhs expected := by
  intro hc
  obtain ⟨hs, hmn⟩ := evalLo?_sound fuel he
  exact hne (treeConv_normal_eq hmn hexp ((treeConv_of_steps hs).symm.trans hc))

/-! ### 2A. Exact Minimal Size & Uniqueness of `K` (`2` Nodes, `K_t = Δ ▲ Δ`) -/

theorem no_K_le_1 {t : TreeTerm} (hsz : treeSize t ≤ 1) :
    ¬ (∀ x y : TreeTerm, TreeConv (t ▲ x ▲ y) x) := by
  cases t with
  | app f a =>
    have := treeSize_pos f; have := treeSize_pos a
    simp only [treeSize] at hsz; exact False.elim (by omega)
  | node =>
    intro hK
    have hc := hK Δ (Δ ▲ Δ)
    have heq := treeConv_normal_eq (.fork .leaf (.stem .leaf)) .leaf hc
    cases heq

theorem tree_sz2_K_unique {t : TreeTerm} (hsz : treeSize t = 2) :
    (∀ x y : TreeTerm, TreeConv (t ▲ x ▲ y) x) ↔ t = K_t := by
  have hne : t ≠ Δ := by rintro rfl; simp [treeSize] at hsz
  have heq : t = K_t := nonatom_le_2_eq_delta2 hne (by omega)
  subst heq
  exact ⟨fun _ => rfl, fun _ x y => treeConv_of_steps (K_t_steps x y)⟩

/-- **Exact Minimal Size & Uniqueness of `K` (`min_K_size_2_unique`)**:
no 1-node `TreeTerm` is `K`, and Barry Jay's 2-node `K_t = Δ ▲ Δ` (book p. 29) is the unique
2-node closed-term `K` combinator. -/
theorem min_K_size_2_unique :
    (∀ t : TreeTerm, treeSize t ≤ 1 → ¬ (∀ x y, TreeConv (t ▲ x ▲ y) x)) ∧
    (∀ t : TreeTerm, treeSize t = 2 → ((∀ x y, TreeConv (t ▲ x ▲ y) x) ↔ t = K_t)) :=
  ⟨fun _ h => no_K_le_1 h, fun _ h => tree_sz2_K_unique h⟩

/-! ### 2B. Exact Minimal Size & Uniqueness of `KI` (`falseT`, `7` Nodes) -/

/-- Check that `t` fails the `KI` (`false`) law on `(Δ, Δ ▲ Δ)`, `(Δ ▲ Δ, Δ)`, or `(Δ, Δ ▲ (Δ ▲ Δ))`. -/
def failsKIB (t : TreeTerm) : Bool :=
  (match evalLo? 15 (t ▲ Δ ▲ (Δ ▲ Δ)) with | some m => m != (Δ ▲ Δ) | none => false) ||
  (match evalLo? 15 (t ▲ (Δ ▲ Δ) ▲ Δ) with | some m => m != Δ | none => false) ||
  (match evalLo? 15 (t ▲ Δ ▲ (Δ ▲ (Δ ▲ Δ))) with | some m => m != (Δ ▲ (Δ ▲ Δ)) | none => false)

theorem failsKIB_sound {t : TreeTerm} (h : failsKIB t = true) :
    ¬ (∀ x y : TreeTerm, TreeConv (t ▲ x ▲ y) y) := by
  intro hKI
  unfold failsKIB at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | h3
  · cases he : evalLo? 15 (t ▲ Δ ▲ (Δ ▲ Δ)) with
    | none => rw [he] at h1; cases h1
    | some m =>
      rw [he] at h1
      exact not_treeConv_of_evalLo he (.stem .leaf) (by simp at h1; exact h1) (hKI Δ (Δ ▲ Δ))
  · cases he : evalLo? 15 (t ▲ (Δ ▲ Δ) ▲ Δ) with
    | none => rw [he] at h2; cases h2
    | some m =>
      rw [he] at h2
      exact not_treeConv_of_evalLo he .leaf (by simp at h2; exact h2) (hKI (Δ ▲ Δ) Δ)
  · cases he : evalLo? 15 (t ▲ Δ ▲ (Δ ▲ (Δ ▲ Δ))) with
    | none => rw [he] at h3; cases h3
    | some m =>
      rw [he] at h3
      exact not_treeConv_of_evalLo he (.stem (.stem .leaf)) (by simp at h3; exact h3)
        (hKI Δ (Δ ▲ (Δ ▲ Δ)))

def isFalseOrFailsKIB (t : TreeTerm) : Bool := (t == falseT) || failsKIB t

theorem sz1_failsKI : (enumTrees 1).all failsKIB = true := by decide +kernel
theorem sz2_failsKI : (enumTrees 2).all failsKIB = true := by decide +kernel
theorem sz3_failsKI : (enumTrees 3).all failsKIB = true := by decide +kernel
theorem sz4_failsKI : (enumTrees 4).all failsKIB = true := by decide +kernel
theorem sz5_failsKI : (enumTrees 5).all failsKIB = true := by decide +kernel
theorem sz6_failsKI : (enumTrees 6).all failsKIB = true := by decide +kernel
theorem sz7_non_false_failsKI : (enumTrees 7).all isFalseOrFailsKIB = true := by decide +kernel

theorem no_KI_le_6 {t : TreeTerm} (hsz : treeSize t ≤ 6) :
    ¬ (∀ x y : TreeTerm, TreeConv (t ▲ x ▲ y) y) := by
  have hpos := treeSize_pos t
  have hcases : treeSize t = 1 ∨ treeSize t = 2 ∨ treeSize t = 3 ∨
      treeSize t = 4 ∨ treeSize t = 5 ∨ treeSize t = 6 := by omega
  rcases hcases with h | h | h | h | h | h
  · exact failsKIB_sound (List.all_eq_true.mp sz1_failsKI t (mem_enumTrees 1 t h))
  · exact failsKIB_sound (List.all_eq_true.mp sz2_failsKI t (mem_enumTrees 2 t h))
  · exact failsKIB_sound (List.all_eq_true.mp sz3_failsKI t (mem_enumTrees 3 t h))
  · exact failsKIB_sound (List.all_eq_true.mp sz4_failsKI t (mem_enumTrees 4 t h))
  · exact failsKIB_sound (List.all_eq_true.mp sz5_failsKI t (mem_enumTrees 5 t h))
  · exact failsKIB_sound (List.all_eq_true.mp sz6_failsKI t (mem_enumTrees 6 t h))

theorem tree_sz7_KI_unique {t : TreeTerm} (hsz : treeSize t = 7) :
    (∀ x y : TreeTerm, TreeConv (t ▲ x ▲ y) y) ↔ t = falseT := by
  constructor
  · intro hKI
    have hchk := List.all_eq_true.mp sz7_non_false_failsKI t (mem_enumTrees 7 t hsz)
    unfold isFalseOrFailsKIB at hchk
    simp only [Bool.or_eq_true, beq_iff_eq] at hchk
    rcases hchk with rfl | hfail
    · rfl
    · exact False.elim (failsKIB_sound hfail hKI)
  · rintro rfl x y
    exact treeConv_of_steps (falseT_steps x y)

/-- **Exact Minimal Size & Uniqueness of `KI` (`min_KI_size_7_unique`)**:
no closed `TreeTerm` of `treeSize ≤ 6` is `KI`, and `falseT = K_t ▲ I_t` (7 nodes) is the unique
7-node closed-term `KI` combinator (out of evaluated 132 trees of size 7). -/
theorem min_KI_size_7_unique :
    (∀ t : TreeTerm, treeSize t ≤ 6 → ¬ (∀ x y, TreeConv (t ▲ x ▲ y) y)) ∧
    (∀ t : TreeTerm, treeSize t = 7 → ((∀ x y, TreeConv (t ▲ x ▲ y) y) ↔ t = falseT)) :=
  ⟨fun _ h => no_KI_le_6 h, fun _ h => tree_sz7_KI_unique h⟩

/-! ### 2C. Exact Minimal Size & Uniqueness of Duplicator `x y y` (`7` Nodes, Jay's `d{I} = Δ ▲ (Δ ▲ I_t)`) -/

/-- Barry Jay's 7-node `d{I} = Δ ▲ (Δ ▲ I_t)` (book pp. 29, 42, 45, 46; satisfies `x y y` by
his `d`-equation at `x = I`; note Jay's `W` on p. 45 is a 57-node waiting program). -/
def W_min : TreeTerm := Δ ▲ (Δ ▲ I_t)

theorem W_min_size : treeSize W_min = 7 := rfl

/-- `W_min ▲ x ▲ y →* x ▲ y ▲ y` in 3 `TreeStep` steps (`stem` + `I_t_steps`). -/
theorem W_min_steps (x y : TreeTerm) : TreeSteps (W_min ▲ x ▲ y) (x ▲ y ▲ y) :=
  .step (.stem I_t x y) (TreeSteps.appR (x ▲ y) (I_t_steps y))

/-- Check that `t` fails the `W` law on `(Δ, Δ)`, `(Δ, Δ ▲ Δ)`, or `(Δ ▲ Δ, Δ)`. -/
def failsWB (t : TreeTerm) : Bool :=
  (match evalLo? 15 (t ▲ Δ ▲ Δ) with | some m => m != (Δ ▲ Δ ▲ Δ) | none => false) ||
  (match evalLo? 15 (t ▲ Δ ▲ (Δ ▲ Δ)) with | some m => m != (Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ Δ)) | none => false) ||
  (match evalLo? 15 (t ▲ (Δ ▲ Δ) ▲ Δ) with | some m => m != Δ | none => false)

theorem failsWB_sound {t : TreeTerm} (h : failsWB t = true) :
    ¬ (∀ x y : TreeTerm, TreeConv (t ▲ x ▲ y) (x ▲ y ▲ y)) := by
  intro hW
  unfold failsWB at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | h3
  · cases he : evalLo? 15 (t ▲ Δ ▲ Δ) with
    | none => rw [he] at h1; cases h1
    | some m =>
      rw [he] at h1
      exact not_treeConv_of_evalLo he (.fork .leaf .leaf) (by simp at h1; exact h1) (hW Δ Δ)
  · cases he : evalLo? 15 (t ▲ Δ ▲ (Δ ▲ Δ)) with
    | none => rw [he] at h2; cases h2
    | some m =>
      rw [he] at h2
      exact not_treeConv_of_evalLo he (.fork (.stem .leaf) (.stem .leaf))
        (by simp at h2; exact h2) (hW Δ (Δ ▲ Δ))
  · cases he : evalLo? 15 (t ▲ (Δ ▲ Δ) ▲ Δ) with
    | none => rw [he] at h3; cases h3
    | some m =>
      rw [he] at h3
      have hconv : TreeConv (t ▲ (Δ ▲ Δ) ▲ Δ) Δ :=
        (hW (Δ ▲ Δ) Δ).trans (treeConv_of_steps (.single (.leaf Δ Δ)))
      exact not_treeConv_of_evalLo he .leaf (by simp at h3; exact h3) hconv

def isWMinOrFailsWB (t : TreeTerm) : Bool := (t == W_min) || failsWB t

theorem sz1_failsW : (enumTrees 1).all failsWB = true := by decide +kernel
theorem sz2_failsW : (enumTrees 2).all failsWB = true := by decide +kernel
theorem sz3_failsW : (enumTrees 3).all failsWB = true := by decide +kernel
theorem sz4_failsW : (enumTrees 4).all failsWB = true := by decide +kernel
theorem sz5_failsW : (enumTrees 5).all failsWB = true := by decide +kernel
theorem sz6_failsW : (enumTrees 6).all failsWB = true := by decide +kernel
theorem sz7_non_Wmin_failsW : (enumTrees 7).all isWMinOrFailsWB = true := by decide +kernel

theorem no_W_le_6 {t : TreeTerm} (hsz : treeSize t ≤ 6) :
    ¬ (∀ x y : TreeTerm, TreeConv (t ▲ x ▲ y) (x ▲ y ▲ y)) := by
  have hpos := treeSize_pos t
  have hcases : treeSize t = 1 ∨ treeSize t = 2 ∨ treeSize t = 3 ∨
      treeSize t = 4 ∨ treeSize t = 5 ∨ treeSize t = 6 := by omega
  rcases hcases with h | h | h | h | h | h
  · exact failsWB_sound (List.all_eq_true.mp sz1_failsW t (mem_enumTrees 1 t h))
  · exact failsWB_sound (List.all_eq_true.mp sz2_failsW t (mem_enumTrees 2 t h))
  · exact failsWB_sound (List.all_eq_true.mp sz3_failsW t (mem_enumTrees 3 t h))
  · exact failsWB_sound (List.all_eq_true.mp sz4_failsW t (mem_enumTrees 4 t h))
  · exact failsWB_sound (List.all_eq_true.mp sz5_failsW t (mem_enumTrees 5 t h))
  · exact failsWB_sound (List.all_eq_true.mp sz6_failsW t (mem_enumTrees 6 t h))

theorem tree_sz7_W_unique {t : TreeTerm} (hsz : treeSize t = 7) :
    (∀ x y : TreeTerm, TreeConv (t ▲ x ▲ y) (x ▲ y ▲ y)) ↔ t = W_min := by
  constructor
  · intro hW
    have hchk := List.all_eq_true.mp sz7_non_Wmin_failsW t (mem_enumTrees 7 t hsz)
    unfold isWMinOrFailsWB at hchk
    simp only [Bool.or_eq_true, beq_iff_eq] at hchk
    rcases hchk with rfl | hfail
    · rfl
    · exact False.elim (failsWB_sound hfail hW)
  · rintro rfl x y
    exact treeConv_of_steps (W_min_steps x y)

/-- **Exact Minimal Size & Uniqueness of `W` (`min_W_size_7_unique`)**:
no closed `TreeTerm` of `treeSize ≤ 6` is `W`, and `W_min = Δ ▲ (Δ ▲ I_t)` (7 nodes) is the
unique 7-node closed-term `W` combinator (out of evaluated 132 trees of size 7). -/
theorem min_W_size_7_unique :
    (∀ t : TreeTerm, treeSize t ≤ 6 → ¬ (∀ x y, TreeConv (t ▲ x ▲ y) (x ▲ y ▲ y))) ∧
    (∀ t : TreeTerm, treeSize t = 7 → ((∀ x y, TreeConv (t ▲ x ▲ y) (x ▲ y ▲ y)) ↔ t = W_min)) :=
  ⟨fun _ h => no_W_le_6 h, fun _ h => tree_sz7_W_unique h⟩

/-! ### 2D. 9-Node Lower Bounds for `x (y z)`, `x z y`, `(x z) (y z)`, and `x x` in Tree Calculus (`Δ`) -/

def failsBB (t : TreeTerm) : Bool :=
  (match evalLo? 20 (t ▲ Δ ▲ Δ ▲ Δ) with | some m => m != (Δ ▲ (Δ ▲ Δ)) | none => false) ||
  (match evalLo? 20 (t ▲ Δ ▲ Δ ▲ (Δ ▲ Δ)) with | some m => m != (Δ ▲ (Δ ▲ (Δ ▲ Δ))) | none => false) ||
  (match evalLo? 20 (t ▲ (Δ ▲ Δ) ▲ Δ ▲ (Δ ▲ (Δ ▲ Δ))) with
   | some m => m != ((Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ (Δ ▲ Δ)))) | none => false)

theorem failsBB_sound {t : TreeTerm} (h : failsBB t = true) :
    ¬ (∀ x y z : TreeTerm, TreeConv (t ▲ x ▲ y ▲ z) (x ▲ (y ▲ z))) := by
  intro hB
  unfold failsBB at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | h3
  · cases he : evalLo? 20 (t ▲ Δ ▲ Δ ▲ Δ) with
    | none => rw [he] at h1; cases h1
    | some m =>
      rw [he] at h1
      exact not_treeConv_of_evalLo he (.stem (.stem .leaf)) (by simp at h1; exact h1) (hB Δ Δ Δ)
  · cases he : evalLo? 20 (t ▲ Δ ▲ Δ ▲ (Δ ▲ Δ)) with
    | none => rw [he] at h2; cases h2
    | some m =>
      rw [he] at h2
      exact not_treeConv_of_evalLo he (.stem (.stem (.stem .leaf))) (by simp at h2; exact h2)
        (hB Δ Δ (Δ ▲ Δ))
  · cases he : evalLo? 20 (t ▲ (Δ ▲ Δ) ▲ Δ ▲ (Δ ▲ (Δ ▲ Δ))) with
    | none => rw [he] at h3; cases h3
    | some m =>
      rw [he] at h3
      exact not_treeConv_of_evalLo he (.fork .leaf (.stem (.stem (.stem .leaf))))
        (by simp at h3; exact h3) (hB (Δ ▲ Δ) Δ (Δ ▲ (Δ ▲ Δ)))

def failsCB (t : TreeTerm) : Bool :=
  (match evalLo? 20 (t ▲ Δ ▲ Δ ▲ (Δ ▲ Δ)) with | some m => m != (Δ ▲ (Δ ▲ Δ) ▲ Δ) | none => false) ||
  (match evalLo? 20 (t ▲ Δ ▲ (Δ ▲ Δ) ▲ Δ) with | some m => m != (Δ ▲ Δ ▲ (Δ ▲ Δ)) | none => false) ||
  (match evalLo? 20 (t ▲ (Δ ▲ Δ) ▲ Δ ▲ (Δ ▲ (Δ ▲ Δ))) with | some m => m != (Δ ▲ (Δ ▲ Δ)) | none => false)

theorem failsCB_sound {t : TreeTerm} (h : failsCB t = true) :
    ¬ (∀ x y z : TreeTerm, TreeConv (t ▲ x ▲ y ▲ z) (x ▲ z ▲ y)) := by
  intro hC
  unfold failsCB at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | h3
  · cases he : evalLo? 20 (t ▲ Δ ▲ Δ ▲ (Δ ▲ Δ)) with
    | none => rw [he] at h1; cases h1
    | some m =>
      rw [he] at h1
      exact not_treeConv_of_evalLo he (.fork (.stem .leaf) .leaf) (by simp at h1; exact h1)
        (hC Δ Δ (Δ ▲ Δ))
  · cases he : evalLo? 20 (t ▲ Δ ▲ (Δ ▲ Δ) ▲ Δ) with
    | none => rw [he] at h2; cases h2
    | some m =>
      rw [he] at h2
      exact not_treeConv_of_evalLo he (.fork .leaf (.stem .leaf)) (by simp at h2; exact h2)
        (hC Δ (Δ ▲ Δ) Δ)
  · cases he : evalLo? 20 (t ▲ (Δ ▲ Δ) ▲ Δ ▲ (Δ ▲ (Δ ▲ Δ))) with
    | none => rw [he] at h3; cases h3
    | some m =>
      rw [he] at h3
      have hconv : TreeConv (t ▲ (Δ ▲ Δ) ▲ Δ ▲ (Δ ▲ (Δ ▲ Δ))) (Δ ▲ (Δ ▲ Δ)) :=
        (hC (Δ ▲ Δ) Δ (Δ ▲ (Δ ▲ Δ))).trans (treeConv_of_steps (.single (.leaf (Δ ▲ (Δ ▲ Δ)) Δ)))
      exact not_treeConv_of_evalLo he (.stem (.stem .leaf)) (by simp at h3; exact h3) hconv

def failsSB (t : TreeTerm) : Bool :=
  (match evalLo? 20 (t ▲ Δ ▲ Δ ▲ Δ) with | some m => m != ((Δ ▲ Δ) ▲ (Δ ▲ Δ)) | none => false) ||
  (match evalLo? 20 (t ▲ Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ Δ))) with
   | some m => m != ((Δ ▲ (Δ ▲ (Δ ▲ Δ))) ▲ ((Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ Δ)))) | none => false) ||
  (match evalLo? 20 (t ▲ (Δ ▲ Δ) ▲ Δ ▲ (Δ ▲ (Δ ▲ Δ))) with | some m => m != (Δ ▲ (Δ ▲ Δ)) | none => false)

theorem failsSB_sound {t : TreeTerm} (h : failsSB t = true) :
    ¬ (∀ x y z : TreeTerm, TreeConv (t ▲ x ▲ y ▲ z) ((x ▲ z) ▲ (y ▲ z))) := by
  intro hS
  unfold failsSB at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | h3
  · cases he : evalLo? 20 (t ▲ Δ ▲ Δ ▲ Δ) with
    | none => rw [he] at h1; cases h1
    | some m =>
      rw [he] at h1
      exact not_treeConv_of_evalLo he (.fork .leaf (.stem .leaf)) (by simp at h1; exact h1) (hS Δ Δ Δ)
  · cases he : evalLo? 20 (t ▲ Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ Δ))) with
    | none => rw [he] at h2; cases h2
    | some m =>
      rw [he] at h2
      exact not_treeConv_of_evalLo he
        (.fork (.stem (.stem .leaf)) (.fork .leaf (.stem (.stem .leaf))))
        (by simp at h2; exact h2) (hS Δ (Δ ▲ Δ) (Δ ▲ (Δ ▲ Δ)))
  · cases he : evalLo? 20 (t ▲ (Δ ▲ Δ) ▲ Δ ▲ (Δ ▲ (Δ ▲ Δ))) with
    | none => rw [he] at h3; cases h3
    | some m =>
      rw [he] at h3
      have hconv : TreeConv (t ▲ (Δ ▲ Δ) ▲ Δ ▲ (Δ ▲ (Δ ▲ Δ))) (Δ ▲ (Δ ▲ Δ)) :=
        (hS (Δ ▲ Δ) Δ (Δ ▲ (Δ ▲ Δ))).trans
          (treeConv_of_steps (.single (.leaf (Δ ▲ (Δ ▲ Δ)) (Δ ▲ (Δ ▲ (Δ ▲ Δ))))))
      exact not_treeConv_of_evalLo he (.stem (.stem .leaf)) (by simp at h3; exact h3) hconv

def failsMB (t : TreeTerm) : Bool :=
  (match evalLo? 20 (t ▲ Δ) with | some m => m != (Δ ▲ Δ) | none => false) ||
  (match evalLo? 20 (t ▲ (Δ ▲ Δ)) with | some m => m != ((Δ ▲ Δ) ▲ (Δ ▲ Δ)) | none => false)

theorem failsMB_sound {t : TreeTerm} (h : failsMB t = true) :
    ¬ (∀ x : TreeTerm, TreeConv (t ▲ x) (x ▲ x)) := by
  intro hM
  unfold failsMB at h
  rw [Bool.or_eq_true] at h
  rcases h with h1 | h2
  · cases he : evalLo? 20 (t ▲ Δ) with
    | none => rw [he] at h1; cases h1
    | some m =>
      rw [he] at h1
      exact not_treeConv_of_evalLo he (.stem .leaf) (by simp at h1; exact h1) (hM Δ)
  · cases he : evalLo? 20 (t ▲ (Δ ▲ Δ)) with
    | none => rw [he] at h2; cases h2
    | some m =>
      rw [he] at h2
      exact not_treeConv_of_evalLo he (.fork .leaf (.stem .leaf)) (by simp at h2; exact h2)
        (hM (Δ ▲ Δ))

/-- Check a boolean predicate across all `enumTrees 1..9` (evaluated count: 2,056 trees). -/
def allTreesLe9 (p : TreeTerm → Bool) : Bool :=
  (enumTrees 1).all p && (enumTrees 2).all p && (enumTrees 3).all p &&
  (enumTrees 4).all p && (enumTrees 5).all p && (enumTrees 6).all p &&
  (enumTrees 7).all p && (enumTrees 8).all p && (enumTrees 9).all p

theorem allTreesLe9_sound {p : TreeTerm → Bool} (h : allTreesLe9 p = true)
    {t : TreeTerm} (hsz : treeSize t ≤ 9) : p t = true := by
  unfold allTreesLe9 at h
  simp only [Bool.and_eq_true] at h
  have hpos := treeSize_pos t
  have hcases : treeSize t = 1 ∨ treeSize t = 2 ∨ treeSize t = 3 ∨
      treeSize t = 4 ∨ treeSize t = 5 ∨ treeSize t = 6 ∨
      treeSize t = 7 ∨ treeSize t = 8 ∨ treeSize t = 9 := by omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · exact List.all_eq_true.mp h.1.1.1.1.1.1.1.1 t (mem_enumTrees 1 t h1)
  · exact List.all_eq_true.mp h.1.1.1.1.1.1.1.2 t (mem_enumTrees 2 t h2)
  · exact List.all_eq_true.mp h.1.1.1.1.1.1.2 t (mem_enumTrees 3 t h3)
  · exact List.all_eq_true.mp h.1.1.1.1.1.2 t (mem_enumTrees 4 t h4)
  · exact List.all_eq_true.mp h.1.1.1.1.2 t (mem_enumTrees 5 t h5)
  · exact List.all_eq_true.mp h.1.1.1.2 t (mem_enumTrees 6 t h6)
  · exact List.all_eq_true.mp h.1.1.2 t (mem_enumTrees 7 t h7)
  · exact List.all_eq_true.mp h.1.2 t (mem_enumTrees 8 t h8)
  · exact List.all_eq_true.mp h.2 t (mem_enumTrees 9 t h9)

theorem le9_failsB : allTreesLe9 failsBB = true := by decide +kernel
theorem le9_failsC : allTreesLe9 failsCB = true := by decide +kernel
theorem le9_failsS : allTreesLe9 failsSB = true := by decide +kernel
theorem le9_failsM : allTreesLe9 failsMB = true := by decide +kernel

/-- No closed `TreeTerm` of `treeSize ≤ 9` (evaluated count: 2,056) satisfies `t x y z ≃ x (y z)`
(lower bound only; note Jay's `B` on p. 40 is `f y x`, the reverse of standard `B`). -/
theorem no_B_le_9 {t : TreeTerm} (hsz : treeSize t ≤ 9) :
    ¬ (∀ x y z : TreeTerm, TreeConv (t ▲ x ▲ y ▲ z) (x ▲ (y ▲ z))) :=
  failsBB_sound (allTreesLe9_sound le9_failsB hsz)

/-- No closed `TreeTerm` of `treeSize ≤ 9` (evaluated count: 2,056) satisfies `t x y z ≃ x z y`
(lower bound only; note Jay's `C` on p. 40 is `g (f x)`, the reverse of standard `C`). -/
theorem no_C_le_9 {t : TreeTerm} (hsz : treeSize t ≤ 9) :
    ¬ (∀ x y z : TreeTerm, TreeConv (t ▲ x ▲ y ▲ z) (x ▲ z ▲ y)) :=
  failsCB_sound (allTreesLe9_sound le9_failsC hsz)

/-- No closed `TreeTerm` of `treeSize ≤ 9` (evaluated count: 2,056) satisfies `t x y z ≃ (x z) (y z)`
(lower bound only; Jay's `S` (3.1) p. 30 has 22 nodes). -/
theorem no_S_le_9 {t : TreeTerm} (hsz : treeSize t ≤ 9) :
    ¬ (∀ x y z : TreeTerm, TreeConv (t ▲ x ▲ y ▲ z) ((x ▲ z) ▲ (y ▲ z))) :=
  failsSB_sound (allTreesLe9_sound le9_failsS hsz)

/-- No closed `TreeTerm` of `treeSize ≤ 9` (evaluated count: 2,056) satisfies `t x ≃ x x`
(lower bound only; Jay's `ω = d{I} I` p. 86 has 12 nodes). -/
theorem no_M_le_9 {t : TreeTerm} (hsz : treeSize t ≤ 9) :
    ¬ (∀ x : TreeTerm, TreeConv (t ▲ x) (x ▲ x)) :=
  failsMB_sound (allTreesLe9_sound le9_failsM hsz)

/-- **Combined Headline Summary (`treeMinSizes_summary`)**:
1. No finite applicative `WN` algebra for `{Δ}` or `{S, F}`,
2. Least node sizes & uniqueness in `{Δ}`: `K` = 2 (`K_t`), `K I` = 7 (`falseT`),
   `x y y` duplicator = 7 (Jay's `d{I}` = `W_min`),
3. 9-node lower bounds for `x (y z)`, `x z y`, `(x z) (y z)`, and `x x` in `{Δ}`. -/
theorem treeMinSizes_summary :
    ((¬ ∃ (N : Nat) (mul : Fin N → Fin N → Fin N) (φ : TreeTerm → Fin N) (acc : Fin N → Bool),
        (∀ a b, φ (a ▲ b) = mul (φ a) (φ b)) ∧ (∀ t, TreeWN t ↔ acc (φ t) = true)) ∧
     (¬ ∃ (N : Nat) (mul : Fin N → Fin N → Fin N) (φ : SFTerm → Fin N) (acc : Fin N → Bool),
        (∀ a b, φ (a ⋆ b) = mul (φ a) (φ b)) ∧ (∀ t, SFWN t ↔ acc (φ t) = true))) ∧
    (((∀ t, treeSize t ≤ 1 → ¬ (∀ x y, TreeConv (t ▲ x ▲ y) x)) ∧
      (∀ t, treeSize t = 2 → ((∀ x y, TreeConv (t ▲ x ▲ y) x) ↔ t = K_t))) ∧
     ((∀ t, treeSize t ≤ 6 → ¬ (∀ x y, TreeConv (t ▲ x ▲ y) y)) ∧
      (∀ t, treeSize t = 7 → ((∀ x y, TreeConv (t ▲ x ▲ y) y) ↔ t = falseT))) ∧
     ((∀ t, treeSize t ≤ 6 → ¬ (∀ x y, TreeConv (t ▲ x ▲ y) (x ▲ y ▲ y))) ∧
      (∀ t, treeSize t = 7 → ((∀ x y, TreeConv (t ▲ x ▲ y) (x ▲ y ▲ y)) ↔ t = W_min)))) ∧
    ((∀ t, treeSize t ≤ 9 → ¬ (∀ x y z, TreeConv (t ▲ x ▲ y ▲ z) (x ▲ (y ▲ z)))) ∧
     (∀ t, treeSize t ≤ 9 → ¬ (∀ x y z, TreeConv (t ▲ x ▲ y ▲ z) (x ▲ z ▲ y))) ∧
     (∀ t, treeSize t ≤ 9 → ¬ (∀ x y z, TreeConv (t ▲ x ▲ y ▲ z) ((x ▲ z) ▲ (y ▲ z)))) ∧
     (∀ t, treeSize t ≤ 9 → ¬ (∀ x, TreeConv (t ▲ x) (x ▲ x)))) :=
  ⟨⟨no_finite_wn_algebra_tree, no_finite_wn_algebra_sf⟩,
   ⟨min_K_size_2_unique, min_KI_size_7_unique, min_W_size_7_unique⟩,
   ⟨fun _ h => no_B_le_9 h, fun _ h => no_C_le_9 h,
    fun _ h => no_S_le_9 h, fun _ h => no_M_le_9 h⟩⟩

end ExactMinimalCombinators

end TreeMinSizes
