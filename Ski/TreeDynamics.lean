import Ski.TreeIntensional

/-!
# Tree Calculus (`Δ`) Minimal Divergence Threshold & 3-Rule Subcalculus Phase Diagram

Building on Barry Jay's Tree Calculus (`Ski/TreeCalc.lean`, `Ski/TreeIntensional.lean`; see
Barry Jay's Coq formalizations at `https://github.com/barry-jay-personal/tree-calculus` for
B. Jay, *Reflective Programs in Tree Calculus* (2020–2021) — in particular confluence (Thm 33),
the `SK` translation (Thm 51), `isLeaf` (p. 36), and the existence of a tree without a normal
form via `ω ω` (pp. 44, 86; Coq `omega_omega_has_no_value`) — as well as
`https://github.com/Barry-Jay/Tree-calculus` (2019) and `https://github.com/Barry-Jay/SF`
(2015)), this module formalizes the minimal 11-node divergence threshold and the 3-rule
subcalculus phase diagram for Tree Calculus (`Δ`), all strictly constructive
(`{propext, Quot.sound}` only, zero `Classical.choice`, zero `native_decide`). Throughout,
`treeSize` counts **nodes** (not leaves in Jay's book p. 27 sense).

## Part 1 — Exact Minimal Divergence Threshold (`N₀ = 11`) & Minimal Dynamical Witnesses
- **`TreeWN`** (`∃ M, TreeSteps t M ∧ TreeNorm M`) and **`TreeSN`** (`Acc (fun u t => TreeStep t u) t`),
  with **`treeSN_imp_WN`**.
- **General `treedev` non-normalization engine (`treedev_head_cycle_not_WN`)**: any closed
  `TreeTerm` whose Takahashi complete-development orbit `treedev^[n] t` enters a self-contained
  head cycle (`treedev^[P] h = appList h extra`, `spineLen (treedev^[i] h) ≥ 3` for all `i < P`)
  has no normal form (`¬ TreeWN t`, hence `¬ TreeSN t`).
- **Complete `≤ 10` Weak Normalization (`tree_le_10_WN`) & `≤ 9` Strong Normalization (`tree_le_9_SN`)**:
  kernel-verified across all closed `TreeTerm`s of `treeSize t ≤ 10` (evaluated Catalan count:
  6,918 trees; certified with `wnFuel 46`) and all closed `TreeTerm`s of `treeSize t ≤ 9`
  (evaluated Catalan count: 2,056 trees; certified with `snFuel 9`).
- **Minimal Non-Normalizing Witness `omega11_a`** (11 nodes, `Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ Δ) ▲ Δ) ▲
  (Δ ▲ (Δ ▲ (Δ ▲ Δ)))`): enters a self-contained `treedev` head cycle at step 5 of period 35
  (evaluated `+3` spine arguments per cycle) → **`omega11_a_not_WN`** and **`omega11_a_not_SN`**
  (tightening the size of a non-normalizing tree below Jay's 24-node `ω ω`, book pp. 44, 86).
- **`tree_divergence_threshold_11`**: `(∀ t, treeSize t ≤ 10 → TreeWN t) ∧ (∃ t, treeSize t = 11 ∧ ¬ TreeWN t)`
  — proving **11 nodes** is the exact minimal divergence threshold of Tree Calculus.

## Part 2 — The 3-Rule Subcalculus Phase Diagram of Tree Calculus (`{leaf, stem, fork}`)
Dropping any single rule of `TreeStep` breaks an orthogonal structural capability:
1. **`{leaf, fork}` (`StepLF`, dropping `stem`) — Unconditional Strong Normalization**:
   - **`stepLF_size_lt`**: `StepLF t u → treeSize u < treeSize t`.
   - **`stepLF_SN`**: every `TreeTerm` is strongly normalizing under `StepLF` (without `stem`,
     no term diverges).
2. **`{leaf, stem}` (`StepLS`, dropping `fork`) — Full `SKI` Simulation + Indistinguishability of `SKS_t` vs `SKK_t`**:
   - **`trSKI_tree_stepsLS`** & **`Theta_t_stepsLS`**: Jay's `SK` translation (Thm 51) and
     `Theta_t` run strictly inside `{leaf, stem}` with zero `fork` rules.
   - **`no_disc_SKS_SKK_in_LS`**: via a direct simulation congruence `LSExtEq` identifying `SKS_nf`
     and `SKK_nf`, no closed `TreeTerm` `D` can separate the pair `SKS_t` vs `SKK_t` into `trueT`
     vs `falseT` under `StepsLS` (contrasting with `TreeCalc.discSKS_tree_sep`, which uses `fork`
     / Jay's `isLeaf` p. 36).
3. **`{stem, fork}` (`StepSF`, dropping `leaf`) — Conservation of `isApp` (No `I`, No `K`)**:
   - **`stepSF_preserves_isApp`** & **`stepsSF_preserves_isApp`**: no application `f ▲ a` can ever
     reduce to `Δ` without `leaf`.
   - **`no_I_in_SF`** (`¬ ∃ I_t, StepsSF (I_t ▲ Δ) Δ`) and **`no_K_in_SF`**
     (`¬ ∃ K_t, ∀ y, StepsSF (K_t ▲ Δ ▲ y) Δ`).
-/

set_option autoImplicit false

namespace TreeDynamics

open TreeCalc TreeIntensional

/-! ## Part 1: Exact Minimal Divergence Threshold (`N₀ = 11`) & `treedev` Non-Normalization Engine -/

section MinimalThreshold

/-- Weak normalization in Tree Calculus: `t` reduces to some normal tree `M`. -/
def TreeWN (t : TreeTerm) : Prop := ∃ M, TreeSteps t M ∧ TreeNorm M

/-- Strong normalization in Tree Calculus: every `TreeStep` reduction sequence from `t` terminates. -/
def TreeSN (t : TreeTerm) : Prop := Acc (fun u t => TreeStep t u) t

/-- Leftmost spine length of a `TreeTerm`. -/
def spineLen : TreeTerm → Nat
  | .node => 0
  | .app f _ => spineLen f + 1

/-- Left-associated application of a list of arguments `args` to a head `h`. -/
def appList (h : TreeTerm) : List TreeTerm → TreeTerm
  | [] => h
  | a :: rest => appList (h ▲ a) rest

theorem appList_append (h : TreeTerm) (xs ys : List TreeTerm) :
    appList h (xs ++ ys) = appList (appList h xs) ys := by
  induction xs generalizing h with
  | nil => rfl
  | cons a rest ih => exact ih (h ▲ a)

theorem spineLen_appList (h : TreeTerm) (args : List TreeTerm) :
    spineLen (appList h args) = spineLen h + args.length := by
  induction args generalizing h with
  | nil => simp [appList]
  | cons a rest ih =>
    simp only [appList, List.length_cons]
    rw [ih (h ▲ a), spineLen]
    omega

/-- Every normal tree has spine length `≤ 2`. -/
theorem treeNorm_spineLen_le_two {M : TreeTerm} (hM : TreeNorm M) : spineLen M ≤ 2 := by
  cases hM with
  | leaf => simp [spineLen]
  | stem _ => simp [spineLen]
  | fork _ _ => simp [spineLen]

/-- Normal forms are fixed points of `TreePar`. -/
theorem treePar_normal_eq {M u : TreeTerm} (hM : TreeNorm M) (hp : TreePar M u) : u = M := by
  induction hp with
  | node => rfl
  | app hf ha ihf iha =>
    cases hM with
    | stem hx =>
      have hf' := ihf .leaf
      have ha' := iha hx
      rw [hf', ha']
    | fork hw hx =>
      have hf' := ihf (.stem hw)
      have ha' := iha hx
      rw [hf', ha']
  | redLeaf _ => cases hM
  | redStem _ _ _ => cases hM
  | redFork _ _ _ _ => cases hM

theorem treePars_normal_eq {M u : TreeTerm} (hM : TreeNorm M) (hp : TreePars M u) : u = M := by
  induction hp with
  | refl => rfl
  | step h1 _ ih =>
    have heq := treePar_normal_eq hM h1
    subst heq
    exact ih hM

/-- Iterated `treedev`. -/
def treedevN : Nat → TreeTerm → TreeTerm
  | 0, t => t
  | n + 1, t => treedevN n (treedev t)

theorem treedevN_add (m n : Nat) (t : TreeTerm) :
    treedevN (m + n) t = treedevN n (treedevN m t) := by
  induction m generalizing t with
  | zero => simp [treedevN]
  | succ m ih =>
    rw [Nat.succ_add, treedevN, treedevN]
    exact ih (treedev t)

/-- If `TreePars t u` in `n` steps (generalized), `TreePars u (treedevN n t)`. -/
theorem treePars_to_treedevN {t u : TreeTerm} (hp : TreePars t u) :
    ∃ n : Nat, TreePars u (treedevN n t) := by
  induction hp with
  | refl => exact ⟨0, .refl _⟩
  | @step a b c hab _ ih =>
    obtain ⟨n, hn⟩ := ih
    have h1 : TreePar b (treedev a) := treePar_dev hab
    have hmono : ∀ x y, TreePar x y → TreePar (treedev x) (treedev y) := fun x y hxy =>
      treePar_dev (treePar_dev hxy)
    have hiter : ∀ k x y, TreePar x y → TreePar (treedevN k x) (treedevN k y) := by
      intro k
      induction k with
      | zero => intro x y h; exact h
      | succ k ihk => intro x y h; exact ihk (treedev x) (treedev y) (hmono x y h)
    exact ⟨n + 1, hn.trans (.step (hiter n b (treedev a) h1) (.refl _))⟩

/-- **Completeness of `treedevN` for normal forms**: if `TreeSteps t M` and `TreeNorm M`,
then `∃ n, treedevN n t = M`! -/
theorem treedevN_complete_norm {t M : TreeTerm} (hs : TreeSteps t M) (hM : TreeNorm M) :
    ∃ n : Nat, treedevN n t = M := by
  have hp : TreePars t M := treePars_of_steps hs
  obtain ⟨n, hn⟩ := treePars_to_treedevN hp
  exact ⟨n, treePars_normal_eq hM hn⟩

/-- If `spineLen h ≥ 3`, then `h ▲ a` is NOT a root redex, so `treedev (h ▲ a) = treedev h ▲ treedev a`. -/
theorem treedev_app_of_spineLen_ge3 {h : TreeTerm} (hh : spineLen h ≥ 3) (a : TreeTerm) :
    treedev (h ▲ a) = treedev h ▲ treedev a := by
  cases h with
  | node => simp [spineLen] at hh
  | app f1 x1 =>
    cases f1 with
    | node => simp [spineLen] at hh
    | app f2 x2 =>
      cases f2 with
      | node => simp [spineLen] at hh
      | app f3 x3 =>
        rfl

theorem treedev_appList_of_spineLen_ge3 {h : TreeTerm} (hh : spineLen h ≥ 3) (args : List TreeTerm) :
    treedev (appList h args) = appList (treedev h) (args.map treedev) := by
  induction args generalizing h with
  | nil => rfl
  | cons a rest ih =>
    simp only [appList, List.map_cons]
    have hh' : spineLen (h ▲ a) ≥ 3 := by simp [spineLen]; omega
    rw [ih hh', treedev_app_of_spineLen_ge3 hh a]

theorem treedevN_appList_of_ge3 (k : Nat) (h : TreeTerm)
    (hall : ∀ i, i < k → spineLen (treedevN i h) ≥ 3) (args : List TreeTerm) :
    treedevN k (appList h args) = appList (treedevN k h) (args.map (treedevN k)) := by
  induction k generalizing h args with
  | zero =>
    simp [treedevN]
  | succ k ih =>
    simp only [treedevN]
    have h0 : spineLen h ≥ 3 := hall 0 (Nat.zero_lt_succ k)
    rw [treedev_appList_of_spineLen_ge3 h0 args]
    have hall' : ∀ i, i < k → spineLen (treedevN i (treedev h)) ≥ 3 := fun i hi =>
      hall (i + 1) (Nat.succ_lt_succ hi)
    rw [ih (treedev h) hall' (args.map treedev)]
    congr 1
    rw [List.map_map]
    rfl

/-- **General `treedev` Head-Cycle Non-Normalization Theorem (`treedev_head_cycle_not_WN`)**:
if `treedevN s0 t = appList h initArgs` where `h` cycles under `P ≥ 1` steps of `treedev`
(`treedevN P h = appList h extra`) with `spineLen (treedevN i h) ≥ 3` for all `i < P`,
then `t` has NO normal form (`¬ TreeWN t`)! -/
theorem treedev_head_cycle_not_WN {t h : TreeTerm} {s0 P : Nat} {initArgs extra : List TreeTerm}
    (hP : P ≥ 1)
    (hinit : treedevN s0 t = appList h initArgs)
    (hcyc : treedevN P h = appList h extra)
    (hge3 : ∀ i, i < P → spineLen (treedevN i h) ≥ 3) :
    ¬ TreeWN t := by
  have hiter : ∀ q : Nat, ∀ args : List TreeTerm,
      ∃ args' : List TreeTerm, treedevN (P * q) (appList h args) = appList h args' := by
    intro q
    induction q with
    | zero => intro args; exact ⟨args, by simp [treedevN]⟩
    | succ q ih =>
      intro args
      rw [Nat.mul_succ, treedevN_add]
      obtain ⟨args1, h1⟩ := ih args
      rw [h1, treedevN_appList_of_ge3 P h hge3 args1, hcyc, ← appList_append]
      exact ⟨extra ++ args1.map (treedevN P), rfl⟩
  have hge3_all : ∀ n : Nat, spineLen (treedevN n (appList h initArgs)) ≥ 3 := by
    intro n
    have hdiv : P * (n / P) + n % P = n := Nat.div_add_mod n P
    rw [← hdiv, treedevN_add]
    obtain ⟨args', hq⟩ := hiter (n / P) initArgs
    rw [hq]
    have hmod : n % P < P := Nat.mod_lt n (by omega)
    have hge_mod : ∀ i, i < n % P → spineLen (treedevN i h) ≥ 3 := fun i hi =>
      hge3 i (Nat.lt_trans hi hmod)
    rw [treedevN_appList_of_ge3 (n % P) h hge_mod args', spineLen_appList]
    have hr := hge3 (n % P) hmod
    omega
  rintro ⟨M, hs, hM⟩
  obtain ⟨n, hn⟩ := treedevN_complete_norm hs hM
  -- Advance `n` by `s0` if `n < s0`, since `treedev M = M` for normal `M`!
  have hM_fix : ∀ k, treedevN k M = M := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [treedevN]
      have h1 : treedev M = M := treePar_normal_eq hM (treePar_dev (TreePar.refl M))
      rw [h1, ih]
  have heq : treedevN n (appList h initArgs) = M := by
    rw [← hinit, ← treedevN_add, Nat.add_comm, treedevN_add, hn, hM_fix s0]
  have hsp1 : spineLen M ≥ 3 := by rw [← heq]; exact hge3_all n
  have hsp2 : spineLen M ≤ 2 := treeNorm_spineLen_le_two hM
  omega

/-! ### Decidable Leftmost-Outermost Normalization (`loStep?`, `wnFuel`) & Complete `≤ 10` Census -/

/-- One root `TreeStep` contraction if the term is a root redex. -/
def rootStep? : TreeTerm → Option TreeTerm
  | .app (.app (.app .node .node) y) _ => some y
  | .app (.app (.app .node (.app .node x)) y) z => some ((y ▲ z) ▲ (x ▲ z))
  | .app (.app (.app .node (.app (.app .node w) x)) _) z => some (z ▲ w ▲ x)
  | _ => none

theorem rootStep?_sound {t u : TreeTerm} (h : rootStep? t = some u) : TreeStep t u := by
  match t with
  | .app (.app (.app .node .node) y) z =>
    simp [rootStep?] at h; subst h; exact .leaf y z
  | .app (.app (.app .node (.app .node x)) y) z =>
    simp [rootStep?] at h; subst h; exact .stem x y z
  | .app (.app (.app .node (.app (.app .node w) x)) y) z =>
    simp [rootStep?] at h; subst h; exact .fork w x y z
  | .node => simp [rootStep?] at h
  | .app .node _ => simp [rootStep?] at h
  | .app (.app .node _) _ => simp [rootStep?] at h
  | .app (.app (.app .node (.app (.app (.app _ _) _) _)) _) _ => simp [rootStep?] at h
  | .app (.app (.app (.app _ _) _) _) _ => simp [rootStep?] at h

/-- Leftmost-outermost single `TreeStep`. -/
def loStep? (t : TreeTerm) : Option TreeTerm :=
  match rootStep? t with
  | some u => some u
  | none =>
    match t with
    | .node => none
    | .app f a =>
      match loStep? f with
      | some f' => some (f' ▲ a)
      | none =>
        match loStep? a with
        | some a' => some (f ▲ a')
        | none => none

theorem loStep?_sound {t u : TreeTerm} (h : loStep? t = some u) : TreeStep t u := by
  induction t generalizing u with
  | node => simp [loStep?, rootStep?] at h
  | app f a ihf iha =>
    unfold loStep? at h
    cases hr : rootStep? (f ▲ a) with
    | some r =>
      rw [hr] at h; dsimp only at h; cases h; exact rootStep?_sound hr
    | none =>
      rw [hr] at h; dsimp only at h
      cases hf : loStep? f with
      | some f' =>
        rw [hf] at h; dsimp only at h; cases h; exact .appL a (ihf hf)
      | none =>
        rw [hf] at h; dsimp only at h
        cases ha : loStep? a with
        | some a' =>
          rw [ha] at h; dsimp only at h; cases h; exact .appR f (iha ha)
        | none =>
          rw [ha] at h; dsimp only at h; cases h

theorem loStep?_none_norm {t : TreeTerm} (h : loStep? t = none) : TreeNorm t := by
  induction t with
  | node => exact .leaf
  | app f a ihf iha =>
    unfold loStep? at h
    cases hr : rootStep? (f ▲ a) with
    | some r => rw [hr] at h; dsimp only at h; cases h
    | none =>
      rw [hr] at h; dsimp only at h
      cases hf : loStep? f with
      | some f' => rw [hf] at h; dsimp only at h; cases h
      | none =>
        rw [hf] at h; dsimp only at h
        cases ha : loStep? a with
        | some a' => rw [ha] at h; dsimp only at h; cases h
        | none =>
          have hnf := ihf hf
          have hna := iha ha
          cases hnf with
          | leaf => exact .stem hna
          | @stem x hx => exact .fork hx hna
          | @fork w x hw hx =>
            cases hw with
            | leaf => simp [rootStep?] at hr
            | @stem _ _ => simp [rootStep?] at hr
            | @fork _ _ _ _ => simp [rootStep?] at hr

/-- Every strongly normalizing `TreeTerm` is weakly normalizing (`TreeSN t → TreeWN t`). -/
theorem treeSN_imp_WN {t : TreeTerm} (h : TreeSN t) : TreeWN t := by
  induction h with
  | intro x _ ih =>
    cases hs : loStep? x with
    | none => exact ⟨x, .refl x, loStep?_none_norm hs⟩
    | some y =>
      have hstep : TreeStep x y := loStep?_sound hs
      obtain ⟨M, hMsteps, hMnorm⟩ := ih y hstep
      exact ⟨M, .step hstep hMsteps, hMnorm⟩

/-- Fuel-bounded weak-normalization checker. -/
def wnFuel : Nat → TreeTerm → Bool
  | 0, t => (loStep? t).isNone
  | k + 1, t =>
    match loStep? t with
    | none => true
    | some u => wnFuel k u

theorem wnFuel_sound {k : Nat} {t : TreeTerm} (h : wnFuel k t = true) : TreeWN t := by
  induction k generalizing t with
  | zero =>
    unfold wnFuel at h
    cases hs : loStep? t with
    | none => exact ⟨t, .refl t, loStep?_none_norm hs⟩
    | some _ => rw [hs] at h; cases h
  | succ k ih =>
    unfold wnFuel at h
    cases hs : loStep? t with
    | none => exact ⟨t, .refl t, loStep?_none_norm hs⟩
    | some u =>
      rw [hs] at h
      obtain ⟨M, hM, hMn⟩ := ih h
      exact ⟨M, .step (loStep?_sound hs) hM, hMn⟩

/-- Structurally recursive bottom-up table of all closed `TreeTerm`s of sizes `0..n`
(reduces cleanly inside `decide +kernel` with zero well-founded recursion!). -/
def enumTreesTable : Nat → List (List TreeTerm)
  | 0 => [[]]
  | n + 1 =>
    let prev := enumTreesTable n
    let cur : List TreeTerm :=
      match n with
      | 0 => [.node]
      | m + 1 =>
        (List.range (m + 1)).flatMap fun i =>
          let ls := prev.getD (i + 1) []
          let rs := prev.getD (m + 1 - i) []
          ls.flatMap fun l => rs.map fun r => l ▲ r
    prev ++ [cur]

/-- Enumerate all closed `TreeTerm`s of exact `treeSize` `n`. -/
def enumTrees (n : Nat) : List TreeTerm :=
  (enumTreesTable n).getD n []

theorem enumTreesTable_length (n : Nat) : (enumTreesTable n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [enumTreesTable, ih]

theorem enumTreesTable_getD_lt {k n : Nat} (hk : k ≤ n) :
    (enumTreesTable n).getD k [] = (enumTreesTable k).getD k [] := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    if hkn : k ≤ n then
      simp only [enumTreesTable, List.getD_eq_getElem?_getD]
      have hlen : k < (enumTreesTable n).length := by rw [enumTreesTable_length]; omega
      rw [List.getElem?_append_left hlen, ← List.getD_eq_getElem?_getD]
      exact ih hkn
    else
      have hkeq : k = n + 1 := by omega
      subst hkeq; rfl

theorem enumTrees_succ_succ (m : Nat) :
    enumTrees (m + 2) =
      (List.range (m + 1)).flatMap fun i =>
        let ls := enumTrees (i + 1)
        let rs := enumTrees (m + 1 - i)
        ls.flatMap fun l => rs.map fun r => l ▲ r := by
  unfold enumTrees
  have hstep : enumTreesTable (m + 2) = enumTreesTable (m + 1) ++
      [(List.range (m + 1)).flatMap fun i =>
        let ls := (enumTreesTable (m + 1)).getD (i + 1) []
        let rs := (enumTreesTable (m + 1)).getD (m + 1 - i) []
        ls.flatMap fun l => rs.map fun r => l ▲ r] := rfl
  rw [hstep, List.getD_eq_getElem?_getD]
  have hlen : (enumTreesTable (m + 1)).length = m + 2 := enumTreesTable_length (m + 1)
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  have hflat : ∀ (l : List Nat) (f g : Nat → List TreeTerm),
      (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := by
    intro l f g hfg
    induction l with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.flatMap_cons]
      rw [hfg a (List.mem_cons_self), ih fun x hx => hfg x (List.mem_cons_of_mem a hx)]
  refine hflat (List.range (m + 1)) _ _ fun i hi => ?_
  rw [List.mem_range] at hi
  have h1 : (enumTreesTable (m + 1)).getD (i + 1) [] = (enumTreesTable (i + 1)).getD (i + 1) [] :=
    enumTreesTable_getD_lt (by omega)
  have h2 : (enumTreesTable (m + 1)).getD (m + 1 - i) [] =
      (enumTreesTable (m + 1 - i)).getD (m + 1 - i) [] :=
    enumTreesTable_getD_lt (by omega)
  rw [h1, h2]

theorem treeSize_pos (t : TreeTerm) : 1 ≤ treeSize t := by
  induction t with
  | node => exact Nat.le_refl 1
  | app f a ihf iha => simp [treeSize]; omega

theorem mem_enumTrees : ∀ (n : Nat) (t : TreeTerm), treeSize t = n → t ∈ enumTrees n := by
  intro n
  refine Nat.strongRecOn n fun n ih => ?_
  intro t ht
  cases t with
  | node =>
    simp [treeSize] at ht
    subst ht
    simp [enumTrees, enumTreesTable]
  | app f a =>
    have hf1 : 1 ≤ treeSize f := treeSize_pos f
    have ha1 : 1 ≤ treeSize a := treeSize_pos a
    simp only [treeSize] at ht
    match n with
    | 0 => omega
    | 1 => omega
    | m + 2 =>
      rw [enumTrees_succ_succ m, List.mem_flatMap]
      refine ⟨treeSize f - 1, ?_, ?_⟩
      · rw [List.mem_range]; omega
      · rw [List.mem_flatMap]
        have hfl : treeSize f - 1 + 1 = treeSize f := by omega
        have har : m + 1 - (treeSize f - 1) = treeSize a := by omega
        rw [hfl, har]
        refine ⟨f, ih (treeSize f) (by omega) f rfl, ?_⟩
        rw [List.mem_map]
        exact ⟨a, ih (treeSize a) (by omega) a rfl, rfl⟩

/-- Check `p` on all pairs `l ▲ r` with `l ∈ ls`, `r ∈ rs` (keeps list depth tiny for `decide +kernel`). -/
def allPairs (p : TreeTerm → Bool) (ls rs : List TreeTerm) : Bool :=
  ls.all fun l => rs.all fun r => p (l ▲ r)

theorem allPairs_sound {p : TreeTerm → Bool} {ls rs : List TreeTerm}
    (h : allPairs p ls rs = true) {l r : TreeTerm} (hl : l ∈ ls) (hr : r ∈ rs) :
    p (l ▲ r) = true := by
  unfold allPairs at h
  rw [List.all_eq_true] at h
  have h1 := h l hl
  rw [List.all_eq_true] at h1
  exact h1 r hr

theorem all_wn_of_enum (n fuel : Nat) (h : (enumTrees n).all (wnFuel fuel) = true) :
    ∀ t, treeSize t = n → TreeWN t := by
  intro t ht
  have hmem : t ∈ enumTrees n := mem_enumTrees n t ht
  rw [List.all_eq_true] at h
  exact wnFuel_sound (h t hmem)

theorem tree_sz1_WN : (enumTrees 1).all (wnFuel 0) = true := by decide +kernel
theorem tree_sz2_WN : (enumTrees 2).all (wnFuel 0) = true := by decide +kernel
theorem tree_sz3_WN : (enumTrees 3).all (wnFuel 0) = true := by decide +kernel
theorem tree_sz4_WN : (enumTrees 4).all (wnFuel 1) = true := by decide +kernel
theorem tree_sz5_WN : (enumTrees 5).all (wnFuel 1) = true := by decide +kernel
theorem tree_sz6_WN : (enumTrees 6).all (wnFuel 2) = true := by decide +kernel
theorem tree_sz7_WN : (enumTrees 7).all (wnFuel 3) = true := by decide +kernel
theorem tree_sz8_WN : (enumTrees 8).all (wnFuel 5) = true := by decide +kernel
theorem tree_sz9_WN : (enumTrees 9).all (wnFuel 9) = true := by decide +kernel

-- Size 10 (4,862 terms) sharded cleanly across the 9 `(size l, size r)` splits!
theorem tree_sz10_1_9_WN : allPairs (wnFuel 26) (enumTrees 1) (enumTrees 9) = true := by decide +kernel
theorem tree_sz10_2_8_WN : allPairs (wnFuel 26) (enumTrees 2) (enumTrees 8) = true := by decide +kernel
theorem tree_sz10_3_7_WN : allPairs (wnFuel 26) (enumTrees 3) (enumTrees 7) = true := by decide +kernel
theorem tree_sz10_4_6_WN : allPairs (wnFuel 26) (enumTrees 4) (enumTrees 6) = true := by decide +kernel
theorem tree_sz10_5_5_WN : allPairs (wnFuel 26) (enumTrees 5) (enumTrees 5) = true := by decide +kernel
theorem tree_sz10_6_4_WN : allPairs (wnFuel 46) (enumTrees 6) (enumTrees 4) = true := by decide +kernel
theorem tree_sz10_7_3_WN : allPairs (wnFuel 26) (enumTrees 7) (enumTrees 3) = true := by decide +kernel
theorem tree_sz10_8_2_WN : allPairs (wnFuel 26) (enumTrees 8) (enumTrees 2) = true := by decide +kernel
theorem tree_sz10_9_1_WN : allPairs (wnFuel 26) (enumTrees 9) (enumTrees 1) = true := by decide +kernel

theorem tree_sz10_all_WN {t : TreeTerm} (hsz : treeSize t = 10) : TreeWN t := by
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
    · exact wnFuel_sound (allPairs_sound tree_sz10_1_9_WN (mem_enumTrees 1 f hf) (mem_enumTrees 9 a (by omega)))
    · exact wnFuel_sound (allPairs_sound tree_sz10_2_8_WN (mem_enumTrees 2 f hf) (mem_enumTrees 8 a (by omega)))
    · exact wnFuel_sound (allPairs_sound tree_sz10_3_7_WN (mem_enumTrees 3 f hf) (mem_enumTrees 7 a (by omega)))
    · exact wnFuel_sound (allPairs_sound tree_sz10_4_6_WN (mem_enumTrees 4 f hf) (mem_enumTrees 6 a (by omega)))
    · exact wnFuel_sound (allPairs_sound tree_sz10_5_5_WN (mem_enumTrees 5 f hf) (mem_enumTrees 5 a (by omega)))
    · exact wnFuel_sound (allPairs_sound tree_sz10_6_4_WN (mem_enumTrees 6 f hf) (mem_enumTrees 4 a (by omega)))
    · exact wnFuel_sound (allPairs_sound tree_sz10_7_3_WN (mem_enumTrees 7 f hf) (mem_enumTrees 3 a (by omega)))
    · exact wnFuel_sound (allPairs_sound tree_sz10_8_2_WN (mem_enumTrees 8 f hf) (mem_enumTrees 2 a (by omega)))
    · exact wnFuel_sound (allPairs_sound tree_sz10_9_1_WN (mem_enumTrees 9 f hf) (mem_enumTrees 1 a (by omega)))

/-- Every closed `TreeTerm` of `treeSize t ≤ 10` (evaluated count: 6,918) weakly normalizes. -/
theorem tree_le_10_WN {t : TreeTerm} (hsz : treeSize t ≤ 10) : TreeWN t := by
  have hpos := treeSize_pos t
  have hcases : treeSize t = 1 ∨ treeSize t = 2 ∨ treeSize t = 3 ∨ treeSize t = 4 ∨
      treeSize t = 5 ∨ treeSize t = 6 ∨ treeSize t = 7 ∨ treeSize t = 8 ∨
      treeSize t = 9 ∨ treeSize t = 10 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h
  · exact all_wn_of_enum 1 0 tree_sz1_WN t h
  · exact all_wn_of_enum 2 0 tree_sz2_WN t h
  · exact all_wn_of_enum 3 0 tree_sz3_WN t h
  · exact all_wn_of_enum 4 1 tree_sz4_WN t h
  · exact all_wn_of_enum 5 1 tree_sz5_WN t h
  · exact all_wn_of_enum 6 2 tree_sz6_WN t h
  · exact all_wn_of_enum 7 3 tree_sz7_WN t h
  · exact all_wn_of_enum 8 5 tree_sz8_WN t h
  · exact all_wn_of_enum 9 9 tree_sz9_WN t h
  · exact tree_sz10_all_WN h

/-- All 1-step `TreeStep` reducts of `t` (complete list for Strong Normalization certification). -/
def allSteps : TreeTerm → List TreeTerm
  | .node => []
  | .app f a =>
    (match rootStep? (f ▲ a) with | some r => [r] | none => []) ++
    (allSteps f).map (· ▲ a) ++
    (allSteps a).map (f ▲ ·)

theorem allSteps_complete {t u : TreeTerm} (h : TreeStep t u) : u ∈ allSteps t := by
  induction h with
  | leaf y z => simp [allSteps, rootStep?]
  | stem x y z => simp [allSteps, rootStep?]
  | fork w x y z => simp [allSteps, rootStep?]
  | appL a _ ih =>
    simp only [allSteps, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨_, ih, rfl⟩)
  | appR f _ ih =>
    simp only [allSteps, List.mem_append, List.mem_map]
    exact Or.inr ⟨_, ih, rfl⟩

/-- Fuel-bounded Strong Normalization checker over all `TreeStep` paths. -/
def snFuel : Nat → TreeTerm → Bool
  | 0, t => (allSteps t).isEmpty
  | k + 1, t => (allSteps t).all (snFuel k)

theorem snFuel_sound {k : Nat} {t : TreeTerm} (h : snFuel k t = true) : TreeSN t := by
  induction k generalizing t with
  | zero =>
    unfold snFuel at h
    refine Acc.intro t fun u hu => ?_
    have hmem : u ∈ allSteps t := allSteps_complete hu
    cases he : allSteps t with
    | nil => rw [he] at hmem; cases hmem
    | cons _ _ => rw [he] at h; simp at h
  | succ k ih =>
    unfold snFuel at h
    rw [List.all_eq_true] at h
    exact Acc.intro t fun u hu => ih (h u (allSteps_complete hu))

theorem all_sn_of_enum (n fuel : Nat) (h : (enumTrees n).all (snFuel fuel) = true) :
    ∀ t, treeSize t = n → TreeSN t := by
  intro t ht
  rw [List.all_eq_true] at h
  exact snFuel_sound (h t (mem_enumTrees n t ht))

theorem tree_sz1_SN : (enumTrees 1).all (snFuel 0) = true := by decide +kernel
theorem tree_sz2_SN : (enumTrees 2).all (snFuel 0) = true := by decide +kernel
theorem tree_sz3_SN : (enumTrees 3).all (snFuel 0) = true := by decide +kernel
theorem tree_sz4_SN : (enumTrees 4).all (snFuel 1) = true := by decide +kernel
theorem tree_sz5_SN : (enumTrees 5).all (snFuel 1) = true := by decide +kernel
theorem tree_sz6_SN : (enumTrees 6).all (snFuel 2) = true := by decide +kernel
theorem tree_sz7_SN : (enumTrees 7).all (snFuel 3) = true := by decide +kernel
theorem tree_sz8_SN : (enumTrees 8).all (snFuel 5) = true := by decide +kernel
theorem tree_sz9_SN : (enumTrees 9).all (snFuel 9) = true := by decide +kernel

/-- Every closed `TreeTerm` of `treeSize t ≤ 9` (evaluated count: 2,056) is Strongly Normalizing. -/
theorem tree_le_9_SN {t : TreeTerm} (hsz : treeSize t ≤ 9) : TreeSN t := by
  have hpos := treeSize_pos t
  have hcases : treeSize t = 1 ∨ treeSize t = 2 ∨ treeSize t = 3 ∨ treeSize t = 4 ∨
      treeSize t = 5 ∨ treeSize t = 6 ∨ treeSize t = 7 ∨ treeSize t = 8 ∨ treeSize t = 9 := by
    omega
  rcases hcases with h | h | h | h | h | h | h | h | h
  · exact all_sn_of_enum 1 0 tree_sz1_SN t h
  · exact all_sn_of_enum 2 0 tree_sz2_SN t h
  · exact all_sn_of_enum 3 0 tree_sz3_SN t h
  · exact all_sn_of_enum 4 1 tree_sz4_SN t h
  · exact all_sn_of_enum 5 1 tree_sz5_SN t h
  · exact all_sn_of_enum 6 2 tree_sz6_SN t h
  · exact all_sn_of_enum 7 3 tree_sz7_SN t h
  · exact all_sn_of_enum 8 5 tree_sz8_SN t h
  · exact all_sn_of_enum 9 9 tree_sz9_SN t h

/-! ### Minimal Non-Normalizing Witness at Size 11 (`omega11_a`) -/

/-- Split a term `t` into `(h, args)` keeping `k` leftmost spine arguments in `h`. -/
def splitSpineAux (t : TreeTerm) (acc : List TreeTerm) : List TreeTerm :=
  match t with
  | .node => acc
  | .app f a => splitSpineAux f (a :: acc)

def splitSpine (k : Nat) (t : TreeTerm) : TreeTerm × List TreeTerm :=
  let all := splitSpineAux t []
  (appList Δ (all.take k), all.drop k)

/-- Check that `spineLen (treedevN i h) ≥ 3` for all `i < P`. -/
def allSpineGe3 : Nat → TreeTerm → Bool
  | 0, _ => true
  | k + 1, h => decide (spineLen h ≥ 3) && allSpineGe3 k (treedev h)

theorem allSpineGe3_sound {P : Nat} {h : TreeTerm} (hall : allSpineGe3 P h = true) :
    ∀ i, i < P → spineLen (treedevN i h) ≥ 3 := by
  induction P generalizing h with
  | zero => intro i hi; omega
  | succ P ih =>
    unfold allSpineGe3 at hall
    rw [Bool.and_eq_true] at hall
    intro i hi
    cases i with
    | zero => exact of_decide_eq_true hall.1
    | succ i => exact ih hall.2 i (Nat.lt_of_succ_lt_succ hi)

/-- **Minimal non-normalizing closed `TreeTerm` (11 nodes)**:
`omega11_a := Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ Δ) ▲ Δ) ▲ (Δ ▲ (Δ ▲ (Δ ▲ Δ)))`. -/
def omega11_a : TreeTerm :=
  Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ (Δ ▲ Δ) ▲ Δ) ▲ (Δ ▲ (Δ ▲ (Δ ▲ Δ)))

/-- Second minimal non-normalizing closed `TreeTerm` (11 nodes):
`omega11_b := Δ ▲ (Δ ▲ Δ) ▲ Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ Δ))) ▲ (Δ ▲ (Δ ▲ Δ))`. -/
def omega11_b : TreeTerm :=
  Δ ▲ (Δ ▲ Δ) ▲ Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ Δ))) ▲ (Δ ▲ (Δ ▲ Δ))

theorem omega11_a_size : treeSize omega11_a = 11 := rfl
theorem omega11_b_size : treeSize omega11_b = 11 := rfl

def headA : TreeTerm := (splitSpine 3 (treedevN 5 omega11_a)).1
def initArgsA : List TreeTerm := (splitSpine 3 (treedevN 5 omega11_a)).2
def extraA : List TreeTerm := (splitSpine 3 (treedevN 35 headA)).2

theorem omega11_a_init_eq : treedevN 5 omega11_a = appList headA initArgsA := by decide +kernel
theorem omega11_a_cycle_eq : treedevN 35 headA = appList headA extraA := by decide +kernel
theorem omega11_a_cycle_ge3 : allSpineGe3 35 headA = true := by decide +kernel

/-- **`omega11_a_not_WN`**: `omega11_a` (11 nodes) has no normal form. -/
theorem omega11_a_not_WN : ¬ TreeWN omega11_a :=
  treedev_head_cycle_not_WN (by omega) omega11_a_init_eq omega11_a_cycle_eq
    (allSpineGe3_sound omega11_a_cycle_ge3)

/-- **`omega11_a_not_SN`**: `omega11_a` (11 nodes) is not strongly normalizing. -/
theorem omega11_a_not_SN : ¬ TreeSN omega11_a :=
  fun h => omega11_a_not_WN (treeSN_imp_WN h)

/-- **Exact Minimal Divergence Threshold of Tree Calculus (`tree_divergence_threshold_11`)**:
every closed `TreeTerm` of size `≤ 10` normalizes, while `omega11_a` of size `11` has no normal form! -/
theorem tree_divergence_threshold_11 :
    (∀ t, treeSize t ≤ 10 → TreeWN t) ∧ (∃ t, treeSize t = 11 ∧ ¬ TreeWN t) :=
  ⟨fun _ h => tree_le_10_WN h, ⟨omega11_a, omega11_a_size, omega11_a_not_WN⟩⟩

end MinimalThreshold

/-! ## Part 2: The 3-Rule Subcalculus Phase Diagram (`{leaf, stem, fork}`) -/

section Subcalculi

/-! ### 2A. `{leaf, fork}` (`StepLF`, dropping `stem`): Unconditional Strong Normalization -/

/-- Tree Calculus without `stem` (only `leaf` and `fork`). -/
inductive StepLF : TreeTerm → TreeTerm → Prop
  | leaf (y z : TreeTerm) : StepLF (Δ ▲ Δ ▲ y ▲ z) y
  | fork (w x y z : TreeTerm) : StepLF (Δ ▲ (Δ ▲ w ▲ x) ▲ y ▲ z) (z ▲ w ▲ x)
  | appL {f f' : TreeTerm} (a : TreeTerm) : StepLF f f' → StepLF (f ▲ a) (f' ▲ a)
  | appR (f : TreeTerm) {a a' : TreeTerm} : StepLF a a' → StepLF (f ▲ a) (f ▲ a')

/-- Every `StepLF` step strictly shrinks `treeSize`! -/
theorem stepLF_size_lt {t u : TreeTerm} (h : StepLF t u) : treeSize u < treeSize t := by
  induction h with
  | leaf y z =>
    have hz := treeSize_pos z
    simp [treeSize]; omega
  | fork w x y z =>
    have hy := treeSize_pos y
    simp [treeSize]; omega
  | appL a _ ih => simp [treeSize]; omega
  | appR f _ ih => simp [treeSize]; omega

/-- **Unconditional Strong Normalization of `{leaf, fork}` (`stepLF_SN`)**:
without `stem`, every `TreeTerm` is strongly normalizing! -/
theorem stepLF_SN (t : TreeTerm) : Acc (fun u t => StepLF t u) t := by
  have hwf : WellFounded (fun u t => treeSize u < treeSize t) :=
    InvImage.wf treeSize Nat.lt_wfRel.wf
  refine WellFounded.induction hwf t fun x ih => ?_
  exact Acc.intro x fun y hy => ih y (stepLF_size_lt hy)

/-! ### 2B. `{leaf, stem}` (`StepLS`, dropping `fork`): Full `SKI` Universality + Extensionality on `SKS_t` vs `SKK_t` -/

/-- Tree Calculus without `fork` (only `leaf` and `stem`). -/
inductive StepLS : TreeTerm → TreeTerm → Prop
  | leaf (y z : TreeTerm) : StepLS (Δ ▲ Δ ▲ y ▲ z) y
  | stem (x y z : TreeTerm) : StepLS (Δ ▲ (Δ ▲ x) ▲ y ▲ z) ((y ▲ z) ▲ (x ▲ z))
  | appL {f f' : TreeTerm} (a : TreeTerm) : StepLS f f' → StepLS (f ▲ a) (f' ▲ a)
  | appR (f : TreeTerm) {a a' : TreeTerm} : StepLS a a' → StepLS (f ▲ a) (f ▲ a')

inductive StepsLS : TreeTerm → TreeTerm → Prop
  | refl (t : TreeTerm) : StepsLS t t
  | step {t u v : TreeTerm} : StepLS t u → StepsLS u v → StepsLS t v

theorem StepsLS.single {t u : TreeTerm} (h : StepLS t u) : StepsLS t u := .step h (.refl u)

theorem StepsLS.trans {t u v : TreeTerm} (h1 : StepsLS t u) (h2 : StepsLS u v) : StepsLS t v := by
  induction h1 with
  | refl => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem StepsLS.appL {f f' : TreeTerm} (a : TreeTerm) (h : StepsLS f f') :
    StepsLS (f ▲ a) (f' ▲ a) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step (.appL a s) ih

theorem StepsLS.appR (f : TreeTerm) {a a' : TreeTerm} (h : StepsLS a a') :
    StepsLS (f ▲ a) (f ▲ a') := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step (.appR f s) ih

theorem StepsLS.app {f f' a a' : TreeTerm} (hf : StepsLS f f') (ha : StepsLS a a') :
    StepsLS (f ▲ a) (f' ▲ a') :=
  (StepsLS.appL a hf).trans (StepsLS.appR f' ha)

theorem K_t_stepsLS (x y : TreeTerm) : StepsLS (K_t ▲ x ▲ y) x :=
  .single (.leaf x y)

theorem I_t_stepsLS (x : TreeTerm) : StepsLS (I_t ▲ x) x :=
  (StepsLS.single (.stem Δ K_t x)).trans (K_t_stepsLS x (Δ ▲ x))

theorem stemWrap_stepsLS (y : TreeTerm) : StepsLS (stemWrap ▲ y) (Δ ▲ (Δ ▲ y)) :=
  .step (.stem Δ (K_t ▲ Δ) y) (StepsLS.appL (Δ ▲ y) (K_t_stepsLS Δ y))

theorem S_step_stepsLS (x : TreeTerm) : StepsLS (S_step ▲ x) (Δ ▲ (Δ ▲ (K_t ▲ x))) :=
  .step (.stem K_t (K_t ▲ stemWrap) x)
    ((StepsLS.appL (K_t ▲ x) (K_t_stepsLS stemWrap x)).trans (stemWrap_stepsLS (K_t ▲ x)))

theorem S_t_two_args_stepsLS (x y : TreeTerm) : StepsLS (S_t ▲ x ▲ y) (Δ ▲ (Δ ▲ y) ▲ x) := by
  have h1 : StepsLS (S_t ▲ x) ((S_step ▲ x) ▲ (K_t ▲ stemWrap ▲ x)) :=
    .single (.stem (K_t ▲ stemWrap) S_step x)
  have h2 : StepsLS ((S_step ▲ x) ▲ (K_t ▲ stemWrap ▲ x)) (Δ ▲ (Δ ▲ (K_t ▲ x)) ▲ stemWrap) :=
    StepsLS.app (S_step_stepsLS x) (K_t_stepsLS stemWrap x)
  have h3 : StepsLS (Δ ▲ (Δ ▲ (K_t ▲ x)) ▲ stemWrap ▲ y) ((stemWrap ▲ y) ▲ (K_t ▲ x ▲ y)) :=
    .single (.stem (K_t ▲ x) stemWrap y)
  have h4 : StepsLS ((stemWrap ▲ y) ▲ (K_t ▲ x ▲ y)) (Δ ▲ (Δ ▲ y) ▲ x) :=
    StepsLS.app (stemWrap_stepsLS y) (K_t_stepsLS x y)
  exact ((StepsLS.appL y (h1.trans h2)).trans h3).trans h4

theorem S_t_stepsLS (x y z : TreeTerm) : StepsLS (S_t ▲ x ▲ y ▲ z) ((x ▲ z) ▲ (y ▲ z)) :=
  (StepsLS.appL z (S_t_two_args_stepsLS x y)).trans (.single (.stem y x z))

theorem B_t_stepsLS (x y z : TreeTerm) : StepsLS (B_t ▲ x ▲ y ▲ z) (x ▲ (y ▲ z)) :=
  (((StepsLS.appL z (StepsLS.appL y ((S_t_stepsLS (K_t ▲ S_t) K_t x).trans
    (StepsLS.appL (K_t ▲ x) (K_t_stepsLS S_t x))))).trans (S_t_stepsLS (K_t ▲ x) y z)).trans
    (StepsLS.appL (y ▲ z) (K_t_stepsLS x z)))

theorem M_t_stepsLS (x : TreeTerm) : StepsLS (M_t ▲ x) (x ▲ x) :=
  (S_t_stepsLS I_t I_t x).trans (StepsLS.app (I_t_stepsLS x) (I_t_stepsLS x))

/-- **Turing's fixed-point combinator `Theta_t` runs strictly inside `{leaf, stem}` (zero `fork` rules!)**. -/
theorem Theta_t_stepsLS (f : TreeTerm) : StepsLS (Theta_t ▲ f) (f ▲ (Theta_t ▲ f)) :=
  ((StepsLS.appL f (B_t_stepsLS (S_t ▲ I_t) M_t thetaA_t)).trans
    (S_t_stepsLS I_t (M_t ▲ thetaA_t) f)).trans
    (StepsLS.app (I_t_stepsLS f) (StepsLS.appL f (M_t_stepsLS thetaA_t)))

/-- **Full `SKI` simulation inside `{leaf, stem}` (`trSKI_tree_stepsLS`)**:
every `SKI` reduction runs in `{leaf, stem}` with ZERO `fork` rules! -/
theorem trSKI_tree_stepLS {t u : Term} (h : WStep t u) : StepsLS (trSKI_tree t) (trSKI_tree u) := by
  induction h with
  | S x y z => exact S_t_stepsLS (trSKI_tree x) (trSKI_tree y) (trSKI_tree z)
  | K x y => exact K_t_stepsLS (trSKI_tree x) (trSKI_tree y)
  | I x => exact I_t_stepsLS (trSKI_tree x)
  | left a _ ih => exact StepsLS.appL (trSKI_tree a) ih
  | right f _ ih => exact StepsLS.appR (trSKI_tree f) ih

theorem trSKI_tree_stepsLS {t u : Term} (h : WSteps t u) : StepsLS (trSKI_tree t) (trSKI_tree u) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact (trSKI_tree_stepLS s).trans ih

/-- Normal forms of `SKS_t` and `SKK_t` under `{leaf, stem}`. -/
def SKS_nf : TreeTerm := Δ ▲ (Δ ▲ S_t) ▲ K_t
def SKK_nf : TreeTerm := Δ ▲ (Δ ▲ K_t) ▲ K_t

theorem SKS_t_to_nf_LS : StepsLS SKS_t SKS_nf := S_t_two_args_stepsLS K_t S_t
theorem SKK_t_to_nf_LS : StepsLS SKK_t SKK_nf := S_t_two_args_stepsLS K_t K_t

/-- Applicative congruence identifying `SKS_nf` with `SKK_nf` and ignoring the erased
second argument of `K_t`. -/
inductive LSExtEq : TreeTerm → TreeTerm → Prop
  | refl (t : TreeTerm) : LSExtEq t t
  | sks_skk : LSExtEq SKS_nf SKK_nf
  | skk_sks : LSExtEq SKK_nf SKS_nf
  | k_ignore {a₁ a₂ b₁ b₂ : TreeTerm} : LSExtEq a₁ a₂ → LSExtEq (K_t ▲ a₁ ▲ b₁) (K_t ▲ a₂ ▲ b₂)
  | app {f f' a a' : TreeTerm} : LSExtEq f f' → LSExtEq a a' → LSExtEq (f ▲ a) (f' ▲ a')

theorem LSExtEq.symm {t u : TreeTerm} (h : LSExtEq t u) : LSExtEq u t := by
  induction h with
  | refl => exact .refl _
  | sks_skk => exact .skk_sks
  | skk_sks => exact .sks_skk
  | k_ignore _ iha => exact .k_ignore iha
  | app _ _ ihf iha => exact .app ihf iha

theorem LSExtEq_node_left {u : TreeTerm} (h : LSExtEq Δ u) : u = Δ := by
  cases h with
  | refl => rfl

theorem LSExtEq_stem_left {x u : TreeTerm} (h : LSExtEq (Δ ▲ x) u) :
    ∃ x', u = Δ ▲ x' ∧ LSExtEq x x' := by
  cases h with
  | refl => exact ⟨x, rfl, .refl x⟩
  | app hf ha =>
    have hf' := LSExtEq_node_left hf
    subst hf'
    exact ⟨_, rfl, ha⟩

theorem stepLS_to_treeStep {t u : TreeTerm} (h : StepLS t u) : TreeStep t u := by
  induction h with
  | leaf y z => exact .leaf y z
  | stem x y z => exact .stem x y z
  | appL a _ ih => exact .appL a ih
  | appR f _ ih => exact .appR f ih

theorem stepsLS_normal_eq {M u : TreeTerm} (hM : TreeNorm M) (hs : StepsLS M u) : u = M := by
  cases hs with
  | refl => rfl
  | step s _ => exact False.elim ((treeNorm_iff_normal M).1 hM _ (stepLS_to_treeStep s))

theorem SKS_nf_norm : TreeNorm SKS_nf := loStep?_none_norm (by decide +kernel)
theorem SKK_nf_norm : TreeNorm SKK_nf := loStep?_none_norm (by decide +kernel)

theorem SKS_nf_normal_LS : ∀ u, ¬ StepLS SKS_nf u := fun u h =>
  (treeNorm_iff_normal SKS_nf).1 SKS_nf_norm u (stepLS_to_treeStep h)

theorem SKK_nf_normal_LS : ∀ u, ¬ StepLS SKK_nf u := fun u h =>
  (treeNorm_iff_normal SKK_nf).1 SKK_nf_norm u (stepLS_to_treeStep h)

/-- `StepLS` is simulated directly by `StepsLS` across `LSExtEq`! -/
theorem LSExtEq_sim_step {t₁ t₂ u₁ : TreeTerm} (heq : LSExtEq t₁ t₂) (hs : StepLS t₁ u₁) :
    ∃ u₂, StepsLS t₂ u₂ ∧ LSExtEq u₁ u₂ := by
  induction heq generalizing u₁ with
  | refl t => exact ⟨u₁, StepsLS.single hs, .refl u₁⟩
  | sks_skk => exact False.elim (SKS_nf_normal_LS u₁ hs)
  | skk_sks => exact False.elim (SKK_nf_normal_LS u₁ hs)
  | @k_ignore a₁ a₂ b₁ b₂ ha iha =>
    cases hs with
    | leaf => exact ⟨a₂, StepsLS.single (.leaf a₂ b₂), ha⟩
    | appL _ hsf =>
      cases hsf with
      | appL _ hK =>
        cases hK with
        | appL _ hD => cases hD
        | appR _ hD => cases hD
      | appR _ hsa =>
        obtain ⟨a₂', ha2, hea⟩ := iha hsa
        exact ⟨K_t ▲ a₂' ▲ b₂, StepsLS.appL b₂ (StepsLS.appR K_t ha2), .k_ignore hea⟩
    | appR _ _ =>
      exact ⟨K_t ▲ a₂ ▲ b₂, .refl _, .k_ignore ha⟩
  | @app f₁ f₂ a₁ a₂ hf ha ihf iha =>
    cases hs with
    | appL _ hsf =>
      obtain ⟨f₂', h2, he⟩ := ihf hsf
      exact ⟨f₂' ▲ a₂, StepsLS.appL a₂ h2, .app he ha⟩
    | appR _ hsa =>
      obtain ⟨a₂', h2, he⟩ := iha hsa
      exact ⟨f₂ ▲ a₂', StepsLS.appR f₂ h2, .app hf he⟩
    | leaf =>
      cases hf with
      | refl => exact ⟨_, StepsLS.single (.leaf _ a₂), .refl _⟩
      | app hf' hy =>
        obtain ⟨x', hx', hxx⟩ := LSExtEq_stem_left hf'
        have hx'n : x' = Δ := LSExtEq_node_left hxx
        subst hx'; subst hx'n
        exact ⟨_, StepsLS.single (.leaf _ a₂), hy⟩
    | @stem x y _ =>
      cases hf with
      | refl =>
        exact ⟨(y ▲ a₂) ▲ (x ▲ a₂), StepsLS.single (.stem x y a₂),
          .app (.app (.refl y) ha) (.app (.refl x) ha)⟩
      | sks_skk =>
        exact ⟨(K_t ▲ a₂) ▲ (K_t ▲ a₂), StepsLS.single (.stem K_t K_t a₂), .k_ignore ha⟩
      | skk_sks =>
        exact ⟨(K_t ▲ a₂) ▲ (S_t ▲ a₂), StepsLS.single (.stem S_t K_t a₂), .k_ignore ha⟩
      | app hf' hy =>
        obtain ⟨sx', hsx', hsx⟩ := LSExtEq_stem_left hf'
        obtain ⟨x', hx', hxx⟩ := LSExtEq_stem_left hsx
        subst hsx'; subst hx'
        exact ⟨(_ ▲ a₂) ▲ (x' ▲ a₂), StepsLS.single (.stem x' _ a₂),
          .app (.app hy ha) (.app hxx ha)⟩

/-- Lift `LSExtEq` simulation to multi-step `StepsLS`! -/
theorem LSExtEq_sim_steps {t₁ t₂ u₁ : TreeTerm} (heq : LSExtEq t₁ t₂) (hs : StepsLS t₁ u₁) :
    ∃ u₂, StepsLS t₂ u₂ ∧ LSExtEq u₁ u₂ := by
  induction hs generalizing t₂ with
  | refl => exact ⟨t₂, .refl t₂, heq⟩
  | step s _ ih =>
    obtain ⟨b₂, hb2, hbe⟩ := LSExtEq_sim_step heq s
    obtain ⟨u₂, hu2, hue⟩ := ih hbe
    exact ⟨u₂, hb2.trans hu2, hue⟩

/-- Parallel reduction for `{leaf, stem}` (`ParLS`) for Takahashi Church–Rosser confluence. -/
inductive ParLS : TreeTerm → TreeTerm → Prop
  | node : ParLS Δ Δ
  | app {f f' a a' : TreeTerm} : ParLS f f' → ParLS a a' → ParLS (f ▲ a) (f' ▲ a')
  | redLeaf {y y' : TreeTerm} (z : TreeTerm) : ParLS y y' → ParLS (Δ ▲ Δ ▲ y ▲ z) y'
  | redStem {x x' y y' z z' : TreeTerm} :
      ParLS x x' → ParLS y y' → ParLS z z' →
      ParLS (Δ ▲ (Δ ▲ x) ▲ y ▲ z) ((y' ▲ z') ▲ (x' ▲ z'))

theorem ParLS.refl (t : TreeTerm) : ParLS t t := by
  induction t with
  | node => exact .node
  | app _ _ ihf iha => exact .app ihf iha

theorem parLS_of_stepLS {t u : TreeTerm} (h : StepLS t u) : ParLS t u := by
  induction h with
  | leaf y z => exact .redLeaf z (.refl y)
  | stem x y z => exact .redStem (.refl x) (.refl y) (.refl z)
  | appL a _ ih => exact .app ih (.refl a)
  | appR f _ ih => exact .app (.refl f) ih

theorem stepsLS_of_parLS {t u : TreeTerm} (h : ParLS t u) : StepsLS t u := by
  induction h with
  | node => exact .refl Δ
  | app _ _ ihf iha => exact StepsLS.app ihf iha
  | redLeaf z _ ihy => exact (StepsLS.single (.leaf _ z)).trans ihy
  | redStem _ _ _ ihx ihy ihz =>
    exact (StepsLS.single (.stem _ _ _)).trans (StepsLS.app (StepsLS.app ihy ihz) (StepsLS.app ihx ihz))

/-- Takahashi complete development for `{leaf, stem}`. -/
def devLS : TreeTerm → TreeTerm
  | .app (.app (.app .node .node) y) _ => devLS y
  | .app (.app (.app .node (.app .node x)) y) z => (devLS y ▲ devLS z) ▲ (devLS x ▲ devLS z)
  | .app f a => devLS f ▲ devLS a
  | .node => .node

theorem parLS_dev : ∀ {t u : TreeTerm}, ParLS t u → ParLS u (devLS t)
  | .node, _, .node => .node
  | .app (.app (.app .node .node) y) _, _, .redLeaf _ hy => @parLS_dev y _ hy
  | .app (.app (.app .node (.app .node x)) y) z, _, .redStem hx hy hz =>
    .app (.app (@parLS_dev y _ hy) (@parLS_dev z _ hz))
         (.app (@parLS_dev x _ hx) (@parLS_dev z _ hz))
  | .app (.app (.app .node .node) y) _, _, .app (.app (.app .node .node) hy) _ =>
    .redLeaf _ (@parLS_dev y _ hy)
  | .app (.app (.app .node (.app .node x)) y) z, _, .app (.app (.app .node (.app .node hx)) hy) hz =>
    .redStem (@parLS_dev x _ hx) (@parLS_dev y _ hy) (@parLS_dev z _ hz)
  | .app .node a, _, .app .node ha => .app .node (@parLS_dev a _ ha)
  | .app (.app .node x) y, _, .app (.app .node hx) hy =>
    .app (.app .node (@parLS_dev x _ hx)) (@parLS_dev y _ hy)
  | .app (.app (.app .node (.app (.app _ _) _)) _) z, _, .app hf hz =>
    .app (@parLS_dev _ _ hf) (@parLS_dev z _ hz)
  | .app (.app (.app (.app _ _) _) _) z, _, .app hf hz =>
    .app (@parLS_dev _ _ hf) (@parLS_dev z _ hz)

inductive ParsLS : TreeTerm → TreeTerm → Prop
  | refl (t : TreeTerm) : ParsLS t t
  | step {t u v : TreeTerm} : ParLS t u → ParsLS u v → ParsLS t v

theorem ParsLS.trans {t u v : TreeTerm} (h1 : ParsLS t u) (h2 : ParsLS u v) : ParsLS t v := by
  induction h1 with
  | refl => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem parsLS_of_stepsLS {t u : TreeTerm} (h : StepsLS t u) : ParsLS t u := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step (parLS_of_stepLS s) ih

theorem stepsLS_of_parsLS {t u : TreeTerm} (h : ParsLS t u) : StepsLS t u := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact (stepsLS_of_parLS s).trans ih

theorem parLS_strip {t u v : TreeTerm} (h1 : ParLS t u) (h2 : ParsLS t v) :
    ∃ w, ParsLS u w ∧ ParsLS v w := by
  induction h2 generalizing u with
  | refl => exact ⟨u, ParsLS.refl u, ParsLS.step h1 (ParsLS.refl u)⟩
  | step s _ ih =>
    obtain ⟨w, hw1, hw2⟩ := ih (parLS_dev s)
    exact ⟨w, ParsLS.step (parLS_dev h1) hw1, hw2⟩

/-- Church–Rosser confluence of `{leaf, stem}` (`stepsLS_confluent`). -/
theorem stepsLS_confluent {t u v : TreeTerm} (h1 : StepsLS t u) (h2 : StepsLS t v) :
    ∃ w, StepsLS u w ∧ StepsLS v w := by
  have hp1 := parsLS_of_stepsLS h1
  have hp2 := parsLS_of_stepsLS h2
  have hjoin : ∀ {a b c}, ParsLS a b → ParsLS a c → ∃ w, ParsLS b w ∧ ParsLS c w := by
    intro a b c hab hac
    induction hab generalizing c with
    | refl => exact ⟨c, hac, .refl c⟩
    | step s _ ih =>
      obtain ⟨w1, hw1, hw2⟩ := parLS_strip s hac
      obtain ⟨w, hwb, hwc⟩ := ih hw1
      exact ⟨w, hwb, hw2.trans hwc⟩
  obtain ⟨w, hwu, hwv⟩ := hjoin hp1 hp2
  exact ⟨w, stepsLS_of_parsLS hwu, stepsLS_of_parsLS hwv⟩

theorem LSExtEq_trueT_left {u : TreeTerm} (h : LSExtEq trueT u) : u = trueT := by
  obtain ⟨x', hx', hxx⟩ := LSExtEq_stem_left h
  have hx'n := LSExtEq_node_left hxx
  subst hx'; subst hx'n; rfl

/-- **Extensionality of `{leaf, stem}` on `SKS_t` vs `SKK_t` (`no_disc_SKS_SKK_in_LS`)**:
without `fork`, NO closed `TreeTerm` `D` can separate `SKS_t` from `SKK_t` into `trueT` vs `falseT`!
(Contrasts sharply with `TreeCalc.discSKS_tree_sep`, which uses `fork` to separate them!) -/
theorem no_disc_SKS_SKK_in_LS :
    ¬ ∃ D : TreeTerm, StepsLS (D ▲ SKS_t) trueT ∧ StepsLS (D ▲ SKK_t) falseT := by
  rintro ⟨D, hS, hK⟩
  obtain ⟨wS, hwS1, hwS2⟩ := stepsLS_confluent hS (StepsLS.appR D SKS_t_to_nf_LS)
  have hwSe : wS = trueT := stepsLS_normal_eq trueT_norm hwS1
  subst hwSe
  obtain ⟨wK, hwK1, hwK2⟩ := stepsLS_confluent hK (StepsLS.appR D SKK_t_to_nf_LS)
  have hwKe : wK = falseT := stepsLS_normal_eq falseT_norm hwK1
  subst hwKe
  obtain ⟨u₂, hu2, hue⟩ := LSExtEq_sim_steps (.app (.refl D) .sks_skk) hwS2
  have hu2e : u₂ = trueT := LSExtEq_trueT_left hue
  subst hu2e
  obtain ⟨w, hw1, hw2⟩ := stepsLS_confluent hu2 hwK2
  have hw1e : w = trueT := stepsLS_normal_eq trueT_norm hw1
  have hw2e : w = falseT := stepsLS_normal_eq falseT_norm hw2
  exact trueT_ne_falseT (hw1e.symm.trans hw2e)

/-! ### 2C. `{stem, fork}` (`StepSF`, dropping `leaf`): Conservation of `isApp` (No `I`, No `K`) -/

/-- Tree Calculus without `leaf` (only `stem` and `fork`). -/
inductive StepSF : TreeTerm → TreeTerm → Prop
  | stem (x y z : TreeTerm) : StepSF (Δ ▲ (Δ ▲ x) ▲ y ▲ z) ((y ▲ z) ▲ (x ▲ z))
  | fork (w x y z : TreeTerm) : StepSF (Δ ▲ (Δ ▲ w ▲ x) ▲ y ▲ z) (z ▲ w ▲ x)
  | appL {f f' : TreeTerm} (a : TreeTerm) : StepSF f f' → StepSF (f ▲ a) (f' ▲ a)
  | appR (f : TreeTerm) {a a' : TreeTerm} : StepSF a a' → StepSF (f ▲ a) (f ▲ a')

inductive StepsSF : TreeTerm → TreeTerm → Prop
  | refl (t : TreeTerm) : StepsSF t t
  | step {t u v : TreeTerm} : StepSF t u → StepsSF u v → StepsSF t v

/-- `isAppTree t`: `t` is an application (not the bare leaf `Δ`). -/
def isAppTree : TreeTerm → Prop
  | .node => False
  | .app _ _ => True

/-- **Conservation of `isAppTree` in `{stem, fork}` (`stepSF_preserves_isApp`)**:
without `leaf`, no application can ever reduce to `Δ`! -/
theorem stepSF_preserves_isApp {t u : TreeTerm} (h : StepSF t u) : isAppTree u := by
  cases h <;> trivial

theorem stepsSF_preserves_isApp {t u : TreeTerm} (h : StepsSF t u) (ht : isAppTree t) :
    isAppTree u := by
  induction h with
  | refl => exact ht
  | step s _ ih => exact ih (stepSF_preserves_isApp s)

/-- **No Identity Combinator in `{stem, fork}` (`no_I_in_SF`)**:
no closed `TreeTerm` `I_t` satisfies `StepsSF (I_t ▲ Δ) Δ`! -/
theorem no_I_in_SF : ¬ ∃ I_t : TreeTerm, StepsSF (I_t ▲ Δ) Δ := by
  rintro ⟨I_t, h⟩
  exact stepsSF_preserves_isApp h trivial

/-- **No Constant Combinator `K` in `{stem, fork}` (`no_K_in_SF`)**:
no closed `TreeTerm` `K_t` satisfies `∀ y, StepsSF (K_t ▲ Δ ▲ y) Δ`! -/
theorem no_K_in_SF : ¬ ∃ K_t : TreeTerm, ∀ y, StepsSF (K_t ▲ Δ ▲ y) Δ := by
  rintro ⟨K_t, h⟩
  exact stepsSF_preserves_isApp (h Δ) trivial

/-- Combined summary theorem of `Ski.TreeDynamics`:
1. Exact minimal divergence threshold of Tree Calculus is 11 nodes (`≤ 10` all WN, `≤ 9` all SN,
   `omega11_a` of size 11 is neither WN nor SN).
2. The 3-rule subcalculus phase diagram: `{leaf, fork}` is unconditionally SN, `{leaf, stem}`
   simulates `SKI` (cf. Jay Thm 51) yet cannot separate `SKS_t` from `SKK_t`, and `{stem, fork}`
   conserves `isApp` (no `I`, no `K`). -/
theorem treeDynamics_summary :
    -- 1. Exact minimal divergence threshold at 11 nodes
    ((∀ t, treeSize t ≤ 10 → TreeWN t) ∧
     (∀ t, treeSize t ≤ 9 → TreeSN t) ∧
     (treeSize omega11_a = 11 ∧ ¬ TreeWN omega11_a ∧ ¬ TreeSN omega11_a)) ∧
    -- 2. 3-rule subcalculus phase diagram ({leaf, fork}, {leaf, stem}, {stem, fork})
    ((∀ t, Acc (fun u t => StepLF t u) t) ∧
     ((∀ t u, WSteps t u → StepsLS (trSKI_tree t) (trSKI_tree u)) ∧
      ¬ ∃ D : TreeTerm, StepsLS (D ▲ SKS_t) trueT ∧ StepsLS (D ▲ SKK_t) falseT) ∧
     ((¬ ∃ I_t : TreeTerm, StepsSF (I_t ▲ Δ) Δ) ∧
      (¬ ∃ K_t : TreeTerm, ∀ y, StepsSF (K_t ▲ Δ ▲ y) Δ))) :=
  ⟨⟨fun _ h => tree_le_10_WN h, fun _ h => tree_le_9_SN h,
    ⟨omega11_a_size, omega11_a_not_WN, omega11_a_not_SN⟩⟩,
   ⟨stepLF_SN, ⟨fun _ _ h => trSKI_tree_stepsLS h, no_disc_SKS_SKK_in_LS⟩,
    ⟨no_I_in_SF, no_K_in_SF⟩⟩⟩

end Subcalculi

end TreeDynamics
