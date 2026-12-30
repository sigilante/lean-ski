import Ski.A6Wrap
open Term

/-!
# Non-Normalizing Word Problem in Pure `S`: Exact Size-`≤ 9` `=_β` Classification (151 Terms → 65 Classes) & Infinite `≠_β` Families

This module extends `Ski.WordProblem` (S4, normalizing terms only) and `Ski.ClassicOpen2` (#233,
exact 8-class partition of all 15 minimal 8-leaf `fold = 36` terms) into the non-normalizing
(`fold = 36`) word problem of closed pure `S`:

1. **Complete Exact `=_β`-Convertibility Classification of All 151 `fold = 36` Terms of Size `≤ 9`
   (`botLe9_exact_conv_partition`, `botLe9_reps_pairwise_not_conv`, `size9_four_internal_wstep_merges`)**:
   * Sound positional weak-reduction checker `wstepAt?` / `wstepsRun?` (`wstepAt?_sound`,
     `wstepsRun?_sound`, `conv_of_convOfJoinB`) certifies `Convertible` joins for all 15 size-8
     and all 136 size-9 `fold = 36` terms in `≤ 3` weak steps each (`botLe9JoinCertB_eq`).
   * At size 9, internal (non-head) weak contractions merge distinct head-reduction orbits into
     the same `=_β`-equivalence class (`size9_four_internal_wstep_merges` exhibits 4 explicit
     1-step internal `WStep` reductions on size-9 `fold = 36` terms), and 4 of the 61 size-9
     classes join size-8 classes in 1–2 weak steps.
   * Precomputing nested Berarducci-tree signatures (`treeToothFold? 25`) across just **8** paths
     (`wp9SepPaths`) separates all $\binom{65}{2} = 2{,}080$ pairs of the **65** canonical
     representatives (`botLe9SepCertB_eq`), establishing that all 151 closed pure-`S` `fold = 36`
     terms of size `≤ 9` partition into **exact 65 `=_β`-equivalence classes** (8 at size 8, plus
     57 genuinely new classes at size 9).

2. **Pairwise Non-Convertibility of All 7 Canonical Dynamical `fold = 36` Witnesses
   (`canonDyn7_pairwise_not_conv`)**:
   * Proves `¬ Convertible u v` across all $\binom{7}{2} = 21$ distinct pairs of
     `{w8, w12, t13, e11, w10, W8, XT}`.

3. **Infinite Parametric `≠_β` Family of Closed Pure-`S` `fold = 36` Terms (`infBot_pairwise_not_conv`)**:
   * `infBot k` (`infBot 0 = w8 ⬝ (S ⬝ S)`, `infBot (k + 1) = infBot k ⬝ S`) satisfies
     `PureS (infBot k)`, `fold (infBot k) = 36`, `toothFold? 1 d (infBot k) = some 0` for `d < k`,
     and `toothFold? 1 k (infBot k) = some 1`, yielding an unconditional infinite antichain
     `∀ m n, m ≠ n → ¬ Convertible (infBot m) (infBot n)`.
-/

namespace WordProblemBot
open HnfS HeadRec Conv Ncfp ClassicOpen A6Wall2Diag SDynamicsMin SDynamicsGrowth ClassicOpen2

/-! ## Section 1: Sound Positional Weak-Reduction Checker & Exact Size-`≤ 9` `=_β` Partition -/

/-- Apply a single weak `S`-contraction at binary tree position `pos` (`false` = left, `true` = right). -/
def wstepAt? : List Bool → Term → Option Term
  | [], ((S ⬝ a) ⬝ b) ⬝ c => some ((a ⬝ c) ⬝ (b ⬝ c))
  | false :: ps, l ⬝ r => (wstepAt? ps l).map (· ⬝ r)
  | true :: ps, l ⬝ r => (wstepAt? ps r).map (l ⬝ ·)
  | _, _ => none

theorem wstepAt?_sound : ∀ (pos : List Bool) {t u : Term}, wstepAt? pos t = some u → WStep t u
  | [], t, u, h => by
    cases t with
    | S | K | I => cases h
    | app l c =>
      cases l with
      | S | K | I => cases h
      | app ll b =>
        cases ll with
        | S | K | I => cases h
        | app lll a =>
          cases lll with
          | K | I | app _ _ => cases h
          | S =>
            simp only [wstepAt?, Option.some.injEq] at h
            rw [← h]
            exact .S a b c
  | false :: ps, t, u, h => by
    cases t with
    | S | K | I => cases h
    | app l r =>
      simp only [wstepAt?, Option.map_eq_some_iff] at h
      obtain ⟨l', hl', hu⟩ := h
      rw [← hu]
      exact .left r (wstepAt?_sound ps hl')
  | true :: ps, t, u, h => by
    cases t with
    | S | K | I => cases h
    | app l r =>
      simp only [wstepAt?, Option.map_eq_some_iff] at h
      obtain ⟨r', hr', hu⟩ := h
      rw [← hu]
      exact .right l (wstepAt?_sound ps hr')

/-- Execute a sequence of positional weak `S`-contractions. -/
def wstepsRun? : List (List Bool) → Term → Option Term
  | [], t => some t
  | pos :: rest, t => (wstepAt? pos t).bind (wstepsRun? rest)

theorem wstepsRun?_sound : ∀ (seq : List (List Bool)) {t u : Term},
    wstepsRun? seq t = some u → WSteps t u
  | [], t, u, h => by
    simp only [wstepsRun?, Option.some.injEq] at h
    rw [h]; exact .refl _
  | pos :: rest, t, u, h => by
    simp only [wstepsRun?, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, hr⟩ := h
    exact .step (wstepAt?_sound pos hm) (wstepsRun?_sound rest hr)

/-- Computable joinability check certifying `Convertible t u`. -/
def convOfJoinB (seq₁ seq₂ : List (List Bool)) (t u : Term) : Bool :=
  match wstepsRun? seq₁ t, wstepsRun? seq₂ u with
  | some w₁, some w₂ => decide (w₁ = w₂)
  | _, _ => false

theorem conv_of_convOfJoinB {seq₁ seq₂ : List (List Bool)} {t u : Term}
    (h : convOfJoinB seq₁ seq₂ t u = true) : Convertible t u := by
  simp only [convOfJoinB] at h
  cases h1 : wstepsRun? seq₁ t with
  | none => rw [h1] at h; cases h
  | some w₁ =>
    cases h2 : wstepsRun? seq₂ u with
    | none => rw [h1, h2] at h; cases h
    | some w₂ =>
      rw [h1, h2] at h
      simp only [decide_eq_true_eq] at h
      rw [← h] at h2
      exact conv_iff_join.mpr ⟨w₁, wstepsRun?_sound seq₁ h1, wstepsRun?_sound seq₂ h2⟩

/-- All 15 size-8 `fold = 36` closed pure-`S` terms in `termsOfSize 8` order. -/
def bot8List : List Term := (termsOfSize 8).filter fun t => fold t == 36

/-- All 136 size-9 `fold = 36` closed pure-`S` terms in `termsOfSize 9` order. -/
def bot9List : List Term := (termsOfSize 9).filter fun t => fold t == 36

/-- Indices of the 8 minimal size-8 representatives in `bot8List`. -/
def bot8RepIdx : List Nat := [0, 1, 2, 4, 5, 7, 9, 12]

/-- Indices of the 57 genuinely new size-9 representatives in `bot9List` (excluding the 4 classes
that join size-8 classes). -/
def bot9NewRepIdx : List Nat :=
  [0, 1, 2, 4, 5, 6, 7, 8, 11, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 26, 30, 33, 34, 35, 37,
   38, 40, 41, 42, 43, 49, 50, 51, 52, 53, 64, 65, 66, 67, 69, 70, 71, 72, 75, 93, 94, 99, 100,
   105, 106, 107, 108, 109, 123, 124, 126, 133]

/-- The 65 canonical `=_β`-class representatives for all 151 `fold = 36` terms of size `≤ 9`
(first 8 of size 8, followed by 57 genuinely new representatives of size 9). -/
def botLe9Reps : List Term :=
  bot8RepIdx.map (fun i => bot8List.getD i S) ++
  bot9NewRepIdx.map (fun i => bot9List.getD i S)

/-- Explicit join witnesses `(classIdx, seq_term, seq_rep)` for all 15 terms of `bot8List`. -/
def bot8Joins : List (Nat × List (List Bool) × List (List Bool)) := [
  (0, [], []),
  (1, [], []),
  (2, [], []),
  (0, [[]], []),
  (3, [], []),
  (4, [], []),
  (3, [[false, false]], []),
  (5, [], []),
  (2, [[false]], []),
  (6, [], []),
  (4, [[false]], []),
  (3, [[false], [false, false]], []),
  (7, [], []),
  (6, [[false, false]], []),
  (7, [[false, false, false]], [])
]

/-- Explicit join witnesses `(classIdx, seq_term, seq_rep)` for all 136 terms of `bot9List`. -/
def bot9Joins : List (Nat × List (List Bool) × List (List Bool)) := [
  (8, [], []),
  (9, [], []),
  (10, [], []),
  (9, [[true]], []),
  (11, [], []),
  (12, [], []),
  (13, [], []),
  (14, [], []),
  (15, [], []),
  (14, [[], [false, false]], [[]]),
  (11, [[false]], []),
  (16, [], []),
  (16, [[false, false]], []),
  (17, [], []),
  (18, [], []),
  (19, [], []),
  (20, [], []),
  (21, [], []),
  (20, [[false, false]], []),
  (22, [], []),
  (23, [], []),
  (24, [], []),
  (23, [[], [false, false]], [[]]),
  (25, [], []),
  (26, [], []),
  (18, [[false]], []),
  (27, [], []),
  (21, [[false]], []),
  (20, [[false], [false, false]], []),
  (26, [[false, false]], []),
  (28, [], []),
  (27, [[false, false]], []),
  (28, [[false, false, false]], []),
  (29, [], []),
  (30, [], []),
  (31, [], []),
  (30, [[false, true, true]], []),
  (32, [], []),
  (33, [], []),
  (33, [[false, true]], []),
  (34, [], []),
  (35, [], []),
  (36, [], []),
  (37, [], []),
  (36, [[false, true]], []),
  (34, [[false, false]], []),
  (10, [[]], []),
  (9, [[], [true]], []),
  (4, [], [[false]]),
  (38, [], []),
  (39, [], []),
  (40, [], []),
  (41, [], []),
  (42, [], []),
  (4, [[false, false]], [[false]]),
  (38, [[false, false]], []),
  (13, [[]], []),
  (14, [[]], []),
  (15, [[]], []),
  (14, [[], [], [false, false]], [[]]),
  (11, [[], [false]], []),
  (16, [[]], []),
  (16, [[], [false, false]], []),
  (3, [], [[false, false]]),
  (43, [], []),
  (44, [], []),
  (45, [], []),
  (46, [], []),
  (46, [[false, false, false]], []),
  (47, [], []),
  (48, [], []),
  (49, [], []),
  (50, [], []),
  (49, [[false], [false, false, false]], [[false]]),
  (44, [[false, false]], []),
  (51, [], []),
  (46, [[false, false], [false, false, false]], []),
  (51, [[false, false, false]], []),
  (22, [[]], []),
  (23, [[]], []),
  (24, [[]], []),
  (23, [[], [], [false, false]], [[]]),
  (25, [[]], []),
  (26, [[]], []),
  (18, [[], [false]], []),
  (27, [[]], []),
  (21, [[], [false]], []),
  (20, [[], [false], [false, false]], []),
  (26, [[], [false, false]], []),
  (28, [[]], []),
  (27, [[], [false, false]], []),
  (28, [[], [false, false, false]], []),
  (33, [[false], [false, true]], []),
  (52, [], []),
  (53, [], []),
  (7, [], [[false, false, false], [false, false]]),
  (37, [[false]], []),
  (36, [[false], [false, true]], []),
  (6, [], [[false, false]]),
  (54, [], []),
  (55, [], []),
  (6, [[false, false, false]], [[false, false]]),
  (40, [[false]], []),
  (42, [[false]], []),
  (38, [[false], [false, false]], []),
  (56, [], []),
  (57, [], []),
  (58, [], []),
  (59, [], []),
  (60, [], []),
  (57, [[false, false, false]], []),
  (58, [[false, false, false]], []),
  (57, [[false, false, false, false], [false, false, false]], []),
  (47, [[false]], []),
  (48, [[false]], []),
  (49, [[false]], []),
  (50, [[false]], []),
  (49, [[false], [false], [false, false, false]], [[false]]),
  (44, [[false], [false, false]], []),
  (51, [[false]], []),
  (46, [[false], [false, false], [false, false, false]], []),
  (51, [[false], [false, false, false]], []),
  (7, [], [[false, false, false]]),
  (61, [], []),
  (62, [], []),
  (55, [[false, false]], []),
  (63, [], []),
  (59, [[false, false]], []),
  (60, [[false, false]], []),
  (57, [[false, false], [false, false, false]], []),
  (58, [[false, false], [false, false, false]], []),
  (57, [[false, false], [false, false, false, false], [false, false, false]], []),
  (62, [[false, false, false]], []),
  (64, [], []),
  (63, [[false, false, false]], []),
  (64, [[false, false, false, false]], [])
]

/-- Check every `(term, (ci, s1, s2))` entry in a zipped list joins `reps.getD ci S` with `ci < 65`. -/
def checkJoinsB (reps : List Term) (ts : List Term)
    (js : List (Nat × List (List Bool) × List (List Bool))) : Bool :=
  (ts.length == js.length) &&
  (ts.zip js).all fun (t, (ci, s1, s2)) =>
    (ci < reps.length) && convOfJoinB s1 s2 t (reps.getD ci S)

/-- Kernel-checked certificate that ALL 15 size-8 and ALL 136 size-9 `fold = 36` closed pure-`S`
terms join one of the 65 representatives in `botLe9Reps`. -/
def botLe9JoinCertB : Bool :=
  (botLe9Reps.length == 65) &&
  (bot8List.length == 15) &&
  (bot9List.length == 136) &&
  checkJoinsB botLe9Reps bot8List bot8Joins &&
  checkJoinsB botLe9Reps bot9List bot9Joins

theorem botLe9JoinCertB_eq : botLe9JoinCertB = true := by decide +kernel

/-- The 8 nested Berarducci-tree paths separating all 65 `=_β`-equivalence classes of size `≤ 9`
at fuel `25`. -/
def wp9SepPaths : List (List Nat) :=
  [[1], [0], [7], [2], [2, 1], [3, 0], [3], [4]]

/-- Check whether two precomputed `Option Nat` signature lists disagree at some position where
both are `some _`. -/
def sigsDisjointB : List (Option Nat) → List (Option Nat) → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, b :: bs =>
    (match a, b with
     | some x, some y => x != y
     | _, _ => false) || sigsDisjointB as bs

theorem not_conv_of_sigsDisjointB {fuel : Nat} {u v : Term} (hu : PureS u) (hv : PureS v) :
    ∀ (paths : List (List Nat)),
      sigsDisjointB (paths.map fun p => treeToothFold? fuel p u)
        (paths.map fun p => treeToothFold? fuel p v) = true →
      ¬ Convertible u v
  | [], h => by cases h
  | p :: ps, h => by
    simp only [List.map_cons, sigsDisjointB, Bool.or_eq_true] at h
    rcases h with hhead | htail
    · cases h1 : treeToothFold? fuel p u with
      | none => rw [h1] at hhead; cases hhead
      | some k1 =>
        cases h2 : treeToothFold? fuel p v with
        | none => rw [h1, h2] at hhead; cases hhead
        | some k2 =>
          rw [h1, h2] at hhead
          simp only [bne_iff_ne, ne_eq] at hhead
          exact not_conv_of_treeToothFold?_ne hu hv h1 h2 hhead
    · exact not_conv_of_sigsDisjointB hu hv ps htail

/-- Precompute all 65 signatures over `wp9SepPaths` at fuel `25` once, and check pairwise
disjointness across all $\binom{65}{2} = 2{,}080$ distinct pairs. -/
def botLe9SepCertB : Bool :=
  let sigs := botLe9Reps.map fun t => wp9SepPaths.map fun p => treeToothFold? 25 p t
  (List.range 65).all fun i =>
    (List.range 65).all fun j =>
      (i == j) || sigsDisjointB (sigs.getD i []) (sigs.getD j [])

theorem botLe9SepCertB_eq : botLe9SepCertB = true := by decide +kernel

/-- Computable `PureS` predicate. -/
def isPureSB : Term → Bool
  | S => true
  | a ⬝ b => isPureSB a && isPureSB b
  | _ => false

theorem pureS_of_isPureSB : ∀ {t : Term}, isPureSB t = true → PureS t
  | S, _ => .S
  | K, h => by cases h
  | I, h => by cases h
  | a ⬝ b, h => by
    simp only [isPureSB, Bool.and_eq_true] at h
    exact .app (pureS_of_isPureSB h.1) (pureS_of_isPureSB h.2)

theorem botLe9Reps_isPureSB : botLe9Reps.all isPureSB = true := by decide +kernel

theorem botLe9Reps_pure : ∀ i, i < 65 → PureS (botLe9Reps.getD i S) := by
  intro i _
  have hall := botLe9Reps_isPureSB
  simp only [List.all_eq_true] at hall
  rcases Decidable.em (i < botLe9Reps.length) with hlt | hge
  · have hmem : botLe9Reps.getD i S ∈ botLe9Reps := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    exact pureS_of_isPureSB (hall _ hmem)
  · have hge' : botLe9Reps.length ≤ i := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge']
    exact .S

/-- **Complete Pairwise Non-Convertibility of All 65 Size-`≤ 9` `fold = 36` Classes (2,080/2,080 Pairs)**:
for all `i ≠ j < 65`, `¬ Convertible (botLe9Reps.getD i S) (botLe9Reps.getD j S)`. -/
theorem botLe9_reps_pairwise_not_conv {i j : Nat} (hi : i < 65) (hj : j < 65) (hne : i ≠ j) :
    ¬ Convertible (botLe9Reps.getD i S) (botLe9Reps.getD j S) := by
  have hcert := botLe9SepCertB_eq
  simp only [botLe9SepCertB, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at hcert
  have hdisj := (hcert i hi j hj).resolve_left hne
  have hlen : botLe9Reps.length = 65 := by
    have hc := botLe9JoinCertB_eq
    simp only [botLe9JoinCertB, Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.1.1.1.1
  have hmap : ∀ k (hk : k < 65),
      (botLe9Reps.map fun t => wp9SepPaths.map fun p => treeToothFold? 25 p t).getD k [] =
      wp9SepPaths.map fun p => treeToothFold? 25 p (botLe9Reps.getD k S) := by
    intro k hk
    have hk' : k < botLe9Reps.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk',
      Option.map_some, Option.getD_some]
  rw [hmap i hi, hmap j hj] at hdisj
  exact not_conv_of_sigsDisjointB (botLe9Reps_pure i hi) (botLe9Reps_pure j hj) wp9SepPaths hdisj

/-- Helper: extract a `Convertible` join from `checkJoinsB = true` for any `t ∈ ts`. -/
theorem conv_of_checkJoinsB {reps ts : List Term}
    {js : List (Nat × List (List Bool) × List (List Bool))}
    (hcheck : checkJoinsB reps ts js = true) {t : Term} (ht : t ∈ ts) :
    ∃ i, i < reps.length ∧ Convertible t (reps.getD i S) := by
  simp only [checkJoinsB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcheck
  obtain ⟨hlen, hall⟩ := hcheck
  obtain ⟨k, hk, htk⟩ := List.getElem_of_mem ht
  have hk' : k < (ts.zip js).length := by rw [List.length_zip, hlen, Nat.min_self]; omega
  have hmem : (ts.zip js)[k]'hk' ∈ ts.zip js := List.getElem_mem hk'
  have hpair := hall _ hmem
  have hjk : k < js.length := by omega
  have hzip_eq : (ts.zip js)[k]'hk' = (ts[k]'hk, js[k]'hjk) := List.getElem_zip
  rw [hzip_eq, htk] at hpair
  simp only [decide_eq_true_eq] at hpair
  exact ⟨(js[k]'hjk).1, hpair.1, conv_of_convOfJoinB hpair.2⟩

/-- **Exact `=_β`-Convertibility Classification of All 151 `fold = 36` Terms of Size `≤ 9`**:
every closed pure-`S` `fold = 36` term of size `≤ 9` is `=_β`-convertible to a **unique**
representative `botLe9Reps.getD i S` (`i < 65`). Thus the 151 `fold = 36` terms of size `≤ 9`
(15 of size 8 + 136 of size 9) partition into **exact 65 `=_β`-equivalence classes** (8 at size 8,
plus 57 genuinely new classes at size 9). -/
theorem botLe9_exact_conv_partition {t : Term} (ht : PureS t) (hsz : sz t ≤ 9) (h36 : fold t = 36) :
    ∃ i, i < 65 ∧ Convertible t (botLe9Reps.getD i S) ∧
      ∀ j, j < 65 → Convertible t (botLe9Reps.getD j S) → j = i := by
  have hcert := botLe9JoinCertB_eq
  simp only [botLe9JoinCertB, Bool.and_eq_true, beq_iff_eq] at hcert
  have hlen65 : botLe9Reps.length = 65 := hcert.1.1.1.1
  have hge8 : 8 ≤ sz t := by
    rcases Decidable.em (8 ≤ sz t) with h | hlt
    · exact h
    · have hls : ∀ x, FireTwoStateComplete.leaves x = sz x := by
        intro x; induction x with
        | S | K | I => rfl
        | app a b iha ihb => simp [FireTwoStateComplete.leaves, sz, iha, ihb]
      exact absurd h36 (SDynamicsMin.no_bot_le_seven t ht (by rw [hls t]; omega))
  have hex : ∃ i, i < 65 ∧ Convertible t (botLe9Reps.getD i S) := by
    have h89 : sz t = 8 ∨ sz t = 9 := by omega
    rcases h89 with h8 | h9
    · have hmem : t ∈ bot8List := by
        simp only [bot8List, List.mem_filter, beq_iff_eq]
        exact ⟨mem_termsOfSize 8 t ht h8, h36⟩
      obtain ⟨i, hi, hci⟩ := conv_of_checkJoinsB hcert.1.2 hmem
      exact ⟨i, hlen65 ▸ hi, hci⟩
    · have hmem : t ∈ bot9List := by
        simp only [bot9List, List.mem_filter, beq_iff_eq]
        exact ⟨mem_termsOfSize 9 t ht h9, h36⟩
      obtain ⟨i, hi, hci⟩ := conv_of_checkJoinsB hcert.2 hmem
      exact ⟨i, hlen65 ▸ hi, hci⟩
  obtain ⟨i, hi, hci⟩ := hex
  refine ⟨i, hi, hci, fun j hj hcj => ?_⟩
  rcases Decidable.em (j = i) with rfl | hne
  · rfl
  · exact absurd (hcj.symm.trans hci) (botLe9_reps_pairwise_not_conv hj hi hne)

/-- **Four Internal `WStep` Reductions at Size 9**: explicit exhibition of four 1-step internal
(non-head) `WStep` reductions between size-9 `fold = 36` terms (used in `bot9Joins` to merge
their `=_β`-equivalence classes). -/
theorem size9_four_internal_wstep_merges :
    WStep (S ⬝ (S ⬝ S ⬝ S) ⬝ S ⬝ (S ⬝ S ⬝ S ⬝ S))
          (S ⬝ (S ⬝ S ⬝ S) ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))) ∧
    WStep (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S)) ⬝ S)
          (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝ S) ∧
    WStep (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S ⬝ S) ⬝ S)
          (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S)) ⬝ S) ∧
    WStep (S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ S ⬝ S ⬝ S) ⬝ S)
          (S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ S) :=
  ⟨.right _ (.S S S S),
   .left _ (.right _ (.right _ (.S S S S))),
   .left _ (.right _ (.S (S ⬝ S) S S)),
   .left _ (.right _ (.S S S S))⟩

/-! ## Section 2: Pairwise Non-Convertibility of All 7 Canonical Dynamical Witnesses (21/21 Pairs) -/

/-- The 7 canonical `fold = 36` dynamical witnesses across the `lean-ski` corpus:
`w8` (8-leaf minimal non-periodic), `w12` (12-leaf mod-3 avoider), `t13` (13-leaf XNOR counter),
`e11` (11-leaf exponential-gap), `w10` (10-leaf Aperiodic3), `W8` (8-leaf periodic), `XT` (8-leaf). -/
def canonDyn7 : List Term :=
  [SDynamicsMin.w8, SDynamics.w12, FireSubgrammar.t13, SDynamicsGrowth.e11,
   FireNonCollapsing.w10, ClassicOpen.W8, ClassicOpen.XT]

/-- Paths separating all $\binom{7}{2} = 21$ pairs of `canonDyn7` at fuel `25`. -/
def canonDyn7Paths : List (List Nat) :=
  [[0], [1], [2], [3], [4], [0, 0], [1, 0]]

def canonDyn7SepCertB : Bool :=
  let sigs := canonDyn7.map fun t => canonDyn7Paths.map fun p => treeToothFold? 25 p t
  (List.range 7).all fun i =>
    (List.range 7).all fun j =>
      (i == j) || sigsDisjointB (sigs.getD i []) (sigs.getD j [])

theorem canonDyn7SepCertB_eq : canonDyn7SepCertB = true := by decide +kernel

theorem canonDyn7_pure : ∀ i, i < 7 → PureS (canonDyn7.getD i S) := by
  intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SDynamicsMin.w8_pure
  · exact SDynamics.w12_pure
  · exact FireSubgrammar.t13_pure
  · exact SDynamicsGrowth.e11_pure
  · exact FireNonCollapsing.w10_pure
  · exact ClassicOpen.W8_pure
  · exact ClassicOpen.XT_pure

/-- **Pairwise Non-Convertibility of All 7 Canonical Dynamical Witnesses (21/21 Pairs)**:
for all `i ≠ j < 7`, `¬ Convertible (canonDyn7.getD i S) (canonDyn7.getD j S)`. -/
theorem canonDyn7_pairwise_not_conv {i j : Nat} (hi : i < 7) (hj : j < 7) (hne : i ≠ j) :
    ¬ Convertible (canonDyn7.getD i S) (canonDyn7.getD j S) := by
  have hcert := canonDyn7SepCertB_eq
  simp only [canonDyn7SepCertB, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at hcert
  have hdisj := (hcert i hi j hj).resolve_left hne
  have hmap : ∀ k (hk : k < 7),
      (canonDyn7.map fun t => canonDyn7Paths.map fun p => treeToothFold? 25 p t).getD k [] =
      canonDyn7Paths.map fun p => treeToothFold? 25 p (canonDyn7.getD k S) := by
    intro k hk
    have hk' : k < canonDyn7.length := by simp [canonDyn7]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk',
      Option.map_some, Option.getD_some]
  rw [hmap i hi, hmap j hj] at hdisj
  exact not_conv_of_sigsDisjointB (canonDyn7_pure i hi) (canonDyn7_pure j hj) canonDyn7Paths hdisj

/-! ## Section 3: Infinite Parametric `≠_β` Family of Closed Pure-`S` `fold = 36` Terms -/

/-- Infinite parametric family of closed pure-`S` hnf-less (`fold = 36`) terms:
`infBot 0 = w8 ⬝ (S ⬝ S)` and `infBot (k + 1) = infBot k ⬝ S`.
Its first `k` spine teeth are `S` (fold `0`) and its `k`-th spine tooth is `S ⬝ S` (fold `1`). -/
def infBot : Nat → Term
  | 0 => SDynamicsMin.w8 ⬝ (S ⬝ S)
  | k + 1 => infBot k ⬝ S

theorem infBot_pure : ∀ k, PureS (infBot k)
  | 0 => .app SDynamicsMin.w8_pure (.app .S .S)
  | k + 1 => .app (infBot_pure k) .S

theorem infBot_fold : ∀ k, fold (infBot k) = 36
  | 0 => by decide +kernel
  | k + 1 => by
    show β (fold (infBot k)) 0 = 36
    rw [infBot_fold k]; rfl

theorem infBot_toothFold?_lt : ∀ (k d : Nat), d < k → toothFold? 1 d (infBot k) = some 0
  | 0, _, h => by omega
  | k + 1, 0, _ => by
    unfold infBot toothFold? firstStable?
    dsimp only
    rw [infBot_fold k]
    rfl
  | k + 1, d + 1, h => by
    unfold infBot toothFold? firstStable?
    dsimp only
    rw [infBot_fold k]
    change toothFold? 1 d (infBot k) = some 0
    exact infBot_toothFold?_lt k d (by omega)

theorem infBot_toothFold?_eq : ∀ (k : Nat), toothFold? 1 k (infBot k) = some 1
  | 0 => by
    unfold infBot toothFold? firstStable?
    dsimp only
    have hw8 : fold SDynamicsMin.w8 = 36 := by decide +kernel
    rw [hw8]
    rfl
  | k + 1 => by
    unfold infBot toothFold? firstStable?
    dsimp only
    rw [infBot_fold k]
    change toothFold? 1 k (infBot k) = some 1
    exact infBot_toothFold?_eq k

/-- **Infinite Pairwise Non-Convertible Family of Closed Pure-`S` `fold = 36` Terms**:
for all `m ≠ n`, `¬ Convertible (infBot m) (infBot n)`. -/
theorem infBot_pairwise_not_conv {m n : Nat} (hne : m ≠ n) :
    ¬ Convertible (infBot m) (infBot n) := by
  rcases Decidable.em (m < n) with hlt | hge
  · exact not_conv_of_toothFold?_ne (infBot_pure m) (infBot_pure n)
      (infBot_toothFold?_eq m) (infBot_toothFold?_lt n m hlt) (by decide)
  · have hgt : n < m := by omega
    exact not_conv_of_toothFold?_ne (infBot_pure m) (infBot_pure n)
      (infBot_toothFold?_lt m n hgt) (infBot_toothFold?_eq n) (by decide)

end WordProblemBot
