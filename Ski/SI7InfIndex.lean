import Ski.SI5HnfIndex

/-!
# SI7 — Universal Pure-`S` Compiler `treeSI`, `SI6` Self-Interaction Collapse, `{S, I}` HNF Conjunction, & `≥ 136` HNF Lower Bound

Extending `Ski.SI4HnfIndex` (#238, `≥ 43`), `Ski.SI5HnfIndex` (#243, `≥ 100` / `≥ 43` pure-`S`),
and `Ski.HnfIndexS` (#240, exact `index(S) = 35`), this module establishes the structural anatomy
of closed `{S, I}` (`PureSI`) HNF congruence and sharpens the kernel-certified lower bounds:

## Part 1 — Universal Pure-`S` Binary-Tree Compiler (`treeSI`) & `SI6` Self-Interaction Collapse
- `substS t x`: replaces every `S` leaf in a pure-`S` term `t` with `x` (`substS t S = t`).
- `treeSI t`: compiles every closed pure-`S` term `t` into a closed `{S, I}` term (`treeSI S = I`,
  `treeSI (a ⬝ b) = S ⬝ treeSI a ⬝ treeSI b`) satisfying:
  - **`treeSI_spec`**: `∀ t x, PureS t → WSteps (treeSI t ⬝ x) (substS t x)`,
  - **`treeSI_generates_all_pureS`**: `∀ t, PureS t → PureSI (treeSI t) ∧ WSteps (treeSI t ⬝ S) t`
    (every closed pure-`S` term is generated in 1 argument from a closed `{S, I}` term!).
- **`SI6` Self-Interaction Collapse**: for every compound pure-`S` term `a ⬝ b`, `SI6 2 (treeSI (a ⬝ b))`,
  so **`treeSI_app_treeSI_div`** (`¬ HasWhnf (treeSI (a ⬝ b) ⬝ treeSI (c ⬝ d))`),
  **`treeSI_self_app_div`**, and **`treeSI_app_M_div`** (`¬ HasWhnf (treeSI (a ⬝ b) ⬝ M)`).
  This structurally obstructs mutual application of unary `{S, I}` tree-builders from separating
  infinite families by `HasWhnf`.

## Part 2 — `{S, I}` HNF Conjunction Law & `treeSI` Injective HNF Multiplier
- **`si_conj_iff_of_I`**: if `WSteps (A ⬝ z) I`, then `HasWhnf (S ⬝ A ⬝ B ⬝ z) ↔ HasWhnf (B ⬝ z)`.
- **`si_conj_div_left`**: if `¬ HasWhnf (A ⬝ z)`, then `¬ HasWhnf (S ⬝ A ⬝ B ⬝ z)`.
- **`treeSI_preserves_right_sep`**: if two pure-`S` terms `u, v` are separated by any right-spine
  `{S, I}` context `rightCtxAcc .hole args`, then `treeSI u` and `treeSI v` are separated by
  `rightCtxAcc (.appL .hole S) args`.
- **`treeSI_disjoint_of_whnf_M`**: any pure-`S` term `u` with `HasWhnf (u ⬝ M)` is HNF-separated
  from every compound `treeSI (a ⬝ b)` by `X ⬝ M`.
- **`treeSI_doubles_pureS_clique`**: any list `L` of compound pure-`S` terms pairwise separated by
  right-spine `{S, I}` contexts with `∀ u ∈ L, HasWhnf (u ⬝ M)` lifts constructively to
  `2 * L.length` distinct `{S, I}` HNF states in any `HnfAlg N` (`2 * L.length ≤ N`).

## Part 3 — Kernel-Certified `≥ 136` `{S, I}` & `≥ 44` Pure-`S`-under-`{S, I}` Bounds
- **`si_hnf_index_ge_136`** & **`no_135_state_hnf_algebra_SI`**: every applicative
  algebra deciding `HasWhnf` on closed `{S, I}` has at least **`136`** states (nearly 4× pure
  `S`'s exact index `35`).
- **`pureS_under_SI_hnf_index_ge_44`**: pure-`S` terms alone occupy at least
  **`44`** distinct states in every `{S, I}` HNF algebra.
-/

namespace SI7InfIndex
open Term HnfS WeakBases CubeInterior SI3Decidability SI4HnfIndex SI5HnfIndex

/-! ## Part 1: Universal Pure-`S` Binary-Tree Compiler (`treeSI`) & `SI6` Collapse -/

section Part1TreeSI

/-- Replace every `S` leaf in a term with `x`. -/
def substS : Term → Term → Term
  | S, x => x
  | a ⬝ b, x => substS a x ⬝ substS b x
  | t, _ => t

theorem substS_S {t : Term} (ht : PureS t) : substS t S = t := by
  induction ht with
  | S => rfl
  | app _ _ iha ihb =>
    simp only [substS, iha, ihb]

/-- Compile a binary tree (`PureS t`) into a closed `{S, I}` unary term:
`treeSI S = I`, `treeSI (a ⬝ b) = S ⬝ treeSI a ⬝ treeSI b`. -/
def treeSI : Term → Term
  | S => I
  | a ⬝ b => S ⬝ treeSI a ⬝ treeSI b
  | t => t

theorem treeSI_pureSI {t : Term} (ht : PureS t) : PureSI (treeSI t) := by
  induction ht with
  | S => trivial
  | app _ _ iha ihb =>
    exact ⟨⟨trivial, iha⟩, ihb⟩

/-- Universal tree-application law: `treeSI t ⬝ x →* substS t x` under weak reduction `WSteps`. -/
theorem treeSI_spec {t : Term} (ht : PureS t) (x : Term) :
    WSteps (treeSI t ⬝ x) (substS t x) := by
  induction ht with
  | S =>
    exact WSteps.single (WStep.I x)
  | @app a b _ _ iha ihb =>
    have h1 : WSteps (S ⬝ treeSI a ⬝ treeSI b ⬝ x) ((treeSI a ⬝ x) ⬝ (treeSI b ⬝ x)) :=
      WSteps.single (WStep.S (treeSI a) (treeSI b) x)
    have h2 : WSteps ((treeSI a ⬝ x) ⬝ (treeSI b ⬝ x)) (substS a x ⬝ (treeSI b ⬝ x)) :=
      wsteps_appL iha (treeSI b ⬝ x)
    have h3 : WSteps (substS a x ⬝ (treeSI b ⬝ x)) (substS a x ⬝ substS b x) :=
      wsteps_appR (substS a x) ihb
    exact WSteps.trans h1 (WSteps.trans h2 h3)

/-- Every closed pure-`S` term `t` is generated in 1 argument by a closed `{S, I}` term `treeSI t`. -/
theorem treeSI_generates_all_pureS {t : Term} (ht : PureS t) :
    PureSI (treeSI t) ∧ WSteps (treeSI t ⬝ S) t := by
  refine ⟨treeSI_pureSI ht, ?_⟩
  have h := treeSI_spec ht S
  rw [substS_S ht] at h
  exact h

/-- Every `treeSI t` (`PureS t`) lies in `SI6 0` (`t = S`) or `SI6 2` (`t = a ⬝ b`). -/
theorem treeSI_si6 {t : Term} (ht : PureS t) : SI6 0 (treeSI t) ∨ SI6 2 (treeSI t) := by
  induction ht with
  | S => exact .inl .i_leaf
  | app _ _ iha ihb =>
    rcases iha with ha0 | ha2
    · rcases ihb with hb0 | hb2
      · exact .inr (.s1_S (by omega) ha0 hb0)
      · exact .inr (.s1_S (by omega) ha0 hb2)
    · rcases ihb with hb0 | hb2
      · exact .inr (.s1_S (by omega) ha2 hb0)
      · exact .inr (.s1_S (by omega) ha2 hb2)

/-- Every compound pure-`S` term compiles into `SI6 2`. -/
theorem treeSI_compound_si6_2 {a b : Term} (ha : PureS a) (hb : PureS b) :
    SI6 2 (treeSI (a ⬝ b)) := by
  rcases treeSI_si6 ha with ha0 | ha2 <;> rcases treeSI_si6 hb with hb0 | hb2
  · exact .s1_S (by omega) ha0 hb0
  · exact .s1_S (by omega) ha0 hb2
  · exact .s1_S (by omega) ha2 hb0
  · exact .s1_S (by omega) ha2 hb2

/-- **`SI6` Self-Interaction Collapse**: applying any two compound `{S, I}` tree-builders to each
other ALWAYS diverges (`¬ HasWhnf`). -/
theorem treeSI_app_treeSI_div {a b c d : Term}
    (ha : PureS a) (hb : PureS b) (hc : PureS c) (hd : PureS d) :
    ¬ HasWhnf (treeSI (a ⬝ b) ⬝ treeSI (c ⬝ d)) :=
  si6_div_no_whnf (.div_s1_s1 (treeSI_compound_si6_2 ha hb) (treeSI_compound_si6_2 hc hd))

theorem treeSI_self_app_div {a b : Term} (ha : PureS a) (hb : PureS b) :
    ¬ HasWhnf (treeSI (a ⬝ b) ⬝ treeSI (a ⬝ b)) :=
  treeSI_app_treeSI_div ha hb ha hb

/-- Every compound `{S, I}` tree-builder diverges on the Mockingbird `M = S ⬝ I ⬝ I`. -/
theorem treeSI_app_M_div {a b : Term} (ha : PureS a) (hb : PureS b) :
    ¬ HasWhnf (treeSI (a ⬝ b) ⬝ (S ⬝ I ⬝ I)) := by
  have hM : SI6 2 (S ⬝ I ⬝ I) := .s1_S (by omega) .i_leaf .i_leaf
  exact si6_div_no_whnf (.div_s1_s1 (treeSI_compound_si6_2 ha hb) hM)

end Part1TreeSI

/-! ## Part 2: `{S, I}` HNF Conjunction Law & `treeSI` Injective HNF Multiplier -/

section Part2ConjAndMultiplier

/-- **`{S, I}` HNF Conjunction Law (Pass)**: when `A ⬝ z →* I`, `S ⬝ A ⬝ B ⬝ z` has a WHNF iff
`B ⬝ z` has a WHNF. -/
theorem si_conj_iff_of_I {A B z : Term} (hA : WSteps (A ⬝ z) I) :
    HasWhnf (S ⬝ A ⬝ B ⬝ z) ↔ HasWhnf (B ⬝ z) := by
  have h1 : WSteps (S ⬝ A ⬝ B ⬝ z) ((A ⬝ z) ⬝ (B ⬝ z)) := WSteps.single (WStep.S A B z)
  have h2 : WSteps ((A ⬝ z) ⬝ (B ⬝ z)) (I ⬝ (B ⬝ z)) := wsteps_appL hA (B ⬝ z)
  have h3 : WSteps (I ⬝ (B ⬝ z)) (B ⬝ z) := WSteps.single (WStep.I (B ⬝ z))
  exact wsteps_hasWhnf_iff (WSteps.trans h1 (WSteps.trans h2 h3))

/-- Helper: if `f ⬝ a` has a WHNF, then `f` has a WHNF. -/
theorem hasWhnf_appL {f a : Term} (h : HasWhnf (f ⬝ a)) : HasWhnf f := by
  rcases h with ⟨w, hst, hw⟩
  generalize hfa : (f ⬝ a) = t at hst
  induction hst generalizing f with
  | refl =>
    subst hfa
    cases hw with
    | S1 => exact ⟨S, Steps.refl S, .S⟩
    | S2 x => exact ⟨S ⬝ x, Steps.refl (S ⬝ x), .S1 x⟩
    | K1 => exact ⟨K, Steps.refl K, .K⟩
  | step hs hrest ih =>
    subst hfa
    cases hs with
    | I => exact ⟨I, Steps.refl I, .I⟩
    | K => exact ⟨K ⬝ _, Steps.refl _, .K1 _⟩
    | S => exact ⟨S ⬝ _ ⬝ _, Steps.refl _, .S2 _ _⟩
    | left _ s' =>
      rcases ih hw rfl with ⟨wf, hsf, hwf⟩
      exact ⟨wf, Steps.step s' hsf, hwf⟩

/-- **`{S, I}` HNF Conjunction Law (Fail)**: when `A ⬝ z` diverges, `S ⬝ A ⬝ B ⬝ z` diverges. -/
theorem si_conj_div_left {A B z : Term} (hA : ¬ HasWhnf (A ⬝ z)) :
    ¬ HasWhnf (S ⬝ A ⬝ B ⬝ z) := by
  intro h
  have h' : HasWhnf ((A ⬝ z) ⬝ (B ⬝ z)) :=
    (wsteps_hasWhnf_iff (WSteps.single (WStep.S A B z))).mp h
  exact hA (hasWhnf_appL h')

/-- Left-accumulating right-spine context: `rightCtxAcc acc [a_1, ..., a_k]` plugs `acc` applied
to `a_1, ..., a_k` from left to right. -/
def rightCtxAcc (acc : SICtx) : List Term → SICtx
  | [] => acc
  | a :: rest => rightCtxAcc (.appL acc a) rest

theorem rightCtxAcc_pureSI (acc : SICtx) (hacc : PureSICtx acc) (args : List Term)
    (hargs : ∀ a ∈ args, PureSI a) : PureSICtx (rightCtxAcc acc args) := by
  induction args generalizing acc with
  | nil => exact hacc
  | cons a rest ih =>
    exact ih (.appL acc a) ⟨hacc, hargs a (by simp)⟩ (fun b hb => hargs b (by simp [hb]))

/-- **`treeSI` preserves right-spine HNF separation**: if `u, v` (`PureS`) are separated by
`rightCtxAcc .hole args`, then `treeSI u` and `treeSI v` are separated by
`rightCtxAcc (.appL .hole S) args`. -/
theorem treeSI_preserves_right_sep {u v : Term} (hu : PureS u) (hv : PureS v)
    (args : List Term)
    (hsep : (HasWhnf ((rightCtxAcc .hole args).plug u) ∧ ¬ HasWhnf ((rightCtxAcc .hole args).plug v)) ∨
            (¬ HasWhnf ((rightCtxAcc .hole args).plug u) ∧ HasWhnf ((rightCtxAcc .hole args).plug v))) :
    (HasWhnf ((rightCtxAcc (.appL .hole S) args).plug (treeSI u)) ∧
      ¬ HasWhnf ((rightCtxAcc (.appL .hole S) args).plug (treeSI v))) ∨
    (¬ HasWhnf ((rightCtxAcc (.appL .hole S) args).plug (treeSI u)) ∧
      HasWhnf ((rightCtxAcc (.appL .hole S) args).plug (treeSI v))) := by
  have liftW : ∀ {x y : Term} (c1 c2 : SICtx) (xs : List Term),
      WSteps (c1.plug x) (c2.plug y) →
      WSteps ((rightCtxAcc c1 xs).plug x) ((rightCtxAcc c2 xs).plug y) := by
    intro x y c1 c2 xs
    induction xs generalizing c1 c2 with
    | nil => exact id
    | cons a rest ih =>
      intro h
      exact ih (.appL c1 a) (.appL c2 a) (wsteps_appL h a)
  have hru := liftW (.appL .hole S) .hole args (treeSI_generates_all_pureS hu).2
  have hrv := liftW (.appL .hole S) .hole args (treeSI_generates_all_pureS hv).2
  have hiffu := wsteps_hasWhnf_iff hru
  have hiffv := wsteps_hasWhnf_iff hrv
  rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨hiffu.mpr h1, fun hc => h2 (hiffv.mp hc)⟩
  · exact .inr ⟨fun hc => h1 (hiffu.mp hc), hiffv.mpr h2⟩

/-- Any pure-`S` term `u` with `HasWhnf (u ⬝ M)` is HNF-separated from every compound
`treeSI (a ⬝ b)` by the single context `X ⬝ M`. -/
theorem treeSI_disjoint_of_whnf_M {N : Nat} (A : HnfAlg N) {u a b : Term}
    (hu : PureS u) (ha : PureS a) (hb : PureS b)
    (hw : HasWhnf (u ⬝ (S ⬝ I ⬝ I))) :
    A.val u ≠ A.val (treeSI (a ⬝ b)) := by
  have hM : PureSI (S ⬝ I ⬝ I) := ⟨⟨trivial, trivial⟩, trivial⟩
  have hc : PureSICtx (.appL .hole (S ⬝ I ⬝ I)) := ⟨trivial, hM⟩
  exact A.not_eq_of_sep (pureSI_of_pureS hu) (treeSI_pureSI (PureS.app ha hb)) hc
    (.inl ⟨hw, treeSI_app_M_div ha hb⟩)

/-- **Constructive `treeSI` HNF Multiplier**: any list `L` of compound pure-`S` terms that are
pairwise separated by right-spine `{S, I}` contexts and halt on `M` lifts to `2 * L.length`
distinct states in every `{S, I}` HNF algebra `A : HnfAlg N`. -/
theorem treeSI_doubles_pureS_clique {N : Nat} (A : HnfAlg N) (L : List Term)
    (hPure : ∀ t ∈ L, PureS t)
    (hComp : ∀ t ∈ L, ∃ a b, t = a ⬝ b)
    (hM : ∀ t ∈ L, HasWhnf (t ⬝ (S ⬝ I ⬝ I)))
    (hSep : ∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j →
      ∃ args : List Term, (∀ a ∈ args, PureSI a) ∧
        ((HasWhnf ((rightCtxAcc .hole args).plug L[i]) ∧ ¬ HasWhnf ((rightCtxAcc .hole args).plug L[j])) ∨
         (¬ HasWhnf ((rightCtxAcc .hole args).plug L[i]) ∧ HasWhnf ((rightCtxAcc .hole args).plug L[j])))) :
    2 * L.length ≤ N := by
  let combined := L ++ L.map treeSI
  have hPureC : ∀ t ∈ combined, PureSI t := by
    intro t ht
    rcases List.mem_append.mp ht with hL | hT
    · exact pureSI_of_pureS (hPure t hL)
    · rcases List.mem_map.mp hT with ⟨u, hu, rfl⟩
      exact treeSI_pureSI (hPure u hu)
  have hSepC : ∀ i j, (hi : i < combined.length) → (hj : j < combined.length) → i < j →
      ∃ c : SICtx, PureSICtx c ∧
        ((HasWhnf (c.plug combined[i]) ∧ ¬ HasWhnf (c.plug combined[j])) ∨
         (¬ HasWhnf (c.plug combined[i]) ∧ HasWhnf (c.plug combined[j]))) := by
    intro i j hi hj hlt
    have hlen : combined.length = L.length + L.length := by
      simp only [combined, List.length_append, List.length_map]
    by_cases hiL : i < L.length
    · by_cases hjL : j < L.length
      · rcases hSep i j hiL hjL hlt with ⟨args, hargs, hs⟩
        refine ⟨rightCtxAcc .hole args, rightCtxAcc_pureSI .hole trivial args hargs, ?_⟩
        have hgi : combined[i] = L[i] := List.getElem_append_left hiL
        have hgj : combined[j] = L[j] := List.getElem_append_left hjL
        rw [hgi, hgj]
        exact hs
      · have hj' : j - L.length < L.length := by omega
        have hgi : combined[i] = L[i] := List.getElem_append_left hiL
        have hgj : combined[j] = treeSI L[j - L.length] := by
          rw [List.getElem_append_right (by omega : L.length ≤ j)]
          simp only [List.getElem_map]
        rw [hgi, hgj]
        rcases hComp L[j - L.length] (List.getElem_mem hj') with ⟨a, b, hab⟩
        have hpj := hPure L[j - L.length] (List.getElem_mem hj')
        rw [hab] at hpj ⊢
        cases hpj with
        | app hpa hpb =>
          refine ⟨.appL .hole (S ⬝ I ⬝ I), ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩, ?_⟩
          exact .inl ⟨hM L[i] (List.getElem_mem hiL), treeSI_app_M_div hpa hpb⟩
    · have hi' : i - L.length < L.length := by omega
      have hj' : j - L.length < L.length := by omega
      have hgi : combined[i] = treeSI L[i - L.length] := by
        rw [List.getElem_append_right (by omega : L.length ≤ i)]
        simp only [List.getElem_map]
      have hgj : combined[j] = treeSI L[j - L.length] := by
        rw [List.getElem_append_right (by omega : L.length ≤ j)]
        simp only [List.getElem_map]
      rw [hgi, hgj]
      rcases hSep (i - L.length) (j - L.length) hi' hj' (by omega) with ⟨args, hargs, hs⟩
      refine ⟨rightCtxAcc (.appL .hole S) args,
              rightCtxAcc_pureSI (.appL .hole S) ⟨trivial, trivial⟩ args hargs, ?_⟩
      exact treeSI_preserves_right_sep (hPure _ (List.getElem_mem hi'))
        (hPure _ (List.getElem_mem hj')) args hs
  have hge := A.card_ge_of_pairwise_sep combined hPureC hSepC
  have hlen : combined.length = 2 * L.length := by
    simp only [combined, List.length_append, List.length_map]; omega
  rw [hlen] at hge
  exact hge

end Part2ConjAndMultiplier

/-! ## Part 3: Kernel-Certified `≥ 136` `{S, I}` & `≥ 44` Pure-`S`-under-`{S, I}` Lower Bounds -/

section Part3Clique136

/-- 34 separating `{S, I}` contexts. -/
def siCtxs34 : List SICtx := [
  (.appL (.appL (.appL .hole S) S) S),
  (.appL (.appL .hole (S ⬝ S)) (S ⬝ S)),
  (.appL (.appL (.appL (.appL (.appL .hole S) S) S) S) S),
  (.appL (.appL .hole I) (S ⬝ I)),
  (.appL (.appL .hole (S ⬝ I)) I),
  (.appL (.appL .hole S) S),
  (.appL .hole ((S ⬝ I) ⬝ I)),
  (.appL (.appL (.appL .hole I) I) S),
  (.appL (.appL .hole I) ((S ⬝ I) ⬝ I)),
  (.appL (.appL .hole (S ⬝ S)) S),
  (.appL (.appL (.appL .hole S) I) I),
  (.appL .hole (S ⬝ I)),
  (.appL (.appL .hole I) (S ⬝ S)),
  (.appL .hole S),
  (.appL (.appL (.appL (.appL .hole S) S) S) S),
  (.appL (.appL (.appL .hole ((S ⬝ I) ⬝ I)) I) S),
  (.appL (.appL (.appL (.appL (.appL (.appL (.appL .hole S) S) S) S) S) S) S),
  (.appL (.appL .hole (S ⬝ I)) (S ⬝ I)),
  (.appL (.appL (.appL .hole S) I) S),
  (.appL .hole (S ⬝ S)),
  (.appL (.appL (.appL .hole I) S) S),
  (.appL (.appL .hole S) ((S ⬝ I) ⬝ I)),
  (.appL (.appL .hole I) S),
  (.appL (.appL (.appL .hole (S ⬝ I)) I) I),
  (.appL (.appL .hole (S ⬝ I)) S),
  (.appL (.appL (.appL (.appL (.appL (.appL .hole S) S) S) S) S) S),
  (.appL (.appL (.appL .hole ((S ⬝ I) ⬝ I)) S) S),
  .hole,
  (.appL (.appL .hole S) (S ⬝ I)),
  (.appL (.appL .hole S) (S ⬝ S)),
  (.appL (.appL .hole I) I),
  (.appL (.appL .hole ((S ⬝ I) ⬝ I)) ((S ⬝ I) ⬝ I)),
  (.appL (.appL (.appL .hole S) S) I),
  (.appL (.appL (.appL .hole (S ⬝ I)) I) S)
]

/-- 136 pairwise HNF-distinguishable closed `{S, I}` terms (first 44 are pure `S`!). -/
def siClique136 : List Term := [
  S,
  (S ⬝ (S ⬝ S)),
  ((S ⬝ S) ⬝ S),
  (S ⬝ (S ⬝ (S ⬝ S))),
  (S ⬝ ((S ⬝ S) ⬝ S)),
  ((S ⬝ (S ⬝ S)) ⬝ S),
  (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))),
  (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))),
  (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))),
  (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)),
  ((S ⬝ S) ⬝ (S ⬝ (S ⬝ S))),
  ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S),
  ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S),
  (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))),
  (S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))),
  (S ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S))),
  (S ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))),
  (S ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)),
  (S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)),
  ((S ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)),
  ((S ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)),
  (((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))),
  ((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S),
  ((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S),
  (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))),
  (S ⬝ (S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))))),
  (S ⬝ (S ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)))),
  (S ⬝ (S ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))),
  (S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))),
  (S ⬝ ((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S)),
  (S ⬝ ((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S)),
  (((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))),
  ((S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ S),
  ((S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))) ⬝ S),
  ((S ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S),
  ((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)) ⬝ S),
  (S ⬝ (S ⬝ (S ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S))))),
  (S ⬝ (S ⬝ ((S ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)))),
  (S ⬝ (S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))))),
  (S ⬝ ((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)) ⬝ S)),
  (((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)),
  ((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) ⬝ S),
  ((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S)) ⬝ S),
  (S ⬝ ((S ⬝ S) ⬝ ((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S))),
  I,
  (S ⬝ I),
  ((S ⬝ I) ⬝ S),
  ((S ⬝ I) ⬝ I),
  (S ⬝ ((S ⬝ S) ⬝ I)),
  (S ⬝ ((S ⬝ I) ⬝ S)),
  (S ⬝ ((S ⬝ I) ⬝ I)),
  ((S ⬝ I) ⬝ (S ⬝ S)),
  ((S ⬝ I) ⬝ (S ⬝ I)),
  ((S ⬝ (S ⬝ S)) ⬝ I),
  ((S ⬝ (S ⬝ I)) ⬝ I),
  (S ⬝ ((S ⬝ I) ⬝ (S ⬝ S))),
  (S ⬝ ((S ⬝ I) ⬝ (S ⬝ I))),
  ((S ⬝ I) ⬝ (S ⬝ (S ⬝ S))),
  ((S ⬝ I) ⬝ (S ⬝ (S ⬝ I))),
  ((S ⬝ I) ⬝ ((S ⬝ S) ⬝ I)),
  ((S ⬝ I) ⬝ ((S ⬝ I) ⬝ S)),
  ((S ⬝ (S ⬝ I)) ⬝ (S ⬝ I)),
  ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ I),
  ((S ⬝ (S ⬝ (S ⬝ I))) ⬝ I),
  ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ I),
  ((S ⬝ ((S ⬝ S) ⬝ I)) ⬝ S),
  ((S ⬝ ((S ⬝ I) ⬝ S)) ⬝ S),
  (S ⬝ ((S ⬝ I) ⬝ (S ⬝ (S ⬝ I)))),
  (S ⬝ ((S ⬝ I) ⬝ ((S ⬝ I) ⬝ S))),
  (S ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ I)),
  (S ⬝ ((S ⬝ (S ⬝ (S ⬝ I))) ⬝ I)),
  (S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ I)),
  (S ⬝ ((S ⬝ ((S ⬝ S) ⬝ I)) ⬝ I)),
  (S ⬝ ((S ⬝ ((S ⬝ I) ⬝ S)) ⬝ I)),
  (S ⬝ ((S ⬝ ((S ⬝ I) ⬝ I)) ⬝ I)),
  ((S ⬝ I) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))),
  ((S ⬝ I) ⬝ (S ⬝ (S ⬝ (S ⬝ I)))),
  ((S ⬝ I) ⬝ (S ⬝ ((S ⬝ I) ⬝ S))),
  ((S ⬝ I) ⬝ ((S ⬝ I) ⬝ (S ⬝ S))),
  ((S ⬝ I) ⬝ ((S ⬝ I) ⬝ (S ⬝ I))),
  (((S ⬝ S) ⬝ S) ⬝ ((S ⬝ I) ⬝ I)),
  ((S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ I),
  ((S ⬝ (S ⬝ (S ⬝ (S ⬝ I)))) ⬝ I),
  ((S ⬝ (S ⬝ ((S ⬝ S) ⬝ I))) ⬝ S),
  ((S ⬝ (S ⬝ ((S ⬝ S) ⬝ I))) ⬝ I),
  ((S ⬝ (S ⬝ ((S ⬝ I) ⬝ S))) ⬝ I),
  ((S ⬝ ((S ⬝ I) ⬝ (S ⬝ S))) ⬝ S),
  ((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ I),
  ((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ I)) ⬝ I),
  (S ⬝ (S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ I))),
  (S ⬝ (S ⬝ ((S ⬝ ((S ⬝ I) ⬝ S)) ⬝ S))),
  (S ⬝ (S ⬝ ((S ⬝ ((S ⬝ I) ⬝ S)) ⬝ I))),
  (S ⬝ ((S ⬝ I) ⬝ (S ⬝ (S ⬝ (S ⬝ I))))),
  (S ⬝ ((S ⬝ I) ⬝ ((S ⬝ I) ⬝ (S ⬝ I)))),
  (S ⬝ ((S ⬝ ((S ⬝ I) ⬝ S)) ⬝ (S ⬝ S))),
  (S ⬝ ((S ⬝ ((S ⬝ I) ⬝ I)) ⬝ (S ⬝ S))),
  (S ⬝ ((S ⬝ (S ⬝ (S ⬝ (S ⬝ I)))) ⬝ I)),
  (S ⬝ ((S ⬝ (S ⬝ ((S ⬝ S) ⬝ I))) ⬝ I)),
  (S ⬝ ((S ⬝ (S ⬝ ((S ⬝ I) ⬝ S))) ⬝ S)),
  (S ⬝ ((S ⬝ (S ⬝ ((S ⬝ I) ⬝ S))) ⬝ I)),
  (S ⬝ ((S ⬝ (S ⬝ ((S ⬝ I) ⬝ I))) ⬝ S)),
  (S ⬝ ((S ⬝ ((S ⬝ I) ⬝ (S ⬝ S))) ⬝ S)),
  (S ⬝ ((S ⬝ ((S ⬝ I) ⬝ (S ⬝ S))) ⬝ I)),
  (S ⬝ ((S ⬝ ((S ⬝ I) ⬝ (S ⬝ I))) ⬝ S)),
  (S ⬝ ((S ⬝ ((S ⬝ I) ⬝ (S ⬝ I))) ⬝ I)),
  (S ⬝ ((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ I)) ⬝ I)),
  (S ⬝ ((S ⬝ ((S ⬝ (S ⬝ I)) ⬝ S)) ⬝ S)),
  ((S ⬝ S) ⬝ ((S ⬝ (S ⬝ (S ⬝ I))) ⬝ I)),
  ((S ⬝ I) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ I))))),
  ((S ⬝ I) ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ I)))),
  ((S ⬝ I) ⬝ (S ⬝ (S ⬝ ((S ⬝ I) ⬝ S)))),
  ((S ⬝ I) ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S))),
  ((S ⬝ I) ⬝ ((S ⬝ I) ⬝ (S ⬝ (S ⬝ I)))),
  ((S ⬝ I) ⬝ ((S ⬝ (S ⬝ I)) ⬝ (S ⬝ I))),
  ((S ⬝ I) ⬝ ((S ⬝ (S ⬝ (S ⬝ I))) ⬝ I)),
  ((S ⬝ I) ⬝ ((S ⬝ ((S ⬝ I) ⬝ I)) ⬝ I)),
  ((S ⬝ (S ⬝ S)) ⬝ (S ⬝ ((S ⬝ I) ⬝ I))),
  (((S ⬝ I) ⬝ S) ⬝ (S ⬝ ((S ⬝ I) ⬝ I))),
  ((S ⬝ ((S ⬝ I) ⬝ S)) ⬝ (S ⬝ (S ⬝ S))),
  ((S ⬝ ((S ⬝ I) ⬝ I)) ⬝ (S ⬝ (S ⬝ S))),
  (((S ⬝ (S ⬝ S)) ⬝ I) ⬝ ((S ⬝ I) ⬝ I)),
  ((S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ I),
  ((S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ I)))) ⬝ I),
  ((S ⬝ (S ⬝ ((S ⬝ I) ⬝ (S ⬝ I)))) ⬝ I),
  ((S ⬝ (S ⬝ ((S ⬝ (S ⬝ I)) ⬝ I))) ⬝ I),
  ((S ⬝ ((S ⬝ I) ⬝ (S ⬝ (S ⬝ I)))) ⬝ S),
  ((S ⬝ ((S ⬝ I) ⬝ (S ⬝ (S ⬝ I)))) ⬝ I),
  ((S ⬝ ((S ⬝ I) ⬝ ((S ⬝ S) ⬝ I))) ⬝ S),
  ((S ⬝ ((S ⬝ I) ⬝ ((S ⬝ S) ⬝ I))) ⬝ I),
  ((S ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ I)) ⬝ S),
  ((S ⬝ ((S ⬝ (S ⬝ (S ⬝ I))) ⬝ S)) ⬝ I),
  ((S ⬝ ((S ⬝ (S ⬝ (S ⬝ I))) ⬝ I)) ⬝ S),
  ((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ I)) ⬝ I),
  ((S ⬝ ((S ⬝ ((S ⬝ I) ⬝ S)) ⬝ S)) ⬝ S),
  ((S ⬝ ((S ⬝ ((S ⬝ I) ⬝ S)) ⬝ I)) ⬝ S),
  ((S ⬝ ((S ⬝ ((S ⬝ I) ⬝ S)) ⬝ I)) ⬝ I)
]

/-- The first 44 terms of `siClique136` are pure-`S` terms. -/
def pureSClique44 : List Term := siClique136.take 44

def siClique136PureSIB : Bool := siClique136.all isPureSIB
def pureSClique44PureSB : Bool := pureSClique44.all isPureSB
def siCtxs34PureB : Bool := siCtxs34.all isPureSICtxB
def siClique136SepB : Bool :=
  allPairsSepB (siClique136.map (fun t => siCtxs34.map (fun c => certWhnfSI5 20 (c.plug t))))

theorem siClique136_length : siClique136.length = 136 := by decide +kernel
theorem pureSClique44_length : pureSClique44.length = 44 := by decide +kernel
theorem siClique136PureSIB_eq : siClique136PureSIB = true := by decide +kernel
theorem pureSClique44PureSB_eq : pureSClique44PureSB = true := by decide +kernel
theorem siCtxs34PureB_eq : siCtxs34PureB = true := by decide +kernel
theorem siClique136SepB_eq : siClique136SepB = true := by decide +kernel

/-- **136-state lower bound for closed `{S, I}` HNF algebras**: every applicative algebra
deciding `HasWhnf` on closed `{S, I}` has at least **136** states (nearly 4× pure `S`'s exact
index `35` from `HnfIndexS.s_hnf_index_eq_35` and +36 over `SI5HnfIndex.si_hnf_index_ge_100`). -/
theorem si_hnf_index_ge_136 (N : Nat) (A : HnfAlg N) : 136 ≤ N := by
  have hPureT : ∀ t ∈ siClique136, PureSI t := by
    have h := siClique136PureSIB_eq
    simp only [siClique136PureSIB, List.all_eq_true] at h
    exact fun t ht => pureSI_of_isPureSIB (h t ht)
  have hPureC : ∀ c ∈ siCtxs34, PureSICtx c := by
    have h := siCtxs34PureB_eq
    simp only [siCtxs34PureB, List.all_eq_true] at h
    exact fun c hc => pureSICtx_of_isPureSICtxB (h c hc)
  have hSep : ∀ i j, (hi : i < siClique136.length) → (hj : j < siClique136.length) → i < j →
      ∃ c : SICtx, PureSICtx c ∧
        ((HasWhnf (c.plug siClique136[i]) ∧ ¬ HasWhnf (c.plug siClique136[j])) ∨
         (¬ HasWhnf (c.plug siClique136[i]) ∧ HasWhnf (c.plug siClique136[j]))) := by
    intro i j hi hj hlt
    let ss := siClique136.map (fun t => siCtxs34.map (fun c => certWhnfSI5 20 (c.plug t)))
    have hi' : i < ss.length := by simpa [ss] using hi
    have hj' : j < ss.length := by simpa [ss] using hj
    have hpair : sigsSepB ss[i] ss[j] = true :=
      allPairsSepB_getElem ss siClique136SepB_eq i j hi' hj' hlt
    simp only [ss, List.getElem_map] at hpair
    rcases exists_ctx_sep_of_sigsSepB_SI5 20 siClique136[i] siClique136[j] siCtxs34 hpair with
      ⟨c, hc, hsep⟩
    exact ⟨c, hPureC c hc, hsep⟩
  have hge := A.card_ge_of_pairwise_sep siClique136 hPureT hSep
  rw [siClique136_length] at hge
  exact hge

/-- No applicative algebra with fewer than 136 states can decide `HasWhnf` on closed `{S, I}`. -/
theorem no_135_state_hnf_algebra_SI (N : Nat) (hN : N < 136) : ¬ Nonempty (HnfAlg N) := by
  rintro ⟨A⟩
  have := si_hnf_index_ge_136 N A
  omega

/-- **Pure-`S`-under-`{S, I}` HNF lower bound (`≥ 44`)**: even restricting to pure-`S`
terms alone, every `{S, I}` HNF-deciding algebra assigns at least **44** distinct states
to pure-`S` terms (exceeding `HnfIndexS.s_hnf_index_eq_35` by `+9`). -/
theorem pureS_under_SI_hnf_index_ge_44 (N : Nat) (A : HnfAlg N) :
    ∃ L : List Term, L.length = 44 ∧ (∀ t ∈ L, PureS t) ∧
      (L.map (fun t => A.val t)).Nodup ∧ 44 ≤ N := by
  have hPureS : ∀ t ∈ pureSClique44, PureS t := by
    have h := pureSClique44PureSB_eq
    simp only [pureSClique44PureSB, List.all_eq_true] at h
    exact fun t ht => pureS_of_isPureSB (h t ht)
  have hPureC : ∀ c ∈ siCtxs34, PureSICtx c := by
    have h := siCtxs34PureB_eq
    simp only [siCtxs34PureB, List.all_eq_true] at h
    exact fun c hc => pureSICtx_of_isPureSICtxB (h c hc)
  have hnd : (pureSClique44.map (fun t => A.val t)).Nodup := by
    apply nodup_map_of_pairwise_ne (fun t => A.val t) pureSClique44
    intro i j hi hj hlt heq
    have hiS : i < siClique136.length := by
      have hP := pureSClique44_length; have hS := siClique136_length; omega
    have hjS : j < siClique136.length := by
      have hP := pureSClique44_length; have hS := siClique136_length; omega
    let ss := siClique136.map (fun t => siCtxs34.map (fun c => certWhnfSI5 20 (c.plug t)))
    have hi' : i < ss.length := by simpa [ss] using hiS
    have hj' : j < ss.length := by simpa [ss] using hjS
    have hpair : sigsSepB ss[i] ss[j] = true :=
      allPairsSepB_getElem ss siClique136SepB_eq i j hi' hj' hlt
    simp only [ss, List.getElem_map] at hpair
    rcases exists_ctx_sep_of_sigsSepB_SI5 20 siClique136[i] siClique136[j] siCtxs34 hpair with
      ⟨c, hc, hsep⟩
    have hti : pureSClique44[i] = siClique136[i] := List.getElem_take ..
    have htj : pureSClique44[j] = siClique136[j] := List.getElem_take ..
    rw [hti, htj] at heq
    have hpi : PureSI siClique136[i] := pureSI_of_pureS (hti ▸ hPureS _ (List.getElem_mem hi))
    have hpj : PureSI siClique136[j] := pureSI_of_pureS (htj ▸ hPureS _ (List.getElem_mem hj))
    exact A.not_eq_of_sep hpi hpj (hPureC c hc) hsep heq
  have hge := si_hnf_index_ge_136 N A
  exact ⟨pureSClique44, pureSClique44_length, hPureS, hnd, by omega⟩

/-- Combined SI7 summary theorem. -/
theorem si7_summary :
    (∀ t, PureS t → PureSI (treeSI t) ∧ WSteps (treeSI t ⬝ S) t) ∧
    (∀ a b c d, PureS a → PureS b → PureS c → PureS d →
      ¬ HasWhnf (treeSI (a ⬝ b) ⬝ treeSI (c ⬝ d))) ∧
    (∀ A B z, WSteps (A ⬝ z) I → (HasWhnf (S ⬝ A ⬝ B ⬝ z) ↔ HasWhnf (B ⬝ z))) ∧
    (∀ N, HnfAlg N → 136 ≤ N) ∧
    (∀ N (A : HnfAlg N), ∃ L : List Term, L.length = 44 ∧ (∀ t ∈ L, PureS t) ∧
      (L.map (fun t => A.val t)).Nodup) := by
  refine ⟨fun t ht => treeSI_generates_all_pureS ht,
          fun a b c d ha hb hc hd => treeSI_app_treeSI_div ha hb hc hd,
          fun A B z hA => si_conj_iff_of_I hA,
          si_hnf_index_ge_136,
          fun N A => ?_⟩
  rcases pureS_under_SI_hnf_index_ge_44 N A with ⟨L, hlen, hp, hnd, _⟩
  exact ⟨L, hlen, hp, hnd⟩

end Part3Clique136

end SI7InfIndex
