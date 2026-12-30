import Ski.SDynamicsSuper
open Term

/-!
# Non-Normalizing Word Problem in Pure `S` at Size 10 (All 892 `fold = 36` Terms → 345 Exact Classes) & Infinite Exponential `≠_β` Families

This module extends `Ski.WordProblemBot` (#235, all 151 `fold = 36` terms of size `≤ 9` → 65
classes) to **size 10** (all **892** closed pure-`S` `fold = 36` terms of size `≤ 10`: 15 size-8 +
136 size-9 + 741 size-10), resolving the Berarducci-tree tooth-converse stress test at size 10 and
adding general structural `≠_β` theorems:

1. **Generalized Berarducci-Tree Observable (`BStep`, `bTreeFold?`, `bTreeFold?_conv`)**:
   * At size 10, pure nested `fold = 36` tooth folds (`treeToothFold?`) encounter their **first
     collisions** (4 groups, e.g. `S S S (S S S) (S S S)` at size 9 vs. `S S S (S S S) (S S (S S))`
     at size 10), where `tooth[0]` is a normalizing `HNF2` (`fold = 31`) whose children differ!
   * Upgrading `BStep` to descend into BOTH `FirstStable` `fold = 36` teeth (`.tooth d`) AND
     `HNF2` children (`.hnf2L`, `.hnf2R`) yields `bTreeFold?_conv` (`Convertible`-invariant) and
     separates **100%** of all 345 classes at size `≤ 10` (`size10_hnf2_child_separation_witness`).

2. **Exact 345-Class `=_β` Partition of All 892 `fold = 36` Terms of Size `≤ 10`
   (`botLe10_exact_conv_partition`, `botLe10_reps_pairwise_not_conv`)**:
   * Decision-tree certificate `SepTree` (`botLe10SepCertB_eq`) stores all 345 canonical
     representatives directly at its leaves (`botLe10Reps := botLe10SepTree.leaves`) and separates
     all `59,340` pairs in `2065` targeted `bTreeFold? 25` evaluations with zero
     quadratic array indexing.
   * Linear one-pass `WSteps` chain certificate (`botLe10JoinCertB_eq`, `892` terms, `803`
     total weak-reduction hops) certifies `Convertible` for every term in `botLe10List` to its
     unique canonical representative in `botLe10Reps` (8 at size 8, 57 new at size 9, 280 new at
     size 10).

3. **Canonical Dynamical Witnesses (`8/8`, 28/28 pairs) & Infinite Exponential `≠_β` Family**:
   * `canonDyn8_pairwise_not_conv`: all 28 pairs among `{w8, w12, t13, e10, e11, w10, W8, XT}`.
   * `infExp k`: `infExp 0 = e10 ⬝ (S ⬝ S)`, `infExp (k + 1) = infExp k ⬝ S` — an **infinite
     pairwise non-convertible family of closed pure-`S` exponential-doubling terms**
     (`infExp_pairwise_not_conv`, `infExp_isSpike3_iff`, `infExp_not_eventually_periodic`).
-/

namespace WordProblemBot10
open HnfS HeadRec Conv Ncfp ClassicOpen A6Wall2Diag SDynamicsMin SDynamicsGrowth SDynamicsSuper
open ClassicOpen2 WordProblemBot FireSemidec FireUnbounded

/-! ## Section 1: Generalized Berarducci-Tree Observable (`BStep`, `bTreeFold?`, `bTreeFold?_conv`) -/

inductive BStep where
  | tooth (d : Nat) : BStep
  | hnf2L : BStep
  | hnf2R : BStep
  deriving DecidableEq, Repr

def toHnf? : Nat → Term → Option Term
  | 0, t => if isHnfB t then some t else none
  | fuel + 1, t =>
    if isHnfB t then some t
    else match hstep? t with
      | some t' => toHnf? fuel t'
      | none => none
where
  isHnfB : Term → Bool
    | .S => true
    | .app .S _ => true
    | .app (.app .S _) _ => true
    | _ => false
  hstep? : Term → Option Term
    | .app (.app (.app .S x) y) z => some ((x ⬝ z) ⬝ (y ⬝ z))
    | .app f x => (hstep? f).map (· ⬝ x)
    | _ => none

theorem isHnf_of_isHnfB : ∀ {t : Term}, toHnf?.isHnfB t = true → IsHnf t
  | .S, _ => .inl rfl
  | .app .S a, _ => .inr (.inl ⟨a, rfl⟩)
  | .app (.app .S a) b, _ => .inr (.inr ⟨a, b, rfl⟩)
  | .K, h => by simp [toHnf?.isHnfB] at h
  | .I, h => by simp [toHnf?.isHnfB] at h
  | .app .K _, h => by simp [toHnf?.isHnfB] at h
  | .app .I _, h => by simp [toHnf?.isHnfB] at h
  | .app (.app .K _) _, h => by simp [toHnf?.isHnfB] at h
  | .app (.app .I _) _, h => by simp [toHnf?.isHnfB] at h
  | .app (.app (.app _ _) _) _, h => by simp [toHnf?.isHnfB] at h

theorem hstep?_sound : ∀ {t u : Term}, toHnf?.hstep? t = some u → Step t u
  | .S, _, h => by simp [toHnf?.hstep?] at h
  | .K, _, h => by simp [toHnf?.hstep?] at h
  | .I, _, h => by simp [toHnf?.hstep?] at h
  | .app .S _, _, h => by simp [toHnf?.hstep?] at h
  | .app .K _, _, h => by simp [toHnf?.hstep?] at h
  | .app .I _, _, h => by simp [toHnf?.hstep?] at h
  | .app (.app .S _) _, _, h => by simp [toHnf?.hstep?] at h
  | .app (.app .K _) _, _, h => by simp [toHnf?.hstep?] at h
  | .app (.app .I _) _, _, h => by simp [toHnf?.hstep?] at h
  | .app (.app (.app .S x) y) z, u, h => by
    simp only [toHnf?.hstep?, Option.some.injEq] at h
    rw [← h]; exact .S x y z
  | .app (.app (.app .K _) _) _, _, h => by simp [toHnf?.hstep?] at h
  | .app (.app (.app .I _) _) _, _, h => by simp [toHnf?.hstep?] at h
  | .app (.app (.app (.app a b) c) d) e, u, h => by
    simp only [toHnf?.hstep?, Option.map_eq_some_iff] at h
    rcases h with ⟨f', hf', rfl⟩
    exact .left e (hstep?_sound hf')

theorem toHnf?_sound : ∀ (fuel : Nat) {t w : Term}, toHnf? fuel t = some w → Steps t w ∧ IsHnf w
  | 0, t, w, h => by
    simp only [toHnf?] at h
    split at h
    · rename_i hh
      simp only [Option.some.injEq] at h; subst h
      exact ⟨.refl t, isHnf_of_isHnfB hh⟩
    · simp at h
  | fuel + 1, t, w, h => by
    simp only [toHnf?] at h
    split at h
    · rename_i hh
      simp only [Option.some.injEq] at h; subst h
      exact ⟨.refl t, isHnf_of_isHnfB hh⟩
    · cases hs : toHnf?.hstep? t with
      | none => simp [hs] at h
      | some t' =>
        simp only [hs] at h
        rcases toHnf?_sound fuel h with ⟨hst, hw⟩
        exact ⟨.step (hstep?_sound hs) hst, hw⟩

theorem wstep_S2_inv : ∀ {a b u : Term}, WStep (S ⬝ a ⬝ b) u →
    ∃ a' b', u = S ⬝ a' ⬝ b' ∧ WSteps a a' ∧ WSteps b b' := by
  intro a b u h
  cases h with
  | left _ hl =>
    cases hl with
    | left _ hll => cases hll
    | right _ ha => exact ⟨_, b, rfl, .single ha, .refl b⟩
  | right _ hb => exact ⟨a, _, rfl, .refl a, .single hb⟩

theorem wsteps_S2_inv : ∀ {t u : Term}, WSteps t u → ∀ a b, t = S ⬝ a ⬝ b →
    ∃ a' b', u = S ⬝ a' ⬝ b' ∧ WSteps a a' ∧ WSteps b b' := by
  intro t u h
  induction h with
  | refl _ => intro a b heq; subst heq; exact ⟨a, b, rfl, .refl a, .refl b⟩
  | step s _ ih =>
    intro a b heq; subst heq
    rcases wstep_S2_inv s with ⟨a₁, b₁, rfl, ha₁, hb₁⟩
    rcases ih a₁ b₁ rfl with ⟨a₂, b₂, rfl, ha₂, hb₂⟩
    exact ⟨a₂, b₂, rfl, ha₁.trans ha₂, hb₁.trans hb₂⟩

theorem conv_S2_inv {a₁ b₁ a₂ b₂ : Term} (h : Convertible (S ⬝ a₁ ⬝ b₁) (S ⬝ a₂ ⬝ b₂)) :
    Convertible a₁ a₂ ∧ Convertible b₁ b₂ := by
  rcases conv_iff_join.mp h with ⟨w, hw1, hw2⟩
  rcases wsteps_S2_inv hw1 a₁ b₁ rfl with ⟨a₁', b₁', heq1, ha1, hb1⟩
  rcases wsteps_S2_inv hw2 a₂ b₂ rfl with ⟨a₂', b₂', heq2, ha2, hb2⟩
  rw [heq1] at heq2
  injection heq2 with hL hB
  injection hL with _ hA
  subst hA; subst hB
  exact ⟨conv_iff_join.mpr ⟨a₁', ha1, ha2⟩, conv_iff_join.mpr ⟨b₁', hb1, hb2⟩⟩

/-- Extract the `d`-th `FirstStable` tooth term directly. -/
def toothTerm? (fuel : Nat) : Nat → Term → Option Term
  | 0, t => (firstStable? fuel t).map Prod.snd
  | d + 1, t =>
    match firstStable? fuel t with
    | some (f, _) => toothTerm? fuel d f
    | none => none

theorem toothTerm?_pure (fuel : Nat) : ∀ (d : Nat) {t u : Term},
    PureS t → toothTerm? fuel d t = some u → PureS u
  | 0, t, u, ht, h => by
    simp only [toothTerm?, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨f, w⟩, hfs, rfl⟩
    exact (steps_pure ht (firstStable?_sound fuel ht hfs).1).app_inv.2
  | d + 1, t, u, ht, h => by
    simp only [toothTerm?] at h
    cases hfs : firstStable? fuel t with
    | none => rw [hfs] at h; cases h
    | some fw =>
      rw [hfs] at h
      have hpf := (steps_pure ht (firstStable?_sound fuel ht hfs).1).app_inv.1
      exact toothTerm?_pure fuel d hpf h

theorem toothTerm?_conv (fuel : Nat) : ∀ (d : Nat) {t₁ t₂ u₁ u₂ : Term},
    PureS t₁ → PureS t₂ → Convertible t₁ t₂ →
    toothTerm? fuel d t₁ = some u₁ → toothTerm? fuel d t₂ = some u₂ →
    Convertible u₁ u₂
  | 0, t₁, t₂, u₁, u₂, h1, h2, hc, he1, he2 => by
    simp only [toothTerm?, Option.map_eq_some_iff] at he1 he2
    rcases he1 with ⟨⟨f₁, w₁⟩, hf₁, rfl⟩
    rcases he2 with ⟨⟨f₂, w₂⟩, hf₂, rfl⟩
    have hF₁ := firstStable?_sound fuel h1 hf₁
    have hF₂ := firstStable?_sound fuel h2 hf₂
    exact (lemma_T h1 h2 hc hF₁.1 hF₁.2.1 hF₂.1 hF₂.2.1).1
  | d + 1, t₁, t₂, u₁, u₂, h1, h2, hc, he1, he2 => by
    simp only [toothTerm?] at he1 he2
    cases hf₁ : firstStable? fuel t₁ with
    | none => rw [hf₁] at he1; cases he1
    | some fw₁ =>
      cases hf₂ : firstStable? fuel t₂ with
      | none => rw [hf₂] at he2; cases he2
      | some fw₂ =>
        rw [hf₁] at he1; rw [hf₂] at he2
        have hF₁ := firstStable?_sound fuel h1 hf₁
        have hF₂ := firstStable?_sound fuel h2 hf₂
        have hpf₁ := (steps_pure h1 hF₁.1).app_inv.1
        have hpf₂ := (steps_pure h2 hF₂.1).app_inv.1
        exact toothTerm?_conv fuel d hpf₁ hpf₂ (lemma_T h1 h2 hc hF₁.1 hF₁.2.1 hF₂.1 hF₂.2.1).2 he1 he2

theorem wstep_of_step_wp10 : ∀ {a b : Term}, Step a b → WStep a b
  | _, _, .S x y z => .S x y z
  | _, _, .K x y => .K x y
  | _, _, .I x => .I x
  | _, _, .left r s => .left r (wstep_of_step_wp10 s)

theorem wsteps_of_steps_wp10 : ∀ {a b : Term}, Steps a b → WSteps a b
  | _, _, .refl t => .refl t
  | _, _, .step s hs => .step (wstep_of_step_wp10 s) (wsteps_of_steps_wp10 hs)

theorem conv_of_steps_wp10 {a b : Term} (h : Steps a b) : Convertible a b :=
  Convertible.of_wsteps (wsteps_of_steps_wp10 h)

def bStepTerm? (fuel : Nat) : BStep → Term → Option Term
  | .tooth d, t => toothTerm? fuel d t
  | .hnf2L, t =>
    match toHnf? fuel t with
    | some (.app (.app .S a) _) => some a
    | _ => none
  | .hnf2R, t =>
    match toHnf? fuel t with
    | some (.app (.app .S _) b) => some b
    | _ => none

def bTreeTerm? (fuel : Nat) : List BStep → Term → Option Term
  | [], t => some t
  | s :: rest, t => (bStepTerm? fuel s t).bind (bTreeTerm? fuel rest)

def bTreeFold? (fuel : Nat) (path : List BStep) (t : Term) : Option Nat :=
  (bTreeTerm? fuel path t).map fold

theorem bStepTerm?_pure (fuel : Nat) (s : BStep) {t u : Term}
    (ht : PureS t) (h : bStepTerm? fuel s t = some u) : PureS u := by
  cases s with
  | tooth d => exact toothTerm?_pure fuel d ht h
  | hnf2L =>
    simp only [bStepTerm?] at h
    cases hw : toHnf? fuel t with
    | none => simp [hw] at h
    | some w =>
      rw [hw] at h
      cases w with
      | S | K | I => simp at h
      | app l r =>
        cases l with
        | S | K | I => simp at h
        | app ll a =>
          cases ll with
          | K | I | app _ _ => simp at h
          | S =>
            simp only [Option.some.injEq] at h; subst h
            exact (steps_pure ht (toHnf?_sound fuel hw).1).app_inv.1.app_inv.2
  | hnf2R =>
    simp only [bStepTerm?] at h
    cases hw : toHnf? fuel t with
    | none => simp [hw] at h
    | some w =>
      rw [hw] at h
      cases w with
      | S | K | I => simp at h
      | app l r =>
        cases l with
        | S | K | I => simp at h
        | app ll a =>
          cases ll with
          | K | I | app _ _ => simp at h
          | S =>
            simp only [Option.some.injEq] at h; subst h
            exact (steps_pure ht (toHnf?_sound fuel hw).1).app_inv.2

theorem bStepTerm?_conv (fuel : Nat) (s : BStep) {t₁ t₂ u₁ u₂ : Term}
    (h1 : PureS t₁) (h2 : PureS t₂) (hc : Convertible t₁ t₂)
    (he1 : bStepTerm? fuel s t₁ = some u₁) (he2 : bStepTerm? fuel s t₂ = some u₂) :
    Convertible u₁ u₂ := by
  cases s with
  | tooth d => exact toothTerm?_conv fuel d h1 h2 hc he1 he2
  | hnf2L =>
    simp only [bStepTerm?] at he1 he2
    cases hw1 : toHnf? fuel t₁ with
    | none => simp [hw1] at he1
    | some w1 =>
      cases hw2 : toHnf? fuel t₂ with
      | none => simp [hw2] at he2
      | some w2 =>
        rw [hw1] at he1; rw [hw2] at he2
        cases w1 with
        | S | K | I => simp at he1
        | app l1 b1 =>
          cases l1 with
          | S | K | I => simp at he1
          | app ll1 a1 =>
            cases ll1 with
            | K | I | app _ _ => simp at he1
            | S =>
              simp only [Option.some.injEq] at he1; subst he1
              cases w2 with
              | S | K | I => simp at he2
              | app l2 b2 =>
                cases l2 with
                | S | K | I => simp at he2
                | app ll2 a2 =>
                  cases ll2 with
                  | K | I | app _ _ => simp at he2
                  | S =>
                    simp only [Option.some.injEq] at he2; subst he2
                    have hc1 : Convertible (S ⬝ a1 ⬝ b1) t₁ :=
                      (conv_of_steps_wp10 (toHnf?_sound fuel hw1).1).symm
                    have hc2 : Convertible t₂ (S ⬝ a2 ⬝ b2) :=
                      conv_of_steps_wp10 (toHnf?_sound fuel hw2).1
                    exact (conv_S2_inv ((hc1.trans hc).trans hc2)).1
  | hnf2R =>
    simp only [bStepTerm?] at he1 he2
    cases hw1 : toHnf? fuel t₁ with
    | none => simp [hw1] at he1
    | some w1 =>
      cases hw2 : toHnf? fuel t₂ with
      | none => simp [hw2] at he2
      | some w2 =>
        rw [hw1] at he1; rw [hw2] at he2
        cases w1 with
        | S | K | I => simp at he1
        | app l1 b1 =>
          cases l1 with
          | S | K | I => simp at he1
          | app ll1 a1 =>
            cases ll1 with
            | K | I | app _ _ => simp at he1
            | S =>
              simp only [Option.some.injEq] at he1; subst he1
              cases w2 with
              | S | K | I => simp at he2
              | app l2 b2 =>
                cases l2 with
                | S | K | I => simp at he2
                | app ll2 a2 =>
                  cases ll2 with
                  | K | I | app _ _ => simp at he2
                  | S =>
                    simp only [Option.some.injEq] at he2; subst he2
                    have hc1 : Convertible (S ⬝ a1 ⬝ b1) t₁ :=
                      (conv_of_steps_wp10 (toHnf?_sound fuel hw1).1).symm
                    have hc2 : Convertible t₂ (S ⬝ a2 ⬝ b2) :=
                      conv_of_steps_wp10 (toHnf?_sound fuel hw2).1
                    exact (conv_S2_inv ((hc1.trans hc).trans hc2)).2

theorem bTreeTerm?_conv (fuel : Nat) : ∀ (path : List BStep) {t₁ t₂ u₁ u₂ : Term},
    PureS t₁ → PureS t₂ → Convertible t₁ t₂ →
    bTreeTerm? fuel path t₁ = some u₁ → bTreeTerm? fuel path t₂ = some u₂ →
    PureS u₁ ∧ PureS u₂ ∧ Convertible u₁ u₂
  | [], t₁, t₂, u₁, u₂, h1, h2, hc, he1, he2 => by
    simp only [bTreeTerm?, Option.some.injEq] at he1 he2
    subst he1; subst he2; exact ⟨h1, h2, hc⟩
  | s :: rest, t₁, t₂, u₁, u₂, h1, h2, hc, he1, he2 => by
    simp only [bTreeTerm?, Option.bind_eq_some_iff] at he1 he2
    rcases he1 with ⟨m₁, hm₁, hr₁⟩
    rcases he2 with ⟨m₂, hm₂, hr₂⟩
    exact bTreeTerm?_conv fuel rest
      (bStepTerm?_pure fuel s h1 hm₁)
      (bStepTerm?_pure fuel s h2 hm₂)
      (bStepTerm?_conv fuel s h1 h2 hc hm₁ hm₂)
      hr₁ hr₂

/-- **Generalized Berarducci-Tree Fold Invariance (`bTreeFold?_conv`)**. -/
theorem bTreeFold?_conv (fuel : Nat) (path : List BStep) {t₁ t₂ : Term} {f₁ f₂ : Nat}
    (h1 : PureS t₁) (h2 : PureS t₂) (hc : Convertible t₁ t₂)
    (he1 : bTreeFold? fuel path t₁ = some f₁) (he2 : bTreeFold? fuel path t₂ = some f₂) :
    f₁ = f₂ := by
  simp only [bTreeFold?, Option.map_eq_some_iff] at he1 he2
  rcases he1 with ⟨u₁, hu₁, rfl⟩
  rcases he2 with ⟨u₂, hu₂, rfl⟩
  rcases bTreeTerm?_conv fuel path h1 h2 hc hu₁ hu₂ with ⟨hp1, hp2, hcu⟩
  exact fold_conv hp1 hp2 hcu

/-- Explicit size-10 `treeToothFold?` collision resolved by `.hnf2R`. -/
theorem size10_hnf2_child_separation_witness :
    let u := S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S)
    let v := S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S))
    bTreeFold? 25 [.tooth 0] u = some 31 ∧
    bTreeFold? 25 [.tooth 0] v = some 31 ∧
    bTreeFold? 25 [.tooth 0, .hnf2R] u = some 25 ∧
    bTreeFold? 25 [.tooth 0, .hnf2R] v = some 36 ∧
    ¬ Convertible u v := by
  intro u v
  have h1 : bTreeFold? 25 [.tooth 0] u = some 31 := by decide +kernel
  have h2 : bTreeFold? 25 [.tooth 0] v = some 31 := by decide +kernel
  have h3 : bTreeFold? 25 [.tooth 0, .hnf2R] u = some 25 := by decide +kernel
  have h4 : bTreeFold? 25 [.tooth 0, .hnf2R] v = some 36 := by decide +kernel
  refine ⟨h1, h2, h3, h4, fun hconv => ?_⟩
  have hu : PureS u := pureS_of_isPureSB (by decide)
  have hv : PureS v := pureS_of_isPureSB (by decide)
  have heq := bTreeFold?_conv 25 [.tooth 0, .hnf2R] hu hv hconv h3 h4
  omega

/-! ## Section 2: Zero-Indexing `SepTree` Separation of All 345 Canonical Representatives -/

/-- Multiway decision tree storing canonical representatives directly at its leaves. -/
inductive SepTree where
  | leaf (t : Term) : SepTree
  | node (path : List BStep) (children : List (Nat × SepTree)) : SepTree

def SepTree.leaves : SepTree → List Term
  | .leaf t => [t]
  | .node _ ch => go ch
where
  go : List (Nat × SepTree) → List Term
    | [] => []
    | (_, sub) :: rest => sub.leaves ++ go rest

def allDistinctB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinctB xs

/-- Sound decision-tree checker with ZERO array/list random access! -/
def SepTree.check : SepTree → Bool
  | .leaf t => isPureSB t
  | .node p ch => allDistinctB (ch.map Prod.fst) && checkChildren p ch
where
  checkChildren (p : List BStep) : List (Nat × SepTree) → Bool
    | [] => true
    | (k, sub) :: rest =>
      sub.leaves.all (fun t => bTreeFold? 25 p t == some k) &&
      sub.check &&
      checkChildren p rest

/-- Complete decision tree separating all 345 canonical `fold = 36` size-`≤ 10` representatives
in `2065` targeted `bTreeFold? 25` evaluations. -/
def botLe10SepTree : SepTree := .node [.tooth 0] [(0, .node [.tooth 1] [(0, .node [.tooth 3] [(27, .node [.tooth 4] [(27, .leaf (((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S) ⬝ S) ⬝ S)), (31, .leaf ((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S) ⬝ S)), (36, .leaf (((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ S))]), (31, .node [.tooth 2] [(31, .leaf (((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S)), (36, .node [.tooth 6] [(25, .leaf ((((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S)), (36, .leaf (((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S))])]), (36, .node [.tooth 5] [(31, .leaf ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ S) ⬝ S)), (36, .leaf ((((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ S) ⬝ S))])]), (31, .node [.tooth 2] [(12, .leaf (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S)), (25, .node [.tooth 4] [(31, .leaf ((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)), (36, .leaf ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S))]), (27, .node [.tooth 3] [(31, .leaf (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S)), (36, .leaf (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ S))]), (31, .node [.tooth 3] [(27, .leaf ((((((S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S)), (31, .node [.tooth 4] [(0, .leaf ((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S)), (31, .leaf (((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)), (36, .leaf ((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S))]), (36, .node [.tooth 5] [(25, .leaf ((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)), (31, .node [.tooth 4] [(31, .leaf ((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)), (36, .leaf (((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S))]), (36, .leaf ((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S))])]), (36, .node [.tooth 4] [(25, .leaf ((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S)), (27, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S))) ⬝ S) ⬝ S)), (31, .node [.tooth 3] [(31, .leaf ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)), (36, .node [.tooth 2, .tooth 1] [(31, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))) ⬝ S) ⬝ S)), (36, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ S))])]), (36, .node [.tooth 5] [(0, .leaf (((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ S)), (31, .leaf (((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S)), (36, .node [.tooth 3] [(31, .leaf (((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) ⬝ S) ⬝ S)), (36, .node [.tooth 6] [(25, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ (S ⬝ S)) ⬝ S)), (36, .node [.tooth 2, .tooth 0] [(27, .leaf (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ S)), (36, .leaf (((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S))])])])])])]), (36, .node [.tooth 2] [(0, .node [.tooth 3] [(31, .leaf (((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S)), (36, .leaf ((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S) ⬝ S))]), (12, .node [.tooth 3] [(27, .leaf ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S)), (36, .leaf ((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S))]), (25, .node [.tooth 4] [(31, .leaf (((((S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S)), (36, .leaf (((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S))]), (27, .node [.tooth 3] [(27, .leaf ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S) ⬝ S)), (36, .leaf ((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S))]), (31, .node [.tooth 5] [(25, .leaf (((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S)), (31, .node [.tooth 3] [(31, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))) ⬝ S) ⬝ S)), (36, .node [.tooth 1, .tooth 1] [(31, .leaf (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ S)), (36, .leaf ((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S))])]), (36, .node [.tooth 3] [(31, .node [.tooth 7] [(31, .leaf ((((S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S)), (36, .leaf ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S))]), (36, .node [.tooth 4] [(31, .leaf ((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S)), (36, .node [.tooth 1, .tooth 0] [(25, .leaf ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S)), (31, .leaf ((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S))])])])]), (34, .leaf (((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S)), (36, .node [.tooth 3] [(23, .leaf (((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ S)), (27, .leaf ((((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S)), (31, .node [.tooth 7] [(27, .leaf ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S)), (31, .leaf (((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S)), (36, .node [.tooth 4, .tooth 0] [(25, .leaf ((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S)), (36, .leaf ((((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S))])]), (36, .node [.tooth 5] [(25, .node [.tooth 4] [(27, .leaf (((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ S)), (36, .leaf (((((S ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S))]), (27, .leaf ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ S) ⬝ S)), (36, .node [.tooth 4] [(27, .leaf (((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S)), (36, .node [.tooth 7] [(31, .leaf (((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S)), (36, .node [.tooth 1, .tooth 1] [(0, .leaf (((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S)), (36, .node [.tooth 2, .tooth 1] [(27, .leaf ((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S)), (36, .node [.tooth 2, .tooth 3] [(31, .leaf (((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ S)), (36, .leaf ((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S))])])])])])])])])]), (1, .node [.tooth 2] [(27, .node [.tooth 3] [(27, .leaf ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S) ⬝ (S ⬝ S))), (31, .leaf (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S))), (36, .leaf ((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)))]), (31, .node [.tooth 1] [(31, .leaf ((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S))), (36, .node [.tooth 5] [(25, .leaf (((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S))), (36, .leaf ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)))])]), (36, .node [.tooth 4] [(31, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S))), (36, .leaf (((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)))])]), (5, .leaf (((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S))), (12, .leaf (((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S)), (25, .node [.tooth 1] [(12, .leaf ((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S))), (31, .leaf (((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S))), (36, .leaf ((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))) ⬝ (S ⬝ S)))]), (27, .node [.tooth 2] [(27, .leaf ((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)) ⬝ S)), (31, .leaf ((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S))) ⬝ S)), (36, .node [.tooth 3] [(0, .leaf (((((S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S)), (27, .leaf (((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S))])]), (31, .node [.tooth 1] [(12, .leaf ((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S))), (25, .node [.tooth 3] [(31, .node [.tooth 4] [(31, .leaf (((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S))), (36, .leaf (((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))))]), (36, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S))]), (27, .node [.tooth 4] [(10, .leaf ((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S))) ⬝ S)), (31, .node [.tooth 2] [(31, .leaf ((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) ⬝ S)), (36, .leaf ((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S))]), (36, .leaf ((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S))]), (30, .leaf ((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))), (31, .node [.tooth 2] [(27, .node [.tooth 4] [(27, .leaf (((((S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S) ⬝ S)), (31, .node [.tooth 5] [(27, .leaf ((((S ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)), (31, .leaf ((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))) ⬝ S))]), (36, .leaf (((((S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S)) ⬝ S) ⬝ S))]), (31, .node [.tooth 3] [(0, .leaf (((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S)), (31, .node [.tooth 0, .hnf2L] [(23, .leaf (((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S))), (25, .leaf ((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))), (31, .leaf ((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ ((S ⬝ S) ⬝ S))), (33, .leaf ((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S))), (36, .node [.tooth 4] [(31, .leaf ((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S))), (36, .node [.tooth 4, .tooth 0] [(31, .leaf (((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S))), (36, .leaf ((((S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S)) ⬝ S))])])]), (36, .node [.tooth 0, .hnf2R] [(25, .node [.tooth 5] [(31, .leaf ((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S))), (36, .leaf (((S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)))]), (31, .node [.tooth 6] [(31, .leaf (((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))), (36, .leaf ((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))))) ⬝ S))]), (36, .node [.tooth 4] [(31, .node [.tooth 7] [(31, .leaf (((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))))), (36, .leaf (((S ⬝ (S ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)))]), (36, .leaf (((S ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S))) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)))])])]), (36, .node [.tooth 3] [(25, .leaf ((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S)), (31, .node [.tooth 0, .hnf2L] [(25, .leaf ((((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S))), (31, .node [.tooth 4] [(25, .leaf (((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S))), (31, .leaf (((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S))), (36, .node [.tooth 6] [(31, .leaf (((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S))), (36, .node [.tooth 7] [(31, .leaf (((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ (S ⬝ S))), (36, .leaf (((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))))])])]), (32, .leaf ((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ ((S ⬝ S) ⬝ S))), (36, .leaf (((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))))]), (36, .node [.tooth 6] [(25, .leaf ((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S))), (31, .node [.tooth 4] [(31, .node [.tooth 7] [(31, .leaf (((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))), (36, .leaf (((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))))]), (36, .leaf (((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S))]), (36, .node [.tooth 0, .hnf2R] [(12, .leaf ((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)), (31, .leaf (((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))), (36, .node [.tooth 7] [(31, .leaf (((S ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S))), (36, .leaf (((S ⬝ ((S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)))])])])])]), (34, .leaf ((((S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S)), (36, .node [.tooth 2] [(12, .leaf ((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)) ⬝ (S ⬝ S))), (27, .node [.tooth 4] [(27, .leaf (((((S ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S)), (36, .leaf (((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ S))]), (31, .node [.tooth 3] [(25, .leaf (((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))), (31, .node [.tooth 6] [(27, .leaf ((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))) ⬝ S)), (31, .node [.tooth 0, .hnf2L] [(31, .leaf (((S ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S))), (32, .leaf (((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S))), (36, .node [.tooth 4] [(31, .leaf ((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S)), (36, .node [.tooth 7] [(31, .leaf (((S ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S))), (36, .leaf (((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)))])])]), (36, .node [.tooth 5] [(31, .leaf (((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))), (36, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)))])]), (36, .node [.tooth 0, .hnf2R] [(25, .leaf ((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) ⬝ S)), (27, .leaf ((((S ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S)), (31, .leaf ((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S))), (36, .node [.tooth 4] [(1, .leaf (((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S))), (31, .node [.tooth 0, .hnf2L] [(25, .leaf ((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S)), (31, .leaf (((S ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S))), (36, .node [.tooth 6] [(31, .node [.tooth 7] [(31, .leaf (((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))), (36, .leaf (((S ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)))]), (36, .leaf (((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))))])]), (36, .node [.tooth 5] [(31, .leaf ((((S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)), (36, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))))])])])]), (36, .node [.tooth 3] [(12, .leaf ((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) ⬝ (S ⬝ S))), (27, .leaf ((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S))) ⬝ S)), (31, .node [.tooth 0, .hnf2R] [(27, .leaf ((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S)), (30, .leaf ((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ (S ⬝ (S ⬝ S)))), (31, .node [.tooth 4] [(31, .leaf ((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) ⬝ S)), (36, .leaf ((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S))]), (36, .node [.tooth 0, .hnf2L] [(25, .leaf ((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S)), (27, .leaf ((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))) ⬝ S)), (36, .node [.tooth 5] [(2, .leaf (((S ⬝ (((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S))), (36, .leaf ((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)))])])]), (36, .node [.tooth 5] [(1, .leaf ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S))), (25, .leaf ((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ (S ⬝ S))), (31, .leaf (((S ⬝ ((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S))), (36, .node [.tooth 6] [(1, .leaf ((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S))), (10, .leaf ((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S))) ⬝ (S ⬝ S))), (31, .node [.tooth 4] [(0, .leaf ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S)), (31, .node [.tooth 1, .tooth 0] [(27, .leaf ((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S)) ⬝ S)), (36, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))))]), (36, .leaf ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))))]), (36, .node [.tooth 0, .hnf2L] [(30, .leaf ((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S)), (31, .node [.tooth 2, .tooth 1] [(27, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S))) ⬝ S)), (36, .leaf ((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S))]), (36, .node [.tooth 1, .tooth 0] [(12, .leaf ((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ (S ⬝ S))), (27, .leaf ((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S))])])])])])])]), (34, .node [.tooth 3] [(31, .leaf (((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S))), (34, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S))]), (36, .node [.tooth 1] [(0, .node [.tooth 3] [(27, .leaf (((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)) ⬝ S) ⬝ S)), (31, .node [.tooth 2] [(31, .leaf ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S)), (36, .node [.tooth 5] [(34, .leaf (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S)), (36, .leaf ((((S ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S))])]), (36, .node [.tooth 6] [(25, .leaf (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S)), (31, .leaf ((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S)), (36, .node [.tooth 4] [(31, .leaf ((((S ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S)), (36, .node [.tooth 0, .tooth 1] [(0, .leaf (((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ (S ⬝ S))) ⬝ S)), (31, .node [.tooth 0, .tooth 2] [(31, .leaf ((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S)), (36, .leaf ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S) ⬝ S))]), (36, .leaf ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S))])])])]), (1, .node [.tooth 2] [(31, .leaf ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S))), (36, .leaf (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)))]), (2, .leaf (((S ⬝ ((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S))), (12, .node [.tooth 2] [(27, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S))), (36, .leaf (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)))]), (25, .node [.tooth 3] [(25, .node [.tooth 4] [(10, .leaf ((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S))) ⬝ S)), (31, .leaf (((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ S))]), (31, .leaf ((((S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S)), (36, .node [.tooth 2] [(31, .leaf ((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))) ⬝ (S ⬝ S))), (36, .node [.tooth 4] [(31, .leaf ((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S)), (36, .leaf ((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ (S ⬝ S)))])])]), (27, .node [.tooth 2] [(27, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S)), (31, .leaf (((((S ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ (S ⬝ S)) ⬝ S) ⬝ S)), (36, .node [.tooth 3] [(27, .node [.tooth 0, .tooth 1] [(27, .leaf ((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S)), (36, .leaf (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S))]), (36, .leaf ((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) ⬝ S))])]), (30, .node [.tooth 2] [(27, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))), (36, .leaf (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ (S ⬝ S))))]), (31, .node [.tooth 2] [(27, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S))), (31, .node [.tooth 3] [(25, .leaf ((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S))), (27, .leaf (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)), (31, .node [.tooth 6] [(12, .leaf (((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S))), (27, .leaf ((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))) ⬝ S)), (31, .leaf (((S ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)))]), (36, .node [.tooth 4] [(0, .leaf ((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S)), (27, .leaf ((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))))) ⬝ S)), (31, .node [.tooth 5] [(12, .leaf (((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S))), (31, .leaf (((S ⬝ ((S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S)) ⬝ S) ⬝ (S ⬝ S))), (36, .leaf (((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ (S ⬝ S))) ⬝ ((S ⬝ S) ⬝ S)))]), (36, .node [.tooth 5] [(31, .node [.tooth 6] [(31, .leaf (((S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))) ⬝ S) ⬝ (S ⬝ S))), (36, .node [.tooth 7] [(31, .node [.tooth 3, .tooth 0] [(31, .leaf (((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S))), (36, .leaf ((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)))]), (36, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)))])]), (36, .leaf (((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)))])])]), (36, .node [.tooth 3] [(27, .leaf (((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)), (31, .node [.tooth 6] [(27, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)), (31, .node [.tooth 0, .tooth 1] [(31, .leaf (((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ (S ⬝ S)) ⬝ (S ⬝ S))), (36, .leaf (((S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))))) ⬝ S) ⬝ (S ⬝ S)))]), (36, .node [.tooth 5] [(31, .node [.tooth 7] [(31, .leaf (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S))), (36, .leaf (((S ⬝ (S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))))) ⬝ S) ⬝ (S ⬝ S)))]), (36, .leaf ((((S ⬝ (S ⬝ S)) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S))])]), (36, .node [.tooth 4] [(12, .leaf ((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))), (25, .leaf ((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S)), (31, .node [.tooth 6] [(31, .node [.tooth 7] [(31, .leaf ((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S)), (36, .node [.tooth 0, .tooth 1] [(31, .leaf (((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ (S ⬝ S))), (36, .leaf (((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)))])]), (32, .leaf ((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ (S ⬝ S))), (36, .node [.tooth 0, .tooth 0] [(0, .leaf ((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ S) ⬝ S)), (31, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S))), (36, .node [.tooth 5] [(31, .leaf (((S ⬝ (S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S))) ⬝ S) ⬝ (S ⬝ S))), (36, .node [.tooth 7] [(31, .node [.tooth 12] [(31, .leaf ((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S))), (36, .node [.tooth 13] [(31, .leaf (((S ⬝ (S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S))), (36, .leaf (((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)))])]), (36, .leaf (((((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S))])])])]), (36, .node [.tooth 0, .tooth 0] [(25, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S)), (31, .leaf (((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S))), (36, .node [.tooth 6] [(31, .leaf ((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S))), (36, .leaf (((S ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)) ⬝ S) ⬝ (S ⬝ (S ⬝ S))))])])])])]), (34, .leaf ((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S)), (36, .node [.tooth 2] [(0, .node [.tooth 4] [(31, .leaf ((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S)), (36, .node [.tooth 0, .tooth 0] [(0, .leaf ((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S)), (36, .leaf (((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S))])]), (12, .node [.tooth 3] [(31, .leaf ((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)) ⬝ (S ⬝ S))), (36, .leaf (((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ S))]), (23, .leaf ((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S)), (25, .leaf (((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S)), (27, .node [.tooth 3] [(27, .leaf (((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S)), (31, .node [.tooth 5] [(31, .leaf ((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S)) ⬝ S)), (36, .leaf ((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S))]), (36, .node [.tooth 5] [(27, .leaf ((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)), (31, .node [.tooth 6] [(31, .leaf ((((S ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ (S ⬝ S))) ⬝ S)), (36, .leaf ((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) ⬝ S))]), (36, .node [.tooth 4] [(27, .leaf (((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S) ⬝ S)), (36, .leaf ((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S)) ⬝ S))])])]), (31, .node [.tooth 3] [(12, .leaf (((((S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S))), (25, .leaf ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S))), (27, .leaf (((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S)), (36, .node [.tooth 0, .tooth 2] [(25, .leaf ((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S)), (27, .node [.tooth 4] [(31, .leaf (((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))), (36, .leaf ((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))) ⬝ S))]), (31, .node [.tooth 4] [(31, .leaf (((S ⬝ (((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S))), (36, .node [.tooth 5] [(0, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ S) ⬝ S)), (36, .leaf ((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) ⬝ S))])]), (36, .node [.tooth 7] [(25, .leaf ((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S))), (31, .node [.tooth 0, .tooth 1] [(1, .leaf ((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S))), (31, .leaf ((((S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S))]), (36, .node [.tooth 4] [(31, .node [.tooth 0, .tooth 1] [(31, .leaf (((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S))), (36, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S))]), (36, .node [.tooth 6] [(31, .node [.tooth 1, .tooth 0] [(31, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S))), (36, .leaf (((((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S))]), (36, .node [.tooth 3, .tooth 0] [(25, .leaf (((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S)), (36, .leaf (((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)))])])])])])]), (34, .leaf ((((S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S)), (36, .node [.tooth 3] [(0, .leaf ((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S)), (27, .node [.tooth 4] [(25, .leaf ((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S)), (36, .node [.tooth 0, .tooth 1] [(27, .leaf ((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)))) ⬝ S)), (31, .leaf ((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)))) ⬝ S)), (36, .leaf ((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S))])]), (31, .node [.tooth 0, .tooth 0] [(0, .leaf ((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S)), (34, .leaf (((((S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S)), (36, .node [.tooth 6] [(31, .leaf (((S ⬝ (S ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) ⬝ S) ⬝ (S ⬝ S))), (36, .node [.tooth 7] [(31, .leaf ((((((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S)), (36, .leaf (((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)))])])]), (36, .node [.tooth 4] [(12, .node [.tooth 5] [(31, .leaf ((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S))), (36, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)))]), (25, .leaf ((((S ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S)), (27, .node [.tooth 0, .tooth 0] [(0, .leaf (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ S)), (31, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ S)), (36, .leaf (((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S))]), (31, .node [.tooth 0, .tooth 1] [(2, .leaf (((S ⬝ ((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S)) ⬝ S) ⬝ (S ⬝ S))), (27, .leaf ((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) ⬝ S)), (31, .leaf ((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S)), (36, .node [.tooth 1, .tooth 3] [(12, .leaf (((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S))), (27, .leaf ((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S)), (31, .leaf ((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))) ⬝ S)), (36, .node [.tooth 7] [(31, .leaf (((((S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S)), (36, .node [.tooth 0, .tooth 0] [(31, .leaf ((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)))) ⬝ S)), (36, .node [.tooth 0, .tooth 2] [(31, .leaf (((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))), (36, .leaf (((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)))])])])])]), (36, .node [.tooth 0, .tooth 1] [(0, .leaf ((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S)), (25, .leaf ((((S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S))), (27, .leaf (((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)) ⬝ S) ⬝ S)), (31, .node [.tooth 1, .tooth 1] [(27, .leaf ((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S)), (31, .leaf ((((S ⬝ (S ⬝ S)) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ (S ⬝ S)) ⬝ S)), (36, .leaf ((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S))) ⬝ S))]), (36, .node [.tooth 2, .tooth 1] [(1, .leaf ((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))), (25, .leaf (((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S))), (27, .leaf (((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S))), (30, .leaf (((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)))), (31, .node [.tooth 7] [(31, .leaf ((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)))) ⬝ S)), (36, .leaf (((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)))]), (36, .node [.tooth 6] [(4, .leaf (((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))), (25, .leaf (((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)))), (31, .node [.tooth 1, .tooth 0] [(31, .leaf ((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S)), (36, .leaf ((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S))]), (36, .node [.tooth 7] [(12, .leaf ((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S) ⬝ S)), (27, .leaf ((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S))) ⬝ S)), (31, .node [.tooth 5] [(31, .leaf ((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S))), (36, .node [.tooth 2, .tooth 3] [(22, .leaf (((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))), (27, .leaf (((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S))), (31, .node [.tooth 1, .tooth 2] [(31, .leaf (((S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))), (36, .leaf ((((S ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)))])])]), (36, .node [.tooth 5] [(31, .leaf (((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)))), (36, .node [.tooth 1, .tooth 0] [(0, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S)) ⬝ S)), (31, .node [.tooth 2, .tooth 0] [(31, .node [.tooth 3, .tooth 0] [(31, .leaf (((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S))), (36, .node [.tooth 5, .tooth 0] [(31, .leaf (((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S))), (36, .leaf (((S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)))])]), (36, .leaf (((S ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)))]), (36, .node [.tooth 1, .tooth 1] [(27, .node [.tooth 5, .tooth 0] [(31, .leaf (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S))), (36, .leaf (((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)))]), (31, .node [.tooth 3, .tooth 0] [(31, .leaf (((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))), (36, .leaf (((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))))]), (36, .node [.tooth 1, .tooth 2] [(31, .leaf ((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))) ⬝ S)), (36, .node [.tooth 2, .tooth 3] [(31, .node [.tooth 4, .tooth 1] [(31, .leaf (((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S))), (36, .leaf (((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S))]), (36, .node [.tooth 10] [(31, .leaf ((((S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S)), (36, .leaf (((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)))])])])])])])])])])])])])])])]

/-- The 345 canonical `fold = 36` size-`≤ 10` class representatives. -/
def botLe10Reps : List Term := botLe10SepTree.leaves

theorem botLe10Reps_length : botLe10Reps.length = 345 := by decide +kernel

theorem botLe10SepCertB_eq : botLe10SepTree.check = true := by decide +kernel

theorem sepTree_checkChildren_find (p : List BStep) :
    ∀ (rs : List (Nat × SepTree)),
      SepTree.check.checkChildren p rs = true →
      ∀ t ∈ SepTree.leaves.go rs,
        ∃ k' ∈ rs.map Prod.fst, bTreeFold? 25 p t = some k'
  | [], _, _, ht => by simp [SepTree.leaves.go] at ht
  | (k', sub') :: rtl, hrch, t, ht => by
    simp only [SepTree.check.checkChildren, Bool.and_eq_true, List.all_eq_true,
      beq_iff_eq] at hrch
    simp only [SepTree.leaves.go, List.mem_append] at ht
    rcases ht with ht1 | ht2
    · exact ⟨k', List.mem_cons_self .., hrch.1.1 t ht1⟩
    · rcases sepTree_checkChildren_find p rtl hrch.2 t ht2 with ⟨k'', hk'', hfold''⟩
      exact ⟨k'', List.mem_cons_of_mem k' hk'', hfold''⟩

mutual
theorem sepTree_check_pure :
    ∀ (tr : SepTree), tr.check = true → ∀ t ∈ tr.leaves, PureS t
  | .leaf a, h, t, ht => by
    simp only [SepTree.leaves, List.mem_singleton] at ht; subst ht
    exact pureS_of_isPureSB h
  | .node p ch, h, t, ht => by
    simp only [SepTree.check, Bool.and_eq_true] at h
    exact sepTree_checkChildren_pure p ch h.2 t ht

theorem sepTree_checkChildren_pure (p : List BStep) :
    ∀ (cs : List (Nat × SepTree)),
      SepTree.check.checkChildren p cs = true → ∀ t ∈ SepTree.leaves.go cs, PureS t
  | [], _, _, ht => by simp [SepTree.leaves.go] at ht
  | (_, sub) :: rest, h, t, ht => by
    simp only [SepTree.check.checkChildren, Bool.and_eq_true] at h
    simp only [SepTree.leaves.go, List.mem_append] at ht
    rcases ht with ht1 | ht2
    · exact sepTree_check_pure sub h.1.2 t ht1
    · exact sepTree_checkChildren_pure p rest h.2 t ht2
end

mutual
theorem sepTree_check_pairwise :
    ∀ (tr : SepTree), tr.check = true →
      ∀ i j, (hi : i < tr.leaves.length) → (hj : j < tr.leaves.length) → i ≠ j →
        ¬ Convertible tr.leaves[i] tr.leaves[j]
  | .leaf _, _, i, j, hi, hj, hne => by
    simp only [SepTree.leaves, List.length_singleton] at hi hj
    omega
  | .node p ch, h, i, j, hi, hj, hne => by
    simp only [SepTree.check, Bool.and_eq_true] at h
    exact sepTree_checkChildren_pairwise p ch h.1 h.2 i j hi hj hne

theorem sepTree_checkChildren_pairwise (p : List BStep) :
    ∀ (cs : List (Nat × SepTree)),
      allDistinctB (cs.map Prod.fst) = true →
      SepTree.check.checkChildren p cs = true →
      ∀ i j, (hi : i < (SepTree.leaves.go cs).length) →
             (hj : j < (SepTree.leaves.go cs).length) → i ≠ j →
        ¬ Convertible (SepTree.leaves.go cs)[i] (SepTree.leaves.go cs)[j]
  | [], _, _, _, _, hi, _, _ => by simp [SepTree.leaves.go] at hi
  | (k, sub) :: rest, hdist, hch, i, j, hi, hj, hne => by
    simp only [List.map_cons, allDistinctB, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    simp only [SepTree.check.checkChildren, Bool.and_eq_true, List.all_eq_true,
      beq_iff_eq] at hch
    have hlen : (SepTree.leaves.go ((k, sub) :: rest)).length =
        sub.leaves.length + (SepTree.leaves.go rest).length := by
      simp [SepTree.leaves.go]
    cases Nat.lt_or_ge i sub.leaves.length with
    | inl hiL =>
      cases Nat.lt_or_ge j sub.leaves.length with
      | inl hjL =>
        have hgi : (SepTree.leaves.go ((k, sub) :: rest))[i] = sub.leaves[i] := by
          simp only [SepTree.leaves.go]; exact List.getElem_append_left hiL
        have hgj : (SepTree.leaves.go ((k, sub) :: rest))[j] = sub.leaves[j] := by
          simp only [SepTree.leaves.go]; exact List.getElem_append_left hjL
        rw [hgi, hgj]
        exact sepTree_check_pairwise sub hch.1.2 i j hiL hjL hne
      | inr hjR =>
        have hj' : j - sub.leaves.length < (SepTree.leaves.go rest).length := by omega
        have hgi : (SepTree.leaves.go ((k, sub) :: rest))[i] = sub.leaves[i] := by
          simp only [SepTree.leaves.go]; exact List.getElem_append_left hiL
        have hgj : (SepTree.leaves.go ((k, sub) :: rest))[j] =
            (SepTree.leaves.go rest)[j - sub.leaves.length] := by
          simp only [SepTree.leaves.go]; exact List.getElem_append_right hjR
        rw [hgi, hgj]
        intro hconv
        have hfi := hch.1.1 _ (List.getElem_mem hiL)
        rcases sepTree_checkChildren_find p rest hch.2 _ (List.getElem_mem hj') with ⟨k', hk', hfj⟩
        have hpu := sepTree_check_pure sub hch.1.2 _ (List.getElem_mem hiL)
        have hpv := sepTree_checkChildren_pure p rest hch.2 _ (List.getElem_mem hj')
        have heq := bTreeFold?_conv 25 p hpu hpv hconv hfi hfj
        subst heq
        have hcon : (rest.map Prod.fst).contains k = true := List.contains_iff_mem.mpr hk'
        rw [hcon] at hdist; cases hdist.1
    | inr hiR =>
      have hi' : i - sub.leaves.length < (SepTree.leaves.go rest).length := by omega
      cases Nat.lt_or_ge j sub.leaves.length with
      | inl hjL =>
        have hgi : (SepTree.leaves.go ((k, sub) :: rest))[i] =
            (SepTree.leaves.go rest)[i - sub.leaves.length] := by
          simp only [SepTree.leaves.go]; exact List.getElem_append_right hiR
        have hgj : (SepTree.leaves.go ((k, sub) :: rest))[j] = sub.leaves[j] := by
          simp only [SepTree.leaves.go]; exact List.getElem_append_left hjL
        rw [hgi, hgj]
        intro hconv
        have hfj := hch.1.1 _ (List.getElem_mem hjL)
        rcases sepTree_checkChildren_find p rest hch.2 _ (List.getElem_mem hi') with ⟨k', hk', hfi⟩
        have hpu := sepTree_checkChildren_pure p rest hch.2 _ (List.getElem_mem hi')
        have hpv := sepTree_check_pure sub hch.1.2 _ (List.getElem_mem hjL)
        have heq := bTreeFold?_conv 25 p hpu hpv hconv hfi hfj
        subst heq
        have hcon : (rest.map Prod.fst).contains k' = true := List.contains_iff_mem.mpr hk'
        rw [hcon] at hdist; cases hdist.1
      | inr hjR =>
        have hj' : j - sub.leaves.length < (SepTree.leaves.go rest).length := by omega
        have hgi : (SepTree.leaves.go ((k, sub) :: rest))[i] =
            (SepTree.leaves.go rest)[i - sub.leaves.length] := by
          simp only [SepTree.leaves.go]; exact List.getElem_append_right hiR
        have hgj : (SepTree.leaves.go ((k, sub) :: rest))[j] =
            (SepTree.leaves.go rest)[j - sub.leaves.length] := by
          simp only [SepTree.leaves.go]; exact List.getElem_append_right hjR
        rw [hgi, hgj]
        exact sepTree_checkChildren_pairwise p rest hdist.2 hch.2
          (i - sub.leaves.length) (j - sub.leaves.length) hi' hj' (by omega)
end

/-- **All 345 Canonical `fold = 36` Size-`≤ 10` Representatives Are Pairwise Non-Convertible**
(`59,340` pairs certified via `botLe10SepTree`). -/
theorem botLe10_reps_pairwise_not_conv :
    ∀ i j, (hi : i < botLe10Reps.length) → (hj : j < botLe10Reps.length) → i ≠ j →
      ¬ Convertible botLe10Reps[i] botLe10Reps[j] :=
  sepTree_check_pairwise botLe10SepTree botLe10SepCertB_eq

/-! ### Linear One-Pass `WSteps` Chain Certificate for All 892 Terms of Size `≤ 10` -/

/-- All 741 size-10 `fold = 36` closed pure-`S` terms in `termsOfSize 10` order. -/
def bot10List : List Term := (termsOfSize 10).filter fun t => fold t == 36

/-- All 892 `fold = 36` closed pure-`S` terms of size `≤ 10` (`15 + 136 + 741`). -/
def botLe10List : List Term := bot8List ++ bot9List ++ bot10List

/-- Check a chain of `WSteps` joins `cur ↔ next₁ ↔ ... ↔ target`. -/
def convChainB : Term → Term → List (Term × List (List Bool) × List (List Bool)) → Bool
  | cur, target, [] => decide (cur = target)
  | cur, target, (nxt, s1, s2) :: rest =>
    convOfJoinB s1 s2 cur nxt && convChainB nxt target rest

theorem conv_of_convChainB :
    ∀ (ch : List (Term × List (List Bool) × List (List Bool))) {cur target : Term},
      convChainB cur target ch = true → Convertible cur target
  | [], cur, target, h => by
    simp only [convChainB, decide_eq_true_eq] at h
    rw [h]; exact Convertible.refl _
  | (nxt, s1, s2) :: rest, cur, target, h => by
    simp only [convChainB, Bool.and_eq_true] at h
    exact (conv_of_convOfJoinB h.1).trans (conv_of_convChainB rest h.2)

/-- Balanced binary tree for `O(log N)` kernel lookup of `botLe10Reps` (`9` hops instead of `345`). -/
inductive BinTree (α : Type) where
  | empty : BinTree α
  | leaf (v : α) : BinTree α
  | node (szL : Nat) (l r : BinTree α) : BinTree α

def BinTree.ofList : List α → Nat → BinTree α
  | [], _ => .empty
  | [x], _ => .leaf x
  | a :: _, 0 => .leaf a
  | xs, fuel + 1 =>
    let mid := xs.length / 2
    .node mid (BinTree.ofList (xs.take mid) fuel) (BinTree.ofList (xs.drop mid) fuel)

def BinTree.get? : BinTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, 0 => some v
  | .leaf _, _ + 1 => none
  | .node szL l r, i => if i < szL then l.get? i else r.get? (i - szL)

/-- 892 direct `WSteps` chains (`(repLeafIdx, chain)`) for `botLe10List` (`803` total hops). -/
def botLe10Chains : List (Nat × List (Term × List (List Bool) × List (List Bool))) := [
  (112, []),
  (153, []),
  (89, []),
  (112, [((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], [])]),
  (242, []),
  (230, []),
  (242, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], [])]),
  (199, []),
  (89, [(((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false]], [])]),
  (202, []),
  (230, [(((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], [])]),
  (242, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], []), ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], [])]),
  (166, []),
  (202, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false]], [])]),
  (166, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (105, []),
  (131, []),
  (327, []),
  (131, [((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))), [[true]], [])]),
  (99, []),
  (243, []),
  (113, []),
  (114, []),
  (83, []),
  (114, [((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[], [false, false]], [[]])]),
  (99, [(((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)), [[false]], [])]),
  (139, []),
  (139, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[false, false]], [])]),
  (162, []),
  (82, []),
  (224, []),
  (220, []),
  (271, []),
  (220, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false, false]], [])]),
  (217, []),
  (233, []),
  (279, []),
  (233, [((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[], [false, false]], [[]])]),
  (191, []),
  (318, []),
  (82, [(((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (192, []),
  (271, [(((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (220, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false]], []), ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false, false]], [])]),
  (318, [((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false]], [])]),
  (161, []),
  (192, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false]], [])]),
  (161, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (210, []),
  (158, []),
  (152, []),
  (158, [(((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))) ⬝ S), [[false, true, true]], [])]),
  (140, []),
  (282, []),
  (282, [(((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S), [[false, true]], [])]),
  (252, []),
  (231, []),
  (88, []),
  (174, []),
  (88, [(((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S), [[false, true]], [])]),
  (252, [(((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S), [[false, false]], [])]),
  (327, [((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)), [[]], [])]),
  (131, [((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)), [[]], []), ((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))), [[true]], [])]),
  (230, [(((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [], [[false]])]),
  (85, []),
  (246, []),
  (123, []),
  (285, []),
  (17, []),
  (230, [(((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], [[false]])]),
  (85, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false, false]], [])]),
  (113, [((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], [])]),
  (114, [((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], [])]),
  (83, [((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], [])]),
  (114, [((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], []), ((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[], [false, false]], [[]])]),
  (99, [(((((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], []), (((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)), [[false]], [])]),
  (139, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], [])]),
  (139, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], []), ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[false, false]], [])]),
  (242, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [], [[false, false]])]),
  (293, []),
  (95, []),
  (197, []),
  (278, []),
  (278, [((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (195, []),
  (307, []),
  (321, []),
  (172, []),
  (321, [(((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false], [false, false, false]], [[false]])]),
  (95, [((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], [])]),
  (178, []),
  (278, [(((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], []), ((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (178, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (217, [((((S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (233, [((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (279, [((((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (233, [((((S ⬝ (((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[], [false, false]], [[]])]),
  (191, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (318, [((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (82, [(((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (192, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (271, [(((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (220, [(((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false]], []), ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false, false]], [])]),
  (318, [((((((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false]], [])]),
  (161, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (192, [((((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false]], [])]),
  (161, [(((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (282, [(((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S)) ⬝ S), [[false]], []), (((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S), [[false, true]], [])]),
  (295, []),
  (25, []),
  (166, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S), [], [[false, false, false], [false, false]])]),
  (174, [(((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S), [[false]], [])]),
  (88, [(((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S), [[false]], []), (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S), [[false, true]], [])]),
  (202, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [], [[false, false]])]),
  (179, []),
  (11, []),
  (202, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], [[false, false]])]),
  (123, [(((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false]], [])]),
  (17, [(((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false]], [])]),
  (85, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false]], []), ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false, false]], [])]),
  (91, []),
  (264, []),
  (47, []),
  (254, []),
  (40, []),
  (264, [((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (47, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (264, [(((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (195, [(((((S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], [])]),
  (307, [(((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], [])]),
  (321, [(((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], [])]),
  (172, [(((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], [])]),
  (321, [(((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], []), (((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false], [false, false, false]], [[false]])]),
  (95, [((((((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], []), ((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], [])]),
  (178, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], [])]),
  (278, [((((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], []), (((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], []), ((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (178, [(((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], []), (((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (166, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S), [], [[false, false, false]])]),
  (38, []),
  (323, []),
  (11, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S), [[false, false]], [])]),
  (39, []),
  (254, [((((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false]], [])]),
  (40, [((((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false]], [])]),
  (264, [(((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (47, [(((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false]], []), (((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (264, [((((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false]], []), (((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (323, [(((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (26, []),
  (39, [(((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (26, [((((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ S), [[false, false, false, false]], [])]),
  (121, []),
  (107, []),
  (330, []),
  (107, [((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))), [[true, true]], [])]),
  (146, []),
  (320, []),
  (339, []),
  (316, []),
  (266, []),
  (175, []),
  (320, [((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))), [[true]], [])]),
  (316, [((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))), [[true]], [])]),
  (320, [((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S)), [[true, false]], []), ((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))), [[true]], [])]),
  (112, [((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [], [[]])]),
  (97, []),
  (207, []),
  (97, [(((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))), [[true]], [])]),
  (124, []),
  (224, [((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [], [[]])]),
  (344, []),
  (224, [((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[true]], [[]])]),
  (138, []),
  (118, []),
  (315, []),
  (118, [((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))), [[true]], [])]),
  (116, []),
  (148, []),
  (337, []),
  (148, [((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))), [[true]], [])]),
  (120, []),
  (84, []),
  (314, []),
  (84, [((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))), [[true]], [])]),
  (116, [((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))), [[], [false, false]], [[]])]),
  (148, [((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))), [[], [false, false]], [[]])]),
  (337, [((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)), [[], [false, false]], [[]])]),
  (148, [((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)), [[], [false, false]], [[]]), ((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))), [[true]], [])]),
  (112, [((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[false]], [[]])]),
  (97, [(((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))), [[false]], [])]),
  (207, [(((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)), [[false]], [])]),
  (97, [(((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)), [[false]], []), (((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))), [[true]], [])]),
  (168, []),
  (150, []),
  (336, []),
  (150, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))), [[true]], [])]),
  (168, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))), [[false, false]], [])]),
  (150, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))), [[false, false]], [])]),
  (336, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)), [[false, false]], [])]),
  (150, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)), [[false, false]], []), ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))), [[true]], [])]),
  (154, []),
  (98, []),
  (117, []),
  (139, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [], [[false, false], [false]])]),
  (117, [(((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ ((S ⬝ S) ⬝ S)), [[false, true]], [])]),
  (216, []),
  (96, []),
  (103, []),
  (90, []),
  (100, []),
  (103, [(((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)), [[false, false]], [])]),
  (217, [((((S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)), [], [[]])]),
  (332, []),
  (333, []),
  (101, []),
  (333, [((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)), [[], [false, false]], [[]])]),
  (111, []),
  (233, [((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [], [[]])]),
  (236, []),
  (142, []),
  (279, [((((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [], [[]])]),
  (238, []),
  (233, [((((S ⬝ (((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [], [[]]), ((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[], [false, false]], [[]])]),
  (236, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)), [[false, false]], [])]),
  (328, []),
  (104, []),
  (133, []),
  (136, []),
  (133, [((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[], [], [false, false]], [[], []])]),
  (126, []),
  (125, []),
  (137, []),
  (305, []),
  (221, []),
  (245, []),
  (211, []),
  (319, []),
  (73, []),
  (125, [((((S ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[], [false, false]], [[]])]),
  (305, [((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ S))), [[], [false, false]], [[]])]),
  (221, [((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[], [false, false]], [[]])]),
  (125, [((((S ⬝ (((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[], [false, false, false]], [[]]), ((((S ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[], [false, false]], [[]])]),
  (139, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [], [[false, false]])]),
  (117, [(((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)), [[false]], []), (((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ ((S ⬝ S) ⬝ S)), [[false, true]], [])]),
  (204, []),
  (206, []),
  (326, []),
  (76, []),
  (90, [(((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ (S ⬝ S))), [[false]], [])]),
  (100, [(((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)), [[false]], [])]),
  (103, [((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)), [[false]], []), (((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)), [[false, false]], [])]),
  (134, []),
  (205, []),
  (226, []),
  (134, [((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[false, false, false]], [])]),
  (142, [(((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)), [[false]], [])]),
  (279, [((((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false]], [[]])]),
  (238, [(((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)), [[false]], [])]),
  (233, [((((S ⬝ (((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false]], [[]]), ((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[], [false, false]], [[]])]),
  (236, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)), [[false]], []), ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)), [[false, false]], [])]),
  (326, [((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ (S ⬝ S))), [[false, false]], [])]),
  (76, [((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[false, false]], [])]),
  (169, []),
  (263, []),
  (205, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ (S ⬝ S))), [[false, false]], [])]),
  (226, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[false, false]], [])]),
  (134, [(((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[false, false]], []), ((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[false, false, false]], [])]),
  (169, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))), [[false, false, false]], [])]),
  (263, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[false, false, false]], [])]),
  (196, []),
  (77, []),
  (165, []),
  (77, [(((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))) ⬝ (S ⬝ S)), [[false, true, true]], [])]),
  (151, []),
  (291, []),
  (128, []),
  (250, []),
  (291, [(((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)), [[false, true]], [])]),
  (234, []),
  (198, []),
  (75, []),
  (173, []),
  (75, [(((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)), [[false, true]], [])]),
  (234, [(((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ (S ⬝ S)), [[false, false]], [])]),
  (338, []),
  (306, []),
  (271, [(((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [], [[false]])]),
  (276, []),
  (229, []),
  (119, []),
  (313, []),
  (68, []),
  (271, [(((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false, false]], [[false]])]),
  (276, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)), [[false, false]], [])]),
  (334, []),
  (335, []),
  (109, []),
  (335, [((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[], [], [false, false]], [[], []])]),
  (115, []),
  (232, []),
  (145, []),
  (240, []),
  (232, [((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[], [false, false]], [[]])]),
  (220, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [], [[false, false]])]),
  (329, []),
  (143, []),
  (219, []),
  (274, []),
  (274, [((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (308, []),
  (272, []),
  (244, []),
  (164, []),
  (244, [(((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false], [false, false, false]], [[false]])]),
  (143, [((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false, false]], [])]),
  (188, []),
  (274, [(((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false, false]], []), ((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (188, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (227, []),
  (225, []),
  (108, []),
  (225, [((((S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))))) ⬝ S) ⬝ (S ⬝ S)), [[], [], [], [false, false]], [[], [], []])]),
  (147, []),
  (239, []),
  (288, []),
  (237, []),
  (239, [((((S ⬝ (S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)), [[], [], [false, false]], [[], []])]),
  (233, [((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[]], [[], [false, false]])]),
  (341, []),
  (159, []),
  (218, []),
  (268, []),
  (268, [((((S ⬝ (((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[], [false, false, false]], [[]])]),
  (215, []),
  (297, []),
  (290, []),
  (163, []),
  (290, [((((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[], [false], [false, false, false]], [[], [false]])]),
  (159, [((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[], [false, false]], [[]])]),
  (190, []),
  (268, [((((S ⬝ ((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[], [false, false]], [[]]), ((((S ⬝ (((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[], [false, false, false]], [[]])]),
  (190, [((((S ⬝ ((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[], [false, false, false]], [[]])]),
  (128, [(((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (250, [(((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (291, [(((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S)) ⬝ (S ⬝ S)), [[false]], []), (((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)), [[false, true]], [])]),
  (292, []),
  (71, []),
  (214, []),
  (161, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [], [[false, false, false], [false, false]])]),
  (214, [((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[false, false, true]], [])]),
  (173, [(((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (75, [(((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ (S ⬝ S)), [[false]], []), (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)), [[false, true]], [])]),
  (192, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [], [[false, false]])]),
  (189, []),
  (66, []),
  (192, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false]], [[false, false]])]),
  (119, [(((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (68, [(((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (276, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)), [[false]], []), ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)), [[false, false]], [])]),
  (262, []),
  (209, []),
  (70, []),
  (300, []),
  (69, []),
  (209, [((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (70, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (209, [(((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (308, [(((((S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (272, [(((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (244, [(((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (164, [(((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (244, [(((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false]], []), (((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false], [false, false, false]], [[false]])]),
  (143, [((((((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false]], []), ((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false, false]], [])]),
  (188, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (274, [((((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false]], []), (((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false, false]], []), ((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (188, [(((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false]], []), (((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (161, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [], [[false, false, false]])]),
  (214, [((((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false]], []), ((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[false, false, true]], [])]),
  (65, []),
  (325, []),
  (66, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false]], [])]),
  (160, []),
  (67, []),
  (160, [(((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false, false]], [])]),
  (300, [((((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false]], [])]),
  (69, [((((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false]], [])]),
  (209, [(((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (70, [(((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false]], []), (((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (209, [((((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false]], []), (((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (325, [(((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (72, []),
  (67, [(((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (160, [((((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false]], []), (((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false, false]], [])]),
  (72, [((((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false, false]], [])]),
  (106, []),
  (213, []),
  (284, []),
  (213, [(((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))))) ⬝ S), [[false, true, true, true]], [])]),
  (155, []),
  (304, []),
  (283, []),
  (317, []),
  (203, []),
  (79, []),
  (304, [(((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)))) ⬝ S), [[false, true, true]], [])]),
  (317, [(((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)))) ⬝ S), [[false, true, true]], [])]),
  (304, [(((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S))) ⬝ S), [[false, true, true, false]], []), (((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)))) ⬝ S), [[false, true, true]], [])]),
  (282, [(((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S), [], [[false, true]])]),
  (144, []),
  (259, []),
  (91, [((((((S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [], [[false, false], [false], [false, true]])]),
  (132, []),
  (86, []),
  (270, []),
  (324, []),
  (270, [(((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) ⬝ S), [[false, true, false]], [])]),
  (167, []),
  (261, []),
  (255, []),
  (91, [((((((S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [], [[false, false], [false]])]),
  (264, [((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [], [[false, false], [false]])]),
  (324, [(((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S))) ⬝ S), [[false, true]], [])]),
  (270, [(((((S ⬝ S) ⬝ S) ⬝ ((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S), [[false, true]], []), (((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) ⬝ S), [[false, true, false]], [])]),
  (264, [((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, true, false]], [[false, false], [false]])]),
  (340, []),
  (267, []),
  (193, []),
  (267, [(((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))) ⬝ S), [[false, true, true]], [])]),
  (242, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [], [[false, false], [false]])]),
  (293, [(((((S ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [], [[false]])]),
  (293, [(((((S ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, true]], [[false]])]),
  (93, []),
  (302, []),
  (312, []),
  (302, [(((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))) ⬝ S), [[false, true, true]], [])]),
  (87, []),
  (201, []),
  (298, []),
  (256, []),
  (199, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S), [], [[false, false], [false]])]),
  (78, []),
  (201, [(((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S), [[false, true]], [])]),
  (256, [(((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S), [[false, true]], [])]),
  (201, [(((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S)) ⬝ S), [[false, true, false]], []), (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S), [[false, true]], [])]),
  (340, [(((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))) ⬝ S), [[false, false]], [])]),
  (267, [(((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))) ⬝ S), [[false, false]], [])]),
  (193, [(((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S))) ⬝ S), [[false, false]], [])]),
  (267, [(((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ (((S ⬝ S) ⬝ S) ⬝ S))) ⬝ S), [[false, false]], []), (((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))) ⬝ S), [[false, true, true]], [])]),
  (242, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], [[false, false], [false]])]),
  (293, [(((((S ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], [[false]])]),
  (293, [(((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S)) ⬝ S), [[false, false]], []), (((((S ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, true]], [[false]])]),
  (266, [((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)), [[]], [])]),
  (175, [((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)), [[]], [])]),
  (320, [((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S)), [[]], []), ((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))), [[true]], [])]),
  (316, [((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S)), [[]], []), ((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))), [[true]], [])]),
  (320, [((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((((S ⬝ S) ⬝ S) ⬝ S) ⬝ S)), [[]], []), ((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S)), [[true, false]], []), ((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))), [[true]], [])]),
  (127, []),
  (89, [(((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [], [[false]])]),
  (246, [(((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S), [[false, false]], [[false]])]),
  (176, []),
  (197, [(((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [], [[false]])]),
  (275, []),
  (197, [(((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, true]], [[false]])]),
  (310, []),
  (135, []),
  (156, []),
  (170, []),
  (156, [(((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S), [[false, true]], [])]),
  (281, []),
  (16, []),
  (21, []),
  (62, []),
  (21, [(((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S), [[false, true]], [])]),
  (89, [(((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false, false]], [[false]])]),
  (246, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S), [[false, false]], []), (((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S), [[false, false]], [[false]])]),
  (176, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S), [[false, false]], [])]),
  (197, [(((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], [[false]])]),
  (275, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S), [[false, false]], [])]),
  (197, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S), [[false, false]], []), (((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, true]], [[false]])]),
  (89, [((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S), [[false, false, false]], []), (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false, false]], [[false]])]),
  (315, [((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)), [[]], [])]),
  (118, [((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)), [[]], []), ((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))), [[true]], [])]),
  (337, [((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)), [[]], [])]),
  (148, [((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)), [[]], []), ((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))), [[true]], [])]),
  (314, [((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)), [[]], [])]),
  (84, [((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)), [[]], []), ((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))), [[true]], [])]),
  (337, [((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)), [[]], []), ((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)), [[], [false, false]], [[]])]),
  (148, [((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)), [[]], []), ((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)), [[], [false, false]], [[]]), ((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))), [[true]], [])]),
  (207, [(((((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)), [[]], []), (((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)), [[false]], [])]),
  (97, [(((((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)), [[]], []), (((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)), [[false]], []), (((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))), [[true]], [])]),
  (336, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)), [[]], [])]),
  (150, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)), [[]], []), ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))), [[true]], [])]),
  (336, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)), [[]], []), ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)), [[false, false]], [])]),
  (150, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)), [[]], []), ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)), [[false, false]], []), ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))), [[true]], [])]),
  (230, [(((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [], [[false], [false, false]])]),
  (85, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [], [[false, false]])]),
  (258, []),
  (92, []),
  (171, []),
  (223, []),
  (184, []),
  (15, []),
  (195, [(((((S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [], [[false]])]),
  (257, []),
  (307, [(((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [], [[false]])]),
  (48, []),
  (321, [(((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [], [[false]])]),
  (222, []),
  (172, [(((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [], [[false]])]),
  (208, []),
  (321, [(((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [], [[false]]), (((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false], [false, false, false]], [[false]])]),
  (222, [((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (280, []),
  (149, []),
  (248, []),
  (18, []),
  (301, []),
  (20, []),
  (182, []),
  (9, []),
  (301, [(((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S), [[false], [false, false, false]], [[false]])]),
  (20, [(((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false], [false, false, false]], [[false]])]),
  (184, [((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ (S ⬝ S))) ⬝ S), [[false, false]], [])]),
  (15, [((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false, false]], [])]),
  (187, []),
  (23, []),
  (172, [(((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], [[false]])]),
  (208, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false, false]], [])]),
  (321, [(((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], [[false]]), (((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false], [false, false, false]], [[false]])]),
  (222, [(((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false, false]], []), ((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (187, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S), [[false, false, false]], [])]),
  (23, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (104, [((((S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], [])]),
  (133, [((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], [])]),
  (136, [((((S ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], [])]),
  (133, [((((S ⬝ (S ⬝ (((S ⬝ S) ⬝ S) ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], []), ((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[], [], [false, false]], [[], []])]),
  (126, [((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], [])]),
  (125, [((((S ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], [])]),
  (137, [((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], [])]),
  (221, [((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], [])]),
  (211, [((((S ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], [])]),
  (73, [((((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], [])]),
  (125, [((((S ⬝ (((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], []), ((((S ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[], [false, false]], [[]])]),
  (221, [((((S ⬝ (((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], []), ((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[], [false, false]], [[]])]),
  (125, [((((S ⬝ ((((S ⬝ S) ⬝ S) ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], []), ((((S ⬝ (((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[], [false, false, false]], [[]]), ((((S ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[], [false, false]], [[]])]),
  (139, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], [[false, false]])]),
  (117, [(((((S ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], []), (((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)), [[false]], []), (((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ ((S ⬝ S) ⬝ S)), [[false, true]], [])]),
  (206, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], [])]),
  (76, [((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], [])]),
  (100, [(((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], []), (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)), [[false]], [])]),
  (103, [(((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], []), ((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)), [[false]], []), (((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)), [[false, false]], [])]),
  (134, [((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], [])]),
  (226, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], [])]),
  (134, [(((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], []), ((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[false, false, false]], [])]),
  (142, [(((((S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], []), (((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)), [[false]], [])]),
  (238, [(((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], []), (((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)), [[false]], [])]),
  (236, [(((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], []), ((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)), [[false]], []), ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)), [[false, false]], [])]),
  (76, [((((((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], []), ((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[false, false]], [])]),
  (263, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], [])]),
  (226, [((((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], []), ((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[false, false]], [])]),
  (134, [((((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], []), (((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[false, false]], []), ((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[false, false, false]], [])]),
  (263, [(((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[]], []), (((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)), [[false, false, false]], [])]),
  (102, []),
  (311, []),
  (278, [((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [], [[false, false]])]),
  (228, []),
  (278, [((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false, true]], [[false, false]])]),
  (331, []),
  (29, []),
  (253, []),
  (178, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [], [[false, false, false], [false, false]])]),
  (253, [((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S), [[false, false, true]], [])]),
  (110, []),
  (157, []),
  (122, []),
  (181, []),
  (8, []),
  (122, [((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (343, []),
  (46, []),
  (322, []),
  (299, []),
  (322, [(((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false], [false, false, false]], [[false]])]),
  (303, []),
  (74, []),
  (241, []),
  (45, []),
  (249, []),
  (53, []),
  (74, [((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (45, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (74, [(((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (273, []),
  (44, []),
  (286, []),
  (183, []),
  (286, [(((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false], [false], [false, false, false]], [[false], [false]])]),
  (265, []),
  (141, []),
  (247, []),
  (43, []),
  (180, []),
  (55, []),
  (141, [(((((S ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false], [false, false, false]], [[false]])]),
  (43, [(((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false], [false, false, false]], [[false]])]),
  (141, [(((((S ⬝ (((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false], [false, false, false, false]], [[false]]), (((((S ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false], [false, false, false]], [[false]])]),
  (178, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [], [[false, false, false]])]),
  (253, [((((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], []), ((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S), [[false, false, true]], [])]),
  (34, []),
  (64, []),
  (8, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], [])]),
  (122, [(((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], []), ((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (212, []),
  (35, []),
  (212, [(((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false, false]], [])]),
  (249, [((((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], [])]),
  (53, [((((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], [])]),
  (74, [(((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (45, [(((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], []), (((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (74, [((((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], []), (((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (64, [(((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (27, []),
  (35, [(((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (212, [((((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false]], []), (((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false, false]], [])]),
  (27, [((((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false, false]], [])]),
  (227, [((((S ⬝ (S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))))) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (225, [((((S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))))) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (108, [((((S ⬝ (S ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (225, [((((S ⬝ (S ⬝ (S ⬝ (((S ⬝ S) ⬝ S) ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))))) ⬝ S) ⬝ (S ⬝ S)), [[], [], [], [false, false]], [[], [], []])]),
  (147, [((((S ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (239, [((((S ⬝ (S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (288, [((((S ⬝ (S ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (237, [((((S ⬝ (S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (239, [((((S ⬝ (S ⬝ (((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((S ⬝ (S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)), [[], [], [false, false]], [[], []])]),
  (233, [((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[]], [[], [false, false]])]),
  (341, [((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (159, [((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (218, [((((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (268, [((((S ⬝ (((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (268, [((((S ⬝ ((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((S ⬝ (((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[], [false, false, false]], [[]])]),
  (215, [((((S ⬝ ((S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (297, [((((S ⬝ ((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (290, [((((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (163, [((((S ⬝ ((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (290, [((((S ⬝ ((S ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[], [false], [false, false, false]], [[], [false]])]),
  (159, [((((S ⬝ (((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[], [false, false]], [[]])]),
  (190, [((((S ⬝ ((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (268, [((((S ⬝ (((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((S ⬝ ((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[], [false, false]], [[]]), ((((S ⬝ (((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[], [false, false, false]], [[]])]),
  (190, [((((S ⬝ ((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((S ⬝ ((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[], [false, false, false]], [[]])]),
  (128, [(((((S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (250, [(((((S ⬝ (S ⬝ S)) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (291, [(((((S ⬝ (S ⬝ S)) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S)) ⬝ (S ⬝ S)), [[false]], []), (((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)), [[false, true]], [])]),
  (292, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (71, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (214, [((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (161, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], [[false, false, false], [false, false]])]),
  (214, [((((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[false, false, true]], [])]),
  (173, [(((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (75, [(((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ (S ⬝ S)), [[false]], []), (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)), [[false, true]], [])]),
  (192, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], [[false, false]])]),
  (189, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (66, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (192, [(((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false]], [[false, false]])]),
  (119, [(((((S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (68, [(((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (276, [(((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)), [[false]], []), ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)), [[false, false]], [])]),
  (262, [((((((S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (209, [((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (70, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (300, [((((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (69, [((((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (209, [(((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (70, [(((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (209, [((((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (308, [(((((S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (272, [(((((S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (244, [(((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (164, [(((((S ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S))) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (244, [(((((S ⬝ (S ⬝ (((S ⬝ S) ⬝ S) ⬝ S))) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false]], []), (((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false], [false, false, false]], [[false]])]),
  (143, [(((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false]], []), ((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false, false]], [])]),
  (188, [(((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false]], [])]),
  (274, [(((((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false]], []), (((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false, false]], []), ((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (188, [(((((S ⬝ (((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false]], []), (((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (161, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], [[false, false, false]])]),
  (214, [((((((S ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false]], []), ((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)), [[false, false, true]], [])]),
  (65, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (325, [(((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (66, [((((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false]], [])]),
  (160, [(((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (67, [(((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (160, [((((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false, false]], [])]),
  (300, [((((((S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false]], [])]),
  (69, [((((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false]], [])]),
  (209, [((((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (70, [((((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false]], []), (((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (209, [((((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false]], []), (((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (325, [(((((((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (72, [((((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], [])]),
  (67, [(((((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), (((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false]], [])]),
  (160, [(((((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false]], []), (((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false, false]], [])]),
  (72, [((((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[]], []), ((((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)), [[false, false, false, false]], [])]),
  (167, [(((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S)) ⬝ S), [[false]], [])]),
  (261, [(((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S)) ⬝ S), [[false]], [])]),
  (255, [(((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S)) ⬝ S), [[false]], [])]),
  (91, [((((((S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [], [[false, false]])]),
  (264, [((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [], [[false, false]])]),
  (324, [(((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S)) ⬝ S), [[false]], []), (((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S))) ⬝ S), [[false, true]], [])]),
  (270, [(((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S)) ⬝ S), [[false]], []), (((((S ⬝ S) ⬝ S) ⬝ ((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S), [[false, true]], []), (((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) ⬝ S), [[false, true, false]], [])]),
  (264, [(((((S ⬝ S) ⬝ S) ⬝ ((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S)) ⬝ S), [[false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, true, false]], [[false, false], [false]])]),
  (269, []),
  (41, []),
  (24, []),
  (22, []),
  (24, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))) ⬝ S) ⬝ S), [[false, false, true, true]], [])]),
  (28, []),
  (56, []),
  (177, []),
  (309, []),
  (56, [((((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ S), [[false, false, true]], [])]),
  (199, [((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S), [], [[false, false]])]),
  (78, [(((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)) ⬝ S), [[false]], [])]),
  (201, [(((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S)) ⬝ S), [[false]], []), (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S), [[false, true]], [])]),
  (256, [(((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S)) ⬝ S), [[false]], []), (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S), [[false, true]], [])]),
  (201, [(((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((((S ⬝ S) ⬝ S) ⬝ S) ⬝ S)) ⬝ S), [[false]], []), (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S)) ⬝ S), [[false, true, false]], []), (((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S), [[false, true]], [])]),
  (293, [((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S)) ⬝ S), [[false]], []), (((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S)) ⬝ S), [[false, false]], []), (((((S ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, true]], [[false]])]),
  (130, []),
  (50, []),
  (194, []),
  (294, []),
  (42, []),
  (12, []),
  (30, []),
  (12, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ S), [[false, false, true]], [])]),
  (130, [((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (50, [((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (194, [((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (170, [(((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S), [[false]], [])]),
  (156, [(((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S), [[false]], []), (((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S), [[false, true]], [])]),
  (62, [(((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S), [[false]], [])]),
  (21, [(((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S), [[false]], []), (((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S), [[false, true]], [])]),
  (275, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S), [[false]], []), ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S), [[false, false]], [])]),
  (197, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S), [[false]], []), ((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S), [[false, false]], []), (((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, true]], [[false]])]),
  (80, []),
  (287, []),
  (81, []),
  (342, []),
  (254, [((((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [], [[false, false]])]),
  (277, []),
  (40, [((((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [], [[false, false]])]),
  (10, []),
  (49, []),
  (19, []),
  (59, []),
  (3, []),
  (81, [((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (342, [((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (40, [((((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], [[false, false]])]),
  (10, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (81, [(((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S), [[false, false, false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (342, [(((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S), [[false, false, false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (149, [(((((S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false]], [])]),
  (18, [(((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false]], [])]),
  (20, [(((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false]], [])]),
  (9, [(((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false]], [])]),
  (20, [(((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false]], []), (((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false], [false, false, false]], [[false]])]),
  (15, [((((((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false]], []), ((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false, false]], [])]),
  (23, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false]], [])]),
  (208, [((((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false]], []), ((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false, false]], [])]),
  (222, [((((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false]], []), (((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false, false]], []), ((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (23, [(((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false]], []), (((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (94, []),
  (200, []),
  (260, []),
  (129, []),
  (260, [((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false, true]], [])]),
  (47, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [], [[false, false, false]])]),
  (57, []),
  (186, []),
  (14, []),
  (296, []),
  (37, []),
  (54, []),
  (185, []),
  (54, [(((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false, false]], [])]),
  (36, []),
  (61, []),
  (60, []),
  (31, []),
  (60, [((((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false], [false, false, false, false]], [[false, false]])]),
  (129, [((((((S ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (260, [((((((S ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false, true]], [])]),
  (14, [(((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (32, []),
  (185, [(((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (54, [((((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], []), (((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false, false]], [])]),
  (260, [(((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false, false]], []), ((((((S ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false, true]], [])]),
  (32, [((((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false, false]], [])]),
  (260, [((((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false, false, false]], []), (((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false, false]], []), ((((((S ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false, true]], [])]),
  (273, [(((((S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], [])]),
  (44, [(((((S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], [])]),
  (286, [(((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], [])]),
  (183, [(((((S ⬝ (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], [])]),
  (286, [(((((S ⬝ (S ⬝ (((S ⬝ S) ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], []), (((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false], [false], [false, false, false]], [[false], [false]])]),
  (265, [(((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], [])]),
  (141, [(((((S ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], [])]),
  (247, [(((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], [])]),
  (43, [(((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], [])]),
  (180, [(((((S ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], [])]),
  (55, [(((((S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], [])]),
  (141, [(((((S ⬝ (((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], []), (((((S ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false], [false, false, false]], [[false]])]),
  (43, [(((((S ⬝ (((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], []), (((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false], [false, false, false]], [[false]])]),
  (141, [(((((S ⬝ ((((S ⬝ S) ⬝ S) ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], []), (((((S ⬝ (((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false], [false, false, false, false]], [[false]]), (((((S ⬝ ((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false], [false, false, false]], [[false]])]),
  (178, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], [[false, false, false]])]),
  (253, [((((((S ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], []), ((((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], []), ((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S), [[false, false, true]], [])]),
  (34, [(((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], [])]),
  (64, [(((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], [])]),
  (8, [((((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], []), ((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], [])]),
  (122, [((((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], []), (((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], []), ((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (212, [(((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], [])]),
  (35, [(((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], [])]),
  (212, [((((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], []), (((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false, false]], [])]),
  (249, [((((((S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], []), ((((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], [])]),
  (53, [((((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], []), ((((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], [])]),
  (74, [((((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], []), (((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (45, [((((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], []), (((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], []), (((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (74, [((((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], []), ((((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false]], []), (((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (64, [(((((((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], []), (((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (27, [((((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], [])]),
  (35, [(((((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], []), (((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false]], [])]),
  (212, [(((((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], []), ((((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false]], []), (((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false, false]], [])]),
  (27, [((((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false]], []), ((((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S), [[false, false, false, false]], [])]),
  (177, [((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)) ⬝ S) ⬝ S), [[false, false]], [])]),
  (309, [((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)) ⬝ S) ⬝ S), [[false, false]], [])]),
  (56, [((((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S)) ⬝ S) ⬝ S), [[false, false]], []), ((((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ S), [[false, false, true]], [])]),
  (58, []),
  (6, []),
  (235, []),
  (26, [((((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ S), [], [[false, false, false, false], [false, false, false]])]),
  (235, [(((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ S) ⬝ S), [[false, false, false, true]], [])]),
  (30, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ S), [[false, false]], [])]),
  (12, [((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S) ⬝ S), [[false, false]], []), ((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ S), [[false, false, true]], [])]),
  (194, [(((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ S), [[false, false]], []), ((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (39, [(((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S), [], [[false, false, false]])]),
  (33, []),
  (1, []),
  (39, [(((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S), [[false, false, false, false]], [[false, false, false]])]),
  (19, [((((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S), [[false, false]], [])]),
  (3, [((((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S), [[false, false]], [])]),
  (342, [(((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S), [[false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (10, [(((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S), [[false, false]], []), (((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (342, [((((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S), [[false, false]], []), (((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S), [[false, false, false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (13, []),
  (52, []),
  (289, []),
  (5, []),
  (51, []),
  (4, []),
  (52, [(((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S), [[false, false, false, false]], [])]),
  (5, [((((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S), [[false, false, false, false]], [])]),
  (52, [((((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S), [[false, false, false, false, false]], []), (((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S), [[false, false, false, false]], [])]),
  (36, [((((((S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false]], [])]),
  (61, [((((((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false]], [])]),
  (60, [((((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false]], [])]),
  (31, [((((((S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false]], [])]),
  (60, [((((((S ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false]], []), ((((((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false], [false, false, false, false]], [[false, false]])]),
  (129, [(((((((S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (260, [(((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false]], []), ((((((S ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false, true]], [])]),
  (14, [(((((((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false]], []), (((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (32, [((((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false]], [])]),
  (185, [(((((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false]], []), (((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (54, [(((((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false]], []), ((((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], []), (((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false, false]], [])]),
  (260, [((((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false]], []), (((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false, false]], []), ((((((S ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false, true]], [])]),
  (32, [((((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false]], []), ((((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false, false]], [])]),
  (260, [(((((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false]], []), ((((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false, false, false]], []), (((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false, false]], []), ((((((S ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false]], []), ((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ (S ⬝ S)) ⬝ S) ⬝ S), [[false, false, false, true]], [])]),
  (26, [((((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ S), [], [[false, false, false, false]])]),
  (235, [(((((((S ⬝ S) ⬝ S) ⬝ (((S ⬝ S) ⬝ S) ⬝ S)) ⬝ S) ⬝ S) ⬝ S), [[false, false, false]], []), (((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S) ⬝ S) ⬝ S), [[false, false, false, true]], [])]),
  (0, []),
  (63, []),
  (1, [(((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (251, []),
  (2, []),
  (251, [((((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ S), [[false, false, false, false, false]], [])]),
  (51, [(((((((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (4, [(((((((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S), [[false, false, false]], [])]),
  (52, [((((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S), [[false, false, false]], []), (((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S), [[false, false, false, false]], [])]),
  (5, [((((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S), [[false, false, false]], []), ((((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S), [[false, false, false, false]], [])]),
  (52, [(((((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S), [[false, false, false]], []), ((((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S), [[false, false, false, false, false]], []), (((((((S ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S), [[false, false, false, false]], [])]),
  (63, [((((((((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ S), [[false, false, false, false]], [])]),
  (7, []),
  (2, [((((((((S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ S), [[false, false, false, false]], [])]),
  (251, [(((((((((S ⬝ S) ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ S), [[false, false, false, false]], []), ((((((((S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ S), [[false, false, false, false, false]], [])]),
  (7, [(((((((((S ⬝ S) ⬝ S) ⬝ (S ⬝ S)) ⬝ S) ⬝ S) ⬝ S) ⬝ S) ⬝ S), [[false, false, false, false, false]], [])]),
]

def checkChainsB (repTree : BinTree Term) :
    List Term → List (Nat × List (Term × List (List Bool) × List (List Bool))) → Bool
  | [], [] => true
  | t :: ts, (rk, ch) :: cs =>
    match repTree.get? rk with
    | some r => convChainB t r ch && checkChainsB repTree ts cs
    | none => false
  | _, _ => false

def botLe10JoinCertB : Bool :=
  let repTree := BinTree.ofList botLe10Reps 9
  checkChainsB repTree botLe10List botLe10Chains

theorem botLe10JoinCertB_eq : botLe10JoinCertB = true := by decide +kernel

theorem checkChainsB_sound (repTree : BinTree Term)
    (hrep : ∀ rk r, repTree.get? rk = some r → r ∈ botLe10Reps) :
    ∀ (ts : List Term) (cs : List (Nat × List (Term × List (List Bool) × List (List Bool)))),
      checkChainsB repTree ts cs = true →
      ∀ t ∈ ts, ∃ r ∈ botLe10Reps, Convertible t r
  | [], [], _, _, ht => by simp at ht
  | _ :: _, [], h, _, _ => by simp [checkChainsB] at h
  | [], _ :: _, h, _, _ => by simp [checkChainsB] at h
  | a :: ts, (rk, ch) :: cs, h, t, ht => by
    simp only [checkChainsB] at h
    cases hget : repTree.get? rk with
    | none => simp [hget] at h
    | some r =>
      simp only [hget, Bool.and_eq_true] at h
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨r, hrep rk r hget, conv_of_convChainB ch h.1⟩
      · exact checkChainsB_sound repTree hrep ts cs h.2 t ht'

/-- **Complete Exact `=_β`-Convertibility Partition of All 892 `fold = 36` Terms of Size `≤ 10`**:
every closed pure-`S` `fold = 36` term of size `≤ 10` is `=_β`-convertible to a unique canonical
representative among the 345 terms in `botLe10Reps`. -/
theorem botLe10_exact_conv_partition :
    ∀ t ∈ botLe10List,
      ∃ r ∈ botLe10Reps, Convertible t r ∧
        ∀ r' ∈ botLe10Reps, Convertible t r' → r' = r := by
  have hrep_mem : ∀ rk r, (BinTree.ofList botLe10Reps 9).get? rk = some r → r ∈ botLe10Reps := by
    intro rk r hget
    have hlt_all : ∀ (fuel : Nat) (xs : List Term) (k : Nat) (v : Term),
        (BinTree.ofList xs fuel).get? k = some v → v ∈ xs := by
      intro fuel
      induction fuel with
      | zero =>
        intro xs k v h
        cases xs with
        | nil => simp [BinTree.ofList, BinTree.get?] at h
        | cons a tl =>
          cases tl with
          | nil =>
            cases k with
            | zero => simp [BinTree.ofList, BinTree.get?] at h; subst h; exact List.mem_cons_self ..
            | succ _ => simp [BinTree.ofList, BinTree.get?] at h
          | cons b tl' =>
            cases k with
            | zero => simp [BinTree.ofList, BinTree.get?] at h; subst h; exact List.mem_cons_self ..
            | succ _ => simp [BinTree.ofList, BinTree.get?] at h
      | succ f ih =>
        intro xs k v h
        cases xs with
        | nil => simp [BinTree.ofList, BinTree.get?] at h
        | cons a tl =>
          cases tl with
          | nil =>
            cases k with
            | zero => simp [BinTree.ofList, BinTree.get?] at h; subst h; exact List.mem_cons_self ..
            | succ _ => simp [BinTree.ofList, BinTree.get?] at h
          | cons b tl' =>
            simp only [BinTree.ofList, BinTree.get?] at h
            split at h
            · exact List.mem_of_mem_take (ih _ _ _ h)
            · exact List.mem_of_mem_drop (ih _ _ _ h)
    exact hlt_all 9 botLe10Reps rk r hget
  intro t ht
  rcases checkChainsB_sound _ hrep_mem botLe10List botLe10Chains botLe10JoinCertB_eq t ht with
    ⟨r, hr, hconv⟩
  refine ⟨r, hr, hconv, fun r' hr' hconv' => ?_⟩
  rcases List.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
  rcases List.mem_iff_getElem.mp hr' with ⟨j, hj, rfl⟩
  cases Nat.decEq j i with
  | isTrue heq => subst heq; rfl
  | isFalse hne =>
    exact False.elim (botLe10_reps_pairwise_not_conv j i hj hi hne (hconv'.symm.trans hconv))

/-! ## Section 3: All 8 Canonical Dynamical Witnesses (`28/28` Pairs) & Infinite Exponential `≠_β` Family -/

/-- All 8 canonical dynamical `fold = 36` witnesses:
`w8, w12, t13, e10, e11, w10, W8, XT`. -/
def canonDyn8 : List Term :=
  [w8, SDynamics.w12, FireSubgrammar.t13, e10, e11, FireNonCollapsing.w10,
   ClassicOpen.W8, ClassicOpen.XT]

def canonDyn8Paths : List (List BStep) :=
  [[.tooth 0], [.tooth 1], [.tooth 2], [.tooth 3], [.tooth 4],
   [.tooth 0, .tooth 0], [.tooth 1, .tooth 0], [.tooth 0, .hnf2L]]

def bSigsSepB : List (Option Nat) → List (Option Nat) → Bool
  | [], _ => false
  | _, [] => false
  | some a :: as, some b :: bs => if a != b then true else bSigsSepB as bs
  | _ :: as, _ :: bs => bSigsSepB as bs

theorem not_conv_of_bSigsSepB (fuel : Nat) {u v : Term} (hu : PureS u) (hv : PureS v) :
    ∀ (ps : List (List BStep)),
      bSigsSepB (ps.map (bTreeFold? fuel · u)) (ps.map (bTreeFold? fuel · v)) = true →
      ¬ Convertible u v
  | [], h => by simp [bSigsSepB] at h
  | p :: ps, h => by
    simp only [List.map_cons] at h
    cases h1 : bTreeFold? fuel p u with
    | none =>
      simp only [h1, bSigsSepB] at h
      exact not_conv_of_bSigsSepB fuel hu hv ps h
    | some a =>
      cases h2 : bTreeFold? fuel p v with
      | none =>
        simp only [h1, h2, bSigsSepB] at h
        exact not_conv_of_bSigsSepB fuel hu hv ps h
      | some b =>
        simp only [h1, h2, bSigsSepB] at h
        split at h
        · rename_i hne
          intro hconv
          have heq := bTreeFold?_conv fuel p hu hv hconv h1 h2
          simp [heq] at hne
        · exact not_conv_of_bSigsSepB fuel hu hv ps h

def canonDyn8SepCertB : Bool :=
  canonDyn8.all isPureSB &&
  let sigs := canonDyn8.map fun t => canonDyn8Paths.map (bTreeFold? 25 · t)
  let rec go : List (List (Option Nat)) → Bool
    | [] => true
    | s :: rest => rest.all (bSigsSepB s) && go rest
  go sigs

theorem canonDyn8SepCertB_eq : canonDyn8SepCertB = true := by decide +kernel

theorem canonDyn8_pure : ∀ t ∈ canonDyn8, PureS t := by
  have hc := canonDyn8SepCertB_eq
  simp only [canonDyn8SepCertB, Bool.and_eq_true, List.all_eq_true] at hc
  exact fun t ht => pureS_of_isPureSB (hc.1 t ht)

/-- **All 8 Canonical Dynamical `fold = 36` Witnesses Are Pairwise Non-Convertible**
(all `28` distinct pairs among `w8, w12, t13, e10, e11, w10, W8, XT`). -/
theorem canonDyn8_pairwise_not_conv :
    ∀ i j, i < canonDyn8.length → j < canonDyn8.length → i ≠ j →
      ¬ Convertible (canonDyn8.getD i S) (canonDyn8.getD j S) := by
  have hc := canonDyn8SepCertB_eq
  simp only [canonDyn8SepCertB, Bool.and_eq_true] at hc
  have hgo : ∀ (ts : List Term),
      (∀ t ∈ ts, PureS t) →
      canonDyn8SepCertB.go (ts.map fun t => canonDyn8Paths.map (bTreeFold? 25 · t)) = true →
      ∀ i j, i < ts.length → j < ts.length → i < j →
        ¬ Convertible (ts.getD i S) (ts.getD j S) := by
    intro ts
    induction ts with
    | nil => intro _ _ _ _ hi; simp at hi
    | cons a rest ih =>
      intro hpu h i j hi hj hlt
      simp only [List.map_cons, canonDyn8SepCertB.go, Bool.and_eq_true, List.all_eq_true,
        List.mem_map] at h
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          have hj' : j' < rest.length := by simp at hj; omega
          have hsep := h.1 _ ⟨rest[j'], List.getElem_mem hj', rfl⟩
          have ha_eq : (a :: rest).getD 0 S = a := rfl
          have hb_eq : (a :: rest).getD (j' + 1) S = rest[j'] := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
              List.getElem?_eq_getElem hj', Option.getD_some]
          rw [ha_eq, hb_eq]
          exact not_conv_of_bSigsSepB 25 (hpu a (List.mem_cons_self ..))
            (hpu rest[j'] (List.mem_cons_of_mem a (List.getElem_mem hj'))) canonDyn8Paths hsep
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact ih (fun t ht => hpu t (List.mem_cons_of_mem a ht)) h.2 i' j'
            (by simp at hi; omega) (by simp at hj; omega) (by omega)
  have hlt_all := hgo canonDyn8 canonDyn8_pure hc.2
  intro i j hi hj hne
  cases Nat.lt_or_gt_of_ne hne with
  | inl h => exact hlt_all i j hi hj h
  | inr h => intro hc'; exact hlt_all j i hj hi h hc'.symm

/-! ### Infinite Pairwise Non-Convertible Family of Exponential-Doubling Orbits (`infExp`) -/

/-- Infinite parametric family of closed pure-`S` exponential-doubling `fold = 36` terms:
`infExp 0 = e10 ⬝ (S ⬝ S)`, `infExp (k + 1) = infExp k ⬝ S`. -/
def infExp : Nat → Term
  | 0 => e10 ⬝ (S ⬝ S)
  | k + 1 => infExp k ⬝ S

theorem infExp_pure : ∀ k : Nat, PureS (infExp k)
  | 0 => .app e10_pure (.app .S .S)
  | k + 1 => .app (infExp_pure k) .S

theorem infExp_fold : ∀ k : Nat, fold (infExp k) = 36
  | 0 => by
    show HnfS.β (fold e10) (fold (S ⬝ S)) = 36
    rw [e10_fold]; decide
  | k + 1 => by
    show HnfS.β (fold (infExp k)) (fold S) = 36
    rw [infExp_fold k]; decide

theorem infExp_toothFold?_lt : ∀ (k d : Nat), d < k → toothFold? 1 d (infExp k) = some 0
  | 0, d, h => False.elim (Nat.not_lt_zero d h)
  | k + 1, 0, _ => by
    unfold infExp toothFold? firstStable?
    dsimp only
    rw [infExp_fold k]
    rfl
  | k + 1, d + 1, h => by
    unfold infExp toothFold? firstStable?
    dsimp only
    rw [infExp_fold k]
    change toothFold? 1 d (infExp k) = some 0
    exact infExp_toothFold?_lt k d (Nat.lt_of_succ_lt_succ h)

theorem infExp_toothFold?_eq : ∀ (k : Nat), toothFold? 1 k (infExp k) = some 1
  | 0 => by
    unfold infExp toothFold? firstStable?
    dsimp only
    rw [e10_fold]
    rfl
  | k + 1 => by
    unfold infExp toothFold? firstStable?
    dsimp only
    rw [infExp_fold k]
    change toothFold? 1 k (infExp k) = some 1
    exact infExp_toothFold?_eq k

/-- **Infinite Pairwise Non-Convertible Exponential-Doubling Family (`infExp_pairwise_not_conv`)**. -/
theorem infExp_pairwise_not_conv : ∀ m n : Nat, m ≠ n → ¬ Convertible (infExp m) (infExp n) := by
  intro m n hne hconv
  cases Nat.lt_or_gt_of_ne hne with
  | inl hlt =>
    have hm := infExp_toothFold?_eq m
    have hn := infExp_toothFold?_lt n m hlt
    have heq := toothFold?_conv m (infExp_pure m) (infExp_pure n) hconv hm hn
    omega
  | inr hgt =>
    have hn := infExp_toothFold?_eq n
    have hm := infExp_toothFold?_lt m n hgt
    have heq := toothFold?_conv n (infExp_pure m) (infExp_pure n) hconv hm hn
    omega

theorem infExp_orb_spineLen : ∀ (k n : Nat),
    spineLen (orb n (infExp k)) = spineLen (orb n e10) + (k + 1)
  | 0, n => by
    simp only [infExp, SDynamics.orb_app_frozen e10_pure e10_fold (S ⬝ S) (.app .S .S) n, spineLen]
  | k + 1, n => by
    simp only [infExp, SDynamics.orb_app_frozen (infExp_pure k) (infExp_fold k) S .S n, spineLen,
      infExp_orb_spineLen k n]
    omega

/-- Every `infExp k` has the exact same exponential `Δ = +3` spike schedule as `e10`
(`120 * 2^m - 12`). -/
theorem infExp_isSpike3_iff (k n : Nat) :
    isSpike3 (infExp k) n ↔ ∃ m : Nat, n = e10SpikeTime m := by
  have hiff : isSpike3 (infExp k) n ↔ isSpike3 e10 n := by
    simp only [isSpike3, infExp_orb_spineLen]
    constructor <;> (intro h; omega)
  exact hiff.trans (e10_isSpike3_iff n)

/-- Every `infExp k` has a non-periodic spine-length delta sequence. -/
theorem infExp_not_eventually_periodic (k : Nat) :
    ¬ ∃ (N p : Nat), 0 < p ∧
      ∀ n, N ≤ n →
        spineLen (orb (n + p + 1) (infExp k)) - spineLen (orb (n + p) (infExp k)) =
        spineLen (orb (n + 1) (infExp k)) - spineLen (orb n (infExp k)) := by
  intro ⟨N, p, hp, hper⟩
  apply e10_not_eventually_periodic
  refine ⟨N, p, hp, fun n hn => ?_⟩
  have h := hper n hn
  simp only [infExp_orb_spineLen] at h
  omega

end WordProblemBot10
