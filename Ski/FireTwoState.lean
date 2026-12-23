import Ski.FireUnbounded
import Ski.A6Close
open Term

/-!
# Left-Only Automaton Bounds & Two-State `TreeAut` Classification for `Univwild.Fire`

This module advances the unbounded-depth `Univwild.Fire` impossibility frontier beyond
`Ski.FireDecidable` (#195) and `Ski.FireUnbounded` (#196):

1. **General Left-Only `TreeAut` Impossibility (Arbitrary State Count `A.N`)**:
   * For any `IsLeftOnly A` (`∀ x y₁ y₂, A.app x y₁ = A.app x y₂`), `A.eval t = iterL A (spineLen t) A.qS`
     on all `PureS t`.
   * **`no_package_of_left_only_period_1`**: no left-only `TreeAut` whose output sequence
     `k ↦ A.out (iterL A k A.qS)` is eventually constant can witness pure-`S` universality.
   * **`no_package_of_left_only_period_2`**: no left-only `TreeAut` of ANY finite size `A.N` whose
     output sequence is eventually period-2 (`∀ k ≥ μ, out (k + 2) = out k`) can witness pure-`S`
     universality (using `reach_bot_depth μ` + `spine_len_parity_both` + `botDepthAut μ`).

2. **General `FirstStable` Root-Step & Absorbing Right-Reset Collapse**:
   * **`max_bot_strip`** + **`first_stable_root_of_bot`**: every `PureS t` with `fold t = 36`
     strips to `t = apps g M` with `depth36(g) = 0`, and `g` reaches a `FirstStable` root-step
     `Steps g (S ⬝ a ⬝ b ⬝ c)` with `fold (a ⬝ c) = 36` (via `A6Close.firstStable_root_step`).
   * **`absorbing_reset_collapses`**: for ANY `TreeAut α` `A` with an absorbing right-reset state
     `r` (`∀ q, A.app q r = r`), any `PureS (p ⬝ w)` with `fold (p ⬝ w) = 36` and `A.eval w = r`
     head-reduces to `f' ⬝ w'` with `fold f' = 36` and `A.eval w' = r` (forcing `OutConst A [w']`).

3. **Two-State `TreeAut` Classification (`A.N ≤ 2`, All 16 Normalized Tables)**:
   * Normalizing any `A : TreeAut α` with `A.N ≤ 2` (by mapping `A.qS ↦ false`, `other ↦ true`)
     yields a 4-bit boolean table `(t00, t01, t10, t11)`:
     - **11 / 16 tables unconditionally ruled out for both targets** (`no_package_of_two_state_11`):
       8 trivial (`t00 = false`), 1 `S`-model `(T,T,T,T)`, 1 right-only `(T,F,T,F)`,
       and 1 `spineLen % 2` `(T,T,F,F)`.
     - **`IMP2` `(T,F,T,T)` target-`true` unconditionally ruled out** (`imp2_hits_true_in_one_step`,
       `no_package_of_two_state_imp2_target_true`): every non-HNF closed pure-`S` term hits state
       `true` by step 1, leaving zero eternal `fold = 36` terms (closing 23/32 `(table, target)`
       pairs unconditionally!).
     - **`IMP1` `(T,T,F,T)` absorbing-reset collapse**: any `fold (p ⬝ w) = 36` with `eval w = true`
       must collapse to `OutConst` (`absorbing_reset_collapses`), and no uncollapsed eternal
       `fold = 36` orbit of `IMP1`, `NOR`, or `NAND` can take a `FirstStable` root-step with
       `fold a ≠ 36`.
-/

namespace FireTwoState
open HnfS HnfSound Conv Ncfp Univwild Requote FireSemidec FireDecidable FireUnbounded
open HeadRec (apps apps_snoc steps_apps)
open ParityStack (Hd)

/-! ## Section 1: General Left-Only `TreeAut` Impossibility (Any `A.N`) -/

/-- A `TreeAut` is left-only when `A.app x y` is independent of the right child `y`. -/
def IsLeftOnly {α : Type} (A : TreeAut α) : Prop :=
  ∀ x y₁ y₂ : Fin A.N, A.app x y₁ = A.app x y₂

/-- `k`-fold left-application of `A.app · A.qS`. -/
def iterL {α : Type} (A : TreeAut α) : Nat → Fin A.N → Fin A.N
  | 0, q => q
  | k + 1, q => A.app (iterL A k q) A.qS

theorem eval_left_only {α : Type} {A : TreeAut α} (hL : IsLeftOnly A) :
    ∀ {t : Term}, PureS t → A.eval t = iterL A (spineLen t) A.qS := by
  intro t ht
  induction t with
  | S => rfl
  | K => exact absurd ht PureS.not_K
  | I => exact absurd ht PureS.not_I
  | app f x ihf _ =>
    show A.app (A.eval f) (A.eval x) = A.app (iterL A (spineLen f) A.qS) A.qS
    rw [ihf ht.app_inv.1]
    exact hL _ (A.eval x) A.qS

theorem iterL_add {α : Type} (A : TreeAut α) (m n : Nat) (q : Fin A.N) :
    iterL A (m + n) q = iterL A n (iterL A m q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show iterL A ((m + n) + 1) q = A.app (iterL A n (iterL A m q)) A.qS
    rw [← ih]; rfl

theorem actL_left_only {α : Type} {A : TreeAut α} (hL : IsLeftOnly A) :
    ∀ (L : List Term) (q : Fin A.N), actL A L q = iterL A L.length q := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons w L ih =>
    intro q
    show actL A L (A.app q (A.eval w)) = iterL A (L.length + 1) q
    rw [ih, hL q (A.eval w) A.qS]
    have e : L.length + 1 = 1 + L.length := Nat.add_comm _ _
    rw [e, iterL_add]
    rfl

theorem out_period2_eq {α : Type} (f : Nat → α) (μ : Nat)
    (hper : ∀ k, μ ≤ k → f (k + 2) = f k) :
    ∀ k, μ ≤ k → f k = if (k - μ) % 2 = 0 then f μ else f (μ + 1) := by
  have key : ∀ d : Nat, f (μ + d) = if d % 2 = 0 then f μ else f (μ + 1) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      rcases d with _ | _ | d'
      · simp
      · simp
      · have h1 : f (μ + (d' + 2)) = f (μ + d') := hper (μ + d') (Nat.le_add_right μ d')
        rw [h1, ih d' (by omega)]
        have hmod : (d' + 2) % 2 = d' % 2 := by omega
        rw [hmod]
  intro k hk
  have ek : k = μ + (k - μ) := (Nat.add_sub_of_le hk).symm
  conv => lhs; rw [ek]
  exact key (k - μ)

/-- **Left-Only Period-2 Impossibility (Arbitrary State Count `A.N`)**:
No left-only `TreeAut` whose output sequence `k ↦ A.out (iterL A k A.qS)` is eventually
period-2 (`∀ k ≥ μ, out (k + 2) = out k`) can witness pure-`S` universality. -/
theorem no_package_of_left_only_period_2 {α : Type} [DecidableEq α] (A : TreeAut α) (a : α)
    (hL : IsLeftOnly A) (μ : Nat)
    (hper : ∀ k, μ ≤ k → A.out (iterL A (k + 2) A.qS) = A.out (iterL A k A.qS)) :
    ¬ ∃ p : Package α, p.aut = A ∧ p.a = a ∧ p.Witnesses := by
  rintro ⟨p, hA, ha, hw⟩
  by_cases hhit : A.out (iterL A μ A.qS) = a ∨ A.out (iterL A (μ + 1) A.qS) = a
  · -- Every fold=36 term fires (contradicting witnesses_needs_bot_eternal)!
    obtain ⟨t, ht, h36, het⟩ := witnesses_needs_bot_eternal hw
    obtain ⟨K, f, L, hK, _, _, hlen, hfrz⟩ := reach_bot_depth μ ht h36
    have hpK : PureS (orb K t) := orb_pure ht K
    have h36K : fold (orb K t) = 36 := (InfNF.steps_fold ht (orb_to_steps ht K)).trans h36
    obtain ⟨⟨m0, hm0⟩, ⟨m1, hm1⟩⟩ := spine_len_parity_both (tsize (orb K t)) (Nat.le_refl _) hpK h36K
    have hge : ∀ m, μ ≤ spineLen (orb m (orb K t)) := by
      intro m
      obtain ⟨g, eg, _⟩ := hfrz (K + m) (Nat.le_add_right K m)
      rw [orb_add] at eg
      rw [eg, spineLen_apps]
      omega
    have hge0 := hge m0
    have hge1 := hge m1
    rcases Nat.mod_two_eq_zero_or_one μ with hμ | hμ
    · rcases hhit with h0 | h1
      · apply het; rw [fire_iff]
        refine ⟨K + m0, ?_⟩
        show p.aut.out (p.aut.eval (orb (K + m0) t)) = p.a
        rw [hA, ha, orb_add, eval_left_only hL (orb_pure hpK m0)]
        rw [out_period2_eq (fun k => A.out (iterL A k A.qS)) μ hper _ hge0]
        rw [if_pos (by omega)]; exact h0
      · apply het; rw [fire_iff]
        refine ⟨K + m1, ?_⟩
        show p.aut.out (p.aut.eval (orb (K + m1) t)) = p.a
        rw [hA, ha, orb_add, eval_left_only hL (orb_pure hpK m1)]
        rw [out_period2_eq (fun k => A.out (iterL A k A.qS)) μ hper _ hge1]
        rw [if_neg (by omega)]; exact h1
    · rcases hhit with h0 | h1
      · apply het; rw [fire_iff]
        refine ⟨K + m1, ?_⟩
        show p.aut.out (p.aut.eval (orb (K + m1) t)) = p.a
        rw [hA, ha, orb_add, eval_left_only hL (orb_pure hpK m1)]
        rw [out_period2_eq (fun k => A.out (iterL A k A.qS)) μ hper _ hge1]
        rw [if_pos (by omega)]; exact h0
      · apply het; rw [fire_iff]
        refine ⟨K + m0, ?_⟩
        show p.aut.out (p.aut.eval (orb (K + m0) t)) = p.a
        rw [hA, ha, orb_add, eval_left_only hL (orb_pure hpK m0)]
        rw [out_period2_eq (fun k => A.out (iterL A k A.qS)) μ hper _ hge0]
        rw [if_neg (by omega)]; exact h1
  · -- Neither cycle state equals `a`, so `stopAut μ` certifies every eternal PureS term!
    have hne0 : A.out (iterL A μ A.qS) ≠ a := fun h => hhit (.inl h)
    have hne1 : A.out (iterL A (μ + 1) A.qS) ≠ a := fun h => hhit (.inr h)
    have hsound : SoundCert A.obs a (Cert A a (stopAut μ)) := by
      refine ⟨cert_semidec A a (stopAut μ), ?_⟩
      rintro t ⟨K, hBK, hAK⟩ hf
      rw [fire_iff] at hf
      obtain ⟨n, hn⟩ := hf
      rcases Nat.lt_or_ge K n with hgt | hle
      · have eorb : orb n t = orb (n - K) (orb K t) := by
          rw [← orb_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
        rw [stopAut, orAut_obs, Bool.or_eq_true] at hBK
        rcases hBK with hhnf | hbot
        · obtain ⟨_, hH⟩ := (pureHnfAut_iff _).mp hhnf
          rw [eorb, orb_const_of_hnf hH] at hn
          exact hAK K (Nat.le_refl K) hn
        · obtain ⟨hpK, f, L, eK, hf36, hlen⟩ := botDepthAut_sound μ _ hbot
          rw [eK] at hpK
          obtain ⟨g', eg', _, _, _⟩ :=
            steps_bot_apps L.length L (Nat.le_refl _) hpK hf36 (orb_to_steps hpK (n - K))
          have hpn : PureS (orb n t) := by
            rw [eorb, eK]; exact orb_pure hpK (n - K)
          have hsp : μ ≤ spineLen (orb n t) := by
            rw [eorb, eK, eg', spineLen_apps]; omega
          have heval : A.obs (orb n t) =
              if (spineLen (orb n t) - μ) % 2 = 0 then A.out (iterL A μ A.qS)
              else A.out (iterL A (μ + 1) A.qS) := by
            show A.out (A.eval (orb n t)) = _
            rw [eval_left_only hL hpn]
            exact out_period2_eq (fun k => A.out (iterL A k A.qS)) μ hper _ hsp
          rw [heval] at hn
          split at hn
          · exact hne0 hn
          · exact hne1 hn
      · exact hAK n hle hn
    have hcomp : ∀ t, PureS t → Eternal A.obs a t → Cert A a (stopAut μ) t := by
      intro t ht het
      rcases Nat.decEq (fold t) 36 with hne | h36
      · obtain ⟨K, H, hK, hH, _, _⟩ := fire_bounded_of_hnf A.obs ht hne
        refine ⟨K, ?_, fun n _ hfire => het ((fire_iff A.obs a t).mpr ⟨n, hfire⟩)⟩
        rw [stopAut, orAut_obs, Bool.or_eq_true]
        exact .inl ((pureHnfAut_iff _).mpr ⟨orb_pure ht K, (orb_of_hd hK).symm ▸ hH⟩)
      · obtain ⟨K, f, L, hK, _, hf36, hlen, _⟩ := reach_bot_depth μ ht h36
        refine ⟨K, ?_, fun n _ hfire => het ((fire_iff A.obs a t).mpr ⟨n, hfire⟩)⟩
        rw [stopAut, orAut_obs, Bool.or_eq_true]
        right
        have eK := orb_of_hd hK
        have hpK := orb_pure ht K
        rw [eK] at hpK ⊢
        exact botDepthAut_complete μ L hpK hf36 (by omega)
    exact not_universal_of_certifiable A.obs a hsound hcomp
      ⟨p, by show p.aut.obs = A.obs; rw [hA], ha, hw⟩

/-- **Left-Only Period-1 (Eventually Constant) Impossibility (Arbitrary State Count `A.N`)**. -/
theorem no_package_of_left_only_period_1 {α : Type} [DecidableEq α] (A : TreeAut α) (a : α)
    (hL : IsLeftOnly A) (μ : Nat)
    (hconst : ∀ k, μ ≤ k → A.out (iterL A k A.qS) = A.out (iterL A μ A.qS)) :
    ¬ ∃ p : Package α, p.aut = A ∧ p.a = a ∧ p.Witnesses :=
  no_package_of_left_only_period_2 A a hL μ (fun k hk =>
    (hconst (k + 2) (by omega)).trans (hconst k hk).symm)

/-! ## Section 2: General `FirstStable` Root-Step & Absorbing Right-Reset Collapse -/

/-- Strip the maximal `fold = 36` right-argument suffix from any `PureS t` with `fold t = 36`. -/
theorem max_bot_strip : ∀ t : Term, PureS t → fold t = 36 →
    ∃ g M, t = apps g M ∧ PureS g ∧ fold g = 36 ∧ (∀ g' w', g = g' ⬝ w' → fold g' ≠ 36) := by
  intro t ht h36
  induction t with
  | S => simp [fold] at h36
  | K => exact absurd ht PureS.not_K
  | I => exact absurd ht PureS.not_I
  | app f x ihf _ =>
    rcases Nat.decEq (fold f) 36 with hne | hf36
    · refine ⟨f ⬝ x, [], rfl, ht, h36, ?_⟩
      intro g' w' e
      injection e with e1 _; subst e1; exact hne
    · obtain ⟨g, M, ef, hpg, hg36, hmax⟩ := ihf ht.app_inv.1 hf36
      exact ⟨g, M ++ [x], by rw [apps_snoc, ef], hpg, hg36, hmax⟩

/-- Every `PureS g` with `fold g = 36` and no `fold = 36` left child reaches a `FirstStable`
root-step `S ⬝ a ⬝ b ⬝ c` with `fold (a ⬝ c) = 36`. -/
theorem first_stable_root_of_bot {g : Term} (hg : PureS g) (hg36 : fold g = 36)
    (hmax : ∀ g' w', g = g' ⬝ w' → fold g' ≠ 36) :
    ∃ a b c, PureS a ∧ PureS b ∧ PureS c ∧ Steps g (S ⬝ a ⬝ b ⬝ c) ∧ fold (a ⬝ c) = 36 := by
  obtain ⟨T, hsT, hT⟩ := Conv.reach_frame hg
  rcases hT with hH | ⟨f, w, eT, hf36⟩
  · exact absurd ((InfNF.steps_fold hg hsT).trans hg36) (fold_hnf (InfNF.steps_pure hg hsT) hH)
  · rw [eT] at hsT
    obtain ⟨f₀, hFS, _⟩ := Conv.first_stable hg hsT hf36
    have hne : g ≠ f₀ ⬝ w := fun e => hmax f₀ w e hFS.2.1
    obtain ⟨a, b, c, hsS, ef₀, _⟩ := A6Close.firstStable_root_step hg hFS hne
    have hpS := InfNF.steps_pure hg hsS
    have hf₀36 : fold (a ⬝ c) = 36 := ef₀ ▸ hFS.2.1
    exact ⟨a, b, c, hpS.app_inv.1.app_inv.1.app_inv.2, hpS.app_inv.1.app_inv.2,
      hpS.app_inv.2, hsS, hf₀36⟩

/-- If `PureS f`, `fold f ≠ 36`, and `fold (f ⬝ c) = 36`, then `f` head-reduces to an `HNF2`
term `S ⬝ x ⬝ y`. -/
theorem hnf2_of_app_bot {f c : Term} (hf : PureS f) (hc : PureS c)
    (hfne : fold f ≠ 36) (hfc36 : fold (f ⬝ c) = 36) :
    ∃ x y, PureS x ∧ PureS y ∧ Steps f (S ⬝ x ⬝ y) := by
  obtain ⟨H, hsH, hT⟩ := Conv.reach_frame hf
  have hH : IsHnf H := by
    rcases hT with hH | ⟨f₁, w₁, rfl, hf₁36⟩
    · exact hH
    · have h1 := InfNF.steps_fold hf hsH
      have h2 := Full.fold_frame (InfNF.steps_pure hf hsH).app_inv.2 hf₁36
      exact absurd (h1.symm.trans h2) hfne
  have hpH := InfNF.steps_pure hf hsH
  have hHc36 : fold (H ⬝ c) = 36 := by
    have hs := steps_apps [c] hsH
    exact (InfNF.steps_fold (.app hf hc) hs).trans hfc36
  rcases hH with rfl | ⟨x, rfl⟩ | ⟨x, y, rfl⟩
  · exact absurd hHc36 (fold_hnf (.app .S hc) (.inr (.inl ⟨c, rfl⟩)))
  · exact absurd hHc36 (fold_hnf (.app hpH hc) (.inr (.inr ⟨x, c, rfl⟩)))
  · exact ⟨x, y, hpH.app_inv.1.app_inv.2, hpH.app_inv.2, hsH⟩

/-- **Absorbing Right-Reset Collapse Theorem (Any `TreeAut α`)**:
If `r : Fin A.N` is an absorbing right-reset state (`∀ q, A.app q r = r`), then any `PureS (p ⬝ w)`
with `fold (p ⬝ w) = 36` and `A.eval w = r` head-reduces to `f' ⬝ w'` with `fold f' = 36` and
`A.eval w' = r` (giving `OutConst A [w']`!). -/
theorem absorbing_reset_collapses_aux {α : Type} (A : TreeAut α) (r : Fin A.N)
    (habs : ∀ q : Fin A.N, A.app q r = r) :
    ∀ {u v : Term}, Steps u v → PureS u →
      (∃ f₀ w₀, v = f₀ ⬝ w₀ ∧ fold f₀ = 36) →
      (∃ p w, u = p ⬝ w ∧ A.eval w = r) →
      ∃ f' w', Steps u (f' ⬝ w') ∧ fold f' = 36 ∧ A.eval w' = r := by
  intro u v h
  induction h with
  | refl u =>
    intro _ ⟨f₀, w₀, e1, hf₀36⟩ ⟨p, w, e2, hwr⟩
    subst e1
    injection e2 with ef ew
    subst ef ew
    exact ⟨f₀, w₀, .refl _, hf₀36, hwr⟩
  | @step u u₁ v s rest ih =>
    intro hu hv ⟨p, w, eu, hwr⟩
    subst eu
    rcases Nat.decEq (fold p) 36 with hpne | hp36
    · have hu₁ : PureS u₁ := (wstep_pure s.weak hu).1
      cases s with
      | S x y _ =>
        have hyw : A.eval (y ⬝ w) = r := by
          show A.app (A.eval y) (A.eval w) = r
          rw [hwr]; exact habs _
        obtain ⟨f', w', hs', hf'36, hw'r⟩ := ih hu₁ hv ⟨x ⬝ w, y ⬝ w, rfl, hyw⟩
        exact ⟨f', w', .step (.S x y w) hs', hf'36, hw'r⟩
      | K _ _ => exact absurd hu.app_inv.1.app_inv.1 PureS.not_K
      | I _ => exact absurd hu.app_inv.1 PureS.not_I
      | left _ sp =>
        obtain ⟨f', w', hs', hf'36, hw'r⟩ := ih hu₁ hv ⟨_, w, rfl, hwr⟩
        exact ⟨f', w', .step (.left _ sp) hs', hf'36, hw'r⟩
    · exact ⟨p, w, .refl _, hp36, hwr⟩

theorem absorbing_reset_collapses {α : Type} (A : TreeAut α) (r : Fin A.N)
    (habs : ∀ q : Fin A.N, A.app q r = r) {p w : Term}
    (hpw : PureS (p ⬝ w)) (hpw36 : fold (p ⬝ w) = 36) (hwr : A.eval w = r) :
    ∃ f' w', Steps (p ⬝ w) (f' ⬝ w') ∧ fold f' = 36 ∧ A.eval w' = r := by
  obtain ⟨T, hsT, hT⟩ := Conv.reach_frame hpw
  rcases hT with hH | ⟨f₀, w₀, eT, hf₀36⟩
  · exact absurd ((InfNF.steps_fold hpw hsT).trans hpw36) (fold_hnf (InfNF.steps_pure hpw hsT) hH)
  · exact absorbing_reset_collapses_aux A r habs hsT hpw ⟨f₀, w₀, eT, hf₀36⟩ ⟨p, w, rfl, hwr⟩

/-! ## Section 3: Two-State `TreeAut` Normalization & 11/16 + `IMP2`-True (23/32) Classification -/

/-- Boolean 4-bit table `(t00, t01, t10, t11)` evaluating closed pure-`S` terms with `qS = false`. -/
def evalTab (t00 t01 t10 t11 : Bool) : Term → Bool
  | .S => false
  | .K => false
  | .I => false
  | .app f x =>
    match evalTab t00 t01 t10 t11 f, evalTab t00 t01 t10 t11 x with
    | false, false => t00
    | false, true  => t01
    | true,  false => t10
    | true,  true  => t11

theorem evalTab_app (t00 t01 t10 t11 : Bool) (f x : Term) :
    evalTab t00 t01 t10 t11 (f ⬝ x) =
    match evalTab t00 t01 t10 t11 f, evalTab t00 t01 t10 t11 x with
    | false, false => t00
    | false, true  => t01
    | true,  false => t10
    | true,  true  => t11 := rfl

/-- For any 2-state `A : TreeAut α` (`A.N = 2`), the other state `other2 A ≠ A.qS`. -/
def other2 {α : Type} (A : TreeAut α) (hN : A.N = 2) : Fin A.N :=
  ⟨1 - A.qS.val, by have := A.qS.isLt; omega⟩

theorem other2_ne {α : Type} (A : TreeAut α) (hN : A.N = 2) : other2 A hN ≠ A.qS := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [other2] at hv
  have := A.qS.isLt
  omega

theorem fin2_cases {α : Type} (A : TreeAut α) (hN : A.N = 2) (q : Fin A.N) :
    q = A.qS ∨ q = other2 A hN := by
  have h1 := q.isLt
  have h2 := A.qS.isLt
  rcases Nat.decEq q.val A.qS.val with hne | heq
  · right; apply Fin.ext; dsimp only [other2]; omega
  · left; exact Fin.ext heq

/-- Normalized boolean application of a 2-state `TreeAut α` (`false ↦ A.qS`, `true ↦ other2`). -/
def normBit {α : Type} (A : TreeAut α) (hN : A.N = 2) (b₁ b₂ : Bool) : Bool :=
  let q₁ := if b₁ then other2 A hN else A.qS
  let q₂ := if b₂ then other2 A hN else A.qS
  decide (A.app q₁ q₂ ≠ A.qS)

theorem normBit_spec {α : Type} (A : TreeAut α) (hN : A.N = 2) (b₁ b₂ : Bool) :
    A.app (if b₁ then other2 A hN else A.qS) (if b₂ then other2 A hN else A.qS) =
    if normBit A hN b₁ b₂ then other2 A hN else A.qS := by
  rcases fin2_cases A hN (A.app (if b₁ then other2 A hN else A.qS)
                                (if b₂ then other2 A hN else A.qS)) with h0 | h1
  · have hb : normBit A hN b₁ b₂ = false := by
      dsimp only [normBit]; rw [h0]; exact decide_eq_false (fun h => h rfl)
    rw [h0, hb]; rfl
  · have hb : normBit A hN b₁ b₂ = true := by
      dsimp only [normBit]; rw [h1]; exact decide_eq_true (other2_ne A hN)
    rw [h1, hb]; rfl

theorem eval_eq_normTab {α : Type} (A : TreeAut α) (hN : A.N = 2) :
    ∀ {t : Term}, PureS t →
      A.eval t = if evalTab (normBit A hN false false) (normBit A hN false true)
                            (normBit A hN true false) (normBit A hN true true) t
                 then other2 A hN else A.qS := by
  intro t ht
  induction t with
  | S => rfl
  | K => exact absurd ht PureS.not_K
  | I => exact absurd ht PureS.not_I
  | app f x ihf ihx =>
    have hf := ihf ht.app_inv.1
    have hx := ihx ht.app_inv.2
    show A.app (A.eval f) (A.eval x) = _
    rw [hf, hx, evalTab_app]
    rcases Bool.eq_false_or_eq_true (evalTab (normBit A hN false false) (normBit A hN false true)
        (normBit A hN true false) (normBit A hN true true) f) with hfb | hfb <;>
    rcases Bool.eq_false_or_eq_true (evalTab (normBit A hN false false) (normBit A hN false true)
        (normBit A hN true false) (normBit A hN true true) x) with hxb | hxb <;>
    (rw [hfb, hxb]; exact normBit_spec A hN _ _)

/-- Helper: if `A.out` is constant on `Fin A.N`, no `Package` with `A` can witness universality. -/
theorem no_package_of_const_out {α : Type} [DecidableEq α] (A : TreeAut α) (a : α)
    (hc : ∀ q₁ q₂ : Fin A.N, A.out q₁ = A.out q₂) :
    ¬ ∃ p : Package α, p.aut = A ∧ p.a = a ∧ p.Witnesses :=
  no_package_of_bounded_collapse A a 0 (fun _ _ _ _ => hc _ _)

/-- **All 1-state `TreeAut`s (`A.N ≤ 1`) cannot witness pure-`S` universality**. -/
theorem no_package_of_one_state {α : Type} [DecidableEq α] (A : TreeAut α) (a : α)
    (hN : A.N ≤ 1) : ¬ ∃ p : Package α, p.aut = A ∧ p.a = a ∧ p.Witnesses :=
  no_package_of_const_out A a (fun q₁ q₂ => by
    have : q₁ = q₂ := Fin.ext (by have := q₁.isLt; have := q₂.isLt; omega)
    rw [this])

/-- **Case 1 (8/16 trivial tables, `t00 = false`)**: `A.eval t = A.qS` on all `PureS t`. -/
theorem no_package_of_two_state_trivial {α : Type} [DecidableEq α] (A : TreeAut α) (a : α)
    (hN : A.N = 2) (h00 : normBit A hN false false = false) :
    ¬ ∃ p : Package α, p.aut = A ∧ p.a = a ∧ p.Witnesses := by
  have hev : ∀ t, PureS t → A.eval t = A.qS := by
    intro t ht
    have hfls : evalTab (normBit A hN false false) (normBit A hN false true)
                        (normBit A hN true false) (normBit A hN true true) t = false := by
      induction t with
      | S => rfl
      | K => exact absurd ht PureS.not_K
      | I => exact absurd ht PureS.not_I
      | app f x ihf ihx =>
        rw [evalTab_app, ihf ht.app_inv.1, ihx ht.app_inv.2]; exact h00
    have h := eval_eq_normTab A hN ht
    rw [hfls] at h; exact h
  rintro ⟨p, hA, ha, hw⟩
  have hsound : SoundCert A.obs a (Cert A a pureSAut) := by
    refine ⟨cert_semidec A a pureSAut, ?_⟩
    rintro t ⟨K, hBK, hAK⟩ hf
    rw [fire_iff] at hf
    obtain ⟨n, hn⟩ := hf
    have hpK : PureS (orb K t) := (pureSAut_iff _).mp hBK
    rcases Nat.lt_or_ge K n with hgt | hle
    · have eorb : orb n t = orb (n - K) (orb K t) := by
        rw [← orb_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
      have hpn : PureS (orb n t) := by rw [eorb]; exact orb_pure hpK (n - K)
      have hobs : A.obs (orb n t) = A.obs (orb K t) := by
        show A.out (A.eval (orb n t)) = A.out (A.eval (orb K t))
        rw [hev _ hpn, hev _ hpK]
      rw [hobs] at hn
      exact hAK K (Nat.le_refl K) hn
    · exact hAK n hle hn
  have hcomp : ∀ t, PureS t → Eternal A.obs a t → Cert A a pureSAut t := by
    intro t ht het
    refine ⟨0, (pureSAut_iff t).mpr ht, fun n hn => ?_⟩
    rw [Nat.le_zero.mp hn]
    exact fun h0 => het ((fire_iff A.obs a t).mpr ⟨0, h0⟩)
  exact not_universal_of_certifiable A.obs a hsound hcomp
    ⟨p, by show p.aut.obs = A.obs; rw [hA], ha, hw⟩

/-- Helper: on a 2-state `TreeAut` with `a ∈ {A.out A.qS, A.out (other2 A hN)}`,
an eternal `PureS t` has **constant** `evalTab` along `orb n t`! -/
theorem eternal_const_evalTab {α : Type} (A : TreeAut α) (hN : A.N = 2) (a : α)
    {t : Term} (ht : PureS t) (het : Eternal A.obs a t)
    (ha : a = A.out A.qS ∨ a = A.out (other2 A hN)) :
    ∀ n, evalTab (normBit A hN false false) (normBit A hN false true)
                 (normBit A hN true false) (normBit A hN true true) (orb n t) =
         evalTab (normBit A hN false false) (normBit A hN false true)
                 (normBit A hN true false) (normBit A hN true true) t := by
  intro n
  have hne : ∀ m, A.obs (orb m t) ≠ a := fun m hm => het ((fire_iff A.obs a t).mpr ⟨m, hm⟩)
  have h0 := hne 0
  have hn := hne n
  have e0 := eval_eq_normTab A hN ht
  have en := eval_eq_normTab A hN (orb_pure ht n)
  show evalTab _ _ _ _ (orb n t) = evalTab _ _ _ _ t
  rcases ha with rfl | rfl
  · cases hb0 : evalTab (normBit A hN false false) (normBit A hN false true)
                        (normBit A hN true false) (normBit A hN true true) t <;>
    cases hbn : evalTab (normBit A hN false false) (normBit A hN false true)
                        (normBit A hN true false) (normBit A hN true true) (orb n t)
    · rfl
    · exfalso; apply h0; show A.out (A.eval t) = A.out A.qS; rw [e0, hb0]; rfl
    · exfalso; apply hn; show A.out (A.eval (orb n t)) = A.out A.qS; rw [en, hbn]; rfl
    · rfl
  · cases hb0 : evalTab (normBit A hN false false) (normBit A hN false true)
                        (normBit A hN true false) (normBit A hN true true) t <;>
    cases hbn : evalTab (normBit A hN false false) (normBit A hN false true)
                        (normBit A hN true false) (normBit A hN true true) (orb n t)
    · rfl
    · exfalso; apply hn; show A.out (A.eval (orb n t)) = A.out (other2 A hN); rw [en, hbn]; rfl
    · exfalso; apply h0; show A.out (A.eval t) = A.out (other2 A hN); rw [e0, hb0]; rfl
    · rfl

/-- Helper: if `A.out (other2 A hN) ≠ A.out A.qS` and `a` is neither `A.out A.qS` nor
`A.out (other2 A hN)`, then no `Package` with `(A, a)` can witness universality. -/
theorem no_package_of_two_state_unreachable_a {α : Type} [DecidableEq α] (A : TreeAut α) (a : α)
    (hN : A.N = 2) (hne0 : a ≠ A.out A.qS) (hne1 : a ≠ A.out (other2 A hN)) :
    ¬ ∃ p : Package α, p.aut = A ∧ p.a = a ∧ p.Witnesses := by
  rintro ⟨p, hA, ha, hw⟩
  have hno : ∀ v, A.obs v ≠ a := by
    intro v hv
    rcases fin2_cases A hN (A.eval v) with h0 | h1
    · exact hne0 (by rw [← hv]; show A.out (A.eval v) = A.out A.qS; rw [h0])
    · exact hne1 (by rw [← hv]; show A.out (A.eval v) = A.out (other2 A hN); rw [h1])
  have hsound : SoundCert A.obs a (Cert A a pureSAut) :=
    ⟨cert_semidec A a pureSAut, fun t _ hf => by
      rw [fire_iff] at hf; obtain ⟨n, hn⟩ := hf; exact hno _ hn⟩
  have hcomp : ∀ t, PureS t → Eternal A.obs a t → Cert A a pureSAut t :=
    fun t ht _ => ⟨0, (pureSAut_iff t).mpr ht, fun n _ => hno _⟩
  exact not_universal_of_certifiable A.obs a hsound hcomp
    ⟨p, by show p.aut.obs = A.obs; rw [hA], ha, hw⟩

/-- Helper: right-action on `apps u M` is injective when every `w ∈ M` acts as a flip (`x ↦ !x`). -/
theorem evalTab_apps_inj (t00 t01 t10 t11 : Bool) (rFlip : Bool)
    (hflip : (if rFlip then t01 else t00) = true ∧ (if rFlip then t11 else t10) = false) :
    ∀ (M : List Term) {u₁ u₂ : Term},
      (∀ w ∈ M, evalTab t00 t01 t10 t11 w = rFlip) →
      evalTab t00 t01 t10 t11 (apps u₁ M) = evalTab t00 t01 t10 t11 (apps u₂ M) →
      evalTab t00 t01 t10 t11 u₁ = evalTab t00 t01 t10 t11 u₂ := by
  intro M
  induction M with
  | nil => intro _ _ _ h; exact h
  | cons w M ih =>
    intro u₁ u₂ hM h
    have h1 := ih (fun x hx => hM x (List.mem_cons_of_mem w hx)) h
    have hw : evalTab t00 t01 t10 t11 w = rFlip := hM w List.mem_cons_self
    dsimp only [evalTab] at h1
    rw [hw] at h1
    cases rFlip
    · have hf1 : t00 = true := hflip.1
      have hf2 : t10 = false := hflip.2
      cases h₁ : evalTab t00 t01 t10 t11 u₁ <;> cases h₂ : evalTab t00 t01 t10 t11 u₂
      · rfl
      · rw [h₁, h₂, hf1, hf2] at h1; cases h1
      · rw [h₁, h₂, hf1, hf2] at h1; cases h1
      · rfl
    · have hf1 : t01 = true := hflip.1
      have hf2 : t11 = false := hflip.2
      cases h₁ : evalTab t00 t01 t10 t11 u₁ <;> cases h₂ : evalTab t00 t01 t10 t11 u₂
      · rfl
      · rw [h₁, h₂, hf1, hf2] at h1; cases h1
      · rw [h₁, h₂, hf1, hf2] at h1; cases h1
      · rfl

/-- Helper: if `w ∈ L` has `A.app · (A.eval w)` constant, then `OutConst A L`! -/
theorem outConst_of_mem_reset {α : Type} (A : TreeAut α) (L : List Term) (w : Term)
    (hw : w ∈ L) (hres : ∀ q₁ q₂ : Fin A.N, A.app q₁ (A.eval w) = A.app q₂ (A.eval w)) :
    OutConst A L := by
  induction L with
  | nil => cases hw
  | cons x L ih =>
    rcases List.mem_cons.mp hw with e | hmem
    · subst e
      intro q₁ q₂
      show A.out (actL A L (A.app q₁ (A.eval w))) = A.out (actL A L (A.app q₂ (A.eval w)))
      rw [hres q₁ q₂]
    · intro q₁ q₂
      show A.out (actL A L (A.app q₁ (A.eval x))) = A.out (actL A L (A.app q₂ (A.eval x)))
      exact ih hmem _ _

/-- **IMP2 (`(T, F, T, T)`) 1-Step Firing**: every non-HNF closed pure-`S` term hits state `true`
by step 1! -/
theorem imp2_hits_true_in_one_step {t : Term} (ht : PureS t) (hnh : ¬ IsHnf t) :
    evalTab true false true true t = true ∨ evalTab true false true true (orb 1 t) = true := by
  cases h0 : evalTab true false true true t
  · right
    obtain ⟨a, b, c, L, rfl, _, _, _⟩ := decompose_non_hnf ht hnh
    have happs_false : ∀ (M : List Term) {u : Term},
        evalTab true false true true (apps u M) = false →
        evalTab true false true true u = false ∧ ∀ w ∈ M, evalTab true false true true w = true := by
      intro M
      induction M with
      | nil => intro u hu; exact ⟨hu, fun _ h => by cases h⟩
      | cons w M ih =>
        intro u hu
        obtain ⟨huw, hM⟩ := ih hu
        rw [evalTab_app] at huw
        cases eu : evalTab true false true true u <;> cases ew : evalTab true false true true w
        · rw [eu, ew] at huw; cases huw
        · exact ⟨rfl, fun z hz => by
            rcases List.mem_cons.mp hz with e | hm
            · subst e; exact ew
            · exact hM z hm⟩
        · rw [eu, ew] at huw; cases huw
        · rw [eu, ew] at huw; cases huw
    obtain ⟨hSabc, hLtrue⟩ := happs_false L h0
    have habc : evalTab true false true true a = true ∧
                evalTab true false true true b = true ∧
                evalTab true false true true c = true := by
      dsimp only [evalTab] at hSabc
      cases ea : evalTab true false true true a <;>
      cases eb : evalTab true false true true b <;>
      cases ec : evalTab true false true true c <;>
      simp_all
    have step_apps : ∀ (M : List Term) {u v : Term}, Step u v → Step (apps u M) (apps v M) := by
      intro M
      induction M with
      | nil => intro _ _ s; exact s
      | cons w M ih => intro u v s; exact ih (.left w s)
    have hs1 : Step (apps (S ⬝ a ⬝ b ⬝ c) L) (apps (a ⬝ c ⬝ (b ⬝ c)) L) :=
      step_apps L (.S a b c)
    have e1 : orb 1 (apps (S ⬝ a ⬝ b ⬝ c) L) = apps (a ⬝ c ⬝ (b ⬝ c)) L := by
      have hhd : Hd 1 (apps (S ⬝ a ⬝ b ⬝ c) L) (apps (a ⬝ c ⬝ (b ⬝ c)) L) :=
        .step (step?_of_step ht hs1) (hdS_of_pureS ht) (.refl _)
      exact orb_of_hd hhd
    rw [e1]
    have happs_true : ∀ (M : List Term) {u : Term},
        evalTab true false true true u = true →
        evalTab true false true true (apps u M) = true := by
      intro M
      induction M with
      | nil => intro _ hu; exact hu
      | cons w M ih =>
        intro u hu
        apply ih
        dsimp only [evalTab]; rw [hu]
        cases evalTab true false true true w <;> rfl
    apply happs_true L
    dsimp only [evalTab]
    rw [habc.1, habc.2.1, habc.2.2]
  · left; rfl

/-- **IMP2 (`(T, F, T, T)`) Target-True Impossibility**: no 2-state `IMP2` observer targeting
`other2 A hN` can witness pure-`S` universality (zero eternal `fold = 36` terms exist!). -/
theorem no_package_of_two_state_imp2_target_true {α : Type} [DecidableEq α] (A : TreeAut α)
    (hN : A.N = 2)
    (h00 : normBit A hN false false = true) (h01 : normBit A hN false true = false)
    (h10 : normBit A hN true false = true) (h11 : normBit A hN true true = true) :
    ¬ ∃ p : Package α, p.aut = A ∧ p.a = A.out (other2 A hN) ∧ p.Witnesses := by
  rintro ⟨p, hA, ha, hw⟩
  obtain ⟨t, ht, h36, het⟩ := witnesses_needs_bot_eternal hw
  have hnh : ¬ IsHnf t := fun hh => fold_hnf ht hh h36
  rcases imp2_hits_true_in_one_step ht hnh with h0 | h1
  · apply het; rw [fire_iff]
    refine ⟨0, ?_⟩
    show p.aut.out (p.aut.eval t) = p.a
    rw [hA, ha, eval_eq_normTab A hN ht, h00, h01, h10, h11, h0]; rfl
  · apply het; rw [fire_iff]
    refine ⟨1, ?_⟩
    show p.aut.out (p.aut.eval (orb 1 t)) = p.a
    rw [hA, ha, eval_eq_normTab A hN (orb_pure ht 1), h00, h01, h10, h11, h1]; rfl

/-- **Unified 11/16 Two-State `TreeAut` Impossibility Theorem**:
For ANY `A : TreeAut α` with `A.N = 2`, if its normalized 4-bit table `(t00, t01, t10, t11)` is
any of the 11 closed tables (8 trivial `t00 = false`, `S`-model `(T,T,T,T)`, right-only
`(T,F,T,F)`, or `spineLen % 2` `(T,T,F,F)`), then NO `Package` with `A` can witness universality
(regardless of `α`, `a`, `qS`, `qK`, `qI`, `out`)! -/
theorem no_package_of_two_state_11 {α : Type} [DecidableEq α] (A : TreeAut α) (a : α)
    (hN : A.N = 2)
    (htab : normBit A hN false false = false ∨
            (normBit A hN false false = true ∧ normBit A hN false true = true ∧
             normBit A hN true false = true ∧ normBit A hN true true = true) ∨
            (normBit A hN false false = true ∧ normBit A hN false true = false ∧
             normBit A hN true false = true ∧ normBit A hN true true = false) ∨
            (normBit A hN false false = true ∧ normBit A hN false true = true ∧
             normBit A hN true false = false ∧ normBit A hN true true = false)) :
    ¬ ∃ p : Package α, p.aut = A ∧ p.a = a ∧ p.Witnesses := by
  have app_eq := normBit_spec A hN
  rcases htab with h00 | ⟨h00, h01, h10, h11⟩ | ⟨h00, h01, h10, h11⟩ | ⟨h00, h01, h10, h11⟩
  · exact no_package_of_two_state_trivial A a hN h00
  · -- S-model (T, T, T, T): every app returns other2!
    refine no_package_of_smodel A a (fun x y z => ?_)
    have hall : ∀ u v : Fin A.N, A.app u v = other2 A hN := by
      intro u v
      rcases fin2_cases A hN u with rfl | rfl <;> rcases fin2_cases A hN v with rfl | rfl
      · have e := app_eq false false; rw [h00] at e; exact e
      · have e := app_eq false true; rw [h01] at e; exact e
      · have e := app_eq true false; rw [h10] at e; exact e
      · have e := app_eq true true; rw [h11] at e; exact e
    rw [hall, hall]
  · -- Right-only (T, F, T, F): A.app q r depends only on r!
    refine no_package_of_resetting_right A a (fun r q₁ q₂ => ?_)
    have e00 : A.app A.qS A.qS = other2 A hN := by have e := app_eq false false; rw [h00] at e; exact e
    have e01 : A.app A.qS (other2 A hN) = A.qS := by have e := app_eq false true; rw [h01] at e; exact e
    have e10 : A.app (other2 A hN) A.qS = other2 A hN := by have e := app_eq true false; rw [h10] at e; exact e
    have e11 : A.app (other2 A hN) (other2 A hN) = A.qS := by have e := app_eq true true; rw [h11] at e; exact e
    have hdep : ∀ q : Fin A.N, A.app q r = A.app A.qS r := by
      intro q
      rcases fin2_cases A hN r with rfl | rfl <;> rcases fin2_cases A hN q with rfl | rfl
      · rfl
      · rw [e10, e00]
      · rfl
      · rw [e11, e01]
    rw [hdep q₁, hdep q₂]
  · -- Left-only period-2 (T, T, F, F): A.app q r = flip q!
    have e00 : A.app A.qS A.qS = other2 A hN := by have e := app_eq false false; rw [h00] at e; exact e
    have e01 : A.app A.qS (other2 A hN) = other2 A hN := by have e := app_eq false true; rw [h01] at e; exact e
    have e10 : A.app (other2 A hN) A.qS = A.qS := by have e := app_eq true false; rw [h10] at e; exact e
    have e11 : A.app (other2 A hN) (other2 A hN) = A.qS := by have e := app_eq true true; rw [h11] at e; exact e
    have hL : IsLeftOnly A := by
      intro x y₁ y₂
      rcases fin2_cases A hN x with rfl | rfl <;>
      rcases fin2_cases A hN y₁ with rfl | rfl <;>
      rcases fin2_cases A hN y₂ with rfl | rfl
      · rfl
      · rw [e00, e01]
      · rw [e01, e00]
      · rfl
      · rfl
      · rw [e10, e11]
      · rw [e11, e10]
      · rfl
    refine no_package_of_left_only_period_2 A a hL 0 (fun k _ => ?_)
    have hflip : ∀ q : Fin A.N, A.app (A.app q A.qS) A.qS = q := by
      intro q
      rcases fin2_cases A hN q with rfl | rfl
      · rw [e00, e10]
      · rw [e10, e00]
    show A.out (A.app (A.app (iterL A k A.qS) A.qS) A.qS) = A.out (iterL A k A.qS)
    rw [hflip]

/-! ## Section 4: Sharp `FirstStable` Delta-1 Collapse for `NOR`, `NAND`, and `IMP1` -/

/-- **`NOR` `(T, F, F, F)` Delta-1 Collapse**:
On any constant-`NOR` `FirstStable` root-step `S ⬝ a ⬝ b ⬝ c → (a ⬝ c) ⬝ (b ⬝ c)` with
`fold (a ⬝ c) = 36`, `fold a ≠ 36`, and uncollapsed `b ⬝ c` (`eval = false`), `a ⬝ c` MUST
head-reduce to `f' ⬝ w'` with `fold f' = 36` and `eval w' = true` (the `NOR` reset element!). -/
theorem nor_forbids_delta1 {a b c : Term} (ha : PureS a) (hb : PureS b) (hc : PureS c)
    (hac36 : fold (a ⬝ c) = 36) (hane : fold a ≠ 36)
    (hbc : evalTab true false false false (b ⬝ c) = false)
    (hconst : ∀ n, evalTab true false false false (orb n (S ⬝ a ⬝ b ⬝ c)) =
                   evalTab true false false false (S ⬝ a ⬝ b ⬝ c)) :
    ∃ f' w', Steps (a ⬝ c) (f' ⬝ w') ∧ fold f' = 36 ∧ evalTab true false false false w' = true := by
  have hS : PureS (S ⬝ a ⬝ b ⬝ c) := .app (.app (.app .S ha) hb) hc
  have hstep1 : Steps (S ⬝ a ⬝ b ⬝ c) ((a ⬝ c) ⬝ (b ⬝ c)) := .step (.S a b c) (.refl _)
  obtain ⟨m1, hm1⟩ := steps_to_hd hS hstep1
  have heq1 : evalTab true false false false ((a ⬝ c) ⬝ (b ⬝ c)) =
              evalTab true false false false (S ⬝ a ⬝ b ⬝ c) := by
    rw [← orb_of_hd hm1]; exact hconst m1
  have hvals : evalTab true false false false c = false ∧
               evalTab true false false false (S ⬝ a ⬝ b ⬝ c) = true := by
    dsimp only [evalTab] at hbc heq1 ⊢
    cases ha_b : evalTab true false false false a <;>
    cases hb_b : evalTab true false false false b <;>
    cases hc_b : evalTab true false false false c <;>
    simp_all
  obtain ⟨x, y, hx, hy, hsxy⟩ := hnf2_of_app_bot ha hc hane hac36
  have hs2 : Steps (S ⬝ a ⬝ b ⬝ c) ((S ⬝ x ⬝ y ⬝ c) ⬝ (b ⬝ c)) :=
    hstep1.trans (steps_apps [b ⬝ c] (steps_apps [c] hsxy))
  obtain ⟨m2, hm2⟩ := steps_to_hd hS hs2
  have heq2 : evalTab true false false false ((S ⬝ x ⬝ y ⬝ c) ⬝ (b ⬝ c)) = true := by
    rw [← orb_of_hd hm2, hconst m2]; exact hvals.2
  have hy_false : evalTab true false false false y = false := by
    have e2 : (match evalTab true false false false (S ⬝ x ⬝ y ⬝ c), evalTab true false false false (b ⬝ c) with
               | false, false => true | false, true => false | true, false => false | true, true => false) = true := heq2
    rw [hbc] at e2
    dsimp only [evalTab] at e2
    rw [hvals.1] at e2
    cases hx_b : evalTab true false false false x <;>
    cases hy_b : evalTab true false false false y <;>
    simp_all
  have hyc_true : evalTab true false false false (y ⬝ c) = true := by
    dsimp only [evalTab]; rw [hy_false, hvals.1]
  have hs_ac_xy : Steps (a ⬝ c) ((x ⬝ c) ⬝ (y ⬝ c)) :=
    (steps_apps [c] hsxy).trans (.step (.S x y c) (.refl _))
  have hxy36 : fold ((x ⬝ c) ⬝ (y ⬝ c)) = 36 :=
    (InfNF.steps_fold (.app ha hc) hs_ac_xy).trans hac36
  rcases Nat.decEq (fold (x ⬝ c)) 36 with hxcne | hxc36
  · exfalso
    obtain ⟨u, w, _, _, hsuw⟩ := hnf2_of_app_bot (.app hx hc) (.app hy hc) hxcne hxy36
    have hs3 : Steps (S ⬝ a ⬝ b ⬝ c) (((u ⬝ (y ⬝ c)) ⬝ (w ⬝ (y ⬝ c))) ⬝ (b ⬝ c)) :=
      hstep1.trans (steps_apps [b ⬝ c]
        (hs_ac_xy.trans ((steps_apps [y ⬝ c] hsuw).trans (.step (.S u w (y ⬝ c)) (.refl _)))))
    obtain ⟨m3, hm3⟩ := steps_to_hd hS hs3
    have heq3 : evalTab true false false false (((u ⬝ (y ⬝ c)) ⬝ (w ⬝ (y ⬝ c))) ⬝ (b ⬝ c)) = true := by
      rw [← orb_of_hd hm3, hconst m3]; exact hvals.2
    have huy_false : evalTab true false false false (u ⬝ (y ⬝ c)) = false := by
      rw [evalTab_app, hyc_true]; cases evalTab true false false false u <;> rfl
    have hwy_false : evalTab true false false false (w ⬝ (y ⬝ c)) = false := by
      rw [evalTab_app, hyc_true]; cases evalTab true false false false w <;> rfl
    rw [evalTab_app, hbc, evalTab_app, huy_false, hwy_false] at heq3
    cases heq3
  · exact ⟨x ⬝ c, y ⬝ c, hs_ac_xy, hxc36, hyc_true⟩

/-- **`NAND` `(T, T, T, F)` Delta-1 Collapse**:
On any constant-`NAND` `FirstStable` root-step `S ⬝ a ⬝ b ⬝ c → (a ⬝ c) ⬝ (b ⬝ c)` with
`fold (a ⬝ c) = 36`, `fold a ≠ 36`, and uncollapsed `b ⬝ c` (`eval = true`), `a ⬝ c` MUST
head-reduce to `f' ⬝ w'` with `fold f' = 36` and `eval w' = false` (the `NAND` reset element!). -/
theorem nand_forbids_delta1 {a b c : Term} (ha : PureS a) (hb : PureS b) (hc : PureS c)
    (hac36 : fold (a ⬝ c) = 36) (hane : fold a ≠ 36)
    (hbc : evalTab true true true false (b ⬝ c) = true)
    (hconst : ∀ n, evalTab true true true false (orb n (S ⬝ a ⬝ b ⬝ c)) =
                   evalTab true true true false (S ⬝ a ⬝ b ⬝ c)) :
    ∃ f' w', Steps (a ⬝ c) (f' ⬝ w') ∧ fold f' = 36 ∧ evalTab true true true false w' = false := by
  have hS : PureS (S ⬝ a ⬝ b ⬝ c) := .app (.app (.app .S ha) hb) hc
  have hstep1 : Steps (S ⬝ a ⬝ b ⬝ c) ((a ⬝ c) ⬝ (b ⬝ c)) := .step (.S a b c) (.refl _)
  obtain ⟨m1, hm1⟩ := steps_to_hd hS hstep1
  have heq1 : evalTab true true true false ((a ⬝ c) ⬝ (b ⬝ c)) =
              evalTab true true true false (S ⬝ a ⬝ b ⬝ c) := by
    rw [← orb_of_hd hm1]; exact hconst m1
  have hvals : evalTab true true true false c = true ∧
               evalTab true true true false (S ⬝ a ⬝ b ⬝ c) = false := by
    dsimp only [evalTab] at hbc heq1 ⊢
    cases ha_b : evalTab true true true false a <;>
    cases hb_b : evalTab true true true false b <;>
    cases hc_b : evalTab true true true false c <;>
    simp_all
  obtain ⟨x, y, hx, hy, hsxy⟩ := hnf2_of_app_bot ha hc hane hac36
  have hs2 : Steps (S ⬝ a ⬝ b ⬝ c) ((S ⬝ x ⬝ y ⬝ c) ⬝ (b ⬝ c)) :=
    hstep1.trans (steps_apps [b ⬝ c] (steps_apps [c] hsxy))
  obtain ⟨m2, hm2⟩ := steps_to_hd hS hs2
  have heq2 : evalTab true true true false ((S ⬝ x ⬝ y ⬝ c) ⬝ (b ⬝ c)) = false := by
    rw [← orb_of_hd hm2, hconst m2]; exact hvals.2
  have hy_true : evalTab true true true false y = true := by
    rw [evalTab_app, hbc, evalTab_app, hvals.1] at heq2
    dsimp only [evalTab] at heq2
    cases hx_b : evalTab true true true false x <;>
    cases hy_b : evalTab true true true false y <;>
    simp_all
  have hyc_false : evalTab true true true false (y ⬝ c) = false := by
    dsimp only [evalTab]; rw [hy_true, hvals.1]
  have hs_ac_xy : Steps (a ⬝ c) ((x ⬝ c) ⬝ (y ⬝ c)) :=
    (steps_apps [c] hsxy).trans (.step (.S x y c) (.refl _))
  have hxy36 : fold ((x ⬝ c) ⬝ (y ⬝ c)) = 36 :=
    (InfNF.steps_fold (.app ha hc) hs_ac_xy).trans hac36
  rcases Nat.decEq (fold (x ⬝ c)) 36 with hxcne | hxc36
  · exfalso
    obtain ⟨u, w, _, _, hsuw⟩ := hnf2_of_app_bot (.app hx hc) (.app hy hc) hxcne hxy36
    have hs3 : Steps (S ⬝ a ⬝ b ⬝ c) (((u ⬝ (y ⬝ c)) ⬝ (w ⬝ (y ⬝ c))) ⬝ (b ⬝ c)) :=
      hstep1.trans (steps_apps [b ⬝ c]
        (hs_ac_xy.trans ((steps_apps [y ⬝ c] hsuw).trans (.step (.S u w (y ⬝ c)) (.refl _)))))
    obtain ⟨m3, hm3⟩ := steps_to_hd hS hs3
    have heq3 : evalTab true true true false (((u ⬝ (y ⬝ c)) ⬝ (w ⬝ (y ⬝ c))) ⬝ (b ⬝ c)) = false := by
      rw [← orb_of_hd hm3, hconst m3]; exact hvals.2
    have huy_true : evalTab true true true false (u ⬝ (y ⬝ c)) = true := by
      rw [evalTab_app, hyc_false]; cases evalTab true true true false u <;> rfl
    have hwy_true : evalTab true true true false (w ⬝ (y ⬝ c)) = true := by
      rw [evalTab_app, hyc_false]; cases evalTab true true true false w <;> rfl
    rw [evalTab_app, hbc, evalTab_app, huy_true, hwy_true] at heq3
    cases heq3
  · exact ⟨x ⬝ c, y ⬝ c, hs_ac_xy, hxc36, hyc_false⟩

/-- 2-state `IMP1` automaton `(T, T, F, T)` for instantiating `absorbing_reset_collapses`. -/
def imp1Aut : TreeAut Bool where
  N := 2
  qS := ⟨0, by decide⟩
  qK := ⟨0, by decide⟩
  qI := ⟨0, by decide⟩
  app := fun x y =>
    if y.val = 1 then ⟨1, by decide⟩
    else if x.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  out := fun x => decide (x.val = 1)

theorem imp1Aut_eval : ∀ {t : Term}, PureS t →
    (imp1Aut.eval t).val = if evalTab true true false true t then 1 else 0 := by
  intro t ht
  induction t with
  | S => rfl
  | K => exact absurd ht PureS.not_K
  | I => exact absurd ht PureS.not_I
  | app f x ihf ihx =>
    have hf := ihf ht.app_inv.1
    have hx := ihx ht.app_inv.2
    change (if (imp1Aut.eval x).val = 1 then (⟨1, by decide⟩ : Fin 2)
            else if (imp1Aut.eval f).val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩).val = _
    rw [hf, hx, evalTab_app]
    rcases Bool.eq_false_or_eq_true (evalTab true true false true f) with hfb | hfb <;>
    rcases Bool.eq_false_or_eq_true (evalTab true true false true x) with hxb | hxb <;>
    (rw [hfb, hxb]; rfl)

/-- **`IMP1` `(T, T, F, T)` Delta-1 Collapse**:
On any constant-`IMP1` `FirstStable` root-step `S ⬝ a ⬝ b ⬝ c → (a ⬝ c) ⬝ (b ⬝ c)` with
`fold (a ⬝ c) = 36`, `fold a ≠ 36`, and uncollapsed `b ⬝ c` (`eval = false`), `a ⬝ c` MUST
head-reduce to `f' ⬝ w'` with `fold f' = 36` and `eval w' = true` (via `absorbing_reset_collapses`!). -/
theorem imp1_forbids_delta1 {a b c : Term} (ha : PureS a) (hb : PureS b) (hc : PureS c)
    (hac36 : fold (a ⬝ c) = 36) (hane : fold a ≠ 36)
    (hbc : evalTab true true false true (b ⬝ c) = false)
    (hconst : ∀ n, evalTab true true false true (orb n (S ⬝ a ⬝ b ⬝ c)) =
                   evalTab true true false true (S ⬝ a ⬝ b ⬝ c)) :
    ∃ f' w', Steps (a ⬝ c) (f' ⬝ w') ∧ fold f' = 36 ∧ evalTab true true false true w' = true := by
  have hS : PureS (S ⬝ a ⬝ b ⬝ c) := .app (.app (.app .S ha) hb) hc
  have hstep1 : Steps (S ⬝ a ⬝ b ⬝ c) ((a ⬝ c) ⬝ (b ⬝ c)) := .step (.S a b c) (.refl _)
  obtain ⟨m1, hm1⟩ := steps_to_hd hS hstep1
  have heq1 : evalTab true true false true ((a ⬝ c) ⬝ (b ⬝ c)) =
              evalTab true true false true (S ⬝ a ⬝ b ⬝ c) := by
    rw [← orb_of_hd hm1]; exact hconst m1
  have hvals : evalTab true true false true c = false ∧
               evalTab true true false true (S ⬝ a ⬝ b ⬝ c) = false := by
    dsimp only [evalTab] at hbc heq1 ⊢
    cases ha_b : evalTab true true false true a <;>
    cases hb_b : evalTab true true false true b <;>
    cases hc_b : evalTab true true false true c <;>
    simp_all
  obtain ⟨x, y, hx, hy, hsxy⟩ := hnf2_of_app_bot ha hc hane hac36
  have hs2 : Steps (S ⬝ a ⬝ b ⬝ c) ((S ⬝ x ⬝ y ⬝ c) ⬝ (b ⬝ c)) :=
    hstep1.trans (steps_apps [b ⬝ c] (steps_apps [c] hsxy))
  obtain ⟨m2, hm2⟩ := steps_to_hd hS hs2
  have heq2 : evalTab true true false true ((S ⬝ x ⬝ y ⬝ c) ⬝ (b ⬝ c)) = false := by
    rw [← orb_of_hd hm2, hconst m2]; exact hvals.2
  have hy_false : evalTab true true false true y = false := by
    rw [evalTab_app, hbc, evalTab_app, hvals.1] at heq2
    dsimp only [evalTab] at heq2
    cases hx_b : evalTab true true false true x <;>
    cases hy_b : evalTab true true false true y <;>
    simp_all
  have hyc_true : evalTab true true false true (y ⬝ c) = true := by
    dsimp only [evalTab]; rw [hy_false, hvals.1]
  have hs_ac_xy : Steps (a ⬝ c) ((x ⬝ c) ⬝ (y ⬝ c)) :=
    (steps_apps [c] hsxy).trans (.step (.S x y c) (.refl _))
  have hxy36 : fold ((x ⬝ c) ⬝ (y ⬝ c)) = 36 :=
    (InfNF.steps_fold (.app ha hc) hs_ac_xy).trans hac36
  have hpxy : PureS ((x ⬝ c) ⬝ (y ⬝ c)) := .app (.app hx hc) (.app hy hc)
  have hyc_imp1 : imp1Aut.eval (y ⬝ c) = ⟨1, by decide⟩ := by
    apply Fin.ext
    rw [imp1Aut_eval (.app hy hc), hyc_true]; rfl
  obtain ⟨f', w', hs', hf'36, hw'⟩ :=
    absorbing_reset_collapses imp1Aut ⟨1, by decide⟩ (fun _ => rfl) hpxy hxy36 hyc_imp1
  have hpw' : PureS w' := (InfNF.steps_pure hpxy hs').app_inv.2
  have hw'_true : evalTab true true false true w' = true := by
    have hv := congrArg Fin.val hw'
    rw [imp1Aut_eval hpw'] at hv
    cases ew : evalTab true true false true w'
    · rw [ew] at hv; cases hv
    · rfl
  exact ⟨f', w', hs_ac_xy.trans hs', hf'36, hw'_true⟩

end FireTwoState
