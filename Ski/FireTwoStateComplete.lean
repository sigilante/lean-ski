import Ski.FireTwoState

/-!
# Complete Structural Walls for 2-State & General Left-Only `TreeAut`s in `Univwild.Fire`

Advances `Ski.FireTwoState` (#197) along both axes of the unbounded-depth `Univwild.Fire`
impossibility frontier:

1. **General Left-Only `TreeAut` Impossibility (Arbitrary Finite Size `A.N`, Arbitrary Period)**:
   * `spine_len_diverges`: on every hnf-less closed pure-`S` term (`fold t = 36`),
     `spineLen (orb n t) → ∞` (for every `d`, there is `K` with `d ≤ spineLen (orb n t)` for
     all `n ≥ K`).
   * `no_package_of_left_only_eventually_ne`: for **any** left-only `TreeAut α` of arbitrary
     finite size `A.N` and any target `a : α`, if `a` never appears in the tail `k ≥ μ` of
     `k ↦ A.out (iterL A k A.qS)`, then no `Univwild.Package` with `(A, a)` can witness
     pure-`S` universality (certified via `FireDecidable.botDepthAut μ`).
   * `no_package_of_left_only_tail_parity`: for **any** left-only `TreeAut α` of arbitrary
     finite size `A.N`, if `a` covers all even `k ≥ μ` or all odd `k ≥ μ` in the tail
     (strictly generalizing both period-1 and period-2 to arbitrary periods), then no `Package`
     with `(A, a)` can witness pure-`S` universality.

2. **Root-Parity Collapse & Even-Jump `FirstStable` Walls for `NOR`, `NAND`, `IMP1`**:
   * `nor_forbids_false_root`, `nand_forbids_true_root`, `imp1_forbids_true_root`: on any
     stripped `fold = 36` term `g`, the opposite root value (`false` for `NOR`, `true` for
     `NAND` and `IMP1`) immediately collapses to a frozen reset argument at the very first
     `FirstStable` step!
   * `nor_even_jump_wall`, `nand_even_jump_wall`, `imp1_even_jump_wall`: combining root-parity
     collapse with `FireTwoState.{nor,nand,imp1}_forbids_delta1`, any uncollapsed constant-eval
     stripped `fold = 36` term `g` under `NOR`, `NAND`, or `IMP1` must hit a `FirstStable`
     step `S ⬝ a ⬝ b ⬝ c → (a ⬝ c) ⬝ (b ⬝ c)` with `fold a = 36` AND — when `a` is stripped to
     `apps a₀ M` — **`M.length % 2 = 0`** (even `depth36` jump `≥ 2`, preserving the exact same
     root value on `a₀`)!

3. **Exact Mirror-Image `FirstStable` Wall for `IMP2` (`(T, F, T, T)`) Target-`false`**:
   * `imp2_forbids_fold_a_36`: on any constant-`true` `FirstStable` root-step
     `S ⬝ a ⬝ b ⬝ c → (a ⬝ c) ⬝ (b ⬝ c)` with uncollapsed `b ⬝ c` (`eval = true`),
     `evalTab true false true true c = false` ALWAYS — so `fold a = 36` immediately freezes
     the `IMP2` reset bit `false`!
   * `imp2_delta1_forces_reset_w`: when `fold a ≠ 36` (`a →* S ⬝ x ⬝ y`) and
     `fold (x ⬝ c) ≠ 36` (`x ⬝ c →* S ⬝ u ⬝ w`), `evalTab true false true true (w ⬝ (y ⬝ c)) = false`
     (the `IMP2` reset bit), immediately collapsing whenever `fold (u ⬝ (y ⬝ c)) = 36`.

4. **Exact `OddThird` Characterization of `LEAF-MOD2` (`XNOR` `(T, F, F, T)`)**:
   * `evalTab_xnor_eq_leaves`: `evalTab true false false true t = decide (leaves t % 2 = 0)`.
   * `xnor_step_iff_odd_third`: a head step `apps (S ⬝ a ⬝ b ⬝ c) L → apps ((a ⬝ c) ⬝ (b ⬝ c)) L`
     preserves `LEAF-MOD2` iff `leaves c % 2 = 1`.
   * `xnor_delta1_even_y`: on any `LEAF-MOD2`-constant `FirstStable` root-step with
     `fold a ≠ 36` (`a →* S ⬝ x ⬝ y`) and `fold (x ⬝ c) ≠ 36`, `leaves c % 2 = 1 ∧ leaves y % 2 = 0`.
-/

namespace FireTwoStateComplete

open Term HnfS HnfSound Univwild FireSemidec FireDecidable FireUnbounded FireTwoState
open HeadRec (apps apps_snoc steps_apps)
open ParityStack (Hd)

theorem apps_append : ∀ (L₁ L₂ : List Term) (u : Term),
    apps (apps u L₁) L₂ = apps u (L₁ ++ L₂) := by
  intro L₁
  induction L₁ with
  | nil => intro _ _; rfl
  | cons w L₁ ih => intro L₂ u; exact ih L₂ (u ⬝ w)

theorem fold_app_36 {f w : Term} (hf36 : fold f = 36) (hw : PureS w) :
    fold (f ⬝ w) = 36 := by
  have hrow : ∀ b, b < 38 → β 36 b = 36 := by
    have h : (List.range 38).all (fun b => β 36 b == 36) = true := by decide +kernel
    intro b hb
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
    exact h b hb
  show β (fold f) (fold w) = 36
  rw [hf36]
  exact hrow (fold w) (HnfS.fold_lt hw)

theorem pure_head_of_apps : ∀ (L : List Term) {u : Term}, PureS (apps u L) → PureS u := by
  intro L
  induction L with
  | nil => intro _ h; exact h
  | cons w L ih => intro u h; exact (ih h).app_inv.1

/-! ## Section 1: `spineLen` Divergence & Arbitrary-Size / Arbitrary-Period Left-Only Impossibility -/

/-- On every hnf-less closed pure-`S` term (`fold t = 36`), `spineLen (orb n t)` diverges to `∞`:
for every `d`, there is `K` such that `d ≤ spineLen (orb n t)` for all `n ≥ K`. -/
theorem spine_len_diverges (d : Nat) {t : Term} (ht : PureS t) (h36 : fold t = 36) :
    ∃ K, ∀ n, K ≤ n → d ≤ spineLen (orb n t) := by
  obtain ⟨K, f, L, _, _, _, hlen, htail⟩ := reach_bot_depth d ht h36
  refine ⟨K, fun n hn => ?_⟩
  obtain ⟨g, eg, _⟩ := htail n hn
  rw [eg, spineLen_apps, hlen]
  omega

/-- **Arbitrary-Size Left-Only Tail-Miss Impossibility**:
For ANY left-only `TreeAut α` of arbitrary finite size `A.N` and any target `a : α`, if `a`
never appears in the tail `k ≥ μ` of `k ↦ A.out (iterL A k A.qS)`, then NO `Package` with
`(A, a)` can witness pure-`S` universality. -/
theorem no_package_of_left_only_eventually_ne {α : Type} [DecidableEq α] (A : TreeAut α) (a : α)
    (hL : IsLeftOnly A) (μ : Nat) (hne : ∀ k, μ ≤ k → A.out (iterL A k A.qS) ≠ a) :
    ¬ ∃ p : Package α, p.aut = A ∧ p.a = a ∧ p.Witnesses := by
  rintro ⟨p, hA, ha, hw⟩
  have hsound : SoundCert A.obs a (Cert A a (stopAut μ)) := by
    refine ⟨cert_semidec A a (stopAut μ), ?_⟩
    rintro t ⟨K, hBK, hAK⟩ hf
    rw [fire_iff] at hf
    obtain ⟨n, hn⟩ := hf
    rw [stopAut, orAut_obs, Bool.or_eq_true] at hBK
    rcases Nat.lt_or_ge K n with hgt | hle
    · have eorb : orb n t = orb (n - K) (orb K t) := by
        rw [← orb_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
      rcases hBK with hhnf | hbot
      · have hH : IsHnf (orb K t) := ((pureHnfAut_iff _).mp hhnf).2
        have eqK : orb n t = orb K t := by rw [eorb, orb_const_of_hnf hH (n - K)]
        rw [eqK] at hn
        exact hAK K (Nat.le_refl K) hn
      · obtain ⟨hpK, f, L, eK, hf36, hlen⟩ := botDepthAut_sound μ (orb K t) hbot
        have hsteps : Steps (apps f L) (orb (n - K) (apps f L)) :=
          orb_to_steps (by rw [← eK]; exact hpK) (n - K)
        obtain ⟨g, eg, _, _, _⟩ :=
          steps_bot_apps L.length L (Nat.le_refl _) (by rw [← eK]; exact hpK) hf36 hsteps
        have heq : orb n t = apps g L := by rw [eorb, eK, eg]
        have hpn : PureS (orb n t) := by rw [eorb]; exact orb_pure hpK (n - K)
        have hge : μ ≤ spineLen (orb n t) := by
          rw [heq, spineLen_apps]; omega
        have hobs : A.obs (orb n t) = A.out (iterL A (spineLen (orb n t)) A.qS) := by
          show A.out (A.eval (orb n t)) = _
          rw [eval_left_only hL hpn]
        rw [hobs] at hn
        exact hne _ hge hn
    · exact hAK n hle hn
  have hcomp : ∀ t, PureS t → Eternal A.obs a t → Cert A a (stopAut μ) t := by
    intro t ht het
    rcases Nat.decEq (fold t) 36 with hne36 | h36
    · obtain ⟨u, hs, hH⟩ := Conv.reach_frame ht
      rcases hH with hH | ⟨f₀, w₀, eu, hf₀36⟩
      · obtain ⟨K, hK⟩ := steps_to_hd ht hs
        have eK : orb K t = u := orb_of_hd hK
        have hBK : (stopAut μ).obs (orb K t) = true := by
          rw [stopAut, orAut_obs, Bool.or_eq_true]
          left
          rw [pureHnfAut_iff, eK]
          exact ⟨InfNF.steps_pure ht hs, hH⟩
        exact ⟨K, hBK, fun n _ hn => het ((fire_iff A.obs a t).mpr ⟨n, hn⟩)⟩
      · exfalso
        have hu36 : fold u = 36 := by
          rw [eu]
          exact fold_app_36 hf₀36 ((eu ▸ InfNF.steps_pure ht hs).app_inv.2)
        exact hne36 ((InfNF.steps_fold ht hs).symm.trans hu36)
    · obtain ⟨K, f, L, hK, _, hf36, hlen, _⟩ := reach_bot_depth μ ht h36
      have eK : orb K t = apps f L := orb_of_hd hK
      have hBK : (stopAut μ).obs (orb K t) = true := by
        rw [stopAut, orAut_obs, Bool.or_eq_true]
        right
        rw [eK]
        exact botDepthAut_complete μ L (by rw [← eK]; exact orb_pure ht K) hf36 (by omega)
      exact ⟨K, hBK, fun n _ hn => het ((fire_iff A.obs a t).mpr ⟨n, hn⟩)⟩
  exact not_universal_of_certifiable A.obs a hsound hcomp
    ⟨p, by show p.aut.obs = A.obs; rw [hA], ha, hw⟩

/-- **Arbitrary-Size Left-Only Tail-Parity Impossibility**:
For ANY left-only `TreeAut α` of arbitrary finite size `A.N` and any target `a : α`, if `a`
covers all even `k ≥ μ` OR all odd `k ≥ μ` in the tail `k ↦ A.out (iterL A k A.qS)` (strictly
generalizing period-1 and period-2 to arbitrary periods!), then NO `Package` with `(A, a)` can
witness pure-`S` universality (zero eternal `fold = 36` terms exist!). -/
theorem no_package_of_left_only_tail_parity {α : Type} [DecidableEq α] (A : TreeAut α) (a : α)
    (hL : IsLeftOnly A) (μ : Nat)
    (hpar : (∀ k, μ ≤ k → k % 2 = 0 → A.out (iterL A k A.qS) = a) ∨
            (∀ k, μ ≤ k → k % 2 = 1 → A.out (iterL A k A.qS) = a)) :
    ¬ ∃ p : Package α, p.aut = A ∧ p.a = a ∧ p.Witnesses := by
  rintro ⟨p, hA, ha, hw⟩
  obtain ⟨t, ht, h36, het⟩ := witnesses_needs_bot_eternal hw
  obtain ⟨K, f, L, hK, hf, hf36, hlen, _⟩ := reach_bot_depth μ ht h36
  have eK : orb K t = apps f L := orb_of_hd hK
  obtain ⟨⟨n₀, hsp0⟩, ⟨n₁, hsp1⟩⟩ := spine_len_parity_both (tsize f) (Nat.le_refl _) hf hf36
  have hsteps0 : Steps (apps f L) (apps (orb n₀ f) L) := steps_apps L (orb_to_steps hf n₀)
  have hsteps1 : Steps (apps f L) (apps (orb n₁ f) L) := steps_apps L (orb_to_steps hf n₁)
  obtain ⟨m₀, hm₀⟩ := steps_to_hd ht ((hd_to_steps ht hK).trans hsteps0)
  obtain ⟨m₁, hm₁⟩ := steps_to_hd ht ((hd_to_steps ht hK).trans hsteps1)
  have em₀ : orb m₀ t = apps (orb n₀ f) L := orb_of_hd hm₀
  have em₁ : orb m₁ t = apps (orb n₁ f) L := orb_of_hd hm₁
  have hge₀ : μ ≤ spineLen (orb m₀ t) := by rw [em₀, spineLen_apps, hlen]; omega
  have hge₁ : μ ≤ spineLen (orb m₁ t) := by rw [em₁, spineLen_apps, hlen]; omega
  have hp0 : spineLen (orb m₀ t) % 2 = L.length % 2 := by
    rw [em₀, spineLen_apps]; omega
  have hp1 : spineLen (orb m₁ t) % 2 = (1 + L.length) % 2 := by
    rw [em₁, spineLen_apps]; omega
  rcases hpar with heven | hodd
  · rcases Nat.mod_two_eq_zero_or_one L.length with hL0 | hL1
    · apply het; rw [fire_iff]; refine ⟨m₀, ?_⟩
      show p.aut.out (p.aut.eval (orb m₀ t)) = p.a
      rw [hA, ha, eval_left_only hL (orb_pure ht m₀)]
      exact heven _ hge₀ (by omega)
    · apply het; rw [fire_iff]; refine ⟨m₁, ?_⟩
      show p.aut.out (p.aut.eval (orb m₁ t)) = p.a
      rw [hA, ha, eval_left_only hL (orb_pure ht m₁)]
      exact heven _ hge₁ (by omega)
  · rcases Nat.mod_two_eq_zero_or_one L.length with hL0 | hL1
    · apply het; rw [fire_iff]; refine ⟨m₁, ?_⟩
      show p.aut.out (p.aut.eval (orb m₁ t)) = p.a
      rw [hA, ha, eval_left_only hL (orb_pure ht m₁)]
      exact hodd _ hge₁ (by omega)
    · apply het; rw [fire_iff]; refine ⟨m₀, ?_⟩
      show p.aut.out (p.aut.eval (orb m₀ t)) = p.a
      rw [hA, ha, eval_left_only hL (orb_pure ht m₀)]
      exact hodd _ hge₀ (by omega)

/-! ## Section 2: Root-Parity Collapse & Even-Jump `FirstStable` Walls for `NOR`, `NAND`, `IMP1` -/

/-- Parity formula for `evalTab (apps g M)` when every `w ∈ M` acts as a flip (`x ↦ !x`). -/
theorem evalTab_apps_flip_parity (t00 t01 t10 t11 : Bool) (rFlip : Bool)
    (hflip : (if rFlip then t01 else t00) = true ∧ (if rFlip then t11 else t10) = false) :
    ∀ (M : List Term) (g : Term),
      (∀ w ∈ M, evalTab t00 t01 t10 t11 w = rFlip) →
      evalTab t00 t01 t10 t11 (apps g M) =
        if M.length % 2 = 0 then evalTab t00 t01 t10 t11 g
        else !evalTab t00 t01 t10 t11 g := by
  intro M
  induction M with
  | nil => intro g _; rfl
  | cons w M ih =>
    intro g hM
    have hw : evalTab t00 t01 t10 t11 w = rFlip := hM w List.mem_cons_self
    have hrest : ∀ z ∈ M, evalTab t00 t01 t10 t11 z = rFlip :=
      fun z hz => hM z (List.mem_cons_of_mem w hz)
    have hstep := ih (g ⬝ w) hrest
    have hgw : evalTab t00 t01 t10 t11 (g ⬝ w) = !evalTab t00 t01 t10 t11 g := by
      rw [evalTab_app, hw]
      cases rFlip
      · have h1 : t00 = true := hflip.1
        have h2 : t10 = false := hflip.2
        cases evalTab t00 t01 t10 t11 g <;> simp only [h1, h2] <;> rfl
      · have h1 : t01 = true := hflip.1
        have h2 : t11 = false := hflip.2
        cases evalTab t00 t01 t10 t11 g <;> simp only [h1, h2] <;> rfl
    rw [show apps g (w :: M) = apps (g ⬝ w) M from rfl, hstep, hgw]
    rcases Nat.mod_two_eq_zero_or_one M.length with hm | hm
    · have hm1 : (w :: M).length % 2 = 1 := by simp only [List.length_cons]; omega
      rw [if_pos hm, if_neg (by omega)]
    · have hm1 : (w :: M).length % 2 = 0 := by simp only [List.length_cons]; omega
      rw [if_neg (by omega), if_pos hm1, Bool.not_not]

/-- **`NOR` `(T, F, F, F)` Unconditional False-Root Collapse**:
On ANY stripped `fold = 36` term `g` (`∀ f w, g = f ⬝ w → fold f ≠ 36`), if `evalTab NOR` is
constantly `false` along `orb n g`, then `g` immediately collapses to a frozen `true` reset
argument at its very first `FirstStable` step! -/
theorem nor_forbids_false_root {g : Term} (hg : PureS g) (hg36 : fold g = 36)
    (hmin : ∀ g' w, g = g' ⬝ w → fold g' ≠ 36)
    (hconst : ∀ n, evalTab true false false false (orb n g) = false) :
    ∃ f' w', Steps g (f' ⬝ w') ∧ fold f' = 36 ∧ evalTab true false false false w' = true := by
  obtain ⟨a, b, c, _, _, _, hs, hac36⟩ := first_stable_root_of_bot hg hg36 hmin
  have hs1 : Steps g ((a ⬝ c) ⬝ (b ⬝ c)) := hs.trans (.step (.S a b c) (.refl _))
  obtain ⟨m0, hm0⟩ := steps_to_hd hg hs
  obtain ⟨m1, hm1⟩ := steps_to_hd hg hs1
  have heq0 : evalTab true false false false (S ⬝ a ⬝ b ⬝ c) = false := by
    rw [← orb_of_hd hm0]; exact hconst m0
  have heq1 : evalTab true false false false ((a ⬝ c) ⬝ (b ⬝ c)) = false := by
    rw [← orb_of_hd hm1]; exact hconst m1
  have hbc : evalTab true false false false (b ⬝ c) = true := by
    dsimp only [evalTab] at heq0 heq1 ⊢
    cases ha_b : evalTab true false false false a <;>
    cases hb_b : evalTab true false false false b <;>
    cases hc_b : evalTab true false false false c <;>
    simp_all
  exact ⟨a ⬝ c, b ⬝ c, hs1, hac36, hbc⟩

/-- **`NAND` `(T, T, T, F)` Unconditional True-Root Collapse**:
On ANY stripped `fold = 36` term `g`, if `evalTab NAND` is constantly `true` along `orb n g`,
then `g` immediately collapses to a frozen `false` reset argument at its very first `FirstStable`
step! -/
theorem nand_forbids_true_root {g : Term} (hg : PureS g) (hg36 : fold g = 36)
    (hmin : ∀ g' w, g = g' ⬝ w → fold g' ≠ 36)
    (hconst : ∀ n, evalTab true true true false (orb n g) = true) :
    ∃ f' w', Steps g (f' ⬝ w') ∧ fold f' = 36 ∧ evalTab true true true false w' = false := by
  obtain ⟨a, b, c, _, _, _, hs, hac36⟩ := first_stable_root_of_bot hg hg36 hmin
  have hs1 : Steps g ((a ⬝ c) ⬝ (b ⬝ c)) := hs.trans (.step (.S a b c) (.refl _))
  obtain ⟨m0, hm0⟩ := steps_to_hd hg hs
  obtain ⟨m1, hm1⟩ := steps_to_hd hg hs1
  have heq0 : evalTab true true true false (S ⬝ a ⬝ b ⬝ c) = true := by
    rw [← orb_of_hd hm0]; exact hconst m0
  have heq1 : evalTab true true true false ((a ⬝ c) ⬝ (b ⬝ c)) = true := by
    rw [← orb_of_hd hm1]; exact hconst m1
  have hbc : evalTab true true true false (b ⬝ c) = false := by
    dsimp only [evalTab] at heq0 heq1 ⊢
    cases ha_b : evalTab true true true false a <;>
    cases hb_b : evalTab true true true false b <;>
    cases hc_b : evalTab true true true false c <;>
    simp_all
  exact ⟨a ⬝ c, b ⬝ c, hs1, hac36, hbc⟩

/-- **`IMP1` `(T, T, F, T)` Unconditional True-Root Collapse**:
On ANY stripped `fold = 36` term `g`, if `evalTab IMP1` is constantly `true` along `orb n g`,
then `g` immediately collapses to a frozen `true` reset argument at its very first `FirstStable`
step! -/
theorem imp1_forbids_true_root {g : Term} (hg : PureS g) (hg36 : fold g = 36)
    (hmin : ∀ g' w, g = g' ⬝ w → fold g' ≠ 36)
    (hconst : ∀ n, evalTab true true false true (orb n g) = true) :
    ∃ f' w', Steps g (f' ⬝ w') ∧ fold f' = 36 ∧ evalTab true true false true w' = true := by
  obtain ⟨a, b, c, _, _, _, hs, hac36⟩ := first_stable_root_of_bot hg hg36 hmin
  have hs1 : Steps g ((a ⬝ c) ⬝ (b ⬝ c)) := hs.trans (.step (.S a b c) (.refl _))
  obtain ⟨m0, hm0⟩ := steps_to_hd hg hs
  obtain ⟨m1, hm1⟩ := steps_to_hd hg hs1
  have heq0 : evalTab true true false true (S ⬝ a ⬝ b ⬝ c) = true := by
    rw [← orb_of_hd hm0]; exact hconst m0
  have heq1 : evalTab true true false true ((a ⬝ c) ⬝ (b ⬝ c)) = true := by
    rw [← orb_of_hd hm1]; exact hconst m1
  have hbc : evalTab true true false true (b ⬝ c) = true := by
    dsimp only [evalTab] at heq0 heq1 ⊢
    cases ha_b : evalTab true true false true a <;>
    cases hb_b : evalTab true true false true b <;>
    cases hc_b : evalTab true true false true c <;>
    simp_all
  exact ⟨a ⬝ c, b ⬝ c, hs1, hac36, hbc⟩

/-- **`NOR` Even-Jump `FirstStable` Wall**:
For ANY stripped `fold = 36` term `g` with constant `evalTab NOR` that never collapses to a
frozen `true` reset argument (`hnc`):
1. `evalTab NOR g = true`,
2. at its `FirstStable` step `g →* S ⬝ a ⬝ b ⬝ c`, `fold a = 36`, AND
3. stripping `a` to `apps a₀ M` (`fold a₀ = 36`, minimal) forces **`M.length % 2 = 0`** and
   `∀ n, evalTab NOR (orb n a₀) = true`! -/
theorem nor_even_jump_wall {g : Term} (hg : PureS g) (hg36 : fold g = 36)
    (hmin : ∀ g' w, g = g' ⬝ w → fold g' ≠ 36)
    (hconst : ∀ n, evalTab true false false false (orb n g) = evalTab true false false false g)
    (hnc : ∀ f w L, Steps g (apps (f ⬝ w) L) → fold f = 36 →
             evalTab true false false false w = false) :
    evalTab true false false false g = true ∧
    ∃ a b c a₀ M, PureS a ∧ PureS b ∧ PureS c ∧ PureS a₀ ∧
      Steps g (S ⬝ a ⬝ b ⬝ c) ∧ fold a = 36 ∧ a = apps a₀ M ∧ fold a₀ = 36 ∧
      (∀ f w, a₀ = f ⬝ w → fold f ≠ 36) ∧ M.length % 2 = 0 ∧
      ∀ n, evalTab true false false false (orb n a₀) = true := by
  have hgT : evalTab true false false false g = true := by
    cases h : evalTab true false false false g
    · exfalso
      obtain ⟨f', w', hs', hf'36, hw'⟩ := nor_forbids_false_root hg hg36 hmin (fun n => (hconst n).trans h)
      have hf := hnc f' w' [] hs' hf'36
      rw [hf] at hw'; cases hw'
    · rfl
  obtain ⟨a, b, c, ha, hb, hc, hs, hac36⟩ := first_stable_root_of_bot hg hg36 hmin
  have hs1 : Steps g ((a ⬝ c) ⬝ (b ⬝ c)) := hs.trans (.step (.S a b c) (.refl _))
  have hbc : evalTab true false false false (b ⬝ c) = false := hnc (a ⬝ c) (b ⬝ c) [] hs1 hac36
  obtain ⟨m0, hm0⟩ := steps_to_hd hg hs
  have hconstS : ∀ n, evalTab true false false false (orb n (S ⬝ a ⬝ b ⬝ c)) = true := by
    intro n
    have e : orb (m0 + n) g = orb n (S ⬝ a ⬝ b ⬝ c) := by rw [orb_add, orb_of_hd hm0]
    rw [← e, hconst, hgT]
  have hfa36 : fold a = 36 := by
    rcases Nat.decEq (fold a) 36 with hane | h36
    · exfalso
      obtain ⟨f', w', hs', hf'36, hw'⟩ :=
        nor_forbids_delta1 ha hb hc hac36 hane hbc (fun n => (hconstS n).trans (hconstS 0).symm)
      have hf := hnc f' w' [b ⬝ c] (hs1.trans (steps_apps [b ⬝ c] hs')) hf'36
      rw [hf] at hw'; cases hw'
    · exact h36
  have hcF : evalTab true false false false c = false :=
    hnc a c [b ⬝ c] hs1 hfa36
  obtain ⟨a₀, M, ea, ha₀, ha₀36, ha₀min⟩ := max_bot_strip a ha hfa36
  have hMfalse : ∀ w ∈ M, evalTab true false false false w = false := by
    have hM_all : ∀ (N : List Term) (u : Term), PureS (apps u N) → fold u = 36 →
        (∀ f w L, Steps (apps u N) (apps (f ⬝ w) L) → fold f = 36 →
          evalTab true false false false w = false) →
        ∀ w ∈ N, evalTab true false false false w = false := by
      intro N
      induction N with
      | nil => intro _ _ _ _ _ h; cases h
      | cons w N ih =>
        intro u hu hu36 hncU z hz
        rcases List.mem_cons.mp hz with e | hmem
        · subst e; exact hncU u z N (.refl _) hu36
        · exact ih (u ⬝ w) hu (fold_app_36 hu36 (pure_head_of_apps N hu).app_inv.2) hncU z hmem
    refine hM_all M a₀ (ea ▸ ha) ha₀36 (fun f w L hst hf36 => ?_)
    have hst' : Steps g (apps (f ⬝ w) (L ++ [c, b ⬝ c])) := by
      have h1 : Steps a (apps (f ⬝ w) L) := ea ▸ hst
      have h2 : Steps ((a ⬝ c) ⬝ (b ⬝ c)) (apps (apps (f ⬝ w) L) [c, b ⬝ c]) :=
        steps_apps [c, b ⬝ c] h1
      rw [apps_append] at h2
      exact hs1.trans h2
    exact hnc f w (L ++ [c, b ⬝ c]) hst' hf36
  have hAllF : ∀ w ∈ (M ++ [c, b ⬝ c]), evalTab true false false false w = false := by
    intro w hw
    rcases List.mem_append.mp hw with hm | hcb
    · exact hMfalse w hm
    · rcases List.mem_cons.mp hcb with rfl | hcb'
      · exact hcF
      · rcases List.mem_cons.mp hcb' with rfl | hnil
        · exact hbc
        · cases hnil
  have hconst_a₀ : ∀ n, evalTab true false false false (orb n a₀) =
                         evalTab true false false false a₀ := by
    intro n
    have hs_n : Steps g (apps (orb n a₀) (M ++ [c, b ⬝ c])) := by
      have h1 : Steps ((a ⬝ c) ⬝ (b ⬝ c)) (apps a₀ (M ++ [c, b ⬝ c])) := by
        rw [← apps_append, ← ea]; exact .refl _
      exact hs1.trans (h1.trans (steps_apps (M ++ [c, b ⬝ c]) (orb_to_steps ha₀ n)))
    have hs_0 : Steps g (apps a₀ (M ++ [c, b ⬝ c])) := by
      have h1 : Steps ((a ⬝ c) ⬝ (b ⬝ c)) (apps a₀ (M ++ [c, b ⬝ c])) := by
        rw [← apps_append, ← ea]; exact .refl _
      exact hs1.trans h1
    obtain ⟨k0, hk0⟩ := steps_to_hd hg hs_0
    obtain ⟨kn, hkn⟩ := steps_to_hd hg hs_n
    have heq : evalTab true false false false (apps (orb n a₀) (M ++ [c, b ⬝ c])) =
               evalTab true false false false (apps a₀ (M ++ [c, b ⬝ c])) := by
      rw [← orb_of_hd hkn, ← orb_of_hd hk0, hconst kn, hconst k0]
    exact evalTab_apps_inj true false false false false ⟨rfl, rfl⟩ (M ++ [c, b ⬝ c]) hAllF heq
  have ha₀T : evalTab true false false false a₀ = true := by
    cases h : evalTab true false false false a₀
    · exfalso
      obtain ⟨f', w', hs', hf'36, hw'⟩ :=
        nor_forbids_false_root ha₀ ha₀36 ha₀min (fun n => (hconst_a₀ n).trans h)
      have hst' : Steps g (apps (f' ⬝ w') (M ++ [c, b ⬝ c])) := by
        have h1 : Steps ((a ⬝ c) ⬝ (b ⬝ c)) (apps a₀ (M ++ [c, b ⬝ c])) := by
          rw [← apps_append, ← ea]; exact .refl _
        exact hs1.trans (h1.trans (steps_apps (M ++ [c, b ⬝ c]) hs'))
      have hf := hnc f' w' (M ++ [c, b ⬝ c]) hst' hf'36
      rw [hf] at hw'; cases hw'
    · rfl
  have hMeven : M.length % 2 = 0 := by
    have hs_0 : Steps g (apps a₀ (M ++ [c, b ⬝ c])) := by
      have h1 : Steps ((a ⬝ c) ⬝ (b ⬝ c)) (apps a₀ (M ++ [c, b ⬝ c])) := by
        rw [← apps_append, ← ea]; exact .refl _
      exact hs1.trans h1
    obtain ⟨k0, hk0⟩ := steps_to_hd hg hs_0
    have hev : evalTab true false false false (apps a₀ (M ++ [c, b ⬝ c])) = true := by
      rw [← orb_of_hd hk0, hconst k0, hgT]
    have hpar := evalTab_apps_flip_parity true false false false false ⟨rfl, rfl⟩
      (M ++ [c, b ⬝ c]) a₀ hAllF
    rw [hev, ha₀T] at hpar
    have hlen : (M ++ [c, b ⬝ c]).length = M.length + 2 := by simp
    rw [hlen] at hpar
    rcases Nat.mod_two_eq_zero_or_one M.length with h0 | h1
    · exact h0
    · exfalso
      have hodd : (M.length + 2) % 2 ≠ 0 := by omega
      rw [if_neg hodd] at hpar; cases hpar
  exact ⟨hgT, a, b, c, a₀, M, ha, hb, hc, ha₀, hs, hfa36, ea, ha₀36, ha₀min, hMeven,
    fun n => (hconst_a₀ n).trans ha₀T⟩

/-- **`NAND` Even-Jump `FirstStable` Wall**: exact analogue for `NAND` `(T, T, T, F)`. -/
theorem nand_even_jump_wall {g : Term} (hg : PureS g) (hg36 : fold g = 36)
    (hmin : ∀ g' w, g = g' ⬝ w → fold g' ≠ 36)
    (hconst : ∀ n, evalTab true true true false (orb n g) = evalTab true true true false g)
    (hnc : ∀ f w L, Steps g (apps (f ⬝ w) L) → fold f = 36 →
             evalTab true true true false w = true) :
    evalTab true true true false g = false ∧
    ∃ a b c a₀ M, PureS a ∧ PureS b ∧ PureS c ∧ PureS a₀ ∧
      Steps g (S ⬝ a ⬝ b ⬝ c) ∧ fold a = 36 ∧ a = apps a₀ M ∧ fold a₀ = 36 ∧
      (∀ f w, a₀ = f ⬝ w → fold f ≠ 36) ∧ M.length % 2 = 0 ∧
      ∀ n, evalTab true true true false (orb n a₀) = false := by
  have hgF : evalTab true true true false g = false := by
    cases h : evalTab true true true false g
    · rfl
    · exfalso
      obtain ⟨f', w', hs', hf'36, hw'⟩ := nand_forbids_true_root hg hg36 hmin (fun n => (hconst n).trans h)
      have ht := hnc f' w' [] hs' hf'36
      rw [ht] at hw'; cases hw'
  obtain ⟨a, b, c, ha, hb, hc, hs, hac36⟩ := first_stable_root_of_bot hg hg36 hmin
  have hs1 : Steps g ((a ⬝ c) ⬝ (b ⬝ c)) := hs.trans (.step (.S a b c) (.refl _))
  have hbc : evalTab true true true false (b ⬝ c) = true := hnc (a ⬝ c) (b ⬝ c) [] hs1 hac36
  obtain ⟨m0, hm0⟩ := steps_to_hd hg hs
  have hconstS : ∀ n, evalTab true true true false (orb n (S ⬝ a ⬝ b ⬝ c)) = false := by
    intro n
    have e : orb (m0 + n) g = orb n (S ⬝ a ⬝ b ⬝ c) := by rw [orb_add, orb_of_hd hm0]
    rw [← e, hconst, hgF]
  have hfa36 : fold a = 36 := by
    rcases Nat.decEq (fold a) 36 with hane | h36
    · exfalso
      obtain ⟨f', w', hs', hf'36, hw'⟩ :=
        nand_forbids_delta1 ha hb hc hac36 hane hbc (fun n => (hconstS n).trans (hconstS 0).symm)
      have ht := hnc f' w' [b ⬝ c] (hs1.trans (steps_apps [b ⬝ c] hs')) hf'36
      rw [ht] at hw'; cases hw'
    · exact h36
  have hcT : evalTab true true true false c = true := hnc a c [b ⬝ c] hs1 hfa36
  obtain ⟨a₀, M, ea, ha₀, ha₀36, ha₀min⟩ := max_bot_strip a ha hfa36
  have hMtrue : ∀ w ∈ M, evalTab true true true false w = true := by
    have hM_all : ∀ (N : List Term) (u : Term), PureS (apps u N) → fold u = 36 →
        (∀ f w L, Steps (apps u N) (apps (f ⬝ w) L) → fold f = 36 →
          evalTab true true true false w = true) →
        ∀ w ∈ N, evalTab true true true false w = true := by
      intro N
      induction N with
      | nil => intro _ _ _ _ _ h; cases h
      | cons w N ih =>
        intro u hu hu36 hncU z hz
        rcases List.mem_cons.mp hz with e | hmem
        · subst e; exact hncU u z N (.refl _) hu36
        · exact ih (u ⬝ w) hu (fold_app_36 hu36 (pure_head_of_apps N hu).app_inv.2) hncU z hmem
    refine hM_all M a₀ (ea ▸ ha) ha₀36 (fun f w L hst hf36 => ?_)
    have hst' : Steps g (apps (f ⬝ w) (L ++ [c, b ⬝ c])) := by
      have h2 : Steps ((a ⬝ c) ⬝ (b ⬝ c)) (apps (apps (f ⬝ w) L) [c, b ⬝ c]) :=
        steps_apps [c, b ⬝ c] (ea ▸ hst)
      rw [apps_append] at h2
      exact hs1.trans h2
    exact hnc f w (L ++ [c, b ⬝ c]) hst' hf36
  have hAllT : ∀ w ∈ (M ++ [c, b ⬝ c]), evalTab true true true false w = true := by
    intro w hw
    rcases List.mem_append.mp hw with hm | hcb
    · exact hMtrue w hm
    · rcases List.mem_cons.mp hcb with rfl | hcb'
      · exact hcT
      · rcases List.mem_cons.mp hcb' with rfl | hnil
        · exact hbc
        · cases hnil
  have hconst_a₀ : ∀ n, evalTab true true true false (orb n a₀) =
                         evalTab true true true false a₀ := by
    intro n
    have h1 : Steps ((a ⬝ c) ⬝ (b ⬝ c)) (apps a₀ (M ++ [c, b ⬝ c])) := by
      rw [← apps_append, ← ea]; exact .refl _
    obtain ⟨k0, hk0⟩ := steps_to_hd hg (hs1.trans h1)
    obtain ⟨kn, hkn⟩ := steps_to_hd hg (hs1.trans (h1.trans (steps_apps (M ++ [c, b ⬝ c]) (orb_to_steps ha₀ n))))
    have heq : evalTab true true true false (apps (orb n a₀) (M ++ [c, b ⬝ c])) =
               evalTab true true true false (apps a₀ (M ++ [c, b ⬝ c])) := by
      rw [← orb_of_hd hkn, ← orb_of_hd hk0, hconst kn, hconst k0]
    exact evalTab_apps_inj true true true false true ⟨rfl, rfl⟩ (M ++ [c, b ⬝ c]) hAllT heq
  have ha₀F : evalTab true true true false a₀ = false := by
    cases h : evalTab true true true false a₀
    · rfl
    · exfalso
      obtain ⟨f', w', hs', hf'36, hw'⟩ :=
        nand_forbids_true_root ha₀ ha₀36 ha₀min (fun n => (hconst_a₀ n).trans h)
      have h1 : Steps ((a ⬝ c) ⬝ (b ⬝ c)) (apps a₀ (M ++ [c, b ⬝ c])) := by
        rw [← apps_append, ← ea]; exact .refl _
      have ht := hnc f' w' (M ++ [c, b ⬝ c]) (hs1.trans (h1.trans (steps_apps (M ++ [c, b ⬝ c]) hs'))) hf'36
      rw [ht] at hw'; cases hw'
  have hMeven : M.length % 2 = 0 := by
    have h1 : Steps ((a ⬝ c) ⬝ (b ⬝ c)) (apps a₀ (M ++ [c, b ⬝ c])) := by
      rw [← apps_append, ← ea]; exact .refl _
    obtain ⟨k0, hk0⟩ := steps_to_hd hg (hs1.trans h1)
    have hev : evalTab true true true false (apps a₀ (M ++ [c, b ⬝ c])) = false := by
      rw [← orb_of_hd hk0, hconst k0, hgF]
    have hpar := evalTab_apps_flip_parity true true true false true ⟨rfl, rfl⟩
      (M ++ [c, b ⬝ c]) a₀ hAllT
    rw [hev, ha₀F] at hpar
    have hlen : (M ++ [c, b ⬝ c]).length = M.length + 2 := by simp
    rw [hlen] at hpar
    rcases Nat.mod_two_eq_zero_or_one M.length with h0 | h1
    · exact h0
    · exfalso
      have hodd : (M.length + 2) % 2 ≠ 0 := by omega
      rw [if_neg hodd] at hpar; cases hpar
  exact ⟨hgF, a, b, c, a₀, M, ha, hb, hc, ha₀, hs, hfa36, ea, ha₀36, ha₀min, hMeven,
    fun n => (hconst_a₀ n).trans ha₀F⟩

/-- **`IMP1` Even-Jump `FirstStable` Wall**: exact analogue for `IMP1` `(T, T, F, T)`. -/
theorem imp1_even_jump_wall {g : Term} (hg : PureS g) (hg36 : fold g = 36)
    (hmin : ∀ g' w, g = g' ⬝ w → fold g' ≠ 36)
    (hconst : ∀ n, evalTab true true false true (orb n g) = evalTab true true false true g)
    (hnc : ∀ f w L, Steps g (apps (f ⬝ w) L) → fold f = 36 →
             evalTab true true false true w = false) :
    evalTab true true false true g = false ∧
    ∃ a b c a₀ M, PureS a ∧ PureS b ∧ PureS c ∧ PureS a₀ ∧
      Steps g (S ⬝ a ⬝ b ⬝ c) ∧ fold a = 36 ∧ a = apps a₀ M ∧ fold a₀ = 36 ∧
      (∀ f w, a₀ = f ⬝ w → fold f ≠ 36) ∧ M.length % 2 = 0 ∧
      ∀ n, evalTab true true false true (orb n a₀) = false := by
  have hgF : evalTab true true false true g = false := by
    cases h : evalTab true true false true g
    · rfl
    · exfalso
      obtain ⟨f', w', hs', hf'36, hw'⟩ := imp1_forbids_true_root hg hg36 hmin (fun n => (hconst n).trans h)
      have hf := hnc f' w' [] hs' hf'36
      rw [hf] at hw'; cases hw'
  obtain ⟨a, b, c, ha, hb, hc, hs, hac36⟩ := first_stable_root_of_bot hg hg36 hmin
  have hs1 : Steps g ((a ⬝ c) ⬝ (b ⬝ c)) := hs.trans (.step (.S a b c) (.refl _))
  have hbc : evalTab true true false true (b ⬝ c) = false := hnc (a ⬝ c) (b ⬝ c) [] hs1 hac36
  obtain ⟨m0, hm0⟩ := steps_to_hd hg hs
  have hconstS : ∀ n, evalTab true true false true (orb n (S ⬝ a ⬝ b ⬝ c)) = false := by
    intro n
    have e : orb (m0 + n) g = orb n (S ⬝ a ⬝ b ⬝ c) := by rw [orb_add, orb_of_hd hm0]
    rw [← e, hconst, hgF]
  have hfa36 : fold a = 36 := by
    rcases Nat.decEq (fold a) 36 with hane | h36
    · exfalso
      obtain ⟨f', w', hs', hf'36, hw'⟩ :=
        imp1_forbids_delta1 ha hb hc hac36 hane hbc (fun n => (hconstS n).trans (hconstS 0).symm)
      have hf := hnc f' w' [b ⬝ c] (hs1.trans (steps_apps [b ⬝ c] hs')) hf'36
      rw [hf] at hw'; cases hw'
    · exact h36
  have hcF : evalTab true true false true c = false := hnc a c [b ⬝ c] hs1 hfa36
  obtain ⟨a₀, M, ea, ha₀, ha₀36, ha₀min⟩ := max_bot_strip a ha hfa36
  have hMfalse : ∀ w ∈ M, evalTab true true false true w = false := by
    have hM_all : ∀ (N : List Term) (u : Term), PureS (apps u N) → fold u = 36 →
        (∀ f w L, Steps (apps u N) (apps (f ⬝ w) L) → fold f = 36 →
          evalTab true true false true w = false) →
        ∀ w ∈ N, evalTab true true false true w = false := by
      intro N
      induction N with
      | nil => intro _ _ _ _ _ h; cases h
      | cons w N ih =>
        intro u hu hu36 hncU z hz
        rcases List.mem_cons.mp hz with e | hmem
        · subst e; exact hncU u z N (.refl _) hu36
        · exact ih (u ⬝ w) hu (fold_app_36 hu36 (pure_head_of_apps N hu).app_inv.2) hncU z hmem
    refine hM_all M a₀ (ea ▸ ha) ha₀36 (fun f w L hst hf36 => ?_)
    have hst' : Steps g (apps (f ⬝ w) (L ++ [c, b ⬝ c])) := by
      have h2 : Steps ((a ⬝ c) ⬝ (b ⬝ c)) (apps (apps (f ⬝ w) L) [c, b ⬝ c]) :=
        steps_apps [c, b ⬝ c] (ea ▸ hst)
      rw [apps_append] at h2
      exact hs1.trans h2
    exact hnc f w (L ++ [c, b ⬝ c]) hst' hf36
  have hAllF : ∀ w ∈ (M ++ [c, b ⬝ c]), evalTab true true false true w = false := by
    intro w hw
    rcases List.mem_append.mp hw with hm | hcb
    · exact hMfalse w hm
    · rcases List.mem_cons.mp hcb with rfl | hcb'
      · exact hcF
      · rcases List.mem_cons.mp hcb' with rfl | hnil
        · exact hbc
        · cases hnil
  have hconst_a₀ : ∀ n, evalTab true true false true (orb n a₀) =
                         evalTab true true false true a₀ := by
    intro n
    have h1 : Steps ((a ⬝ c) ⬝ (b ⬝ c)) (apps a₀ (M ++ [c, b ⬝ c])) := by
      rw [← apps_append, ← ea]; exact .refl _
    obtain ⟨k0, hk0⟩ := steps_to_hd hg (hs1.trans h1)
    obtain ⟨kn, hkn⟩ := steps_to_hd hg (hs1.trans (h1.trans (steps_apps (M ++ [c, b ⬝ c]) (orb_to_steps ha₀ n))))
    have heq : evalTab true true false true (apps (orb n a₀) (M ++ [c, b ⬝ c])) =
               evalTab true true false true (apps a₀ (M ++ [c, b ⬝ c])) := by
      rw [← orb_of_hd hkn, ← orb_of_hd hk0, hconst kn, hconst k0]
    exact evalTab_apps_inj true true false true false ⟨rfl, rfl⟩ (M ++ [c, b ⬝ c]) hAllF heq
  have ha₀F : evalTab true true false true a₀ = false := by
    cases h : evalTab true true false true a₀
    · rfl
    · exfalso
      obtain ⟨f', w', hs', hf'36, hw'⟩ :=
        imp1_forbids_true_root ha₀ ha₀36 ha₀min (fun n => (hconst_a₀ n).trans h)
      have h1 : Steps ((a ⬝ c) ⬝ (b ⬝ c)) (apps a₀ (M ++ [c, b ⬝ c])) := by
        rw [← apps_append, ← ea]; exact .refl _
      have hf := hnc f' w' (M ++ [c, b ⬝ c]) (hs1.trans (h1.trans (steps_apps (M ++ [c, b ⬝ c]) hs'))) hf'36
      rw [hf] at hw'; cases hw'
  have hMeven : M.length % 2 = 0 := by
    have h1 : Steps ((a ⬝ c) ⬝ (b ⬝ c)) (apps a₀ (M ++ [c, b ⬝ c])) := by
      rw [← apps_append, ← ea]; exact .refl _
    obtain ⟨k0, hk0⟩ := steps_to_hd hg (hs1.trans h1)
    have hev : evalTab true true false true (apps a₀ (M ++ [c, b ⬝ c])) = false := by
      rw [← orb_of_hd hk0, hconst k0, hgF]
    have hpar := evalTab_apps_flip_parity true true false true false ⟨rfl, rfl⟩
      (M ++ [c, b ⬝ c]) a₀ hAllF
    rw [hev, ha₀F] at hpar
    have hlen : (M ++ [c, b ⬝ c]).length = M.length + 2 := by simp
    rw [hlen] at hpar
    rcases Nat.mod_two_eq_zero_or_one M.length with h0 | h1
    · exact h0
    · exfalso
      have hodd : (M.length + 2) % 2 ≠ 0 := by omega
      rw [if_neg hodd] at hpar; cases hpar
  exact ⟨hgF, a, b, c, a₀, M, ha, hb, hc, ha₀, hs, hfa36, ea, ha₀36, ha₀min, hMeven,
    fun n => (hconst_a₀ n).trans ha₀F⟩

/-! ## Section 3: Exact Mirror-Image `FirstStable` Wall for `IMP2` (`(T, F, T, T)`) Target-`false` -/

/-- **`IMP2` `(T, F, T, T)` Mirror Wall (`fold a = 36` Forbidden)**:
On ANY constant-`true` `IMP2` step `S ⬝ a ⬝ b ⬝ c → (a ⬝ c) ⬝ (b ⬝ c)` with uncollapsed
`evalTab IMP2 (b ⬝ c) = true`, **`evalTab IMP2 c = false` ALWAYS** — so whenever `fold a = 36`,
`c` is immediately a frozen `IMP2` reset element (`OutConst`)! -/
theorem imp2_forbids_fold_a_36 {a b c : Term}
    (h0 : evalTab true false true true (S ⬝ a ⬝ b ⬝ c) = true)
    (h1 : evalTab true false true true ((a ⬝ c) ⬝ (b ⬝ c)) = true)
    (hbc : evalTab true false true true (b ⬝ c) = true) :
    evalTab true false true true c = false := by
  dsimp only [evalTab] at h0 h1 hbc ⊢
  cases ha_b : evalTab true false true true a <;>
  cases hb_b : evalTab true false true true b <;>
  cases hc_b : evalTab true false true true c <;>
  simp_all

/-- **`IMP2` `(T, F, T, T)` Delta-1 Second-Step Reset**:
If `S ⬝ a ⬝ b ⬝ c` stays constant `true` under `IMP2` with uncollapsed `b ⬝ c = true`,
`fold (a ⬝ c) = 36`, `fold a ≠ 36` (`a →* S ⬝ x ⬝ y`), and `fold (x ⬝ c) ≠ 36`
(`x ⬝ c →* S ⬝ u ⬝ w`), then **`evalTab IMP2 (w ⬝ (y ⬝ c)) = false`** (the `IMP2` reset bit!),
immediately collapsing whenever `fold (u ⬝ (y ⬝ c)) = 36`. -/
theorem imp2_delta1_forces_reset_w {a b c x y u w : Term}
    (ha : PureS a) (hb : PureS b) (hc : PureS c)
    (hbc : evalTab true false true true (b ⬝ c) = true)
    (hsxy : Steps a (S ⬝ x ⬝ y))
    (hsuw : Steps (x ⬝ c) (S ⬝ u ⬝ w))
    (hconst : ∀ n, evalTab true false true true (orb n (S ⬝ a ⬝ b ⬝ c)) = true) :
    evalTab true false true true c = false ∧
    evalTab true false true true (w ⬝ (y ⬝ c)) = false := by
  have hS : PureS (S ⬝ a ⬝ b ⬝ c) := .app (.app (.app .S ha) hb) hc
  have hstep1 : Steps (S ⬝ a ⬝ b ⬝ c) ((a ⬝ c) ⬝ (b ⬝ c)) := .step (.S a b c) (.refl _)
  obtain ⟨m1, hm1⟩ := steps_to_hd hS hstep1
  have heq0 : evalTab true false true true (S ⬝ a ⬝ b ⬝ c) = true := hconst 0
  have heq1 : evalTab true false true true ((a ⬝ c) ⬝ (b ⬝ c)) = true := by
    rw [← orb_of_hd hm1]; exact hconst m1
  have hcF : evalTab true false true true c = false := imp2_forbids_fold_a_36 heq0 heq1 hbc
  have hycT : evalTab true false true true (y ⬝ c) = true := by
    rw [evalTab_app, hcF]; cases evalTab true false true true y <;> rfl
  have hs_ac_xy : Steps (a ⬝ c) ((x ⬝ c) ⬝ (y ⬝ c)) :=
    (steps_apps [c] hsxy).trans (.step (.S x y c) (.refl _))
  have hs_suw : Steps (S ⬝ a ⬝ b ⬝ c) ((S ⬝ u ⬝ w ⬝ (y ⬝ c)) ⬝ (b ⬝ c)) :=
    hstep1.trans (steps_apps [b ⬝ c] (hs_ac_xy.trans (steps_apps [y ⬝ c] hsuw)))
  have hs_uw : Steps (S ⬝ a ⬝ b ⬝ c) (((u ⬝ (y ⬝ c)) ⬝ (w ⬝ (y ⬝ c))) ⬝ (b ⬝ c)) :=
    hs_suw.trans (steps_apps [b ⬝ c] (.step (.S u w (y ⬝ c)) (.refl _)))
  obtain ⟨m2, hm2⟩ := steps_to_hd hS hs_suw
  obtain ⟨m3, hm3⟩ := steps_to_hd hS hs_uw
  have heq2 : evalTab true false true true ((S ⬝ u ⬝ w ⬝ (y ⬝ c)) ⬝ (b ⬝ c)) = true := by
    rw [← orb_of_hd hm2]; exact hconst m2
  have heq3 : evalTab true false true true (((u ⬝ (y ⬝ c)) ⬝ (w ⬝ (y ⬝ c))) ⬝ (b ⬝ c)) = true := by
    rw [← orb_of_hd hm3]; exact hconst m3
  have hwF : evalTab true false true true (w ⬝ (y ⬝ c)) = false := by
    rw [evalTab_app, hbc] at heq2 heq3
    rw [evalTab_app, hycT] at heq2
    rw [evalTab_app, evalTab_app, hycT, evalTab_app, hycT] at heq3
    dsimp only [evalTab] at heq2 heq3
    rw [evalTab_app, hycT]
    cases hu_b : evalTab true false true true u <;>
    cases hw_b : evalTab true false true true w <;>
    simp_all
  exact ⟨hcF, hwF⟩

/-! ## Section 4: Exact `OddThird` Characterization of `LEAF-MOD2` (`XNOR` `(T, F, F, T)`) -/

/-- Number of leaves (`S`, `K`, `I`) in a term. -/
def leaves : Term → Nat
  | .S => 1
  | .K => 1
  | .I => 1
  | .app f x => leaves f + leaves x

/-- `evalTab true false false true` (`XNOR` / `LEAF-MOD2`) equals `decide (leaves t % 2 = 0)` on
all closed pure-`S` terms. -/
theorem evalTab_xnor_eq_leaves : ∀ {t : Term}, PureS t →
    evalTab true false false true t = decide (leaves t % 2 = 0) := by
  intro t ht
  induction t with
  | S => rfl
  | K => exact absurd ht PureS.not_K
  | I => exact absurd ht PureS.not_I
  | app f x ihf ihx =>
    rw [evalTab_app, ihf ht.app_inv.1, ihx ht.app_inv.2]
    show (match decide (leaves f % 2 = 0), decide (leaves x % 2 = 0) with
          | false, false => true | false, true => false
          | true, false => false | true, true => true) =
         decide ((leaves f + leaves x) % 2 = 0)
    rcases Nat.mod_two_eq_zero_or_one (leaves f) with hf | hf <;>
    rcases Nat.mod_two_eq_zero_or_one (leaves x) with hx | hx
    · have h1 : decide (leaves f % 2 = 0) = true := decide_eq_true hf
      have h2 : decide (leaves x % 2 = 0) = true := decide_eq_true hx
      have h3 : decide ((leaves f + leaves x) % 2 = 0) = true := decide_eq_true (by omega)
      rw [h1, h2, h3]
    · have h1 : decide (leaves f % 2 = 0) = true := decide_eq_true hf
      have h2 : decide (leaves x % 2 = 0) = false := decide_eq_false (by omega)
      have h3 : decide ((leaves f + leaves x) % 2 = 0) = false := decide_eq_false (by omega)
      rw [h1, h2, h3]
    · have h1 : decide (leaves f % 2 = 0) = false := decide_eq_false (by omega)
      have h2 : decide (leaves x % 2 = 0) = true := decide_eq_true hx
      have h3 : decide ((leaves f + leaves x) % 2 = 0) = false := decide_eq_false (by omega)
      rw [h1, h2, h3]
    · have h1 : decide (leaves f % 2 = 0) = false := decide_eq_false (by omega)
      have h2 : decide (leaves x % 2 = 0) = false := decide_eq_false (by omega)
      have h3 : decide ((leaves f + leaves x) % 2 = 0) = true := decide_eq_true (by omega)
      rw [h1, h2, h3]

theorem leaves_apps : ∀ (L : List Term) (u : Term),
    leaves (apps u L) = leaves u + (L.map leaves).sum := by
  intro L
  induction L with
  | nil => intro u; simp [apps]
  | cons w L ih =>
    intro u
    rw [show apps u (w :: L) = apps (u ⬝ w) L from rfl, ih]
    show leaves u + leaves w + (L.map leaves).sum = leaves u + (leaves w + (L.map leaves).sum)
    omega

/-- **Exact `LEAF-MOD2` Step Law**: a head step `apps (S ⬝ a ⬝ b ⬝ c) L → apps ((a ⬝ c) ⬝ (b ⬝ c)) L`
preserves `LEAF-MOD2` (`XNOR`) **iff** `leaves c` is **odd** (`leaves c % 2 = 1`). -/
theorem xnor_step_iff_odd_third {a b c : Term} {L : List Term}
    (hp : PureS (apps (S ⬝ a ⬝ b ⬝ c) L)) :
    evalTab true false false true (apps (S ⬝ a ⬝ b ⬝ c) L) =
    evalTab true false false true (apps ((a ⬝ c) ⬝ (b ⬝ c)) L) ↔ leaves c % 2 = 1 := by
  have hp' : PureS (apps ((a ⬝ c) ⬝ (b ⬝ c)) L) :=
    InfNF.steps_pure hp (steps_apps L (.step (.S a b c) (.refl _)))
  rw [evalTab_xnor_eq_leaves hp, evalTab_xnor_eq_leaves hp', leaves_apps, leaves_apps]
  have h1 : leaves (S ⬝ a ⬝ b ⬝ c) = 1 + leaves a + leaves b + leaves c := by
    simp only [leaves]
  have h2 : leaves ((a ⬝ c) ⬝ (b ⬝ c)) = leaves a + leaves c + (leaves b + leaves c) := by
    simp only [leaves]
  rw [h1, h2]
  constructor
  · intro heq
    rcases Nat.mod_two_eq_zero_or_one (leaves c) with hc0 | hc1
    · exfalso
      rcases Nat.mod_two_eq_zero_or_one (leaves a + leaves b + (L.map leaves).sum) with hs0 | hs1
      · have d1 : decide ((1 + leaves a + leaves b + leaves c + (L.map leaves).sum) % 2 = 0) = false :=
          decide_eq_false (by omega)
        have d2 : decide ((leaves a + leaves c + (leaves b + leaves c) + (L.map leaves).sum) % 2 = 0) = true :=
          decide_eq_true (by omega)
        rw [d1, d2] at heq; cases heq
      · have d1 : decide ((1 + leaves a + leaves b + leaves c + (L.map leaves).sum) % 2 = 0) = true :=
          decide_eq_true (by omega)
        have d2 : decide ((leaves a + leaves c + (leaves b + leaves c) + (L.map leaves).sum) % 2 = 0) = false :=
          decide_eq_false (by omega)
        rw [d1, d2] at heq; cases heq
    · exact hc1
  · intro hc1
    rcases Nat.mod_two_eq_zero_or_one (leaves a + leaves b + (L.map leaves).sum) with hs0 | hs1
    · have d1 : decide ((1 + leaves a + leaves b + leaves c + (L.map leaves).sum) % 2 = 0) = true :=
        decide_eq_true (by omega)
      have d2 : decide ((leaves a + leaves c + (leaves b + leaves c) + (L.map leaves).sum) % 2 = 0) = true :=
        decide_eq_true (by omega)
      rw [d1, d2]
    · have d1 : decide ((1 + leaves a + leaves b + leaves c + (L.map leaves).sum) % 2 = 0) = false :=
        decide_eq_false (by omega)
      have d2 : decide ((leaves a + leaves c + (leaves b + leaves c) + (L.map leaves).sum) % 2 = 0) = false :=
        decide_eq_false (by omega)
      rw [d1, d2]

/-- **`LEAF-MOD2` Delta-1 Even-`y` Constraint**:
On any `LEAF-MOD2`-constant `FirstStable` root-step `S ⬝ a ⬝ b ⬝ c → (a ⬝ c) ⬝ (b ⬝ c)` with
`fold (a ⬝ c) = 36`, `fold a ≠ 36` (`a →* S ⬝ x ⬝ y`), and `fold (x ⬝ c) ≠ 36`
(`x ⬝ c →* S ⬝ u ⬝ w`), **`leaves c` MUST be odd AND `leaves y` MUST be even**! -/
theorem xnor_delta1_even_y {a b c x y u w : Term}
    (ha : PureS a) (hb : PureS b) (hc : PureS c)
    (hsxy : Steps a (S ⬝ x ⬝ y))
    (hsuw : Steps (x ⬝ c) (S ⬝ u ⬝ w))
    (hconst : ∀ n, evalTab true false false true (orb n (S ⬝ a ⬝ b ⬝ c)) =
                   evalTab true false false true (S ⬝ a ⬝ b ⬝ c)) :
    leaves c % 2 = 1 ∧ leaves y % 2 = 0 := by
  have hS : PureS (S ⬝ a ⬝ b ⬝ c) := .app (.app (.app .S ha) hb) hc
  have hstep1 : Steps (S ⬝ a ⬝ b ⬝ c) ((a ⬝ c) ⬝ (b ⬝ c)) := .step (.S a b c) (.refl _)
  obtain ⟨m1, hm1⟩ := steps_to_hd hS hstep1
  have heq1 : evalTab true false false true (apps (S ⬝ a ⬝ b ⬝ c) []) =
              evalTab true false false true (apps ((a ⬝ c) ⬝ (b ⬝ c)) []) := by
    show evalTab true false false true (S ⬝ a ⬝ b ⬝ c) = evalTab true false false true ((a ⬝ c) ⬝ (b ⬝ c))
    rw [← orb_of_hd hm1, hconst m1]
  have hc1 : leaves c % 2 = 1 := (xnor_step_iff_odd_third (L := []) hS).mp heq1
  have hs_ac_xy : Steps (a ⬝ c) ((x ⬝ c) ⬝ (y ⬝ c)) :=
    (steps_apps [c] hsxy).trans (.step (.S x y c) (.refl _))
  have hs_suw : Steps (S ⬝ a ⬝ b ⬝ c) (apps (S ⬝ u ⬝ w ⬝ (y ⬝ c)) [b ⬝ c]) :=
    hstep1.trans (steps_apps [b ⬝ c] (hs_ac_xy.trans (steps_apps [y ⬝ c] hsuw)))
  have hs_uw : Steps (S ⬝ a ⬝ b ⬝ c) (apps ((u ⬝ (y ⬝ c)) ⬝ (w ⬝ (y ⬝ c))) [b ⬝ c]) :=
    hs_suw.trans (steps_apps [b ⬝ c] (.step (.S u w (y ⬝ c)) (.refl _)))
  obtain ⟨m2, hm2⟩ := steps_to_hd hS hs_suw
  obtain ⟨m3, hm3⟩ := steps_to_hd hS hs_uw
  have heq23 : evalTab true false false true (apps (S ⬝ u ⬝ w ⬝ (y ⬝ c)) [b ⬝ c]) =
               evalTab true false false true (apps ((u ⬝ (y ⬝ c)) ⬝ (w ⬝ (y ⬝ c))) [b ⬝ c]) := by
    rw [← orb_of_hd hm2, ← orb_of_hd hm3, hconst m2, hconst m3]
  have hyc1 : leaves (y ⬝ c) % 2 = 1 :=
    (xnor_step_iff_odd_third (InfNF.steps_pure hS hs_suw)).mp heq23
  have hy0 : leaves y % 2 = 0 := by
    simp only [leaves] at hyc1; omega
  exact ⟨hc1, hy0⟩

end FireTwoStateComplete
