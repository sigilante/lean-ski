import Ski.FireCertComplete

/-!
# Complete `NOR` & `NAND` Impossibility (27/32 Two-State Observers) & `Aperiodic3` Parity Dispatch

Advances the unbounded-depth `Univwild.Fire` frontier beyond `Ski.FireTwoStateComplete` (#198)
and `Ski.FireCertComplete` (#202) along both axes:

1. **Complete Unconditional Impossibility for `NOR` (`(T, F, F, F)`) & `NAND` (`(T, T, T, F)`)**:
   * **`nor_no_pred_S_abc`**: if `PureS u`, `Step u (S ⬝ a ⬝ b ⬝ c)`, `evalTab NOR a = true`,
     and `evalTab NOR b = true`, then `evalTab NOR u = false` (neither `Step.left` nor `Step.S`
     can step to `S ⬝ a ⬝ b ⬝ c` from a `NOR`-`true` predecessor!).
   * **`nor_no_uncollapsed_const`**: combining `nor_no_pred_S_abc` with `nor_even_jump_wall`
     forces `g = S ⬝ a ⬝ b ⬝ c` (0 steps!) so `tsize a₀ < tsize g`; well-founded induction on
     `tsize g` eliminates ALL uncollapsed constant-eval `fold = 36` terms for `NOR`!
   * **`nand_no_pred_S_abc`** & **`nand_no_uncollapsed_const`**: exact dual proof eliminating
     ALL uncollapsed constant-eval `fold = 36` terms for `NAND`!
   * **`no_package_of_two_state_nor`** & **`no_package_of_two_state_nand`**: NO 2-state `NOR`
     or `NAND` rational observer (for **either** target!) can witness pure-`S` universality —
     raising complete 2-state `(table, target)` impossibility from **23/32 to 27/32**!

2. **Parity-Conditional Firing in `fold = 36` (`Aperiodic3` Target `2`)**:
   * `sPow k (S ⬝ S)` embedded inside `shield`: for EVERY `k : Nat`,
     `fold (shield (sPow k (S ⬝ S))) = 36`, and
     **`Fire ap3Aut.obs ⟨2, by decide⟩ (shield (sPow k (S ⬝ S))) ↔ k % 2 = 1`**
     (eternal for all even `k`, firing `ap3Aut = 2` at exact step `3` for all odd `k`!).
-/

namespace FireTwoState27

open Term HnfS HnfSound Univwild FireSemidec FireDecidable FireUnbounded FireTwoState
open FireTwoStateComplete FireGlobal FireNonCollapsing FireSubgrammar FireCertComplete
open HeadRec (apps apps_snoc steps_apps)
open ParityStack (Hd)

/-! ## Section 1: Size Descent & Complete `NOR` / `NAND` Impossibility (27/32 Two-State Pairs) -/

/-- Structural term size (number of nodes). -/
def tsize : Term → Nat
  | .S => 1
  | .K => 1
  | .I => 1
  | .app f x => tsize f + tsize x + 1

theorem tsize_le_apps : ∀ (L : List Term) (u : Term), tsize u ≤ tsize (apps u L) := by
  intro L
  induction L with
  | nil => intro _; exact Nat.le_refl _
  | cons w L ih =>
    intro u
    have h1 : tsize u ≤ tsize (u ⬝ w) := by show tsize u ≤ tsize u + tsize w + 1; omega
    exact Nat.le_trans h1 (ih (u ⬝ w))

/-- No `PureS` term ever steps to `S`. -/
theorem step_ne_S {u : Term} (hu : PureS u) (s : Step u S) : False := by
  cases s with
  | K _ _ => exact PureS.not_K hu.app_inv.1.app_inv.1
  | I _ => exact PureS.not_I hu.app_inv.1

/-- No `PureS` term steps to `S ⬝ a`. -/
theorem step_ne_S_app {u a : Term} (hu : PureS u) (s : Step u (S ⬝ a)) : False := by
  cases s with
  | left _ s' => exact step_ne_S hu.app_inv.1 s'
  | K _ _ => exact PureS.not_K hu.app_inv.1.app_inv.1
  | I _ => exact PureS.not_I hu.app_inv.1

/-- **`NOR` Predecessor Impossibility (`S ⬝ a ⬝ b`)**:
No `PureS` term `u` can `Step` to `S ⬝ a ⬝ b` when `evalTab NOR a = true ∧ evalTab NOR b = true`. -/
theorem nor_no_step_to_S_ab {u a b : Term} (hu : PureS u)
    (s : Step u (S ⬝ a ⬝ b))
    (ha : evalTab true false false false a = true)
    (hb : evalTab true false false false b = true) : False := by
  cases s with
  | S x y z =>
    rw [evalTab_app, ha] at hb
    cases ey : evalTab true false false false y <;> rw [ey] at hb <;> cases hb
  | left _ s' => exact step_ne_S_app hu.app_inv.1 s'
  | K _ _ => exact PureS.not_K hu.app_inv.1.app_inv.1
  | I _ => exact PureS.not_I hu.app_inv.1

/-- **`NOR` Predecessor Impossibility (`S ⬝ a ⬝ b ⬝ c`)**:
No `PureS` term `u` with `evalTab NOR u = true` can `Step` to `S ⬝ a ⬝ b ⬝ c` when
`evalTab NOR a = true ∧ evalTab NOR b = true`. -/
theorem nor_no_pred_S_abc {u a b c : Term} (hu : PureS u)
    (s : Step u (S ⬝ a ⬝ b ⬝ c))
    (huT : evalTab true false false false u = true)
    (ha : evalTab true false false false a = true)
    (hb : evalTab true false false false b = true) : False := by
  cases s with
  | S x y z =>
    rw [evalTab_app, hb] at huT
    cases ey : evalTab true false false false (S ⬝ (S ⬝ a) ⬝ y) <;> rw [ey] at huT <;> cases huT
  | left _ s' => exact nor_no_step_to_S_ab hu.app_inv.1 s' ha hb
  | K _ _ => exact PureS.not_K hu.app_inv.1.app_inv.1
  | I _ => exact PureS.not_I hu.app_inv.1

/-- Any `Steps g (S ⬝ a ⬝ b ⬝ c)` staying `NOR`-`true` at every step with `a = T, b = T`
must have **0 steps** (`g = S ⬝ a ⬝ b ⬝ c`)! -/
theorem nor_steps_eq_S_abc {g a b c : Term} (hg : PureS g)
    (hs : Steps g (S ⬝ a ⬝ b ⬝ c))
    (hconst : ∀ n, evalTab true false false false (orb n g) = true)
    (ha : evalTab true false false false a = true)
    (hb : evalTab true false false false b = true) :
    g = S ⬝ a ⬝ b ⬝ c := by
  cases hs with
  | refl _ => rfl
  | @step _ t₂ _ s hs₂ =>
    -- Reach the last step before `S ⬝ a ⬝ b ⬝ c` by induction on `Steps`!
    exfalso
    have haux : ∀ {u v : Term}, PureS u → Steps u v →
        (∀ n, evalTab true false false false (orb n u) = true) →
        v = S ⬝ a ⬝ b ⬝ c → u ≠ S ⬝ a ⬝ b ⬝ c → False := by
      intro u v hu huv
      induction huv with
      | refl _ => intro _ hv hne; exact hne hv
      | @step u₁ u₂ v s₁₂ h₂v ih =>
        intro hc hv _
        have hu₂ : PureS u₂ := InfNF.steps_pure hu (.step s₁₂ (.refl _))
        have hc₂ : ∀ n, evalTab true false false false (orb n u₂) = true := by
          intro n
          have e1 : orb 1 u₁ = u₂ :=
            orb_of_hd (.step (step?_of_step hu s₁₂) (hdS_of_pureS hu) (.refl _))
          have en : orb (1 + n) u₁ = orb n u₂ := by rw [orb_add, e1]
          rw [← en]; exact hc (1 + n)
        cases h₂v with
        | refl _ =>
          subst hv
          exact nor_no_pred_S_abc hu s₁₂ (hc 0) ha hb
        | @step _ u₃ _ s₂₃ h₃v =>
          -- u₂ ≠ S a b c? If u₂ = S a b c, then s₁₂ steps u₁ to S a b c directly!
          by_cases h2eq : u₂ = S ⬝ a ⬝ b ⬝ c
          · rw [h2eq] at s₁₂
            exact nor_no_pred_S_abc hu s₁₂ (hc 0) ha hb
          · exact ih hu₂ hc₂ hv h2eq
    by_cases heq : g = S ⬝ a ⬝ b ⬝ c
    · -- Wait: g = S a b c stepped to t₂ and then back to S a b c — still fine, just prove directly!
      exact haux (InfNF.steps_pure hg (.step s (.refl _))) hs₂ (by
        intro n
        have e1 : orb 1 g = t₂ := orb_of_hd (.step (step?_of_step hg s) (hdS_of_pureS hg) (.refl _))
        rw [← e1, ← orb_add]; exact hconst (1 + n)) rfl (by
        intro ht2
        rw [ht2] at s
        exact nor_no_pred_S_abc hg s (hconst 0) ha hb)
    · exact haux hg (.step s hs₂) hconst rfl heq

/-- **No Uncollapsed Constant-Eval Stripped `fold = 36` Term for `NOR`**:
Well-founded descent on `tsize g`! -/
theorem nor_no_uncollapsed_const :
    ∀ (sz : Nat) (g : Term), tsize g ≤ sz →
      PureS g → fold g = 36 →
      (∀ g' w, g = g' ⬝ w → fold g' ≠ 36) →
      (∀ n, evalTab true false false false (orb n g) = evalTab true false false false g) →
      (∀ f w L, Steps g (apps (f ⬝ w) L) → fold f = 36 →
        evalTab true false false false w = false) →
      False := by
  intro sz
  induction sz with
  | zero => intro g hsz; cases g <;> simp [tsize] at hsz
  | succ sz ih =>
    intro g hsz hg hg36 hmin hconst hnc
    obtain ⟨hgT, a, b, c, a₀, M, ha, hb, hc, ha₀, hs, hfa36, ea, ha₀36, ha₀min, hMeven, ha₀const⟩ :=
      nor_even_jump_wall hg hg36 hmin hconst hnc
    -- Extract `evalTab NOR a = true` and `evalTab NOR b = true`!
    have hs1 : Steps g ((a ⬝ c) ⬝ (b ⬝ c)) := hs.trans (.step (.S a b c) (.refl _))
    have hcF : evalTab true false false false c = false := hnc a c [b ⬝ c] hs1 hfa36
    have hbcF : evalTab true false false false (b ⬝ c) = false :=
      hnc (a ⬝ c) (b ⬝ c) [] hs1 (fold_app_36 hfa36 hc)
    obtain ⟨m0, hm0⟩ := steps_to_hd hg hs
    have hSabcT : evalTab true false false false (S ⬝ a ⬝ b ⬝ c) = true := by
      rw [← orb_of_hd hm0, hconst m0, hgT]
    have hMfalse : ∀ w ∈ M, evalTab true false false false w = false := by
      have hM_all : ∀ (N : List Term) (u : Term), PureS (apps u N) → fold u = 36 →
          (∀ f w L, Steps (apps u N) (apps (f ⬝ w) L) → fold f = 36 →
            evalTab true false false false w = false) →
          ∀ w ∈ N, evalTab true false false false w = false := by
        intro N
        induction N with
        | nil => intro _ _ _ _ _ h; cases h
        | cons w N ihN =>
          intro u hu hu36 hncU z hz
          rcases List.mem_cons.mp hz with e | hmem
          · subst e; exact hncU u z N (.refl _) hu36
          · exact ihN (u ⬝ w) hu (fold_app_36 hu36 (pure_head_of_apps N hu).app_inv.2) hncU z hmem
      refine hM_all M a₀ (ea ▸ ha) ha₀36 (fun f w L hst hf36 => ?_)
      have hst' : Steps g (apps (f ⬝ w) (L ++ [c, b ⬝ c])) := by
        have h2 : Steps ((a ⬝ c) ⬝ (b ⬝ c)) (apps (apps (f ⬝ w) L) [c, b ⬝ c]) :=
          steps_apps [c, b ⬝ c] (ea ▸ hst)
        rw [apps_append] at h2
        exact hs1.trans h2
      exact hnc f w (L ++ [c, b ⬝ c]) hst' hf36
    have haT : evalTab true false false false a = true := by
      rw [ea, evalTab_apps_flip_parity true false false false false ⟨rfl, rfl⟩ M a₀ hMfalse,
          if_pos hMeven]
      exact ha₀const 0
    have hbT : evalTab true false false false b = true := by
      dsimp only [evalTab] at hSabcT
      rw [haT, hcF] at hSabcT
      cases eb : evalTab true false false false b
      · rw [eb] at hSabcT; cases hSabcT
      · rfl
    have hgeq : g = S ⬝ a ⬝ b ⬝ c :=
      nor_steps_eq_S_abc hg hs (fun n => (hconst n).trans hgT) haT hbT
    have hlt : tsize a₀ ≤ sz := by
      have h1 : tsize a₀ ≤ tsize a := ea ▸ tsize_le_apps M a₀
      have h2 : tsize a < tsize g := by rw [hgeq]; simp [tsize]; omega
      omega
    have hnc_a₀ : ∀ f w L, Steps a₀ (apps (f ⬝ w) L) → fold f = 36 →
        evalTab true false false false w = false := by
      intro f w L hst hf36
      have h1 : Steps ((a ⬝ c) ⬝ (b ⬝ c)) (apps a₀ (M ++ [c, b ⬝ c])) := by
        rw [← apps_append, ← ea]; exact .refl _
      have h2 : Steps (apps a₀ (M ++ [c, b ⬝ c])) (apps (f ⬝ w) (L ++ M ++ [c, b ⬝ c])) := by
        have h' := steps_apps (M ++ [c, b ⬝ c]) hst
        rw [apps_append, ← List.append_assoc] at h'
        exact h'
      exact hnc f w (L ++ M ++ [c, b ⬝ c]) (hs1.trans (h1.trans h2)) hf36
    exact ih a₀ hlt ha₀ ha₀36 ha₀min (fun n => (ha₀const n).trans (ha₀const 0).symm) hnc_a₀

/-- **`NAND` Predecessor Impossibility (`S ⬝ a ⬝ b`)**:
No `PureS` term `u` can `Step` to `S ⬝ a ⬝ b` when `evalTab NAND a = false ∧ evalTab NAND b = false`. -/
theorem nand_no_step_to_S_ab {u a b : Term} (hu : PureS u)
    (s : Step u (S ⬝ a ⬝ b))
    (ha : evalTab true true true false a = false)
    (hb : evalTab true true true false b = false) : False := by
  cases s with
  | S x y z =>
    rw [evalTab_app, ha] at hb
    cases ey : evalTab true true true false y <;> rw [ey] at hb <;> cases hb
  | left _ s' => exact step_ne_S_app hu.app_inv.1 s'
  | K _ _ => exact PureS.not_K hu.app_inv.1.app_inv.1
  | I _ => exact PureS.not_I hu.app_inv.1

/-- **`NAND` Predecessor Impossibility (`S ⬝ a ⬝ b ⬝ c`)**:
No `PureS` term `u` with `evalTab NAND u = false` can `Step` to `S ⬝ a ⬝ b ⬝ c` when
`evalTab NAND a = false ∧ evalTab NAND b = false`. -/
theorem nand_no_pred_S_abc {u a b c : Term} (hu : PureS u)
    (s : Step u (S ⬝ a ⬝ b ⬝ c))
    (huF : evalTab true true true false u = false)
    (ha : evalTab true true true false a = false)
    (hb : evalTab true true true false b = false) : False := by
  cases s with
  | S x y z =>
    rw [evalTab_app, hb] at huF
    cases ey : evalTab true true true false (S ⬝ (S ⬝ a) ⬝ y) <;> rw [ey] at huF <;> cases huF
  | left _ s' => exact nand_no_step_to_S_ab hu.app_inv.1 s' ha hb
  | K _ _ => exact PureS.not_K hu.app_inv.1.app_inv.1
  | I _ => exact PureS.not_I hu.app_inv.1

/-- Any `Steps g (S ⬝ a ⬝ b ⬝ c)` staying `NAND`-`false` at every step with `a = F, b = F`
must have **0 steps** (`g = S ⬝ a ⬝ b ⬝ c`)! -/
theorem nand_steps_eq_S_abc {g a b c : Term} (hg : PureS g)
    (hs : Steps g (S ⬝ a ⬝ b ⬝ c))
    (hconst : ∀ n, evalTab true true true false (orb n g) = false)
    (ha : evalTab true true true false a = false)
    (hb : evalTab true true true false b = false) :
    g = S ⬝ a ⬝ b ⬝ c := by
  cases hs with
  | refl _ => rfl
  | @step _ t₂ _ s hs₂ =>
    exfalso
    have haux : ∀ {u v : Term}, PureS u → Steps u v →
        (∀ n, evalTab true true true false (orb n u) = false) →
        v = S ⬝ a ⬝ b ⬝ c → u ≠ S ⬝ a ⬝ b ⬝ c → False := by
      intro u v hu huv
      induction huv with
      | refl _ => intro _ hv hne; exact hne hv
      | @step u₁ u₂ v s₁₂ h₂v ih =>
        intro hc hv _
        have hu₂ : PureS u₂ := InfNF.steps_pure hu (.step s₁₂ (.refl _))
        have hc₂ : ∀ n, evalTab true true true false (orb n u₂) = false := by
          intro n
          have e1 : orb 1 u₁ = u₂ :=
            orb_of_hd (.step (step?_of_step hu s₁₂) (hdS_of_pureS hu) (.refl _))
          have en : orb (1 + n) u₁ = orb n u₂ := by rw [orb_add, e1]
          rw [← en]; exact hc (1 + n)
        cases h₂v with
        | refl _ =>
          subst hv
          exact nand_no_pred_S_abc hu s₁₂ (hc 0) ha hb
        | @step _ u₃ _ s₂₃ h₃v =>
          by_cases h2eq : u₂ = S ⬝ a ⬝ b ⬝ c
          · rw [h2eq] at s₁₂
            exact nand_no_pred_S_abc hu s₁₂ (hc 0) ha hb
          · exact ih hu₂ hc₂ hv h2eq
    by_cases heq : g = S ⬝ a ⬝ b ⬝ c
    · exact haux (InfNF.steps_pure hg (.step s (.refl _))) hs₂ (by
        intro n
        have e1 : orb 1 g = t₂ := orb_of_hd (.step (step?_of_step hg s) (hdS_of_pureS hg) (.refl _))
        rw [← e1, ← orb_add]; exact hconst (1 + n)) rfl (by
        intro ht2
        rw [ht2] at s
        exact nand_no_pred_S_abc hg s (hconst 0) ha hb)
    · exact haux hg (.step s hs₂) hconst rfl heq

/-- **No Uncollapsed Constant-Eval Stripped `fold = 36` Term for `NAND`**:
Well-founded descent on `tsize g`! -/
theorem nand_no_uncollapsed_const :
    ∀ (sz : Nat) (g : Term), tsize g ≤ sz →
      PureS g → fold g = 36 →
      (∀ g' w, g = g' ⬝ w → fold g' ≠ 36) →
      (∀ n, evalTab true true true false (orb n g) = evalTab true true true false g) →
      (∀ f w L, Steps g (apps (f ⬝ w) L) → fold f = 36 →
        evalTab true true true false w = true) →
      False := by
  intro sz
  induction sz with
  | zero => intro g hsz; cases g <;> simp [tsize] at hsz
  | succ sz ih =>
    intro g hsz hg hg36 hmin hconst hnc
    obtain ⟨hgF, a, b, c, a₀, M, ha, hb, hc, ha₀, hs, hfa36, ea, ha₀36, ha₀min, hMeven, ha₀const⟩ :=
      nand_even_jump_wall hg hg36 hmin hconst hnc
    have hs1 : Steps g ((a ⬝ c) ⬝ (b ⬝ c)) := hs.trans (.step (.S a b c) (.refl _))
    have hcT : evalTab true true true false c = true := hnc a c [b ⬝ c] hs1 hfa36
    have hbcT : evalTab true true true false (b ⬝ c) = true :=
      hnc (a ⬝ c) (b ⬝ c) [] hs1 (fold_app_36 hfa36 hc)
    obtain ⟨m0, hm0⟩ := steps_to_hd hg hs
    have hSabcF : evalTab true true true false (S ⬝ a ⬝ b ⬝ c) = false := by
      rw [← orb_of_hd hm0, hconst m0, hgF]
    have hMtrue : ∀ w ∈ M, evalTab true true true false w = true := by
      have hM_all : ∀ (N : List Term) (u : Term), PureS (apps u N) → fold u = 36 →
          (∀ f w L, Steps (apps u N) (apps (f ⬝ w) L) → fold f = 36 →
            evalTab true true true false w = true) →
          ∀ w ∈ N, evalTab true true true false w = true := by
        intro N
        induction N with
        | nil => intro _ _ _ _ _ h; cases h
        | cons w N ihN =>
          intro u hu hu36 hncU z hz
          rcases List.mem_cons.mp hz with e | hmem
          · subst e; exact hncU u z N (.refl _) hu36
          · exact ihN (u ⬝ w) hu (fold_app_36 hu36 (pure_head_of_apps N hu).app_inv.2) hncU z hmem
      refine hM_all M a₀ (ea ▸ ha) ha₀36 (fun f w L hst hf36 => ?_)
      have hst' : Steps g (apps (f ⬝ w) (L ++ [c, b ⬝ c])) := by
        have h2 : Steps ((a ⬝ c) ⬝ (b ⬝ c)) (apps (apps (f ⬝ w) L) [c, b ⬝ c]) :=
          steps_apps [c, b ⬝ c] (ea ▸ hst)
        rw [apps_append] at h2
        exact hs1.trans h2
      exact hnc f w (L ++ [c, b ⬝ c]) hst' hf36
    have haF : evalTab true true true false a = false := by
      rw [ea, evalTab_apps_flip_parity true true true false true ⟨rfl, rfl⟩ M a₀ hMtrue,
          if_pos hMeven]
      exact ha₀const 0
    have hbF : evalTab true true true false b = false := by
      dsimp only [evalTab] at hSabcF
      rw [haF, hcT] at hSabcF
      cases eb : evalTab true true true false b
      · rfl
      · rw [eb] at hSabcF; cases hSabcF
    have hgeq : g = S ⬝ a ⬝ b ⬝ c :=
      nand_steps_eq_S_abc hg hs (fun n => (hconst n).trans hgF) haF hbF
    have hlt : tsize a₀ ≤ sz := by
      have h1 : tsize a₀ ≤ tsize a := ea ▸ tsize_le_apps M a₀
      have h2 : tsize a < tsize g := by rw [hgeq]; simp [tsize]; omega
      omega
    have hnc_a₀ : ∀ f w L, Steps a₀ (apps (f ⬝ w) L) → fold f = 36 →
        evalTab true true true false w = true := by
      intro f w L hst hf36
      have h1 : Steps ((a ⬝ c) ⬝ (b ⬝ c)) (apps a₀ (M ++ [c, b ⬝ c])) := by
        rw [← apps_append, ← ea]; exact .refl _
      have h2 : Steps (apps a₀ (M ++ [c, b ⬝ c])) (apps (f ⬝ w) (L ++ M ++ [c, b ⬝ c])) := by
        have h' := steps_apps (M ++ [c, b ⬝ c]) hst
        rw [apps_append, ← List.append_assoc] at h'
        exact h'
      exact hnc f w (L ++ M ++ [c, b ⬝ c]) (hs1.trans (h1.trans h2)) hf36
    exact ih a₀ hlt ha₀ ha₀36 ha₀min (fun n => (ha₀const n).trans (ha₀const 0).symm) hnc_a₀

/-- Helper: in any 2-state `TreeAut`, if `eval (w)` is a right-reset state (`∀ q, A.app q r = r'`),
then `OutConst A (w :: L)` holds for any `L`! -/
theorem outConst_of_right_reset {α : Type} (A : TreeAut α) (r r' : Fin A.N)
    (hreset : ∀ q, A.app q r = r') (w : Term) (hw : A.eval w = r) (L : List Term) :
    OutConst A (w :: L) := by
  intro q₁ q₂
  show A.out (actL A L (A.app q₁ (A.eval w))) = A.out (actL A L (A.app q₂ (A.eval w)))
  rw [hw, hreset q₁, hreset q₂]

/-- Helper: if `A.N = 2` and `∀ q, q = A.qS ∨ q = other2 A hN`, then any non-trivial output
(`A.out A.qS ≠ A.out (other2 A hN)`) makes `Eternal A.obs a t` force `evalTab` constant! -/
theorem evalTab_const_of_eternal_two_state {α : Type} [DecidableEq α] (A : TreeAut α)
    (hN : A.N = 2) (a : α) (t : Term) (ht : PureS t)
    (hne : A.out A.qS ≠ A.out (other2 A hN))
    (ha_reach : a = A.out A.qS ∨ a = A.out (other2 A hN))
    (het : Eternal A.obs a t) :
    ∀ n, evalTab (normBit A hN false false) (normBit A hN false true)
                 (normBit A hN true false) (normBit A hN true true) (orb n t) =
         evalTab (normBit A hN false false) (normBit A hN false true)
                 (normBit A hN true false) (normBit A hN true true) t := by
  have hval : ∀ n, evalTab (normBit A hN false false) (normBit A hN false true)
                           (normBit A hN true false) (normBit A hN true true) (orb n t) =
                   if a = A.out A.qS then true else false := by
    intro n
    have hnot : A.obs (orb n t) ≠ a := fun h => het ((fire_iff A.obs a t).mpr ⟨n, h⟩)
    have hev := eval_eq_normTab A hN (orb_pure ht n)
    rcases ha_reach with hqS | hoth
    · rw [if_pos hqS]
      cases hb : evalTab (normBit A hN false false) (normBit A hN false true)
                         (normBit A hN true false) (normBit A hN true true) (orb n t)
      · exfalso; apply hnot
        show A.out (A.eval (orb n t)) = a
        rw [hev, hb, hqS]; rfl
      · rfl
    · rw [if_neg (by rw [hoth]; exact hne.symm)]
      cases hb : evalTab (normBit A hN false false) (normBit A hN false true)
                         (normBit A hN true false) (normBit A hN true true) (orb n t)
      · rfl
      · exfalso; apply hnot
        show A.out (A.eval (orb n t)) = a
        rw [hev, hb, hoth]; rfl
  intro n
  exact (hval n).trans (hval 0).symm

/-- Helper: if `A.N = 2` and `a` is NOT in `{A.out A.qS, A.out (other2 A hN)}`, or
`A.out A.qS = A.out (other2 A hN)`, then no `Package` with `(A, a)` can witness universality! -/
theorem no_package_of_two_state_trivial_out {α : Type} [DecidableEq α] (A : TreeAut α)
    (hN : A.N = 2) (a : α)
    (htriv : A.out A.qS = A.out (other2 A hN) ∨ (a ≠ A.out A.qS ∧ a ≠ A.out (other2 A hN))) :
    ¬ ∃ p : Package α, p.aut = A ∧ p.a = a ∧ p.Witnesses := by
  rcases htriv with heq | ⟨hne1, hne2⟩
  · refine no_package_of_step_invariant_obs A a (fun t u ht _ => ?_)
    show A.out (A.eval t) = A.out (A.eval u)
    rw [eval_eq_normTab A hN ht, eval_eq_normTab A hN (InfNF.steps_pure ht (.step ‹_› (.refl _)))]
    cases evalTab (normBit A hN false false) (normBit A hN false true)
                  (normBit A hN true false) (normBit A hN true true) t <;>
    cases evalTab (normBit A hN false false) (normBit A hN false true)
                  (normBit A hN true false) (normBit A hN true true) u <;>
    simp [heq]
  · refine no_package_of_unreachable_subalgebra A a (fun _ => True) trivial (fun _ _ _ _ => trivial) ?_
    intro q _
    rcases fin2_cases A hN q with rfl | rfl
    · exact hne1.symm
    · exact hne2.symm

/-- **Complete Unconditional Impossibility for 2-State `NOR` (`(T, F, F, F)`, BOTH targets!)**:
NO 2-state `NOR` rational observer can witness pure-`S` universality! -/
theorem no_package_of_two_state_nor {α : Type} [DecidableEq α] (A : TreeAut α)
    (hN : A.N = 2)
    (h00 : normBit A hN false false = true) (h01 : normBit A hN false true = false)
    (h10 : normBit A hN true false = false) (h11 : normBit A hN true true = false) :
    ∀ a : α, ¬ ∃ p : Package α, p.aut = A ∧ p.a = a ∧ p.Witnesses := by
  intro a
  by_cases htriv : A.out A.qS = A.out (other2 A hN) ∨ (a ≠ A.out A.qS ∧ a ≠ A.out (other2 A hN))
  · exact no_package_of_two_state_trivial_out A hN a htriv
  · rintro ⟨p, hA, ha, hw⟩
    have hne : A.out A.qS ≠ A.out (other2 A hN) := fun h => htriv (.inl h)
    have ha_reach : a = A.out A.qS ∨ a = A.out (other2 A hN) := by
      by_cases h1 : a = A.out A.qS
      · exact .inl h1
      · by_cases h2 : a = A.out (other2 A hN)
        · exact .inr h2
        · exfalso; exact htriv (.inr ⟨h1, h2⟩)
    obtain ⟨t, ht, h36, het, hnc_t⟩ := witnesses_needs_non_collapsing_eternal hw
    have hetA : Eternal A.obs a t := by
      have hω : p.ω = A.obs := by show p.aut.obs = A.obs; rw [hA]
      rw [← hω, ← ha]; exact het
    have hconst_t : ∀ n, evalTab true false false false (orb n t) =
                         evalTab true false false false t := by
      intro n
      have hc := evalTab_const_of_eternal_two_state A hN a t ht hne ha_reach hetA n
      rw [h00, h01, h10, h11] at hc
      exact hc
    -- Right-reset for NOR: `other2 A hN` maps every state to `A.qS`!
    have hreset : ∀ q, A.app q (other2 A hN) = A.qS := by
      intro q
      rcases fin2_cases A hN q with rfl | rfl
      · have h := normBit_spec A hN false true; rw [h01] at h; exact h
      · have h := normBit_spec A hN true true; rw [h11] at h; exact h
    have hnc_eval : ∀ K f w L, orb K t = apps (f ⬝ w) L → fold f = 36 →
        evalTab true false false false w = false := by
      intro K f w L hK hf36
      cases hw : evalTab true false false false w
      · rfl
      · exfalso
        have hpK : PureS (apps (f ⬝ w) L) := hK ▸ orb_pure ht K
        have hpw : PureS w := (pure_head_of_apps L hpK).app_inv.2
        have hevw : A.eval w = other2 A hN := by
          rw [eval_eq_normTab A hN hpw, h00, h01, h10, h11, hw]; rfl
        have hoc : OutConst A (w :: L) := outConst_of_right_reset A (other2 A hN) A.qS hreset w hevw L
        have hnot := hnc_t K f (w :: L) hK hf36
        rw [hA] at hnot
        exact hnot hoc
    obtain ⟨g, M, et, hg, hg36, hgmin⟩ := max_bot_strip t ht h36
    have hMfalse : ∀ w ∈ M, evalTab true false false false w = false := by
      have hM_all : ∀ (N : List Term) (u : Term), PureS (apps u N) → fold u = 36 →
          (∀ f w L, Steps (apps u N) (apps (f ⬝ w) L) → fold f = 36 →
            evalTab true false false false w = false) →
          ∀ w ∈ N, evalTab true false false false w = false := by
        intro N
        induction N with
        | nil => intro _ _ _ _ _ h; cases h
        | cons w N ihN =>
          intro u hu hu36 hncU z hz
          rcases List.mem_cons.mp hz with e | hmem
          · subst e; exact hncU u z N (.refl _) hu36
          · exact ihN (u ⬝ w) hu (fold_app_36 hu36 (pure_head_of_apps N hu).app_inv.2) hncU z hmem
      refine hM_all M g (et ▸ ht) hg36 (fun f w L hst hf36 => ?_)
      obtain ⟨K, hK⟩ := steps_to_hd ht (et ▸ hst)
      exact hnc_eval K f w L (orb_of_hd hK) hf36
    have hconst_g : ∀ n, evalTab true false false false (orb n g) =
                         evalTab true false false false g := by
      intro n
      have hst : Steps t (apps (orb n g) M) := et ▸ steps_apps M (orb_to_steps hg n)
      obtain ⟨K, hK⟩ := steps_to_hd ht hst
      have heq : evalTab true false false false (apps (orb n g) M) =
                 evalTab true false false false (apps g M) := by
        rw [← orb_of_hd hK, hconst_t K, et]
      exact evalTab_apps_inj true false false false false ⟨rfl, rfl⟩ M hMfalse heq
    have hnc_g : ∀ f w L, Steps g (apps (f ⬝ w) L) → fold f = 36 →
        evalTab true false false false w = false := by
      intro f w L hst hf36
      have hst' : Steps t (apps (f ⬝ w) (L ++ M)) := by
        have h' := steps_apps M hst
        rw [apps_append] at h'
        exact et ▸ h'
      obtain ⟨K, hK⟩ := steps_to_hd ht hst'
      exact hnc_eval K f w (L ++ M) (orb_of_hd hK) hf36
    exact nor_no_uncollapsed_const (tsize g) g (Nat.le_refl _) hg hg36 hgmin hconst_g hnc_g

/-- **Complete Unconditional Impossibility for 2-State `NAND` (`(T, T, T, F)`, BOTH targets!)**:
NO 2-state `NAND` rational observer can witness pure-`S` universality! -/
theorem no_package_of_two_state_nand {α : Type} [DecidableEq α] (A : TreeAut α)
    (hN : A.N = 2)
    (h00 : normBit A hN false false = true) (h01 : normBit A hN false true = true)
    (h10 : normBit A hN true false = true) (h11 : normBit A hN true true = false) :
    ∀ a : α, ¬ ∃ p : Package α, p.aut = A ∧ p.a = a ∧ p.Witnesses := by
  intro a
  by_cases htriv : A.out A.qS = A.out (other2 A hN) ∨ (a ≠ A.out A.qS ∧ a ≠ A.out (other2 A hN))
  · exact no_package_of_two_state_trivial_out A hN a htriv
  · rintro ⟨p, hA, ha, hw⟩
    have hne : A.out A.qS ≠ A.out (other2 A hN) := fun h => htriv (.inl h)
    have ha_reach : a = A.out A.qS ∨ a = A.out (other2 A hN) := by
      by_cases h1 : a = A.out A.qS
      · exact .inl h1
      · by_cases h2 : a = A.out (other2 A hN)
        · exact .inr h2
        · exfalso; exact htriv (.inr ⟨h1, h2⟩)
    obtain ⟨t, ht, h36, het, hnc_t⟩ := witnesses_needs_non_collapsing_eternal hw
    have hetA : Eternal A.obs a t := by
      have hω : p.ω = A.obs := by show p.aut.obs = A.obs; rw [hA]
      rw [← hω, ← ha]; exact het
    have hconst_t : ∀ n, evalTab true true true false (orb n t) =
                         evalTab true true true false t := by
      intro n
      have hc := evalTab_const_of_eternal_two_state A hN a t ht hne ha_reach hetA n
      rw [h00, h01, h10, h11] at hc
      exact hc
    -- Right-reset for NAND: `A.qS` maps every state to `other2 A hN`!
    have hreset : ∀ q, A.app q A.qS = other2 A hN := by
      intro q
      rcases fin2_cases A hN q with rfl | rfl
      · have h := normBit_spec A hN false false; rw [h00] at h; exact h
      · have h := normBit_spec A hN true false; rw [h10] at h; exact h
    have hnc_eval : ∀ K f w L, orb K t = apps (f ⬝ w) L → fold f = 36 →
        evalTab true true true false w = true := by
      intro K f w L hK hf36
      cases hw : evalTab true true true false w
      · exfalso
        have hpK : PureS (apps (f ⬝ w) L) := hK ▸ orb_pure ht K
        have hpw : PureS w := (pure_head_of_apps L hpK).app_inv.2
        have hevw : A.eval w = A.qS := by
          rw [eval_eq_normTab A hN hpw, h00, h01, h10, h11, hw]; rfl
        have hoc : OutConst A (w :: L) := outConst_of_right_reset A A.qS (other2 A hN) hreset w hevw L
        have hnot := hnc_t K f (w :: L) hK hf36
        rw [hA] at hnot
        exact hnot hoc
      · rfl
    obtain ⟨g, M, et, hg, hg36, hgmin⟩ := max_bot_strip t ht h36
    have hMtrue : ∀ w ∈ M, evalTab true true true false w = true := by
      have hM_all : ∀ (N : List Term) (u : Term), PureS (apps u N) → fold u = 36 →
          (∀ f w L, Steps (apps u N) (apps (f ⬝ w) L) → fold f = 36 →
            evalTab true true true false w = true) →
          ∀ w ∈ N, evalTab true true true false w = true := by
        intro N
        induction N with
        | nil => intro _ _ _ _ _ h; cases h
        | cons w N ihN =>
          intro u hu hu36 hncU z hz
          rcases List.mem_cons.mp hz with e | hmem
          · subst e; exact hncU u z N (.refl _) hu36
          · exact ihN (u ⬝ w) hu (fold_app_36 hu36 (pure_head_of_apps N hu).app_inv.2) hncU z hmem
      refine hM_all M g (et ▸ ht) hg36 (fun f w L hst hf36 => ?_)
      obtain ⟨K, hK⟩ := steps_to_hd ht (et ▸ hst)
      exact hnc_eval K f w L (orb_of_hd hK) hf36
    have hconst_g : ∀ n, evalTab true true true false (orb n g) =
                         evalTab true true true false g := by
      intro n
      have hst : Steps t (apps (orb n g) M) := et ▸ steps_apps M (orb_to_steps hg n)
      obtain ⟨K, hK⟩ := steps_to_hd ht hst
      have heq : evalTab true true true false (apps (orb n g) M) =
                 evalTab true true true false (apps g M) := by
        rw [← orb_of_hd hK, hconst_t K, et]
      exact evalTab_apps_inj true true true false true ⟨rfl, rfl⟩ M hMtrue heq
    have hnc_g : ∀ f w L, Steps g (apps (f ⬝ w) L) → fold f = 36 →
        evalTab true true true false w = true := by
      intro f w L hst hf36
      have hst' : Steps t (apps (f ⬝ w) (L ++ M)) := by
        have h' := steps_apps M hst
        rw [apps_append] at h'
        exact et ▸ h'
      obtain ⟨K, hK⟩ := steps_to_hd ht hst'
      exact hnc_eval K f w (L ++ M) (orb_of_hd hK) hf36
    exact nand_no_uncollapsed_const (tsize g) g (Nat.le_refl _) hg hg36 hgmin hconst_g hnc_g

/-- **13 / 16 Two-State Tables Unconditionally Ruled Out (26/32 + IMP2-true = 27/32 Pairs)**:
Combines `no_package_of_two_state_11` with `no_package_of_two_state_nor` and
`no_package_of_two_state_nand`, leaving only `IMP1`, `IMP2` (target `false`), and `XNOR`! -/
theorem no_package_of_two_state_13 {α : Type} [DecidableEq α] (A : TreeAut α) (a : α)
    (hN : A.N = 2)
    (htab : normBit A hN false false = false ∨
            (normBit A hN false false = true ∧ normBit A hN false true = true ∧
             normBit A hN true false = true ∧ normBit A hN true true = true) ∨
            (normBit A hN false false = true ∧ normBit A hN false true = false ∧
             normBit A hN true false = true ∧ normBit A hN true true = false) ∨
            (normBit A hN false false = true ∧ normBit A hN false true = true ∧
             normBit A hN true false = false ∧ normBit A hN true true = false) ∨
            (normBit A hN false false = true ∧ normBit A hN false true = false ∧
             normBit A hN true false = false ∧ normBit A hN true true = false) ∨
            (normBit A hN false false = true ∧ normBit A hN false true = true ∧
             normBit A hN true false = true ∧ normBit A hN true true = false)) :
    ¬ ∃ p : Package α, p.aut = A ∧ p.a = a ∧ p.Witnesses := by
  rcases htab with h1 | h2 | h3 | h4 | ⟨h00, h01, h10, h11⟩ | ⟨h00, h01, h10, h11⟩
  · exact no_package_of_two_state_11 A a hN (.inl h1)
  · exact no_package_of_two_state_11 A a hN (.inr (.inl h2))
  · exact no_package_of_two_state_11 A a hN (.inr (.inr (.inl h3)))
  · exact no_package_of_two_state_11 A a hN (.inr (.inr (.inr h4)))
  · exact no_package_of_two_state_nor A hN h00 h01 h10 h11 a
  · exact no_package_of_two_state_nand A hN h00 h01 h10 h11 a

/-! ## Section 2: Parity-Conditional Firing in `fold = 36` (`Aperiodic3` Target `2`) -/

/-- `sPow k u := S^k u` (`sPow 0 u = u`, `sPow (k + 1) u = S ⬝ sPow k u`). -/
def sPow : Nat → Term → Term
  | 0, u => u
  | k + 1, u => S ⬝ sPow k u

theorem sPow_pure {u : Term} (hu : PureS u) : ∀ k, PureS (sPow k u)
  | 0 => hu
  | k + 1 => .app .S (sPow_pure hu k)

theorem sPow_SS_ap3 : ∀ k, ap3Aut.eval (sPow k (S ⬝ S)) =
    if k % 2 = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩ := by
  intro k
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    show ap3Aut.app ⟨0, by decide⟩ (ap3Aut.eval (sPow k (S ⬝ S))) = _
    rw [ih]
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · rw [if_pos h0, if_neg (by omega)]; rfl
    · rw [if_neg (by omega), if_pos (by omega)]; rfl

/-- For EVERY `k : Nat`, `shield (sPow k (S ⬝ S))` has `fold = 36`! -/
theorem shield_sPow_fold (k : Nat) : fold (shield (sPow k (S ⬝ S))) = 36 := by
  have hall : ∀ b, b < 38 →
      β (fold (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S)))) (β (fold (S ⬝ S)) b) = 36 := by
    have h : (List.range 38).all (fun b =>
        β (fold (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S)))) (β (fold (S ⬝ S)) b) == 36) = true := by
      decide +kernel
    intro b hb
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
    exact h b hb
  exact hall (fold (sPow k (S ⬝ S))) (HnfS.fold_lt (sPow_pure (.app .S .S) k))

/-- When `ap3Aut.eval u = 0`, `shield u` fires `ap3Aut = 2` at **exact step 3**! -/
theorem shield_fires_3_of_ap3_zero {u : Term} (hu : PureS u)
    (hu0 : ap3Aut.eval u = ⟨0, by decide⟩) :
    ap3Aut.obs (orb 3 (shield u)) = ⟨2, by decide⟩ := by
  have hp0 : PureS (shield u) := shield_pure hu
  have e1 : orb 1 (shield u) =
            S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝ shY u :=
    orb_one_S_apps (L := [shY u]) hp0
  have hp1 := e1 ▸ orb_pure hp0 1
  have e2 : orb 1 (S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝ shY u) =
            shX u ⬝ shA u 0 := orb_one_S_apps (L := []) hp1
  have o2 : orb 2 (shield u) = shX u ⬝ shA u 0 := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add, e1, e2]
  have hp2 := o2 ▸ orb_pure hp0 2
  have e3 : orb 1 (shX u ⬝ shA u 0) =
            S ⬝ shY u ⬝ (S ⬝ S ⬝ shY u) ⬝ shA u 0 := orb_one_S_apps (L := [shA u 0]) hp2
  have o3 : orb 3 (shield u) = S ⬝ shY u ⬝ (S ⬝ S ⬝ shY u) ⬝ shA u 0 := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add, o2, e3]
  show ap3Aut.eval (orb 3 (shield u)) = ⟨2, by decide⟩
  rw [o3]
  have hY : ap3Aut.eval (shY u) = ⟨2, by decide⟩ := by
    show ap3Aut.app (ap3Aut.eval (S ⬝ S)) (ap3Aut.eval u) = ⟨2, by decide⟩
    rw [hu0]; rfl
  have hSSY : ap3Aut.eval (S ⬝ S ⬝ shY u) = ⟨0, by decide⟩ := by
    show ap3Aut.app (ap3Aut.eval (S ⬝ S)) (ap3Aut.eval (shY u)) = ⟨0, by decide⟩
    rw [hY]; rfl
  have hA0 : ap3Aut.eval (shA u 0) = ⟨0, by decide⟩ := by
    show ap3Aut.app (ap3Aut.eval (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)))) (ap3Aut.eval (shY u)) = ⟨0, by decide⟩
    rw [hY]; rfl
  show ap3Aut.app (ap3Aut.app (ap3Aut.app ⟨0, by decide⟩ (ap3Aut.eval (shY u)))
       (ap3Aut.eval (S ⬝ S ⬝ shY u))) (ap3Aut.eval (shA u 0)) = ⟨2, by decide⟩
  rw [hY, hSSY, hA0]; rfl

/-- **Exact Parity-Conditional Firing in `fold = 36` (`Aperiodic3` Target `2`)**:
For EVERY `k : Nat`, `shield (sPow k (S ⬝ S))` (`PureS`, `fold = 36`) fires `ap3Aut = 2`
**if and only if `k` is odd** (eternal for even `k`, firing at exact step 3 for odd `k`)! -/
theorem shield_parity_fire_iff (k : Nat) :
    Fire ap3Aut.obs ⟨2, by decide⟩ (shield (sPow k (S ⬝ S))) ↔ k % 2 = 1 := by
  have hap := sPow_SS_ap3 k
  have hp := sPow_pure (.app .S .S) k
  constructor
  · intro hf
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · exfalso
      rw [if_pos h0] at hap
      exact shield_ap3_eternal hp hap hf
    · exact h1
  · intro h1
    rw [if_neg (by omega)] at hap
    rw [fire_iff]
    exact ⟨3, shield_fires_3_of_ap3_zero hp hap⟩

end FireTwoState27
