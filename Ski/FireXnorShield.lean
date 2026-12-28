import Ski.FireTwoState27

/-!
# Remaining Two-State Walls (`IMP1` / `IMP2`) & Parametric Shielding for 2-State `XNOR`

Advances the 2-state `Univwild.Fire` frontier beyond `Ski.FireTwoState27` (#203, 27/32 pairs closed)
across the 3 remaining two-state tables (`IMP1`, `IMP2` target-`false`, and `XNOR` / `LEAF-MOD2`):

1. **Exact Predecessor & Spine Walls for the Last 3 Non-`XNOR` Two-State Pairs (`IMP1`, `IMP2`)**:
   * **`imp1_pred_S_abc_form`**: for `IMP1` `(T, T, F, T)`, any `PureS u` with `evalTab IMP1 u = false`
     and `Step u (S ⬝ a ⬝ b ⬝ c)` (`a = F, b = T, c = F`) MUST have the exact form
     `u = (S ⬝ S ⬝ y ⬝ a) ⬝ c` (`Step.S` is impossible at the final step, pinning the exact
     structural reason `IMP1` escapes the 0-step `NOR`/`NAND` proof!).
   * **`imp2_eval_apps_S_iff`** & **`imp2_eval_apps_S_false_iff`**: global spine characterization
     of `IMP2` `(T, F, T, T)`: `evalTab IMP2 (apps S L) = true ↔ ∃ w ∈ L, evalTab IMP2 w = false`.
   * **`imp2_two_step_wall`**: on any stripped uncollapsed constant-`true` `fold = 36` term under
     `IMP2`, `fold a ≠ 36`, `eval c = false`, and whenever `a →* S ⬝ x ⬝ y` and `x ⬝ c →* S ⬝ u ⬝ w`,
     we also get `fold (u ⬝ (y ⬝ c)) ≠ 36` and `eval (w ⬝ (y ⬝ c)) = false`.

2. **Parametric Shielding for BOTH Targets of 2-State `XNOR` (`LEAF-MOD2`) & Parity Dispatch**:
   * Generalizes `t13`'s non-periodic triangular-period (`7 + 6m`) counting loop
     (`Ski.FireSubgrammar`) from `S ⬝ S ⬝ S` to **`S ⬝ S ⬝ u` for ANY odd-leaf `PureS u`**:
     - `xnorShieldOdd u := C 0 ⬝ C 0 ⬝ (S ⬝ S ⬝ u)` (`fold = 36` for ALL `PureS u`, eternal &
       non-collapsing for `xnorAut` target `true` whenever `leaves u % 2 = 1`).
     - `xnorShieldEven u := xnorShieldOdd u ⬝ S` (`fold = 36` for ALL `PureS u`, eternal &
       non-collapsing for `xnorAut` target `false` whenever `leaves u % 2 = 1`).
   * Embeds the 5-leaf 1-step `XNOR`-firing bomb **`xnorBomb := S ⬝ S ⬝ S ⬝ (S ⬝ S)`**
     (`xnorBomb_fires_one`) into BOTH targets:
     - `xnorShieldOddBomb` (17 leaves, `fold = 36`, eternal & non-collapsing for `xnorAut` target `true`)
     - `xnorShieldEvenBomb` (18 leaves, `fold = 36`, eternal & non-collapsing for `xnorAut` target `false`)
   * **`xnorShield_parity_fire_iff`**: exact parity-conditional firing for **2-state `XNOR`**:
     `∀ k, fold (xnorShieldOdd (sPow k S)) = 36` and
     `Fire xnorAut.obs true (xnorShieldOdd (sPow k S)) ↔ k % 2 = 1`!
-/

namespace FireXnorShield

open Term HnfS HnfSound Univwild FireSemidec FireDecidable FireUnbounded FireTwoState
open FireTwoStateComplete FireGlobal FireNonCollapsing FireSubgrammar FireCertComplete FireTwoState27
open HeadRec (apps apps_snoc steps_apps)
open ParityStack (Hd)

/-! ## Section 1: Exact Predecessor & Spine Walls for `IMP1` & `IMP2` -/

/-- **`IMP1` Predecessor Characterization (`S ⬝ a ⬝ b ⬝ c`)**:
For `IMP1` `(T, T, F, T)`, NO `Step.S` predecessor of `S ⬝ a ⬝ b ⬝ c` (`a = F, b = T, c = F`)
has `evalTab IMP1 u = false`; the ONLY possible `PureS` predecessor has the exact `Step.left`
form `u = (S ⬝ S ⬝ y ⬝ a) ⬝ c` with `y ⬝ a = b` and `evalTab IMP1 y = false`. -/
theorem imp1_pred_S_abc_form {u a b c : Term} (hu : PureS u)
    (s : Step u (S ⬝ a ⬝ b ⬝ c))
    (huF : evalTab true true false true u = false)
    (ha : evalTab true true false true a = false)
    (hb : evalTab true true false true b = true) :
    ∃ y, u = (S ⬝ S ⬝ y ⬝ a) ⬝ c ∧ y ⬝ a = b ∧ evalTab true true false true y = false := by
  cases s with
  | S x y z =>
    -- u = S ⬝ (S ⬝ a) ⬝ y ⬝ b has evalTab IMP1 u = true (since b = true is IMP1 reset!)
    rw [evalTab_app, hb] at huF
    cases ey : evalTab true true false true (S ⬝ (S ⬝ a) ⬝ y) <;> rw [ey] at huF <;> cases huF
  | left _ s' =>
    -- u = f ⬝ c with Step f (S ⬝ a ⬝ b)
    cases s' with
    | S x y z =>
      -- (x ⬝ z) ⬝ (y ⬝ z) = (S ⬝ a) ⬝ b  =>  x = S, z = a, y ⬝ a = b
      refine ⟨y, rfl, rfl, ?_⟩
      cases ey : evalTab true true false true y
      · rfl
      · exfalso
        rw [evalTab_app, ha, ey] at hb
        cases hb
    | left _ s'' => exact absurd s'' (fun h => step_ne_S_app hu.app_inv.1.app_inv.1 h)
    | K _ _ => exact absurd hu.app_inv.1.app_inv.1.app_inv.1 PureS.not_K
    | I _ => exact absurd hu.app_inv.1.app_inv.1 PureS.not_I
  | K _ _ => exact absurd hu.app_inv.1.app_inv.1 PureS.not_K
  | I _ => exact absurd hu.app_inv.1 PureS.not_I

/-- **`IMP2` `(T, F, T, T)` Global Spine Characterization**:
`evalTab IMP2 (apps S L) = true ↔ ∃ w ∈ L, evalTab IMP2 w = false`. -/
theorem imp2_eval_apps_S_iff : ∀ (L : List Term),
    evalTab true false true true (apps S L) = true ↔
    ∃ w ∈ L, evalTab true false true true w = false := by
  have hgen : ∀ (L : List Term) (u : Term),
      evalTab true false true true (apps u L) = true ↔
      evalTab true false true true u = true ∨ ∃ w ∈ L, evalTab true false true true w = false := by
    intro L
    induction L with
    | nil =>
      intro u
      simp [apps]
    | cons w L ih =>
      intro u
      rw [show apps u (w :: L) = apps (u ⬝ w) L from rfl, ih (u ⬝ w), evalTab_app]
      constructor
      · rintro (huw | ⟨z, hz, hzf⟩)
        · cases eu : evalTab true false true true u <;> cases ew : evalTab true false true true w
          · exact .inr ⟨w, List.mem_cons_self .., ew⟩
          · rw [eu, ew] at huw; cases huw
          · exact .inl rfl
          · exact .inl rfl
        · exact .inr ⟨z, List.mem_cons_of_mem w hz, hzf⟩
      · rintro (hu | ⟨z, hz, hzf⟩)
        · left; rw [hu]; cases evalTab true false true true w <;> rfl
        · rcases List.mem_cons.mp hz with rfl | hmem
          · left; rw [hzf]; cases evalTab true false true true u <;> rfl
          · exact .inr ⟨z, hmem, hzf⟩
  intro L
  rw [hgen L S]
  constructor
  · rintro (h | h)
    · cases h
    · exact h
  · exact .inr

/-- Dual form: `evalTab IMP2 (apps S L) = false ↔ ∀ w ∈ L, evalTab IMP2 w = true`. -/
theorem imp2_eval_apps_S_false_iff (L : List Term) :
    evalTab true false true true (apps S L) = false ↔
    ∀ w ∈ L, evalTab true false true true w = true := by
  constructor
  · intro hf w hw
    cases ew : evalTab true false true true w
    · exfalso
      have ht := (imp2_eval_apps_S_iff L).mpr ⟨w, hw, ew⟩
      rw [hf] at ht; cases ht
    · rfl
  · intro hall
    cases h : evalTab true false true true (apps S L)
    · rfl
    · exfalso
      obtain ⟨w, hw, hwf⟩ := (imp2_eval_apps_S_iff L).mp h
      have hwt := hall w hw
      rw [hwf] at hwt; cases hwt

/-- **`IMP2` Two-Step `FirstStable` Wall**:
On any stripped uncollapsed constant-`true` `fold = 36` term `g` under `IMP2`, `g` reaches
`S ⬝ a ⬝ b ⬝ c` with `fold (a ⬝ c) = 36`, `fold a ≠ 36`, and `evalTab IMP2 c = false`;
moreover, whenever `a →* S ⬝ x ⬝ y` and `x ⬝ c →* S ⬝ u ⬝ w`, we ALSO have
`fold (u ⬝ (y ⬝ c)) ≠ 36` and `evalTab IMP2 (w ⬝ (y ⬝ c)) = false`! -/
theorem imp2_two_step_wall {g : Term} (hg : PureS g) (hg36 : fold g = 36)
    (hmin : ∀ g' w, g = g' ⬝ w → fold g' ≠ 36)
    (hconst : ∀ n, evalTab true false true true (orb n g) = true)
    (hnc : ∀ f w L, Steps g (apps (f ⬝ w) L) → fold f = 36 →
             evalTab true false true true w = true) :
    ∃ a b c, PureS a ∧ PureS b ∧ PureS c ∧ Steps g (S ⬝ a ⬝ b ⬝ c) ∧
      fold (a ⬝ c) = 36 ∧ fold a ≠ 36 ∧ evalTab true false true true c = false ∧
      ∀ x y u w, Steps a (S ⬝ x ⬝ y) → Steps (x ⬝ c) (S ⬝ u ⬝ w) →
        fold (u ⬝ (y ⬝ c)) ≠ 36 ∧ evalTab true false true true (w ⬝ (y ⬝ c)) = false := by
  obtain ⟨a, b, c, ha, hb, hc, hs, hac36⟩ := first_stable_root_of_bot hg hg36 hmin
  have hs1 : Steps g ((a ⬝ c) ⬝ (b ⬝ c)) := hs.trans (.step (.S a b c) (.refl _))
  have hbc : evalTab true false true true (b ⬝ c) = true := hnc (a ⬝ c) (b ⬝ c) [] hs1 hac36
  obtain ⟨m0, hm0⟩ := steps_to_hd hg hs
  have hconstS : ∀ n, evalTab true false true true (orb n (S ⬝ a ⬝ b ⬝ c)) = true := by
    intro n
    have e : orb (m0 + n) g = orb n (S ⬝ a ⬝ b ⬝ c) := by rw [orb_add, orb_of_hd hm0]
    rw [← e]; exact hconst (m0 + n)
  have hS : PureS (S ⬝ a ⬝ b ⬝ c) := .app (.app (.app .S ha) hb) hc
  have e1 : orb 1 (S ⬝ a ⬝ b ⬝ c) = (a ⬝ c) ⬝ (b ⬝ c) := orb_one_S_apps (L := []) hS
  have hcF : evalTab true false true true c = false :=
    imp2_forbids_fold_a_36 (hconstS 0) (e1 ▸ hconstS 1) hbc
  have hfa_ne : fold a ≠ 36 := by
    intro hfa36
    have hcT := hnc a c [b ⬝ c] hs1 hfa36
    rw [hcF] at hcT; cases hcT
  refine ⟨a, b, c, ha, hb, hc, hs, hac36, hfa_ne, hcF, fun x y u w hsxy hsuw => ?_⟩
  obtain ⟨_, hwF⟩ := imp2_delta1_forces_reset_w ha hb hc hbc hsxy hsuw hconstS
  refine ⟨fun hu36 => ?_, hwF⟩
  have hs_ac_xy : Steps (a ⬝ c) ((x ⬝ c) ⬝ (y ⬝ c)) :=
    (steps_apps [c] hsxy).trans (.step (.S x y c) (.refl _))
  have hs_uw : Steps g (((u ⬝ (y ⬝ c)) ⬝ (w ⬝ (y ⬝ c))) ⬝ (b ⬝ c)) :=
    hs1.trans (steps_apps [b ⬝ c] (hs_ac_xy.trans ((steps_apps [y ⬝ c] hsuw).trans
      (.step (.S u w (y ⬝ c)) (.refl _)))))
  have hwT := hnc (u ⬝ (y ⬝ c)) (w ⬝ (y ⬝ c)) [b ⬝ c] hs_uw hu36
  rw [hwF] at hwT; cases hwT

/-! ## Section 2: Parametric Shielding for BOTH Targets of 2-State `XNOR` (`LEAF-MOD2`) -/

/-- **7-step parametric reset phase** (`0 ↦ m`, `m ↦ m + 1`) for ANY odd-leaf `u`:
`apps (C 0 ⬝ C m ⬝ (S ⬝ S ⬝ u)) L →⁷ apps (C m ⬝ C (m + 1) ⬝ (S ⬝ S ⬝ u)) L'`
with ALL 7 steps preserving `leaves % 2`! -/
theorem loop_zero_steps_u {m : Nat} {u : Term} {L : List Term}
    (huo : leaves u % 2 = 1)
    (hp : PureS (apps (C 0 ⬝ C m ⬝ (S ⬝ S ⬝ u)) L)) :
    let v := C m
    let x := S ⬝ S ⬝ u
    let y := v ⬝ C (m + 1) ⬝ x
    let z := v ⬝ x ⬝ y
    orb 7 (apps (C 0 ⬝ v ⬝ x) L) = apps y (z :: (u ⬝ y ⬝ z) :: L) ∧
    ∀ j, j ≤ 7 → leaves (orb j (apps (C 0 ⬝ v ⬝ x) L)) % 2 =
                 leaves (apps (C 0 ⬝ v ⬝ x) L) % 2 := by
  intro v x y z
  have hvo : leaves (C m) % 2 = 1 := C_leaves_odd m
  have hv1o : leaves (C (m + 1)) % 2 = 1 := C_leaves_odd (m + 1)
  have hxo : leaves x % 2 = 1 := by show (1 + 1 + leaves u) % 2 = 1; omega
  have hyo : leaves y % 2 = 1 := by show (leaves (C m) + leaves (C (m + 1)) + leaves x) % 2 = 1; omega
  have hzo : leaves z % 2 = 1 := by show (leaves (C m) + leaves x + leaves y) % 2 = 1; omega
  have e1 : orb 1 (apps (C 0 ⬝ v ⬝ x) L) =
            apps (S ⬝ S ⬝ v ⬝ (S ⬝ S ⬝ v) ⬝ x) L := orb_one_S_apps (L := x :: L) hp
  have hp1 := e1 ▸ orb_pure hp 1
  have e2 : orb 1 (apps (S ⬝ S ⬝ v ⬝ (S ⬝ S ⬝ v) ⬝ x) L) =
            apps (S ⬝ (S ⬝ S ⬝ v) ⬝ (v ⬝ (S ⬝ S ⬝ v)) ⬝ x) L := orb_one_S_apps (L := x :: L) hp1
  have hp2 := e2 ▸ orb_pure hp1 1
  have e3 : orb 1 (apps (S ⬝ (S ⬝ S ⬝ v) ⬝ (v ⬝ (S ⬝ S ⬝ v)) ⬝ x) L) =
            apps (S ⬝ S ⬝ v ⬝ x ⬝ y) L := orb_one_S_apps (L := L) hp2
  have hp3 := e3 ▸ orb_pure hp2 1
  have e4 : orb 1 (apps (S ⬝ S ⬝ v ⬝ x ⬝ y) L) =
            apps (S ⬝ x ⬝ (v ⬝ x) ⬝ y) L := orb_one_S_apps (L := y :: L) hp3
  have hp4 := e4 ▸ orb_pure hp3 1
  have e5 : orb 1 (apps (S ⬝ x ⬝ (v ⬝ x) ⬝ y) L) =
            apps (x ⬝ y ⬝ z) L := orb_one_S_apps (L := L) hp4
  have hp5 := e5 ▸ orb_pure hp4 1
  have e6 : orb 1 (apps (x ⬝ y ⬝ z) L) =
            apps (S ⬝ y ⬝ (u ⬝ y) ⬝ z) L := orb_one_S_apps (L := z :: L) hp5
  have hp6 := e6 ▸ orb_pure hp5 1
  have e7 : orb 1 (apps (S ⬝ y ⬝ (u ⬝ y) ⬝ z) L) =
            apps (y ⬝ z ⬝ (u ⬝ y ⬝ z)) L := orb_one_S_apps (L := L) hp6
  have o2 : orb 2 (apps (C 0 ⬝ v ⬝ x) L) = apps (S ⬝ (S ⬝ S ⬝ v) ⬝ (v ⬝ (S ⬝ S ⬝ v)) ⬝ x) L := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add, e1, e2]
  have o3 : orb 3 (apps (C 0 ⬝ v ⬝ x) L) = apps (S ⬝ S ⬝ v ⬝ x ⬝ y) L := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add, o2, e3]
  have o4 : orb 4 (apps (C 0 ⬝ v ⬝ x) L) = apps (S ⬝ x ⬝ (v ⬝ x) ⬝ y) L := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add, o3, e4]
  have o5 : orb 5 (apps (C 0 ⬝ v ⬝ x) L) = apps (x ⬝ y ⬝ z) L := by
    rw [show (5 : Nat) = 4 + 1 from rfl, orb_add, o4, e5]
  have o6 : orb 6 (apps (C 0 ⬝ v ⬝ x) L) = apps (S ⬝ y ⬝ (u ⬝ y) ⬝ z) L := by
    rw [show (6 : Nat) = 5 + 1 from rfl, orb_add, o5, e6]
  have o7 : orb 7 (apps (C 0 ⬝ v ⬝ x) L) = apps y (z :: (u ⬝ y ⬝ z) :: L) := by
    rw [show (7 : Nat) = 6 + 1 from rfl, orb_add, o6, e7]; rfl
  refine ⟨o7, fun j hj => ?_⟩
  match j with
  | 0 => rfl
  | 1 => rw [e1, leaves_apps, leaves_apps]; simp only [C, leaves, v, x]; omega
  | 2 => rw [o2, leaves_apps, leaves_apps]; simp only [C, leaves, v, x]; omega
  | 3 => rw [o3, leaves_apps, leaves_apps]; simp only [C, leaves, y, v, x]; omega
  | 4 => rw [o4, leaves_apps, leaves_apps]; simp only [C, leaves, y, v, x]; omega
  | 5 => rw [o5, leaves_apps, leaves_apps]; simp only [C, leaves, z, y, v, x]; omega
  | 6 => rw [o6, leaves_apps, leaves_apps]; simp only [C, leaves, z, y, v, x]; omega
  | 7 => rw [o7, leaves_apps, leaves_apps]; simp only [C, leaves, List.map_cons, List.sum_cons, z, y, v, x]; omega
  | j' + 8 => exfalso; omega

/-- **6-step parametric countdown phase** (`k + 1 ↦ k` for `m + 1`) for ANY odd-leaf `u`:
`apps (C (k + 1) ⬝ C (m + 1) ⬝ (S ⬝ S ⬝ u)) L →⁶ apps (C k ⬝ C (m + 1) ⬝ (S ⬝ S ⬝ u)) L'`
with ALL 6 steps preserving `leaves % 2`! -/
theorem loop_succ_steps_u {k m : Nat} {u : Term} {L : List Term}
    (huo : leaves u % 2 = 1)
    (hp : PureS (apps (C (k + 1) ⬝ C (m + 1) ⬝ (S ⬝ S ⬝ u)) L)) :
    let v := C (m + 1)
    let x := S ⬝ S ⬝ u
    let y := C k ⬝ v ⬝ x
    let z := C m ⬝ x ⬝ y
    orb 6 (apps (C (k + 1) ⬝ v ⬝ x) L) = apps y (z :: (u ⬝ y ⬝ z) :: L) ∧
    ∀ j, j ≤ 6 → leaves (orb j (apps (C (k + 1) ⬝ v ⬝ x) L)) % 2 =
                 leaves (apps (C (k + 1) ⬝ v ⬝ x) L) % 2 := by
  intro v x y z
  have hko : leaves (C k) % 2 = 1 := C_leaves_odd k
  have hmo : leaves (C m) % 2 = 1 := C_leaves_odd m
  have hvo : leaves v % 2 = 1 := C_leaves_odd (m + 1)
  have hxo : leaves x % 2 = 1 := by show (1 + 1 + leaves u) % 2 = 1; omega
  have hyo : leaves y % 2 = 1 := by show (leaves (C k) + leaves v + leaves x) % 2 = 1; omega
  have hzo : leaves z % 2 = 1 := by show (leaves (C m) + leaves x + leaves y) % 2 = 1; omega
  have e1 : orb 1 (apps (C (k + 1) ⬝ v ⬝ x) L) =
            apps (S ⬝ v ⬝ (C k ⬝ v) ⬝ x) L := orb_one_S_apps (L := x :: L) hp
  have hp1 := e1 ▸ orb_pure hp 1
  have e2 : orb 1 (apps (S ⬝ v ⬝ (C k ⬝ v) ⬝ x) L) =
            apps (S ⬝ S ⬝ C m ⬝ x ⬝ y) L := orb_one_S_apps (L := L) hp1
  have hp2 := e2 ▸ orb_pure hp1 1
  have e3 : orb 1 (apps (S ⬝ S ⬝ C m ⬝ x ⬝ y) L) =
            apps (S ⬝ x ⬝ (C m ⬝ x) ⬝ y) L := orb_one_S_apps (L := y :: L) hp2
  have hp3 := e3 ▸ orb_pure hp2 1
  have e4 : orb 1 (apps (S ⬝ x ⬝ (C m ⬝ x) ⬝ y) L) =
            apps (x ⬝ y ⬝ z) L := orb_one_S_apps (L := L) hp3
  have hp4 := e4 ▸ orb_pure hp3 1
  have e5 : orb 1 (apps (x ⬝ y ⬝ z) L) =
            apps (S ⬝ y ⬝ (u ⬝ y) ⬝ z) L := orb_one_S_apps (L := z :: L) hp4
  have hp5 := e5 ▸ orb_pure hp4 1
  have e6 : orb 1 (apps (S ⬝ y ⬝ (u ⬝ y) ⬝ z) L) =
            apps (y ⬝ z ⬝ (u ⬝ y ⬝ z)) L := orb_one_S_apps (L := L) hp5
  have o2 : orb 2 (apps (C (k + 1) ⬝ v ⬝ x) L) = apps (S ⬝ S ⬝ C m ⬝ x ⬝ y) L := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add, e1, e2]
  have o3 : orb 3 (apps (C (k + 1) ⬝ v ⬝ x) L) = apps (S ⬝ x ⬝ (C m ⬝ x) ⬝ y) L := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add, o2, e3]
  have o4 : orb 4 (apps (C (k + 1) ⬝ v ⬝ x) L) = apps (x ⬝ y ⬝ z) L := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add, o3, e4]
  have o5 : orb 5 (apps (C (k + 1) ⬝ v ⬝ x) L) = apps (S ⬝ y ⬝ (u ⬝ y) ⬝ z) L := by
    rw [show (5 : Nat) = 4 + 1 from rfl, orb_add, o4, e5]
  have o6 : orb 6 (apps (C (k + 1) ⬝ v ⬝ x) L) = apps y (z :: (u ⬝ y ⬝ z) :: L) := by
    rw [show (6 : Nat) = 5 + 1 from rfl, orb_add, o5, e6]; rfl
  refine ⟨o6, fun j hj => ?_⟩
  match j with
  | 0 => rfl
  | 1 => rw [e1, leaves_apps, leaves_apps]; simp only [C, leaves, v, x]; omega
  | 2 => rw [o2, leaves_apps, leaves_apps]; simp only [C, leaves, y, v, x]; omega
  | 3 => rw [o3, leaves_apps, leaves_apps]; simp only [C, leaves, y, v, x]; omega
  | 4 => rw [o4, leaves_apps, leaves_apps]; simp only [C, leaves, z, y, v, x]; omega
  | 5 => rw [o5, leaves_apps, leaves_apps]; simp only [C, leaves, z, y, v, x]; omega
  | 6 => rw [o6, leaves_apps, leaves_apps]; simp only [C, leaves, List.map_cons, List.sum_cons, z, y, v, x]; omega
  | j' + 7 => exfalso; omega

/-- **Global Parametric Parity Preservation**: for EVERY odd-leaf `PureS u`, `k ≤ m`, and `L`,
`leaves (orb n (apps (C k ⬝ C m ⬝ (S ⬝ S ⬝ u)) L)) % 2` is constant across ALL `n : Nat`! -/
theorem loop_preserves_leaves_mod2_u {u : Term} (huo : leaves u % 2 = 1) :
    ∀ (n : Nat) {k m : Nat} {L : List Term},
      k ≤ m → PureS (apps (C k ⬝ C m ⬝ (S ⬝ S ⬝ u)) L) →
      leaves (orb n (apps (C k ⬝ C m ⬝ (S ⬝ S ⬝ u)) L)) % 2 =
      leaves (apps (C k ⬝ C m ⬝ (S ⬝ S ⬝ u)) L) % 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k m L hkm hp
    cases k with
    | zero =>
      obtain ⟨o7, hle7⟩ := loop_zero_steps_u huo hp
      rcases Nat.lt_or_ge 7 n with hgt | hle
      · have eorb : orb n (apps (C 0 ⬝ C m ⬝ (S ⬝ S ⬝ u)) L) =
                    orb (n - 7) (orb 7 (apps (C 0 ⬝ C m ⬝ (S ⬝ S ⬝ u)) L)) := by
          rw [← orb_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
        rw [eorb, o7]
        have hp7 := o7 ▸ orb_pure hp 7
        have hrec := ih (n - 7) (by omega) (Nat.le_succ m) hp7
        exact hrec.trans (by rw [← o7]; exact hle7 7 (Nat.le_refl 7))
      · exact hle7 n hle
    | succ k' =>
      cases m with
      | zero => exfalso; omega
      | succ m' =>
        obtain ⟨o6, hle6⟩ := loop_succ_steps_u huo hp
        rcases Nat.lt_or_ge 6 n with hgt | hle
        · have eorb : orb n (apps (C (k' + 1) ⬝ C (m' + 1) ⬝ (S ⬝ S ⬝ u)) L) =
                      orb (n - 6) (orb 6 (apps (C (k' + 1) ⬝ C (m' + 1) ⬝ (S ⬝ S ⬝ u)) L)) := by
            rw [← orb_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
          rw [eorb, o6]
          have hp6 := o6 ▸ orb_pure hp 6
          have hrec := ih (n - 6) (by omega) (by omega) hp6
          exact hrec.trans (by rw [← o6]; exact hle6 6 (Nat.le_refl 6))
        · exact hle6 n hle

/-- **Parametric `XNOR` Odd-Forever Shield**: `xnorShieldOdd u := C 0 ⬝ C 0 ⬝ (S ⬝ S ⬝ u)`. -/
def xnorShieldOdd (u : Term) : Term := C 0 ⬝ C 0 ⬝ (S ⬝ S ⬝ u)

/-- **Parametric `XNOR` Even-Forever Shield**: `xnorShieldEven u := xnorShieldOdd u ⬝ S`. -/
def xnorShieldEven (u : Term) : Term := xnorShieldOdd u ⬝ S

theorem xnorShieldOdd_pure {u : Term} (hu : PureS u) : PureS (xnorShieldOdd u) :=
  .app (.app (C_pure 0) (C_pure 0)) (.app (.app .S .S) hu)

theorem xnorShieldEven_pure {u : Term} (hu : PureS u) : PureS (xnorShieldEven u) :=
  .app (xnorShieldOdd_pure hu) .S

/-- For EVERY `PureS u`, `fold (xnorShieldOdd u) = 36`! -/
theorem xnorShieldOdd_fold {u : Term} (hu : PureS u) : fold (xnorShieldOdd u) = 36 := by
  have hall : ∀ b, b < 38 → β (fold (C 0 ⬝ C 0)) (β (fold (S ⬝ S)) b) = 36 := by
    have h : (List.range 38).all (fun b =>
        β (fold (C 0 ⬝ C 0)) (β (fold (S ⬝ S)) b) == 36) = true := by decide +kernel
    intro b hb
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
    exact h b hb
  exact hall (fold u) (HnfS.fold_lt hu)

/-- For EVERY `PureS u`, `fold (xnorShieldEven u) = 36`! -/
theorem xnorShieldEven_fold {u : Term} (hu : PureS u) : fold (xnorShieldEven u) = 36 :=
  fold_app_36 (xnorShieldOdd_fold hu) .S

/-- **Parametric `XNOR` Shielding (Target `true`)**:
For EVERY odd-leaf `PureS u`, `xnorShieldOdd u` is eternal and non-collapsing for `xnorAut` target `true`! -/
theorem xnorShieldOdd_eternal {u : Term} (hu : PureS u) (huo : leaves u % 2 = 1) :
    Eternal xnorAut.obs true (xnorShieldOdd u) := by
  intro hf
  rw [fire_iff] at hf
  obtain ⟨n, hn⟩ := hf
  have hodd : leaves (orb n (xnorShieldOdd u)) % 2 = 1 := by
    have h := loop_preserves_leaves_mod2_u huo n (L := []) (Nat.le_refl 0) (xnorShieldOdd_pure hu)
    have h0 : leaves (xnorShieldOdd u) % 2 = 1 := by
      show (leaves (C 0) + leaves (C 0) + (1 + 1 + leaves u)) % 2 = 1
      have hc := C_leaves_odd 0; omega
    exact h.trans h0
  have hev := xnorAut_eval (orb_pure (xnorShieldOdd_pure hu) n)
  rw [if_neg (by omega)] at hev
  have hobs : xnorAut.obs (orb n (xnorShieldOdd u)) = false := by
    show decide ((xnorAut.eval (orb n (xnorShieldOdd u))).val = 1) = false
    rw [hev]; rfl
  rw [hobs] at hn; cases hn

/-- **Parametric `XNOR` Shielding (Target `false`)**:
For EVERY odd-leaf `PureS u`, `xnorShieldEven u` is eternal and non-collapsing for `xnorAut` target `false`! -/
theorem xnorShieldEven_eternal {u : Term} (hu : PureS u) (huo : leaves u % 2 = 1) :
    Eternal xnorAut.obs false (xnorShieldEven u) := by
  intro hf
  rw [fire_iff] at hf
  obtain ⟨n, hn⟩ := hf
  have heven : leaves (orb n (xnorShieldEven u)) % 2 = 0 := by
    have h := loop_preserves_leaves_mod2_u huo n (L := [S]) (Nat.le_refl 0) (xnorShieldEven_pure hu)
    have h0 : leaves (xnorShieldEven u) % 2 = 0 := by
      show (leaves (C 0) + leaves (C 0) + (1 + 1 + leaves u) + 1) % 2 = 0
      have hc := C_leaves_odd 0; omega
    exact h.trans h0
  have hev := xnorAut_eval (orb_pure (xnorShieldEven_pure hu) n)
  rw [if_pos heven] at hev
  have hobs : xnorAut.obs (orb n (xnorShieldEven u)) = true := by
    show decide ((xnorAut.eval (orb n (xnorShieldEven u))).val = 1) = true
    rw [hev]; rfl
  rw [hobs] at hn; cases hn

/-- 5-leaf 1-step `XNOR`-firing bomb: `xnorBomb := S ⬝ S ⬝ S ⬝ (S ⬝ S)` (5 leaves, odd → 6 leaves, even at step 1!). -/
def xnorBomb : Term := S ⬝ S ⬝ S ⬝ (S ⬝ S)

theorem xnorBomb_pure : PureS xnorBomb :=
  .app (.app (.app .S .S) .S) (.app .S .S)

theorem xnorBomb_leaves_odd : leaves xnorBomb % 2 = 1 := rfl

theorem xnorBomb_fires_one : xnorAut.obs (orb 1 xnorBomb) = true := by decide +kernel

/-- 17-leaf `fold = 36` shielded bomb eternal & non-collapsing for 2-state `XNOR` target `true`! -/
def xnorShieldOddBomb : Term := xnorShieldOdd xnorBomb

/-- 18-leaf `fold = 36` shielded bomb eternal & non-collapsing for 2-state `XNOR` target `false`! -/
def xnorShieldEvenBomb : Term := xnorShieldEven xnorBomb

theorem xnorShieldOddBomb_eternal : Eternal xnorAut.obs true xnorShieldOddBomb :=
  xnorShieldOdd_eternal xnorBomb_pure xnorBomb_leaves_odd

theorem xnorShieldEvenBomb_eternal : Eternal xnorAut.obs false xnorShieldEvenBomb :=
  xnorShieldEven_eternal xnorBomb_pure xnorBomb_leaves_odd

theorem xnorShieldOddBomb_non_collapsing :
    ∀ n f L, orb n xnorShieldOddBomb = apps f L → fold f = 36 → ¬ OutConst xnorAut L :=
  fun _ _ L _ _ => xnorAut_never_outConst L

theorem xnorShieldEvenBomb_non_collapsing :
    ∀ n f L, orb n xnorShieldEvenBomb = apps f L → fold f = 36 → ¬ OutConst xnorAut L :=
  fun _ _ L _ _ => xnorAut_never_outConst L

/-- **Exact Parity-Conditional Firing for 2-State `XNOR` (`fold = 36`)**:
For EVERY `k : Nat`, `xnorShieldOdd (sPow k S)` has `fold = 36` and fires `xnorAut.obs = true`
**if and only if `k` is odd** (eternal for all even `k`, firing at step `0` for all odd `k`)! -/
theorem xnorShield_parity_fire_iff (k : Nat) :
    Fire xnorAut.obs true (xnorShieldOdd (sPow k S)) ↔ k % 2 = 1 := by
  have hleaves : leaves (sPow k S) = k + 1 := by
    induction k with
    | zero => rfl
    | succ k ih => show 1 + leaves (sPow k S) = k + 2; omega
  have hp : PureS (sPow k S) := sPow_pure .S k
  constructor
  · intro hf
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · exfalso
      exact xnorShieldOdd_eternal hp (by omega) hf
    · exact h1
  · intro h1
    rw [fire_iff]
    refine ⟨0, ?_⟩
    have hev := xnorAut_eval (xnorShieldOdd_pure hp)
    have heven : leaves (xnorShieldOdd (sPow k S)) % 2 = 0 := by
      show (leaves (C 0) + leaves (C 0) + (1 + 1 + leaves (sPow k S))) % 2 = 0
      have hc := C_leaves_odd 0; omega
    rw [if_pos heven] at hev
    show decide ((xnorAut.eval (xnorShieldOdd (sPow k S))).val = 1) = true
    rw [hev]; rfl

end FireXnorShield
