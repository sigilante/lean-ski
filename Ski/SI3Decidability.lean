import Ski.CubeInterior

/-!
# SI3 — `{S, B, W, I}` Church-Function Lower Bound (`φ(n) ≥ n`), Sharp `{S, B, C, I}` Crossings, and `{S, I}` Deep Head-Divergence

This module resolves the two open questions left by `Ski.WeakBases` (#212) and
`Ski.CubeInterior` (#213) for the `SI`-series:

## What is proved

### Part 1 — `{S, B, W, I}` Church-Function Lower Bound (`φ(n) ≥ n`) & Non-Branching Obstruction
Despite `{S, B, I}` / `{S, B, W, I}` already containing all positive Church numerals `c_n`
(`n ≥ 1`), `succ`, `add`, `mul`, `W`, and Turing's fixed-point combinator `Θ`, Law 3's
rightmost-order discipline (`NoClosedRightOfCn`) severely restricts all Church functions:
- Over `BTerm` with an abstract `n`-iterator rule `cnAtom ⋄ g ⋄ y → iterApp n g y` (`CnStep n`,
  `CnSteps n`, where `cnAtom := cJ` acts as an inert `n`-iterator atom unused by `basisSBWI`):
  - **`sbwi_church_lower_bound`**: For every closed `{S, B, W, I}` term `F` (`InBasis basisSBWI F`)
    and every `n ≥ 1`, if `CnSteps n (F ⋄ cnAtom ⋄ vx ⋄ vy) (iterApp k vx vy)`, then **`n ≤ k`**.
  - **`no_pred_in_SBWI`**: No closed `{S, B, W, I}` term computes Church predecessor
    (`c_{n+2} ↦ c_{n+1}`).
  - **`no_bounded_test_in_SBWI`**: No closed `{S, B, W, I}` term maps all `c_n` (`n ≥ 2`) into
    `{c_1, ..., c_B}` (ruling out `isOne`, parity, `mod d`, constant maps, and bounded
    conditional branching on Church numerals).
- **`no_absorb_in_SBWI`**: No closed `{S, B, W, I}` term defines the `λI`-absorber
  `F ⋄ x ⋄ y →* x ⋄ I ⋄ y` (via `NoClosedRightOfX` extended to `basisSBWI`).
- **Sharpness in `{S, B, C, I}`**:
  - `absorb_sbci := cC ⋄ cI ⋄ cI` (`absorb_sbci_spec`: `absorb_sbci ⋄ x ⋄ y →* x ⋄ cI ⋄ y`).
  - `pair_sbci := cB ⋄ cC ⋄ (cC ⋄ cI)` (`pair_sbci_spec`: `pair_sbci ⋄ x ⋄ y ⋄ f →* f ⋄ x ⋄ y`,
    sharpening `CubeInterior.no_pair_in_SBWI`).
  - `church_absorb_spec`: `∀ n x, BSteps basisSBI (churchSBI n ⋄ cI ⋄ x) x`.

### Part 2 — `{S, I}` (`PureSI`) Deep Head-Divergence (`DivSI`) & `S^k I` Staircase (`k = 3 ≠ 4`)
- `Fin 3`-indexed inductive `{S, I}` divergence grammar `SIState` built over `OneSI t := Steps t (S ⬝ I)`:
  - **`divSI_no_whnf`**: Every term in `DivSI` (applied to any spine `L`) has no `Whnf`.
  - **`iterSI_3_S_I_eval`** and **`iterSI_4_S_I_no_whnf`**: `(S, I)` separates `S^3 I` (WHNF in 5 steps)
    from `S^4 I` (enters `DivSI` at step 3 and has no `Whnf`), upgrading `si_breaks_C4_tower_collapse`
    to **5 adjacent HNF separations** (`0 ≠ 1`, `3 ≠ 4`, `4 ≠ 5`, `5 ≠ 6`, `6 ≠ 7`) on `S^k I`
    (`si_five_adjacent_hnf_separations`).
-/

namespace SI3Decidability
open Term HnfS WeakBases CubeInterior

/-! ## Part 1: `{S, B, W, I}` Church-Function Lower Bound (`φ(n) ≥ n`) & Sharp Crossings -/

section Part1SBWI

/-- Use `cJ` (unused in `basisSBWI`) as the abstract `n`-iterator atom `cn` (`cn ⋄ g ⋄ y → iterApp n g y`). -/
abbrev cnAtom : BTerm := cJ

/-- Count occurrences of the abstract `n`-iterator atom `cnAtom`. -/
def cnCount : BTerm → Nat
  | .comb .J => 1
  | .comb _ => 0
  | .var _ => 0
  | .app f a => cnCount f + cnCount a

theorem cnCount_of_sbwi : ∀ {t : BTerm}, InBasis basisSBWI t → cnCount t = 0
  | .comb .S, _ => rfl
  | .comb .B, _ => rfl
  | .comb .W, _ => rfl
  | .comb .I, _ => rfl
  | .comb .C, h => by cases h
  | .comb .T, h => by cases h
  | .comb .J, h => by cases h
  | .var _, h => h.elim
  | .app _ _, ⟨hf, ha⟩ => by simp [cnCount, cnCount_of_sbwi hf, cnCount_of_sbwi ha]

theorem cnCount_iterApp_vars (k : Nat) : cnCount (iterApp k vx vy) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih => simp [iterApp, cnCount, ih]

theorem varCount_iterApp_0 (k : Nat) : varCount 0 (iterApp k vx vy) = k := by
  induction k with
  | zero => rfl
  | succ m ih => simp [iterApp, varCount, ih]; omega

theorem varCount_iterApp_general (v k : Nat) (g y : BTerm) :
    varCount v (iterApp k g y) = k * varCount v g + varCount v y := by
  induction k with
  | zero => simp [iterApp]
  | succ m ih =>
    simp only [iterApp, varCount, ih]
    rw [Nat.succ_mul]
    omega

theorem cnCount_iterApp_general (k : Nat) (g y : BTerm) :
    cnCount (iterApp k g y) = k * cnCount g + cnCount y := by
  induction k with
  | zero => simp [iterApp]
  | succ m ih =>
    simp only [iterApp, cnCount, ih]
    rw [Nat.succ_mul]
    omega

/-- One-step full reduction for `{S, B, W, I}` together with the abstract `n`-iterator `cnAtom`. -/
inductive CnStep (n : Nat) : BTerm → BTerm → Prop
  | S (x y z : BTerm) : CnStep n (cS ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ (y ⋄ z))
  | B (x y z : BTerm) : CnStep n (cB ⋄ x ⋄ y ⋄ z) (x ⋄ (y ⋄ z))
  | W (x y : BTerm)   : CnStep n (cW ⋄ x ⋄ y) ((x ⋄ y) ⋄ y)
  | I (x : BTerm)     : CnStep n (cI ⋄ x) x
  | Cn (g y : BTerm)  : CnStep n (cnAtom ⋄ g ⋄ y) (iterApp n g y)
  | appL {f f' : BTerm} (a : BTerm) : CnStep n f f' → CnStep n (f ⋄ a) (f' ⋄ a)
  | appR (f : BTerm) {a a' : BTerm} : CnStep n a a' → CnStep n (f ⋄ a) (f ⋄ a')

inductive CnSteps (n : Nat) : BTerm → BTerm → Prop
  | refl (t : BTerm) : CnSteps n t t
  | step {t u v : BTerm} : CnStep n t u → CnSteps n u v → CnSteps n t v

theorem cnStep_varCount_mono {n : Nat} (hn : 1 ≤ n) (v : Nat) {t u : BTerm} (h : CnStep n t u) :
    varCount v t ≤ varCount v u := by
  induction h with
  | S _ _ _ => simp only [varCount]; omega
  | B _ _ _ => simp only [varCount]; omega
  | W _ _ => simp only [varCount]; omega
  | I _ => simp only [varCount]; omega
  | Cn g y =>
    simp only [varCount, varCount_iterApp_general]
    have hmul : varCount v g ≤ n * varCount v g := by
      have := Nat.mul_le_mul_right (varCount v g) hn
      simpa using this
    omega
  | appL _ _ ih => simp only [varCount]; omega
  | appR _ _ ih => simp only [varCount]; omega

/-- Active tag weight: `cn`, `vx` (`f`), or `vy` (`x`). -/
def hasActive (t : BTerm) : Prop :=
  1 ≤ cnCount t ∨ 1 ≤ varCount 0 t ∨ 1 ≤ varCount 1 t

/-- `NoClosedRightOfCn t`: in every subterm `p ⋄ q` of `t`, if `cnCount p ≥ 1`, then `hasActive q`
(i.e. `q` contains `cn`, `f`, or `x`). -/
def NoClosedRightOfCn : BTerm → Prop
  | .comb _ => True
  | .var _ => True
  | .app p q => NoClosedRightOfCn p ∧ NoClosedRightOfCn q ∧ (1 ≤ cnCount p → hasActive q)

theorem noClosedRightOfCn_of_zero : ∀ {t : BTerm}, cnCount t = 0 → NoClosedRightOfCn t
  | .comb _, _ => trivial
  | .var _, _ => trivial
  | .app _ _, h => by
    simp only [cnCount] at h
    exact ⟨noClosedRightOfCn_of_zero (by omega), noClosedRightOfCn_of_zero (by omega),
      fun h1 => by exfalso; omega⟩

theorem noClosedRightOfCn_iterApp (n : Nat) {g y : BTerm}
    (hg : NoClosedRightOfCn g) (hy : NoClosedRightOfCn y)
    (hag : hasActive g) (hay : hasActive y) :
    NoClosedRightOfCn (iterApp n g y) := by
  induction n with
  | zero => exact hy
  | succ k ih =>
    refine ⟨hg, ih, fun _ => ?_⟩
    cases k with
    | zero => exact hay
    | succ m =>
      rcases hag with hcn | h0 | h1
      · exact .inl (by simp only [iterApp, cnCount]; omega)
      · exact .inr (.inl (by simp only [iterApp, varCount]; omega))
      · exact .inr (.inr (by simp only [iterApp, varCount]; omega))

/-- **Core `{S, B, W, I} + c_n` Invariant**:
`NoClosedRightOfCn t ∧ (1 ≤ cnCount t ∨ n ≤ varCount 0 t ∨ 2 ≤ varCount 1 t)`. -/
def SBWIChurchInv (n : Nat) (t : BTerm) : Prop :=
  NoClosedRightOfCn t ∧ (1 ≤ cnCount t ∨ n ≤ varCount 0 t ∨ 2 ≤ varCount 1 t)

theorem hasActive_of_noClosed_cnStep {n : Nat} (hn : 1 ≤ n) {t u : BTerm}
    (hnc : NoClosedRightOfCn t) (ha : hasActive t) (h : CnStep n t u) : hasActive u := by
  induction h with
  | S _ _ _ =>
    rcases ha with hcn | h0 | h1
    · exact .inl (by simp only [cnCount] at hcn ⊢; omega)
    · exact .inr (.inl (by simp only [varCount] at h0 ⊢; omega))
    · exact .inr (.inr (by simp only [varCount] at h1 ⊢; omega))
  | B _ _ _ =>
    rcases ha with hcn | h0 | h1
    · exact .inl (by simp only [cnCount] at hcn ⊢; omega)
    · exact .inr (.inl (by simp only [varCount] at h0 ⊢; omega))
    · exact .inr (.inr (by simp only [varCount] at h1 ⊢; omega))
  | W _ _ =>
    rcases ha with hcn | h0 | h1
    · exact .inl (by simp only [cnCount] at hcn ⊢; omega)
    · exact .inr (.inl (by simp only [varCount] at h0 ⊢; omega))
    · exact .inr (.inr (by simp only [varCount] at h1 ⊢; omega))
  | I _ =>
    rcases ha with hcn | h0 | h1
    · exact .inl (by simp only [cnCount] at hcn ⊢; omega)
    · exact .inr (.inl (by simp only [varCount] at h0 ⊢; omega))
    · exact .inr (.inr (by simp only [varCount] at h1 ⊢; omega))
  | Cn g y =>
    have hag : hasActive g := hnc.1.2.2 (by simp [cnCount])
    rcases hag with hcn | h0 | h1
    · exact .inl (by
        rw [cnCount_iterApp_general]
        have := Nat.mul_le_mul_right (cnCount g) hn
        simp only [Nat.one_mul] at this
        omega)
    · exact .inr (.inl (by
        rw [varCount_iterApp_general]
        have := Nat.mul_le_mul_right (varCount 0 g) hn
        simp only [Nat.one_mul] at this
        omega))
    · exact .inr (.inr (by
        rw [varCount_iterApp_general]
        have := Nat.mul_le_mul_right (varCount 1 g) hn
        simp only [Nat.one_mul] at this
        omega))
  | @appL f f' a s ih =>
    rcases ha with hcn | h0 | h1
    · rcases Nat.eq_zero_or_pos (cnCount f) with hf0 | hfp
      · exact .inl (by simp only [cnCount] at hcn ⊢; omega)
      · rcases ih hnc.1 (.inl hfp) with hcn' | h0' | h1'
        · exact .inl (by simp only [cnCount]; omega)
        · exact .inr (.inl (by simp only [varCount]; omega))
        · exact .inr (.inr (by simp only [varCount]; omega))
    · exact .inr (.inl (Nat.le_trans h0 (cnStep_varCount_mono hn 0 (.appL a s))))
    · exact .inr (.inr (Nat.le_trans h1 (cnStep_varCount_mono hn 1 (.appL a s))))
  | @appR f a a' s ih =>
    rcases ha with hcn | h0 | h1
    · rcases Nat.eq_zero_or_pos (cnCount a) with ha0 | hap
      · exact .inl (by simp only [cnCount] at hcn ⊢; omega)
      · rcases ih hnc.2.1 (.inl hap) with hcn' | h0' | h1'
        · exact .inl (by simp only [cnCount]; omega)
        · exact .inr (.inl (by simp only [varCount]; omega))
        · exact .inr (.inr (by simp only [varCount]; omega))
    · exact .inr (.inl (Nat.le_trans h0 (cnStep_varCount_mono hn 0 (.appR f s))))
    · exact .inr (.inr (Nat.le_trans h1 (cnStep_varCount_mono hn 1 (.appR f s))))

theorem cnCount_zero_step {n : Nat} {t u : BTerm} (h : CnStep n t u) (hz : cnCount t = 0) :
    cnCount u = 0 := by
  induction h with
  | S _ _ _ => simp only [cnCount] at hz ⊢; omega
  | B _ _ _ => simp only [cnCount] at hz ⊢; omega
  | W _ _ => simp only [cnCount] at hz ⊢; omega
  | I _ => simp only [cnCount] at hz ⊢; omega
  | Cn _ _ => simp [cnCount] at hz
  | appL _ _ ih => simp only [cnCount] at hz ⊢; have := ih (by omega); omega
  | appR _ _ ih => simp only [cnCount] at hz ⊢; have := ih (by omega); omega

theorem noClosedRightOfCn_step {n : Nat} (hn : 1 ≤ n) {t u : BTerm}
    (hnc : NoClosedRightOfCn t) (h : CnStep n t u) : NoClosedRightOfCn u := by
  induction h with
  | S a b c =>
    obtain ⟨⟨⟨_, ha, _⟩, hb, hab⟩, hc, habc⟩ := hnc
    have hca : 1 ≤ cnCount a → hasActive c := fun h0 => habc (by simp only [cnCount]; omega)
    have hcb : 1 ≤ cnCount b → hasActive c := fun h0 => habc (by simp only [cnCount]; omega)
    have hba : 1 ≤ cnCount a → hasActive b := fun h0 => hab (by simp only [cnCount]; omega)
    refine ⟨⟨ha, hc, hca⟩, ⟨hb, hc, hcb⟩, fun hac => ?_⟩
    rcases Nat.eq_zero_or_pos (cnCount c) with hc0 | hcp
    · have ha1 : 1 ≤ cnCount a := by simp only [cnCount] at hac; omega
      rcases hba ha1 with h1 | h2 | h3
      · exact .inl (by simp only [cnCount]; omega)
      · exact .inr (.inl (by simp only [varCount]; omega))
      · exact .inr (.inr (by simp only [varCount]; omega))
    · exact .inl (by simp only [cnCount]; omega)
  | B a b c =>
    obtain ⟨⟨⟨_, ha, _⟩, hb, hab⟩, hc, habc⟩ := hnc
    have hcb : 1 ≤ cnCount b → hasActive c := fun h0 => habc (by simp only [cnCount]; omega)
    have hba : 1 ≤ cnCount a → hasActive b := fun h0 => hab (by simp only [cnCount]; omega)
    refine ⟨ha, ⟨hb, hc, hcb⟩, fun h0a => ?_⟩
    rcases hba h0a with h1 | h2 | h3
    · exact .inl (by simp only [cnCount]; omega)
    · exact .inr (.inl (by simp only [varCount]; omega))
    · exact .inr (.inr (by simp only [varCount]; omega))
  | W a b =>
    obtain ⟨⟨_, ha, _⟩, hb, hab⟩ := hnc
    have hba : 1 ≤ cnCount a → hasActive b := fun h0 => hab (by simp only [cnCount]; omega)
    refine ⟨⟨ha, hb, hba⟩, hb, fun hab' => ?_⟩
    rcases Nat.eq_zero_or_pos (cnCount b) with hb0 | hbp
    · exact hba (by simp only [cnCount] at hab'; omega)
    · exact .inl hbp
  | I _ => exact hnc.2.1
  | Cn g y =>
    exact noClosedRightOfCn_iterApp n hnc.1.2.1 hnc.2.1
      (hnc.1.2.2 (by simp [cnCount])) (hnc.2.2 (by simp [cnCount]))
  | @appL f f' a s ih =>
    refine ⟨ih hnc.1, hnc.2.1, fun h0 => ?_⟩
    rcases Nat.eq_zero_or_pos (cnCount f) with hf0 | hfp
    · have := cnCount_zero_step s hf0; exfalso; omega
    · exact hnc.2.2 hfp
  | @appR f a a' s ih =>
    refine ⟨hnc.1, ih hnc.2.1, fun h0 => hasActive_of_noClosed_cnStep hn hnc.2.1 (hnc.2.2 h0) s⟩

theorem sbwiChurchInv_step {n : Nat} (hn : 2 ≤ n) {t u : BTerm}
    (ht : SBWIChurchInv n t) (h : CnStep n t u) : SBWIChurchInv n u := by
  have hn1 : 1 ≤ n := by omega
  refine ⟨noClosedRightOfCn_step hn1 ht.1 h, ?_⟩
  rcases ht.2 with hcn | h0 | h1
  · have hnc := ht.1
    clear ht
    induction h with
    | S _ _ _ => exact .inl (by simp only [cnCount] at hcn ⊢; omega)
    | B _ _ _ => exact .inl (by simp only [cnCount] at hcn ⊢; omega)
    | W _ _ => exact .inl (by simp only [cnCount] at hcn ⊢; omega)
    | I _ => exact .inl (by simp only [cnCount] at hcn ⊢; omega)
    | Cn g y =>
      rcases hnc.1.2.2 (by simp [cnCount]) with hgc | hg0 | hg1
      · exact .inl (by
          rw [cnCount_iterApp_general]
          have := Nat.mul_le_mul_right (cnCount g) hn1
          simp only [Nat.one_mul] at this
          omega)
      · exact .inr (.inl (by
          rw [varCount_iterApp_general]
          have := Nat.mul_le_mul_left n hg0
          simp only [Nat.mul_one] at this
          omega))
      · exact .inr (.inr (by
          rw [varCount_iterApp_general]
          have := Nat.mul_le_mul_left n hg1
          simp only [Nat.mul_one] at this
          omega))
    | @appL f f' a s ih =>
      rcases Nat.eq_zero_or_pos (cnCount f) with hf0 | hfp
      · exact .inl (by simp only [cnCount] at hcn ⊢; omega)
      · rcases ih hfp hnc.1 with hcn' | h0' | h1'
        · exact .inl (by simp only [cnCount]; omega)
        · exact .inr (.inl (by simp only [varCount]; omega))
        · exact .inr (.inr (by simp only [varCount]; omega))
    | @appR f a a' s ih =>
      rcases Nat.eq_zero_or_pos (cnCount a) with ha0 | hap
      · exact .inl (by simp only [cnCount] at hcn ⊢; omega)
      · rcases ih hap hnc.2.1 with hcn' | h0' | h1'
        · exact .inl (by simp only [cnCount]; omega)
        · exact .inr (.inl (by simp only [varCount]; omega))
        · exact .inr (.inr (by simp only [varCount]; omega))
  · exact .inr (.inl (Nat.le_trans h0 (cnStep_varCount_mono hn1 0 h)))
  · exact .inr (.inr (Nat.le_trans h1 (cnStep_varCount_mono hn1 1 h)))

theorem sbwiChurchInv_steps {n : Nat} (hn : 2 ≤ n) {t u : BTerm}
    (ht : SBWIChurchInv n t) (h : CnSteps n t u) : SBWIChurchInv n u := by
  induction h with
  | refl _ => exact ht
  | step s _ ih => exact ih (sbwiChurchInv_step hn ht s)

/-- **`{S, B, W, I}` Church-Function Lower Bound (`φ(n) ≥ n`)**:
For every closed `{S, B, W, I}` term `F` and every `n ≥ 1`, if `F ⋄ c_n ⋄ f ⋄ x →* f^k x`,
then `n ≤ k`. -/
theorem sbwi_church_lower_bound (F : BTerm) (hF : InBasis basisSBWI F) (n k : Nat) (hn : 1 ≤ n)
    (h : CnSteps n (F ⋄ cnAtom ⋄ vx ⋄ vy) (iterApp k vx vy)) : n ≤ k := by
  rcases Nat.eq_or_lt_of_le hn with rfl | h2
  · have hmono : ∀ {a b : BTerm}, CnSteps 1 a b → varCount 0 a ≤ varCount 0 b := by
      intro a b hab
      induction hab with
      | refl _ => exact Nat.le_refl _
      | step s _ ih => exact Nat.le_trans (cnStep_varCount_mono (Nat.le_refl 1) 0 s) ih
    have hle := hmono h
    rw [varCount_iterApp_0] at hle
    simp only [varCount, varCount_of_inBasis 0 hF] at hle
    omega
  · have hF0 : cnCount F = 0 := cnCount_of_sbwi hF
    have hstart : SBWIChurchInv n (F ⋄ cnAtom ⋄ vx ⋄ vy) :=
      ⟨⟨⟨⟨noClosedRightOfCn_of_zero hF0, trivial, fun h1 => by exfalso; omega⟩,
         trivial, fun _ => .inr (.inl (by simp [varCount]))⟩,
        trivial, fun _ => .inr (.inr (by simp [varCount]))⟩,
       .inl (by simp [cnCount])⟩
    have hend := sbwiChurchInv_steps h2 hstart h
    rcases hend.2 with hcn | h0 | h1
    · rw [cnCount_iterApp_vars] at hcn; exfalso; omega
    · rw [varCount_iterApp_0] at h0; exact h0
    · rw [varCount_iterApp_1] at h1; exfalso; omega

/-- **No Church Predecessor in `{S, B, W, I}`**:
No closed `{S, B, W, I}` term maps `c_{n+2}` to `c_{n+1}` (even with `W` and Turing's `Θ`). -/
theorem no_pred_in_SBWI (F : BTerm) (hF : InBasis basisSBWI F) (n : Nat) :
    ¬ CnSteps (n + 2) (F ⋄ cnAtom ⋄ vx ⋄ vy) (iterApp (n + 1) vx vy) := by
  intro h
  have hle := sbwi_church_lower_bound F hF (n + 2) (n + 1) (by omega) h
  omega

/-- **No Bounded Test / Parity / `isOne` / Constant Map on Church Numerals in `{S, B, W, I}`**:
No closed `{S, B, W, I}` term maps all `c_n` (`n ≥ 2`) into `{c_1, ..., c_B}`. -/
theorem no_bounded_test_in_SBWI (F : BTerm) (hF : InBasis basisSBWI F) (B : Nat) :
    ¬ ∀ n, 2 ≤ n → ∃ k, k ≤ B ∧ CnSteps n (F ⋄ cnAtom ⋄ vx ⋄ vy) (iterApp k vx vy) := by
  intro hall
  rcases hall (B + 2) (by omega) with ⟨k, hkB, hrun⟩
  have hle := sbwi_church_lower_bound F hF (B + 2) k (by omega) hrun
  omega

/-- Extension of `NoClosedRightOfX` to `BStep basisSBWI` (including `W`). -/
theorem noClosedRightOfX_sbwi_step {t u : BTerm} (ht : NoClosedRightOfX t)
    (h : BStep basisSBWI t u) : NoClosedRightOfX u := by
  induction h with
  | S a b c _ =>
    obtain ⟨⟨⟨_, ha, _⟩, hb, hab⟩, hc, habc⟩ := ht
    have hca : 1 ≤ varCount 0 a → 1 ≤ varCount 0 c ∨ 1 ≤ varCount 1 c := fun h0 =>
      habc (by simp only [varCount]; omega)
    have hcb : 1 ≤ varCount 0 b → 1 ≤ varCount 0 c ∨ 1 ≤ varCount 1 c := fun h0 =>
      habc (by simp only [varCount]; omega)
    have hba : 1 ≤ varCount 0 a → 1 ≤ varCount 0 b ∨ 1 ≤ varCount 1 b := fun h0 =>
      hab (by simp only [varCount]; omega)
    refine ⟨⟨ha, hc, hca⟩, ⟨hb, hc, hcb⟩, fun hac => ?_⟩
    simp only [varCount] at hac ⊢
    rcases Nat.eq_zero_or_pos (varCount 0 c) with h0c | h0c
    · have h0a : 1 ≤ varCount 0 a := by omega
      rcases hba h0a with h0b | h1b
      · exact .inl (by omega)
      · exact .inr (by omega)
    · exact .inl (by omega)
  | B a b c _ =>
    obtain ⟨⟨⟨_, ha, _⟩, hb, hab⟩, hc, habc⟩ := ht
    have hcb : 1 ≤ varCount 0 b → 1 ≤ varCount 0 c ∨ 1 ≤ varCount 1 c := fun h0 =>
      habc (by simp only [varCount]; omega)
    have hba : 1 ≤ varCount 0 a → 1 ≤ varCount 0 b ∨ 1 ≤ varCount 1 b := fun h0 =>
      hab (by simp only [varCount]; omega)
    refine ⟨ha, ⟨hb, hc, hcb⟩, fun h0a => ?_⟩
    simp only [varCount]
    rcases hba h0a with h0b | h1b
    · exact .inl (by omega)
    · exact .inr (by omega)
  | C _ _ _ hc => cases hc
  | W a b _ =>
    obtain ⟨⟨_, ha, _⟩, hb, hab⟩ := ht
    have hba : 1 ≤ varCount 0 a → 1 ≤ varCount 0 b ∨ 1 ≤ varCount 1 b := fun h0 =>
      hab (by simp only [varCount]; omega)
    refine ⟨⟨ha, hb, hba⟩, hb, fun hab' => ?_⟩
    rcases Nat.eq_zero_or_pos (varCount 0 b) with h0b | h0b
    · exact hba (by simp only [varCount] at hab'; omega)
    · exact .inl h0b
  | T _ _ hT => cases hT
  | I _ _ => exact ht.2.1
  | J _ _ _ _ hj => cases hj
  | @appL f f' _ s ih =>
    refine ⟨ih ht.1, ht.2.1, fun h0 => ?_⟩
    have hz : ∀ {p q : BTerm}, BStep basisSBWI p q → varCount 0 p = 0 → varCount 0 q = 0 := by
      intro p q hs
      induction hs with
      | S _ _ _ _ => intro h; simp only [varCount] at h ⊢; omega
      | B _ _ _ _ => intro h; simp only [varCount] at h ⊢; omega
      | C _ _ _ hc => cases hc
      | W _ _ _ => intro h; simp only [varCount] at h ⊢; omega
      | T _ _ hT => cases hT
      | I _ _ => intro h; simp only [varCount] at h ⊢; omega
      | J _ _ _ _ hj => cases hj
      | appL _ _ ih' => intro h; simp only [varCount] at h ⊢; have := ih' (by omega); omega
      | appR _ _ ih' => intro h; simp only [varCount] at h ⊢; have := ih' (by omega); omega
    apply ht.2.2
    rcases Nat.eq_zero_or_pos (varCount 0 f) with h0f | h0f
    · have := hz s h0f; exfalso; omega
    · exact h0f
  | appR _ s ih =>
    refine ⟨ht.1, ih ht.2.1, fun h0 => ?_⟩
    rcases ht.2.2 h0 with h0g | h1g
    · exact .inl (Nat.le_trans h0g (varCount_mono_step 0 s))
    · exact .inr (Nat.le_trans h1g (varCount_mono_step 1 s))

theorem noClosedRightOfX_sbwi_bsteps {t u : BTerm} (ht : NoClosedRightOfX t)
    (h : BSteps basisSBWI t u) : NoClosedRightOfX u := by
  induction h with
  | refl _ => exact ht
  | step s _ ih => exact ih (noClosedRightOfX_sbwi_step ht s)

/-- **No `λI`-Absorber in `{S, B, W, I}`**: no closed `{S, B, W, I}` term satisfies
`F ⋄ x ⋄ y →* x ⋄ I ⋄ y`. -/
theorem no_absorb_in_SBWI (F : BTerm) (hF : InBasis basisSBWI F) :
    ¬ BSteps basisSBWI (F ⋄ vx ⋄ vy) (vx ⋄ cI ⋄ vy) := by
  intro h
  have hF0 : varCount 0 F = 0 := varCount_of_inBasis 0 hF
  have hstart : NoClosedRightOfX (F ⋄ vx ⋄ vy) :=
    ⟨⟨noClosedRightOfX_of_var0_zero hF0, trivial, fun h0 => by exfalso; omega⟩,
     trivial, fun _ => .inr (by simp [varCount])⟩
  have hend := noClosedRightOfX_sbwi_bsteps hstart h
  rcases hend.1.2.2 (by simp [varCount]) with h0 | h1
  · simp [varCount] at h0
  · simp [varCount] at h1

/-! ### Sharpness Crossings in `{S, B, C, I}` -/

def absorb_sbci : BTerm := cC ⋄ cI ⋄ cI
def pair_sbci : BTerm := cB ⋄ cC ⋄ (cC ⋄ cI)

theorem absorb_sbci_inBasis : InBasis basisSBCI absorb_sbci := ⟨⟨rfl, rfl⟩, rfl⟩
theorem pair_sbci_inBasis : InBasis basisSBCI pair_sbci := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- Adding `C` immediately unlocks the `λI`-absorber `absorb_sbci ⋄ x ⋄ y →* x ⋄ I ⋄ y`. -/
theorem absorb_sbci_spec (x y : BTerm) :
    BSteps basisSBCI (absorb_sbci ⋄ x ⋄ y) (x ⋄ cI ⋄ y) :=
  BSteps.appL y (.step (.C cI cI x rfl) (.step (.appL cI (.I x rfl)) (.refl _)))

/-- Adding `C` immediately unlocks Church/`λI`-pairing `pair_sbci ⋄ x ⋄ y ⋄ f →* f ⋄ x ⋄ y`
(sharpening `CubeInterior.no_pair_in_SBWI`). -/
theorem pair_sbci_spec (x y f : BTerm) :
    BSteps basisSBCI (pair_sbci ⋄ x ⋄ y ⋄ f) (f ⋄ x ⋄ y) :=
  .step (.appL f (.appL y (.B cC (cC ⋄ cI) x rfl)))
    (.step (.C (cC ⋄ cI ⋄ x) y f rfl)
      (.step (.appL y (.C cI x f rfl))
        (.step (.appL y (.appL x (.I f rfl))) (.refl _))))

/-- Every positive Church numeral absorbs `I`: `churchSBI n ⋄ I ⋄ x →* x`. -/
theorem church_absorb_spec (n : Nat) (x : BTerm) :
    BSteps basisSBI (churchSBI n ⋄ cI ⋄ x) x := by
  have h1 := churchSBI_spec n cI x
  have h2 : ∀ k, BSteps basisSBI (iterApp k cI x) x := by
    intro k
    induction k with
    | zero => exact .refl x
    | succ m ih => exact .step (.I _ rfl) ih
  exact h1.trans (h2 (n + 1))

end Part1SBWI

/-! ## Part 2: `{S, I}` (`PureSI`) Deep Head-Divergence (`DivSI`) & 5-Level `S^k I` Staircase -/

section Part2SIDiv

/-- `OneSI t`: `t` head-reduces to `S ⬝ I`. -/
def OneSI (t : Term) : Prop := Steps t (S ⬝ I)

/-- Mutually inductive `{S, I}` divergence grammar:
- `SIState 0 t`: `OneSI t` (`Steps t (S ⬝ I)`)
- `SIState 1 t`: `TwoSI t` (`h ⬝ x` with `OneSI h` and `AnySI x`)
- `SIState 2 t`: `DivSI t` (guaranteed head-divergent!) -/
inductive SIState : Fin 3 → Term → Prop
  | one {t : Term} : OneSI t → SIState 0 t
  | two {h x : Term} {k : Fin 3} : OneSI h → SIState k x → SIState 1 (h ⬝ x)
  | divBase1 {a b : Term} : SIState 1 a → SIState 1 b → SIState 2 (a ⬝ b)
  | divBase2 {a b : Term} : SIState 1 a → SIState 2 b → SIState 2 (a ⬝ b)
  | divApp {a b : Term} {k : Fin 3} : SIState 2 a → SIState k b → SIState 2 (a ⬝ b)

theorem siState_app_ge1 {x b : Term} {kx : Fin 3} (hx : SIState kx x)
    (hb : SIState 1 b ∨ SIState 2 b) : SIState 1 (x ⬝ b) ∨ SIState 2 (x ⬝ b) := by
  cases hx with
  | one h1 =>
    rcases hb with hb1 | hb2
    · exact .inl (.two h1 hb1)
    · exact .inl (.two h1 hb2)
  | two h1 h2 =>
    rcases hb with hb1 | hb2
    · exact .inr (.divBase1 (.two h1 h2) hb1)
    · exact .inr (.divBase2 (.two h1 h2) hb2)
  | divBase1 h1 h2 =>
    rcases hb with hb1 | hb2
    · exact .inr (.divApp (.divBase1 h1 h2) hb1)
    · exact .inr (.divApp (.divBase1 h1 h2) hb2)
  | divBase2 h1 h2 =>
    rcases hb with hb1 | hb2
    · exact .inr (.divApp (.divBase2 h1 h2) hb1)
    · exact .inr (.divApp (.divBase2 h1 h2) hb2)
  | divApp h1 h2 =>
    rcases hb with hb1 | hb2
    · exact .inr (.divApp (.divApp h1 h2) hb1)
    · exact .inr (.divApp (.divApp h1 h2) hb2)

theorem siState_div_of_ge1 {a b : Term}
    (ha : SIState 1 a ∨ SIState 2 a) (hb : SIState 1 b ∨ SIState 2 b) : SIState 2 (a ⬝ b) := by
  rcases ha with ha1 | ha2
  · rcases hb with hb1 | hb2
    · exact .divBase1 ha1 hb1
    · exact .divBase2 ha1 hb2
  · rcases hb with hb1 | hb2
    · exact .divApp ha2 hb1
    · exact .divApp ha2 hb2

theorem divSI_no_whnf_aux :
    ∀ n (t : Term) (L : List Term) (w : Term),
      SIState 2 t → Whnf w → ¬ StepsN n (appsL t L) w := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t L w ht hw
    have hstep_base : ∀ {a b : Term} (M : List Term),
        SIState 1 a → (SIState 1 b ∨ SIState 2 b) → ¬ StepsN n (appsL (a ⬝ b) M) w := by
      intro a b M ha hb hrun
      cases ha with
      | @two h x kx hh hx =>
        have hstep1 : Steps (appsL (h ⬝ x ⬝ b) M) (appsL (S ⬝ I ⬝ x ⬝ b) M) :=
          appsL_steps (Steps.left b (Steps.left x hh)) M
        have hstep2 : Step (appsL (S ⬝ I ⬝ x ⬝ b) M) (appsL (I ⬝ b ⬝ (x ⬝ b)) M) :=
          appsL_step (.S I x b) M
        have hstep3 : Step (appsL (I ⬝ b ⬝ (x ⬝ b)) M) (appsL (b ⬝ (x ⬝ b)) M) :=
          appsL_step (.left (x ⬝ b) (.I b)) M
        rcases stepsN_det_steps hstep1 hrun hw with ⟨m1, hm1, hr1⟩
        rcases stepsN_det_step hstep2 hr1 hw with ⟨m2, hm2, hr2⟩
        rcases stepsN_det_step hstep3 hr2 hw with ⟨m3, hm3, hr3⟩
        have hlt : m3 < n := by omega
        exact ih m3 hlt (b ⬝ (x ⬝ b)) M w (siState_div_of_ge1 hb (siState_app_ge1 hx hb)) hw hr3
    have hsub : ∀ {k : Fin 3} {u : Term} (hu : SIState k u), k = 2 →
        ∀ (M : List Term), ¬ StepsN n (appsL u M) w := by
      intro k u hu
      induction hu with
      | one _ => intro hk; cases hk
      | two _ _ => intro hk; cases hk
      | divBase1 ha hb => intro _ M; exact hstep_base M ha (.inl hb)
      | divBase2 ha hb => intro _ M; exact hstep_base M ha (.inr hb)
      | @divApp a b _ _ _ iha => intro hk M hrun; exact iha hk (b :: M) hrun
    exact hsub ht rfl L

/-- **Deep `{S, I}` Head-Divergence Theorem**: every term in `SIState 2` (applied to any spine `L`)
has no `Whnf`. -/
theorem divSI_no_whnf (t : Term) (ht : SIState 2 t) (L : List Term) :
    ¬ ∃ w, Eval (appsL t L) w := by
  rintro ⟨w, hst, hw⟩
  rcases stepsN_of_steps hst with ⟨n, hn⟩
  exact divSI_no_whnf_aux n t L w ht hw hn

-- Context 5: `(S, I)` separates `k = 3` (WHNF in 5 steps) from `k = 4` (enters `SIState 2` at step 3!)
theorem iterSI_3_S_I_eval : ∃ w, Eval (iterSI 3 ⬝ S ⬝ I) w :=
  eval_of_runWhnfB 8 (by decide)

theorem iterSI_4_S_I_no_whnf : ¬ ∃ w, Eval (iterSI 4 ⬝ S ⬝ I) w := by
  intro ⟨w, hst, hw⟩
  have h1 : Step (iterSI 4 ⬝ S ⬝ I) (iterSI 3 ⬝ I ⬝ (S ⬝ I)) := .S (iterSI 3) S I
  have h2 : Step (iterSI 3 ⬝ I ⬝ (S ⬝ I)) (iterSI 2 ⬝ (S ⬝ I) ⬝ (I ⬝ (S ⬝ I))) :=
    .S (iterSI 2) I (S ⬝ I)
  have h3 : Step (iterSI 2 ⬝ (S ⬝ I) ⬝ (I ⬝ (S ⬝ I)))
      ((S ⬝ I ⬝ (I ⬝ (S ⬝ I))) ⬝ (S ⬝ I ⬝ (I ⬝ (S ⬝ I)))) :=
    .S (iterSI 1) (S ⬝ I) (I ⬝ (S ⬝ I))
  have hst1 := steps_of_step_eval h1 hst hw
  have hst2 := steps_of_step_eval h2 hst1 hw
  have hst3 := steps_of_step_eval h3 hst2 hw
  have hOneSI : OneSI (I ⬝ (S ⬝ I)) := .step (.I (S ⬝ I)) (.refl (S ⬝ I))
  have hTwo : SIState 1 (S ⬝ I ⬝ (I ⬝ (S ⬝ I))) := .two (.refl (S ⬝ I)) (.one hOneSI)
  have hDiv : SIState 2 ((S ⬝ I ⬝ (I ⬝ (S ⬝ I))) ⬝ (S ⬝ I ⬝ (I ⬝ (S ⬝ I)))) :=
    .divBase1 hTwo hTwo
  exact divSI_no_whnf _ hDiv [] ⟨w, hst3, hw⟩

/-- **5-Level Adjacent HNF Staircase on `S^k I` in `{S, I}`**:
Explicit HNF-separating contexts between adjacent levels `0 ≠ 1`, `3 ≠ 4`, `4 ≠ 5`, `5 ≠ 6`,
and `6 ≠ 7`. -/
theorem si_five_adjacent_hnf_separations :
    ((∃ w, Eval (iterSI 0 ⬝ I ⬝ M_term) w) ∧ ¬ ∃ w, Eval (iterSI 1 ⬝ I ⬝ M_term) w) ∧
    ((∃ w, Eval (iterSI 3 ⬝ S ⬝ I) w) ∧ ¬ ∃ w, Eval (iterSI 4 ⬝ S ⬝ I) w) ∧
    ((∃ w, Eval (iterSI 4 ⬝ S ⬝ (S ⬝ S)) w) ∧ ¬ ∃ w, Eval (iterSI 5 ⬝ S ⬝ (S ⬝ S)) w) ∧
    ((∃ w, Eval (iterSI 5 ⬝ S ⬝ S) w) ∧ ¬ ∃ w, Eval (iterSI 6 ⬝ S ⬝ S) w) ∧
    ((∃ w, Eval (iterSI 6 ⬝ I ⬝ S) w) ∧ ¬ ∃ w, Eval (iterSI 7 ⬝ I ⬝ S) w) :=
  ⟨⟨iterSI_0_I_M_eval, iterSI_1_I_M_no_whnf⟩,
   ⟨iterSI_3_S_I_eval, iterSI_4_S_I_no_whnf⟩,
   ⟨iterSI_4_S_SS_eval, iterSI_5_S_SS_no_whnf⟩,
   ⟨iterSI_5_S_S_eval, iterSI_6_S_S_no_whnf⟩,
   ⟨iterSI_6_I_S_eval, iterSI_7_I_S_no_whnf⟩⟩

/-- **SI3 Headline Summary Theorem** (representative headline from each part):
1. Every `{S, B, W, I}`-definable Church function satisfies `φ(n) ≥ n` for all `n ≥ 1` (`sbwi_church_lower_bound`),
2. No bounded test exists in `{S, B, W, I}` (`no_bounded_test_in_SBWI`),
3. No `λI`-absorber exists in `{S, B, W, I}` (`no_absorb_in_SBWI`), while `{S, B, C, I}` defines
   both `absorb_sbci` and `pair_sbci`,
4. `{S, I}` separates `S^3 I` (WHNF) from `S^4 I` (no WHNF) under `(S, I)`. -/
theorem si3_summary :
    (∀ F, InBasis basisSBWI F → ∀ n k, 1 ≤ n →
      CnSteps n (F ⋄ cnAtom ⋄ vx ⋄ vy) (iterApp k vx vy) → n ≤ k) ∧
    (∀ F, InBasis basisSBWI F → ∀ B,
      ¬ ∀ n, 2 ≤ n → ∃ k, k ≤ B ∧ CnSteps n (F ⋄ cnAtom ⋄ vx ⋄ vy) (iterApp k vx vy)) ∧
    (∀ F, InBasis basisSBWI F → ¬ BSteps basisSBWI (F ⋄ vx ⋄ vy) (vx ⋄ cI ⋄ vy)) ∧
    (InBasis basisSBCI absorb_sbci ∧ ∀ x y, BSteps basisSBCI (absorb_sbci ⋄ x ⋄ y) (x ⋄ cI ⋄ y)) ∧
    (InBasis basisSBCI pair_sbci ∧ ∀ x y f, BSteps basisSBCI (pair_sbci ⋄ x ⋄ y ⋄ f) (f ⋄ x ⋄ y)) ∧
    ((∃ w, Eval (iterSI 3 ⬝ S ⬝ I) w) ∧ ¬ ∃ w, Eval (iterSI 4 ⬝ S ⬝ I) w) :=
  ⟨sbwi_church_lower_bound,
   no_bounded_test_in_SBWI,
   no_absorb_in_SBWI,
   ⟨absorb_sbci_inBasis, absorb_sbci_spec⟩,
   ⟨pair_sbci_inBasis, pair_sbci_spec⟩,
   ⟨iterSI_3_S_I_eval, iterSI_4_S_I_no_whnf⟩⟩

end Part2SIDiv

end SI3Decidability
