import Ski.ConvUpgrade

/-!
# SI6 — Fast-Growing Positive Arithmetic Strictly Inside `{S, B, I}` (SI3 Prop. 4 Sharpness)

Complementing the `{S, B, W, I}` Church-function floor `φ(n) ≥ n` under full equational
conversion (`ConvUpgrade.floor_terms_conv`, `ConvUpgrade.no_pred_terms_conv`,
`ConvUpgrade.no_bounded_test_terms_conv` via `BConfluence.church_rosser`), this module proves
that even strictly weaker **`{S, B, I}`** (without `W` or `C`) already computes arbitrary
exponentiation, self-exponentiation, and super-exponential hyper-towers:

- **`exp_sbi_spec`**: `BSteps basisSBI (churchSBI m ⋄ churchSBI n ⋄ f ⋄ x) (iterApp ((n + 1) ^ (m + 1)) f x)`.
- **`powSelf_sbi_spec`**: `powSelf_sbi := cS ⋄ cI ⋄ cI` (`InBasis basisSBI powSelf_sbi`) computes
  `n ↦ n^n`: `BSteps basisSBI (powSelf_sbi ⋄ churchSBI n ⋄ f ⋄ x) (iterApp ((n + 1) ^ (n + 1)) f x)`.
- **`tower2_sbi_spec`**: `churchSBI m ⋄ powSelf_sbi ⋄ churchSBI 1` computes the super-exponential
  hyper-tower `tower2 (m + 1)` (`tower2 0 = 2`, `tower2 (k + 1) = (tower2 k) ^ (tower2 k)` =
  `2, 4, 256, 256^256, ...`) strictly inside `{S, B, I}`.
- **`si6_fast_growing_summary`**: contrasts this fast-growing `{S, B, I}` arithmetic with
  `ConvUpgrade.floor_terms_conv` and `ConvUpgrade.no_pred_terms_conv` on `{S, B, W, I}`.
-/

namespace SI6Power
open WeakBases CubeInterior ConvUpgrade

theorem iterApp_add (a b : Nat) (f x : BTerm) :
    iterApp a f (iterApp b f x) = iterApp (a + b) f x := by
  induction a with
  | zero => simp [iterApp]
  | succ a ih => simp [iterApp, ih, Nat.succ_add]

theorem bsteps_iterApp_arg {bs : Basis} (k : Nat) (f : BTerm) {x y : BTerm}
    (h : BSteps bs x y) : BSteps bs (iterApp k f x) (iterApp k f y) := by
  induction k with
  | zero => exact h
  | succ k ih => exact BSteps.appR f ih

theorem bsteps_iterApp_mul {bs : Basis} (k M : Nat) (hfn f : BTerm)
    (hstep : ∀ y, BSteps bs (hfn ⋄ y) (iterApp M f y)) (x : BTerm) :
    BSteps bs (iterApp k hfn x) (iterApp (k * M) f x) := by
  induction k generalizing x with
  | zero => simp [iterApp]; exact .refl x
  | succ k ih =>
    have h1 : BSteps bs (hfn ⋄ iterApp k hfn x) (iterApp M f (iterApp k hfn x)) :=
      hstep (iterApp k hfn x)
    have h2 : BSteps bs (iterApp M f (iterApp k hfn x)) (iterApp M f (iterApp (k * M) f x)) :=
      bsteps_iterApp_arg M f (ih x)
    rw [iterApp_add, show M + k * M = (k + 1) * M by rw [Nat.succ_mul, Nat.add_comm]] at h2
    exact h1.trans h2

theorem iterApp_churchSBI (n : Nat) : ∀ (m : Nat) (f x : BTerm),
    BSteps basisSBI (iterApp m (churchSBI n) f ⋄ x) (iterApp ((n + 1) ^ m) f x)
  | 0, f, x => by simp [iterApp, Nat.pow_zero]; exact .refl _
  | m + 1, f, x => by
    have h1 : BSteps basisSBI (churchSBI n ⋄ iterApp m (churchSBI n) f ⋄ x)
        (iterApp (n + 1) (iterApp m (churchSBI n) f) x) :=
      churchSBI_spec n (iterApp m (churchSBI n) f) x
    have h2 : BSteps basisSBI (iterApp (n + 1) (iterApp m (churchSBI n) f) x)
        (iterApp ((n + 1) * (n + 1) ^ m) f x) :=
      bsteps_iterApp_mul (n + 1) ((n + 1) ^ m) (iterApp m (churchSBI n) f) f
        (fun y => iterApp_churchSBI n m f y) x
    rw [show (n + 1) * (n + 1) ^ m = (n + 1) ^ (m + 1) by rw [Nat.pow_succ, Nat.mul_comm]] at h2
    exact h1.trans h2

/-- **Exponentiation Strictly Inside `{S, B, I}` (`exp_sbi_spec`)**:
`churchSBI m ⋄ churchSBI n ⋄ f ⋄ x →*_{SBI} f^{(n+1)^(m+1)} x` (exponentiation `n^m` is `I`). -/
theorem exp_sbi_spec (m n : Nat) (f x : BTerm) :
    BSteps basisSBI (churchSBI m ⋄ churchSBI n ⋄ f ⋄ x)
      (iterApp ((n + 1) ^ (m + 1)) f x) :=
  (BSteps.appL x (churchSBI_spec m (churchSBI n) f)).trans (iterApp_churchSBI n (m + 1) f x)

/-- Self-exponentiation `n ↦ n^n` inside `{S, B, I}`: `powSelf_sbi := cS ⋄ cI ⋄ cI` (`M`). -/
def powSelf_sbi : BTerm := cS ⋄ cI ⋄ cI

theorem powSelf_sbi_inBasis : InBasis basisSBI powSelf_sbi := ⟨⟨rfl, rfl⟩, rfl⟩

/-- **`n ↦ n^n` Strictly Inside `{S, B, I}` (`powSelf_sbi_spec`)**:
`powSelf_sbi ⋄ churchSBI n ⋄ f ⋄ x →*_{SBI} f^{(n+1)^(n+1)} x`. -/
theorem powSelf_sbi_spec (n : Nat) (f x : BTerm) :
    BSteps basisSBI (powSelf_sbi ⋄ churchSBI n ⋄ f ⋄ x)
      (iterApp ((n + 1) ^ (n + 1)) f x) := by
  have hM : BSteps basisSBI (powSelf_sbi ⋄ churchSBI n) (churchSBI n ⋄ churchSBI n) :=
    .step (.S cI cI (churchSBI n) rfl)
      (.step (.appL (cI ⋄ churchSBI n) (.I (churchSBI n) rfl))
        (.step (.appR (churchSBI n) (.I (churchSBI n) rfl)) (.refl _)))
  exact (BSteps.appL x (BSteps.appL f hM)).trans (exp_sbi_spec n n f x)

/-- Super-exponential hyper-tower `tower2 0 = 2`, `tower2 (k + 1) = (tower2 k) ^ (tower2 k)`
(`2, 4, 256, 256^256, ...`). -/
def tower2 : Nat → Nat
  | 0 => 2
  | k + 1 => tower2 k ^ tower2 k

theorem tower2_pos : ∀ k : Nat, 1 ≤ tower2 k
  | 0 => by decide
  | k + 1 => by
    have hk := tower2_pos k
    show 1 ≤ tower2 k ^ tower2 k
    exact Nat.one_le_pow _ _ hk

theorem churchSBI_powSelf_step (t : BTerm) (N : Nat)
    (ht : ∀ f x, BSteps basisSBI (t ⋄ f ⋄ x) (iterApp N f x)) :
    ∀ f x, BSteps basisSBI ((powSelf_sbi ⋄ t) ⋄ f ⋄ x) (iterApp (N ^ N) f x) := by
  intro f x
  have hM : BSteps basisSBI (powSelf_sbi ⋄ t) (t ⋄ t) :=
    .step (.S cI cI t rfl)
      (.step (.appL (cI ⋄ t) (.I t rfl))
        (.step (.appR t (.I t rfl)) (.refl _)))
  have h1 : BSteps basisSBI ((powSelf_sbi ⋄ t) ⋄ f ⋄ x) (iterApp N t f ⋄ x) :=
    (BSteps.appL x (BSteps.appL f hM)).trans (BSteps.appL x (ht t f))
  have h2 : ∀ j (g y : BTerm), BSteps basisSBI (iterApp j t g ⋄ y) (iterApp (N ^ j) g y) := by
    intro j
    induction j with
    | zero => intro g y; simp [iterApp, Nat.pow_zero]; exact .refl _
    | succ j ih =>
      intro g y
      have ha : BSteps basisSBI (t ⋄ iterApp j t g ⋄ y) (iterApp N (iterApp j t g) y) :=
        ht (iterApp j t g) y
      have hb : BSteps basisSBI (iterApp N (iterApp j t g) y) (iterApp (N * N ^ j) g y) :=
        bsteps_iterApp_mul N (N ^ j) (iterApp j t g) g (fun z => ih g z) y
      rw [show N * N ^ j = N ^ (j + 1) by rw [Nat.pow_succ, Nat.mul_comm]] at hb
      exact ha.trans hb
  exact h1.trans (h2 N f x)

/-- **Super-Exponential Hyper-Tower Strictly Inside `{S, B, I}` (`tower2_sbi_spec`)**:
`churchSBI m ⋄ powSelf_sbi ⋄ churchSBI 1` computes `tower2 (m + 1)` (`4, 256, 256^256, ...`)
strictly inside `{S, B, I}` (NO `C`, NO `W`). -/
theorem tower2_sbi_spec (m : Nat) (f x : BTerm) :
    BSteps basisSBI (churchSBI m ⋄ powSelf_sbi ⋄ churchSBI 1 ⋄ f ⋄ x)
      (iterApp (tower2 (m + 1)) f x) := by
  have h1 : BSteps basisSBI (churchSBI m ⋄ powSelf_sbi ⋄ churchSBI 1)
      (iterApp (m + 1) powSelf_sbi (churchSBI 1)) :=
    churchSBI_spec m powSelf_sbi (churchSBI 1)
  have h2 : ∀ k g y, BSteps basisSBI (iterApp k powSelf_sbi (churchSBI 1) ⋄ g ⋄ y)
      (iterApp (tower2 k) g y) := by
    intro k
    induction k with
    | zero => exact fun g y => churchSBI_spec 1 g y
    | succ k ih => exact churchSBI_powSelf_step _ (tower2 k) ih
  exact (BSteps.appL x (BSteps.appL f h1)).trans (h2 (m + 1) f x)

/-- **Sharp Two-Sided Portrait of `{S, B, I}` / `{S, B, W, I}`**:
`{S, B, I}` already computes exponentiation `n^m`, self-power `n^n`, and super-exponential
hyper-towers `tower2 (m + 1)`, while even `{S, B, W, I}` under full `BConv` obeys the floor
`n + 1 ≤ k` (`ConvUpgrade.floor_terms_conv`) and cannot compute predecessor (`no_pred_terms_conv`). -/
theorem si6_fast_growing_summary :
    (∀ m n f x, BSteps basisSBI (churchSBI m ⋄ churchSBI n ⋄ f ⋄ x)
      (iterApp ((n + 1) ^ (m + 1)) f x)) ∧
    (∀ n f x, BSteps basisSBI (powSelf_sbi ⋄ churchSBI n ⋄ f ⋄ x)
      (iterApp ((n + 1) ^ (n + 1)) f x)) ∧
    (∀ m f x, BSteps basisSBI (churchSBI m ⋄ powSelf_sbi ⋄ churchSBI 1 ⋄ f ⋄ x)
      (iterApp (tower2 (m + 1)) f x)) ∧
    (∀ F, InBasis basisSBWI F → ∀ n k,
      BConv basisSBWI (F ⋄ churchSBI n ⋄ vx ⋄ vy) (iterApp k vx vy) → n + 1 ≤ k) ∧
    (∀ F, InBasis basisSBWI F → ∀ n,
      ¬ BConv basisSBWI (F ⋄ churchSBI (n + 1) ⋄ vx ⋄ vy) (iterApp (n + 1) vx vy)) :=
  ⟨exp_sbi_spec, powSelf_sbi_spec, tower2_sbi_spec,
   fun F hF n k h => floor_terms_conv F hF n k h,
   fun F hF n => no_pred_terms_conv F hF n⟩

end SI6Power
