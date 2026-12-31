import Ski.LamIBasis
import Ski.BConfluence
import Ski.WeakBases
import Ski.SI4HnfIndex

/-!
# `{S, I}` Lark Obstruction, `K`-Free $\lambda I$-Böhm Separability, & Infinite WN/HNF Index

This module formalizes three tightly connected results across the 3-axis conservation cube and
the $\lambda I$-calculus, all strictly constructive (`{propext, Quot.sound}` only, zero `K`):

## Part 1 — `{S, I}` Lark & Right-Application Obstruction (`no_L_in_SI`)
In `{S, I}`, pointwise fixed points exist (`I ⬝ t = t`, `M ⬝ M = Ω`), whereas `{S, B, I}` already
has Turing's fixed-point combinator `Θ` (`CubeInterior`). The classic Mockingbird-to-Sage-Bird
bridge is Smullyan's **Lark** `L x y = x (y y)` (since `S L L` is a fixed-point combinator).
Using a 10-line root-balance invariant `BothSidesHaveY` / `LarkInv` under `BSteps basisSI` and
`BConfluence.bconv_normal`, we prove:
- **`no_vx_app_y_in_SI`**: For every closed `{S, I}` term `F` and every `BStep`-normal term `u`
  with `1 ≤ varCount 1 u` and `u ≠ vy`, `¬ BConv basisSI (F ⋄ vx ⋄ vy) (vx ⋄ u)`.
- **`no_L_in_SI`**: `{S, I}` cannot define the Lark combinator `L` (`L ⋄ x ⋄ y =_β x ⋄ (y ⋄ y)`).
*(Note: whether `{S, I}` admits an arbitrary fixed-point combinator `Y` without `B` or `L` remains
an open `{S, I}` NCFP-strength question; `Fin 2..5` applicative models of `{S, I}` all admit FPCs.)*

## Part 2 — `K`-Free $\lambda I$-Böhm Separability & Infinite WN Index (`Ski/Lambda.lean`)
Building on `Ski/LamIBasis.lean` (`IsLamI`, `Closed`, `LConv`), we construct zero-`K` closed
`IsLamI` separating families for all positive Church numerals `c_n` (`n ≥ 1`):
- `lamM := λ x. x x`, `lamOmega := lamM ⬝ lamM` (`lamOmega_no_lnf : ¬ HasLnf lamOmega`).
- `lamStepI := λ y. y I`, `lamP 0 := lamM`, `lamP (k + 1) := λ y. y (lamP k)` (all `Closed`,
  `IsLamI`, zero `K`).
- **Normalizing equational $\lambda I$-Böhm separation (`lamI_bohm_sep_church`)**:
  `bohmSepE m := λ c. c lamStepI (lamP m)` satisfies `bohmSepE m ⬝ c_m →* lamM` and
  `bohmSepE m ⬝ c_n →* lamI` for every `1 ≤ m < n`.
- **Observational WN separation (`bohmSepD_iff_gt`)**:
  `bohmSepD m := λ c. c lamStepI (lamP m) lamM` satisfies
  `HasLnf (bohmSepD m ⬝ c_n) ↔ m < n` for all `m ≥ 1, n ≥ 1` (reducing to normal form `lamM`
  for `n > m` and to `lamOmega` for `n ≤ m`).
- **Infinite Myhill–Nerode WN index in $\lambda I$ (`no_finite_wn_algebra_lamI`)**:
  No finite applicative homomorphism `φ : Lam → Fin N` can decide `HasLnf` on closed `IsLamI` terms.

## Part 3 — Infinite Myhill–Nerode HNF Index Already in `{S, B, I}` (Zero `C`, Zero `K`, Zero `W`!)
Using deterministic leftmost weak head reduction `BHStep bs` on `WeakBases.BTerm`, we prove that
for ANY basis `bs` containing `{S, B, I}` (so both `basisSBI` and `basisSBCI`), the Church
numerals `churchSBI n` (`c_{n+1}`) applied to `cB`, `omegaB`, and `m ≥ 1` copies of `cI` satisfy:
- **`church_numerals_inf_hnf_sep`**:
  `HasBWhnf bs (bapps (churchSBI n ⋄ cB ⋄ omegaB) (a :: rest)) ↔ rest.length ≤ n`.
- **`no_finite_hnf_algebra_SBI`** & **`no_finite_hnf_algebra_SBCI`**:
  No finite applicative homomorphism `φ : BTerm → Fin N` can decide `HasBWhnf` on closed `{S, B, I}`
  (or `{S, B, C, I}`) terms — showing that adding `B` to `{S, I}` already blows the HNF index to
  `∞` even behind Law 3 (`M2`, zero branching, zero `C`).
-/

namespace LamIFpBohm
open Lam LamIBasis WeakBases BConfluence

/-! ## Utility: Constructive Pigeonhole on `Fin N` (Zero `Classical.choice`) -/

/-- Constructive pigeonhole: given `f : Nat → Fin N`, if `f i ≠ f j` for all `i < j ≤ N`,
contradiction. -/
theorem pigeonhole_fin {N : Nat} (f : Nat → Fin N)
    (hinj : ∀ i j, i < j → j ≤ N → f i ≠ f j) : False := by
  have hnodup : ∀ k, k ≤ N + 1 → ((List.range k).map (fun i => (f i).val)).Nodup := by
    intro k hk
    induction k with
    | zero => exact List.nodup_nil
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton]
      rw [List.nodup_append]
      refine ⟨ih (by omega), by simp only [List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self], ?_⟩
      intro a ha b hb heq
      simp only [List.mem_singleton] at hb
      subst hb
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨i, hi, hfi⟩ := ha
      have hval : (f i).val = (f k).val := hfi.trans heq
      exact hinj i k hi (by omega) (Fin.ext hval)
  have hlt : ∀ x ∈ (List.range (N + 1)).map (fun i => (f i).val), x < N := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact (f i).isLt
  have hle := SI4HnfIndex.nodup_lt_length_le N _ (hnodup (N + 1) (Nat.le_refl _)) hlt
  simp only [List.length_map, List.length_range] at hle
  omega

/-! ## Part 1: `{S, I}` Lark & Right-Application Obstruction (`no_L_in_SI`) -/

section Part1SILark

/-- Root balance invariant: both children of the root application contain `vy` (`var 1`). -/
def BothSidesHaveY : BTerm → Prop
  | .app p q => 1 ≤ varCount 1 p ∧ 1 ≤ varCount 1 q
  | _ => False

theorem bothSidesHaveY_bstep {t u : BTerm} (ht : BothSidesHaveY t) (h : BStep basisSI t u) :
    BothSidesHaveY u := by
  cases h with
  | S a b c _ =>
    have hc : 1 ≤ varCount 1 c := ht.2
    exact ⟨Nat.le_trans hc (Nat.le_add_left _ _), Nat.le_trans hc (Nat.le_add_left _ _)⟩
  | B _ _ _ hb => cases hb
  | C _ _ _ hc => cases hc
  | W _ _ hw => cases hw
  | T _ _ ht' => cases ht'
  | I _ _ => exact absurd ht.1 (Nat.not_succ_le_zero 0)
  | J _ _ _ _ hj => cases hj
  | appL _ s =>
    exact ⟨Nat.le_trans ht.1 (varCount_mono_step 1 s), ht.2⟩
  | appR _ s =>
    exact ⟨ht.1, Nat.le_trans ht.2 (varCount_mono_step 1 s)⟩

/-- Helper: `varCount 1 a = 0` is preserved by `BStep basisSI`. -/
theorem varCount1_zero_bstep_SI {a b : BTerm} (h : BStep basisSI a b) (ha : varCount 1 a = 0) :
    varCount 1 b = 0 := by
  induction h with
  | S _ _ _ _ => simp only [varCount] at ha ⊢; omega
  | B _ _ _ hb => cases hb
  | C _ _ _ hc => cases hc
  | W _ _ hw => cases hw
  | T _ _ ht => cases ht
  | I _ _ => simp only [varCount] at ha ⊢; omega
  | J _ _ _ _ hj => cases hj
  | appL _ _ ih => simp only [varCount] at ha ⊢; have := ih (by omega); omega
  | appR _ _ ih => simp only [varCount] at ha ⊢; have := ih (by omega); omega

/-- Combined `{S, I}` invariant for `F ⋄ vx ⋄ vy`: either both sides of the root application
contain `vy`, or `t = g ⋄ vy` with `varCount 1 g = 0` and `1 ≤ varCount 0 g`. -/
def LarkInv (t : BTerm) : Prop :=
  BothSidesHaveY t ∨ ∃ g, t = g ⋄ vy ∧ varCount 1 g = 0 ∧ 1 ≤ varCount 0 g

theorem larkInv_bstep {t u : BTerm} (ht : LarkInv t) (h : BStep basisSI t u) : LarkInv u := by
  rcases ht with hb | ⟨g, rfl, hg1, hg0⟩
  · exact .inl (bothSidesHaveY_bstep hb h)
  · cases h with
    | S a b _ _ =>
      exact .inl ⟨Nat.le_add_left 1 _, Nat.le_add_left 1 _⟩
    | B _ _ _ hb => cases hb
    | C _ _ _ hc => cases hc
    | W _ _ hw => cases hw
    | T _ _ ht' => cases ht'
    | I _ _ => exact absurd hg0 (Nat.not_succ_le_zero 0)
    | J _ _ _ _ hj => cases hj
    | appL _ s =>
      exact .inr ⟨_, rfl, varCount1_zero_bstep_SI s hg1,
        Nat.le_trans hg0 (varCount_mono_step 0 s)⟩
    | appR _ s => cases s

theorem larkInv_bsteps {t u : BTerm} (ht : LarkInv t) (h : BSteps basisSI t u) : LarkInv u := by
  induction h with
  | refl _ => exact ht
  | step s _ ih => exact ih (larkInv_bstep ht s)

/-- General `{S, I}` right-application obstruction: for any closed `{S, I}` term `F` and any
`BStep`-normal term `u` containing `vy` with `u ≠ vy`, `F ⋄ vx ⋄ vy` is NOT convertible to
`vx ⋄ u` in `{S, I}`. -/
theorem no_vx_app_y_in_SI (F : BTerm) (hF : InBasis basisSI F) {u : BTerm}
    (hnorm : Normal basisSI u) (hu_y : 1 ≤ varCount 1 u) (hu_ne : u ≠ vy) :
    ¬ BConv basisSI (F ⋄ vx ⋄ vy) (vx ⋄ u) := by
  intro hconv
  have hnorm_rhs : Normal basisSI (vx ⋄ u) := by
    intro w hs
    cases hs with
    | appL _ s => cases s
    | appR _ s => exact hnorm _ s
  have hsteps : BSteps basisSI (F ⋄ vx ⋄ vy) (vx ⋄ u) := bconv_normal hconv hnorm_rhs
  have h0 : LarkInv (F ⋄ vx ⋄ vy) :=
    .inr ⟨F ⋄ vx, rfl, by simp only [varCount, varCount_of_inBasis 1 hF],
      by simp only [varCount, varCount_of_inBasis 0 hF]; exact Nat.le_refl 1⟩
  have hend := larkInv_bsteps h0 hsteps
  rcases hend with hb | ⟨g, heq, _, _⟩
  · exact Nat.not_succ_le_zero 0 hb.1
  · cases heq
    exact hu_ne rfl

/-- **No Lark combinator `L` in `{S, I}`**: no closed `{S, I}` term `F` satisfies
`F ⋄ x ⋄ y =_β x ⋄ (y ⋄ y)` under full `{S, I}` conversion. -/
theorem no_L_in_SI (F : BTerm) (hF : InBasis basisSI F) :
    ¬ BConv basisSI (F ⋄ vx ⋄ vy) (vx ⋄ (vy ⋄ vy)) := by
  apply no_vx_app_y_in_SI F hF
  · intro w hs
    cases hs with
    | appL _ s => cases s
    | appR _ s => cases s
  · decide
  · intro h; cases h

end Part1SILark

/-! ## Part 2: `K`-Free $\lambda I$-Böhm Separability & Infinite WN Index (`Ski/Lambda.lean`) -/

section Part2LamIBohm

/-- Weak normalizability in the untyped $\lambda$-calculus: `t` β-reduces to a normal form. -/
def HasLnf (t : Lam) : Prop := ∃ u, LSteps t u ∧ LNormal u

/-- Mockingbird `M := λ x. x x` in `Lam`. -/
def lamM : Lam := .lam (.app (.var 0) (.var 0))

/-- Self-loop `Ω := M M` in `Lam`. -/
def lamOmega : Lam := .app lamM lamM

theorem lamM_closed_lamI : Closed lamM ∧ IsLamI lamM := by
  constructor <;> decide +kernel

theorem lamOmega_closed_lamI : Closed lamOmega ∧ IsLamI lamOmega := by
  constructor <;> decide +kernel

theorem lamM_normal : LNormal lamM := by
  intro u h
  cases h with
  | lam h1 =>
    cases h1 with
    | appL _ h2 => cases h2
    | appR _ h2 => cases h2

theorem lamI_normal : LNormal lamI := by
  intro u h
  cases h with
  | lam h1 => cases h1

theorem lamOmega_step_eq {u : Lam} (h : LStep lamOmega u) : u = lamOmega := by
  cases h with
  | beta => rfl
  | appL _ h1 => exact absurd h1 (lamM_normal _)
  | appR _ h1 => exact absurd h1 (lamM_normal _)

theorem lamOmega_steps_eq {u : Lam} (h : LSteps lamOmega u) : u = lamOmega := by
  have haux : ∀ {a b}, LSteps a b → a = lamOmega → b = lamOmega := by
    intro a b hab
    induction hab with
    | refl => intro ha; exact ha
    | step h1 _ ih =>
      intro ha
      subst ha
      exact ih (lamOmega_step_eq h1)
  exact haux h rfl

theorem lamOmega_step_self : LStep lamOmega lamOmega := .beta _ _

/-- `Ω` is not weakly normalizing. -/
theorem lamOmega_no_lnf : ¬ HasLnf lamOmega := by
  rintro ⟨u, hs, hnorm⟩
  have heq := lamOmega_steps_eq hs
  subst heq
  exact hnorm lamOmega lamOmega_step_self

/-- If `t →* Ω`, then `t` has no normal form (by Church–Rosser `lsteps_confluent`). -/
theorem no_lnf_of_steps_omega {t : Lam} (h : LSteps t lamOmega) : ¬ HasLnf t := by
  rintro ⟨u, hu, hnorm⟩
  obtain ⟨w, hw1, hw2⟩ := lsteps_confluent h hu
  have hw_eq : w = lamOmega := lamOmega_steps_eq hw1
  subst hw_eq
  have hu_eq : lamOmega = u := by
    cases hw2 with
    | refl => rfl
    | step s _ => exact absurd s (hnorm _)
  subst hu_eq
  exact hnorm lamOmega lamOmega_step_self

/-- `n`-fold application of `var 1` to `var 0` (body of positive Church numeral `c_n`). -/
def churchBody : Nat → Lam
  | 0 => .var 0
  | n + 1 => .app (.var 1) (churchBody n)

/-- Positive Church numeral `c_n = λ f x. f^n x` (`n ≥ 1` is `IsLamI`). -/
def churchLam (n : Nat) : Lam := .lam (.lam (churchBody n))

theorem churchBody_closedAt (n : Nat) : closedAt 2 (churchBody n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [churchBody, closedAt, Bool.and_eq_true]; exact ⟨by decide, ih⟩

theorem churchBody_isLamI (n : Nat) : isLamIB (churchBody n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [churchBody, isLamIB, Bool.and_eq_true]; exact ⟨trivial, ih⟩

theorem churchBody_hasFree0 (n : Nat) : hasFree 0 (churchBody n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [churchBody, hasFree, ih, Bool.or_true]

theorem churchBody_hasFree1_pos : ∀ n, 1 ≤ n → hasFree 1 (churchBody n) = true
  | 0, h => absurd h (by omega)
  | _ + 1, _ => by simp only [churchBody, hasFree]; rfl

theorem churchLam_closed_lamI {n : Nat} (hn : 1 ≤ n) :
    Closed (churchLam n) ∧ IsLamI (churchLam n) := by
  constructor
  · simp only [Closed, churchLam, closedAt]
    exact churchBody_closedAt n
  · simp only [IsLamI, churchLam, isLamIB, hasFree, Bool.and_eq_true]
    exact ⟨churchBody_hasFree1_pos n hn, churchBody_hasFree0 n, churchBody_isLamI n⟩

/-- Closed `IsLamI` `n`-fold application `iterLam n f x := f^n x`. -/
def iterLam : Nat → Lam → Lam → Lam
  | 0, _, x => x
  | n + 1, f, x => .app f (iterLam n f x)

/-- Substitution of closed `f, x` into `churchBody n` yields `iterLam n f x`. -/
theorem sub_churchBody (f x : Lam) (hf : Closed f) :
    ∀ n, sub (fun k => if k = 0 then x else if k = 1 then f else .var (k - 2)) (churchBody n) =
      iterLam n f x
  | 0 => rfl
  | n + 1 => by
    simp only [churchBody, sub, iterLam]
    congr 1
    exact sub_churchBody f x hf n

theorem sub_closed_eq {t : Lam} (hcl : Closed t) (σ : Nat → Lam) : sub σ t = t := by
  have h : ∀ (d : Nat) (u : Lam) (τ : Nat → Lam),
      closedAt d u = true → (∀ i < d, τ i = .var i) → sub τ u = u := by
    intro d u
    induction u generalizing d with
    | var m =>
      intro τ hc hτ
      simp only [closedAt, decide_eq_true_eq] at hc
      exact hτ m hc
    | app a b iha ihb =>
      intro τ hc hτ
      simp only [closedAt, Bool.and_eq_true] at hc
      simp only [sub, iha d τ hc.1 hτ, ihb d τ hc.2 hτ]
    | lam b ih =>
      intro τ hc hτ
      simp only [closedAt] at hc
      simp only [sub]
      congr 1
      apply ih (d + 1) (up τ) hc
      intro i hi
      cases i with
      | zero => rfl
      | succ j => simp only [up, hτ j (by omega), ren]
  exact h 0 t σ hcl (fun i hi => absurd hi (Nat.not_lt_zero i))

/-- Helper: `churchLam n ⬝ f ⬝ x →* iterLam n f x` for closed `f`. -/
theorem churchLam_app_steps (n : Nat) {f x : Lam} (hf : Closed f) :
    LSteps (.app (.app (churchLam n) f) x) (iterLam n f x) := by
  have h1 : LStep (.app (churchLam n) f)
      (sub (beta1 f) (.lam (churchBody n))) := .beta _ _
  have h2 : LStep (.app (sub (beta1 f) (.lam (churchBody n))) x)
      (sub (beta1 x) (sub (up (beta1 f)) (churchBody n))) := .beta _ _
  have hfuse : sub (beta1 x) (sub (up (beta1 f)) (churchBody n)) =
      sub (fun k => if k = 0 then x else if k = 1 then f else .var (k - 2)) (churchBody n) := by
    rw [sub_sub]
    congr 1
    funext k
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero =>
        change sub (beta1 x) (ren Nat.succ f) = f
        rw [sub_ren]
        exact sub_closed_eq hf _
      | succ j =>
        rfl
  refine .step (.appL x h1) (.step h2 ?_)
  rw [hfuse, sub_churchBody f x hf n]
  exact .refl _

/-- Zero-`K` peeling operator `stepI := λ y. y I` (closed, `IsLamI`). -/
def lamStepI : Lam := .lam (.app (.var 0) lamI)

theorem lamStepI_closed_lamI : Closed lamStepI ∧ IsLamI lamStepI := by
  constructor <;> decide +kernel

/-- Zero-`K` countdown tower `lamP 0 := M`, `lamP (k + 1) := λ y. y (lamP k)` (closed, `IsLamI`). -/
def lamP : Nat → Lam
  | 0 => lamM
  | k + 1 => .lam (.app (.var 0) (lamP k))

theorem lamP_closed_lamI : ∀ k, Closed (lamP k) ∧ IsLamI (lamP k)
  | 0 => lamM_closed_lamI
  | k + 1 => by
    obtain ⟨hcl, hi⟩ := lamP_closed_lamI k
    constructor
    · simp only [Closed, lamP, closedAt, Bool.and_eq_true]
      refine ⟨by decide, ?_⟩
      have hmono : ∀ d1 d2 t, d1 ≤ d2 → closedAt d1 t = true → closedAt d2 t = true := by
        intro d1 d2 t hle h
        induction t generalizing d1 d2 with
        | var m => simp only [closedAt, decide_eq_true_eq] at h ⊢; omega
        | app a b iha ihb =>
          simp only [closedAt, Bool.and_eq_true] at h ⊢
          exact ⟨iha d1 d2 hle h.1, ihb d1 d2 hle h.2⟩
        | lam b ih => exact ih (d1 + 1) (d2 + 1) (by omega) h
      exact hmono 0 1 (lamP k) (Nat.zero_le 1) hcl
    · simp only [IsLamI, lamP, isLamIB, hasFree, Bool.and_eq_true]
      exact ⟨rfl, trivial, hi⟩

theorem lamStepI_app_steps (t : Lam) : LSteps (.app lamStepI t) (.app t lamI) := by
  refine .step (.beta _ _) ?_
  simp only [sub, beta1, lamI]
  exact .refl _

theorem lamP_succ_app_steps (k : Nat) (a : Lam) :
    LSteps (.app (lamP (k + 1)) a) (.app a (lamP k)) := by
  refine .step (.beta _ _) ?_
  simp only [sub, beta1]
  rw [sub_closed_eq (lamP_closed_lamI k).1]
  exact .refl _

theorem lamStepI_lamP_succ (k : Nat) :
    LSteps (.app lamStepI (lamP (k + 1))) (lamP k) :=
  (lamStepI_app_steps (lamP (k + 1))).trans
    ((lamP_succ_app_steps k lamI).trans (.step (.beta _ _) (.refl _)))

theorem lamStepI_lamM : LSteps (.app lamStepI lamM) lamI :=
  (lamStepI_app_steps lamM).trans
    (.step (.beta _ _) (.step (.beta _ _) (.refl _)))

theorem lamStepI_lamI : LSteps (.app lamStepI lamI) lamI :=
  (lamStepI_app_steps lamI).trans (.step (.beta _ _) (.refl _))

theorem iterLam_stepI_lamP_le : ∀ n m, n ≤ m →
    LSteps (iterLam n lamStepI (lamP m)) (lamP (m - n))
  | 0, _, _ => .refl _
  | n + 1, m + 1, hle => by
    have hsub : m + 1 - (n + 1) = m - n := by omega
    rw [hsub]
    have h1 : LSteps (iterLam n lamStepI (lamP (m + 1))) (lamP ((m - n) + 1)) := by
      have h := iterLam_stepI_lamP_le n (m + 1) (by omega)
      have heq : m + 1 - n = (m - n) + 1 := by omega
      rw [heq] at h
      exact h
    exact (LSteps.app (.refl lamStepI) h1).trans (lamStepI_lamP_succ (m - n))
  | _ + 1, 0, hle => absurd hle (by omega)

theorem iterLam_stepI_lamI : ∀ k, LSteps (iterLam k lamStepI lamI) lamI
  | 0 => .refl _
  | k + 1 => (LSteps.app (.refl lamStepI) (iterLam_stepI_lamI k)).trans lamStepI_lamI

theorem iterLam_stepI_lamP_gt {m n : Nat} (hgt : m < n) :
    LSteps (iterLam n lamStepI (lamP m)) lamI := by
  have hsplit : ∀ k r (x : Lam), iterLam (k + r) lamStepI x =
      iterLam k lamStepI (iterLam r lamStepI x) := by
    intro k r x
    induction k with
    | zero => simp only [Nat.zero_add, iterLam]
    | succ k ih => simp only [Nat.succ_add, iterLam, ih]
  have hdecomp : n = (n - m - 1) + 1 + m := by omega
  rw [hdecomp, hsplit ((n - m - 1) + 1) m (lamP m)]
  have h1 : LSteps (iterLam m lamStepI (lamP m)) lamM := by
    have h := iterLam_stepI_lamP_le m m (Nat.le_refl m)
    simp only [Nat.sub_self, lamP] at h
    exact h
  have happ : ∀ k {a b}, LSteps a b → LSteps (iterLam k lamStepI a) (iterLam k lamStepI b) := by
    intro k a b hab
    induction k with
    | zero => exact hab
    | succ k ih => exact LSteps.app (.refl lamStepI) ih
  have h2 : LSteps (iterLam ((n - m - 1) + 1) lamStepI (iterLam m lamStepI (lamP m)))
      (iterLam ((n - m - 1) + 1) lamStepI lamM) := happ _ h1
  have h3 : LSteps (iterLam ((n - m - 1) + 1) lamStepI lamM)
      (iterLam (n - m - 1) lamStepI lamI) := by
    rw [hsplit (n - m - 1) 1 lamM]
    exact happ _ lamStepI_lamM
  exact h2.trans (h3.trans (iterLam_stepI_lamI (n - m - 1)))

theorem lamP_app_lamM_omega : ∀ r, LSteps (.app (lamP r) lamM) lamOmega
  | 0 => .refl _
  | r + 1 => by
    have hdiag : ∀ k, LSteps (.app (lamP k) (lamP k)) lamOmega := by
      intro k
      induction k with
      | zero => exact .refl _
      | succ k ih =>
        exact (lamP_succ_app_steps k (lamP (k + 1))).trans
          ((lamP_succ_app_steps k (lamP k)).trans ih)
    exact (lamP_succ_app_steps r lamM).trans
      (.step (.beta _ _) (by
        simp only [sub, beta1]
        exact hdiag r))

/-- Normalizing equational $\lambda I$-Böhm separator `E m := λ c. c stepI (P m)` (zero `K`!). -/
def bohmSepE (m : Nat) : Lam :=
  .lam (.app (.app (.var 0) lamStepI) (lamP m))

theorem bohmSepE_closed_lamI (m : Nat) : Closed (bohmSepE m) ∧ IsLamI (bohmSepE m) := by
  have hmono : ∀ d1 d2 t, d1 ≤ d2 → closedAt d1 t = true → closedAt d2 t = true := by
    intro d1 d2 t hle h
    induction t generalizing d1 d2 with
    | var k => simp only [closedAt, decide_eq_true_eq] at h ⊢; omega
    | app a b iha ihb =>
      simp only [closedAt, Bool.and_eq_true] at h ⊢
      exact ⟨iha d1 d2 hle h.1, ihb d1 d2 hle h.2⟩
    | lam b ih => exact ih (d1 + 1) (d2 + 1) (by omega) h
  constructor
  · simp only [Closed, bohmSepE, closedAt, Bool.and_eq_true]
    exact ⟨⟨by decide, hmono 0 1 lamStepI (Nat.zero_le 1) lamStepI_closed_lamI.1⟩,
      hmono 0 1 (lamP m) (Nat.zero_le 1) (lamP_closed_lamI m).1⟩
  · simp only [IsLamI, bohmSepE, isLamIB, hasFree, Bool.and_eq_true]
    exact ⟨rfl, ⟨trivial, lamStepI_closed_lamI.2⟩, (lamP_closed_lamI m).2⟩

theorem bohmSepE_eq (m : Nat) : LSteps (.app (bohmSepE m) (churchLam m)) lamM := by
  refine .step (.beta _ _) ?_
  simp only [sub, beta1]
  rw [sub_closed_eq lamStepI_closed_lamI.1, sub_closed_eq (lamP_closed_lamI m).1]
  have h1 := churchLam_app_steps m (x := lamP m) lamStepI_closed_lamI.1
  have h2 := iterLam_stepI_lamP_le m m (Nat.le_refl m)
  simp only [Nat.sub_self, lamP] at h2
  exact h1.trans h2

theorem bohmSepE_gt {m n : Nat} (hgt : m < n) : LSteps (.app (bohmSepE m) (churchLam n)) lamI := by
  refine .step (.beta _ _) ?_
  simp only [sub, beta1]
  rw [sub_closed_eq lamStepI_closed_lamI.1, sub_closed_eq (lamP_closed_lamI m).1]
  exact (churchLam_app_steps n (x := lamP m) lamStepI_closed_lamI.1).trans
    (iterLam_stepI_lamP_gt hgt)

/-- **Normalizing `K`-free $\lambda I$-Böhm separation of all positive Church numerals**:
for every `1 ≤ m < n`, there exists a closed `IsLamI` separator `E` (zero `K`!) reducing
`E ⬝ c_m →* lamM` and `E ⬝ c_n →* lamI`. -/
theorem lamI_bohm_sep_church {m n : Nat} (_hm : 1 ≤ m) (hgt : m < n) :
    ∃ E, Closed E ∧ IsLamI E ∧
      LSteps (.app E (churchLam m)) lamM ∧ LSteps (.app E (churchLam n)) lamI :=
  ⟨bohmSepE m, (bohmSepE_closed_lamI m).1, (bohmSepE_closed_lamI m).2,
    bohmSepE_eq m, bohmSepE_gt hgt⟩

/-- Observational WN/HNF threshold separator `D m := λ c. c stepI (P m) M` (zero `K`!). -/
def bohmSepD (m : Nat) : Lam :=
  .lam (.app (.app (.app (.var 0) lamStepI) (lamP m)) lamM)

theorem bohmSepD_closed_lamI (m : Nat) : Closed (bohmSepD m) ∧ IsLamI (bohmSepD m) := by
  have hmono : ∀ d1 d2 t, d1 ≤ d2 → closedAt d1 t = true → closedAt d2 t = true := by
    intro d1 d2 t hle h
    induction t generalizing d1 d2 with
    | var k => simp only [closedAt, decide_eq_true_eq] at h ⊢; omega
    | app a b iha ihb =>
      simp only [closedAt, Bool.and_eq_true] at h ⊢
      exact ⟨iha d1 d2 hle h.1, ihb d1 d2 hle h.2⟩
    | lam b ih => exact ih (d1 + 1) (d2 + 1) (by omega) h
  constructor
  · simp only [Closed, bohmSepD, closedAt, Bool.and_eq_true]
    exact ⟨⟨⟨by decide, hmono 0 1 lamStepI (Nat.zero_le 1) lamStepI_closed_lamI.1⟩,
      hmono 0 1 (lamP m) (Nat.zero_le 1) (lamP_closed_lamI m).1⟩,
      hmono 0 1 lamM (Nat.zero_le 1) lamM_closed_lamI.1⟩
  · simp only [IsLamI, bohmSepD, isLamIB, hasFree, Bool.and_eq_true]
    exact ⟨rfl, ⟨⟨trivial, lamStepI_closed_lamI.2⟩, (lamP_closed_lamI m).2⟩, lamM_closed_lamI.2⟩

theorem bohmSepD_gt_steps {m n : Nat} (hgt : m < n) :
    LSteps (.app (bohmSepD m) (churchLam n)) lamM := by
  refine .step (.beta _ _) ?_
  simp only [sub, beta1]
  rw [sub_closed_eq lamStepI_closed_lamI.1, sub_closed_eq (lamP_closed_lamI m).1,
    sub_closed_eq lamM_closed_lamI.1]
  have h1 := churchLam_app_steps n (x := lamP m) lamStepI_closed_lamI.1
  have h2 := iterLam_stepI_lamP_gt hgt
  exact (LSteps.app (h1.trans h2) (.refl lamM)).trans (.step (.beta _ _) (.refl _))

theorem bohmSepD_le_steps {m n : Nat} (hle : n ≤ m) :
    LSteps (.app (bohmSepD m) (churchLam n)) lamOmega := by
  refine .step (.beta _ _) ?_
  simp only [sub, beta1]
  rw [sub_closed_eq lamStepI_closed_lamI.1, sub_closed_eq (lamP_closed_lamI m).1,
    sub_closed_eq lamM_closed_lamI.1]
  have h1 := churchLam_app_steps n (x := lamP m) lamStepI_closed_lamI.1
  have h2 := iterLam_stepI_lamP_le n m hle
  exact (LSteps.app (h1.trans h2) (.refl lamM)).trans (lamP_app_lamM_omega (m - n))

/-- **Exact observational WN threshold for `bohmSepD`**: `HasLnf (D m ⬝ c_n) ↔ m < n`. -/
theorem bohmSepD_iff_gt (m n : Nat) :
    HasLnf (.app (bohmSepD m) (churchLam n)) ↔ m < n := by
  constructor
  · intro hlnf
    rcases Nat.lt_or_ge m n with h | h
    · exact h
    · exfalso
      exact no_lnf_of_steps_omega (bohmSepD_le_steps h) hlnf
  · intro hgt
    exact ⟨lamM, bohmSepD_gt_steps hgt, lamM_normal⟩

/-- An `N`-state applicative homomorphism deciding weak normalization (`HasLnf`) on closed
`IsLamI` terms. -/
structure LamWnAlg (N : Nat) where
  mul : Fin N → Fin N → Fin N
  val : Lam → Fin N
  val_app : ∀ a b, val (.app a b) = mul (val a) (val b)
  acc : Fin N → Bool
  decides : ∀ t, Closed t → IsLamI t → (HasLnf t ↔ acc (val t) = true)

/-- **Infinite Myhill–Nerode WN index in $\lambda I$**: no finite applicative algebra can decide
weak normalization on closed $\lambda I$ terms. -/
theorem no_finite_wn_algebra_lamI (N : Nat) (A : LamWnAlg N) : False := by
  apply pigeonhole_fin (fun i => A.val (churchLam (i + 1)))
  intro i j hij _ heq
  have hd_cl := (bohmSepD_closed_lamI (i + 1)).1
  have hd_li := (bohmSepD_closed_lamI (i + 1)).2
  have hi_cl := (churchLam_closed_lamI (n := i + 1) (by omega)).1
  have hi_li := (churchLam_closed_lamI (n := i + 1) (by omega)).2
  have hj_cl := (churchLam_closed_lamI (n := j + 1) (by omega)).1
  have hj_li := (churchLam_closed_lamI (n := j + 1) (by omega)).2
  have hval : A.val (.app (bohmSepD (i + 1)) (churchLam (i + 1))) =
      A.val (.app (bohmSepD (i + 1)) (churchLam (j + 1))) := by
    simp only [A.val_app, heq]
  have hiff : HasLnf (.app (bohmSepD (i + 1)) (churchLam (i + 1))) ↔
      HasLnf (.app (bohmSepD (i + 1)) (churchLam (j + 1))) := by
    rw [A.decides _ (by simp only [Closed, closedAt, Bool.and_eq_true]; exact ⟨hd_cl, hi_cl⟩)
        (by simp only [IsLamI, isLamIB, Bool.and_eq_true]; exact ⟨hd_li, hi_li⟩),
      A.decides _ (by simp only [Closed, closedAt, Bool.and_eq_true]; exact ⟨hd_cl, hj_cl⟩)
        (by simp only [IsLamI, isLamIB, Bool.and_eq_true]; exact ⟨hd_li, hj_li⟩),
      hval]
  have hj_wn : HasLnf (.app (bohmSepD (i + 1)) (churchLam (j + 1))) :=
    (bohmSepD_iff_gt (i + 1) (j + 1)).mpr (by omega)
  have hi_wn := hiff.mpr hj_wn
  have hlt := (bohmSepD_iff_gt (i + 1) (i + 1)).mp hi_wn
  omega

end Part2LamIBohm

/-! ## Part 3: Infinite Myhill–Nerode HNF Index Already in `{S, B, I}` (Zero `C`, Zero `K`!) -/

section Part3SBIInfIndex

/-- Left-associated application of a list of arguments to a head `BTerm`. -/
def bapps (f : BTerm) : List BTerm → BTerm
  | [] => f
  | a :: l => bapps (f ⋄ a) l

theorem bapps_inBasis {bs : Basis} {f : BTerm} {l : List BTerm}
    (hf : InBasis bs f) (hl : ∀ a ∈ l, InBasis bs a) : InBasis bs (bapps f l) := by
  induction l generalizing f with
  | nil => exact hf
  | cons a l ih =>
    exact ih ⟨hf, hl a (List.mem_cons_self ..)⟩
      (fun x hx => hl x (List.mem_cons_of_mem a hx))

/-- Deterministic leftmost weak head reduction `BHStep bs` on `BTerm`. -/
inductive BHStep (bs : Basis) : BTerm → BTerm → Prop
  | S (x y z : BTerm) : bs .S = true → BHStep bs (cS ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ (y ⋄ z))
  | B (x y z : BTerm) : bs .B = true → BHStep bs (cB ⋄ x ⋄ y ⋄ z) (x ⋄ (y ⋄ z))
  | C (x y z : BTerm) : bs .C = true → BHStep bs (cC ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ y)
  | W (x y : BTerm) : bs .W = true → BHStep bs (cW ⋄ x ⋄ y) ((x ⋄ y) ⋄ y)
  | T (x y : BTerm) : bs .T = true → BHStep bs (cT ⋄ x ⋄ y) (y ⋄ x)
  | I (x : BTerm) : bs .I = true → BHStep bs (cI ⋄ x) x
  | J (a b c d : BTerm) : bs .J = true →
      BHStep bs (cJ ⋄ a ⋄ b ⋄ c ⋄ d) ((a ⋄ b) ⋄ ((a ⋄ d) ⋄ c))
  | left {f f' : BTerm} (a : BTerm) : BHStep bs f f' → BHStep bs (f ⋄ a) (f' ⋄ a)

/-- Reflexive-transitive closure of leftmost weak head reduction. -/
inductive BHSteps (bs : Basis) : BTerm → BTerm → Prop
  | refl (t : BTerm) : BHSteps bs t t
  | step {t u v : BTerm} : BHStep bs t u → BHSteps bs u v → BHSteps bs t v

theorem BHSteps.trans {bs : Basis} {a b c : BTerm}
    (h1 : BHSteps bs a b) (h2 : BHSteps bs b c) : BHSteps bs a c := by
  induction h1 with
  | refl _ => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem bhstep_bapps {bs : Basis} {f f' : BTerm} (l : List BTerm) (h : BHStep bs f f') :
    BHStep bs (bapps f l) (bapps f' l) := by
  induction l generalizing f f' with
  | nil => exact h
  | cons a l ih => exact ih (.left a h)

theorem bhsteps_bapps {bs : Basis} {f f' : BTerm} (l : List BTerm) (h : BHSteps bs f f') :
    BHSteps bs (bapps f l) (bapps f' l) := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (bhstep_bapps l s) ih

/-- `BHStep bs` is deterministic. -/
theorem bhstep_det {bs : Basis} {t u v : BTerm} (h1 : BHStep bs t u) (h2 : BHStep bs t v) :
    u = v := by
  induction h1 generalizing v with
  | S _ _ _ _ =>
    cases h2 with
    | S _ _ _ _ => rfl
    | left _ hl => cases hl with | left _ hl2 => cases hl2 with | left _ hl3 => cases hl3
  | B _ _ _ _ =>
    cases h2 with
    | B _ _ _ _ => rfl
    | left _ hl => cases hl with | left _ hl2 => cases hl2 with | left _ hl3 => cases hl3
  | C _ _ _ _ =>
    cases h2 with
    | C _ _ _ _ => rfl
    | left _ hl => cases hl with | left _ hl2 => cases hl2 with | left _ hl3 => cases hl3
  | W _ _ _ =>
    cases h2 with
    | W _ _ _ => rfl
    | left _ hl => cases hl with | left _ hl2 => cases hl2
  | T _ _ _ =>
    cases h2 with
    | T _ _ _ => rfl
    | left _ hl => cases hl with | left _ hl2 => cases hl2
  | I _ _ =>
    cases h2 with
    | I _ _ => rfl
    | left _ hl => cases hl
  | J _ _ _ _ _ =>
    cases h2 with
    | J _ _ _ _ _ => rfl
    | left _ hl =>
      cases hl with | left _ hl2 => cases hl2 with | left _ hl3 => cases hl3 with | left _ hl4 => cases hl4
  | left a s ih =>
    cases h2 with
    | S _ _ _ _ => cases s with | left _ s2 => cases s2 with | left _ s3 => cases s3
    | B _ _ _ _ => cases s with | left _ s2 => cases s2 with | left _ s3 => cases s3
    | C _ _ _ _ => cases s with | left _ s2 => cases s2 with | left _ s3 => cases s3
    | W _ _ _ => cases s with | left _ s2 => cases s2
    | T _ _ _ => cases s with | left _ s2 => cases s2
    | I _ _ => cases s
    | J _ _ _ _ _ =>
      cases s with | left _ s2 => cases s2 with | left _ s3 => cases s3 with | left _ s4 => cases s4
    | left _ s' => rw [ih s']

/-- Weak head normal form and weak head normalizability for `BTerm` under basis `bs`. -/
def BWhnf (bs : Basis) (t : BTerm) : Prop := ∀ u, ¬ BHStep bs t u
def HasBWhnf (bs : Basis) (t : BTerm) : Prop := ∃ w, BHSteps bs t w ∧ BWhnf bs w

theorem hasBWhnf_of_bhsteps {bs : Basis} {t u : BTerm} (h : BHSteps bs t u) :
    HasBWhnf bs t ↔ HasBWhnf bs u := by
  induction h with
  | refl _ => exact Iff.rfl
  | @step a b c s _ ih =>
    constructor
    · rintro ⟨w, hw, hwh⟩
      cases hw with
      | refl _ => exact absurd s (hwh _)
      | step s' hw' =>
        rw [bhstep_det s s'] at ih
        exact ih.mp ⟨w, hw', hwh⟩
    · intro hu
      obtain ⟨w, hw, hwh⟩ := ih.mpr hu
      exact ⟨w, .step s hw, hwh⟩

theorem bwhnf_B2 (bs : Basis) (x y : BTerm) : BWhnf bs (cB ⋄ x ⋄ y) := by
  intro u h
  cases h with
  | left _ hl =>
    cases hl with
    | left _ hl2 => cases hl2

/-- `M := S I I` and `Ω := M M` in `BTerm`. -/
def mB : BTerm := cS ⋄ cI ⋄ cI
def omegaB : BTerm := mB ⋄ mB

theorem omegaB_inBasis {bs : Basis} (hS : bs .S = true) (hI : bs .I = true) :
    InBasis bs omegaB :=
  ⟨⟨⟨hS, hI⟩, hI⟩, ⟨⟨hS, hI⟩, hI⟩⟩

/-- `k`-fold `I`-wrapper `iterI k x := I (I (... x))`. -/
def iterI : Nat → BTerm → BTerm
  | 0, x => x
  | k + 1, x => cI ⋄ iterI k x

/-- Every `omegaB` applied to any list of arguments loops forever under `BHStep`, hence has no `BWhnf`. -/
theorem omegaB_bapps_no_whnf {bs : Basis} (hS : bs .S = true) (hI : bs .I = true)
    (l : List BTerm) : ¬ HasBWhnf bs (bapps omegaB l) := by
  rintro ⟨w, hw, hwh⟩
  have haux : ∀ {t w}, BHSteps bs t w → BWhnf bs w →
      (∃ k r, t = bapps (iterI k mB ⋄ iterI r mB) l) → False := by
    intro t w hsteps hwn hstate
    induction hsteps with
    | refl t =>
      obtain ⟨k, r, rfl⟩ := hstate
      cases k with
      | zero => exact hwn _ (bhstep_bapps l (.S cI cI (iterI r mB) hS))
      | succ k => exact hwn _ (bhstep_bapps l (.left (iterI r mB) (.I (iterI k mB) hI)))
    | @step a b c s _ ih =>
      obtain ⟨k, r, rfl⟩ := hstate
      cases k with
      | zero =>
        have h1 := bhstep_bapps l (.S cI cI (iterI r mB) hS)
        exact ih hwn ⟨r + 1, r + 1, bhstep_det s h1⟩
      | succ k =>
        have h1 := bhstep_bapps l (.left (iterI r mB) (.I (iterI k mB) hI))
        exact ih hwn ⟨k, r, bhstep_det s h1⟩
  exact haux hw hwh ⟨0, 0, rfl⟩

/-- `churchSBI n` is in any basis containing `{S, B, I}`. -/
theorem churchSBI_inBasis_gen {bs : Basis} (hS : bs .S = true) (hB : bs .B = true) (hI : bs .I = true) :
    ∀ n, InBasis bs (churchSBI n)
  | 0 => hI
  | n + 1 => ⟨⟨hS, hB⟩, churchSBI_inBasis_gen hS hB hI n⟩

/-- **Exact HNF threshold for `churchSBI n` in ANY basis containing `{S, B, I}`**:
`churchSBI n ⋄ cB ⋄ omegaB` applied to `a :: rest` has a weak head normal form iff `rest.length ≤ n`. -/
theorem church_numerals_inf_hnf_sep {bs : Basis}
    (hS : bs .S = true) (hB : bs .B = true) (hI : bs .I = true) :
    ∀ (n : Nat) (a : BTerm) (rest : List BTerm),
      HasBWhnf bs (bapps (churchSBI n ⋄ cB ⋄ omegaB) (a :: rest)) ↔ rest.length ≤ n
  | 0, a, [] => by
    have hs : BHSteps bs (bapps (churchSBI 0 ⋄ cB ⋄ omegaB) [a]) (cB ⋄ omegaB ⋄ a) :=
      .step (.left a (.left omegaB (.I cB hI))) (.refl _)
    rw [hasBWhnf_of_bhsteps hs]
    exact ⟨fun _ => Nat.le_refl 0, fun _ => ⟨cB ⋄ omegaB ⋄ a, .refl _, bwhnf_B2 bs omegaB a⟩⟩
  | 0, a, a2 :: rest => by
    have hs : BHSteps bs (bapps (churchSBI 0 ⋄ cB ⋄ omegaB) (a :: a2 :: rest))
        (bapps omegaB ((a ⋄ a2) :: rest)) := by
      have h1 : BHStep bs (cI ⋄ cB ⋄ omegaB ⋄ a ⋄ a2) (cB ⋄ omegaB ⋄ a ⋄ a2) :=
        .left a2 (.left a (.left omegaB (.I cB hI)))
      have h2 : BHStep bs (cB ⋄ omegaB ⋄ a ⋄ a2) (omegaB ⋄ (a ⋄ a2)) :=
        .B omegaB a a2 hB
      exact .step (bhstep_bapps rest h1) (.step (bhstep_bapps rest h2) (.refl _))
    rw [hasBWhnf_of_bhsteps hs]
    constructor
    · intro h; exact absurd h (omegaB_bapps_no_whnf hS hI ((a ⋄ a2) :: rest))
    · intro h; exact absurd h (Nat.not_succ_le_zero _)
  | n + 1, a, [] => by
    have hs : BHSteps bs (bapps (churchSBI (n + 1) ⋄ cB ⋄ omegaB) [a])
        (cB ⋄ (churchSBI n ⋄ cB ⋄ omegaB) ⋄ a) := by
      have h1 : BHStep bs (cS ⋄ cB ⋄ churchSBI n ⋄ cB ⋄ omegaB ⋄ a)
          ((cB ⋄ cB) ⋄ (churchSBI n ⋄ cB) ⋄ omegaB ⋄ a) :=
        .left a (.left omegaB (.S cB (churchSBI n) cB hS))
      have h2 : BHStep bs ((cB ⋄ cB) ⋄ (churchSBI n ⋄ cB) ⋄ omegaB ⋄ a)
          (cB ⋄ (churchSBI n ⋄ cB ⋄ omegaB) ⋄ a) :=
        .left a (.B cB (churchSBI n ⋄ cB) omegaB hB)
      exact .step h1 (.step h2 (.refl _))
    rw [hasBWhnf_of_bhsteps hs]
    exact ⟨fun _ => Nat.zero_le _, fun _ => ⟨_, .refl _, bwhnf_B2 bs _ a⟩⟩
  | n + 1, a, a2 :: rest => by
    have hs : BHSteps bs (bapps (churchSBI (n + 1) ⋄ cB ⋄ omegaB) (a :: a2 :: rest))
        (bapps (churchSBI n ⋄ cB ⋄ omegaB) ((a ⋄ a2) :: rest)) := by
      have h1 : BHStep bs (cS ⋄ cB ⋄ churchSBI n ⋄ cB ⋄ omegaB ⋄ a ⋄ a2)
          ((cB ⋄ cB) ⋄ (churchSBI n ⋄ cB) ⋄ omegaB ⋄ a ⋄ a2) :=
        .left a2 (.left a (.left omegaB (.S cB (churchSBI n) cB hS)))
      have h2 : BHStep bs ((cB ⋄ cB) ⋄ (churchSBI n ⋄ cB) ⋄ omegaB ⋄ a ⋄ a2)
          (cB ⋄ (churchSBI n ⋄ cB ⋄ omegaB) ⋄ a ⋄ a2) :=
        .left a2 (.left a (.B cB (churchSBI n ⋄ cB) omegaB hB))
      have h3 : BHStep bs (cB ⋄ (churchSBI n ⋄ cB ⋄ omegaB) ⋄ a ⋄ a2)
          ((churchSBI n ⋄ cB ⋄ omegaB) ⋄ (a ⋄ a2)) :=
        .B (churchSBI n ⋄ cB ⋄ omegaB) a a2 hB
      exact .step (bhstep_bapps rest h1) (.step (bhstep_bapps rest h2)
        (.step (bhstep_bapps rest h3) (.refl _)))
    rw [hasBWhnf_of_bhsteps hs, church_numerals_inf_hnf_sep hS hB hI n (a ⋄ a2) rest]
    simp only [List.length_cons]
    exact ⟨Nat.succ_le_succ, Nat.le_of_succ_le_succ⟩

/-- An `N`-state applicative homomorphism deciding `HasBWhnf bs` on closed `InBasis bs` terms. -/
structure BHnfAlg (bs : Basis) (N : Nat) where
  mul : Fin N → Fin N → Fin N
  val : BTerm → Fin N
  val_app : ∀ a b, val (a ⋄ b) = mul (val a) (val b)
  acc : Fin N → Bool
  decides : ∀ t, InBasis bs t → (HasBWhnf bs t ↔ acc (val t) = true)

theorem BHnfAlg.val_bapps_congr {bs : Basis} {N : Nat} (A : BHnfAlg bs N)
    {u v : BTerm} (h : A.val u = A.val v) (l : List BTerm) :
    A.val (bapps u l) = A.val (bapps v l) := by
  induction l generalizing u v with
  | nil => exact h
  | cons a l ih =>
    apply ih
    simp only [A.val_app, h]

/-- **Infinite Myhill–Nerode HNF index for ANY basis containing `{S, B, I}`**:
no finite applicative homomorphism can decide `HasBWhnf bs` on closed `InBasis bs` terms. -/
theorem no_finite_hnf_algebra_of_SBI {bs : Basis}
    (hS : bs .S = true) (hB : bs .B = true) (hI : bs .I = true)
    (N : Nat) (A : BHnfAlg bs N) : False := by
  apply pigeonhole_fin (fun i => A.val (churchSBI i))
  intro i j hij _ heq
  have hval_bo : A.val (churchSBI i ⋄ cB ⋄ omegaB) = A.val (churchSBI j ⋄ cB ⋄ omegaB) := by
    simp only [A.val_app, heq]
  let args : List BTerm := cI :: List.replicate j cI
  have hval : A.val (bapps (churchSBI i ⋄ cB ⋄ omegaB) args) =
      A.val (bapps (churchSBI j ⋄ cB ⋄ omegaB) args) :=
    A.val_bapps_congr hval_bo args
  have hargs_in : ∀ x ∈ args, InBasis bs x := by
    intro x hx
    simp only [args, List.mem_cons, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩
    · exact hI
    · exact hI
  have hi_in : InBasis bs (bapps (churchSBI i ⋄ cB ⋄ omegaB) args) :=
    bapps_inBasis ⟨⟨churchSBI_inBasis_gen hS hB hI i, hB⟩, omegaB_inBasis hS hI⟩ hargs_in
  have hj_in : InBasis bs (bapps (churchSBI j ⋄ cB ⋄ omegaB) args) :=
    bapps_inBasis ⟨⟨churchSBI_inBasis_gen hS hB hI j, hB⟩, omegaB_inBasis hS hI⟩ hargs_in
  have hiff : HasBWhnf bs (bapps (churchSBI i ⋄ cB ⋄ omegaB) args) ↔
      HasBWhnf bs (bapps (churchSBI j ⋄ cB ⋄ omegaB) args) := by
    rw [A.decides _ hi_in, A.decides _ hj_in, hval]
  have hj_whnf : HasBWhnf bs (bapps (churchSBI j ⋄ cB ⋄ omegaB) args) := by
    rw [church_numerals_inf_hnf_sep hS hB hI j cI (List.replicate j cI)]
    simp only [List.length_replicate]
    exact Nat.le_refl j
  have hi_whnf := hiff.mpr hj_whnf
  rw [church_numerals_inf_hnf_sep hS hB hI i cI (List.replicate j cI)] at hi_whnf
  simp only [List.length_replicate] at hi_whnf
  omega

/-- **`{S, B, I}` already has infinite Myhill–Nerode HNF index** (zero `C`, zero `K`, zero `W`!). -/
theorem no_finite_hnf_algebra_SBI (N : Nat) (A : BHnfAlg basisSBI N) : False :=
  no_finite_hnf_algebra_of_SBI rfl rfl rfl N A

/-- **`{S, B, C, I}` has infinite Myhill–Nerode HNF index**. -/
theorem no_finite_hnf_algebra_SBCI (N : Nat) (A : BHnfAlg basisSBCI N) : False :=
  no_finite_hnf_algebra_of_SBI rfl rfl rfl N A

end Part3SBIInfIndex

/-! ## Summary Bundle -/

/-- Master summary bundling:
1. `{S, I}` cannot define the Lark combinator `L x y = x (y y)` (`no_L_in_SI`);
2. `K`-free normalizing $\lambda I$-Böhm separation of all positive Church numerals
   (`lamI_bohm_sep_church`) and exact observational WN threshold (`bohmSepD_iff_gt`);
3. Infinite Myhill–Nerode WN index in $\lambda I$ (`no_finite_wn_algebra_lamI`);
4. Infinite Myhill–Nerode HNF index already in `{S, B, I}` without `C`
   (`no_finite_hnf_algebra_SBI`) and in `{S, B, C, I}` (`no_finite_hnf_algebra_SBCI`). -/
theorem lamIFpBohm_summary :
    (∀ F, InBasis basisSI F → ¬ BConv basisSI (F ⋄ vx ⋄ vy) (vx ⋄ (vy ⋄ vy))) ∧
    (∀ m n, 1 ≤ m → m < n →
      ∃ E, Closed E ∧ IsLamI E ∧
        LSteps (.app E (churchLam m)) lamM ∧ LSteps (.app E (churchLam n)) lamI) ∧
    (∀ m n, HasLnf (.app (bohmSepD m) (churchLam n)) ↔ m < n) ∧
    (∀ N, LamWnAlg N → False) ∧
    (∀ N, BHnfAlg basisSBI N → False) ∧
    (∀ N, BHnfAlg basisSBCI N → False) :=
  ⟨no_L_in_SI,
   fun _ _ hm hgt => lamI_bohm_sep_church hm hgt,
   bohmSepD_iff_gt,
   no_finite_wn_algebra_lamI,
   no_finite_hnf_algebra_SBI,
   no_finite_hnf_algebra_SBCI⟩

end LamIFpBohm
