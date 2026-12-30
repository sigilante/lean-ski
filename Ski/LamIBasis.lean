import Ski.Lambda

/-!
# $\lambda I$ Combinator Bases: Rosser's `{J, I}`, Compact 22-Node Single-Combinator Basis `X22`, & Impossibility of Proper Single Bases

Working directly on `Ski/Lambda.lean`'s de Bruijn untyped $\lambda$-calculus (`Lam`, `LStep`,
`LSteps`, `lsteps_confluent`, `lnf_sound`), this module formalizes:

1. **The $\lambda I$ fragment (`IsLamI`)**:
   - `hasFree`, `isLamIB`, `IsLamI`, `closedAt`, `Closed`, and `LConv` (β-convertibility via
     `lsteps_confluent`).
   - Full closure of `IsLamI` and free-variable non-erasure under `LStep` / `LSteps`
     (`isLamI_step`, `isLamI_steps`).

2. **Rosser's `{J, I}` ↔ `{B, C, W, I}` ↔ `{S, B, C, I}` & $\lambda I$ Bracket Abstraction**:
   - Closed `IsLamI` combinators `lamI, lamB, lamC, lamW, lamS, lamT, lamJ`
     (where `lamJ = λ a b c d. a b (a d c)`).
   - Kernel-checked β-reductions (`lnf_sound`):
     - `{J, I}` generates `T, C, B, W, S`;
     - `{B, C, W, I}` generates `S, J, I`;
     - `{S, B, C, I}` generates `J, I`.
   - Pure β-reduction $\lambda I$ bracket abstraction (zero η needed!): every closed `IsLamI`
     term `t` has `∃ e, Gen BCWI e ∧ LSteps e t` and `∃ e, Gen JI e ∧ LConv e t`.

3. **Compact Single-Combinator $\lambda I$ Basis `X22` (Size 22, Zero `K`!)**:
   - `lamX22 = λ f. f J I I` (size 22 in de Bruijn AST, `Closed`, `IsLamI`):
     - `T = X (X X)` (3 copies),
     - `I = X (X ((X X) (X X)))` (6 copies),
     - `J = X (X ((X (X (X X))) X))` (7 copies).
   - Also `lamX25 = λ f. f J T I` (size 25; 5 copies for `I`, 5 copies for `J`).
   - `single_combinator_lamI_complete`: every closed `IsLamI` term is β-convertible to an
     application tree of `lamX22` alone!

4. **Sharp Impossibility Theorems (`NoBareVarLam`)**:
   - `NoBareVarLam` (no `lam` has a bare `var k` body) is invariant under `ren`, `sub`, `LStep`,
     and `LSteps`, holds for `S, B, C, W, T, J` (and every proper combinator with an `app` body),
     and fails for `I = lam (var 0)`.
   - `no_I_from_SBCWTJ`: `{S, B, C, W, T, J}` without `I` (and in particular Rosser's `{J}` alone)
     cannot generate `I`.
   - `no_proper_single_lamI_basis`: **no proper closed `IsLamI` combinator `P = lams n M` of ANY
     arity `n ≥ 1` can generate $\lambda I$ alone** — every single-combinator $\lambda I$ basis MUST
     be improper (like `lamX22`).
-/

namespace LamIBasis
open Lam

/-! ## Section 1: `IsLamI`, `Closed`, `LConv`, & Non-Erasing Closure Under `LStep` -/

/-- Whether de Bruijn index `k` occurs free in `t`. -/
def hasFree (k : Nat) : Lam → Bool
  | .var n => n == k
  | .app f a => hasFree k f || hasFree k a
  | .lam b => hasFree (k + 1) b

/-- Computable $\lambda I$ predicate: every `lam b` uses its bound variable `0` freely in `b`. -/
def isLamIB : Lam → Bool
  | .var _ => true
  | .app f a => isLamIB f && isLamIB a
  | .lam b => hasFree 0 b && isLamIB b

/-- The $\lambda I$ predicate on de Bruijn $\lambda$-terms. -/
abbrev IsLamI (t : Lam) : Prop := isLamIB t = true

/-- All free variables of `t` have index `< d`. -/
def closedAt (d : Nat) : Lam → Bool
  | .var n => n < d
  | .app f a => closedAt d f && closedAt d a
  | .lam b => closedAt (d + 1) b

/-- Closed $\lambda$-terms (no free variables). -/
abbrev Closed (t : Lam) : Prop := closedAt 0 t = true

/-- β-convertibility on `Lam` (joinability under `LSteps`). -/
def LConv (t u : Lam) : Prop := ∃ w, LSteps t w ∧ LSteps u w

theorem LConv.refl (t : Lam) : LConv t t := ⟨t, .refl t, .refl t⟩

theorem LConv.symm {t u : Lam} (h : LConv t u) : LConv u t :=
  let ⟨w, h1, h2⟩ := h; ⟨w, h2, h1⟩

theorem LConv.trans {t u v : Lam} (h1 : LConv t u) (h2 : LConv u v) : LConv t v := by
  obtain ⟨w1, htw1, huw1⟩ := h1
  obtain ⟨w2, huw2, hvw2⟩ := h2
  obtain ⟨z, hw1z, hw2z⟩ := lsteps_confluent huw1 huw2
  exact ⟨z, htw1.trans hw1z, hvw2.trans hw2z⟩

theorem LConv.of_steps {t u : Lam} (h : LSteps t u) : LConv t u := ⟨u, h, .refl u⟩

theorem LConv.app {f f' a a' : Lam} (hf : LConv f f') (ha : LConv a a') :
    LConv (.app f a) (.app f' a') := by
  obtain ⟨wf, h1, h2⟩ := hf
  obtain ⟨wa, h3, h4⟩ := ha
  exact ⟨.app wf wa, LSteps.app h1 h3, LSteps.app h2 h4⟩

theorem LConv.lam {b b' : Lam} (h : LConv b b') : LConv (.lam b) (.lam b') := by
  obtain ⟨w, h1, h2⟩ := h
  exact ⟨.lam w, LSteps.lam h1, LSteps.lam h2⟩

theorem LConv.normal_eq {t u : Lam} (ht : LNormal t) (hu : LNormal u) (hc : LConv t u) : t = u := by
  obtain ⟨w, h1, h2⟩ := hc
  have e1 := ht.steps_eq h1
  have e2 := hu.steps_eq h2
  exact e1.symm.trans e2

theorem hasFree_ren : ∀ (t : Lam) (ξ : Nat → Nat) (k : Nat),
    hasFree k (ren ξ t) = true ↔ ∃ j, hasFree j t = true ∧ ξ j = k := by
  intro t
  induction t with
  | var n =>
    intro ξ k
    simp only [ren, hasFree, beq_iff_eq]
    constructor
    · intro h; exact ⟨n, rfl, h⟩
    · rintro ⟨j, rfl, h⟩; exact h
  | app f a ihf iha =>
    intro ξ k
    simp only [ren, hasFree, Bool.or_eq_true, ihf, iha]
    constructor
    · rintro (⟨j, h, e⟩ | ⟨j, h, e⟩)
      · exact ⟨j, .inl h, e⟩
      · exact ⟨j, .inr h, e⟩
    · rintro ⟨j, h | h, e⟩
      · exact .inl ⟨j, h, e⟩
      · exact .inr ⟨j, h, e⟩
  | lam b ih =>
    intro ξ k
    simp only [ren, hasFree, ih]
    constructor
    · rintro ⟨j, hj, ej⟩
      cases j with
      | zero => exact absurd ej (Nat.zero_ne_add_one k)
      | succ j' =>
        exact ⟨j', hj, Nat.succ.inj ej⟩
    · rintro ⟨j, hj, ej⟩
      exact ⟨j + 1, hj, congrArg Nat.succ ej⟩

theorem isLamI_ren : ∀ {t : Lam} (ξ : Nat → Nat), IsLamI t → IsLamI (ren ξ t) := by
  intro t
  induction t with
  | var _ => intro _ _; rfl
  | app f a ihf iha =>
    intro ξ h
    simp only [IsLamI, isLamIB, Bool.and_eq_true, ren] at h ⊢
    exact ⟨ihf ξ h.1, iha ξ h.2⟩
  | lam b ih =>
    intro ξ h
    simp only [IsLamI, isLamIB, Bool.and_eq_true, ren] at h ⊢
    refine ⟨?_, ih (upr ξ) h.2⟩
    exact (hasFree_ren b (upr ξ) 0).mpr ⟨0, h.1, rfl⟩

theorem hasFree_sub : ∀ (t : Lam) (σ : Nat → Lam) (k : Nat),
    hasFree k (sub σ t) = true ↔ ∃ j, hasFree j t = true ∧ hasFree k (σ j) = true := by
  intro t
  induction t with
  | var n =>
    intro σ k
    simp only [sub, hasFree, beq_iff_eq]
    constructor
    · intro h; exact ⟨n, rfl, h⟩
    · rintro ⟨j, rfl, h⟩; exact h
  | app f a ihf iha =>
    intro σ k
    simp only [sub, hasFree, Bool.or_eq_true, ihf, iha]
    constructor
    · rintro (⟨j, h, e⟩ | ⟨j, h, e⟩)
      · exact ⟨j, .inl h, e⟩
      · exact ⟨j, .inr h, e⟩
    · rintro ⟨j, h | h, e⟩
      · exact .inl ⟨j, h, e⟩
      · exact .inr ⟨j, h, e⟩
  | lam b ih =>
    intro σ k
    simp only [sub, hasFree, ih]
    constructor
    · rintro ⟨j, hj, ej⟩
      cases j with
      | zero =>
        simp only [up, hasFree, beq_iff_eq] at ej
        exact absurd ej (Nat.zero_ne_add_one k)
      | succ j' =>
        simp only [up] at ej
        obtain ⟨m, hm, em⟩ := (hasFree_ren (σ j') Nat.succ (k + 1)).mp ej
        have e : m = k := Nat.succ.inj em
        exact ⟨j', hj, e ▸ hm⟩
    · rintro ⟨j, hj, ej⟩
      exact ⟨j + 1, hj, by
        simp only [up]
        exact (hasFree_ren (σ j) Nat.succ (k + 1)).mpr ⟨k, ej, rfl⟩⟩

theorem isLamI_up {σ : Nat → Lam} (hσ : ∀ n, IsLamI (σ n)) : ∀ n, IsLamI (up σ n)
  | 0 => rfl
  | n + 1 => isLamI_ren Nat.succ (hσ n)

theorem isLamI_sub : ∀ {t : Lam} {σ : Nat → Lam},
    (∀ n, IsLamI (σ n)) → IsLamI t → IsLamI (sub σ t) := by
  intro t
  induction t with
  | var n => intro σ hσ _; exact hσ n
  | app f a ihf iha =>
    intro σ hσ h
    simp only [IsLamI, isLamIB, Bool.and_eq_true, sub] at h ⊢
    exact ⟨ihf hσ h.1, iha hσ h.2⟩
  | lam b ih =>
    intro σ hσ h
    simp only [IsLamI, isLamIB, Bool.and_eq_true, sub] at h ⊢
    refine ⟨?_, ih (isLamI_up hσ) h.2⟩
    exact (hasFree_sub b (up σ) 0).mpr ⟨0, h.1, rfl⟩

theorem isLamI_beta1 {a : Lam} (ha : IsLamI a) : ∀ n, IsLamI (beta1 a n)
  | 0 => ha
  | _ + 1 => rfl

/-- Full β-reduction preserves both `IsLamI` and every free variable (non-erasing!). -/
theorem isLamI_step_and_free {t u : Lam} (hs : LStep t u) :
    IsLamI t → IsLamI u ∧ (∀ k, hasFree k t = true → hasFree k u = true) := by
  induction hs with
  | beta b a =>
    intro h
    simp only [IsLamI, isLamIB, Bool.and_eq_true] at h
    refine ⟨isLamI_sub (isLamI_beta1 h.2) h.1.2, ?_⟩
    intro k hk
    simp only [hasFree, Bool.or_eq_true] at hk
    rcases hk with hkb | hka
    · exact (hasFree_sub b (beta1 a) k).mpr ⟨k + 1, hkb, beq_iff_eq.mpr rfl⟩
    · exact (hasFree_sub b (beta1 a) k).mpr ⟨0, h.1.1, hka⟩
  | appL a _ ih =>
    intro h
    simp only [IsLamI, isLamIB, Bool.and_eq_true] at h ⊢
    obtain ⟨hu, hf⟩ := ih h.1
    refine ⟨⟨hu, h.2⟩, ?_⟩
    intro k hk
    simp only [hasFree, Bool.or_eq_true] at hk ⊢
    rcases hk with h1 | h2
    · exact .inl (hf k h1)
    · exact .inr h2
  | appR f _ ih =>
    intro h
    simp only [IsLamI, isLamIB, Bool.and_eq_true] at h ⊢
    obtain ⟨hu, hf⟩ := ih h.2
    refine ⟨⟨h.1, hu⟩, ?_⟩
    intro k hk
    simp only [hasFree, Bool.or_eq_true] at hk ⊢
    rcases hk with h1 | h2
    · exact .inl h1
    · exact .inr (hf k h2)
  | lam _ ih =>
    intro h
    simp only [IsLamI, isLamIB, Bool.and_eq_true] at h ⊢
    obtain ⟨hu, hf⟩ := ih h.2
    exact ⟨⟨hf 0 h.1, hu⟩, fun k hk => hf (k + 1) hk⟩

theorem isLamI_step {t u : Lam} (ht : IsLamI t) (hs : LStep t u) : IsLamI u :=
  (isLamI_step_and_free hs ht).1

theorem isLamI_steps {t u : Lam} (ht : IsLamI t) (hs : LSteps t u) : IsLamI u := by
  induction hs with
  | refl => exact ht
  | step s _ ih => exact ih (isLamI_step ht s)

/-! ## Section 2: Combinators, `Gen`, & Rosser's `{J, I}` ↔ `{B, C, W, I}` ↔ `{S, B, C, I}` -/

/-- Left-associated application of `f` to a list of arguments. -/
def lapps (f : Lam) : List Lam → Lam
  | [] => f
  | a :: L => lapps (.app f a) L

/-- `n` nested lambdas. -/
def lams : Nat → Lam → Lam
  | 0, b => b
  | n + 1, b => .lam (lams n b)

/-- AST size of a `Lam` term. -/
def lsize : Lam → Nat
  | .var _ => 1
  | .app f a => 1 + lsize f + lsize a
  | .lam b => 1 + lsize b

def lamI : Lam := .lam (.var 0)
def lamB : Lam := lams 3 (.app (.var 2) (.app (.var 1) (.var 0)))
def lamC : Lam := lams 3 (lapps (.var 2) [.var 0, .var 1])
def lamW : Lam := lams 2 (lapps (.var 1) [.var 0, .var 0])
def lamS : Lam := lams 3 (lapps (.var 2) [.var 0, .app (.var 1) (.var 0)])
def lamT : Lam := lams 2 (.app (.var 0) (.var 1))
def lamJ : Lam := lams 4 (lapps (.var 3) [.var 2, lapps (.var 3) [.var 0, .var 1]])

theorem std_combinators_closed_lamI :
    Closed lamI ∧ IsLamI lamI ∧
    Closed lamB ∧ IsLamI lamB ∧
    Closed lamC ∧ IsLamI lamC ∧
    Closed lamW ∧ IsLamI lamW ∧
    Closed lamS ∧ IsLamI lamS ∧
    Closed lamT ∧ IsLamI lamT ∧
    Closed lamJ ∧ IsLamI lamJ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Applicative closure of a generator predicate `G : Lam → Prop`. -/
inductive Gen (G : Lam → Prop) : Lam → Prop
  | base {t : Lam} : G t → Gen G t
  | app {f a : Lam} : Gen G f → Gen G a → Gen G (.app f a)

theorem Gen.conv_transfer {G₁ G₂ : Lam → Prop}
    (h : ∀ g, G₁ g → ∃ e, Gen G₂ e ∧ LConv e g) :
    ∀ {t}, Gen G₁ t → ∃ e, Gen G₂ e ∧ LConv e t := by
  intro t ht
  induction ht with
  | base hg => exact h _ hg
  | app _ _ ihf iha =>
    obtain ⟨ef, hgf, hcf⟩ := ihf
    obtain ⟨ea, hga, hca⟩ := iha
    exact ⟨.app ef ea, .app hgf hga, LConv.app hcf hca⟩

/-- Basis predicates. -/
def BasisJI (t : Lam) : Prop := t = lamJ ∨ t = lamI
def BasisBCWI (t : Lam) : Prop := t = lamB ∨ t = lamC ∨ t = lamW ∨ t = lamI
def BasisSBCI (t : Lam) : Prop := t = lamS ∨ t = lamB ∨ t = lamC ∨ t = lamI

-- Explicit Rosser `{J, I}` expressions for `T, C, B, W`
def T_ji : Lam := lapps lamJ [lamI, lamI]
def Q_ji : Lam := .app lamJ lamI
def JT_ji : Lam := .app lamJ T_ji
def C_ji : Lam := lapps JT_ji [JT_ji, JT_ji]
def B_ji : Lam := lapps JT_ji [.app Q_ji T_ji, .app lamJ JT_ji]
def W_ji : Lam :=
  .app C_ji (lapps B_ji [
    lapps B_ji [lapps B_ji [.app T_ji T_ji, .app T_ji lamI]],
    lapps B_ji [lamJ, T_ji]])

-- Explicit `{B, C, W}` expression for `S`, and `{S, B, C}` expression for `J`
def S_bcw : Lam := lapps lamB [.app lamB lamW, lapps lamB [lamB, lamC]]
def J_sbc : Lam :=
  lapps lamS [lapps lamB [lamC, lapps lamB [.app lamB lamB, .app lamB lamB]], lamC]

def W_jibct : Lam :=
  .app lamC (lapps lamB [
    lapps lamB [lapps lamB [.app lamT lamT, .app lamT lamI]],
    lapps lamB [lamJ, lamT]])

theorem T_ji_steps : LSteps T_ji lamT := (lnf_sound (k := 20) (by decide +kernel)).1
theorem C_ji_steps : LSteps C_ji lamC := (lnf_sound (k := 60) (by decide +kernel)).1
theorem B_ji_steps : LSteps B_ji lamB := (lnf_sound (k := 80) (by decide +kernel)).1
theorem W_jibct_steps : LSteps W_jibct lamW := (lnf_sound (k := 40) (by decide +kernel)).1
theorem W_ji_steps : LSteps W_ji lamW := by
  have h1 : LSteps W_ji W_jibct :=
    LSteps.app C_ji_steps
      (LSteps.app
        (LSteps.app B_ji_steps
          (LSteps.app B_ji_steps
            (LSteps.app (LSteps.app B_ji_steps (LSteps.app T_ji_steps T_ji_steps))
              (LSteps.app T_ji_steps (.refl _)))))
        (LSteps.app (LSteps.app B_ji_steps (.refl _)) T_ji_steps))
  exact h1.trans W_jibct_steps
theorem S_bcw_steps : LSteps S_bcw lamS := (lnf_sound (k := 30) (by decide +kernel)).1
theorem J_sbc_steps : LSteps J_sbc lamJ := (lnf_sound (k := 60) (by decide +kernel)).1

theorem T_ji_gen : Gen BasisJI T_ji := .app (.app (.base (.inl rfl)) (.base (.inr rfl))) (.base (.inr rfl))
theorem Q_ji_gen : Gen BasisJI Q_ji := .app (.base (.inl rfl)) (.base (.inr rfl))
theorem JT_ji_gen : Gen BasisJI JT_ji := .app (.base (.inl rfl)) T_ji_gen
theorem C_ji_gen : Gen BasisJI C_ji := .app (.app JT_ji_gen JT_ji_gen) JT_ji_gen
theorem B_ji_gen : Gen BasisJI B_ji :=
  .app (.app JT_ji_gen (.app Q_ji_gen T_ji_gen)) (.app (.base (.inl rfl)) JT_ji_gen)
theorem W_ji_gen : Gen BasisJI W_ji :=
  .app C_ji_gen (.app (.app B_ji_gen
    (.app B_ji_gen (.app (.app B_ji_gen (.app T_ji_gen T_ji_gen)) (.app T_ji_gen (.base (.inr rfl))))))
    (.app (.app B_ji_gen (.base (.inl rfl))) T_ji_gen))

theorem S_bcw_gen : Gen BasisBCWI S_bcw :=
  .app (.app (.base (.inl rfl)) (.app (.base (.inl rfl)) (.base (.inr (.inr (.inl rfl))))))
    (.app (.app (.base (.inl rfl)) (.base (.inl rfl))) (.base (.inr (.inl rfl))))

theorem J_sbc_gen : Gen BasisSBCI J_sbc :=
  .app (.app (.base (.inl rfl))
    (.app (.app (.base (.inr (.inl rfl))) (.base (.inr (.inr (.inl rfl)))))
      (.app (.app (.base (.inr (.inl rfl))) (.app (.base (.inr (.inl rfl))) (.base (.inr (.inl rfl)))))
        (.app (.base (.inr (.inl rfl))) (.base (.inr (.inl rfl)))))))
    (.base (.inr (.inr (.inl rfl))))

/-- `{J, I}` generates every `{B, C, W, I}` term up to β-convertibility. -/
theorem gen_BCWI_to_JI {t : Lam} (h : Gen BasisBCWI t) : ∃ e, Gen BasisJI e ∧ LConv e t := by
  refine Gen.conv_transfer (fun g hg => ?_) h
  rcases hg with rfl | rfl | rfl | rfl
  · exact ⟨B_ji, B_ji_gen, LConv.of_steps B_ji_steps⟩
  · exact ⟨C_ji, C_ji_gen, LConv.of_steps C_ji_steps⟩
  · exact ⟨W_ji, W_ji_gen, LConv.of_steps W_ji_steps⟩
  · exact ⟨lamI, .base (.inr rfl), LConv.refl _⟩

/-- `{B, C, W, I}` generates every `{S, B, C, I}` term up to β-convertibility. -/
theorem gen_SBCI_to_BCWI {t : Lam} (h : Gen BasisSBCI t) : ∃ e, Gen BasisBCWI e ∧ LConv e t := by
  refine Gen.conv_transfer (fun g hg => ?_) h
  rcases hg with rfl | rfl | rfl | rfl
  · exact ⟨S_bcw, S_bcw_gen, LConv.of_steps S_bcw_steps⟩
  · exact ⟨lamB, .base (.inl rfl), LConv.refl _⟩
  · exact ⟨lamC, .base (.inr (.inl rfl)), LConv.refl _⟩
  · exact ⟨lamI, .base (.inr (.inr (.inr rfl))), LConv.refl _⟩

/-- `{S, B, C, I}` generates every `{J, I}` term up to β-convertibility. -/
theorem gen_JI_to_SBCI {t : Lam} (h : Gen BasisJI t) : ∃ e, Gen BasisSBCI e ∧ LConv e t := by
  refine Gen.conv_transfer (fun g hg => ?_) h
  rcases hg with rfl | rfl
  · exact ⟨J_sbc, J_sbc_gen, LConv.of_steps J_sbc_steps⟩
  · exact ⟨lamI, .base (.inr (.inr (.inr rfl))), LConv.refl _⟩

/-! ## Section 3: Pure β-Reduction $\lambda I$ Bracket Abstraction (`LamI → {B, C, W, I} → {J, I}`) -/

/-- Decrement all free variables by 1 (used only when `hasFree 0 t = false`). -/
def unshift : Lam → Lam := ren (fun n => n - 1)

theorem ren_id_of_free : ∀ {t : Lam} {ξ : Nat → Nat},
    (∀ k, hasFree k t = true → ξ k = k) → ren ξ t = t := by
  intro t
  induction t with
  | var n =>
    intro ξ h
    simp only [ren, h n (beq_iff_eq.mpr rfl)]
  | app f a ihf iha =>
    intro ξ h
    simp only [ren]
    rw [ihf (fun k hk => h k (by simp only [hasFree, hk, Bool.true_or])),
        iha (fun k hk => h k (by simp only [hasFree, hk, Bool.or_true]))]
  | lam b ih =>
    intro ξ h
    simp only [ren]
    congr 1
    apply ih
    intro k hk
    cases k with
    | zero => rfl
    | succ m => simp only [upr, h m hk]

theorem ren_succ_unshift {t : Lam} (h0 : hasFree 0 t = false) : ren Nat.succ (unshift t) = t := by
  rw [unshift, ren_ren]
  apply ren_id_of_free
  intro k hk
  cases k with
  | zero => rw [h0] at hk; cases hk
  | succ m => rfl

theorem hasFree_unshift {t : Lam} (h0 : hasFree 0 t = false) (k : Nat) :
    hasFree k (unshift t) = hasFree (k + 1) t := by
  have heq := ren_succ_unshift h0
  cases h : hasFree k (unshift t)
  · cases h2 : hasFree (k + 1) t
    · rfl
    · exfalso
      rw [← heq] at h2
      obtain ⟨j, hj, ej⟩ := (hasFree_ren (unshift t) Nat.succ (k + 1)).mp h2
      have : j = k := Nat.succ.inj ej
      rw [this, h] at hj; cases hj
  · rw [← heq]
    exact ((hasFree_ren (unshift t) Nat.succ (k + 1)).mpr ⟨k, h, rfl⟩).symm

/-- Generators `{B, C, W, I}` together with free variables `< d`. -/
def GenBCWIOpen (d : Nat) (t : Lam) : Prop :=
  Gen (fun x => BasisBCWI x ∨ ∃ n, n < d ∧ x = .var n) t

theorem closed_ren_id : ∀ {t : Lam} (d : Nat) (ξ : Nat → Nat),
    closedAt d t = true → (∀ n, n < d → ξ n = n) → ren ξ t = t := by
  intro t
  induction t with
  | var n =>
    intro d ξ hd hξ
    simp only [closedAt, decide_eq_true_eq] at hd
    simp only [ren, hξ n hd]
  | app f a ihf iha =>
    intro d ξ hd hξ
    simp only [closedAt, Bool.and_eq_true] at hd
    simp only [ren, ihf d ξ hd.1 hξ, iha d ξ hd.2 hξ]
  | lam b ih =>
    intro d ξ hd hξ
    simp only [ren]
    congr 1
    apply ih (d + 1) (upr ξ) hd
    intro n hn
    cases n with
    | zero => rfl
    | succ m => simp only [upr, hξ m (Nat.lt_of_succ_lt_succ hn)]

theorem genBCWIOpen_unshift {d : Nat} {t : Lam} (h : GenBCWIOpen (d + 1) t) (h0 : hasFree 0 t = false) :
    GenBCWIOpen d (unshift t) := by
  induction h with
  | base hb =>
    rcases hb with hbcwi | ⟨n, hn, rfl⟩
    · simp only [unshift]
      rcases hbcwi with rfl | rfl | rfl | rfl
      · rw [closed_ren_id 0 _ std_combinators_closed_lamI.2.2.1 (fun _ hlt => nomatch hlt)]
        exact .base (.inl (.inl rfl))
      · rw [closed_ren_id 0 _ std_combinators_closed_lamI.2.2.2.2.1 (fun _ hlt => nomatch hlt)]
        exact .base (.inl (.inr (.inl rfl)))
      · rw [closed_ren_id 0 _ std_combinators_closed_lamI.2.2.2.2.2.2.1 (fun _ hlt => nomatch hlt)]
        exact .base (.inl (.inr (.inr (.inl rfl))))
      · rw [closed_ren_id 0 _ std_combinators_closed_lamI.1 (fun _ hlt => nomatch hlt)]
        exact .base (.inl (.inr (.inr (.inr rfl))))
    · simp only [hasFree, beq_eq_false_iff_ne, ne_eq] at h0
      cases n with
      | zero => exact absurd rfl h0
      | succ m => exact .base (.inr ⟨m, Nat.lt_of_succ_lt_succ hn, rfl⟩)
  | app _ _ ihf iha =>
    simp only [hasFree, Bool.or_eq_false_iff] at h0
    exact .app (ihf h0.1) (iha h0.2)

/-- Pure $\lambda I$ bracket abstraction (uses `B, C, S_bcw, I`, zero `K`!). -/
def absBCWI : Lam → Lam
  | .var _ => lamI
  | .app f a =>
    match hasFree 0 f, hasFree 0 a with
    | true, true => lapps S_bcw [absBCWI f, absBCWI a]
    | true, false => lapps lamC [absBCWI f, unshift a]
    | false, true => lapps lamB [unshift f, absBCWI a]
    | false, false => lamI  -- unreachable when `hasFree 0 (app f a) = true`
  | .lam _ => lamI          -- unreachable on `GenBCWIOpen` terms with `hasFree 0 = true`

theorem sub_up_beta1_ren2 (g f : Lam) :
    sub (up (beta1 g)) (ren Nat.succ (ren Nat.succ f)) = ren Nat.succ f := by
  rw [ren_ren, sub_ren]
  have hcomp : up (beta1 g) ∘ (Nat.succ ∘ Nat.succ) = ren Nat.succ ∘ var := by
    funext n; rfl
  rw [hcomp, ← ren_sub, sub_var]

theorem lsteps_lamB (f g : Lam) :
    LSteps (lapps lamB [f, g]) (.lam (.app (ren Nat.succ f) (.app (ren Nat.succ g) (.var 0)))) := by
  have h1 : LStep (lapps lamB [f, g])
      (.app (.lam (.lam (.app (ren Nat.succ (ren Nat.succ f)) (.app (.var 1) (.var 0))))) g) := by
    apply LStep.appL
    have heq : sub (beta1 f) (lams 2 (.app (.var 2) (.app (.var 1) (.var 0)))) =
        .lam (.lam (.app (ren Nat.succ (ren Nat.succ f)) (.app (.var 1) (.var 0)))) := by
      simp only [lams, sub, up, beta1, ren_ren]; rfl
    rw [← heq]
    exact LStep.beta _ _
  have h2 : LStep (.app (.lam (.lam (.app (ren Nat.succ (ren Nat.succ f)) (.app (.var 1) (.var 0))))) g)
      (.lam (.app (ren Nat.succ f) (.app (ren Nat.succ g) (.var 0)))) := by
    have heq : sub (beta1 g) (.lam (.app (ren Nat.succ (ren Nat.succ f)) (.app (.var 1) (.var 0)))) =
        .lam (.app (ren Nat.succ f) (.app (ren Nat.succ g) (.var 0))) := by
      simp only [sub, up, beta1]
      rw [sub_up_beta1_ren2 g f]
    rw [← heq]
    exact LStep.beta _ _
  exact .step h1 (.step h2 (.refl _))

theorem lsteps_lamC (f a : Lam) :
    LSteps (lapps lamC [f, a]) (.lam (.app (.app (ren Nat.succ f) (.var 0)) (ren Nat.succ a))) := by
  have h1 : LStep (lapps lamC [f, a])
      (.app (.lam (.lam (.app (.app (ren Nat.succ (ren Nat.succ f)) (.var 0)) (.var 1)))) a) := by
    apply LStep.appL
    have heq : sub (beta1 f) (lams 2 (lapps (.var 2) [.var 0, .var 1])) =
        .lam (.lam (.app (.app (ren Nat.succ (ren Nat.succ f)) (.var 0)) (.var 1))) := by
      simp only [lams, lapps, sub, up, beta1, ren_ren]; rfl
    rw [← heq]
    exact LStep.beta _ _
  have h2 : LStep (.app (.lam (.lam (.app (.app (ren Nat.succ (ren Nat.succ f)) (.var 0)) (.var 1)))) a)
      (.lam (.app (.app (ren Nat.succ f) (.var 0)) (ren Nat.succ a))) := by
    have heq : sub (beta1 a) (.lam (.app (.app (ren Nat.succ (ren Nat.succ f)) (.var 0)) (.var 1))) =
        .lam (.app (.app (ren Nat.succ f) (.var 0)) (ren Nat.succ a)) := by
      simp only [sub, up, beta1]
      rw [sub_up_beta1_ren2 a f]
    rw [← heq]
    exact LStep.beta _ _
  exact .step h1 (.step h2 (.refl _))

theorem lsteps_lamS (f g : Lam) :
    LSteps (lapps lamS [f, g])
      (.lam (.app (.app (ren Nat.succ f) (.var 0)) (.app (ren Nat.succ g) (.var 0)))) := by
  have h1 : LStep (lapps lamS [f, g])
      (.app (.lam (.lam (.app (.app (ren Nat.succ (ren Nat.succ f)) (.var 0)) (.app (.var 1) (.var 0))))) g) := by
    apply LStep.appL
    have heq : sub (beta1 f) (lams 2 (lapps (.var 2) [.var 0, .app (.var 1) (.var 0)])) =
        .lam (.lam (.app (.app (ren Nat.succ (ren Nat.succ f)) (.var 0)) (.app (.var 1) (.var 0)))) := by
      simp only [lams, lapps, sub, up, beta1, ren_ren]; rfl
    rw [← heq]
    exact LStep.beta _ _
  have h2 : LStep (.app (.lam (.lam (.app (.app (ren Nat.succ (ren Nat.succ f)) (.var 0)) (.app (.var 1) (.var 0))))) g)
      (.lam (.app (.app (ren Nat.succ f) (.var 0)) (.app (ren Nat.succ g) (.var 0)))) := by
    have heq : sub (beta1 g) (.lam (.app (.app (ren Nat.succ (ren Nat.succ f)) (.var 0)) (.app (.var 1) (.var 0)))) =
        .lam (.app (.app (ren Nat.succ f) (.var 0)) (.app (ren Nat.succ g) (.var 0))) := by
      simp only [sub, up, beta1]
      rw [sub_up_beta1_ren2 g f]
    rw [← heq]
    exact LStep.beta _ _
  exact .step h1 (.step h2 (.refl _))

theorem lsteps_app_lam_var0 (b : Lam) : LSteps (.app (.lam (ren (upr Nat.succ) b)) (.var 0)) b := by
  have heq : sub (beta1 (.var 0)) (ren (upr Nat.succ) b) = b := by
    rw [sub_ren]
    have hc : beta1 (.var 0) ∘ upr Nat.succ = var := by
      funext n; cases n <;> rfl
    rw [hc, sub_var]
  have h := LSteps.single (LStep.beta (ren (upr Nat.succ) b) (.var 0))
  rw [heq] at h
  exact h

theorem lsteps_ren {t u : Lam} (h : LSteps t u) (ξ : Nat → Nat) : LSteps (ren ξ t) (ren ξ u) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact (s.par.ren ξ).steps.trans ih

theorem absBCWI_spec {d : Nat} {u : Lam} (hgen : GenBCWIOpen (d + 1) u) (h0 : hasFree 0 u = true) :
    GenBCWIOpen d (absBCWI u) ∧
    (∀ k, hasFree k (absBCWI u) = hasFree (k + 1) u) ∧
    LSteps (absBCWI u) (.lam u) := by
  induction hgen with
  | base hb =>
    rcases hb with hbcwi | ⟨n, hn, rfl⟩
    · exfalso
      rcases hbcwi with rfl | rfl | rfl | rfl <;> exact absurd h0 (by decide)
    · simp only [hasFree, beq_iff_eq] at h0
      subst h0
      refine ⟨.base (.inl (.inr (.inr (.inr rfl)))), fun k => by
        simp only [absBCWI, lamI, hasFree], .refl _⟩
  | app hf ha ihf iha =>
    rename_i f a
    simp only [hasFree, Bool.or_eq_true] at h0
    cases h0f : hasFree 0 f <;> cases h0a : hasFree 0 a
    · rcases h0 with h | h
      · rw [h0f] at h; cases h
      · rw [h0a] at h; cases h
    · -- `false, true`: `B (unshift f) (absBCWI a)`
      obtain ⟨hga, hfa, hsa⟩ := iha h0a
      have hgf' : GenBCWIOpen d (unshift f) := genBCWIOpen_unshift hf h0f
      simp only [absBCWI, h0f, h0a]
      refine ⟨.app (.app (.base (.inl (.inl rfl))) hgf') hga, ?_, ?_⟩
      · intro k
        have hBf : hasFree k lamB = false := by
          have : hasFree (k + 3) (.app (.var 2) (.app (.var 1) (.var 0))) = false := by
            simp only [hasFree, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
            exact ⟨by intro h; omega, ⟨by intro h; omega, by intro h; omega⟩⟩
          exact this
        simp only [lapps, hasFree, hBf, hasFree_unshift h0f, hfa, Bool.false_or]
      · have hB := lsteps_lamB (unshift f) (absBCWI a)
        rw [ren_succ_unshift h0f] at hB
        have hstepa : LSteps (.app (ren Nat.succ (absBCWI a)) (.var 0)) a :=
          (LSteps.appL (.var 0) (lsteps_ren hsa Nat.succ)).trans (lsteps_app_lam_var0 a)
        exact hB.trans (LSteps.lam (LSteps.appR f hstepa))
    · -- `true, false`: `C (absBCWI f) (unshift a)`
      obtain ⟨hgf, hff, hsf⟩ := ihf h0f
      have hga' : GenBCWIOpen d (unshift a) := genBCWIOpen_unshift ha h0a
      simp only [absBCWI, h0f, h0a]
      refine ⟨.app (.app (.base (.inl (.inr (.inl rfl)))) hgf) hga', ?_, ?_⟩
      · intro k
        have hCf : hasFree k lamC = false := by
          have : hasFree (k + 3) (lapps (.var 2) [.var 0, .var 1]) = false := by
            simp only [lapps, hasFree, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
            exact ⟨⟨by intro h; omega, by intro h; omega⟩, by intro h; omega⟩
          exact this
        simp only [lapps, hasFree, hCf, hasFree_unshift h0a, hff, Bool.false_or]
      · have hC := lsteps_lamC (absBCWI f) (unshift a)
        rw [ren_succ_unshift h0a] at hC
        have hstepf : LSteps (.app (ren Nat.succ (absBCWI f)) (.var 0)) f :=
          (LSteps.appL (.var 0) (lsteps_ren hsf Nat.succ)).trans (lsteps_app_lam_var0 f)
        exact hC.trans (LSteps.lam (LSteps.appL a hstepf))
    · -- `true, true`: `S_bcw (absBCWI f) (absBCWI a)`
      obtain ⟨hgf, hff, hsf⟩ := ihf h0f
      obtain ⟨hga, hfa, hsa⟩ := iha h0a
      have hgS : GenBCWIOpen d S_bcw := by
        have lift : ∀ {x}, Gen BasisBCWI x → GenBCWIOpen d x := by
          intro x hx; induction hx with
          | base hb => exact .base (.inl hb)
          | app _ _ i1 i2 => exact .app i1 i2
        exact lift S_bcw_gen
      simp only [absBCWI, h0f, h0a]
      refine ⟨.app (.app hgS hgf) hga, ?_, ?_⟩
      · intro k
        have hSfree : hasFree k S_bcw = false := by
          have hclS : Closed S_bcw := by decide +kernel
          have hcl : ∀ (t : Lam) (d : Nat), closedAt d t = true → ∀ k, d ≤ k → hasFree k t = false := by
            intro t; induction t with
            | var n =>
              intro d hd k hk; simp only [closedAt, decide_eq_true_eq] at hd
              simp only [hasFree, beq_eq_false_iff_ne, ne_eq]; omega
            | app f a i1 i2 =>
              intro d hd k hk; simp only [closedAt, Bool.and_eq_true] at hd
              simp only [hasFree, Bool.or_eq_false_iff]; exact ⟨i1 d hd.1 k hk, i2 d hd.2 k hk⟩
            | lam b i1 =>
              intro d hd k hk; exact i1 (d + 1) hd (k + 1) (Nat.succ_le_succ hk)
          exact hcl S_bcw 0 hclS k (Nat.zero_le k)
        simp only [lapps, hasFree, hSfree, hff, hfa, Bool.false_or]
      · have hS0 : LSteps (lapps S_bcw [absBCWI f, absBCWI a]) (lapps lamS [absBCWI f, absBCWI a]) :=
          LSteps.appL (absBCWI a) (LSteps.appL (absBCWI f) S_bcw_steps)
        have hS := hS0.trans (lsteps_lamS (absBCWI f) (absBCWI a))
        have hstepf : LSteps (.app (ren Nat.succ (absBCWI f)) (.var 0)) f :=
          (LSteps.appL (.var 0) (lsteps_ren hsf Nat.succ)).trans (lsteps_app_lam_var0 f)
        have hstepa : LSteps (.app (ren Nat.succ (absBCWI a)) (.var 0)) a :=
          (LSteps.appL (.var 0) (lsteps_ren hsa Nat.succ)).trans (lsteps_app_lam_var0 a)
        exact hS.trans (LSteps.lam (LSteps.app hstepf hstepa))

/-- Bottom-up translation of any `Lam` term into `{B, C, W, I}` + free variables. -/
def toBCWI : Lam → Lam
  | .var n => .var n
  | .app f a => .app (toBCWI f) (toBCWI a)
  | .lam b => absBCWI (toBCWI b)

theorem toBCWI_spec : ∀ (t : Lam) (d : Nat), closedAt d t = true → IsLamI t →
    GenBCWIOpen d (toBCWI t) ∧ (∀ k, hasFree k (toBCWI t) = hasFree k t) ∧ LSteps (toBCWI t) t := by
  intro t
  induction t with
  | var n =>
    intro d hd _
    simp only [closedAt, decide_eq_true_eq] at hd
    exact ⟨.base (.inr ⟨n, hd, rfl⟩), fun _ => rfl, .refl _⟩
  | app f a ihf iha =>
    intro d hd hi
    simp only [closedAt, Bool.and_eq_true] at hd
    simp only [IsLamI, isLamIB, Bool.and_eq_true] at hi
    obtain ⟨hgf, hff, hsf⟩ := ihf d hd.1 hi.1
    obtain ⟨hga, hfa, hsa⟩ := iha d hd.2 hi.2
    refine ⟨.app hgf hga, fun k => by simp only [toBCWI, hasFree, hff, hfa], LSteps.app hsf hsa⟩
  | lam b ih =>
    intro d hd hi
    simp only [IsLamI, isLamIB, Bool.and_eq_true] at hi
    obtain ⟨hgb, hfb, hsb⟩ := ih (d + 1) hd hi.2
    have h0' : hasFree 0 (toBCWI b) = true := by rw [hfb 0]; exact hi.1
    obtain ⟨hga, hfa, hsa⟩ := absBCWI_spec hgb h0'
    refine ⟨hga, fun k => by rw [toBCWI, hfa k, hfb (k + 1)]; rfl, hsa.trans (LSteps.lam hsb)⟩

/-- **$\lambda I$ completeness of `{B, C, W, I}` (pure β-reduction, zero η!)**:
every closed $\lambda I$-term `t` has a `{B, C, W, I}`-term `e` with `LSteps e t`. -/
theorem lamI_complete_BCWI {t : Lam} (hcl : Closed t) (hi : IsLamI t) :
    ∃ e, Gen BasisBCWI e ∧ LSteps e t := by
  obtain ⟨hgen, _, hsteps⟩ := toBCWI_spec t 0 hcl hi
  have drop : ∀ {x}, GenBCWIOpen 0 x → Gen BasisBCWI x := by
    intro x hx
    induction hx with
    | base hb =>
      rcases hb with h | ⟨_, hlt, _⟩
      · exact .base h
      · exact absurd hlt (Nat.not_lt_zero _)
    | app _ _ i1 i2 => exact .app i1 i2
  exact ⟨toBCWI t, drop hgen, hsteps⟩

/-- **Rosser's Theorem (`{J, I}` is $\lambda I$-complete)**:
every closed $\lambda I$-term `t` is β-convertible to a `{J, I}`-term. -/
theorem lamI_complete_JI {t : Lam} (hcl : Closed t) (hi : IsLamI t) :
    ∃ e, Gen BasisJI e ∧ LConv e t := by
  obtain ⟨e1, hg1, hs1⟩ := lamI_complete_BCWI hcl hi
  obtain ⟨e2, hg2, hc2⟩ := gen_BCWI_to_JI hg1
  exact ⟨e2, hg2, hc2.trans (LConv.of_steps hs1)⟩

/-! ## Section 4: Compact Single-Combinator $\lambda I$ Basis `X22 = λ f. f J I I` (Size 22, No `K`!) -/

/-- The 22-node single closed $\lambda I$-combinator `X22 = λ f. f J I I` (strictly non-erasing,
zero `K`!). -/
def lamX22 : Lam := .lam (lapps (.var 0) [lamJ, lamI, lamI])

/-- Alternative 25-node single closed $\lambda I$-combinator `X25 = λ f. f J T I` with symmetric
5-copy derivations for both `I` and `J`. -/
def lamX25 : Lam := .lam (lapps (.var 0) [lamJ, lamT, lamI])

theorem lamX22_size : lsize lamX22 = 22 := by decide +kernel
theorem lamX25_size : lsize lamX25 = 25 := by decide +kernel

theorem lamX22_closed_lamI : Closed lamX22 ∧ IsLamI lamX22 := by
  constructor <;> decide +kernel

theorem lamX25_closed_lamI : Closed lamX25 ∧ IsLamI lamX25 := by
  constructor <;> decide +kernel

/-- Explicit `X22`-only expressions for `T` (3 copies), `I` (6 copies), and `J` (7 copies). -/
def T_x22 : Lam := .app lamX22 (.app lamX22 lamX22)
def I_x22 : Lam := .app lamX22 (.app lamX22 (.app (.app lamX22 lamX22) (.app lamX22 lamX22)))
def J_x22 : Lam :=
  .app lamX22 (.app lamX22 (.app (.app lamX22 (.app lamX22 (.app lamX22 lamX22))) lamX22))

/-- Explicit `X25`-only expressions for `I` (5 copies) and `J` (5 copies). -/
def I_x25 : Lam := .app (.app lamX25 lamX25) (.app lamX25 (.app lamX25 lamX25))
def J_x25 : Lam := .app lamX25 (.app lamX25 (.app lamX25 (.app lamX25 lamX25)))

theorem T_x22_steps : LSteps T_x22 lamT := (lnf_sound (k := 40) (by decide +kernel)).1
theorem I_x22_steps : LSteps I_x22 lamI := (lnf_sound (k := 120) (by decide +kernel)).1
theorem J_x22_steps : LSteps J_x22 lamJ := (lnf_sound (k := 120) (by decide +kernel)).1
theorem I_x25_steps : LSteps I_x25 lamI := (lnf_sound (k := 100) (by decide +kernel)).1
theorem J_x25_steps : LSteps J_x25 lamJ := (lnf_sound (k := 100) (by decide +kernel)).1

theorem I_x22_gen : Gen (· = lamX22) I_x22 :=
  .app (.base rfl) (.app (.base rfl) (.app (.app (.base rfl) (.base rfl)) (.app (.base rfl) (.base rfl))))

theorem J_x22_gen : Gen (· = lamX22) J_x22 :=
  .app (.base rfl) (.app (.base rfl) (.app (.app (.base rfl) (.app (.base rfl) (.app (.base rfl) (.base rfl)))) (.base rfl)))

theorem I_x25_gen : Gen (· = lamX25) I_x25 :=
  .app (.app (.base rfl) (.base rfl)) (.app (.base rfl) (.app (.base rfl) (.base rfl)))

theorem J_x25_gen : Gen (· = lamX25) J_x25 :=
  .app (.base rfl) (.app (.base rfl) (.app (.base rfl) (.app (.base rfl) (.base rfl))))

/-- **Single-combinator $\lambda I$ completeness (`X22 = λ f. f J I I`)**:
every closed $\lambda I$-term `t` is β-convertible to an application tree of `lamX22` alone! -/
theorem single_combinator_lamI_complete {t : Lam} (hcl : Closed t) (hi : IsLamI t) :
    ∃ e, Gen (· = lamX22) e ∧ LConv e t := by
  obtain ⟨e1, hg1, hc1⟩ := lamI_complete_JI hcl hi
  obtain ⟨e2, hg2, hc2⟩ := Gen.conv_transfer (G₂ := (· = lamX22)) (fun g hg => by
    rcases hg with rfl | rfl
    · exact ⟨J_x22, J_x22_gen, LConv.of_steps J_x22_steps⟩
    · exact ⟨I_x22, I_x22_gen, LConv.of_steps I_x22_steps⟩) hg1
  exact ⟨e2, hg2, hc2.trans hc1⟩

/-- Same completeness for the symmetric 5-copy basis `X25 = λ f. f J T I`. -/
theorem single_combinator_lamI_complete_X25 {t : Lam} (hcl : Closed t) (hi : IsLamI t) :
    ∃ e, Gen (· = lamX25) e ∧ LConv e t := by
  obtain ⟨e1, hg1, hc1⟩ := lamI_complete_JI hcl hi
  obtain ⟨e2, hg2, hc2⟩ := Gen.conv_transfer (G₂ := (· = lamX25)) (fun g hg => by
    rcases hg with rfl | rfl
    · exact ⟨J_x25, J_x25_gen, LConv.of_steps J_x25_steps⟩
    · exact ⟨I_x25, I_x25_gen, LConv.of_steps I_x25_steps⟩) hg1
  exact ⟨e2, hg2, hc2.trans hc1⟩

/-! ## Section 5: Sharp Impossibility — No Proper Single-Combinator Basis for $\lambda I$ Exists! -/

/-- No `lam` in `t` has a bare variable `var k` as its immediate body. -/
def NoBareVarLam : Lam → Prop
  | .var _ => True
  | .app f a => NoBareVarLam f ∧ NoBareVarLam a
  | .lam b => (∀ k, b ≠ .var k) ∧ NoBareVarLam b

theorem noBareVarLam_ren : ∀ {t : Lam} (ξ : Nat → Nat), NoBareVarLam t → NoBareVarLam (ren ξ t) := by
  intro t
  induction t with
  | var _ => intro _ _; trivial
  | app f a ihf iha => intro ξ ⟨h1, h2⟩; exact ⟨ihf ξ h1, iha ξ h2⟩
  | lam b ih =>
    intro ξ ⟨hnb, hb⟩
    refine ⟨?_, ih (upr ξ) hb⟩
    intro k hk
    cases b with
    | var j => exact hnb j rfl
    | app _ _ => cases hk
    | lam _ => cases hk

theorem noBareVarLam_up {σ : Nat → Lam} (hσ : ∀ n, NoBareVarLam (σ n)) :
    ∀ n, NoBareVarLam (up σ n)
  | 0 => trivial
  | n + 1 => noBareVarLam_ren Nat.succ (hσ n)

theorem noBareVarLam_sub : ∀ {t : Lam} {σ : Nat → Lam},
    (∀ n, NoBareVarLam (σ n)) → NoBareVarLam t → NoBareVarLam (sub σ t) := by
  intro t
  induction t with
  | var n => intro σ hσ _; exact hσ n
  | app f a ihf iha => intro σ hσ ⟨h1, h2⟩; exact ⟨ihf hσ h1, iha hσ h2⟩
  | lam b ih =>
    intro σ hσ ⟨hnb, hb⟩
    refine ⟨?_, ih (noBareVarLam_up hσ) hb⟩
    intro k hk
    cases b with
    | var j => exact hnb j rfl
    | app _ _ => cases hk
    | lam _ => cases hk

theorem noBareVarLam_beta1 {a : Lam} (ha : NoBareVarLam a) : ∀ n, NoBareVarLam (beta1 a n)
  | 0 => ha
  | _ + 1 => trivial

/-- A non-variable term with `NoBareVarLam` never β-steps to a bare variable `var k`. -/
theorem step_ne_var_of_noBareVarLam {t u : Lam} (ht : NoBareVarLam t) (hne : ∀ k, t ≠ .var k)
    (hs : LStep t u) : ∀ k, u ≠ .var k := by
  cases hs with
  | beta b a =>
    intro k hk
    cases b with
    | var j => exact ht.1.1 j rfl
    | app _ _ => cases hk
    | lam _ => cases hk
  | appL _ _ => intro k hk; cases hk
  | appR _ _ => intro k hk; cases hk
  | lam _ => intro k hk; cases hk

/-- `NoBareVarLam` is closed under full β-reduction `LStep`. -/
theorem noBareVarLam_step {t u : Lam} (hs : LStep t u) : NoBareVarLam t → NoBareVarLam u := by
  induction hs with
  | beta b a =>
    intro ⟨⟨_, hb⟩, ha⟩
    exact noBareVarLam_sub (noBareVarLam_beta1 ha) hb
  | appL _ _ ih => intro ⟨h1, h2⟩; exact ⟨ih h1, h2⟩
  | appR _ _ ih => intro ⟨h1, h2⟩; exact ⟨h1, ih h2⟩
  | lam s ih =>
    intro ⟨hnb, hb⟩
    exact ⟨step_ne_var_of_noBareVarLam hb hnb s, ih hb⟩

theorem noBareVarLam_steps {t u : Lam} (ht : NoBareVarLam t) (hs : LSteps t u) : NoBareVarLam u := by
  induction hs with
  | refl => exact ht
  | step s _ ih => exact ih (noBareVarLam_step s ht)

/-- No term satisfying `NoBareVarLam` can be β-convertible to `lamI = lam (var 0)`. -/
theorem noBareVarLam_not_conv_I {t : Lam} (ht : NoBareVarLam t) : ¬ LConv t lamI := by
  rintro ⟨w, htw, hIw⟩
  have hInorm : LNormal lamI := lstep?_none (by decide +kernel)
  have ew : w = lamI := hInorm.steps_eq hIw
  rw [ew] at htw
  have hI : NoBareVarLam lamI := noBareVarLam_steps ht htw
  exact hI.1 0 rfl

/-- Any generator set whose elements satisfy `NoBareVarLam` cannot generate `lamI`. -/
theorem gen_noBareVarLam_not_I {G : Lam → Prop} (hG : ∀ g, G g → NoBareVarLam g)
    {e : Lam} (he : Gen G e) : ¬ LConv e lamI := by
  have hnb : NoBareVarLam e := by
    induction he with
    | base hg => exact hG _ hg
    | app _ _ i1 i2 => exact ⟨i1, i2⟩
  exact noBareVarLam_not_conv_I hnb

/-- A `lam`-free body term (built from `var` and `app` only). -/
inductive LamFree : Lam → Prop
  | var (n : Nat) : LamFree (.var n)
  | app {f a : Lam} : LamFree f → LamFree a → LamFree (.app f a)

theorem lamFree_noBareVarLam {M : Lam} (h : LamFree M) : NoBareVarLam M := by
  induction h with
  | var _ => trivial
  | app _ _ i1 i2 => exact ⟨i1, i2⟩

theorem lams_noBareVarLam : ∀ (n : Nat) {M : Lam},
    (∀ k, M ≠ .var k) → NoBareVarLam M → NoBareVarLam (lams n M)
  | 0, _, _, hM => hM
  | n + 1, M, hne, hM => by
    refine ⟨?_, lams_noBareVarLam n hne hM⟩
    intro k hk
    cases n with
    | zero => exact hne k hk
    | succ _ => cases hk

/-- **No `I` from `{S, B, C, W, T, J}`**: even all six standard non-erasing combinators together
(and in particular Rosser's `{J}` alone!) cannot generate `lamI` without `I` (or `K`). -/
theorem no_I_from_SBCWTJ {e : Lam}
    (he : Gen (fun g => g = lamS ∨ g = lamB ∨ g = lamC ∨ g = lamW ∨ g = lamT ∨ g = lamJ) e) :
    ¬ LConv e lamI := by
  apply gen_noBareVarLam_not_I _ he
  intro g hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lams_noBareVarLam 3 (fun _ h => by cases h) ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · exact lams_noBareVarLam 3 (fun _ h => by cases h) ⟨trivial, ⟨trivial, trivial⟩⟩
  · exact lams_noBareVarLam 3 (fun _ h => by cases h) ⟨⟨trivial, trivial⟩, trivial⟩
  · exact lams_noBareVarLam 2 (fun _ h => by cases h) ⟨⟨trivial, trivial⟩, trivial⟩
  · exact lams_noBareVarLam 2 (fun _ h => by cases h) ⟨trivial, trivial⟩
  · exact lams_noBareVarLam 4 (fun _ h => by cases h) ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩

/-- `lamI` alone only generates terms β-reducing to `lamI`, so it cannot generate `lamJ`. -/
theorem gen_I_steps_I {e : Lam} (he : Gen (· = lamI) e) : LSteps e lamI := by
  induction he with
  | base h => rw [h]; exact .refl _
  | app _ _ ihf iha =>
    exact (LSteps.app ihf iha).trans (LSteps.single (LStep.beta (.var 0) lamI))

theorem gen_I_not_conv_J {e : Lam} (he : Gen (· = lamI) e) : ¬ LConv e lamJ := by
  intro hc
  have hc' : LConv lamI lamJ := (LConv.of_steps (gen_I_steps_I he)).symm.trans hc
  have hInorm : LNormal lamI := lstep?_none (by decide +kernel)
  have hJnorm : LNormal lamJ := lstep?_none (by decide +kernel)
  have eq := hc'.normal_eq hInorm hJnorm
  cases eq

/-- **Impossibility of any proper single-combinator basis for $\lambda I$**:
NO proper closed $\lambda I$-combinator `P = lams n M` (for ANY arity `n ≥ 1` and ANY `lam`-free
body `M`) can generate both `lamI` and `lamJ`!
Hence EVERY single-combinator basis for $\lambda I$ MUST be improper (like `lamX22 = λ f. f J I I`). -/
theorem no_proper_single_lamI_basis {n : Nat} {M : Lam} (hn : 1 ≤ n)
    (hM : LamFree M) (hcl : Closed (lams n M)) (hi : IsLamI (lams n M)) :
    ¬ ((∃ e, Gen (· = lams n M) e ∧ LConv e lamI) ∧
       (∃ e, Gen (· = lams n M) e ∧ LConv e lamJ)) := by
  rintro ⟨⟨eI, hgI, hcI⟩, ⟨eJ, hgJ, hcJ⟩⟩
  cases hM with
  | var k =>
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        have hk0 : k = 0 := by
          simp only [lams, Closed, closedAt, decide_eq_true_eq] at hcl; omega
        rw [hk0] at hgJ
        exact gen_I_not_conv_J hgJ hcJ
      | succ m' =>
        have hbad : ∀ (m : Nat) (k : Nat), ¬ IsLamI (lams (m + 2) (.var k)) := by
          intro m
          induction m with
          | zero =>
            intro k h
            simp only [lams, IsLamI, isLamIB, hasFree, Bool.and_eq_true, beq_iff_eq] at h
            omega
          | succ m'' ihm =>
            intro k h
            have h' : isLamIB (lams (m'' + 2) (.var k)) = true := by
              change (hasFree 0 (lams (m'' + 2) (.var k)) && isLamIB (lams (m'' + 2) (.var k))) = true at h
              exact (Bool.and_eq_true _ _).mp h |>.2
            exact ihm k h'
        exact hbad m' k hi
  | app hf ha =>
    have hnb : NoBareVarLam (lams n (.app _ _)) :=
      lams_noBareVarLam n (fun _ h => by cases h) ⟨lamFree_noBareVarLam hf, lamFree_noBareVarLam ha⟩
    exact gen_noBareVarLam_not_I (G := (· = lams n (.app _ _))) (fun _ hg => hg ▸ hnb) hgI hcI

/-- Combined summary theorem of `Ski.LamIBasis`. -/
theorem lamIBasis_summary :
    (Closed lamX22 ∧ IsLamI lamX22 ∧ lsize lamX22 = 22) ∧
    (∀ t, Closed t → IsLamI t → ∃ e, Gen BasisBCWI e ∧ LSteps e t) ∧
    (∀ t, Closed t → IsLamI t → ∃ e, Gen BasisJI e ∧ LConv e t) ∧
    (∀ t, Closed t → IsLamI t → ∃ e, Gen (· = lamX22) e ∧ LConv e t) ∧
    (∀ {n : Nat} {M : Lam}, 1 ≤ n → LamFree M → Closed (lams n M) → IsLamI (lams n M) →
      ¬ ((∃ e, Gen (· = lams n M) e ∧ LConv e lamI) ∧
         (∃ e, Gen (· = lams n M) e ∧ LConv e lamJ))) :=
  ⟨⟨lamX22_closed_lamI.1, lamX22_closed_lamI.2, lamX22_size⟩,
   fun _ hcl hi => lamI_complete_BCWI hcl hi,
   fun _ hcl hi => lamI_complete_JI hcl hi,
   fun _ hcl hi => single_combinator_lamI_complete hcl hi,
   fun hn hM hcl hi => no_proper_single_lamI_basis hn hM hcl hi⟩

end LamIBasis
