import Ski.LamIBasis
import Ski.WeakBases

/-!
# Zero-`K` Self-Interpretation in $\lambda I$ / `{S, B, C, I}`, `M2` Impossibility in `{S, B, W, I}`, & `K`-Free Non-Quotability

This module formalizes the sharp reification / quotation threshold on the 3-axis non-erasing
combinator cube (all strictly constructive, `{propext, Quot.sound}` only, zero `K`):

## Part 0 — `{S, B, C, I}` $\lambda I$-Completeness (`lamI_complete_SBCI`) & Cube Translation (`trBTerm`)
- `lamI_complete_SBCI`: every closed `IsLamI` term is β-convertible to a `{S, B, C, I}` term.
- `trBTerm : BTerm → Lam`: faithful translation of all 7 non-erasing combinators
  `{S, B, C, W, T, I, J}` into closed `IsLamI` terms, preserving `BStep`, `BSteps`, and `BConv`
  under `LSteps` / `LConv` (`trBTerm_bsteps`, `trBTerm_bconv`).

## Part 1 — Zero-`K` Metacircular Self-Interpreter (`evalSBCI ⟨M⟩ →* M`)
- `lamApp := λ f x. f x`, `absorb3 t := t I I I`: every handler in `{S, B, C, I, App}` reduces to
  `I` when fed 3 copies of `I`, enabling strictly non-erasing (`IsLamI`, zero `K`) Church AST
  constructors `qS, qB, qC, qI, qApp` and injective encoding `quoteSBCI : BTerm → Lam`.
- `evalSBCI := λ q. q S B C I App` (`Closed ∧ IsLamI`, zero `K`, zero `Y`).
- **`evalSBCI_spec`**: for EVERY closed `{S, B, C, I}` term `M` — including divergent terms such
  as `Ω = (S I I)(S I I)` (`evalSBCI_omegaB`) — `LSteps (.app evalSBCI (quoteSBCI M)) (trBTerm M)`.
- **`evalComb_SBCI_exists`** & **`evalX22_exists`**: there exist a closed `{S, B, C, I}` combinator
  term `evalComb` and a single-combinator `lamX22` expression that self-interpret all quoted
  `{S, B, C, I}` terms with zero `K`.

## Part 2 — `M2` Impossibility of Tag Dispatch & AST Destructors in `{S, B, W, I}`
- Using Law 3 (`WeakBases.evalM2_bconv`), we prove:
  - `no_first_proj_in_SBWI`: no `t0` satisfies `BConv basisSBWI (t0 ⋄ vx ⋄ vy) vx`.
  - `no_tag_dispatch_in_SBWI`: no evaluator `E` and tags `t0, t1` can dispatch between `vx` and
    `vy` in `{S, B, W, I}` (even with `Θ` and `tower2`).
  - `no_ast_destructor_in_SBWI`: no `{S, B, W, I}` Church AST encoding `q` can select any
    non-final handler `v0, v1, v2, v3` out of 5 handlers.
- Thus wire-swap symmetry (`+C`, breaking `M2`) is the exact sharp threshold for `K`-free tag
  dispatch and metacircular self-interpretation.

## Part 3 — `K`-Free Non-Quotability (`no_quote_SBCI`, `no_quote_SBI`, `no_quote_lamI_quoteSBCI`)
- `cB ⋄ cI ⋄ cI` and `cI` are two distinct `BStep`-normal closed `{S, B, I}` terms whose
  $\lambda$-translations both β-reduce to `lamI` (`trBTerm_BII_steps_I`), giving a purely
  `K`-free analogue of `S K S =_β I =_β S K K` (`Ski.Quote`).
- Consequently, no live quotation combinator `Q` can exist in `{S, B, I}`, `{S, B, C, I}`, or
  $\lambda I$ (`no_quote_SBI_general`, `no_quote_SBCI_general`, `no_quote_lamI_quoteSBCI`).
-/

namespace CubeReify
open Lam LamIBasis WeakBases

/-! ## Part 0: `{S, B, C, I}` Completeness & Faithful Translation `trBTerm` -/

/-- `{S, B, C, I}` is $\lambda I$-complete: every closed $\lambda I$-term is β-convertible to
an application tree of `{lamS, lamB, lamC, lamI}`. -/
theorem lamI_complete_SBCI {t : Lam} (hcl : Closed t) (hi : IsLamI t) :
    ∃ e, Gen BasisSBCI e ∧ LConv e t := by
  obtain ⟨e1, hg1, hc1⟩ := lamI_complete_JI hcl hi
  obtain ⟨e2, hg2, hc2⟩ := gen_JI_to_SBCI hg1
  exact ⟨e2, hg2, hc2.trans hc1⟩

/-- Translation of `WeakBases.BTerm` (all 7 non-erasing combinators) into `Lam`. -/
def trBTerm : BTerm → Lam
  | .comb .S => lamS
  | .comb .B => lamB
  | .comb .C => lamC
  | .comb .W => lamW
  | .comb .T => lamT
  | .comb .I => lamI
  | .comb .J => lamJ
  | .var n => .var n
  | .app f a => .app (trBTerm f) (trBTerm a)

/-- Closedness and `IsLamI` of `trBTerm M` for any closed `BTerm` in any basis `bs`. -/
theorem trBTerm_closed_lamI {bs : Basis} :
    ∀ {M : BTerm}, InBasis bs M → Closed (trBTerm M) ∧ IsLamI (trBTerm M)
  | .comb c, _ => by
    cases c <;> exact ⟨by decide +kernel, by decide +kernel⟩
  | .var _, h => h.elim
  | .app f a, ⟨hf, ha⟩ => by
    obtain ⟨hcf, hif⟩ := trBTerm_closed_lamI hf
    obtain ⟨hca, hia⟩ := trBTerm_closed_lamI ha
    exact ⟨by simp only [Closed, closedAt, trBTerm, Bool.and_eq_true]; exact ⟨hcf, hca⟩,
           by simp only [IsLamI, isLamIB, trBTerm, Bool.and_eq_true]; exact ⟨hif, hia⟩⟩

/-- Lifting `Gen BasisSBCI` back to an actual closed `BTerm` in `basisSBCI`. -/
theorem ofGenSBCI {e : Lam} (h : Gen BasisSBCI e) :
    ∃ M : BTerm, InBasis basisSBCI M ∧ trBTerm M = e := by
  induction h with
  | base hb =>
    rcases hb with rfl | rfl | rfl | rfl
    · exact ⟨cS, rfl, rfl⟩
    · exact ⟨cB, rfl, rfl⟩
    · exact ⟨cC, rfl, rfl⟩
    · exact ⟨cI, rfl, rfl⟩
  | app _ _ ihf iha =>
    obtain ⟨Mf, hMf, ef⟩ := ihf
    obtain ⟨Ma, hMa, ea⟩ := iha
    exact ⟨Mf ⋄ Ma, ⟨hMf, hMa⟩, by simp only [trBTerm, ef, ea]⟩

/-! ### Closed-Term Substitution & Renaming Invariance -/

theorem ren_id_of_closedAt : ∀ (t : Lam) (d : Nat) (ξ : Nat → Nat),
    closedAt d t = true → (∀ n, n < d → ξ n = n) → ren ξ t = t
  | .var n, d, ξ, hd, hξ => by
    simp only [closedAt, decide_eq_true_eq] at hd
    simp only [ren, hξ n hd]
  | .app f a, d, ξ, hd, hξ => by
    simp only [closedAt, Bool.and_eq_true] at hd
    simp only [ren, ren_id_of_closedAt f d ξ hd.1 hξ, ren_id_of_closedAt a d ξ hd.2 hξ]
  | .lam b, d, ξ, hd, hξ => by
    simp only [closedAt] at hd
    simp only [ren]
    congr 1
    apply ren_id_of_closedAt b (d + 1) (upr ξ) hd
    intro n hn
    cases n with
    | zero => rfl
    | succ m =>
      show ξ m + 1 = m + 1
      rw [hξ m (Nat.lt_of_succ_lt_succ hn)]

theorem sub_id_of_closedAt : ∀ (t : Lam) (d : Nat) (σ : Nat → Lam),
    closedAt d t = true → (∀ n, n < d → σ n = .var n) → sub σ t = t
  | .var n, d, σ, hd, hσ => by
    simp only [closedAt, decide_eq_true_eq] at hd
    exact hσ n hd
  | .app f a, d, σ, hd, hσ => by
    simp only [closedAt, Bool.and_eq_true] at hd
    simp only [sub, sub_id_of_closedAt f d σ hd.1 hσ, sub_id_of_closedAt a d σ hd.2 hσ]
  | .lam b, d, σ, hd, hσ => by
    simp only [closedAt] at hd
    simp only [sub]
    congr 1
    apply sub_id_of_closedAt b (d + 1) (up σ) hd
    intro n hn
    cases n with
    | zero => rfl
    | succ m =>
      show ren Nat.succ (σ m) = .var (m + 1)
      rw [hσ m (Nat.lt_of_succ_lt_succ hn)]
      rfl

theorem ren_closed {t : Lam} (ht : Closed t) (ξ : Nat → Nat) : ren ξ t = t :=
  ren_id_of_closedAt t 0 ξ ht (fun _ h => absurd h (Nat.not_lt_zero _))

theorem sub_closed {t : Lam} (ht : Closed t) (σ : Nat → Lam) : sub σ t = t :=
  sub_id_of_closedAt t 0 σ ht (fun _ h => absurd h (Nat.not_lt_zero _))

/-- Helper: substituting `beta1 a` into `ren Nat.succ t` cancels out to `t`. -/
theorem sub_beta1_ren_succ (a t : Lam) : sub (beta1 a) (ren Nat.succ t) = t := by
  rw [sub_ren]
  exact sub_var t

/-- Helper: `sub (up (beta1 a)) (ren (upr Nat.succ) t) = t`. -/
theorem sub_up_beta1_ren_upr_succ (a t : Lam) :
    sub (up (beta1 a)) (ren (upr Nat.succ) t) = t := by
  rw [sub_ren]
  have h : up (beta1 a) ∘ upr Nat.succ = var := by
    funext n; cases n <;> rfl
  rw [h, sub_var]

/-- Iterated `up` on a substitution. -/
def upN : Nat → (Nat → Lam) → (Nat → Lam)
  | 0, σ => σ
  | k + 1, σ => up (upN k σ)

theorem sub_upN_beta1_ren_add (a : Lam) (k : Nat) (t : Lam) :
    sub (upN k (beta1 a)) (ren (fun n => n + (k + 1)) t) = ren (fun n => n + k) t := by
  rw [sub_ren]
  have hfun : upN k (beta1 a) ∘ (fun n => n + (k + 1)) = var ∘ (fun n => n + k) := by
    induction k with
    | zero => funext n; rfl
    | succ k ih =>
      funext n
      change ren Nat.succ (upN k (beta1 a) (n + (k + 1))) = .var (n + (k + 1))
      have hval := congrFun ih n
      change upN k (beta1 a) (n + (k + 1)) = .var (n + k) at hval
      rw [hval]; rfl
  rw [hfun, ← sub_ren, sub_var]

theorem ren_add_zero (t : Lam) : ren (fun n => n + 0) t = t := by
  have h : ren (fun n => n + 0) t = sub var (ren (fun n => n + 0) t) := (sub_var _).symm
  rw [h, sub_ren]
  exact sub_var t

/-! ### Combinator β-Reduction Rules for `trBTerm` -/

theorem lsteps_lamI1 (x : Lam) : LSteps (.app lamI x) x :=
  LSteps.single (LStep.beta (.var 0) x)

theorem lsteps_lamT2 (x y : Lam) : LSteps (lapps lamT [x, y]) (.app y x) := by
  have h1 : LStep (.app lamT x) (.lam (.app (.var 0) (ren Nat.succ x))) := by
    have heq : sub (beta1 x) (.lam (.app (.var 0) (.var 1))) =
        .lam (.app (.var 0) (ren Nat.succ x)) := rfl
    rw [← heq]; exact LStep.beta _ _
  have h2 : LStep (.app (.lam (.app (.var 0) (ren Nat.succ x))) y) (.app y x) := by
    have heq : sub (beta1 y) (.app (.var 0) (ren Nat.succ x)) = .app y x := by
      simp only [sub, beta1, sub_beta1_ren_succ]
    rw [← heq]; exact LStep.beta _ _
  exact .step (.appL y h1) (.step h2 (.refl _))

theorem lsteps_lamW2 (x y : Lam) : LSteps (lapps lamW [x, y]) (.app (.app x y) y) := by
  have h1 : LStep (.app lamW x) (.lam (.app (.app (ren Nat.succ x) (.var 0)) (.var 0))) := by
    have heq : sub (beta1 x) (.lam (.app (.app (.var 1) (.var 0)) (.var 0))) =
        .lam (.app (.app (ren Nat.succ x) (.var 0)) (.var 0)) := rfl
    rw [← heq]; exact LStep.beta _ _
  have h2 : LStep (.app (.lam (.app (.app (ren Nat.succ x) (.var 0)) (.var 0))) y)
      (.app (.app x y) y) := by
    have heq : sub (beta1 y) (.app (.app (ren Nat.succ x) (.var 0)) (.var 0)) =
        .app (.app x y) y := by
      simp only [sub, beta1, sub_beta1_ren_succ]
    rw [← heq]; exact LStep.beta _ _
  exact .step (.appL y h1) (.step h2 (.refl _))

theorem lsteps_lamB3 (x y z : Lam) : LSteps (lapps lamB [x, y, z]) (.app x (.app y z)) := by
  have h12 := LSteps.appL z (lsteps_lamB x y)
  have h3 : LStep (.app (.lam (.app (ren Nat.succ x) (.app (ren Nat.succ y) (.var 0)))) z)
      (.app x (.app y z)) := by
    have heq : sub (beta1 z) (.app (ren Nat.succ x) (.app (ren Nat.succ y) (.var 0))) =
        .app x (.app y z) := by
      simp only [sub, beta1, sub_beta1_ren_succ]
    rw [← heq]; exact LStep.beta _ _
  exact h12.trans (.single h3)

theorem lsteps_lamC3 (x y z : Lam) : LSteps (lapps lamC [x, y, z]) (.app (.app x z) y) := by
  have h12 := LSteps.appL z (lsteps_lamC x y)
  have h3 : LStep (.app (.lam (.app (.app (ren Nat.succ x) (.var 0)) (ren Nat.succ y))) z)
      (.app (.app x z) y) := by
    have heq : sub (beta1 z) (.app (.app (ren Nat.succ x) (.var 0)) (ren Nat.succ y)) =
        .app (.app x z) y := by
      simp only [sub, beta1, sub_beta1_ren_succ]
    rw [← heq]; exact LStep.beta _ _
  exact h12.trans (.single h3)

theorem lsteps_lamS3 (x y z : Lam) :
    LSteps (lapps lamS [x, y, z]) (.app (.app x z) (.app y z)) := by
  have h12 := LSteps.appL z (lsteps_lamS x y)
  have h3 : LStep (.app (.lam (.app (.app (ren Nat.succ x) (.var 0)) (.app (ren Nat.succ y) (.var 0)))) z)
      (.app (.app x z) (.app y z)) := by
    have heq : sub (beta1 z) (.app (.app (ren Nat.succ x) (.var 0)) (.app (ren Nat.succ y) (.var 0))) =
        .app (.app x z) (.app y z) := by
      simp only [sub, beta1, sub_beta1_ren_succ]
    rw [← heq]; exact LStep.beta _ _
  exact h12.trans (.single h3)

theorem lsteps_lamJ4 (x y z w : Lam) :
    LSteps (lapps lamJ [x, y, z, w]) (.app (.app x y) (.app (.app x w) z)) := by
  -- Step 1: substitute x
  have s1 : LStep (.app lamJ x)
      (lams 3 (.app (.app (ren (fun n => n + 3) x) (.var 2))
        (.app (.app (ren (fun n => n + 3) x) (.var 0)) (.var 1)))) := by
    have heq : sub (beta1 x) (lams 3 (lapps (.var 3) [.var 2, lapps (.var 3) [.var 0, .var 1]])) =
        lams 3 (.app (.app (ren (fun n => n + 3) x) (.var 2))
          (.app (.app (ren (fun n => n + 3) x) (.var 0)) (.var 1))) := by
      simp only [lams, lapps, sub, up, beta1, ren_ren]; rfl
    rw [← heq]; exact LStep.beta _ _
  -- Step 2: substitute y
  have s2 : LStep (.app (lams 3 (.app (.app (ren (fun n => n + 3) x) (.var 2))
        (.app (.app (ren (fun n => n + 3) x) (.var 0)) (.var 1)))) y)
      (lams 2 (.app (.app (ren (fun n => n + 2) x) (ren (fun n => n + 2) y))
        (.app (.app (ren (fun n => n + 2) x) (.var 0)) (.var 1)))) := by
    have heq : sub (beta1 y) (lams 2 (.app (.app (ren (fun n => n + 3) x) (.var 2))
        (.app (.app (ren (fun n => n + 3) x) (.var 0)) (.var 1)))) =
        lams 2 (.app (.app (ren (fun n => n + 2) x) (ren (fun n => n + 2) y))
          (.app (.app (ren (fun n => n + 2) x) (.var 0)) (.var 1))) := by
      simp only [lams, sub]
      have hx : sub (up (up (beta1 y))) (ren (fun n => n + 3) x) = ren (fun n => n + 2) x :=
        sub_upN_beta1_ren_add y 2 x
      rw [hx]
      simp only [up, beta1, ren_ren]; rfl
    rw [← heq]; exact LStep.beta _ _
  -- Step 3: substitute z
  have s3 : LStep (.app (lams 2 (.app (.app (ren (fun n => n + 2) x) (ren (fun n => n + 2) y))
        (.app (.app (ren (fun n => n + 2) x) (.var 0)) (.var 1)))) z)
      (.lam (.app (.app (ren (fun n => n + 1) x) (ren (fun n => n + 1) y))
        (.app (.app (ren (fun n => n + 1) x) (.var 0)) (ren (fun n => n + 1) z)))) := by
    have heq : sub (beta1 z) (.lam (.app (.app (ren (fun n => n + 2) x) (ren (fun n => n + 2) y))
        (.app (.app (ren (fun n => n + 2) x) (.var 0)) (.var 1)))) =
        .lam (.app (.app (ren (fun n => n + 1) x) (ren (fun n => n + 1) y))
          (.app (.app (ren (fun n => n + 1) x) (.var 0)) (ren (fun n => n + 1) z))) := by
      simp only [sub]
      have hx : sub (up (beta1 z)) (ren (fun n => n + 2) x) = ren (fun n => n + 1) x :=
        sub_upN_beta1_ren_add z 1 x
      have hy : sub (up (beta1 z)) (ren (fun n => n + 2) y) = ren (fun n => n + 1) y :=
        sub_upN_beta1_ren_add z 1 y
      rw [hx, hy]
      simp only [up, beta1]
    rw [← heq]; exact LStep.beta _ _
  -- Step 4: substitute w
  have s4 : LStep (.app (.lam (.app (.app (ren (fun n => n + 1) x) (ren (fun n => n + 1) y))
        (.app (.app (ren (fun n => n + 1) x) (.var 0)) (ren (fun n => n + 1) z)))) w)
      (.app (.app x y) (.app (.app x w) z)) := by
    have heq : sub (beta1 w) (.app (.app (ren (fun n => n + 1) x) (ren (fun n => n + 1) y))
        (.app (.app (ren (fun n => n + 1) x) (.var 0)) (ren (fun n => n + 1) z))) =
        .app (.app x y) (.app (.app x w) z) := by
      simp only [sub]
      have hx : sub (beta1 w) (ren (fun n => n + 1) x) = x := sub_beta1_ren_succ w x
      have hy : sub (beta1 w) (ren (fun n => n + 1) y) = y := sub_beta1_ren_succ w y
      have hz : sub (beta1 w) (ren (fun n => n + 1) z) = z := sub_beta1_ren_succ w z
      rw [hx, hy, hz]; rfl
    rw [← heq]; exact LStep.beta _ _
  exact .step (.appL w (.appL z (.appL y s1)))
    (.step (.appL w (.appL z s2)) (.step (.appL w s3) (.step s4 (.refl _))))

/-- `trBTerm` preserves one-step combinatory reduction `BStep bs` for ANY basis `bs`. -/
theorem trBTerm_bstep {bs : Basis} {t u : BTerm} (h : BStep bs t u) :
    LSteps (trBTerm t) (trBTerm u) := by
  induction h with
  | S x y z _ => exact lsteps_lamS3 (trBTerm x) (trBTerm y) (trBTerm z)
  | B x y z _ => exact lsteps_lamB3 (trBTerm x) (trBTerm y) (trBTerm z)
  | C x y z _ => exact lsteps_lamC3 (trBTerm x) (trBTerm y) (trBTerm z)
  | W x y _ => exact lsteps_lamW2 (trBTerm x) (trBTerm y)
  | T x y _ => exact lsteps_lamT2 (trBTerm x) (trBTerm y)
  | I x _ => exact lsteps_lamI1 (trBTerm x)
  | J x y z w _ => exact lsteps_lamJ4 (trBTerm x) (trBTerm y) (trBTerm z) (trBTerm w)
  | appL a _ ih => exact LSteps.appL (trBTerm a) ih
  | appR f _ ih => exact LSteps.appR (trBTerm f) ih

/-- `trBTerm` preserves multi-step reduction `BSteps bs` for ANY basis `bs`. -/
theorem trBTerm_bsteps {bs : Basis} {t u : BTerm} (h : BSteps bs t u) :
    LSteps (trBTerm t) (trBTerm u) := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact (trBTerm_bstep s).trans ih

/-- `trBTerm` preserves full equational convertibility `BConv bs` for ANY basis `bs`. -/
theorem trBTerm_bconv {bs : Basis} {t u : BTerm} (h : BConv bs t u) :
    LConv (trBTerm t) (trBTerm u) := by
  induction h with
  | step s => exact LConv.of_steps (trBTerm_bstep s)
  | refl _ => exact LConv.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## Part 1: Zero-`K` Metacircular Self-Interpreter (`evalSBCI ⟨M⟩ →* M`) -/

/-- The `IsLamI` application handler `λ f x. f x`. -/
def lamApp : Lam := lams 2 (.app (.var 1) (.var 0))

/-- `I`-absorbing wrapper: feeds 3 copies of `lamI` to a handler, collapsing any of
`lamS, lamB, lamC, lamI, lamApp` to `lamI` without erasing any variable! -/
def absorb3 (t : Lam) : Lam := lapps t [lamI, lamI, lamI]

theorem absorb3_lamS : LSteps (absorb3 lamS) lamI := (lnf_sound (k := 20) (by decide +kernel)).1
theorem absorb3_lamB : LSteps (absorb3 lamB) lamI := (lnf_sound (k := 20) (by decide +kernel)).1
theorem absorb3_lamC : LSteps (absorb3 lamC) lamI := (lnf_sound (k := 20) (by decide +kernel)).1
theorem absorb3_lamI : LSteps (absorb3 lamI) lamI := (lnf_sound (k := 20) (by decide +kernel)).1
theorem absorb3_lamApp : LSteps (absorb3 lamApp) lamI := (lnf_sound (k := 20) (by decide +kernel)).1

/-- Zero-`K` `IsLamI` Church AST constructors under 5 binders `(s, b, c, i, a)` = `(4, 3, 2, 1, 0)`. -/
def qS : Lam :=
  lams 5 (lapps (absorb3 (.var 3)) [absorb3 (.var 2), absorb3 (.var 1), absorb3 (.var 0), .var 4])
def qB : Lam :=
  lams 5 (lapps (absorb3 (.var 4)) [absorb3 (.var 2), absorb3 (.var 1), absorb3 (.var 0), .var 3])
def qC : Lam :=
  lams 5 (lapps (absorb3 (.var 4)) [absorb3 (.var 3), absorb3 (.var 1), absorb3 (.var 0), .var 2])
def qI : Lam :=
  lams 5 (lapps (absorb3 (.var 4)) [absorb3 (.var 3), absorb3 (.var 2), absorb3 (.var 0), .var 1])
def qApp (qf qa : Lam) : Lam :=
  lams 5 (lapps (absorb3 (.var 4))
    [absorb3 (.var 3), absorb3 (.var 2), absorb3 (.var 1),
     .app (.app (.var 0) (lapps qf [.var 4, .var 3, .var 2, .var 1, .var 0]))
          (lapps qa [.var 4, .var 3, .var 2, .var 1, .var 0])])

/-- Strictly non-erasing (`Closed ∧ IsLamI`, zero `K`) quotation encoding of closed `{S, B, C, I}`
terms into `Lam`. -/
def quoteSBCI : BTerm → Lam
  | .comb .S => qS
  | .comb .B => qB
  | .comb .C => qC
  | .comb .I => qI
  | .app f a => qApp (quoteSBCI f) (quoteSBCI a)
  | _ => qI -- unused on `InBasis basisSBCI`

theorem closedAt_mono : ∀ (t : Lam) (d d' : Nat), d ≤ d' → closedAt d t = true → closedAt d' t = true
  | .var n, d, d', hle, h => by
    simp only [closedAt, decide_eq_true_eq] at h ⊢
    exact Nat.lt_of_lt_of_le h hle
  | .app f a, d, d', hle, h => by
    simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨closedAt_mono f d d' hle h.1, closedAt_mono a d d' hle h.2⟩
  | .lam b, d, d', hle, h =>
    closedAt_mono b (d + 1) (d' + 1) (Nat.succ_le_succ hle) h

theorem qApp_closed_lamI {qf qa : Lam} (hcf : Closed qf) (hif : IsLamI qf)
    (hca : Closed qa) (hia : IsLamI qa) :
    Closed (qApp qf qa) ∧ IsLamI (qApp qf qa) := by
  have hcf5 : closedAt 5 qf = true := closedAt_mono qf 0 5 (Nat.zero_le 5) hcf
  have hca5 : closedAt 5 qa = true := closedAt_mono qa 0 5 (Nat.zero_le 5) hca
  constructor
  · change closedAt 5 (lapps (absorb3 (.var 4))
      [absorb3 (.var 3), absorb3 (.var 2), absorb3 (.var 1),
       .app (.app (.var 0) (lapps qf [.var 4, .var 3, .var 2, .var 1, .var 0]))
            (lapps qa [.var 4, .var 3, .var 2, .var 1, .var 0])]) = true
    simp only [lapps, absorb3, closedAt, lamI, hcf5, hca5]
    rfl
  · simp only [IsLamI, qApp, lams, lapps, absorb3, isLamIB, hasFree, lamI, hif, hia,
      Bool.true_and, Bool.and_true, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false]
    rfl

/-- Every quoted `{S, B, C, I}` term is `Closed` and `IsLamI` (zero `K`!). -/
theorem quoteSBCI_closed_lamI : ∀ {M : BTerm}, InBasis basisSBCI M →
    Closed (quoteSBCI M) ∧ IsLamI (quoteSBCI M)
  | .comb c, hc => by
    cases c
    · exact ⟨by decide +kernel, by decide +kernel⟩
    · exact ⟨by decide +kernel, by decide +kernel⟩
    · exact ⟨by decide +kernel, by decide +kernel⟩
    · cases hc
    · cases hc
    · exact ⟨by decide +kernel, by decide +kernel⟩
    · cases hc
  | .var _, h => h.elim
  | .app f a, ⟨hf, ha⟩ => by
    obtain ⟨hcf, hif⟩ := quoteSBCI_closed_lamI hf
    obtain ⟨hca, hia⟩ := quoteSBCI_closed_lamI ha
    exact qApp_closed_lamI hcf hif hca hia

/-- `quoteSBCI` is injective on closed `{S, B, C, I}` terms. -/
theorem quoteSBCI_inj : ∀ {M N : BTerm}, InBasis basisSBCI M → InBasis basisSBCI N →
    quoteSBCI M = quoteSBCI N → M = N := by
  intro M
  induction M with
  | comb c =>
    intro N hM hN heq
    cases c
    · cases N with
      | comb c' =>
        cases c' <;> first | rfl | exact absurd heq (by decide) | cases hN
      | var _ => exact hN.elim
      | app _ _ => simp [quoteSBCI, qS, qApp, lams, lapps, absorb3] at heq
    · cases N with
      | comb c' =>
        cases c' <;> first | rfl | exact absurd heq (by decide) | cases hN
      | var _ => exact hN.elim
      | app _ _ => simp [quoteSBCI, qB, qApp, lams, lapps, absorb3] at heq
    · cases N with
      | comb c' =>
        cases c' <;> first | rfl | exact absurd heq (by decide) | cases hN
      | var _ => exact hN.elim
      | app _ _ => simp [quoteSBCI, qC, qApp, lams, lapps, absorb3] at heq
    · cases hM
    · cases hM
    · cases N with
      | comb c' =>
        cases c' <;> first | rfl | exact absurd heq (by decide) | cases hN
      | var _ => exact hN.elim
      | app _ _ => simp [quoteSBCI, qI, qApp, lams, lapps, absorb3] at heq
    · cases hM
  | var _ => intro _ hM; exact hM.elim
  | app f a ihf iha =>
    intro N ⟨hMf, hMa⟩ hN heq
    cases N with
    | comb c' =>
      cases c' <;> first | simp [quoteSBCI, qS, qB, qC, qI, qApp, lams, lapps, absorb3] at heq | cases hN
    | var _ => exact hN.elim
    | app f' a' =>
      simp only [quoteSBCI, qApp, lams, lapps, absorb3] at heq
      injection heq with h1
      injection h1 with h2
      injection h2 with h3
      injection h3 with h4
      injection h4 with h5
      injection h5 with _ h6
      injection h6 with h7 h8
      injection h7 with _ h9
      injection h9 with h9a
      injection h9a with h9b
      injection h9b with h9c
      injection h9c with h9d
      injection h9d with hf_eq
      injection h8 with h8a
      injection h8a with h8b
      injection h8b with h8c
      injection h8c with h8d
      injection h8d with ha_eq
      rw [ihf hMf hN.1 hf_eq, iha hMa hN.2 ha_eq]

/-- The zero-`K`, zero-`Y` metacircular self-interpreter `evalSBCI := λ q. q S B C I App`. -/
def evalSBCI : Lam := .lam (lapps (.var 0) [lamS, lamB, lamC, lamI, lamApp])

theorem evalSBCI_closed_lamI : Closed evalSBCI ∧ IsLamI evalSBCI := by
  constructor <;> decide +kernel

-- Kernel-verified leaf evaluation steps
theorem qS_eval : LSteps (lapps qS [lamS, lamB, lamC, lamI, lamApp]) lamS :=
  (lnf_sound (k := 80) (by decide +kernel)).1
theorem qB_eval : LSteps (lapps qB [lamS, lamB, lamC, lamI, lamApp]) lamB :=
  (lnf_sound (k := 80) (by decide +kernel)).1
theorem qC_eval : LSteps (lapps qC [lamS, lamB, lamC, lamI, lamApp]) lamC :=
  (lnf_sound (k := 80) (by decide +kernel)).1
theorem qI_eval : LSteps (lapps qI [lamS, lamB, lamC, lamI, lamApp]) lamI :=
  (lnf_sound (k := 80) (by decide +kernel)).1

/-- Helper: `lapps lamApp [u, v] →* .app u v`. -/
theorem lsteps_lamApp2 (u v : Lam) : LSteps (.app (.app lamApp u) v) (.app u v) := by
  have h1 : LStep (.app lamApp u) (.lam (.app (ren Nat.succ u) (.var 0))) := by
    have heq : sub (beta1 u) (.lam (.app (.var 1) (.var 0))) =
        .lam (.app (ren Nat.succ u) (.var 0)) := rfl
    rw [← heq]; exact LStep.beta _ _
  have h2 : LStep (.app (.lam (.app (ren Nat.succ u) (.var 0))) v) (.app u v) := by
    have heq : sub (beta1 v) (.app (ren Nat.succ u) (.var 0)) = .app u v := by
      simp only [sub, beta1, sub_beta1_ren_succ]
    rw [← heq]; exact LStep.beta _ _
  exact .step (.appL v h1) (.step h2 (.refl _))

/-- Helper: 5 β-steps feed 5 closed handlers `[s, b, c, i, a]` into `qApp qf qa` when `qf, qa`
are closed. -/
theorem qApp_beta5 {qf qa s b c i a : Lam}
    (hqf : Closed qf) (hqa : Closed qa)
    (hs : Closed s) (hb : Closed b) (hc : Closed c) (hi : Closed i) :
    LSteps (lapps (qApp qf qa) [s, b, c, i, a])
      (lapps (absorb3 s) [absorb3 b, absorb3 c, absorb3 i,
        .app (.app a (lapps qf [s, b, c, i, a])) (lapps qa [s, b, c, i, a])]) := by
  have hIcl : Closed lamI := by decide +kernel
  have hIren : ∀ ξ, ren ξ lamI = lamI := fun ξ => ren_closed hIcl ξ
  have hIsub : ∀ σ, sub σ lamI = lamI := fun σ => sub_closed hIcl σ
  have hsub_abs : ∀ (σ : Nat → Lam) (t : Lam),
      sub σ (absorb3 t) = absorb3 (sub σ t) := by
    intro σ t; simp only [absorb3, lapps, sub, hIsub]
  -- 5 explicit β-steps using `sub_closed` and `ren_closed`
  have s1 : LStep (.app (qApp qf qa) s)
      (lams 4 (lapps (absorb3 s)
        [absorb3 (.var 3), absorb3 (.var 2), absorb3 (.var 1),
         .app (.app (.var 0) (lapps qf [s, .var 3, .var 2, .var 1, .var 0]))
              (lapps qa [s, .var 3, .var 2, .var 1, .var 0])])) := by
    have heq : sub (beta1 s) (lams 4 (lapps (absorb3 (.var 4))
        [absorb3 (.var 3), absorb3 (.var 2), absorb3 (.var 1),
         .app (.app (.var 0) (lapps qf [.var 4, .var 3, .var 2, .var 1, .var 0]))
              (lapps qa [.var 4, .var 3, .var 2, .var 1, .var 0])])) =
      lams 4 (lapps (absorb3 s)
        [absorb3 (.var 3), absorb3 (.var 2), absorb3 (.var 1),
         .app (.app (.var 0) (lapps qf [s, .var 3, .var 2, .var 1, .var 0]))
              (lapps qa [s, .var 3, .var 2, .var 1, .var 0])]) := by
      simp only [lams, lapps, sub, hsub_abs, sub_closed hqf, sub_closed hqa, up, beta1,
        ren_closed hs, ren]
    rw [← heq]; exact LStep.beta _ _
  have s2 : LStep (.app (lams 4 (lapps (absorb3 s)
        [absorb3 (.var 3), absorb3 (.var 2), absorb3 (.var 1),
         .app (.app (.var 0) (lapps qf [s, .var 3, .var 2, .var 1, .var 0]))
              (lapps qa [s, .var 3, .var 2, .var 1, .var 0])])) b)
      (lams 3 (lapps (absorb3 s)
        [absorb3 b, absorb3 (.var 2), absorb3 (.var 1),
         .app (.app (.var 0) (lapps qf [s, b, .var 2, .var 1, .var 0]))
              (lapps qa [s, b, .var 2, .var 1, .var 0])])) := by
    have heq : sub (beta1 b) (lams 3 (lapps (absorb3 s)
        [absorb3 (.var 3), absorb3 (.var 2), absorb3 (.var 1),
         .app (.app (.var 0) (lapps qf [s, .var 3, .var 2, .var 1, .var 0]))
              (lapps qa [s, .var 3, .var 2, .var 1, .var 0])])) =
      lams 3 (lapps (absorb3 s)
        [absorb3 b, absorb3 (.var 2), absorb3 (.var 1),
         .app (.app (.var 0) (lapps qf [s, b, .var 2, .var 1, .var 0]))
              (lapps qa [s, b, .var 2, .var 1, .var 0])]) := by
      simp only [lams, lapps, sub, hsub_abs, sub_closed hqf, sub_closed hqa, sub_closed hs,
        up, beta1, ren_closed hb, ren]
    rw [← heq]; exact LStep.beta _ _
  have s3 : LStep (.app (lams 3 (lapps (absorb3 s)
        [absorb3 b, absorb3 (.var 2), absorb3 (.var 1),
         .app (.app (.var 0) (lapps qf [s, b, .var 2, .var 1, .var 0]))
              (lapps qa [s, b, .var 2, .var 1, .var 0])])) c)
      (lams 2 (lapps (absorb3 s)
        [absorb3 b, absorb3 c, absorb3 (.var 1),
         .app (.app (.var 0) (lapps qf [s, b, c, .var 1, .var 0]))
              (lapps qa [s, b, c, .var 1, .var 0])])) := by
    have heq : sub (beta1 c) (lams 2 (lapps (absorb3 s)
        [absorb3 b, absorb3 (.var 2), absorb3 (.var 1),
         .app (.app (.var 0) (lapps qf [s, b, .var 2, .var 1, .var 0]))
              (lapps qa [s, b, .var 2, .var 1, .var 0])])) =
      lams 2 (lapps (absorb3 s)
        [absorb3 b, absorb3 c, absorb3 (.var 1),
         .app (.app (.var 0) (lapps qf [s, b, c, .var 1, .var 0]))
              (lapps qa [s, b, c, .var 1, .var 0])]) := by
      simp only [lams, lapps, sub, hsub_abs, sub_closed hqf, sub_closed hqa, sub_closed hs,
        sub_closed hb, up, beta1, ren_closed hc, ren]
    rw [← heq]; exact LStep.beta _ _
  have s4 : LStep (.app (lams 2 (lapps (absorb3 s)
        [absorb3 b, absorb3 c, absorb3 (.var 1),
         .app (.app (.var 0) (lapps qf [s, b, c, .var 1, .var 0]))
              (lapps qa [s, b, c, .var 1, .var 0])])) i)
      (.lam (lapps (absorb3 s)
        [absorb3 b, absorb3 c, absorb3 i,
         .app (.app (.var 0) (lapps qf [s, b, c, i, .var 0]))
              (lapps qa [s, b, c, i, .var 0])])) := by
    have heq : sub (beta1 i) (.lam (lapps (absorb3 s)
        [absorb3 b, absorb3 c, absorb3 (.var 1),
         .app (.app (.var 0) (lapps qf [s, b, c, .var 1, .var 0]))
              (lapps qa [s, b, c, .var 1, .var 0])])) =
      .lam (lapps (absorb3 s)
        [absorb3 b, absorb3 c, absorb3 i,
         .app (.app (.var 0) (lapps qf [s, b, c, i, .var 0]))
              (lapps qa [s, b, c, i, .var 0])]) := by
      simp only [lapps, sub, hsub_abs, sub_closed hqf, sub_closed hqa, sub_closed hs,
        sub_closed hb, sub_closed hc, up, beta1, ren_closed hi]
    rw [← heq]; exact LStep.beta _ _
  have s5 : LStep (.app (.lam (lapps (absorb3 s)
        [absorb3 b, absorb3 c, absorb3 i,
         .app (.app (.var 0) (lapps qf [s, b, c, i, .var 0]))
              (lapps qa [s, b, c, i, .var 0])])) a)
      (lapps (absorb3 s)
        [absorb3 b, absorb3 c, absorb3 i,
         .app (.app a (lapps qf [s, b, c, i, a]))
              (lapps qa [s, b, c, i, a])]) := by
    have heq : sub (beta1 a) (lapps (absorb3 s)
        [absorb3 b, absorb3 c, absorb3 i,
         .app (.app (.var 0) (lapps qf [s, b, c, i, .var 0]))
              (lapps qa [s, b, c, i, .var 0])]) =
      lapps (absorb3 s)
        [absorb3 b, absorb3 c, absorb3 i,
         .app (.app a (lapps qf [s, b, c, i, a]))
              (lapps qa [s, b, c, i, a])] := by
      simp only [lapps, sub, hsub_abs, sub_closed hqf, sub_closed hqa, sub_closed hs,
        sub_closed hb, sub_closed hc, sub_closed hi, beta1]
    rw [← heq]; exact LStep.beta _ _
  exact .step (.appL a (.appL i (.appL c (.appL b s1))))
    (.step (.appL a (.appL i (.appL c s2)))
      (.step (.appL a (.appL i s3))
        (.step (.appL a s4) (.step s5 (.refl _)))))

/-- Helper: `lapps lamI [lamI, lamI, lamI, x] →* x`. -/
theorem lsteps_IIII (x : Lam) : LSteps (lapps lamI [lamI, lamI, lamI, x]) x := by
  exact .step (.appL x (.appL lamI (.appL lamI (LStep.beta (.var 0) lamI))))
    (.step (.appL x (.appL lamI (LStep.beta (.var 0) lamI)))
      (.step (.appL x (LStep.beta (.var 0) lamI))
        (.step (LStep.beta (.var 0) x) (.refl _))))

/-- Core structural induction: applying `quoteSBCI M` to `[lamS, lamB, lamC, lamI, lamApp]`
β-reduces directly to `trBTerm M` for EVERY closed `{S, B, C, I}` term `M` (even divergent!). -/
theorem quoteSBCI_eval_core : ∀ {M : BTerm}, InBasis basisSBCI M →
    LSteps (lapps (quoteSBCI M) [lamS, lamB, lamC, lamI, lamApp]) (trBTerm M)
  | .comb c, hc => by
    cases c
    · exact qS_eval
    · exact qB_eval
    · exact qC_eval
    · cases hc
    · cases hc
    · exact qI_eval
    · cases hc
  | .var _, h => h.elim
  | .app f a, ⟨hf, ha⟩ => by
    have hqf : Closed (quoteSBCI f) := (quoteSBCI_closed_lamI hf).1
    have hqa : Closed (quoteSBCI a) := (quoteSBCI_closed_lamI ha).1
    have hS : Closed lamS := by decide +kernel
    have hB : Closed lamB := by decide +kernel
    have hC : Closed lamC := by decide +kernel
    have hI : Closed lamI := by decide +kernel
    have h1 := qApp_beta5 hqf hqa hS hB hC hI (a := lamApp)
    let rhs := Lam.app (.app lamApp (lapps (quoteSBCI f) [lamS, lamB, lamC, lamI, lamApp]))
                       (lapps (quoteSBCI a) [lamS, lamB, lamC, lamI, lamApp])
    have h2 : LSteps (lapps (absorb3 lamS) [absorb3 lamB, absorb3 lamC, absorb3 lamI, rhs])
        (lapps lamI [lamI, lamI, lamI, rhs]) :=
      LSteps.appL rhs (LSteps.app (LSteps.app (LSteps.app absorb3_lamS absorb3_lamB) absorb3_lamC) absorb3_lamI)
    have h3 : LSteps (lapps lamI [lamI, lamI, lamI, rhs]) rhs := lsteps_IIII rhs
    have h4 : LSteps rhs
        (.app (lapps (quoteSBCI f) [lamS, lamB, lamC, lamI, lamApp])
              (lapps (quoteSBCI a) [lamS, lamB, lamC, lamI, lamApp])) :=
      lsteps_lamApp2 _ _
    have h5 := LSteps.app (quoteSBCI_eval_core hf) (quoteSBCI_eval_core ha)
    exact (((h1.trans h2).trans h3).trans h4).trans h5

/-- **Zero-`K` Metacircular Self-Interpreter (`evalSBCI ⟨M⟩ →* M`)**:
for EVERY closed `{S, B, C, I}` term `M` (normalizing OR divergent!), `evalSBCI (quoteSBCI M)`
β-reduces to `trBTerm M` using zero `K` and zero `Y`. -/
theorem evalSBCI_spec {M : BTerm} (hM : InBasis basisSBCI M) :
    LSteps (.app evalSBCI (quoteSBCI M)) (trBTerm M) := by
  have hS : Closed lamS := by decide +kernel
  have hB : Closed lamB := by decide +kernel
  have hC : Closed lamC := by decide +kernel
  have hI : Closed lamI := by decide +kernel
  have hA : Closed lamApp := by decide +kernel
  have h1 : LStep (.app evalSBCI (quoteSBCI M))
      (lapps (quoteSBCI M) [lamS, lamB, lamC, lamI, lamApp]) := by
    have heq : sub (beta1 (quoteSBCI M)) (lapps (.var 0) [lamS, lamB, lamC, lamI, lamApp]) =
        lapps (quoteSBCI M) [lamS, lamB, lamC, lamI, lamApp] := by
      simp only [lapps, sub, beta1, sub_closed hS, sub_closed hB, sub_closed hC,
        sub_closed hI, sub_closed hA]
    rw [← heq]; exact LStep.beta _ _
  exact .step h1 (quoteSBCI_eval_core hM)

/-- Divergent showcase: `Ω = (S I I)(S I I)` in `BTerm`. -/
def omegaB : BTerm := (cS ⋄ cI ⋄ cI) ⋄ (cS ⋄ cI ⋄ cI)

theorem omegaB_inBasis : InBasis basisSBCI omegaB :=
  ⟨⟨⟨rfl, rfl⟩, rfl⟩, ⟨⟨rfl, rfl⟩, rfl⟩⟩

/-- `evalSBCI` self-interprets even the divergent combinator `Ω = (S I I)(S I I)`. -/
theorem evalSBCI_omegaB :
    LSteps (.app evalSBCI (quoteSBCI omegaB)) (trBTerm omegaB) :=
  evalSBCI_spec omegaB_inBasis

/-- **Zero-`K` `{S, B, C, I}` Combinator Self-Interpreter**:
there exists a closed `{S, B, C, I}` combinator term `evalComb` that self-interprets all quoted
`{S, B, C, I}` terms up to β-convertibility. -/
theorem evalComb_SBCI_exists :
    ∃ evalComb : BTerm, InBasis basisSBCI evalComb ∧
      ∀ M, InBasis basisSBCI M → LConv (.app (trBTerm evalComb) (quoteSBCI M)) (trBTerm M) := by
  obtain ⟨e, hgen, hconv⟩ := lamI_complete_SBCI evalSBCI_closed_lamI.1 evalSBCI_closed_lamI.2
  obtain ⟨evalComb, hIn, htr⟩ := ofGenSBCI hgen
  refine ⟨evalComb, hIn, fun M hM => ?_⟩
  rw [htr]
  exact (LConv.app hconv (LConv.refl _)).trans (LConv.of_steps (evalSBCI_spec hM))

/-- **Single-Combinator `X22` Self-Interpreter (Zero `K`!)**:
there exists an expression built from `lamX22` alone that self-interprets all quoted
`{S, B, C, I}` terms up to β-convertibility. -/
theorem evalX22_exists :
    ∃ e : Lam, Gen (· = lamX22) e ∧
      ∀ M, InBasis basisSBCI M → LConv (.app e (quoteSBCI M)) (trBTerm M) := by
  obtain ⟨e, hgen, hconv⟩ := single_combinator_lamI_complete evalSBCI_closed_lamI.1 evalSBCI_closed_lamI.2
  exact ⟨e, hgen, fun M hM => (LConv.app hconv (LConv.refl _)).trans (LConv.of_steps (evalSBCI_spec hM))⟩

/-! ## Part 2: `M2` Impossibility of Tag Dispatch & AST Destructors in `{S, B, W, I}` -/

/-- No term in `{S, B, W, I}` can select the first of two variable arguments (`t0 ⋄ x ⋄ y = x`). -/
theorem no_first_proj_in_SBWI (t0 : BTerm) :
    ¬ BConv basisSBWI (t0 ⋄ vx ⋄ vy) vx := by
  intro h
  have heq := evalM2_bconv rfl rfl rfl (fun n => match n with | 0 => 1 | _ => 0) h
  simp [evalM2] at heq

/-- **`M2` Impossibility of Tag Dispatch in `{S, B, W, I}`**:
behind Law 3 (`M2`, even with `Θ` and `tower2`), no evaluator `E` and tags `t0, t1` can
dispatch between `vx` and `vy`. -/
theorem no_tag_dispatch_in_SBWI (E t0 t1 : BTerm) :
    ¬ (BConv basisSBWI (E ⋄ t0 ⋄ vx ⋄ vy) vx ∧ BConv basisSBWI (E ⋄ t1 ⋄ vx ⋄ vy) vy) := by
  rintro ⟨h0, _⟩
  exact no_first_proj_in_SBWI (E ⋄ t0) h0

/-- **`M2` Impossibility of 5-Handler Church AST Destructors in `{S, B, W, I}`**:
no `{S, B, W, I}` term `q` can select ANY non-final handler (`v0, v1, v2`, or `v3`) out of
5 handlers `(v0, v1, v2, v3, v4)`. Hence wire-swap symmetry (`+C`, breaking `M2`) is the exact
threshold for `K`-free Church AST destructors and metacircular self-interpretation. -/
theorem no_ast_destructor_in_SBWI (q : BTerm) :
    ¬ BConv basisSBWI (q ⋄ .var 0 ⋄ .var 1 ⋄ .var 2 ⋄ .var 3 ⋄ .var 4) (.var 0) ∧
    ¬ BConv basisSBWI (q ⋄ .var 0 ⋄ .var 1 ⋄ .var 2 ⋄ .var 3 ⋄ .var 4) (.var 1) ∧
    ¬ BConv basisSBWI (q ⋄ .var 0 ⋄ .var 1 ⋄ .var 2 ⋄ .var 3 ⋄ .var 4) (.var 2) ∧
    ¬ BConv basisSBWI (q ⋄ .var 0 ⋄ .var 1 ⋄ .var 2 ⋄ .var 3 ⋄ .var 4) (.var 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have heq := evalM2_bconv rfl rfl rfl (fun n => match n with | 0 => 1 | _ => 0) h
    simp [evalM2] at heq
  · intro h
    have heq := evalM2_bconv rfl rfl rfl (fun n => match n with | 1 => 1 | _ => 0) h
    simp [evalM2] at heq
  · intro h
    have heq := evalM2_bconv rfl rfl rfl (fun n => match n with | 2 => 1 | _ => 0) h
    simp [evalM2] at heq
  · intro h
    have heq := evalM2_bconv rfl rfl rfl (fun n => match n with | 3 => 1 | _ => 0) h
    simp [evalM2] at heq

/-! ## Part 3: `K`-Free Non-Quotability (`no_quote` Without `K`!) -/

/-- `cB ⋄ cI ⋄ cI` is a closed `{S, B, I}` term (and `{S, B, C, I}` term). -/
def BII : BTerm := cB ⋄ cI ⋄ cI

theorem BII_inBasis_SBI : InBasis basisSBI BII := ⟨⟨rfl, rfl⟩, rfl⟩
theorem BII_inBasis_SBCI : InBasis basisSBCI BII := ⟨⟨rfl, rfl⟩, rfl⟩
theorem I_inBasis_SBI : InBasis basisSBI cI := rfl
theorem I_inBasis_SBCI : InBasis basisSBCI cI := rfl

/-- `BII` and `cI` are syntactically distinct `BStep`-normal forms in ANY basis `bs`. -/
theorem BII_ne_I : BII ≠ cI := by decide
theorem I_bnormal (bs : Basis) : ∀ u, ¬ BStep bs cI u := by intro u h; cases h
theorem BII_bnormal (bs : Basis) : ∀ u, ¬ BStep bs BII u := by
  intro u h
  cases h with
  | appL _ h1 =>
    cases h1 with
    | appL _ h2 => cases h2
    | appR _ h2 => cases h2
  | appR _ h1 => cases h1

/-- **`K`-free extensional collision**: `trBTerm (cB ⋄ cI ⋄ cI) →* lamI = trBTerm cI`,
mirroring `S K S =_β I =_β S K K` (`Ski.Quote`) without any `K`! -/
theorem trBTerm_BII_steps_I : LSteps (trBTerm BII) (trBTerm cI) :=
  (lnf_sound (k := 20) (by decide +kernel)).1

/-- **General `K`-free non-quotability for `{S, B, I}`**:
no term `Q` can quote live `{S, B, I}` terms into any encoding `enc` whose values on the two
distinct normal forms `cB ⋄ cI ⋄ cI` and `cI` have non-β-convertible λ-translations. -/
theorem no_quote_SBI_general (enc : BTerm → BTerm)
    (hsep : ¬ LConv (trBTerm (enc BII)) (trBTerm (enc cI))) :
    ¬ ∃ Q : BTerm, ∀ M, InBasis basisSBI M → BConv basisSBI (Q ⋄ M) (enc M) := by
  rintro ⟨Q, hQ⟩
  have h1 : LConv (trBTerm (Q ⋄ BII)) (trBTerm (enc BII)) := trBTerm_bconv (hQ BII BII_inBasis_SBI)
  have h2 : LConv (trBTerm (Q ⋄ cI)) (trBTerm (enc cI)) := trBTerm_bconv (hQ cI I_inBasis_SBI)
  have h3 : LConv (trBTerm (Q ⋄ BII)) (trBTerm (Q ⋄ cI)) :=
    LConv.app (LConv.refl _) (LConv.of_steps trBTerm_BII_steps_I)
  exact hsep (h1.symm.trans (h3.trans h2))

/-- **General `K`-free non-quotability for `{S, B, C, I}`**:
even with full `λI`-completeness (`{S, B, C, I}`), live quotation is impossible without `K`
(or a non-extensional intensional primitive like `F`). -/
theorem no_quote_SBCI_general (enc : BTerm → BTerm)
    (hsep : ¬ LConv (trBTerm (enc BII)) (trBTerm (enc cI))) :
    ¬ ∃ Q : BTerm, ∀ M, InBasis basisSBCI M → BConv basisSBCI (Q ⋄ M) (enc M) := by
  rintro ⟨Q, hQ⟩
  have h1 : LConv (trBTerm (Q ⋄ BII)) (trBTerm (enc BII)) := trBTerm_bconv (hQ BII BII_inBasis_SBCI)
  have h2 : LConv (trBTerm (Q ⋄ cI)) (trBTerm (enc cI)) := trBTerm_bconv (hQ cI I_inBasis_SBCI)
  have h3 : LConv (trBTerm (Q ⋄ BII)) (trBTerm (Q ⋄ cI)) :=
    LConv.app (LConv.refl _) (LConv.of_steps trBTerm_BII_steps_I)
  exact hsep (h1.symm.trans (h3.trans h2))

/-- `quoteSBCI BII` and `quoteSBCI cI` are NOT β-convertible in `Lam`!
Proof: feed them a 5-handler `size`-style separator `[lamI, lamI, lamI, lamI, lamS]`, or
simply evaluate both to β-normal form via `lnf_sound`! -/
theorem quoteSBCI_BII_not_conv_I : ¬ LConv (quoteSBCI BII) (quoteSBCI cI) := by
  intro hc
  -- Feed `[lamI, lamI, lamI, lamI, lamB]`? Even simpler: normalize `quoteSBCI BII` and `quoteSBCI cI` directly!
  -- Actually, applying to `[lamI, lamI, lamI, lamI, lamS]` keeps the β-normal forms tiny!
  -- Wait: `quoteSBCI cI` applied to `[lamI, lamI, lamI, lamI, lamS]` →* `lamI`,
  -- while `quoteSBCI BII` applied to `[lamI, lamI, lamI, lamI, lamS]` →* `lamS (lamS lamI lamI) lamI`!
  have hhc : LConv (lapps (quoteSBCI BII) [lamI, lamI, lamI, lamI, lamS])
                   (lapps (quoteSBCI cI)  [lamI, lamI, lamI, lamI, lamS]) :=
    LConv.app (LConv.app (LConv.app (LConv.app (LConv.app hc (LConv.refl _))
      (LConv.refl _)) (LConv.refl _)) (LConv.refl _)) (LConv.refl _)
  have hBII := lnf_sound (k := 200) (t := lapps (quoteSBCI BII) [lamI, lamI, lamI, lamI, lamS])
    (u := .lam (.app (.app (.var 0) (.var 0)) (.var 0))) (by decide +kernel)
  have hI := lnf_sound (k := 40) (t := lapps (quoteSBCI cI) [lamI, lamI, lamI, lamI, lamS])
    (u := lamI) (by decide +kernel)
  have hconv_nf : LConv (.lam (.app (.app (.var 0) (.var 0)) (.var 0))) lamI :=
    (LConv.of_steps hBII.1).symm.trans (hhc.trans (LConv.of_steps hI.1))
  have heq := hconv_nf.normal_eq hBII.2 hI.2
  cases heq

/-- **`K`-free non-quotability of `quoteSBCI` in $\lambda I$**:
while `evalSBCI` self-interprets `quoteSBCI M` back to `trBTerm M` with zero `K`, NO $\lambda$-term
`Q` (not even with `K`, and in particular no `IsLamI` or `{S, B, C, I}` term!) can invert
`evalSBCI` by quoting live terms (`Q (trBTerm M) =_β quoteSBCI M`). -/
theorem no_quote_lamI_quoteSBCI :
    ¬ ∃ Q : Lam, ∀ M, InBasis basisSBCI M → LConv (.app Q (trBTerm M)) (quoteSBCI M) := by
  rintro ⟨Q, hQ⟩
  have h1 : LConv (.app Q (trBTerm BII)) (quoteSBCI BII) := hQ BII BII_inBasis_SBCI
  have h2 : LConv (.app Q (trBTerm cI)) (quoteSBCI cI) := hQ cI I_inBasis_SBCI
  have h3 : LConv (.app Q (trBTerm BII)) (.app Q (trBTerm cI)) :=
    LConv.app (LConv.refl _) (LConv.of_steps trBTerm_BII_steps_I)
  exact quoteSBCI_BII_not_conv_I (h1.symm.trans (h3.trans h2))

/-- Combined summary theorem of `Ski.CubeReify`. -/
theorem cubeReify_summary :
    -- 1. `{S, B, C, I}` λI-completeness
    (∀ t, Closed t → IsLamI t → ∃ e, Gen BasisSBCI e ∧ LConv e t) ∧
    -- 2. Zero-K metacircular self-interpreter in λI, `{S, B, C, I}`, and `X22`
    (Closed evalSBCI ∧ IsLamI evalSBCI ∧
     (∀ M, InBasis basisSBCI M → Closed (quoteSBCI M) ∧ IsLamI (quoteSBCI M) ∧
       LSteps (.app evalSBCI (quoteSBCI M)) (trBTerm M)) ∧
     (∃ evalComb : BTerm, InBasis basisSBCI evalComb ∧
       ∀ M, InBasis basisSBCI M → LConv (.app (trBTerm evalComb) (quoteSBCI M)) (trBTerm M)) ∧
     (∃ e : Lam, Gen (· = lamX22) e ∧
       ∀ M, InBasis basisSBCI M → LConv (.app e (quoteSBCI M)) (trBTerm M))) ∧
    -- 3. `M2` impossibility of tag dispatch in `{S, B, W, I}`
    (∀ E t0 t1, ¬ (BConv basisSBWI (E ⋄ t0 ⋄ vx ⋄ vy) vx ∧ BConv basisSBWI (E ⋄ t1 ⋄ vx ⋄ vy) vy)) ∧
    -- 4. `K`-free non-quotability
    (¬ ∃ Q : Lam, ∀ M, InBasis basisSBCI M → LConv (.app Q (trBTerm M)) (quoteSBCI M)) :=
  ⟨fun _ hcl hi => lamI_complete_SBCI hcl hi,
   ⟨evalSBCI_closed_lamI.1, evalSBCI_closed_lamI.2,
    fun _ hM => ⟨(quoteSBCI_closed_lamI hM).1, (quoteSBCI_closed_lamI hM).2, evalSBCI_spec hM⟩,
    evalComb_SBCI_exists, evalX22_exists⟩,
   no_tag_dispatch_in_SBWI,
   no_quote_lamI_quoteSBCI⟩

end CubeReify
