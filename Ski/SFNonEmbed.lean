import Ski.QuoteTwo
import Ski.SFBasis
import Ski.Conv

/-!
# Strict Intensional Separation of `{S, F}` Over `SKI`: Sound Simulation `trSKI`, `no_F_in_SKI`, & Structural Pattern Matching (`caseSF` / `matchSF`)

Connecting `Ski/Basic.lean` (`SKI`), `Ski/QuoteTwo.lean` (`no_quote_pair_of_separated`),
`Ski/SFReify.lean`, `Ski/SFConfluence.lean`, and `Ski/SFBasis.lean`, this module establishes the
strict asymmetry between extensional `SKI` and Barry Jay's intensional `{S, F}` calculus, all
strictly constructive (`{propext, Quot.sound}` only, zero `Classical.choice`, zero `native_decide`).
See also Barry Jay's Coq formalization of SF-calculus (`https://github.com/Barry-Jay/SF`):

## Part 1 — Sound Simulation `SKI → {S, F}` (`trSKI`)
- `trSKI : Term → SFTerm` (`S ↦ .S`, `K ↦ K_sf`, `I ↦ I_sf`, `a ⬝ b ↦ trSKI a ⋆ trSKI b`).
- **`trSKI_wstep`** & **`trSKI_wsteps`**: `WSteps t u → SFSteps (trSKI t) (trSKI u)`.
- **`trSKI_conv`**: `Conv.Convertible t u → SFConv (trSKI t) (trSKI u)`.

## Part 2 — Strict Non-Embeddability `{S, F} ↛ SKI` (`no_F_in_SKI`, `no_size_in_SKI`)
- **`no_disc_SKS_SKK_in_SKI`**: for ANY closed `SKI` term `D : Term` and ANY two `SKI` terms
  `r₁, r₂` whose λ-translations have distinct β-normal forms (`n₁ ≠ n₂`),
  `¬ (Convertible (D ⬝ (S ⬝ K ⬝ S)) r₁ ∧ Convertible (D ⬝ (S ⬝ K ⬝ K)) r₂)`.
- **`no_disc_SKS_I_in_SKI`**: the same indistinguishability for the two normal `SKI` terms
  `S ⬝ K ⬝ S` (3 leaves) and `I` (1 leaf).
- **`no_right_destructor_in_SKI`**: no closed `SKI` term `R` extracts the right child of even
  the two normal compounds `S ⬝ K ⬝ S` and `S ⬝ K ⬝ K` (contrasting with `SFBasis.rightSF`).
- **`no_F_in_SKI`**: no closed `SKI` term `F_ski` satisfies the `{S, F}` factorization rules on
  `SKI` normal forms (`S, K` and factorable compounds `S ⬝ x`, `S ⬝ x ⬝ y`, `K ⬝ x`).
- **`no_size_in_SKI`**: no closed `SKI` term `Sz` computes syntactic leaf count `skiSize` as a
  Church numeral on normal `SKI` terms (distinguishing `I` [1 leaf] from `S ⬝ K ⬝ S` [3 leaves],
  contrasting with `SFBasis.sizeSF`).

## Part 3 — Structural Pattern-Matching Combinators in `{S, F}` (`caseSF`, `matchSF`)
- **`caseSF`** (`caseSF ⋆ M ⋆ bS ⋆ bF ⋆ bApp`): exact 3-way structural pattern matching on `{S, F}`
  terms (`caseSF_S`, `caseSF_F`, `caseSF_comp`, zero axioms!).
- **`matchSF`** (`matchSF ⋆ pat ⋆ M ⋆ onMatch ⋆ onFail := eqSF ⋆ pat ⋆ M ⋆ onMatch ⋆ onFail`):
  exact equality-guarded pattern matching on all normal `{S, F}` terms (`matchSF_eq`, `matchSF_ne`).
-/

namespace SFNonEmbed
open Term Lam Conv SFReify SFConfluence SFBasis

/-! ## Part 1: Sound Simulation `SKI → {S, F}` (`trSKI`) -/

section Part1Embedding

/-- Translation of closed `SKI` terms into Jay's `{S, F}` calculus. -/
def trSKI : Term → SFTerm
  | .S => .S
  | .K => K_sf
  | .I => I_sf
  | .app f a => trSKI f ⋆ trSKI a

theorem trSKI_wstep {t u : Term} (h : WStep t u) : SFSteps (trSKI t) (trSKI u) := by
  induction h with
  | S x y z =>
    exact .single (.S (trSKI x) (trSKI y) (trSKI z))
  | K x y =>
    exact K_sf_steps (trSKI x) (trSKI y)
  | I x =>
    exact I_sf_steps (trSKI x)
  | left a _ ih =>
    exact SFSteps.appL (trSKI a) ih
  | right f _ ih =>
    exact SFSteps.appR (trSKI f) ih

theorem trSKI_wsteps {t u : Term} (h : WSteps t u) : SFSteps (trSKI t) (trSKI u) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact (trSKI_wstep hs).trans ih

/-- Full equational simulation of `SKI` convertibility inside Jay's `{S, F}` calculus. -/
theorem trSKI_conv {t u : Term} (h : Convertible t u) : SFConv (trSKI t) (trSKI u) := by
  induction h with
  | refl => exact .refl _
  | fwd hs _ ih => exact (sfconv_of_sfsteps (trSKI_wstep hs)).trans ih
  | bwd hs _ ih => exact (sfconv_of_sfsteps (trSKI_wstep hs)).symm.trans ih

end Part1Embedding

/-! ## Part 2: Strict Non-Embeddability `{S, F} ↛ SKI` (`no_F_in_SKI`, `no_size_in_SKI`) -/

section Part2NonEmbed

/-- Helper: if `Convertible t r` in `SKI` and `LSteps (tr r) n` with `LNormal n`, then
`LSteps (tr t) n` (via `conv_iff_join`, `tr_wsteps`, and `lsteps_confluent`). -/
theorem lsteps_tr_of_conv_normal {t r : Term} {n : Lam}
    (hc : Convertible t r) (hn : LSteps (tr r) n) (wn : LNormal n) :
    LSteps (tr t) n := by
  obtain ⟨w, htw, hrw⟩ := conv_iff_join.mp hc
  have h1 : LSteps (tr t) (tr w) := tr_wsteps htw
  have h2 : LSteps (tr r) (tr w) := tr_wsteps hrw
  obtain ⟨v, hv1, hv2⟩ := lsteps_confluent hn h2
  have ev : v = n := wn.steps_eq hv1
  rw [ev] at hv2
  exact h1.trans hv2

/-- **Equational Indistinguishability of `S K S` and `S K K` in `SKI`**:
no closed `SKI` term `D` maps the two normal forms `S ⬝ K ⬝ S` and `S ⬝ K ⬝ K` to two terms
whose λ-translations have distinct β-normal forms. -/
theorem no_disc_SKS_SKK_in_SKI {r₁ r₂ : Term} {n₁ n₂ : Lam}
    (h₁ : LSteps (tr r₁) n₁) (w₁ : LNormal n₁)
    (h₂ : LSteps (tr r₂) n₂) (w₂ : LNormal n₂) (hne : n₁ ≠ n₂) :
    ¬ ∃ D : Term, Convertible (D ⬝ (.S ⬝ .K ⬝ .S)) r₁ ∧ Convertible (D ⬝ (.S ⬝ .K ⬝ .K)) r₂ := by
  rintro ⟨D, hS, hK⟩
  have z₁ : LSteps (tr (D ⬝ (.S ⬝ .K ⬝ .S))) (Lam.app (tr D) (Lam.lam (Lam.var 0))) :=
    LSteps.appR (tr D) (tr_SK .S)
  have z₂ : LSteps (tr (D ⬝ (.S ⬝ .K ⬝ .K))) (Lam.app (tr D) (Lam.lam (Lam.var 0))) :=
    LSteps.appR (tr D) (tr_SK .K)
  have q₁ : LSteps (tr (D ⬝ (.S ⬝ .K ⬝ .S))) n₁ := lsteps_tr_of_conv_normal hS h₁ w₁
  have q₂ : LSteps (tr (D ⬝ (.S ⬝ .K ⬝ .K))) n₂ := lsteps_tr_of_conv_normal hK h₂ w₂
  obtain ⟨v₁, a₁, b₁⟩ := lsteps_confluent q₁ z₁
  obtain ⟨v₂, a₂, b₂⟩ := lsteps_confluent q₂ z₂
  rw [w₁.steps_eq a₁] at b₁
  rw [w₂.steps_eq a₂] at b₂
  exact hne (normal_unique b₁ b₂ w₁ w₂)

/-- **Equational Indistinguishability of `S K S` (3 leaves) and `I` (1 leaf) in `SKI`**:
no closed `SKI` term `D` maps the two normal forms `S ⬝ K ⬝ S` and `I` to two terms whose
λ-translations have distinct β-normal forms. -/
theorem no_disc_SKS_I_in_SKI {r₁ r₂ : Term} {n₁ n₂ : Lam}
    (h₁ : LSteps (tr r₁) n₁) (w₁ : LNormal n₁)
    (h₂ : LSteps (tr r₂) n₂) (w₂ : LNormal n₂) (hne : n₁ ≠ n₂) :
    ¬ ∃ D : Term, Convertible (D ⬝ (.S ⬝ .K ⬝ .S)) r₁ ∧ Convertible (D ⬝ .I) r₂ := by
  rintro ⟨D, hS, hI⟩
  have z₁ : LSteps (tr (D ⬝ (.S ⬝ .K ⬝ .S))) (Lam.app (tr D) (Lam.lam (Lam.var 0))) :=
    LSteps.appR (tr D) (tr_SK .S)
  have q₁ : LSteps (tr (D ⬝ (.S ⬝ .K ⬝ .S))) n₁ := lsteps_tr_of_conv_normal hS h₁ w₁
  have q₂ : LSteps (Lam.app (tr D) (Lam.lam (Lam.var 0))) n₂ := lsteps_tr_of_conv_normal hI h₂ w₂
  obtain ⟨v₁, a₁, b₁⟩ := lsteps_confluent q₁ z₁
  rw [w₁.steps_eq a₁] at b₁
  exact hne (normal_unique b₁ q₂ w₁ w₂)

/-- Helper: `tr .S` and `tr .K` are distinct β-normal forms. -/
theorem tr_S_normal : LNormal (tr .S) := by
  unfold tr; intro u h
  cases h with
  | lam h => cases h with
    | lam h => cases h with
      | lam h => cases h with
        | appL _ h => cases h with
          | appL _ h => cases h
          | appR _ h => cases h
        | appR _ h => cases h with
          | appL _ h => cases h
          | appR _ h => cases h

theorem tr_K_normal : LNormal (tr .K) := by
  unfold tr; intro u h
  cases h with
  | lam h => cases h with
    | lam h => cases h

theorem tr_S_ne_tr_K : tr .S ≠ tr .K := by decide

/-- **No Right Destructor in `SKI` (`no_right_destructor_in_SKI`)**:
no closed `SKI` term `R` extracts the right child of even the two normal compounds
`S ⬝ K ⬝ S` and `S ⬝ K ⬝ K` (contrasting with `SFBasis.rightSF`). -/
theorem no_right_destructor_in_SKI :
    ¬ ∃ R : Term, Convertible (R ⬝ (.S ⬝ .K ⬝ .S)) .S ∧ Convertible (R ⬝ (.S ⬝ .K ⬝ .K)) .K :=
  no_disc_SKS_SKK_in_SKI (.refl _) tr_S_normal (.refl _) tr_K_normal tr_S_ne_tr_K

/-- **Strict Non-Embeddability of `{S, F}` into `SKI` (`no_F_in_SKI`)**:
no closed `SKI` term `F_ski` satisfies the `{S, F}` factorization rules on `SKI` normal forms
(even just on `S, K` and factorable compounds `S ⬝ x`, `S ⬝ x ⬝ y`, `K ⬝ x`). -/
theorem no_F_in_SKI :
    ¬ ∃ F_ski : Term,
      (∀ y z, Convertible (F_ski ⬝ .S ⬝ y ⬝ z) y) ∧
      (∀ y z, Convertible (F_ski ⬝ .K ⬝ y ⬝ z) y) ∧
      (∀ u v y z, (u = .S ∨ u = .K ∨ ∃ a, u = .S ⬝ a) →
        Convertible (F_ski ⬝ (u ⬝ v) ⬝ y ⬝ z) (z ⬝ u ⬝ v)) := by
  rintro ⟨F_ski, _, _, hcomp⟩
  let D : Term := .S ⬝ (.S ⬝ (.S ⬝ (.K ⬝ F_ski) ⬝ .I) ⬝ (.K ⬝ .I)) ⬝ (.K ⬝ (.K ⬝ .I))
  have hD : ∀ t : Term, WSteps (D ⬝ t) (F_ski ⬝ t ⬝ .I ⬝ (.K ⬝ .I)) := fun t =>
    WSteps.step (.S _ _ t)
      (WSteps.app
        (WSteps.step (.S _ _ t)
          (WSteps.app
            (WSteps.step (.S _ _ t)
              (WSteps.app (WSteps.single (.K F_ski t)) (WSteps.single (.I t))))
            (WSteps.single (.K .I t))))
        (WSteps.single (.K (.K ⬝ .I) t)))
  have hS : Convertible (D ⬝ (.S ⬝ .K ⬝ .S)) .S := by
    have h1 : Convertible (D ⬝ (.S ⬝ .K ⬝ .S)) (F_ski ⬝ (.S ⬝ .K ⬝ .S) ⬝ .I ⬝ (.K ⬝ .I)) :=
      Convertible.of_wsteps (hD (.S ⬝ .K ⬝ .S))
    have h2 : Convertible (F_ski ⬝ (.S ⬝ .K ⬝ .S) ⬝ .I ⬝ (.K ⬝ .I)) ((.K ⬝ .I) ⬝ (.S ⬝ .K) ⬝ .S) :=
      hcomp (.S ⬝ .K) .S .I (.K ⬝ .I) (.inr (.inr ⟨.K, rfl⟩))
    have h3 : WSteps ((.K ⬝ .I) ⬝ (.S ⬝ .K) ⬝ .S) .S :=
      (WSteps.left .S (WSteps.single (.K .I (.S ⬝ .K)))).trans (WSteps.single (.I .S))
    exact h1.trans (h2.trans (Convertible.of_wsteps h3))
  have hK : Convertible (D ⬝ (.S ⬝ .K ⬝ .K)) .K := by
    have h1 : Convertible (D ⬝ (.S ⬝ .K ⬝ .K)) (F_ski ⬝ (.S ⬝ .K ⬝ .K) ⬝ .I ⬝ (.K ⬝ .I)) :=
      Convertible.of_wsteps (hD (.S ⬝ .K ⬝ .K))
    have h2 : Convertible (F_ski ⬝ (.S ⬝ .K ⬝ .K) ⬝ .I ⬝ (.K ⬝ .I)) ((.K ⬝ .I) ⬝ (.S ⬝ .K) ⬝ .K) :=
      hcomp (.S ⬝ .K) .K .I (.K ⬝ .I) (.inr (.inr ⟨.K, rfl⟩))
    have h3 : WSteps ((.K ⬝ .I) ⬝ (.S ⬝ .K) ⬝ .K) .K :=
      (WSteps.left .K (WSteps.single (.K .I (.S ⬝ .K)))).trans (WSteps.single (.I .K))
    exact h1.trans (h2.trans (Convertible.of_wsteps h3))
  exact no_right_destructor_in_SKI ⟨D, hS, hK⟩

/-- Iterated application `iterSki f n x` in `SKI`. -/
def iterSki (f : Term) : Nat → Term → Term
  | 0, x => x
  | n + 1, x => f ⬝ iterSki f n x

/-- Leaf count of an `SKI` term. -/
def skiSize : Term → Nat
  | .S => 1
  | .K => 1
  | .I => 1
  | .app f a => skiSize f + skiSize a

/-- `tr (iterSki .S 3 .K)` and `tr (iterSki .S 1 .K)` have distinct β-normal forms. -/
theorem size3_vs_size1_sep :
    (match lnf 100 (tr (iterSki .S 3 .K)), lnf 100 (tr (iterSki .S 1 .K)) with
    | some a, some b => a != b
    | _, _ => false) = true := by decide +kernel

/-- **No Live Syntactic Size Function in `SKI` (`no_size_in_SKI`)**:
no closed `SKI` term `Sz` computes leaf count `skiSize M` as a Church numeral on all weak-normal
`SKI` terms `M` (since `I` has 1 leaf while `S ⬝ K ⬝ S` has 3 leaves, yet both are normal and
indistinguishable in `SKI`; contrasts directly with `SFBasis.sizeSF_spec`). -/
theorem no_size_in_SKI :
    ¬ ∃ Sz : Term, ∀ M f x, (∀ u, ¬ WStep M u) →
      Convertible (Sz ⬝ M ⬝ f ⬝ x) (iterSki f (skiSize M) x) := by
  rintro ⟨Sz, hSz⟩
  have hI_norm : ∀ u, ¬ WStep .I u := fun _ h => by cases h
  -- `D := S ⬝ (S ⬝ (K ⬝ Sz) ⬝ I) ⬝ (K ⬝ S)` applied to `K`? Even simpler:
  -- `D ⬝ M →* Sz ⬝ M ⬝ S ⬝ K`!
  let D : Term := .S ⬝ (.S ⬝ (.S ⬝ (.K ⬝ Sz) ⬝ .I) ⬝ (.K ⬝ .S)) ⬝ (.K ⬝ .K)
  have hD : ∀ M : Term, WSteps (D ⬝ M) (Sz ⬝ M ⬝ .S ⬝ .K) := fun M =>
    WSteps.step (.S _ _ M)
      (WSteps.app
        (WSteps.step (.S _ _ M)
          (WSteps.app
            (WSteps.step (.S _ _ M)
              (WSteps.app (WSteps.single (.K Sz M)) (WSteps.single (.I M))))
            (WSteps.single (.K .S M))))
        (WSteps.single (.K .K M)))
  have h3 : Convertible (D ⬝ (.S ⬝ .K ⬝ .S)) (iterSki .S 3 .K) :=
    (Convertible.of_wsteps (hD (.S ⬝ .K ⬝ .S))).trans (hSz (.S ⬝ .K ⬝ .S) .S .K SKS_normal)
  have h1 : Convertible (D ⬝ .I) (iterSki .S 1 .K) :=
    (Convertible.of_wsteps (hD .I)).trans (hSz .I .S .K hI_norm)
  have hsep := size3_vs_size1_sep
  cases e3 : lnf 100 (tr (iterSki .S 3 .K)) with
  | none => rw [e3] at hsep; cases hsep
  | some n3 =>
    cases e1 : lnf 100 (tr (iterSki .S 1 .K)) with
    | none => rw [e3, e1] at hsep; cases hsep
    | some n1 =>
      rw [e3, e1] at hsep
      have hne : n3 ≠ n1 := fun hab => by rw [hab] at hsep; simp at hsep
      obtain ⟨hl3, wn3⟩ := lnf_sound e3
      obtain ⟨hl1, wn1⟩ := lnf_sound e1
      exact no_disc_SKS_I_in_SKI hl3 wn3 hl1 wn1 hne ⟨D, h3, h1⟩

end Part2NonEmbed

/-! ## Part 3: Structural Pattern-Matching Combinators in `{S, F}` (`caseSF`, `matchSF`) -/

section Part3PatternMatching

/-- 3-way structural pattern-matching combinator in `{S, F}`:
`caseSF ⋆ M ⋆ bS ⋆ bF ⋆ bApp →* F ⋆ M ⋆ (isS_atom ⋆ M ⋆ bS ⋆ bF) ⋆ bApp`. -/
def caseSF : SFTerm :=
  .S ⋆ (B_sf ⋆ B_sf ⋆ (B_sf ⋆ B_sf ⋆ .F)) ⋆ isS_atom

theorem caseSF_steps (M bS bF bApp : SFTerm) :
    SFSteps (caseSF ⋆ M ⋆ bS ⋆ bF ⋆ bApp) (.F ⋆ M ⋆ (isS_atom ⋆ M ⋆ bS ⋆ bF) ⋆ bApp) := by
  have h1 : SFSteps (caseSF ⋆ M)
      ((B_sf ⋆ B_sf ⋆ (B_sf ⋆ B_sf ⋆ .F) ⋆ M) ⋆ (isS_atom ⋆ M)) :=
    .single (.S (B_sf ⋆ B_sf ⋆ (B_sf ⋆ B_sf ⋆ .F)) isS_atom M)
  have h2 : SFSteps (B_sf ⋆ B_sf ⋆ (B_sf ⋆ B_sf ⋆ .F) ⋆ M)
      (B_sf ⋆ (B_sf ⋆ B_sf ⋆ .F ⋆ M)) :=
    B_sf_steps B_sf (B_sf ⋆ B_sf ⋆ .F) M
  have h3 : SFSteps (B_sf ⋆ B_sf ⋆ .F ⋆ M) (B_sf ⋆ (.F ⋆ M)) :=
    B_sf_steps B_sf .F M
  have h123 : SFSteps (caseSF ⋆ M) (B_sf ⋆ (B_sf ⋆ (.F ⋆ M)) ⋆ (isS_atom ⋆ M)) :=
    h1.trans (SFSteps.appL (isS_atom ⋆ M) (h2.trans (SFSteps.appR B_sf h3)))
  have h4 : SFSteps (B_sf ⋆ (B_sf ⋆ (.F ⋆ M)) ⋆ (isS_atom ⋆ M) ⋆ bS)
      (B_sf ⋆ (.F ⋆ M) ⋆ (isS_atom ⋆ M ⋆ bS)) :=
    B_sf_steps (B_sf ⋆ (.F ⋆ M)) (isS_atom ⋆ M) bS
  have h5 : SFSteps (B_sf ⋆ (.F ⋆ M) ⋆ (isS_atom ⋆ M ⋆ bS) ⋆ bF)
      (.F ⋆ M ⋆ (isS_atom ⋆ M ⋆ bS ⋆ bF)) :=
    B_sf_steps (.F ⋆ M) (isS_atom ⋆ M ⋆ bS) bF
  have hbS := (SFSteps.appL bS h123).trans h4
  have hbF := (SFSteps.appL bF hbS).trans h5
  exact SFSteps.appL bApp hbF

theorem caseSF_S (bS bF bApp : SFTerm) :
    SFSteps (caseSF ⋆ .S ⋆ bS ⋆ bF ⋆ bApp) bS :=
  ((caseSF_steps .S bS bF bApp).trans (.single (.F_atom _ bApp .S))).trans
    ((SFSteps.appL bF (SFSteps.appL bS isS_atom_S)).trans (trueSF_steps bS bF))

theorem caseSF_F (bS bF bApp : SFTerm) :
    SFSteps (caseSF ⋆ .F ⋆ bS ⋆ bF ⋆ bApp) bF :=
  ((caseSF_steps .F bS bF bApp).trans (.single (.F_atom _ bApp .F))).trans
    ((SFSteps.appL bF (SFSteps.appL bS isS_atom_F)).trans (falseSF_steps bS bF))

theorem caseSF_comp {u v : SFTerm} (hc : SFCompound u v) (bS bF bApp : SFTerm) :
    SFSteps (caseSF ⋆ (u ⋆ v) ⋆ bS ⋆ bF ⋆ bApp) (bApp ⋆ u ⋆ v) :=
  (caseSF_steps (u ⋆ v) bS bF bApp).trans (.single (.F_comp _ bApp hc))

/-- Exact equality-guarded pattern-matching combinator in `{S, F}`:
`matchSF ⋆ pat ⋆ M ⋆ onMatch ⋆ onFail` reduces to `onMatch` if `M = pat` and `onFail` if `M ≠ pat`
for all normal `pat, M`. -/
def matchSF : SFTerm := eqSF

theorem matchSF_eq {pat : SFTerm} (hpat : SFNorm pat) (onMatch onFail : SFTerm) :
    SFSteps (matchSF ⋆ pat ⋆ pat ⋆ onMatch ⋆ onFail) onMatch := by
  have h := eqSF_spec hpat hpat
  simp only [↓reduceIte] at h
  exact (SFSteps.appL onFail (SFSteps.appL onMatch h)).trans (trueSF_steps onMatch onFail)

theorem matchSF_ne {pat M : SFTerm} (hpat : SFNorm pat) (hM : SFNorm M) (hne : pat ≠ M)
    (onMatch onFail : SFTerm) :
    SFSteps (matchSF ⋆ pat ⋆ M ⋆ onMatch ⋆ onFail) onFail := by
  have h := eqSF_spec hpat hM
  simp only [hne, ↓reduceIte] at h
  exact (SFSteps.appL onFail (SFSteps.appL onMatch h)).trans (falseSF_steps onMatch onFail)

/-- Combined summary theorem of `Ski.SFNonEmbed`. -/
theorem sfNonEmbed_summary :
    -- 1. Sound simulation `SKI → {S, F}`
    ((∀ t u, WSteps t u → SFSteps (trSKI t) (trSKI u)) ∧
     (∀ t u, Convertible t u → SFConv (trSKI t) (trSKI u))) ∧
    -- 2. Strict non-embeddability `{S, F} ↛ SKI`
    ((¬ ∃ F_ski : Term,
        (∀ y z, Convertible (F_ski ⬝ .S ⬝ y ⬝ z) y) ∧
        (∀ y z, Convertible (F_ski ⬝ .K ⬝ y ⬝ z) y) ∧
        (∀ u v y z, (u = .S ∨ u = .K ∨ ∃ a, u = .S ⬝ a) →
          Convertible (F_ski ⬝ (u ⬝ v) ⬝ y ⬝ z) (z ⬝ u ⬝ v))) ∧
     (¬ ∃ R : Term, Convertible (R ⬝ (.S ⬝ .K ⬝ .S)) .S ∧ Convertible (R ⬝ (.S ⬝ .K ⬝ .K)) .K) ∧
     (¬ ∃ Sz : Term, ∀ M f x, (∀ u, ¬ WStep M u) →
        Convertible (Sz ⬝ M ⬝ f ⬝ x) (iterSki f (skiSize M) x))) ∧
    -- 3. 3-way structural pattern matching (`caseSF`) & equality-guarded `matchSF` in `{S, F}`
    ((∀ bS bF bApp, SFSteps (caseSF ⋆ .S ⋆ bS ⋆ bF ⋆ bApp) bS) ∧
     (∀ bS bF bApp, SFSteps (caseSF ⋆ .F ⋆ bS ⋆ bF ⋆ bApp) bF) ∧
     (∀ u v, SFCompound u v → ∀ bS bF bApp, SFSteps (caseSF ⋆ (u ⋆ v) ⋆ bS ⋆ bF ⋆ bApp) (bApp ⋆ u ⋆ v)) ∧
     (∀ pat, SFNorm pat → ∀ onMatch onFail, SFSteps (matchSF ⋆ pat ⋆ pat ⋆ onMatch ⋆ onFail) onMatch) ∧
     (∀ pat M, SFNorm pat → SFNorm M → pat ≠ M → ∀ onMatch onFail,
        SFSteps (matchSF ⋆ pat ⋆ M ⋆ onMatch ⋆ onFail) onFail)) :=
  ⟨⟨fun _ _ h => trSKI_wsteps h, fun _ _ h => trSKI_conv h⟩,
   ⟨no_F_in_SKI, no_right_destructor_in_SKI, no_size_in_SKI⟩,
   ⟨caseSF_S, caseSF_F, fun _ _ hc => caseSF_comp hc,
    fun _ hp => matchSF_eq hp, fun _ _ hp hM hne => matchSF_ne hp hM hne⟩⟩

end Part3PatternMatching

end SFNonEmbed
