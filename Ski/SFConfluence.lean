import Ski.SFReify

/-!
# Church–Rosser Confluence, Unique Normal Forms, & Equational Non-Extensionality in Jay's `{S, F}` Calculus

Extending `Ski/SFReify.lean` (`SFTerm`, `SFAtom`, `SFCompound`, `SFNorm`, `SFStep`, `SFSteps`),
this module proves full Church–Rosser confluence for Jay's 2-combinator `{S, F}` calculus by
Takahashi's parallel reduction (`SFPar`) and complete development (`sfdev`), and lifts `SFReify`'s
directed results to full equational convertibility `SFConv` — all strictly constructive
(`{propext}` / zero axioms, zero `Classical.choice`, zero `native_decide`).
See also Barry Jay's Coq formalization of SF-calculus (`https://github.com/Barry-Jay/SF`):

## Part 1 — Parallel Reduction (`SFPar`), Complete Development (`sfdev`), & Church–Rosser
- `SFPar`: simultaneous contraction of any subset of `S`, `F_atom`, and `F_comp` redexes.
- `sfCompound_par`: `SFCompound u v` is preserved under `SFPar` (since `S x`, `S x y`, `F x`,
  `F x y` have no root redexes).
- `sfdev`: Takahashi's complete development contracting all present redexes at once.
- **`sfpar_dev`**: triangle property `SFPar t u → SFPar u (sfdev t)` (`{propext}`).
- **`sfpar_diamond`** & **`sfsteps_confluent`**: full Church–Rosser confluence for Jay's `{S, F}`
  calculus (`{propext}`).

## Part 2 — Full Equational `SFConv`, Unique Normal Forms, & Equational Non-Extensionality
- `SFConv`: reflexive-symmetric-transitive closure of `SFStep`.
- **`sfconv_iff_join`**: `SFConv t u ↔ ∃ w, SFSteps t w ∧ SFSteps u w` (`{propext}`).
- **`sfconv_normal_eq`**: unique normal forms `SFNorm M → SFNorm N → SFConv M N → M = N` (`{propext}`).
- **`not_sfconv_true_false`**: `¬ SFConv trueSF falseSF`.
- **`not_sfconv_SKS_SKK`**: `¬ SFConv SKS_sf SKK_sf` alongside `∀ x, SFConv (SKS_sf ⋆ x) (SKK_sf ⋆ x)` —
  proving `S K S` and `S K K` are extensionally equal yet **strictly non-convertible** in `{S, F}`!

## Part 3 — Equational Upgrades for `eqSF` / `quoteSF` & Intensional Diagonalizer / Fixed Points
- **`eqSF_eq_true_iff`** & **`eqSF_eq_false_iff`**: for all `SFNorm M, N`,
  `SFConv (eqSF ⋆ M ⋆ N) trueSF ↔ M = N` and `SFConv (eqSF ⋆ M ⋆ N) falseSF ↔ M ≠ N`.
- **`quoteSF_conv_inj`**: for all `SFNorm M, N`, `SFConv (quoteSF ⋆ M) (quoteSF ⋆ N) → M = N`.
- **`diagQuoteSF_spec`**: explicit Kleene diagonalizer `diagQuoteSF ⋆ M →* astSF (M ⋆ M)` for
  every `SFNorm M`, plus intensional fixed points `selfQuoteSF` (`SFSteps selfQuoteSF (quoteSF ⋆ selfQuoteSF)`)
  and `evalFP_sf` (`SFSteps evalFP_sf (evalSF ⋆ evalFP_sf)`).
-/

namespace SFConfluence
open SFReify

/-! ## Part 1: Parallel Reduction (`SFPar`), Complete Development (`sfdev`), & Church–Rosser -/

/-- Parallel reduction in Jay's `{S, F}` calculus: contract any set of redexes simultaneously. -/
inductive SFPar : SFTerm → SFTerm → Prop
  | S : SFPar .S .S
  | F : SFPar .F .F
  | app {f f' a a' : SFTerm} : SFPar f f' → SFPar a a' → SFPar (f ⋆ a) (f' ⋆ a')
  | redS {x x' y y' z z' : SFTerm} :
      SFPar x x' → SFPar y y' → SFPar z z' →
      SFPar (.S ⋆ x ⋆ y ⋆ z) ((x' ⋆ z') ⋆ (y' ⋆ z'))
  | redF_atom {a y y' z : SFTerm} :
      SFAtom a → SFPar y y' →
      SFPar (.F ⋆ a ⋆ y ⋆ z) y'
  | redF_comp {u u' v v' y z z' : SFTerm} :
      SFCompound u v → SFPar u u' → SFPar v v' → SFPar z z' →
      SFPar (.F ⋆ (u ⋆ v) ⋆ y ⋆ z) (z' ⋆ u' ⋆ v')

theorem SFPar.refl : ∀ t : SFTerm, SFPar t t
  | .S => .S
  | .F => .F
  | .app f a => .app (SFPar.refl f) (SFPar.refl a)

theorem sfpar_of_sfstep {t u : SFTerm} (h : SFStep t u) : SFPar t u := by
  induction h with
  | S x y z => exact .redS (.refl x) (.refl y) (.refl z)
  | F_atom y _ ha => exact .redF_atom ha (.refl y)
  | F_comp _ z hc => exact .redF_comp hc (.refl _) (.refl _) (.refl z)
  | appL a _ ih => exact .app ih (.refl a)
  | appR f _ ih => exact .app (.refl f) ih

theorem sfsteps_of_sfpar {t u : SFTerm} (h : SFPar t u) : SFSteps t u := by
  induction h with
  | S => exact .refl _
  | F => exact .refl _
  | app _ _ ihf iha => exact SFSteps.app ihf iha
  | redS _ _ _ ihx ihy ihz =>
    exact .step (.S _ _ _) (SFSteps.app (SFSteps.app ihx ihz) (SFSteps.app ihy ihz))
  | redF_atom ha _ ihy =>
    exact .step (.F_atom _ _ ha) ihy
  | redF_comp hc _ _ _ ihu ihv ihz =>
    exact .step (.F_comp _ _ hc) (SFSteps.app (SFSteps.app ihz ihu) ihv)

/-! ### Shape Inversion Lemmas for `SFPar` -/

theorem sfpar_S_inv {t : SFTerm} (h : SFPar .S t) : t = .S := by cases h; rfl
theorem sfpar_F_inv {t : SFTerm} (h : SFPar .F t) : t = .F := by cases h; rfl

theorem sfpar_S1_inv {x t : SFTerm} (h : SFPar (.S ⋆ x) t) :
    ∃ x', t = .S ⋆ x' ∧ SFPar x x' := by
  cases h with
  | app hf hx =>
    rw [sfpar_S_inv hf]
    exact ⟨_, rfl, hx⟩

theorem sfpar_F1_inv {x t : SFTerm} (h : SFPar (.F ⋆ x) t) :
    ∃ x', t = .F ⋆ x' ∧ SFPar x x' := by
  cases h with
  | app hf hx =>
    rw [sfpar_F_inv hf]
    exact ⟨_, rfl, hx⟩

theorem sfpar_S2_inv {x y t : SFTerm} (h : SFPar (.S ⋆ x ⋆ y) t) :
    ∃ x' y', t = .S ⋆ x' ⋆ y' ∧ SFPar x x' ∧ SFPar y y' := by
  cases h with
  | app hf hy =>
    obtain ⟨x', rfl, hx⟩ := sfpar_S1_inv hf
    exact ⟨x', _, rfl, hx, hy⟩

theorem sfpar_F2_inv {x y t : SFTerm} (h : SFPar (.F ⋆ x ⋆ y) t) :
    ∃ x' y', t = .F ⋆ x' ⋆ y' ∧ SFPar x x' ∧ SFPar y y' := by
  cases h with
  | app hf hy =>
    obtain ⟨x', rfl, hx⟩ := sfpar_F1_inv hf
    exact ⟨x', _, rfl, hx, hy⟩

/-- `SFCompound u v` is preserved by `SFPar` on its components (no root redex is possible on
`S`, `F`, `S x`, or `F x`). -/
theorem sfCompound_par {u u' v v' : SFTerm} (hc : SFCompound u v)
    (hu : SFPar u u') (_ : SFPar v v') : SFCompound u' v' := by
  cases hc with
  | S1 _ => rw [sfpar_S_inv hu]; exact .S1 v'
  | S2 _ _ =>
    obtain ⟨x', rfl, _⟩ := sfpar_S1_inv hu
    exact .S2 x' v'
  | F1 _ => rw [sfpar_F_inv hu]; exact .F1 v'
  | F2 _ _ =>
    obtain ⟨x', rfl, _⟩ := sfpar_F1_inv hu
    exact .F2 x' v'

/-- Parallel reduction of a factorable compound `u ⋆ v` can only reduce `u` and `v` in parallel. -/
theorem sfpar_comp_inv {u v t : SFTerm} (hc : SFCompound u v) (h : SFPar (u ⋆ v) t) :
    ∃ u' v', t = u' ⋆ v' ∧ SFCompound u' v' ∧ SFPar u u' ∧ SFPar v v' := by
  cases hc with
  | S1 x =>
    obtain ⟨x', rfl, hx⟩ := sfpar_S1_inv h
    exact ⟨.S, x', rfl, .S1 x', .S, hx⟩
  | S2 x y =>
    obtain ⟨x', y', rfl, hx, hy⟩ := sfpar_S2_inv h
    exact ⟨.S ⋆ x', y', rfl, .S2 x' y', .app .S hx, hy⟩
  | F1 x =>
    obtain ⟨x', rfl, hx⟩ := sfpar_F1_inv h
    exact ⟨.F, x', rfl, .F1 x', .F, hx⟩
  | F2 x y =>
    obtain ⟨x', y', rfl, hx, hy⟩ := sfpar_F2_inv h
    exact ⟨.F ⋆ x', y', rfl, .F2 x' y', .app .F hx, hy⟩

/-- Takahashi's complete development for Jay's `{S, F}` calculus: contracts every redex present. -/
def sfdev : SFTerm → SFTerm
  | .S => .S
  | .F => .F
  | .app (.app (.app .S x) y) z => (sfdev x ⋆ sfdev z) ⋆ (sfdev y ⋆ sfdev z)
  | .app (.app (.app .F .S) y) _ => sfdev y
  | .app (.app (.app .F .F) y) _ => sfdev y
  | .app (.app (.app .F (.app .S x)) _) z => sfdev z ⋆ .S ⋆ sfdev x
  | .app (.app (.app .F (.app (.app .S x) y)) _) z => sfdev z ⋆ (.S ⋆ sfdev x) ⋆ sfdev y
  | .app (.app (.app .F (.app .F x)) _) z => sfdev z ⋆ .F ⋆ sfdev x
  | .app (.app (.app .F (.app (.app .F x) y)) _) z => sfdev z ⋆ (.F ⋆ sfdev x) ⋆ sfdev y
  | .app f a => sfdev f ⋆ sfdev a

theorem sfdev_S_red (x y z : SFTerm) :
    sfdev (.S ⋆ x ⋆ y ⋆ z) = (sfdev x ⋆ sfdev z) ⋆ (sfdev y ⋆ sfdev z) := rfl

theorem sfdev_F_atom {a : SFTerm} (y z : SFTerm) (ha : SFAtom a) :
    sfdev (.F ⋆ a ⋆ y ⋆ z) = sfdev y := by
  cases ha <;> rfl

theorem sfdev_F_comp {u v : SFTerm} (y z : SFTerm) (hc : SFCompound u v) :
    sfdev (.F ⋆ (u ⋆ v) ⋆ y ⋆ z) = sfdev z ⋆ sfdev u ⋆ sfdev v := by
  cases hc <;> rfl

/-- Helper: `sfdev (f ⋆ a) = sfdev f ⋆ sfdev a` whenever `f ⋆ a` is not a root `S`/`F` redex. -/
theorem sfdev_app_nonredex (f a : SFTerm)
    (hS : ∀ x y, f ≠ .S ⋆ x ⋆ y)
    (hFa : ∀ x y, SFAtom x → f ≠ .F ⋆ x ⋆ y)
    (hFc : ∀ u v y, SFCompound u v → f ≠ .F ⋆ (u ⋆ v) ⋆ y) :
    sfdev (f ⋆ a) = sfdev f ⋆ sfdev a := by
  cases f with
  | S => rfl
  | F => rfl
  | app f1 f2 =>
    cases f1 with
    | S => rfl
    | F => rfl
    | app f11 f12 =>
      cases f11 with
      | S => exact absurd rfl (hS f12 f2)
      | F =>
        cases f12 with
        | S => exact absurd rfl (hFa .S f2 .S)
        | F => exact absurd rfl (hFa .F f2 .F)
        | app u v =>
          cases u with
          | S => exact absurd rfl (hFc .S v f2 (.S1 v))
          | F => exact absurd rfl (hFc .F v f2 (.F1 v))
          | app u1 u2 =>
            cases u1 with
            | S => exact absurd rfl (hFc (.S ⋆ u2) v f2 (.S2 u2 v))
            | F => exact absurd rfl (hFc (.F ⋆ u2) v f2 (.F2 u2 v))
            | app _ _ => rfl
      | app _ _ => rfl

/-- **Takahashi's Triangle Property (`sfpar_dev`)**:
every parallel step `SFPar t u` can be completed to `SFPar u (sfdev t)` (`{propext}`!). -/
theorem sfpar_dev {t u : SFTerm} (h : SFPar t u) : SFPar u (sfdev t) := by
  induction h with
  | S => exact .S
  | F => exact .F
  | redS _ _ _ ihx ihy ihz =>
    rw [sfdev_S_red]
    exact .app (.app ihx ihz) (.app ihy ihz)
  | redF_atom ha _ ihy =>
    rw [sfdev_F_atom _ _ ha]
    exact ihy
  | redF_comp hc _ _ _ ihu ihv ihz =>
    rw [sfdev_F_comp _ _ hc]
    exact .app (.app ihz ihu) ihv
  | @app f f' a a' hf ha ihf iha =>
    cases f with
    | S => exact .app ihf iha
    | F => exact .app ihf iha
    | app f1 f2 =>
      cases f1 with
      | S => exact .app ihf iha
      | F => exact .app ihf iha
      | app f11 f12 =>
        cases f11 with
        | S =>
          rw [sfdev_S_red]
          obtain ⟨x', y', rfl, _, _⟩ := sfpar_S2_inv hf
          obtain ⟨x'', y'', eq, ihx, ihy⟩ := sfpar_S2_inv ihf
          injection eq with eq1 eqy
          injection eq1 with _ eqx
          rw [← eqx] at ihx; rw [← eqy] at ihy
          exact .redS ihx ihy iha
        | F =>
          cases f12 with
          | S =>
            rw [sfdev_F_atom f2 a .S]
            obtain ⟨x', y', rfl, hx, _⟩ := sfpar_F2_inv hf
            rw [sfpar_S_inv hx] at ihf ⊢
            obtain ⟨_, y'', eq, _, ihy⟩ := sfpar_F2_inv ihf
            injection eq with _ eqy
            rw [← eqy] at ihy
            exact .redF_atom .S ihy
          | F =>
            rw [sfdev_F_atom f2 a .F]
            obtain ⟨x', y', rfl, hx, _⟩ := sfpar_F2_inv hf
            rw [sfpar_F_inv hx] at ihf ⊢
            obtain ⟨_, y'', eq, _, ihy⟩ := sfpar_F2_inv ihf
            injection eq with _ eqy
            rw [← eqy] at ihy
            exact .redF_atom .F ihy
          | app u v =>
            cases u with
            | S =>
              rw [sfdev_F_comp f2 a (.S1 v)]
              obtain ⟨uv', y', rfl, huv, _⟩ := sfpar_F2_inv hf
              obtain ⟨u', v', rfl, hc', _, _⟩ := sfpar_comp_inv (.S1 v) huv
              obtain ⟨uv'', _, eq1, ihuv, _⟩ := sfpar_F2_inv ihf
              injection eq1 with eq2 _; injection eq2 with _ equv
              rw [← equv] at ihuv
              obtain ⟨u'', v'', eq3, _, ihu, ihv⟩ := sfpar_comp_inv hc' ihuv
              injection eq3 with equ eqv
              rw [← equ] at ihu; rw [← eqv] at ihv
              exact .redF_comp hc' ihu ihv iha
            | F =>
              rw [sfdev_F_comp f2 a (.F1 v)]
              obtain ⟨uv', y', rfl, huv, _⟩ := sfpar_F2_inv hf
              obtain ⟨u', v', rfl, hc', _, _⟩ := sfpar_comp_inv (.F1 v) huv
              obtain ⟨uv'', _, eq1, ihuv, _⟩ := sfpar_F2_inv ihf
              injection eq1 with eq2 _; injection eq2 with _ equv
              rw [← equv] at ihuv
              obtain ⟨u'', v'', eq3, _, ihu, ihv⟩ := sfpar_comp_inv hc' ihuv
              injection eq3 with equ eqv
              rw [← equ] at ihu; rw [← eqv] at ihv
              exact .redF_comp hc' ihu ihv iha
            | app u1 u2 =>
              cases u1 with
              | S =>
                rw [sfdev_F_comp f2 a (.S2 u2 v)]
                obtain ⟨uv', y', rfl, huv, _⟩ := sfpar_F2_inv hf
                obtain ⟨u', v', rfl, hc', _, _⟩ := sfpar_comp_inv (.S2 u2 v) huv
                obtain ⟨uv'', _, eq1, ihuv, _⟩ := sfpar_F2_inv ihf
                injection eq1 with eq2 _; injection eq2 with _ equv
                rw [← equv] at ihuv
                obtain ⟨u'', v'', eq3, _, ihu, ihv⟩ := sfpar_comp_inv hc' ihuv
                injection eq3 with equ eqv
                rw [← equ] at ihu; rw [← eqv] at ihv
                exact .redF_comp hc' ihu ihv iha
              | F =>
                rw [sfdev_F_comp f2 a (.F2 u2 v)]
                obtain ⟨uv', y', rfl, huv, _⟩ := sfpar_F2_inv hf
                obtain ⟨u', v', rfl, hc', _, _⟩ := sfpar_comp_inv (.F2 u2 v) huv
                obtain ⟨uv'', _, eq1, ihuv, _⟩ := sfpar_F2_inv ihf
                injection eq1 with eq2 _; injection eq2 with _ equv
                rw [← equv] at ihuv
                obtain ⟨u'', v'', eq3, _, ihu, ihv⟩ := sfpar_comp_inv hc' ihuv
                injection eq3 with equ eqv
                rw [← equ] at ihu; rw [← eqv] at ihv
                exact .redF_comp hc' ihu ihv iha
              | app _ _ => exact .app ihf iha
        | app _ _ => exact .app ihf iha

/-- **Diamond Property** for `SFPar` (`{propext}`). -/
theorem sfpar_diamond {t u v : SFTerm} (h1 : SFPar t u) (h2 : SFPar t v) :
    ∃ w, SFPar u w ∧ SFPar v w :=
  ⟨sfdev t, sfpar_dev h1, sfpar_dev h2⟩

/-- Multi-step parallel reduction `SFPar*`. -/
inductive SFPars : SFTerm → SFTerm → Prop
  | refl (t : SFTerm) : SFPars t t
  | step {t u v : SFTerm} : SFPar t u → SFPars u v → SFPars t v

theorem SFPars.trans {t u v : SFTerm} (h1 : SFPars t u) (h2 : SFPars u v) : SFPars t v := by
  induction h1 with
  | refl _ => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem sfpars_of_sfsteps {t u : SFTerm} (h : SFSteps t u) : SFPars t u := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (sfpar_of_sfstep s) ih

theorem sfsteps_of_sfpars {t u : SFTerm} (h : SFPars t u) : SFSteps t u := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact (sfsteps_of_sfpar s).trans ih

theorem sfpars_strip {t u v : SFTerm} (h1 : SFPar t u) (h2 : SFPars t v) :
    ∃ w, SFPars u w ∧ SFPar v w := by
  induction h2 generalizing u with
  | refl _ => exact ⟨u, .refl u, h1⟩
  | step s _ ih =>
    obtain ⟨w1, hw1u, hw1v⟩ := sfpar_diamond h1 s
    obtain ⟨w2, hw2u, hw2v⟩ := ih hw1v
    exact ⟨w2, .step hw1u hw2u, hw2v⟩

theorem sfpars_confluent {t u v : SFTerm} (h1 : SFPars t u) (h2 : SFPars t v) :
    ∃ w, SFPars u w ∧ SFPars v w := by
  induction h1 generalizing v with
  | refl _ => exact ⟨v, h2, .refl v⟩
  | step s _ ih =>
    obtain ⟨w1, hw1u, hw1v⟩ := sfpars_strip s h2
    obtain ⟨w2, hw2u, hw2v⟩ := ih hw1u
    exact ⟨w2, hw2u, .step hw1v hw2v⟩

/-- **Church–Rosser Confluence of Jay's `{S, F}` Calculus (`sfsteps_confluent`)** (`{propext}`!):
if `SFSteps t u` and `SFSteps t v`, there exists a common reduct `w` with `SFSteps u w ∧ SFSteps v w`. -/
theorem sfsteps_confluent {t u v : SFTerm} (h1 : SFSteps t u) (h2 : SFSteps t v) :
    ∃ w, SFSteps u w ∧ SFSteps v w := by
  obtain ⟨w, hw1, hw2⟩ := sfpars_confluent (sfpars_of_sfsteps h1) (sfpars_of_sfsteps h2)
  exact ⟨w, sfsteps_of_sfpars hw1, sfsteps_of_sfpars hw2⟩

/-! ## Part 2: Full Equational `SFConv`, Unique Normal Forms, & Equational Non-Extensionality -/

/-- Full equational convertibility `=_{SF}` (reflexive-symmetric-transitive closure of `SFStep`). -/
inductive SFConv : SFTerm → SFTerm → Prop
  | step {t u : SFTerm} : SFStep t u → SFConv t u
  | refl (t : SFTerm) : SFConv t t
  | symm {t u : SFTerm} : SFConv t u → SFConv u t
  | trans {t u v : SFTerm} : SFConv t u → SFConv u v → SFConv t v

theorem sfconv_of_sfsteps {t u : SFTerm} (h : SFSteps t u) : SFConv t u := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .trans (.step s) ih

theorem SFConv.appL {f f' : SFTerm} (a : SFTerm) (h : SFConv f f') : SFConv (f ⋆ a) (f' ⋆ a) := by
  induction h with
  | step s => exact .step (.appL a s)
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem SFConv.appR (f : SFTerm) {a a' : SFTerm} (h : SFConv a a') : SFConv (f ⋆ a) (f ⋆ a') := by
  induction h with
  | step s => exact .step (.appR f s)
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem SFConv.app {f f' a a' : SFTerm} (hf : SFConv f f') (ha : SFConv a a') :
    SFConv (f ⋆ a) (f' ⋆ a') :=
  (SFConv.appL a hf).trans (SFConv.appR f' ha)

/-- **Church–Rosser Equational Characterization (`sfconv_iff_join`)**:
`SFConv t u ↔ ∃ w, SFSteps t w ∧ SFSteps u w` (`{propext}`!). -/
theorem sfconv_iff_join {t u : SFTerm} : SFConv t u ↔ ∃ w, SFSteps t w ∧ SFSteps u w := by
  constructor
  · intro h
    induction h with
    | step s => exact ⟨_, .single s, .refl _⟩
    | refl t => exact ⟨t, .refl t, .refl t⟩
    | symm _ ih => obtain ⟨w, h1, h2⟩ := ih; exact ⟨w, h2, h1⟩
    | trans _ _ ih1 ih2 =>
      obtain ⟨w1, ht, hu1⟩ := ih1
      obtain ⟨w2, hu2, hv⟩ := ih2
      obtain ⟨z, hz1, hz2⟩ := sfsteps_confluent hu1 hu2
      exact ⟨z, ht.trans hz1, hv.trans hz2⟩
  · rintro ⟨w, h1, h2⟩
    exact (sfconv_of_sfsteps h1).trans (sfconv_of_sfsteps h2).symm

/-- A normal form only multi-steps to itself. -/
theorem sfNorm_steps_eq {M u : SFTerm} (hM : SFNorm M) (hs : SFSteps M u) : M = u := by
  cases hs with
  | refl _ => rfl
  | step s _ => exact absurd s (sfNorm_is_normal hM _)

/-- **Unique Normal Forms (`sfconv_normal_eq`)**:
if `M` and `N` are normal forms (`SFNorm M`, `SFNorm N`) and `SFConv M N`, then `M = N` (`{propext}`!). -/
theorem sfconv_normal_eq {M N : SFTerm} (hM : SFNorm M) (hN : SFNorm N) (hc : SFConv M N) :
    M = N := by
  obtain ⟨w, h1, h2⟩ := sfconv_iff_join.mp hc
  exact (sfNorm_steps_eq hM h1).trans (sfNorm_steps_eq hN h2).symm

/-- Conversion to a normal form is directed reduction to it. -/
theorem sfconv_to_normal {t M : SFTerm} (hM : SFNorm M) (hc : SFConv t M) : SFSteps t M := by
  obtain ⟨w, h1, h2⟩ := sfconv_iff_join.mp hc
  rw [sfNorm_steps_eq hM h2]
  exact h1

/-- **`trueSF` and `falseSF` are strictly non-convertible in `{S, F}`**. -/
theorem not_sfconv_true_false : ¬ SFConv trueSF falseSF :=
  fun hc => trueSF_ne_falseSF (sfconv_normal_eq trueSF_norm falseSF_norm hc)

/-- **Equational Non-Extensionality of Jay's `{S, F}` (`not_sfconv_SKS_SKK`)**:
`S ⋆ K_sf ⋆ S` and `S ⋆ K_sf ⋆ K_sf` are extensionally equal on every input (`∀ x, SFConv (SKS_sf ⋆ x) (SKK_sf ⋆ x)`),
yet **strictly non-convertible** (`¬ SFConv SKS_sf SKK_sf`) in `{S, F}`! -/
theorem not_sfconv_SKS_SKK :
    ¬ SFConv SKS_sf SKK_sf ∧ ∀ x : SFTerm, SFConv (SKS_sf ⋆ x) (SKK_sf ⋆ x) := by
  refine ⟨?_, fun x => (sfconv_of_sfsteps (SKS_sf_ext x)).trans (sfconv_of_sfsteps (SKK_sf_ext x)).symm⟩
  intro hc
  have h1 : SFConv trueSF (discSKS ⋆ SKS_sf) := (sfconv_of_sfsteps discSKS_sep.1).symm
  have h2 : SFConv (discSKS ⋆ SKS_sf) (discSKS ⋆ SKK_sf) := SFConv.appR discSKS hc
  have h3 : SFConv (discSKS ⋆ SKK_sf) falseSF := sfconv_of_sfsteps discSKS_sep.2
  exact not_sfconv_true_false (h1.trans (h2.trans h3))

/-! ## Part 3: Equational Upgrades for `eqSF` / `quoteSF` & Intensional Diagonalizer / Fixed Points -/

/-- **Equational Structural Equality (`eqSF_eq_true_iff`)**:
for all `SFNorm M, N`, `SFConv (eqSF ⋆ M ⋆ N) trueSF ↔ M = N`. -/
theorem eqSF_eq_true_iff {M N : SFTerm} (hM : SFNorm M) (hN : SFNorm N) :
    SFConv (eqSF ⋆ M ⋆ N) trueSF ↔ M = N := by
  constructor
  · intro hc
    match decEq M N with
    | isTrue h => exact h
    | isFalse hne =>
      have hs := eqSF_spec hM hN
      rw [if_neg hne] at hs
      exact absurd (hc.symm.trans (sfconv_of_sfsteps hs)) not_sfconv_true_false
  · rintro rfl
    have hs := eqSF_spec hM hM
    rw [if_pos rfl] at hs
    exact sfconv_of_sfsteps hs

/-- **Equational Structural Inequality (`eqSF_eq_false_iff`)**:
for all `SFNorm M, N`, `SFConv (eqSF ⋆ M ⋆ N) falseSF ↔ M ≠ N`. -/
theorem eqSF_eq_false_iff {M N : SFTerm} (hM : SFNorm M) (hN : SFNorm N) :
    SFConv (eqSF ⋆ M ⋆ N) falseSF ↔ M ≠ N := by
  constructor
  · intro hc heq
    subst heq
    have hs := eqSF_spec hM hM
    rw [if_pos rfl] at hs
    exact not_sfconv_true_false ((sfconv_of_sfsteps hs).symm.trans hc)
  · intro hne
    have hs := eqSF_spec hM hN
    rw [if_neg hne] at hs
    exact sfconv_of_sfsteps hs

/-- **Equational Injectivity of Live Quotation (`quoteSF_conv_inj`)**:
for all `SFNorm M, N`, `SFConv (quoteSF ⋆ M) (quoteSF ⋆ N) → M = N` (`{propext}`!). -/
theorem quoteSF_conv_inj {M N : SFTerm} (hM : SFNorm M) (hN : SFNorm N)
    (hc : SFConv (quoteSF ⋆ M) (quoteSF ⋆ N)) : M = N := by
  have h1 : SFConv M (evalSF ⋆ (quoteSF ⋆ M)) := (sfconv_of_sfsteps (evalSF_quoteSF_roundtrip hM)).symm
  have h2 : SFConv (evalSF ⋆ (quoteSF ⋆ M)) (evalSF ⋆ (quoteSF ⋆ N)) := SFConv.appR evalSF hc
  have h3 : SFConv (evalSF ⋆ (quoteSF ⋆ N)) N := sfconv_of_sfsteps (evalSF_quoteSF_roundtrip hN)
  exact sfconv_normal_eq hM hN (h1.trans (h2.trans h3))

/-- **Explicit Kleene Diagonalizer in `{S, F}` (`diagQuoteSF`)**:
`diagQuoteSF ⋆ M →* astSF (M ⋆ M)` for every normal form `M` (`SFNorm M`)! -/
def diagQuoteSF : SFTerm := .S ⋆ (B_sf ⋆ mkAstAppComb ⋆ quoteSF) ⋆ quoteSF

theorem diagQuoteSF_spec {M : SFTerm} (hM : SFNorm M) :
    SFSteps (diagQuoteSF ⋆ M) (astSF (M ⋆ M)) := by
  have h1 : SFSteps (diagQuoteSF ⋆ M) ((B_sf ⋆ mkAstAppComb ⋆ quoteSF ⋆ M) ⋆ (quoteSF ⋆ M)) :=
    .single (.S (B_sf ⋆ mkAstAppComb ⋆ quoteSF) quoteSF M)
  have h2 : SFSteps ((B_sf ⋆ mkAstAppComb ⋆ quoteSF ⋆ M) ⋆ (quoteSF ⋆ M))
      (mkAstAppComb ⋆ (quoteSF ⋆ M) ⋆ (quoteSF ⋆ M)) :=
    SFSteps.appL (quoteSF ⋆ M) (B_sf_steps mkAstAppComb quoteSF M)
  have h3 : SFSteps (mkAstAppComb ⋆ (quoteSF ⋆ M) ⋆ (quoteSF ⋆ M))
      (mkAstAppComb ⋆ astSF M ⋆ astSF M) :=
    SFSteps.app (SFSteps.appR mkAstAppComb (quoteSF_spec hM)) (quoteSF_spec hM)
  exact ((h1.trans h2).trans h3).trans (mkAstAppComb_steps (astSF M) (astSF M))

/-- Metacircular diagonal round-trip: `evalSF ⋆ (diagQuoteSF ⋆ M) →* M ⋆ M` for every `SFNorm M`. -/
theorem evalSF_diagQuoteSF_spec {M : SFTerm} (hM : SFNorm M) :
    SFSteps (evalSF ⋆ (diagQuoteSF ⋆ M)) (M ⋆ M) :=
  (SFSteps.appR evalSF (diagQuoteSF_spec hM)).trans (evalSF_spec (M ⋆ M))

/-- Intensional self-quoting fixed point `selfQuoteSF := Theta_sf ⋆ quoteSF`
(`selfQuoteSF →* quoteSF ⋆ selfQuoteSF`) and self-evaluating fixed point
`evalFP_sf := Theta_sf ⋆ evalSF` (`evalFP_sf →* evalSF ⋆ evalFP_sf`). -/
def selfQuoteSF : SFTerm := Theta_sf ⋆ quoteSF
def evalFP_sf : SFTerm := Theta_sf ⋆ evalSF

theorem selfQuoteSF_spec : SFSteps selfQuoteSF (quoteSF ⋆ selfQuoteSF) :=
  Theta_sf_steps quoteSF

theorem evalFP_sf_spec : SFSteps evalFP_sf (evalSF ⋆ evalFP_sf) :=
  Theta_sf_steps evalSF

/-- Combined summary theorem of `Ski.SFConfluence`. -/
theorem sfConfluence_summary :
    -- 1. Church–Rosser confluence & unique normal forms
    ((∀ t u v, SFSteps t u → SFSteps t v → ∃ w, SFSteps u w ∧ SFSteps v w) ∧
     (∀ M N, SFNorm M → SFNorm N → SFConv M N → M = N)) ∧
    -- 2. Equational non-extensionality: `S K S` vs `S K K`
    (¬ SFConv SKS_sf SKK_sf ∧ ∀ x, SFConv (SKS_sf ⋆ x) (SKK_sf ⋆ x)) ∧
    -- 3. Equational `eqSF` & injective live quotation `quoteSF`
    ((∀ M N, SFNorm M → SFNorm N → (SFConv (eqSF ⋆ M ⋆ N) trueSF ↔ M = N)) ∧
     (∀ M N, SFNorm M → SFNorm N → SFConv (quoteSF ⋆ M) (quoteSF ⋆ N) → M = N)) ∧
    -- 4. Kleene diagonalizer & intensional fixed points
    ((∀ M, SFNorm M → SFSteps (diagQuoteSF ⋆ M) (astSF (M ⋆ M))) ∧
     SFSteps selfQuoteSF (quoteSF ⋆ selfQuoteSF) ∧
     SFSteps evalFP_sf (evalSF ⋆ evalFP_sf)) :=
  ⟨⟨fun _ _ _ h1 h2 => sfsteps_confluent h1 h2, fun _ _ hM hN hc => sfconv_normal_eq hM hN hc⟩,
   not_sfconv_SKS_SKK,
   ⟨fun _ _ hM hN => eqSF_eq_true_iff hM hN, fun _ _ hM hN hc => quoteSF_conv_inj hM hN hc⟩,
   ⟨fun _ hM => diagQuoteSF_spec hM, selfQuoteSF_spec, evalFP_sf_spec⟩⟩

end SFConfluence
