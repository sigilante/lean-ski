/-!
# Intensional Factorization (`{S, F}` / Jay's SF-Calculus): Cube Collapse, Structural Equality, & Live Quotation

This module formalizes Barry Jay's 2-combinator intensional calculus `{S, F}` (`SFTerm`, `SFStep`,
`SFSteps`) and proves the sharp intensional collapse contrasting with the extensional 3-axis
non-erasing cube (`Ski/WeakBases.lean`, `Ski/CubeReify.lean`, `Ski/Quote.lean`), all strictly
constructive (`{propext, Quot.sound}` only, zero `Classical.choice`, zero `native_decide`).
See also Barry Jay's Coq formalization of SF-calculus (`https://github.com/Barry-Jay/SF`) and
B. Jay & T. Given-Wilson, *A combinatory account of internal structure*, J. Symbolic Logic 76(3)
(2011), 807–826:

## Part 1 — Jay's `{S, F}` Calculus & Exact Characterization of Normal Forms
- `SFTerm` (`S`, `F`, `app`), `SFAtom` (`S` or `F`), `SFCompound u v` (the four factorable
  compound shapes `S ⋆ x`, `S ⋆ x ⋆ y`, `F ⋆ x`, `F ⋆ x ⋆ y`), `SFNorm` (hereditarily factorable
  terms).
- `SFStep` / `SFSteps`: `S` distribution, `F` atom dispatch (`F ⋆ a ⋆ y ⋆ z → y`), `F` compound
  factorization (`F ⋆ (u ⋆ v) ⋆ y ⋆ z → z ⋆ u ⋆ v`), and `appL` / `appR` congruence.
- **`sfNorm_iff_normal`**: `SFNorm M ↔ (∀ u, ¬ SFStep M u)` — every normal form of `{S, F}` is
  hereditarily factorable and vice versa.

## Part 2 — Full 3-Axis Cube Collapse & Breaking Extensionality
- `{S, F}` alone generates the entire `SKI` + `{B, C, W, I}` + `Θ` suite:
  - `K_sf := F ⋆ F` (breaks Law 1 / Non-Erasing),
  - `I_sf := S ⋆ K_sf ⋆ K_sf` (breaks Law 2 / `isApp`),
  - `B_sf`, `C_sf` (breaks Law 3 / `M2`), `W_sf` (breaks Law 4 / `noLinRightNest`),
  - `Theta_sf` (Turing's directed fixed-point combinator: `Theta_sf ⋆ f →* f ⋆ (Theta_sf ⋆ f)`).
- **Intensional separation of extensionally equal terms**:
  - Both `S ⋆ K_sf ⋆ S` and `S ⋆ K_sf ⋆ K_sf` act as the identity (`(S ⋆ K_sf ⋆ S) ⋆ x →* x` and
    `(S ⋆ K_sf ⋆ K_sf) ⋆ x →* x`), yet an explicit closed `{S, F}` discriminator `discSKS`
    satisfies `discSKS ⋆ (S ⋆ K_sf ⋆ S) →* trueSF` and `discSKS ⋆ (S ⋆ K_sf ⋆ K_sf) →* falseSF`
    (`discSKS_sep`), breaking extensionality!

## Part 3 — Live Structural Equality (`eqSF`) & Live Quotation (`quoteSF`) on Normal Forms
- **`eqSF`** (`Theta_sf ⋆ eqStep`): closed `{S, F}` term deciding exact syntactic equality on
  ALL normal forms (`eqSF_spec`: for all `SFNorm M`, `SFNorm N`, `eqSF ⋆ M ⋆ N →* trueSF` if
  `M = N`, and `eqSF ⋆ M ⋆ N →* falseSF` if `M ≠ N`).
- **`astSF`** (`astSF_inj`), **`quoteSF`** (`Theta_sf ⋆ quoteStep`), and **`evalSF`**
  (`Theta_sf ⋆ evalStep`):
  - **`quoteSF_spec`**: `∀ M, SFNorm M → SFSteps (quoteSF ⋆ M) (astSF M)` — live quotation of
    arbitrary **normal** forms into `astSF` (contrasting with root-level `no_quote_two_normal`
    in module `Ski.QuoteTwo` for `quoteT`, where SKI cannot quote even the two normal forms
    `S K S` and `S K K`; over *all* closed terms, no quoter into `astSF` exists in `{S, F}`
    either by confluence, root-level `sf_no_quote_all` in `Ski.QuoteTwo`).
  - **`evalSF_spec`**: `∀ M, SFSteps (evalSF ⋆ astSF M) M` (for ALL `M : SFTerm`!).
  - **`evalSF_quoteSF_roundtrip`**: `∀ M, SFNorm M → SFSteps (evalSF ⋆ (quoteSF ⋆ M)) M`.
-/

namespace SFReify

/-! ## Part 1: Jay's `{S, F}` Calculus (`SFTerm`, `SFAtom`, `SFCompound`, `SFNorm`, `SFStep`) -/

/-- Closed terms of Jay's 2-combinator `{S, F}` calculus. -/
inductive SFTerm
  | S
  | F
  | app (f a : SFTerm)
  deriving DecidableEq, Repr

infixl:70 " ⋆ " => SFTerm.app

/-- Atoms of `{S, F}`: `S` and `F`. -/
inductive SFAtom : SFTerm → Prop
  | S : SFAtom .S
  | F : SFAtom .F

/-- Factorable compound pairs `(u, v)` in Jay's `{S, F}` calculus (`u ⋆ v` is one of
`S x`, `S x y`, `F x`, `F x y`). -/
inductive SFCompound : SFTerm → SFTerm → Prop
  | S1 (x : SFTerm) : SFCompound .S x
  | S2 (x y : SFTerm) : SFCompound (.S ⋆ x) y
  | F1 (x : SFTerm) : SFCompound .F x
  | F2 (x y : SFTerm) : SFCompound (.F ⋆ x) y

/-- Hereditarily factorable normal forms of `{S, F}`. -/
inductive SFNorm : SFTerm → Prop
  | S : SFNorm .S
  | F : SFNorm .F
  | S1 {x : SFTerm} : SFNorm x → SFNorm (.S ⋆ x)
  | S2 {x y : SFTerm} : SFNorm x → SFNorm y → SFNorm (.S ⋆ x ⋆ y)
  | F1 {x : SFTerm} : SFNorm x → SFNorm (.F ⋆ x)
  | F2 {x y : SFTerm} : SFNorm x → SFNorm y → SFNorm (.F ⋆ x ⋆ y)

/-- One-step reduction in Jay's `{S, F}` calculus. -/
inductive SFStep : SFTerm → SFTerm → Prop
  | S (x y z : SFTerm) : SFStep (.S ⋆ x ⋆ y ⋆ z) ((x ⋆ z) ⋆ (y ⋆ z))
  | F_atom {a : SFTerm} (y z : SFTerm) : SFAtom a → SFStep (.F ⋆ a ⋆ y ⋆ z) y
  | F_comp {u v : SFTerm} (y z : SFTerm) : SFCompound u v → SFStep (.F ⋆ (u ⋆ v) ⋆ y ⋆ z) (z ⋆ u ⋆ v)
  | appL {f f' : SFTerm} (a : SFTerm) : SFStep f f' → SFStep (f ⋆ a) (f' ⋆ a)
  | appR (f : SFTerm) {a a' : SFTerm} : SFStep a a' → SFStep (f ⋆ a) (f ⋆ a')

/-- Multi-step reduction `→*` in `{S, F}`. -/
inductive SFSteps : SFTerm → SFTerm → Prop
  | refl (t : SFTerm) : SFSteps t t
  | step {t u v : SFTerm} : SFStep t u → SFSteps u v → SFSteps t v

theorem SFSteps.single {t u : SFTerm} (h : SFStep t u) : SFSteps t u :=
  .step h (.refl u)

theorem SFSteps.trans {t u v : SFTerm} (h1 : SFSteps t u) (h2 : SFSteps u v) : SFSteps t v := by
  induction h1 with
  | refl _ => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem SFSteps.appL {f f' : SFTerm} (a : SFTerm) (h : SFSteps f f') : SFSteps (f ⋆ a) (f' ⋆ a) := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (.appL a s) ih

theorem SFSteps.appR (f : SFTerm) {a a' : SFTerm} (h : SFSteps a a') : SFSteps (f ⋆ a) (f ⋆ a') := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (.appR f s) ih

theorem SFSteps.app {f f' a a' : SFTerm} (hf : SFSteps f f') (ha : SFSteps a a') :
    SFSteps (f ⋆ a) (f' ⋆ a') :=
  (SFSteps.appL a hf).trans (SFSteps.appR f' ha)

/-- Every `SFNorm` term is either an atom or a factorable compound of two smaller `SFNorm` terms. -/
theorem sfNorm_cases {M : SFTerm} (h : SFNorm M) :
    SFAtom M ∨ ∃ u v, M = u ⋆ v ∧ SFCompound u v ∧ SFNorm u ∧ SFNorm v := by
  cases h with
  | S => exact .inl .S
  | F => exact .inl .F
  | S1 hx => exact .inr ⟨.S, _, rfl, .S1 _, .S, hx⟩
  | S2 hx hy => exact .inr ⟨.S ⋆ _, _, rfl, .S2 _ _, .S1 hx, hy⟩
  | F1 hx => exact .inr ⟨.F, _, rfl, .F1 _, .F, hx⟩
  | F2 hx hy => exact .inr ⟨.F ⋆ _, _, rfl, .F2 _ _, .F1 hx, hy⟩

/-- Every `SFNorm` term is an `SFStep`-normal form. -/
theorem sfNorm_is_normal {M : SFTerm} (h : SFNorm M) : ∀ u, ¬ SFStep M u := by
  induction h with
  | S => intro u s; cases s
  | F => intro u s; cases s
  | S1 _ ihx =>
    intro u s
    cases s with
    | appL _ s1 => cases s1
    | appR _ s2 => exact ihx _ s2
  | S2 _ _ ihx ihy =>
    intro u s
    cases s with
    | appL _ s1 =>
      cases s1 with
      | appL _ s2 => cases s2
      | appR _ s2 => exact ihx _ s2
    | appR _ s2 => exact ihy _ s2
  | F1 _ ihx =>
    intro u s
    cases s with
    | appL _ s1 => cases s1
    | appR _ s2 => exact ihx _ s2
  | F2 _ _ ihx ihy =>
    intro u s
    cases s with
    | appL _ s1 =>
      cases s1 with
      | appL _ s2 => cases s2
      | appR _ s2 => exact ihx _ s2
    | appR _ s2 => exact ihy _ s2

/-- Conversely, every `SFStep`-normal form is `SFNorm`. -/
theorem normal_is_sfNorm : ∀ {M : SFTerm}, (∀ u, ¬ SFStep M u) → SFNorm M
  | .S, _ => .S
  | .F, _ => .F
  | .app f a, hn => by
    have hf : SFNorm f := normal_is_sfNorm (fun u s => hn (u ⋆ a) (.appL a s))
    have ha : SFNorm a := normal_is_sfNorm (fun u s => hn (f ⋆ u) (.appR f s))
    cases hf with
    | S => exact .S1 ha
    | F => exact .F1 ha
    | S1 hx => exact .S2 hx ha
    | F1 hx => exact .F2 hx ha
    | S2 _ _ => exact absurd (.S _ _ a) (hn _)
    | F2 hx _ =>
      rcases sfNorm_cases hx with hat | ⟨u, v, rfl, hcomp, _, _⟩
      · exact absurd (.F_atom _ a hat) (hn _)
      · exact absurd (.F_comp _ a hcomp) (hn _)

/-- Exact characterization: `SFNorm M ↔ (∀ u, ¬ SFStep M u)`. -/
theorem sfNorm_iff_normal (M : SFTerm) : SFNorm M ↔ (∀ u, ¬ SFStep M u) :=
  ⟨sfNorm_is_normal, normal_is_sfNorm⟩

/-! ## Part 2: Full 3-Axis Cube Collapse & Breaking Extensionality -/

/-- `K_sf := F ⋆ F` (breaks Law 1 / Non-Erasing). -/
def K_sf : SFTerm := .F ⋆ .F

/-- `I_sf := S ⋆ K_sf ⋆ K_sf` (breaks Law 2 / `isApp`). -/
def I_sf : SFTerm := .S ⋆ K_sf ⋆ K_sf

/-- `B_sf := S ⋆ (K_sf ⋆ S) ⋆ K_sf`. -/
def B_sf : SFTerm := .S ⋆ (K_sf ⋆ .S) ⋆ K_sf

/-- `C_sf := S ⋆ (B_sf ⋆ B_sf ⋆ S) ⋆ (K_sf ⋆ K_sf)` (breaks Law 3 / `M2`). -/
def C_sf : SFTerm := .S ⋆ (B_sf ⋆ B_sf ⋆ .S) ⋆ (K_sf ⋆ K_sf)

/-- `W_sf := C_sf ⋆ S ⋆ I_sf` (breaks Law 4 / `noLinRightNest`). -/
def W_sf : SFTerm := C_sf ⋆ .S ⋆ I_sf

theorem K_sf_steps (x y : SFTerm) : SFSteps (K_sf ⋆ x ⋆ y) x :=
  .single (.F_atom x y .F)

theorem I_sf_steps (x : SFTerm) : SFSteps (I_sf ⋆ x) x :=
  .step (.S K_sf K_sf x) (K_sf_steps x (K_sf ⋆ x))

theorem B_sf_steps (x y z : SFTerm) : SFSteps (B_sf ⋆ x ⋆ y ⋆ z) (x ⋆ (y ⋆ z)) := by
  have h1 : SFSteps (B_sf ⋆ x) ((K_sf ⋆ .S ⋆ x) ⋆ (K_sf ⋆ x)) := .single (.S (K_sf ⋆ .S) K_sf x)
  have h2 : SFSteps ((K_sf ⋆ .S ⋆ x) ⋆ (K_sf ⋆ x)) (.S ⋆ (K_sf ⋆ x)) :=
    SFSteps.appL (K_sf ⋆ x) (K_sf_steps .S x)
  have h3 : SFSteps (.S ⋆ (K_sf ⋆ x) ⋆ y ⋆ z) ((K_sf ⋆ x ⋆ z) ⋆ (y ⋆ z)) :=
    .single (.S (K_sf ⋆ x) y z)
  have h4 : SFSteps ((K_sf ⋆ x ⋆ z) ⋆ (y ⋆ z)) (x ⋆ (y ⋆ z)) :=
    SFSteps.appL (y ⋆ z) (K_sf_steps x z)
  exact ((SFSteps.appL z (SFSteps.appL y (h1.trans h2))).trans h3).trans h4

theorem C_sf_steps (x y z : SFTerm) : SFSteps (C_sf ⋆ x ⋆ y ⋆ z) (x ⋆ z ⋆ y) := by
  have h1 : SFSteps (C_sf ⋆ x) ((B_sf ⋆ B_sf ⋆ .S ⋆ x) ⋆ (K_sf ⋆ K_sf ⋆ x)) :=
    .single (.S (B_sf ⋆ B_sf ⋆ .S) (K_sf ⋆ K_sf) x)
  have h2 : SFSteps ((B_sf ⋆ B_sf ⋆ .S ⋆ x) ⋆ (K_sf ⋆ K_sf ⋆ x)) ((B_sf ⋆ (.S ⋆ x)) ⋆ K_sf) :=
    SFSteps.app (B_sf_steps B_sf .S x) (K_sf_steps K_sf x)
  have h3 : SFSteps ((B_sf ⋆ (.S ⋆ x)) ⋆ K_sf ⋆ y) (.S ⋆ x ⋆ (K_sf ⋆ y)) :=
    B_sf_steps (.S ⋆ x) K_sf y
  have h4 : SFSteps (.S ⋆ x ⋆ (K_sf ⋆ y) ⋆ z) ((x ⋆ z) ⋆ (K_sf ⋆ y ⋆ z)) :=
    .single (.S x (K_sf ⋆ y) z)
  have h5 : SFSteps ((x ⋆ z) ⋆ (K_sf ⋆ y ⋆ z)) (x ⋆ z ⋆ y) :=
    SFSteps.appR (x ⋆ z) (K_sf_steps y z)
  exact (((SFSteps.appL z (SFSteps.appL y (h1.trans h2))).trans (SFSteps.appL z h3)).trans h4).trans h5

theorem W_sf_steps (x y : SFTerm) : SFSteps (W_sf ⋆ x ⋆ y) (x ⋆ y ⋆ y) := by
  have h1 : SFSteps (W_sf ⋆ x) (.S ⋆ x ⋆ I_sf) := C_sf_steps .S I_sf x
  have h2 : SFSteps (.S ⋆ x ⋆ I_sf ⋆ y) ((x ⋆ y) ⋆ (I_sf ⋆ y)) := .single (.S x I_sf y)
  have h3 : SFSteps ((x ⋆ y) ⋆ (I_sf ⋆ y)) (x ⋆ y ⋆ y) := SFSteps.appR (x ⋆ y) (I_sf_steps y)
  exact ((SFSteps.appL y h1).trans h2).trans h3

/-- Booleans and logical connectives in `{S, F}`. -/
def trueSF : SFTerm := K_sf
def falseSF : SFTerm := K_sf ⋆ I_sf
def notSF : SFTerm := C_sf ⋆ (C_sf ⋆ I_sf ⋆ falseSF) ⋆ trueSF
def andSF : SFTerm := C_sf ⋆ C_sf ⋆ falseSF

theorem trueSF_steps (x y : SFTerm) : SFSteps (trueSF ⋆ x ⋆ y) x := K_sf_steps x y

theorem falseSF_steps (x y : SFTerm) : SFSteps (falseSF ⋆ x ⋆ y) y :=
  (SFSteps.appL y (K_sf_steps I_sf x)).trans (I_sf_steps y)

theorem trueSF_ne_falseSF : trueSF ≠ falseSF := by decide

theorem trueSF_norm : SFNorm trueSF := .F1 .F
theorem falseSF_norm : SFNorm falseSF := .F2 .F (.S2 (.F1 .F) (.F1 .F))

theorem notSF_true : SFSteps (notSF ⋆ trueSF) falseSF := by
  have h1 : SFSteps (notSF ⋆ trueSF) (C_sf ⋆ I_sf ⋆ falseSF ⋆ trueSF ⋆ trueSF) :=
    C_sf_steps (C_sf ⋆ I_sf ⋆ falseSF) trueSF trueSF
  have h2 : SFSteps (C_sf ⋆ I_sf ⋆ falseSF ⋆ trueSF) (I_sf ⋆ trueSF ⋆ falseSF) :=
    C_sf_steps I_sf falseSF trueSF
  have h3 : SFSteps (I_sf ⋆ trueSF ⋆ falseSF) (trueSF ⋆ falseSF) :=
    SFSteps.appL falseSF (I_sf_steps trueSF)
  exact ((h1.trans (SFSteps.appL trueSF (h2.trans h3))).trans (trueSF_steps falseSF trueSF))

theorem notSF_false : SFSteps (notSF ⋆ falseSF) trueSF := by
  have h1 : SFSteps (notSF ⋆ falseSF) (C_sf ⋆ I_sf ⋆ falseSF ⋆ falseSF ⋆ trueSF) :=
    C_sf_steps (C_sf ⋆ I_sf ⋆ falseSF) trueSF falseSF
  have h2 : SFSteps (C_sf ⋆ I_sf ⋆ falseSF ⋆ falseSF) (I_sf ⋆ falseSF ⋆ falseSF) :=
    C_sf_steps I_sf falseSF falseSF
  have h3 : SFSteps (I_sf ⋆ falseSF ⋆ falseSF) (falseSF ⋆ falseSF) :=
    SFSteps.appL falseSF (I_sf_steps falseSF)
  exact ((h1.trans (SFSteps.appL trueSF (h2.trans h3))).trans (falseSF_steps falseSF trueSF))

theorem andSF_steps (a b : SFTerm) : SFSteps (andSF ⋆ a ⋆ b) (a ⋆ b ⋆ falseSF) :=
  (SFSteps.appL b (C_sf_steps C_sf falseSF a)).trans (C_sf_steps a falseSF b)

theorem andSF_true (b : SFTerm) : SFSteps (andSF ⋆ trueSF ⋆ b) b :=
  (andSF_steps trueSF b).trans (trueSF_steps b falseSF)

theorem andSF_false (b : SFTerm) : SFSteps (andSF ⋆ falseSF ⋆ b) falseSF :=
  (andSF_steps falseSF b).trans (falseSF_steps b falseSF)

/-- Mockingbird `M_sf := S ⋆ I_sf ⋆ I_sf` and Turing's directed fixed-point combinator `Theta_sf`. -/
def M_sf : SFTerm := .S ⋆ I_sf ⋆ I_sf
def thetaA_sf : SFTerm := B_sf ⋆ (.S ⋆ I_sf) ⋆ M_sf
def Theta_sf : SFTerm := thetaA_sf ⋆ thetaA_sf

theorem M_sf_steps (x : SFTerm) : SFSteps (M_sf ⋆ x) (x ⋆ x) :=
  .step (.S I_sf I_sf x) (SFSteps.app (I_sf_steps x) (I_sf_steps x))

theorem Theta_sf_steps (f : SFTerm) : SFSteps (Theta_sf ⋆ f) (f ⋆ (Theta_sf ⋆ f)) := by
  have h1 : SFSteps (thetaA_sf ⋆ thetaA_sf) ((.S ⋆ I_sf) ⋆ (M_sf ⋆ thetaA_sf)) :=
    B_sf_steps (.S ⋆ I_sf) M_sf thetaA_sf
  have h2 : SFSteps ((.S ⋆ I_sf) ⋆ (M_sf ⋆ thetaA_sf) ⋆ f) ((I_sf ⋆ f) ⋆ (M_sf ⋆ thetaA_sf ⋆ f)) :=
    .single (.S I_sf (M_sf ⋆ thetaA_sf) f)
  have h3 : SFSteps ((I_sf ⋆ f) ⋆ (M_sf ⋆ thetaA_sf ⋆ f)) (f ⋆ (Theta_sf ⋆ f)) :=
    SFSteps.app (I_sf_steps f) (SFSteps.appL f (M_sf_steps thetaA_sf))
  exact ((SFSteps.appL f h1).trans h2).trans h3

/-! ### Atom & Compound Dispatch + Intensional Separation of `S K S` vs `S K K` -/

/-- `isAtom_sf`: returns `trueSF` on atoms `S, F`, and `falseSF` on factorable compounds. -/
def isAtom_sf : SFTerm := C_sf ⋆ (C_sf ⋆ .F ⋆ trueSF) ⋆ (K_sf ⋆ (K_sf ⋆ falseSF))

theorem isAtom_sf_atom {a : SFTerm} (ha : SFAtom a) : SFSteps (isAtom_sf ⋆ a) trueSF := by
  have h1 : SFSteps (isAtom_sf ⋆ a) (C_sf ⋆ .F ⋆ trueSF ⋆ a ⋆ (K_sf ⋆ (K_sf ⋆ falseSF))) :=
    C_sf_steps (C_sf ⋆ .F ⋆ trueSF) (K_sf ⋆ (K_sf ⋆ falseSF)) a
  have h2 : SFSteps (C_sf ⋆ .F ⋆ trueSF ⋆ a) (.F ⋆ a ⋆ trueSF) := C_sf_steps .F trueSF a
  have h3 : SFSteps (.F ⋆ a ⋆ trueSF ⋆ (K_sf ⋆ (K_sf ⋆ falseSF))) trueSF :=
    .single (.F_atom trueSF (K_sf ⋆ (K_sf ⋆ falseSF)) ha)
  exact (h1.trans (SFSteps.appL _ h2)).trans h3

theorem isAtom_sf_comp {u v : SFTerm} (hc : SFCompound u v) :
    SFSteps (isAtom_sf ⋆ (u ⋆ v)) falseSF := by
  have h1 : SFSteps (isAtom_sf ⋆ (u ⋆ v)) (C_sf ⋆ .F ⋆ trueSF ⋆ (u ⋆ v) ⋆ (K_sf ⋆ (K_sf ⋆ falseSF))) :=
    C_sf_steps (C_sf ⋆ .F ⋆ trueSF) (K_sf ⋆ (K_sf ⋆ falseSF)) (u ⋆ v)
  have h2 : SFSteps (C_sf ⋆ .F ⋆ trueSF ⋆ (u ⋆ v)) (.F ⋆ (u ⋆ v) ⋆ trueSF) :=
    C_sf_steps .F trueSF (u ⋆ v)
  have h3 : SFSteps (.F ⋆ (u ⋆ v) ⋆ trueSF ⋆ (K_sf ⋆ (K_sf ⋆ falseSF)))
      (K_sf ⋆ (K_sf ⋆ falseSF) ⋆ u ⋆ v) :=
    .single (.F_comp trueSF (K_sf ⋆ (K_sf ⋆ falseSF)) hc)
  have h4 : SFSteps (K_sf ⋆ (K_sf ⋆ falseSF) ⋆ u ⋆ v) falseSF :=
    (SFSteps.appL v (K_sf_steps (K_sf ⋆ falseSF) u)).trans (K_sf_steps falseSF v)
  exact ((h1.trans (SFSteps.appL _ h2)).trans h3).trans h4

/-- `snd_sf`: extracts the right child `v` from any factorable compound `u ⋆ v`. -/
def snd_sf : SFTerm := C_sf ⋆ (C_sf ⋆ .F ⋆ I_sf) ⋆ falseSF

theorem snd_sf_comp {u v : SFTerm} (hc : SFCompound u v) : SFSteps (snd_sf ⋆ (u ⋆ v)) v := by
  have h1 : SFSteps (snd_sf ⋆ (u ⋆ v)) (C_sf ⋆ .F ⋆ I_sf ⋆ (u ⋆ v) ⋆ falseSF) :=
    C_sf_steps (C_sf ⋆ .F ⋆ I_sf) falseSF (u ⋆ v)
  have h2 : SFSteps (C_sf ⋆ .F ⋆ I_sf ⋆ (u ⋆ v)) (.F ⋆ (u ⋆ v) ⋆ I_sf) :=
    C_sf_steps .F I_sf (u ⋆ v)
  have h3 : SFSteps (.F ⋆ (u ⋆ v) ⋆ I_sf ⋆ falseSF) (falseSF ⋆ u ⋆ v) :=
    .single (.F_comp I_sf falseSF hc)
  exact ((h1.trans (SFSteps.appL _ h2)).trans h3).trans (falseSF_steps u v)

/-- The two extensionally equal identity combinators `S ⋆ K_sf ⋆ S` and `S ⋆ K_sf ⋆ K_sf`. -/
def SKS_sf : SFTerm := .S ⋆ K_sf ⋆ .S
def SKK_sf : SFTerm := .S ⋆ K_sf ⋆ K_sf

theorem SKS_sf_ext (x : SFTerm) : SFSteps (SKS_sf ⋆ x) x :=
  .step (.S K_sf .S x) (K_sf_steps x (.S ⋆ x))

theorem SKK_sf_ext (x : SFTerm) : SFSteps (SKK_sf ⋆ x) x :=
  I_sf_steps x

/-- Closed `{S, F}` discriminator separating `S ⋆ K_sf ⋆ S` from `S ⋆ K_sf ⋆ K_sf`! -/
def discSKS : SFTerm := B_sf ⋆ isAtom_sf ⋆ snd_sf

/-- **`F` breaks extensionality**: `S ⋆ K_sf ⋆ S` and `S ⋆ K_sf ⋆ K_sf` both act as the identity
on every input, yet `discSKS` separates them to `trueSF` vs `falseSF`! -/
theorem discSKS_sep :
    SFSteps (discSKS ⋆ SKS_sf) trueSF ∧ SFSteps (discSKS ⋆ SKK_sf) falseSF := by
  constructor
  · have h1 := B_sf_steps isAtom_sf snd_sf SKS_sf
    have h2 : SFSteps (snd_sf ⋆ SKS_sf) .S := snd_sf_comp (.S2 K_sf .S)
    exact (h1.trans (SFSteps.appR isAtom_sf h2)).trans (isAtom_sf_atom .S)
  · have h1 := B_sf_steps isAtom_sf snd_sf SKK_sf
    have h2 : SFSteps (snd_sf ⋆ SKK_sf) K_sf := snd_sf_comp (.S2 K_sf K_sf)
    exact (h1.trans (SFSteps.appR isAtom_sf h2)).trans (isAtom_sf_comp (.F1 .F))

/-! ### Atom Discrimination (`isS_atom`: `S →* trueSF`, `F →* falseSF`) -/

def isS_arg1 : SFTerm := K_sf ⋆ (K_sf ⋆ trueSF)
def isS_arg3 : SFTerm := K_sf ⋆ (K_sf ⋆ falseSF)

/-- `isS_atom`: distinguishes the two atoms `S` (`trueSF`) and `F` (`falseSF`). -/
def isS_atom : SFTerm := C_sf ⋆ (C_sf ⋆ (C_sf ⋆ I_sf ⋆ isS_arg1) ⋆ I_sf) ⋆ isS_arg3

theorem isS_atom_apply (a : SFTerm) :
    SFSteps (isS_atom ⋆ a) (a ⋆ isS_arg1 ⋆ I_sf ⋆ isS_arg3) := by
  have h1 := C_sf_steps (C_sf ⋆ (C_sf ⋆ I_sf ⋆ isS_arg1) ⋆ I_sf) isS_arg3 a
  have h2 := C_sf_steps (C_sf ⋆ I_sf ⋆ isS_arg1) I_sf a
  have h3 := C_sf_steps I_sf isS_arg1 a
  have h4 := I_sf_steps a
  exact h1.trans (SFSteps.appL isS_arg3 (h2.trans (SFSteps.appL I_sf (h3.trans (SFSteps.appL isS_arg1 h4)))))

theorem isS_atom_S : SFSteps (isS_atom ⋆ .S) trueSF := by
  have h1 := isS_atom_apply .S
  have h2 : SFSteps (.S ⋆ isS_arg1 ⋆ I_sf ⋆ isS_arg3) ((isS_arg1 ⋆ isS_arg3) ⋆ (I_sf ⋆ isS_arg3)) :=
    .single (.S isS_arg1 I_sf isS_arg3)
  have h3 : SFSteps ((isS_arg1 ⋆ isS_arg3) ⋆ (I_sf ⋆ isS_arg3)) trueSF :=
    (SFSteps.appL (I_sf ⋆ isS_arg3) (K_sf_steps (K_sf ⋆ trueSF) isS_arg3)).trans
      (K_sf_steps trueSF (I_sf ⋆ isS_arg3))
  exact (h1.trans h2).trans h3

theorem isS_atom_F : SFSteps (isS_atom ⋆ .F) falseSF := by
  have h1 := isS_atom_apply .F
  have h2 : SFSteps (.F ⋆ isS_arg1 ⋆ I_sf ⋆ isS_arg3) (isS_arg3 ⋆ K_sf ⋆ (K_sf ⋆ trueSF)) :=
    .single (.F_comp I_sf isS_arg3 (.F2 .F (K_sf ⋆ trueSF)))
  have h3 : SFSteps (isS_arg3 ⋆ K_sf ⋆ (K_sf ⋆ trueSF)) falseSF :=
    (SFSteps.appL (K_sf ⋆ trueSF) (K_sf_steps (K_sf ⋆ falseSF) K_sf)).trans
      (K_sf_steps falseSF (K_sf ⋆ trueSF))
  exact (h1.trans h2).trans h3

/-! ## Part 3: Live Structural Equality (`eqSF`) & Live Quotation (`quoteSF` / `evalSF`) -/

/-- Reusable binary-map combinator: `onBoth op ⋆ rec ⋆ u ⋆ v →* op ⋆ (rec ⋆ u) ⋆ (rec ⋆ v)`. -/
def onBoth (op : SFTerm) : SFTerm :=
  .S ⋆ (B_sf ⋆ B_sf ⋆ (C_sf ⋆ B_sf)) ⋆ (B_sf ⋆ op)

theorem onBoth_steps (op rec u v : SFTerm) :
    SFSteps (onBoth op ⋆ rec ⋆ u ⋆ v) (op ⋆ (rec ⋆ u) ⋆ (rec ⋆ v)) := by
  have h1 : SFSteps (onBoth op ⋆ rec) ((B_sf ⋆ B_sf ⋆ (C_sf ⋆ B_sf) ⋆ rec) ⋆ (B_sf ⋆ op ⋆ rec)) :=
    .single (.S (B_sf ⋆ B_sf ⋆ (C_sf ⋆ B_sf)) (B_sf ⋆ op) rec)
  have h2 : SFSteps ((B_sf ⋆ B_sf ⋆ (C_sf ⋆ B_sf) ⋆ rec) ⋆ (B_sf ⋆ op ⋆ rec))
      (B_sf ⋆ (C_sf ⋆ B_sf ⋆ rec) ⋆ (B_sf ⋆ op ⋆ rec)) :=
    SFSteps.appL (B_sf ⋆ op ⋆ rec) (B_sf_steps B_sf (C_sf ⋆ B_sf) rec)
  have h3 : SFSteps (B_sf ⋆ (C_sf ⋆ B_sf ⋆ rec) ⋆ (B_sf ⋆ op ⋆ rec) ⋆ u)
      ((C_sf ⋆ B_sf ⋆ rec) ⋆ (B_sf ⋆ op ⋆ rec ⋆ u)) :=
    B_sf_steps (C_sf ⋆ B_sf ⋆ rec) (B_sf ⋆ op ⋆ rec) u
  have h4 : SFSteps ((C_sf ⋆ B_sf ⋆ rec) ⋆ (B_sf ⋆ op ⋆ rec ⋆ u) ⋆ v)
      (B_sf ⋆ (B_sf ⋆ op ⋆ rec ⋆ u) ⋆ rec ⋆ v) :=
    SFSteps.appL v (C_sf_steps B_sf rec (B_sf ⋆ op ⋆ rec ⋆ u))
  have h5 : SFSteps (B_sf ⋆ (B_sf ⋆ op ⋆ rec ⋆ u) ⋆ rec ⋆ v)
      ((B_sf ⋆ op ⋆ rec ⋆ u) ⋆ (rec ⋆ v)) :=
    B_sf_steps (B_sf ⋆ op ⋆ rec ⋆ u) rec v
  have h6 : SFSteps ((B_sf ⋆ op ⋆ rec ⋆ u) ⋆ (rec ⋆ v)) (op ⋆ (rec ⋆ u) ⋆ (rec ⋆ v)) :=
    SFSteps.appL (rec ⋆ v) (B_sf_steps op rec u)
  exact ((((SFSteps.appL v (SFSteps.appL u (h1.trans h2))).trans (SFSteps.appL v h3)).trans h4).trans h5).trans h6

/-! ### Part 3A: Intensional Structural Equality (`eqSF`) -/

/-- Atom-vs-atom equality: `eqAtom_sf ⋆ M ⋆ N →* trueSF` if `M = N`, `falseSF` if `M ≠ N`
for atoms `M, N ∈ {S, F}`. -/
def eqAtom_sf : SFTerm :=
  B_sf ⋆ (C_sf ⋆ B_sf ⋆ isS_atom) ⋆ (C_sf ⋆ (C_sf ⋆ isS_atom ⋆ I_sf) ⋆ notSF)

theorem eqAtom_sf_steps (M N : SFTerm) :
    SFSteps (eqAtom_sf ⋆ M ⋆ N) (isS_atom ⋆ M ⋆ I_sf ⋆ notSF ⋆ (isS_atom ⋆ N)) := by
  have h1 := B_sf_steps (C_sf ⋆ B_sf ⋆ isS_atom) (C_sf ⋆ (C_sf ⋆ isS_atom ⋆ I_sf) ⋆ notSF) M
  have h2 := C_sf_steps B_sf isS_atom (C_sf ⋆ (C_sf ⋆ isS_atom ⋆ I_sf) ⋆ notSF ⋆ M)
  have h3 := B_sf_steps (C_sf ⋆ (C_sf ⋆ isS_atom ⋆ I_sf) ⋆ notSF ⋆ M) isS_atom N
  have h4 := (C_sf_steps (C_sf ⋆ isS_atom ⋆ I_sf) notSF M).trans
    (SFSteps.appL notSF (C_sf_steps isS_atom I_sf M))
  exact ((SFSteps.appL N (h1.trans h2)).trans h3).trans (SFSteps.appL (isS_atom ⋆ N) h4)

theorem eqAtom_sf_SS : SFSteps (eqAtom_sf ⋆ .S ⋆ .S) trueSF := by
  have h1 := eqAtom_sf_steps .S .S
  have h2 : SFSteps (isS_atom ⋆ .S ⋆ I_sf ⋆ notSF) I_sf :=
    (SFSteps.appL notSF (SFSteps.appL I_sf isS_atom_S)).trans (trueSF_steps I_sf notSF)
  exact h1.trans ((SFSteps.app h2 isS_atom_S).trans (I_sf_steps trueSF))

theorem eqAtom_sf_SF : SFSteps (eqAtom_sf ⋆ .S ⋆ .F) falseSF := by
  have h1 := eqAtom_sf_steps .S .F
  have h2 : SFSteps (isS_atom ⋆ .S ⋆ I_sf ⋆ notSF) I_sf :=
    (SFSteps.appL notSF (SFSteps.appL I_sf isS_atom_S)).trans (trueSF_steps I_sf notSF)
  exact h1.trans ((SFSteps.app h2 isS_atom_F).trans (I_sf_steps falseSF))

theorem eqAtom_sf_FS : SFSteps (eqAtom_sf ⋆ .F ⋆ .S) falseSF := by
  have h1 := eqAtom_sf_steps .F .S
  have h2 : SFSteps (isS_atom ⋆ .F ⋆ I_sf ⋆ notSF) notSF :=
    (SFSteps.appL notSF (SFSteps.appL I_sf isS_atom_F)).trans (falseSF_steps I_sf notSF)
  exact h1.trans ((SFSteps.app h2 isS_atom_S).trans notSF_true)

theorem eqAtom_sf_FF : SFSteps (eqAtom_sf ⋆ .F ⋆ .F) trueSF := by
  have h1 := eqAtom_sf_steps .F .F
  have h2 : SFSteps (isS_atom ⋆ .F ⋆ I_sf ⋆ notSF) notSF :=
    (SFSteps.appL notSF (SFSteps.appL I_sf isS_atom_F)).trans (falseSF_steps I_sf notSF)
  exact h1.trans ((SFSteps.app h2 isS_atom_F).trans notSF_false)

/-- Atom branch of `eqSF`: checks if `N` is an atom and compares with `eqAtom_sf`, else `falseSF`. -/
def eqAtomN : SFTerm :=
  B_sf ⋆ (C_sf ⋆ C_sf ⋆ (K_sf ⋆ (K_sf ⋆ falseSF))) ⋆ (B_sf ⋆ (.S ⋆ .F) ⋆ eqAtom_sf)

theorem eqAtomN_steps (M N : SFTerm) :
    SFSteps (eqAtomN ⋆ M ⋆ N) (.F ⋆ N ⋆ (eqAtom_sf ⋆ M ⋆ N) ⋆ (K_sf ⋆ (K_sf ⋆ falseSF))) := by
  have h1 := B_sf_steps (C_sf ⋆ C_sf ⋆ (K_sf ⋆ (K_sf ⋆ falseSF))) (B_sf ⋆ (.S ⋆ .F) ⋆ eqAtom_sf) M
  have h2 := C_sf_steps C_sf (K_sf ⋆ (K_sf ⋆ falseSF)) (B_sf ⋆ (.S ⋆ .F) ⋆ eqAtom_sf ⋆ M)
  have h3 := C_sf_steps (B_sf ⋆ (.S ⋆ .F) ⋆ eqAtom_sf ⋆ M) (K_sf ⋆ (K_sf ⋆ falseSF)) N
  have h4 := B_sf_steps (.S ⋆ .F) eqAtom_sf M
  have h5 : SFSteps (.S ⋆ .F ⋆ (eqAtom_sf ⋆ M) ⋆ N) (.F ⋆ N ⋆ (eqAtom_sf ⋆ M ⋆ N)) :=
    .single (.S .F (eqAtom_sf ⋆ M) N)
  exact ((SFSteps.appL N (h1.trans h2)).trans h3).trans
    (SFSteps.appL (K_sf ⋆ (K_sf ⋆ falseSF)) ((SFSteps.appL N h4).trans h5))

/-- Pairwise conjunction combinator: `pairAnd ⋆ f ⋆ g ⋆ u' ⋆ v' →* andSF ⋆ (f ⋆ u') ⋆ (g ⋆ v')`. -/
def pairAnd : SFTerm :=
  B_sf ⋆ (C_sf ⋆ (B_sf ⋆ B_sf ⋆ (C_sf ⋆ B_sf))) ⋆ (B_sf ⋆ andSF)

theorem pairAnd_steps (f g u' v' : SFTerm) :
    SFSteps (pairAnd ⋆ f ⋆ g ⋆ u' ⋆ v') (andSF ⋆ (f ⋆ u') ⋆ (g ⋆ v')) := by
  have h1 := B_sf_steps (C_sf ⋆ (B_sf ⋆ B_sf ⋆ (C_sf ⋆ B_sf))) (B_sf ⋆ andSF) f
  have h2 := C_sf_steps (B_sf ⋆ B_sf ⋆ (C_sf ⋆ B_sf)) (B_sf ⋆ andSF ⋆ f) g
  have h3 := B_sf_steps B_sf (C_sf ⋆ B_sf) g
  have h4 := B_sf_steps (C_sf ⋆ B_sf ⋆ g) (B_sf ⋆ andSF ⋆ f) u'
  have h5 := C_sf_steps B_sf g (B_sf ⋆ andSF ⋆ f ⋆ u')
  have h6 := B_sf_steps (B_sf ⋆ andSF ⋆ f ⋆ u') g v'
  have h7 := B_sf_steps andSF f u'
  exact ((((((SFSteps.appL v' (SFSteps.appL u' (SFSteps.appL g h1))).trans
    (SFSteps.appL v' (SFSteps.appL u' h2))).trans
    (SFSteps.appL v' (SFSteps.appL u' (SFSteps.appL (B_sf ⋆ andSF ⋆ f) h3)))).trans
    (SFSteps.appL v' h4)).trans
    (SFSteps.appL v' h5)).trans h6).trans (SFSteps.appL (g ⋆ v') h7)

def eqPair : SFTerm := onBoth pairAnd

theorem eqPair_steps (rec u v u' v' : SFTerm) :
    SFSteps (eqPair ⋆ rec ⋆ u ⋆ v ⋆ u' ⋆ v') (andSF ⋆ (rec ⋆ u ⋆ u') ⋆ (rec ⋆ v ⋆ v')) :=
  (SFSteps.appL v' (SFSteps.appL u' (onBoth_steps pairAnd rec u v))).trans
    (pairAnd_steps (rec ⋆ u) (rec ⋆ v) u' v')

def fFalse : SFTerm := C_sf ⋆ .F ⋆ falseSF

/-- Compound branch of `eqSF`: checks `N` is compound and compares children recursively. -/
def eqComp : SFTerm := B_sf ⋆ (B_sf ⋆ (B_sf ⋆ (C_sf ⋆ fFalse))) ⋆ eqPair

theorem eqComp_steps (rec u v N : SFTerm) :
    SFSteps (eqComp ⋆ rec ⋆ u ⋆ v ⋆ N) (.F ⋆ N ⋆ falseSF ⋆ (eqPair ⋆ rec ⋆ u ⋆ v)) := by
  have h1 := B_sf_steps (B_sf ⋆ (B_sf ⋆ (C_sf ⋆ fFalse))) eqPair rec
  have h2 := B_sf_steps (B_sf ⋆ (C_sf ⋆ fFalse)) (eqPair ⋆ rec) u
  have h3 := B_sf_steps (C_sf ⋆ fFalse) (eqPair ⋆ rec ⋆ u) v
  have h4 := C_sf_steps fFalse (eqPair ⋆ rec ⋆ u ⋆ v) N
  have h5 := C_sf_steps .F falseSF N
  exact (((SFSteps.appL N (SFSteps.appL v (SFSteps.appL u h1))).trans
    (SFSteps.appL N (SFSteps.appL v h2))).trans
    (SFSteps.appL N h3)).trans (h4.trans (SFSteps.appL (eqPair ⋆ rec ⋆ u ⋆ v) h5))

def eqStep : SFTerm := B_sf ⋆ (C_sf ⋆ (.S ⋆ .F ⋆ eqAtomN)) ⋆ eqComp

theorem eqStep_steps (rec M N : SFTerm) :
    SFSteps (eqStep ⋆ rec ⋆ M ⋆ N) (.F ⋆ M ⋆ (eqAtomN ⋆ M) ⋆ (eqComp ⋆ rec) ⋆ N) := by
  have h1 := B_sf_steps (C_sf ⋆ (.S ⋆ .F ⋆ eqAtomN)) eqComp rec
  have h2 := C_sf_steps (.S ⋆ .F ⋆ eqAtomN) (eqComp ⋆ rec) M
  have h3 : SFSteps (.S ⋆ .F ⋆ eqAtomN ⋆ M) (.F ⋆ M ⋆ (eqAtomN ⋆ M)) := .single (.S .F eqAtomN M)
  exact (SFSteps.appL N ((SFSteps.appL M h1).trans h2)).trans
    (SFSteps.appL N (SFSteps.appL (eqComp ⋆ rec) h3))

/-- Closed `{S, F}` structural equality combinator `eqSF`. -/
def eqSF : SFTerm := Theta_sf ⋆ eqStep

/-- **Live Structural Equality Theorem (`eqSF_spec`)**:
for ALL normal forms `M, N` in Jay's `{S, F}` calculus (`SFNorm M`, `SFNorm N`),
`eqSF ⋆ M ⋆ N` reduces to `trueSF` if `M = N` and `falseSF` if `M ≠ N`! -/
theorem eqSF_spec : ∀ {M : SFTerm}, SFNorm M → ∀ {N : SFTerm}, SFNorm N →
    SFSteps (eqSF ⋆ M ⋆ N) (if M = N then trueSF else falseSF) := by
  intro M hM
  induction M with
  | S =>
    intro N hN
    have h0 := (SFSteps.appL N (SFSteps.appL .S (Theta_sf_steps eqStep))).trans (eqStep_steps eqSF .S N)
    have h1 : SFSteps (.F ⋆ .S ⋆ (eqAtomN ⋆ .S) ⋆ (eqComp ⋆ eqSF) ⋆ N) (eqAtomN ⋆ .S ⋆ N) :=
      SFSteps.appL N (.single (.F_atom (eqAtomN ⋆ .S) (eqComp ⋆ eqSF) .S))
    have h2 := (h0.trans h1).trans (eqAtomN_steps .S N)
    rcases sfNorm_cases hN with hat | ⟨u', v', rfl, hc', _, _⟩
    · cases hat with
      | S =>
        simp only [ite_true]
        exact h2.trans (.step (.F_atom _ _ .S) eqAtom_sf_SS)
      | F =>
        rw [if_neg (by intro h; cases h)]
        exact h2.trans (.step (.F_atom _ _ .F) eqAtom_sf_SF)
    · rw [if_neg (by intro h; cases h)]
      exact h2.trans (.step (.F_comp _ _ hc')
        ((SFSteps.appL v' (K_sf_steps (K_sf ⋆ falseSF) u')).trans (K_sf_steps falseSF v')))
  | F =>
    intro N hN
    have h0 := (SFSteps.appL N (SFSteps.appL .F (Theta_sf_steps eqStep))).trans (eqStep_steps eqSF .F N)
    have h1 : SFSteps (.F ⋆ .F ⋆ (eqAtomN ⋆ .F) ⋆ (eqComp ⋆ eqSF) ⋆ N) (eqAtomN ⋆ .F ⋆ N) :=
      SFSteps.appL N (.single (.F_atom (eqAtomN ⋆ .F) (eqComp ⋆ eqSF) .F))
    have h2 := (h0.trans h1).trans (eqAtomN_steps .F N)
    rcases sfNorm_cases hN with hat | ⟨u', v', rfl, hc', _, _⟩
    · cases hat with
      | S =>
        rw [if_neg (by intro h; cases h)]
        exact h2.trans (.step (.F_atom _ _ .S) eqAtom_sf_FS)
      | F =>
        simp only [ite_true]
        exact h2.trans (.step (.F_atom _ _ .F) eqAtom_sf_FF)
    · rw [if_neg (by intro h; cases h)]
      exact h2.trans (.step (.F_comp _ _ hc')
        ((SFSteps.appL v' (K_sf_steps (K_sf ⋆ falseSF) u')).trans (K_sf_steps falseSF v')))
  | app u v ihu ihv =>
    intro N hN
    rcases sfNorm_cases hM with hat | ⟨u0, v0, heq, hc, hu, hv⟩
    · cases hat
    · injection heq with eu ev
      subst eu; subst ev
      have h0 := (SFSteps.appL N (SFSteps.appL (u ⋆ v) (Theta_sf_steps eqStep))).trans
        (eqStep_steps eqSF (u ⋆ v) N)
      have h1 : SFSteps (.F ⋆ (u ⋆ v) ⋆ (eqAtomN ⋆ (u ⋆ v)) ⋆ (eqComp ⋆ eqSF) ⋆ N)
          (eqComp ⋆ eqSF ⋆ u ⋆ v ⋆ N) :=
        SFSteps.appL N (.single (.F_comp (eqAtomN ⋆ (u ⋆ v)) (eqComp ⋆ eqSF) hc))
      have h2 := (h0.trans h1).trans (eqComp_steps eqSF u v N)
      rcases sfNorm_cases hN with hat' | ⟨u', v', rfl, hc', hu', hv'⟩
      · cases hat' with
        | S =>
          rw [if_neg (by intro h; cases h)]
          exact h2.trans (.single (.F_atom falseSF _ .S))
        | F =>
          rw [if_neg (by intro h; cases h)]
          exact h2.trans (.single (.F_atom falseSF _ .F))
      · have h3 : SFSteps (.F ⋆ (u' ⋆ v') ⋆ falseSF ⋆ (eqPair ⋆ eqSF ⋆ u ⋆ v))
            (andSF ⋆ (eqSF ⋆ u ⋆ u') ⋆ (eqSF ⋆ v ⋆ v')) :=
          .step (.F_comp falseSF (eqPair ⋆ eqSF ⋆ u ⋆ v) hc') (eqPair_steps eqSF u v u' v')
        have hstep := h2.trans h3
        have hrecU := ihu hu hu'
        have hrecV := ihv hv hv'
        match decEq u u' with
        | isTrue hU =>
          subst hU
          match decEq v v' with
          | isTrue hV =>
            subst hV
            rw [if_pos rfl] at hrecU hrecV ⊢
            exact hstep.trans ((SFSteps.app (SFSteps.appR andSF hrecU) hrecV).trans (andSF_true trueSF))
          | isFalse hV =>
            rw [if_pos rfl] at hrecU
            rw [if_neg hV] at hrecV
            rw [if_neg (fun h => by injection h with _ e; exact hV e)]
            exact hstep.trans ((SFSteps.app (SFSteps.appR andSF hrecU) hrecV).trans (andSF_true falseSF))
        | isFalse hU =>
          rw [if_neg hU] at hrecU
          rw [if_neg (fun h => by injection h with e _; exact hU e)]
          exact hstep.trans ((SFSteps.appL (eqSF ⋆ v ⋆ v') (SFSteps.appR andSF hrecU)).trans
            (andSF_false (eqSF ⋆ v ⋆ v')))

/-! ### Part 3B: Live Quotation (`quoteSF`) & Metacircular Self-Interpreter (`evalSF`) -/

/-- Scott/Church 3-handler AST constructors in `{S, F}`. -/
def astS : SFTerm := B_sf ⋆ K_sf ⋆ K_sf
def astF : SFTerm := K_sf ⋆ K_sf
def mkAstApp (qf qa : SFTerm) : SFTerm := K_sf ⋆ (K_sf ⋆ (C_sf ⋆ (C_sf ⋆ I_sf ⋆ qf) ⋆ qa))

/-- Injective AST encoding `astSF : SFTerm → SFTerm` in `{S, F}`. -/
def astSF : SFTerm → SFTerm
  | .S => astS
  | .F => astF
  | .app f a => mkAstApp (astSF f) (astSF a)

theorem astS_steps (hS hF hApp : SFTerm) : SFSteps (astS ⋆ hS ⋆ hF ⋆ hApp) hS :=
  ((SFSteps.appL hApp (SFSteps.appL hF (B_sf_steps K_sf K_sf hS))).trans
    (SFSteps.appL hApp (K_sf_steps (K_sf ⋆ hS) hF))).trans (K_sf_steps hS hApp)

theorem astF_steps (hS hF hApp : SFTerm) : SFSteps (astF ⋆ hS ⋆ hF ⋆ hApp) hF :=
  (SFSteps.appL hApp (SFSteps.appL hF (K_sf_steps K_sf hS))).trans (K_sf_steps hF hApp)

theorem mkAstApp_steps (qf qa hS hF hApp : SFTerm) :
    SFSteps (mkAstApp qf qa ⋆ hS ⋆ hF ⋆ hApp) (hApp ⋆ qf ⋆ qa) := by
  have h1 := SFSteps.appL hApp (SFSteps.appL hF (K_sf_steps (K_sf ⋆ (C_sf ⋆ (C_sf ⋆ I_sf ⋆ qf) ⋆ qa)) hS))
  have h2 := K_sf_steps (C_sf ⋆ (C_sf ⋆ I_sf ⋆ qf) ⋆ qa) hF
  have h3 := C_sf_steps (C_sf ⋆ I_sf ⋆ qf) qa hApp
  have h4 := SFSteps.appL qa (C_sf_steps I_sf qf hApp)
  have h5 := SFSteps.appL qa (SFSteps.appL qf (I_sf_steps hApp))
  exact (((h1.trans (SFSteps.appL hApp h2)).trans h3).trans h4).trans h5

/-- `astSF` is injective on ALL `SFTerm`s. -/
theorem astSF_inj : ∀ {M N : SFTerm}, astSF M = astSF N → M = N := by
  intro M
  induction M with
  | S =>
    intro N heq
    cases N with
    | S => rfl
    | F => exact absurd heq (by decide)
    | app _ _ => simp [astSF, astS, mkAstApp, B_sf, K_sf] at heq
  | F =>
    intro N heq
    cases N with
    | S => exact absurd heq (by decide)
    | F => rfl
    | app _ _ => simp [astSF, astF, mkAstApp, K_sf] at heq
  | app f a ihf iha =>
    intro N heq
    cases N with
    | S => simp [astSF, astS, mkAstApp, B_sf, K_sf] at heq
    | F => simp [astSF, astF, mkAstApp, K_sf] at heq
    | app f' a' =>
      simp only [astSF, mkAstApp] at heq
      injection heq with _ h1
      injection h1 with _ h2
      injection h2 with h3 ha_eq
      injection h3 with _ hf_eq
      injection hf_eq with _ hf_eq'
      rw [ihf hf_eq', iha ha_eq]

/-- Combinator constructor `mkAstAppComb ⋆ qf ⋆ qa →* mkAstApp qf qa`. -/
def pairSF : SFTerm := B_sf ⋆ C_sf ⋆ (C_sf ⋆ I_sf)
def mkAstAppComb : SFTerm := B_sf ⋆ (B_sf ⋆ (B_sf ⋆ K_sf ⋆ K_sf)) ⋆ pairSF

theorem mkAstAppComb_steps (qf qa : SFTerm) :
    SFSteps (mkAstAppComb ⋆ qf ⋆ qa) (mkAstApp qf qa) := by
  have h1 := B_sf_steps (B_sf ⋆ (B_sf ⋆ K_sf ⋆ K_sf)) pairSF qf
  have h2 := B_sf_steps (B_sf ⋆ K_sf ⋆ K_sf) (pairSF ⋆ qf) qa
  have h3 := B_sf_steps K_sf K_sf (pairSF ⋆ qf ⋆ qa)
  have h4 : SFSteps (pairSF ⋆ qf ⋆ qa) (C_sf ⋆ (C_sf ⋆ I_sf ⋆ qf) ⋆ qa) :=
    SFSteps.appL qa (B_sf_steps C_sf (C_sf ⋆ I_sf) qf)
  exact ((SFSteps.appL qa h1).trans h2).trans (h3.trans (SFSteps.appR K_sf (SFSteps.appR K_sf h4)))

/-- Live quotation combinator `quoteSF := Theta_sf ⋆ quoteStep`. -/
def quoteAtom : SFTerm := C_sf ⋆ (C_sf ⋆ isS_atom ⋆ astS) ⋆ astF
def quoteComp : SFTerm := onBoth mkAstAppComb
def quoteStep : SFTerm := B_sf ⋆ (C_sf ⋆ (.S ⋆ .F ⋆ quoteAtom)) ⋆ quoteComp
def quoteSF : SFTerm := Theta_sf ⋆ quoteStep

theorem quoteAtom_S : SFSteps (quoteAtom ⋆ .S) astS :=
  ((C_sf_steps (C_sf ⋆ isS_atom ⋆ astS) astF .S).trans
    (SFSteps.appL astF (C_sf_steps isS_atom astS .S))).trans
    ((SFSteps.appL astF (SFSteps.appL astS isS_atom_S)).trans (trueSF_steps astS astF))

theorem quoteAtom_F : SFSteps (quoteAtom ⋆ .F) astF :=
  ((C_sf_steps (C_sf ⋆ isS_atom ⋆ astS) astF .F).trans
    (SFSteps.appL astF (C_sf_steps isS_atom astS .F))).trans
    ((SFSteps.appL astF (SFSteps.appL astS isS_atom_F)).trans (falseSF_steps astS astF))

theorem quoteStep_steps (rec M : SFTerm) :
    SFSteps (quoteStep ⋆ rec ⋆ M) (.F ⋆ M ⋆ (quoteAtom ⋆ M) ⋆ (quoteComp ⋆ rec)) := by
  have h1 := B_sf_steps (C_sf ⋆ (.S ⋆ .F ⋆ quoteAtom)) quoteComp rec
  have h2 := C_sf_steps (.S ⋆ .F ⋆ quoteAtom) (quoteComp ⋆ rec) M
  have h3 : SFSteps (.S ⋆ .F ⋆ quoteAtom ⋆ M) (.F ⋆ M ⋆ (quoteAtom ⋆ M)) :=
    .single (.S .F quoteAtom M)
  exact ((SFSteps.appL M h1).trans h2).trans (SFSteps.appL (quoteComp ⋆ rec) h3)

/-- **Live Quotation Theorem (`quoteSF_spec`)**:
for EVERY normal form `M` of Jay's `{S, F}` calculus (`SFNorm M`), `quoteSF ⋆ M →* astSF M`! -/
theorem quoteSF_spec : ∀ {M : SFTerm}, SFNorm M → SFSteps (quoteSF ⋆ M) (astSF M) := by
  intro M hM
  induction M with
  | S =>
    have h0 := (SFSteps.appL .S (Theta_sf_steps quoteStep)).trans (quoteStep_steps quoteSF .S)
    exact h0.trans (.step (.F_atom (quoteAtom ⋆ .S) (quoteComp ⋆ quoteSF) .S) quoteAtom_S)
  | F =>
    have h0 := (SFSteps.appL .F (Theta_sf_steps quoteStep)).trans (quoteStep_steps quoteSF .F)
    exact h0.trans (.step (.F_atom (quoteAtom ⋆ .F) (quoteComp ⋆ quoteSF) .F) quoteAtom_F)
  | app u v ihu ihv =>
    rcases sfNorm_cases hM with hat | ⟨u0, v0, heq, hc, hu, hv⟩
    · cases hat
    · injection heq with eu ev
      subst eu; subst ev
      have h0 := (SFSteps.appL (u ⋆ v) (Theta_sf_steps quoteStep)).trans (quoteStep_steps quoteSF (u ⋆ v))
      have h1 : SFSteps (.F ⋆ (u ⋆ v) ⋆ (quoteAtom ⋆ (u ⋆ v)) ⋆ (quoteComp ⋆ quoteSF))
          (quoteComp ⋆ quoteSF ⋆ u ⋆ v) :=
        .single (.F_comp (quoteAtom ⋆ (u ⋆ v)) (quoteComp ⋆ quoteSF) hc)
      have h2 := onBoth_steps mkAstAppComb quoteSF u v
      have h3 := SFSteps.app (SFSteps.appR mkAstAppComb (ihu hu)) (ihv hv)
      exact (((h0.trans h1).trans h2).trans h3).trans (mkAstAppComb_steps (astSF u) (astSF v))

/-- Live self-interpreter `evalSF := Theta_sf ⋆ evalStep` for `astSF`. -/
def evalDispatch : SFTerm := C_sf ⋆ (C_sf ⋆ I_sf ⋆ .S) ⋆ .F
def evalComp : SFTerm := onBoth I_sf
def evalStep : SFTerm := B_sf ⋆ (C_sf ⋆ evalDispatch) ⋆ evalComp
def evalSF : SFTerm := Theta_sf ⋆ evalStep

theorem evalStep_steps (rec q : SFTerm) :
    SFSteps (evalStep ⋆ rec ⋆ q) (q ⋆ .S ⋆ .F ⋆ (evalComp ⋆ rec)) := by
  have h1 := B_sf_steps (C_sf ⋆ evalDispatch) evalComp rec
  have h2 := C_sf_steps evalDispatch (evalComp ⋆ rec) q
  have h3 := (C_sf_steps (C_sf ⋆ I_sf ⋆ .S) .F q).trans
    (SFSteps.appL .F ((C_sf_steps I_sf .S q).trans (SFSteps.appL .S (I_sf_steps q))))
  exact ((SFSteps.appL q h1).trans h2).trans (SFSteps.appL (evalComp ⋆ rec) h3)

/-- **Self-Interpreter Theorem (`evalSF_spec`)**:
`evalSF ⋆ (astSF M) →* M` for EVERY `M : SFTerm` (normalizing or divergent!). -/
theorem evalSF_spec : ∀ (M : SFTerm), SFSteps (evalSF ⋆ astSF M) M
  | .S =>
    ((SFSteps.appL astS (Theta_sf_steps evalStep)).trans (evalStep_steps evalSF astS)).trans
      (astS_steps .S .F (evalComp ⋆ evalSF))
  | .F =>
    ((SFSteps.appL astF (Theta_sf_steps evalStep)).trans (evalStep_steps evalSF astF)).trans
      (astF_steps .S .F (evalComp ⋆ evalSF))
  | .app f a =>
    let h0 := (SFSteps.appL (mkAstApp (astSF f) (astSF a)) (Theta_sf_steps evalStep)).trans
      (evalStep_steps evalSF (mkAstApp (astSF f) (astSF a)))
    let h1 := mkAstApp_steps (astSF f) (astSF a) .S .F (evalComp ⋆ evalSF)
    let h2 := (onBoth_steps I_sf evalSF (astSF f) (astSF a)).trans
      (SFSteps.appL (evalSF ⋆ astSF a) (I_sf_steps (evalSF ⋆ astSF f)))
    let h3 := SFSteps.app (evalSF_spec f) (evalSF_spec a)
    ((h0.trans h1).trans h2).trans h3

/-- **Metacircular Live Round-Trip (`evalSF_quoteSF_roundtrip`)**:
for EVERY normal form `M` in `{S, F}`, `evalSF ⋆ (quoteSF ⋆ M) →* M`! -/
theorem evalSF_quoteSF_roundtrip {M : SFTerm} (hM : SFNorm M) :
    SFSteps (evalSF ⋆ (quoteSF ⋆ M)) M :=
  (SFSteps.appR evalSF (quoteSF_spec hM)).trans (evalSF_spec M)

/-- Combined summary theorem of `Ski.SFReify`. -/
theorem sfReify_summary :
    -- 1. Exact characterization of `{S, F}` normal forms
    (∀ M, SFNorm M ↔ (∀ u, ¬ SFStep M u)) ∧
    -- 2. Full 3-axis cube collapse (`K, I, B, C, W, Θ` from `{S, F}`)
    ((∀ x y, SFSteps (K_sf ⋆ x ⋆ y) x) ∧
     (∀ x, SFSteps (I_sf ⋆ x) x) ∧
     (∀ x y z, SFSteps (B_sf ⋆ x ⋆ y ⋆ z) (x ⋆ (y ⋆ z))) ∧
     (∀ x y z, SFSteps (C_sf ⋆ x ⋆ y ⋆ z) (x ⋆ z ⋆ y)) ∧
     (∀ x y, SFSteps (W_sf ⋆ x ⋆ y) (x ⋆ y ⋆ y)) ∧
     (∀ f, SFSteps (Theta_sf ⋆ f) (f ⋆ (Theta_sf ⋆ f)))) ∧
    -- 3. Intensional separation of extensionally equal `S K S` vs `S K K`
    ((∀ x, SFSteps (SKS_sf ⋆ x) x) ∧ (∀ x, SFSteps (SKK_sf ⋆ x) x) ∧
     SFSteps (discSKS ⋆ SKS_sf) trueSF ∧ SFSteps (discSKS ⋆ SKK_sf) falseSF) ∧
    -- 4. Live structural equality on ALL `{S, F}` normal forms
    (∀ M, SFNorm M → ∀ N, SFNorm N → SFSteps (eqSF ⋆ M ⋆ N) (if M = N then trueSF else falseSF)) ∧
    -- 5. Live quotation & metacircular round-trip on ALL `{S, F}` normal forms
    ((∀ M N, astSF M = astSF N → M = N) ∧
     (∀ M, SFNorm M → SFSteps (quoteSF ⋆ M) (astSF M)) ∧
     (∀ M, SFSteps (evalSF ⋆ astSF M) M) ∧
     (∀ M, SFNorm M → SFSteps (evalSF ⋆ (quoteSF ⋆ M)) M)) :=
  ⟨sfNorm_iff_normal,
   ⟨K_sf_steps, I_sf_steps, B_sf_steps, C_sf_steps, W_sf_steps, Theta_sf_steps⟩,
   ⟨SKS_sf_ext, SKK_sf_ext, discSKS_sep.1, discSKS_sep.2⟩,
   fun _ hM _ hN => eqSF_spec hM hN,
   ⟨fun _ _ h => astSF_inj h, fun _ hM => quoteSF_spec hM, evalSF_spec, fun _ hM => evalSF_quoteSF_roundtrip hM⟩⟩

end SFReify
