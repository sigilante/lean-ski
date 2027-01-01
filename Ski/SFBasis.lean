import Ski.SFConfluence

/-!
# Single-Combinator Intensional Basis (`S ⋆ F`) & Structural Primitives in Jay's `{S, F}` Calculus

Extending `Ski/SFReify.lean` and `Ski/SFConfluence.lean`, this module establishes two sharp
intensional theorems for Barry Jay's `{S, F}` calculus, all strictly constructive
(`{propext}` / `{propext, Quot.sound}` only, zero `Classical.choice`, zero `native_decide`).
See also Barry Jay's Coq formalization of SF-calculus (`https://github.com/Barry-Jay/SF`):

## Part 1 — Unique Minimal Single-Combinator Intensional Basis (`X2 := S ⋆ F`, Size 2!)
- `SFGen X t`: applicative closure of a single combinator `X : SFTerm`.
- `sfSize t`: leaf count of `t : SFTerm`.
- **`X2_generates_F`** (7 steps!) & **`X2_generates_S`** (2 further steps via `F`-factorization
  of `X2 = S ⋆ F`!): the 2-leaf combinator `X2 := .S ⋆ .F` generates both `.F` and `.S` in `SFGen X2`.
- **`single_combinator_SF_complete`**: every `t : SFTerm` is `SFConv`-equivalent (in fact
  `SFSteps`-reachable!) from a term in `SFGen (.S ⋆ .F)` — a **2-leaf** single-combinator universal
  intensional basis generating `S, F, K, I, B, C, W, Θ`, `eqSF`, and normal-form `quoteSF`!
- **`X3 := .F ⋆ (.F ⋆ .S)`** (3 leaves): ultra-compact 3-leaf basis (`X3_complete`) generating `.S`
  in 3 steps (`(X3 ⋆ X3) ⋆ (X3 ⋆ X3) →* .S`) and `.F` in 6 steps (`(((X3 ⋆ X3) ⋆ X3) ⋆ X3) ⋆ X3 →* .F`).
- **Sharp Lower Bounds & Uniqueness at Size `≤ 2`**:
  - `pureS_sf_not_complete` (`.S`, `.S ⋆ .S` cannot generate `.F`),
  - `pureF_sf_not_complete` (`.F`, `.F ⋆ .F` cannot generate `.S`),
  - `FS_not_complete` (`.F ⋆ .S` acts as `K` and preserves `OnlyFS`, so it cannot generate `.S`),
  - **`sf_unique_min_single_basis`**: `∀ X, sfSize X ≤ 2 → ((∀ t, ∃ e, SFGen X e ∧ SFConv e t) ↔ X = .S ⋆ .F)`.

## Part 2 — Intensional Destructors (`isCompoundSF`, `leftSF`, `rightSF`) & Live Structural Size (`sizeSF`)
- **`isCompoundSF`** (`isComp` of Jay & Given-Wilson, p. 9): closed `{S, F}` term returning
  `falseSF` on atoms and `trueSF` on compounds (companion to `SFReify.isAtom_sf`).
- **`leftSF`** & **`rightSF`** (`car` / `cdr` of Jay & Given-Wilson, p. 9): live intensional
  destructors extracting the left and right components of any factorable compound
  (`SFCompound u v → SFSteps (leftSF ⋆ (u ⋆ v)) u ∧ SFSteps (rightSF ⋆ (u ⋆ v)) v`).
- **`sizeSF`**: closed `{S, F}` term computing the exact leaf count `sfSize M` of ANY normal
  `SFTerm` as a Church numeral (`∀ M f x, SFNorm M → SFSteps (sizeSF ⋆ M ⋆ f ⋆ x) (iterApp f (sfSize M) x)`),
  with corollary **`sizeSF_sep_SKS_SKK`** distinguishing extensionally equal `S K S` (4 leaves)
  from `S K K` (5 leaves).
-/

namespace SFBasis
open SFReify SFConfluence

/-! ## Part 1: Single-Combinator Intensional Basis (`S ⋆ F`) & Sharp Size-2 Uniqueness -/

section Part1SingleBasis

/-- Leaf count of an `SFTerm`. -/
def sfSize : SFTerm → Nat
  | .S => 1
  | .F => 1
  | .app f a => sfSize f + sfSize a

theorem sfSize_pos : ∀ t : SFTerm, 1 ≤ sfSize t
  | .S => Nat.le_refl 1
  | .F => Nat.le_refl 1
  | .app f a => by
    have hf := sfSize_pos f
    have ha := sfSize_pos a
    simp only [sfSize]; omega

/-- Applicative closure of a single combinator `X : SFTerm`. -/
inductive SFGen (X : SFTerm) : SFTerm → Prop
  | base : SFGen X X
  | app {f a : SFTerm} : SFGen X f → SFGen X a → SFGen X (f ⋆ a)

/-- The unique 2-leaf single-combinator intensional basis `X2 := S ⋆ F`. -/
def X2 : SFTerm := .S ⋆ .F

/-- Explicit 8-copy `SFGen X2` expression reducing to `.F` in 7 steps. -/
def eF2 : SFTerm :=
  let A := X2 ⋆ X2
  let B := A ⋆ X2
  A ⋆ B ⋆ B

/-- Explicit `SFGen X2` expression reducing to `.S` via 2-step `F`-factorization of `X2 = S ⋆ F`. -/
def eS2 : SFTerm := eF2 ⋆ X2 ⋆ eF2 ⋆ (eF2 ⋆ eF2)

theorem eF2_gen : SFGen X2 eF2 := by
  have hA : SFGen X2 (X2 ⋆ X2) := .app .base .base
  have hB : SFGen X2 ((X2 ⋆ X2) ⋆ X2) := .app hA .base
  exact .app (.app hA hB) hB

theorem eS2_gen : SFGen X2 eS2 :=
  .app (.app (.app eF2_gen .base) eF2_gen) (.app eF2_gen eF2_gen)

/-- `eF2 →* .F` in 7 explicit `SFStep`s. -/
theorem eF2_steps_F : SFSteps eF2 .F := by
  let A := X2 ⋆ X2
  let B := A ⋆ X2
  -- Step 1: S F (S F) B B → F B (S F B) B
  have h1 : SFStep (A ⋆ B ⋆ B) (.F ⋆ B ⋆ (X2 ⋆ B) ⋆ B) :=
    .appL B (.S .F X2 B)
  -- Step 2: inside first arg of F, B = S F (S F) (S F) → F (S F) (S F (S F))
  have h2 : SFStep (.F ⋆ B ⋆ (X2 ⋆ B) ⋆ B) (.F ⋆ (.F ⋆ X2 ⋆ A) ⋆ (X2 ⋆ B) ⋆ B) :=
    .appL B (.appL (X2 ⋆ B) (.appR .F (.S .F X2 X2)))
  -- Step 3: F (F X2 A) (X2 B) B → B (F X2) A  (since F X2 A is SFCompound (F X2) A)
  have h3 : SFStep (.F ⋆ (.F ⋆ X2 ⋆ A) ⋆ (X2 ⋆ B) ⋆ B) (B ⋆ (.F ⋆ X2) ⋆ A) :=
    .F_comp (X2 ⋆ B) B (.F2 X2 A)
  -- Step 4: B = S F X2 X2 → F X2 A
  have h4 : SFStep (B ⋆ (.F ⋆ X2) ⋆ A) (.F ⋆ X2 ⋆ A ⋆ (.F ⋆ X2) ⋆ A) :=
    .appL A (.appL (.F ⋆ X2) (.S .F X2 X2))
  -- Step 5: F X2 A (F X2) → (F X2) S F  (since X2 = S F is SFCompound S F)
  have h5 : SFStep (.F ⋆ X2 ⋆ A ⋆ (.F ⋆ X2) ⋆ A) (.F ⋆ X2 ⋆ .S ⋆ .F ⋆ A) :=
    .appL A (.F_comp A (.F ⋆ X2) (.S1 .F))
  -- Step 6: F X2 S F → F S F
  have h6 : SFStep (.F ⋆ X2 ⋆ .S ⋆ .F ⋆ A) (.F ⋆ .S ⋆ .F ⋆ A) :=
    .appL A (.F_comp .S .F (.S1 .F))
  -- Step 7: F S F A → F  (since S is SFAtom)
  have h7 : SFStep (.F ⋆ .S ⋆ .F ⋆ A) .F :=
    .F_atom .F A .S
  exact .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6 (.single h7))))))

/-- `eS2 →* .S` by reducing `eF2 →* .F` and factoring `X2 = .S ⋆ .F` in 2 steps. -/
theorem eS2_steps_S : SFSteps eS2 .S := by
  have hF : SFSteps eS2 (.F ⋆ X2 ⋆ .F ⋆ (.F ⋆ .F)) :=
    SFSteps.app (SFSteps.app (SFSteps.appL X2 eF2_steps_F) eF2_steps_F)
      (SFSteps.app eF2_steps_F eF2_steps_F)
  have h1 : SFStep (.F ⋆ X2 ⋆ .F ⋆ (.F ⋆ .F)) ((.F ⋆ .F) ⋆ .S ⋆ .F) :=
    .F_comp .F (.F ⋆ .F) (.S1 .F)
  have h2 : SFStep ((.F ⋆ .F) ⋆ .S ⋆ .F) .S :=
    .F_atom .S .F .F
  exact hF.trans (.step h1 (.single h2))

theorem X2_generates_F : ∃ e, SFGen X2 e ∧ SFSteps e .F := ⟨eF2, eF2_gen, eF2_steps_F⟩
theorem X2_generates_S : ∃ e, SFGen X2 e ∧ SFSteps e .S := ⟨eS2, eS2_gen, eS2_steps_S⟩

/-- **Single-Combinator Intensional Completeness (`S ⋆ F`)**: every `SFTerm` is `SFSteps`-reachable
(hence `SFConv`-equivalent) from an element of `SFGen (.S ⋆ .F)`. -/
theorem single_combinator_SF_complete_steps (t : SFTerm) :
    ∃ e, SFGen X2 e ∧ SFSteps e t := by
  induction t with
  | S => exact X2_generates_S
  | F => exact X2_generates_F
  | app f a ihf iha =>
    rcases ihf with ⟨ef, hgf, hsf⟩
    rcases iha with ⟨ea, hga, hsa⟩
    exact ⟨ef ⋆ ea, .app hgf hga, SFSteps.app hsf hsa⟩

theorem single_combinator_SF_complete (t : SFTerm) :
    ∃ e, SFGen X2 e ∧ SFConv e t := by
  rcases single_combinator_SF_complete_steps t with ⟨e, hg, hs⟩
  exact ⟨e, hg, sfconv_of_sfsteps hs⟩

/-! ### Ultra-Compact 3-Leaf Basis `X3 := F ⋆ (F ⋆ S)` (3-step `S`, 6-step `F`) -/

def X3 : SFTerm := .F ⋆ (.F ⋆ .S)
def eS3 : SFTerm := (X3 ⋆ X3) ⋆ (X3 ⋆ X3)
def eF3 : SFTerm := (((X3 ⋆ X3) ⋆ X3) ⋆ X3) ⋆ X3

theorem eS3_gen : SFGen X3 eS3 := .app (.app .base .base) (.app .base .base)
theorem eF3_gen : SFGen X3 eF3 := .app (.app (.app (.app .base .base) .base) .base) .base

theorem eS3_steps_S : SFSteps eS3 .S := by
  have h1 : SFStep eS3 ((X3 ⋆ X3) ⋆ .F ⋆ .S) := .F_comp X3 (X3 ⋆ X3) (.F1 .S)
  have h2 : SFStep ((X3 ⋆ X3) ⋆ .F ⋆ .S) (.F ⋆ .F ⋆ .S ⋆ .S) := .appL .S (.F_comp X3 .F (.F1 .S))
  have h3 : SFStep (.F ⋆ .F ⋆ .S ⋆ .S) .S := .F_atom .S .S .F
  exact .step h1 (.step h2 (.single h3))

theorem eF3_steps_F : SFSteps eF3 .F := by
  have h1 : SFStep eF3 ((X3 ⋆ .F ⋆ .S) ⋆ X3 ⋆ X3) :=
    .appL X3 (.appL X3 (.F_comp X3 X3 (.F1 .S)))
  have h2 : SFStep ((X3 ⋆ .F ⋆ .S) ⋆ X3 ⋆ X3) ((.S ⋆ .F ⋆ .S) ⋆ X3 ⋆ X3) :=
    .appL X3 (.appL X3 (.F_comp .F .S (.F1 .S)))
  have h3 : SFStep ((.S ⋆ .F ⋆ .S) ⋆ X3 ⋆ X3) (((.F ⋆ X3) ⋆ (.S ⋆ X3)) ⋆ X3) :=
    .appL X3 (.S .F .S X3)
  have h4 : SFStep (((.F ⋆ X3) ⋆ (.S ⋆ X3)) ⋆ X3) (X3 ⋆ .F ⋆ (.F ⋆ .S)) :=
    .F_comp (.S ⋆ X3) X3 (.F1 (.F ⋆ .S))
  have h5 : SFStep (X3 ⋆ .F ⋆ (.F ⋆ .S)) ((.F ⋆ .S) ⋆ .F ⋆ .S) :=
    .F_comp .F (.F ⋆ .S) (.F1 .S)
  have h6 : SFStep ((.F ⋆ .S) ⋆ .F ⋆ .S) .F :=
    .F_atom .F .S .S
  exact .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.single h6)))))

/-- Every `t : SFTerm` is `SFSteps`-reachable from `SFGen X3` (3-leaf basis completeness). -/
theorem X3_complete (t : SFTerm) : ∃ e, SFGen X3 e ∧ SFSteps e t := by
  induction t with
  | S => exact ⟨eS3, eS3_gen, eS3_steps_S⟩
  | F => exact ⟨eF3, eF3_gen, eF3_steps_F⟩
  | app f a ihf iha =>
    rcases ihf with ⟨ef, hgf, hsf⟩
    rcases iha with ⟨ea, hga, hsa⟩
    exact ⟨ef ⋆ ea, .app hgf hga, SFSteps.app hsf hsa⟩

/-! ### Sharp Lower Bounds & Uniqueness at Size `≤ 2` -/

/-- Pure-`S` fragment of `SFTerm` (contains no `.F`). -/
inductive PureS_sf : SFTerm → Prop
  | S : PureS_sf .S
  | app {f a : SFTerm} : PureS_sf f → PureS_sf a → PureS_sf (f ⋆ a)

theorem pureS_sf_ne_F {t : SFTerm} (h : PureS_sf t) : t ≠ .F := by
  cases h <;> intro hc <;> cases hc

theorem pureS_sf_step {t u : SFTerm} (ht : PureS_sf t) (hs : SFStep t u) : PureS_sf u := by
  induction hs with
  | S x y z =>
    cases ht with
    | app h1 hz =>
      cases h1 with
      | app h2 hy =>
        cases h2 with
        | app _ hx => exact .app (.app hx hz) (.app hy hz)
  | F_atom _ _ _ =>
    cases ht with
    | app h1 _ =>
      cases h1 with
      | app h2 _ =>
        cases h2 with
        | app hF _ => exact False.elim (pureS_sf_ne_F hF rfl)
  | F_comp _ _ _ =>
    cases ht with
    | app h1 _ =>
      cases h1 with
      | app h2 _ =>
        cases h2 with
        | app hF _ => exact False.elim (pureS_sf_ne_F hF rfl)
  | appL _ _ ih =>
    cases ht with
    | app hf ha => exact .app (ih hf) ha
  | appR _ _ ih =>
    cases ht with
    | app hf ha => exact .app hf (ih ha)

theorem pureS_sf_steps {t u : SFTerm} (ht : PureS_sf t) (hs : SFSteps t u) : PureS_sf u := by
  induction hs with
  | refl => exact ht
  | step h _ ih => exact ih (pureS_sf_step ht h)

theorem pureS_sf_gen {X t : SFTerm} (hX : PureS_sf X) (hg : SFGen X t) : PureS_sf t := by
  induction hg with
  | base => exact hX
  | app _ _ ihf iha => exact .app ihf iha

theorem pureS_sf_not_complete {X : SFTerm} (hX : PureS_sf X) :
    ¬ (∃ e, SFGen X e ∧ SFConv e .F) := by
  rintro ⟨e, hg, hconv⟩
  have hsteps : SFSteps e .F := sfconv_to_normal .F hconv
  exact pureS_sf_ne_F (pureS_sf_steps (pureS_sf_gen hX hg) hsteps) rfl

/-- Pure-`F` fragment of `SFTerm` (contains no `.S`). -/
inductive PureF_sf : SFTerm → Prop
  | F : PureF_sf .F
  | app {f a : SFTerm} : PureF_sf f → PureF_sf a → PureF_sf (f ⋆ a)

theorem pureF_sf_ne_S {t : SFTerm} (h : PureF_sf t) : t ≠ .S := by
  cases h <;> intro hc <;> cases hc

theorem pureF_sf_step {t u : SFTerm} (ht : PureF_sf t) (hs : SFStep t u) : PureF_sf u := by
  induction hs with
  | S _ _ _ =>
    cases ht with
    | app h1 _ =>
      cases h1 with
      | app h2 _ =>
        cases h2 with
        | app hS _ => exact False.elim (pureF_sf_ne_S hS rfl)
  | F_atom _ _ _ =>
    cases ht with
    | app h1 _ =>
      cases h1 with
      | app _ hy => exact hy
  | F_comp _ _ _ =>
    cases ht with
    | app h1 hz =>
      cases h1 with
      | app h2 _ =>
        cases h2 with
        | app _ huv =>
          cases huv with
          | app hu hv => exact .app (.app hz hu) hv
  | appL _ _ ih =>
    cases ht with
    | app hf ha => exact .app (ih hf) ha
  | appR _ _ ih =>
    cases ht with
    | app hf ha => exact .app hf (ih ha)

theorem pureF_sf_steps {t u : SFTerm} (ht : PureF_sf t) (hs : SFSteps t u) : PureF_sf u := by
  induction hs with
  | refl => exact ht
  | step h _ ih => exact ih (pureF_sf_step ht h)

theorem pureF_sf_gen {X t : SFTerm} (hX : PureF_sf X) (hg : SFGen X t) : PureF_sf t := by
  induction hg with
  | base => exact hX
  | app _ _ ihf iha => exact .app ihf iha

theorem pureF_sf_not_complete {X : SFTerm} (hX : PureF_sf X) :
    ¬ (∃ e, SFGen X e ∧ SFConv e .S) := by
  rintro ⟨e, hg, hconv⟩
  have hsteps : SFSteps e .S := sfconv_to_normal .S hconv
  exact pureF_sf_ne_S (pureF_sf_steps (pureF_sf_gen hX hg) hsteps) rfl

/-- `OnlyFS t`: terms built purely from the atomic unit `.F ⋆ .S` (which behaves as `K`). -/
inductive OnlyFS : SFTerm → Prop
  | unit : OnlyFS (.F ⋆ .S)
  | app {f a : SFTerm} : OnlyFS f → OnlyFS a → OnlyFS (f ⋆ a)

theorem onlyFS_ne_S {t : SFTerm} (h : OnlyFS t) : t ≠ .S := by cases h <;> intro hc <;> cases hc
theorem onlyFS_ne_F {t : SFTerm} (h : OnlyFS t) : t ≠ .F := by cases h <;> intro hc <;> cases hc
theorem onlyFS_ne_S1 {t x : SFTerm} (h : OnlyFS t) : t ≠ .S ⋆ x := by
  cases h with
  | unit => intro hc; cases hc
  | app hf _ => intro hc; cases hc; exact onlyFS_ne_S hf rfl
theorem onlyFS_ne_S2 {t x y : SFTerm} (h : OnlyFS t) : t ≠ .S ⋆ x ⋆ y := by
  cases h with
  | unit => intro hc; cases hc
  | app hf _ => intro hc; cases hc; exact onlyFS_ne_S1 hf rfl
theorem onlyFS_ne_F_comp {t u v : SFTerm} (h : OnlyFS t) : t ≠ .F ⋆ (u ⋆ v) := by
  cases h with
  | unit => intro hc; cases hc
  | app hf _ => intro hc; cases hc; exact onlyFS_ne_F hf rfl

theorem onlyFS_step {t u : SFTerm} (ht : OnlyFS t) (hs : SFStep t u) : OnlyFS u := by
  induction hs with
  | S _ _ _ =>
    cases ht with
    | app h1 _ => exact False.elim (onlyFS_ne_S2 h1 rfl)
  | F_atom _ _ _ =>
    cases ht with
    | app h1 _ =>
      cases h1 with
      | app _ hy => exact hy
  | F_comp _ _ _ =>
    cases ht with
    | app h1 _ =>
      cases h1 with
      | app h2 _ => exact False.elim (onlyFS_ne_F_comp h2 rfl)
  | appL _ s ih =>
    cases ht with
    | unit => cases s
    | app hf ha => exact .app (ih hf) ha
  | appR _ s ih =>
    cases ht with
    | unit => cases s
    | app hf ha => exact .app hf (ih ha)

theorem onlyFS_steps {t u : SFTerm} (ht : OnlyFS t) (hs : SFSteps t u) : OnlyFS u := by
  induction hs with
  | refl => exact ht
  | step h _ ih => exact ih (onlyFS_step ht h)

theorem onlyFS_gen {t : SFTerm} (hg : SFGen (.F ⋆ .S) t) : OnlyFS t := by
  induction hg with
  | base => exact .unit
  | app _ _ ihf iha => exact .app ihf iha

theorem FS_not_complete : ¬ (∃ e, SFGen (.F ⋆ .S) e ∧ SFConv e .S) := by
  rintro ⟨e, hg, hconv⟩
  have hsteps : SFSteps e .S := sfconv_to_normal .S hconv
  exact onlyFS_ne_S (onlyFS_steps (onlyFS_gen hg) hsteps) rfl

/-- Neither atom `S` nor `F` alone generates `{S, F}`. -/
theorem no_single_atom_SF_complete :
    (¬ ∀ t, ∃ e, SFGen .S e ∧ SFConv e t) ∧ (¬ ∀ t, ∃ e, SFGen .F e ∧ SFConv e t) :=
  ⟨fun h => pureS_sf_not_complete .S (h .F), fun h => pureF_sf_not_complete .F (h .S)⟩

/-- **Unique Minimal Single-Combinator Intensional Basis (for `sfSize X ≤ 2`: generator `↔ X = S ⋆ F`)**:
among all `{S, F}` terms of leaf-size `≤ 2`, `X2 = S ⋆ F` is the unique single-combinator basis
generating all of `{S, F}`. -/
theorem sf_unique_min_single_basis (X : SFTerm) (hsz : sfSize X ≤ 2) :
    (∀ t, ∃ e, SFGen X e ∧ SFConv e t) ↔ X = .S ⋆ .F := by
  constructor
  · intro hcomp
    cases X with
    | S => exact False.elim (pureS_sf_not_complete .S (hcomp .F))
    | F => exact False.elim (pureF_sf_not_complete .F (hcomp .S))
    | app a b =>
      have ha : sfSize a = 1 := by
        have hpa := sfSize_pos a; have hpb := sfSize_pos b; simp only [sfSize] at hsz; omega
      have hb : sfSize b = 1 := by
        have hpa := sfSize_pos a; have hpb := sfSize_pos b; simp only [sfSize] at hsz; omega
      cases a with
      | S =>
        cases b with
        | S => exact False.elim (pureS_sf_not_complete (.app .S .S) (hcomp .F))
        | F => rfl
        | app b1 b2 =>
          have h1 := sfSize_pos b1; have h2 := sfSize_pos b2; simp only [sfSize] at hb; omega
      | F =>
        cases b with
        | S => exact False.elim (FS_not_complete (hcomp .S))
        | F => exact False.elim (pureF_sf_not_complete (.app .F .F) (hcomp .S))
        | app b1 b2 =>
          have h1 := sfSize_pos b1; have h2 := sfSize_pos b2; simp only [sfSize] at hb; omega
      | app a1 a2 =>
        have h1 := sfSize_pos a1; have h2 := sfSize_pos a2; simp only [sfSize] at ha; omega
  · rintro rfl
    exact single_combinator_SF_complete

end Part1SingleBasis

/-! ## Part 2: Intensional Destructors (`isCompoundSF`, `leftSF`, `rightSF`) & Live Structural Size (`sizeSF`) -/

section Part2IntensionalPrimitives

/-- `isCompoundSF`: returns `falseSF` on atoms `S, F`, and `trueSF` on factorable compounds
(companion to `SFReify.isAtom_sf`). -/
def isCompoundSF : SFTerm := C_sf ⋆ (C_sf ⋆ .F ⋆ falseSF) ⋆ (K_sf ⋆ (K_sf ⋆ trueSF))

theorem isCompoundSF_atom {a : SFTerm} (ha : SFAtom a) : SFSteps (isCompoundSF ⋆ a) falseSF := by
  have h1 : SFSteps (isCompoundSF ⋆ a) (C_sf ⋆ .F ⋆ falseSF ⋆ a ⋆ (K_sf ⋆ (K_sf ⋆ trueSF))) :=
    C_sf_steps (C_sf ⋆ .F ⋆ falseSF) (K_sf ⋆ (K_sf ⋆ trueSF)) a
  have h2 : SFSteps (C_sf ⋆ .F ⋆ falseSF ⋆ a) (.F ⋆ a ⋆ falseSF) := C_sf_steps .F falseSF a
  have h3 : SFSteps (.F ⋆ a ⋆ falseSF ⋆ (K_sf ⋆ (K_sf ⋆ trueSF))) falseSF :=
    .single (.F_atom falseSF (K_sf ⋆ (K_sf ⋆ trueSF)) ha)
  exact (h1.trans (SFSteps.appL _ h2)).trans h3

theorem isCompoundSF_comp {u v : SFTerm} (hc : SFCompound u v) :
    SFSteps (isCompoundSF ⋆ (u ⋆ v)) trueSF := by
  have h1 : SFSteps (isCompoundSF ⋆ (u ⋆ v)) (C_sf ⋆ .F ⋆ falseSF ⋆ (u ⋆ v) ⋆ (K_sf ⋆ (K_sf ⋆ trueSF))) :=
    C_sf_steps (C_sf ⋆ .F ⋆ falseSF) (K_sf ⋆ (K_sf ⋆ trueSF)) (u ⋆ v)
  have h2 : SFSteps (C_sf ⋆ .F ⋆ falseSF ⋆ (u ⋆ v)) (.F ⋆ (u ⋆ v) ⋆ falseSF) :=
    C_sf_steps .F falseSF (u ⋆ v)
  have h3 : SFSteps (.F ⋆ (u ⋆ v) ⋆ falseSF ⋆ (K_sf ⋆ (K_sf ⋆ trueSF)))
      (K_sf ⋆ (K_sf ⋆ trueSF) ⋆ u ⋆ v) :=
    .single (.F_comp falseSF (K_sf ⋆ (K_sf ⋆ trueSF)) hc)
  have h4 : SFSteps (K_sf ⋆ (K_sf ⋆ trueSF) ⋆ u ⋆ v) (K_sf ⋆ trueSF ⋆ v) :=
    SFSteps.appL v (K_sf_steps (K_sf ⋆ trueSF) u)
  have h5 : SFSteps (K_sf ⋆ trueSF ⋆ v) trueSF := K_sf_steps trueSF v
  exact (((h1.trans (SFSteps.appL _ h2)).trans h3).trans h4).trans h5

/-- Live intensional left-component destructor: `leftSF ⋆ (u ⋆ v) →* u` for any `SFCompound u v`. -/
def leftSF : SFTerm := C_sf ⋆ (C_sf ⋆ .F ⋆ I_sf) ⋆ trueSF

/-- Live intensional right-component destructor: `rightSF ⋆ (u ⋆ v) →* v` for any `SFCompound u v`. -/
def rightSF : SFTerm := C_sf ⋆ (C_sf ⋆ .F ⋆ I_sf) ⋆ falseSF

theorem leftSF_spec {u v : SFTerm} (hc : SFCompound u v) : SFSteps (leftSF ⋆ (u ⋆ v)) u := by
  have h1 : SFSteps (leftSF ⋆ (u ⋆ v)) (C_sf ⋆ .F ⋆ I_sf ⋆ (u ⋆ v) ⋆ trueSF) :=
    C_sf_steps (C_sf ⋆ .F ⋆ I_sf) trueSF (u ⋆ v)
  have h2 : SFSteps (C_sf ⋆ .F ⋆ I_sf ⋆ (u ⋆ v)) (.F ⋆ (u ⋆ v) ⋆ I_sf) :=
    C_sf_steps .F I_sf (u ⋆ v)
  have h3 : SFSteps (.F ⋆ (u ⋆ v) ⋆ I_sf ⋆ trueSF) (trueSF ⋆ u ⋆ v) :=
    .single (.F_comp I_sf trueSF hc)
  exact ((h1.trans (SFSteps.appL trueSF h2)).trans h3).trans (trueSF_steps u v)

theorem rightSF_spec {u v : SFTerm} (hc : SFCompound u v) : SFSteps (rightSF ⋆ (u ⋆ v)) v := by
  have h1 : SFSteps (rightSF ⋆ (u ⋆ v)) (C_sf ⋆ .F ⋆ I_sf ⋆ (u ⋆ v) ⋆ falseSF) :=
    C_sf_steps (C_sf ⋆ .F ⋆ I_sf) falseSF (u ⋆ v)
  have h2 : SFSteps (C_sf ⋆ .F ⋆ I_sf ⋆ (u ⋆ v)) (.F ⋆ (u ⋆ v) ⋆ I_sf) :=
    C_sf_steps .F I_sf (u ⋆ v)
  have h3 : SFSteps (.F ⋆ (u ⋆ v) ⋆ I_sf ⋆ falseSF) (falseSF ⋆ u ⋆ v) :=
    .single (.F_comp I_sf falseSF hc)
  exact ((h1.trans (SFSteps.appL falseSF h2)).trans h3).trans (falseSF_steps u v)

/-! ### Live Structural Leaf-Count (`sizeSF`) -/

/-- `iterApp f n x` applies `f` `n` times to `x`: `f ⋆ (f ⋆ ... (f ⋆ x)...)`. -/
def iterApp (f : SFTerm) : Nat → SFTerm → SFTerm
  | 0, x => x
  | n + 1, x => f ⋆ iterApp f n x

theorem iterApp_add (f : SFTerm) (m n : Nat) (x : SFTerm) :
    iterApp f m (iterApp f n x) = iterApp f (m + n) x := by
  induction m with
  | zero => simp only [iterApp, Nat.zero_add]
  | succ m ih => simp only [iterApp, ih, Nat.succ_add]

theorem iterApp_sfsteps_arg (f : SFTerm) (n : Nat) {x y : SFTerm} (h : SFSteps x y) :
    SFSteps (iterApp f n x) (iterApp f n y) := by
  induction n with
  | zero => exact h
  | succ n ih => exact SFSteps.appR f ih

/-- Helper `sizeP1 ⋆ t ⋆ f ⋆ x →* F ⋆ t ⋆ (f ⋆ x)`. -/
def sizeP1 : SFTerm := B_sf ⋆ B_sf ⋆ .F

theorem sizeP1_steps (t f x : SFTerm) : SFSteps (sizeP1 ⋆ t ⋆ f ⋆ x) (.F ⋆ t ⋆ (f ⋆ x)) :=
  (SFSteps.appL x (SFSteps.appL f (B_sf_steps B_sf .F t))).trans (B_sf_steps (.F ⋆ t) f x)

/-- Helper `sizeP2 ⋆ g ⋆ x ⋆ u ⋆ v →* g ⋆ u ⋆ (g ⋆ v ⋆ x)`. -/
def sizeP2 : SFTerm :=
  .S ⋆ (B_sf ⋆ B_sf ⋆ (B_sf ⋆ C_sf ⋆ (B_sf ⋆ B_sf))) ⋆ C_sf

theorem sizeP2_steps (g x u v : SFTerm) :
    SFSteps (sizeP2 ⋆ g ⋆ x ⋆ u ⋆ v) (g ⋆ u ⋆ (g ⋆ v ⋆ x)) := by
  have h1 : SFSteps (sizeP2 ⋆ g)
      ((B_sf ⋆ B_sf ⋆ (B_sf ⋆ C_sf ⋆ (B_sf ⋆ B_sf)) ⋆ g) ⋆ (C_sf ⋆ g)) :=
    .single (.S (B_sf ⋆ B_sf ⋆ (B_sf ⋆ C_sf ⋆ (B_sf ⋆ B_sf))) C_sf g)
  have h2 : SFSteps (B_sf ⋆ B_sf ⋆ (B_sf ⋆ C_sf ⋆ (B_sf ⋆ B_sf)) ⋆ g)
      (B_sf ⋆ (B_sf ⋆ C_sf ⋆ (B_sf ⋆ B_sf) ⋆ g)) :=
    B_sf_steps B_sf (B_sf ⋆ C_sf ⋆ (B_sf ⋆ B_sf)) g
  have h3 : SFSteps (B_sf ⋆ C_sf ⋆ (B_sf ⋆ B_sf) ⋆ g) (C_sf ⋆ (B_sf ⋆ B_sf ⋆ g)) :=
    B_sf_steps C_sf (B_sf ⋆ B_sf) g
  have h23 : SFSteps (sizeP2 ⋆ g) (B_sf ⋆ (C_sf ⋆ (B_sf ⋆ B_sf ⋆ g)) ⋆ (C_sf ⋆ g)) :=
    h1.trans (SFSteps.appL (C_sf ⋆ g) (h2.trans (SFSteps.appR B_sf h3)))
  have h4 : SFSteps (B_sf ⋆ (C_sf ⋆ (B_sf ⋆ B_sf ⋆ g)) ⋆ (C_sf ⋆ g) ⋆ x)
      (C_sf ⋆ (B_sf ⋆ B_sf ⋆ g) ⋆ (C_sf ⋆ g ⋆ x)) :=
    B_sf_steps (C_sf ⋆ (B_sf ⋆ B_sf ⋆ g)) (C_sf ⋆ g) x
  have h5 : SFSteps (C_sf ⋆ (B_sf ⋆ B_sf ⋆ g) ⋆ (C_sf ⋆ g ⋆ x) ⋆ u)
      (B_sf ⋆ B_sf ⋆ g ⋆ u ⋆ (C_sf ⋆ g ⋆ x)) :=
    C_sf_steps (B_sf ⋆ B_sf ⋆ g) (C_sf ⋆ g ⋆ x) u
  have h6 : SFSteps (B_sf ⋆ B_sf ⋆ g ⋆ u ⋆ (C_sf ⋆ g ⋆ x))
      (B_sf ⋆ (g ⋆ u) ⋆ (C_sf ⋆ g ⋆ x)) :=
    SFSteps.appL (C_sf ⋆ g ⋆ x) (B_sf_steps B_sf g u)
  have h7 : SFSteps (B_sf ⋆ (g ⋆ u) ⋆ (C_sf ⋆ g ⋆ x) ⋆ v) (g ⋆ u ⋆ (C_sf ⋆ g ⋆ x ⋆ v)) :=
    B_sf_steps (g ⋆ u) (C_sf ⋆ g ⋆ x) v
  have h8 : SFSteps (g ⋆ u ⋆ (C_sf ⋆ g ⋆ x ⋆ v)) (g ⋆ u ⋆ (g ⋆ v ⋆ x)) :=
    SFSteps.appR (g ⋆ u) (C_sf_steps g x v)
  have hx := (SFSteps.appL x h23).trans h4
  have hu := (SFSteps.appL u hx).trans (h5.trans h6)
  exact ((SFSteps.appL v hu).trans h7).trans h8

/-- Step functional for `sizeSF`:
`sizeStep ⋆ r ⋆ t ⋆ f ⋆ x →* F ⋆ t ⋆ (f ⋆ x) ⋆ (sizeP2 ⋆ (C_sf ⋆ r ⋆ f) ⋆ x)`. -/
def sizeStep : SFTerm :=
  B_sf ⋆ (C_sf ⋆ (B_sf ⋆ .S ⋆ (B_sf ⋆ (B_sf ⋆ .S) ⋆ sizeP1))) ⋆ (B_sf ⋆ (B_sf ⋆ sizeP2) ⋆ C_sf)

theorem sizeStep_steps (r t f x : SFTerm) :
    SFSteps (sizeStep ⋆ r ⋆ t ⋆ f ⋆ x) (.F ⋆ t ⋆ (f ⋆ x) ⋆ (sizeP2 ⋆ (C_sf ⋆ r ⋆ f) ⋆ x)) := by
  have h1 : SFSteps (sizeStep ⋆ r)
      (C_sf ⋆ (B_sf ⋆ .S ⋆ (B_sf ⋆ (B_sf ⋆ .S) ⋆ sizeP1)) ⋆ (B_sf ⋆ (B_sf ⋆ sizeP2) ⋆ C_sf ⋆ r)) :=
    B_sf_steps (C_sf ⋆ (B_sf ⋆ .S ⋆ (B_sf ⋆ (B_sf ⋆ .S) ⋆ sizeP1))) (B_sf ⋆ (B_sf ⋆ sizeP2) ⋆ C_sf) r
  have h2 : SFSteps (B_sf ⋆ (B_sf ⋆ sizeP2) ⋆ C_sf ⋆ r) (B_sf ⋆ sizeP2 ⋆ (C_sf ⋆ r)) :=
    B_sf_steps (B_sf ⋆ sizeP2) C_sf r
  have h12 : SFSteps (sizeStep ⋆ r)
      (C_sf ⋆ (B_sf ⋆ .S ⋆ (B_sf ⋆ (B_sf ⋆ .S) ⋆ sizeP1)) ⋆ (B_sf ⋆ sizeP2 ⋆ (C_sf ⋆ r))) :=
    h1.trans (SFSteps.appR _ h2)
  have h3 : SFSteps (C_sf ⋆ (B_sf ⋆ .S ⋆ (B_sf ⋆ (B_sf ⋆ .S) ⋆ sizeP1)) ⋆ (B_sf ⋆ sizeP2 ⋆ (C_sf ⋆ r)) ⋆ t)
      (B_sf ⋆ .S ⋆ (B_sf ⋆ (B_sf ⋆ .S) ⋆ sizeP1) ⋆ t ⋆ (B_sf ⋆ sizeP2 ⋆ (C_sf ⋆ r))) :=
    C_sf_steps (B_sf ⋆ .S ⋆ (B_sf ⋆ (B_sf ⋆ .S) ⋆ sizeP1)) (B_sf ⋆ sizeP2 ⋆ (C_sf ⋆ r)) t
  have h4 : SFSteps (B_sf ⋆ .S ⋆ (B_sf ⋆ (B_sf ⋆ .S) ⋆ sizeP1) ⋆ t)
      (.S ⋆ (B_sf ⋆ (B_sf ⋆ .S) ⋆ sizeP1 ⋆ t)) :=
    B_sf_steps .S (B_sf ⋆ (B_sf ⋆ .S) ⋆ sizeP1) t
  have h5 : SFSteps (B_sf ⋆ (B_sf ⋆ .S) ⋆ sizeP1 ⋆ t) (B_sf ⋆ .S ⋆ (sizeP1 ⋆ t)) :=
    B_sf_steps (B_sf ⋆ .S) sizeP1 t
  have ht : SFSteps (sizeStep ⋆ r ⋆ t)
      (.S ⋆ (B_sf ⋆ .S ⋆ (sizeP1 ⋆ t)) ⋆ (B_sf ⋆ sizeP2 ⋆ (C_sf ⋆ r))) :=
    ((SFSteps.appL t h12).trans h3).trans
      (SFSteps.appL (B_sf ⋆ sizeP2 ⋆ (C_sf ⋆ r)) (h4.trans (SFSteps.appR .S h5)))
  have hf1 : SFSteps (.S ⋆ (B_sf ⋆ .S ⋆ (sizeP1 ⋆ t)) ⋆ (B_sf ⋆ sizeP2 ⋆ (C_sf ⋆ r)) ⋆ f)
      ((B_sf ⋆ .S ⋆ (sizeP1 ⋆ t) ⋆ f) ⋆ (B_sf ⋆ sizeP2 ⋆ (C_sf ⋆ r) ⋆ f)) :=
    .single (.S (B_sf ⋆ .S ⋆ (sizeP1 ⋆ t)) (B_sf ⋆ sizeP2 ⋆ (C_sf ⋆ r)) f)
  have hf2 : SFSteps ((B_sf ⋆ .S ⋆ (sizeP1 ⋆ t) ⋆ f) ⋆ (B_sf ⋆ sizeP2 ⋆ (C_sf ⋆ r) ⋆ f))
      ((.S ⋆ (sizeP1 ⋆ t ⋆ f)) ⋆ (sizeP2 ⋆ (C_sf ⋆ r ⋆ f))) :=
    SFSteps.app (B_sf_steps .S (sizeP1 ⋆ t) f) (B_sf_steps sizeP2 (C_sf ⋆ r) f)
  have hf := ((SFSteps.appL f ht).trans hf1).trans hf2
  have hx1 : SFSteps (.S ⋆ (sizeP1 ⋆ t ⋆ f) ⋆ (sizeP2 ⋆ (C_sf ⋆ r ⋆ f)) ⋆ x)
      ((sizeP1 ⋆ t ⋆ f ⋆ x) ⋆ (sizeP2 ⋆ (C_sf ⋆ r ⋆ f) ⋆ x)) :=
    .single (.S (sizeP1 ⋆ t ⋆ f) (sizeP2 ⋆ (C_sf ⋆ r ⋆ f)) x)
  have hx2 : SFSteps ((sizeP1 ⋆ t ⋆ f ⋆ x) ⋆ (sizeP2 ⋆ (C_sf ⋆ r ⋆ f) ⋆ x))
      (.F ⋆ t ⋆ (f ⋆ x) ⋆ (sizeP2 ⋆ (C_sf ⋆ r ⋆ f) ⋆ x)) :=
    SFSteps.appL (sizeP2 ⋆ (C_sf ⋆ r ⋆ f) ⋆ x) (sizeP1_steps t f x)
  exact ((SFSteps.appL x hf).trans hx1).trans hx2

/-- Live structural size combinator `sizeSF := Theta_sf ⋆ sizeStep`. -/
def sizeSF : SFTerm := Theta_sf ⋆ sizeStep

theorem sizeSF_unfold (t f x : SFTerm) :
    SFSteps (sizeSF ⋆ t ⋆ f ⋆ x) (.F ⋆ t ⋆ (f ⋆ x) ⋆ (sizeP2 ⋆ (C_sf ⋆ sizeSF ⋆ f) ⋆ x)) :=
  (SFSteps.appL x (SFSteps.appL f (SFSteps.appL t (Theta_sf_steps sizeStep)))).trans
    (sizeStep_steps sizeSF t f x)

theorem sizeSF_atom {a : SFTerm} (ha : SFAtom a) (f x : SFTerm) :
    SFSteps (sizeSF ⋆ a ⋆ f ⋆ x) (f ⋆ x) :=
  (sizeSF_unfold a f x).trans (.single (.F_atom (f ⋆ x) (sizeP2 ⋆ (C_sf ⋆ sizeSF ⋆ f) ⋆ x) ha))

theorem sizeSF_comp {u v : SFTerm} (hc : SFCompound u v) (f x : SFTerm) :
    SFSteps (sizeSF ⋆ (u ⋆ v) ⋆ f ⋆ x) (sizeSF ⋆ u ⋆ f ⋆ (sizeSF ⋆ v ⋆ f ⋆ x)) := by
  have h1 := sizeSF_unfold (u ⋆ v) f x
  have h2 : SFSteps (.F ⋆ (u ⋆ v) ⋆ (f ⋆ x) ⋆ (sizeP2 ⋆ (C_sf ⋆ sizeSF ⋆ f) ⋆ x))
      (sizeP2 ⋆ (C_sf ⋆ sizeSF ⋆ f) ⋆ x ⋆ u ⋆ v) :=
    .single (.F_comp (f ⋆ x) (sizeP2 ⋆ (C_sf ⋆ sizeSF ⋆ f) ⋆ x) hc)
  have h3 := sizeP2_steps (C_sf ⋆ sizeSF ⋆ f) x u v
  have h4 : SFSteps ((C_sf ⋆ sizeSF ⋆ f ⋆ u) ⋆ ((C_sf ⋆ sizeSF ⋆ f ⋆ v) ⋆ x))
      ((sizeSF ⋆ u ⋆ f) ⋆ ((sizeSF ⋆ v ⋆ f) ⋆ x)) :=
    SFSteps.app (C_sf_steps sizeSF f u) (SFSteps.appL x (C_sf_steps sizeSF f v))
  exact ((h1.trans h2).trans h3).trans h4

/-- **Live Structural Leaf-Count Theorem (`sizeSF_spec`)**: for EVERY normal `SFTerm` `M`,
`sizeSF ⋆ M` computes the exact Church numeral of `sfSize M` (`f^(sfSize M) x`)! -/
theorem sizeSF_spec {M : SFTerm} (hM : SFNorm M) (f x : SFTerm) :
    SFSteps (sizeSF ⋆ M ⋆ f ⋆ x) (iterApp f (sfSize M) x) := by
  induction hM generalizing x with
  | S => exact sizeSF_atom .S f x
  | F => exact sizeSF_atom .F f x
  | @S1 a _ iha =>
    have h1 := sizeSF_comp (.S1 a) f x
    have h2 := SFSteps.appR (sizeSF ⋆ .S ⋆ f) (iha x)
    have h3 := sizeSF_atom .S f (iterApp f (sfSize a) x)
    have h4 : f ⋆ iterApp f (sfSize a) x = iterApp f (sfSize (.S ⋆ a)) x := by
      simp only [sfSize, iterApp, Nat.add_comm 1]
    rw [← h4]
    exact (h1.trans h2).trans h3
  | @S2 a b _ _ iha ihb =>
    have h1 := sizeSF_comp (.S2 a b) f x
    have h2 := SFSteps.appR (sizeSF ⋆ (.S ⋆ a) ⋆ f) (ihb x)
    have h3 : SFSteps (sizeSF ⋆ (.S ⋆ a) ⋆ f ⋆ iterApp f (sfSize b) x)
        (iterApp f (sfSize (.S ⋆ a)) (iterApp f (sfSize b) x)) := by
      have hc := sizeSF_comp (.S1 a) f (iterApp f (sfSize b) x)
      have hr := SFSteps.appR (sizeSF ⋆ .S ⋆ f) (iha (iterApp f (sfSize b) x))
      have ha := sizeSF_atom .S f (iterApp f (sfSize a) (iterApp f (sfSize b) x))
      have heq : f ⋆ iterApp f (sfSize a) (iterApp f (sfSize b) x) =
          iterApp f (sfSize (.S ⋆ a)) (iterApp f (sfSize b) x) := by
        simp only [sfSize, iterApp, Nat.add_comm 1]
      rw [← heq]
      exact (hc.trans hr).trans ha
    rw [iterApp_add] at h3
    exact (h1.trans h2).trans h3
  | @F1 a _ iha =>
    have h1 := sizeSF_comp (.F1 a) f x
    have h2 := SFSteps.appR (sizeSF ⋆ .F ⋆ f) (iha x)
    have h3 := sizeSF_atom .F f (iterApp f (sfSize a) x)
    have h4 : f ⋆ iterApp f (sfSize a) x = iterApp f (sfSize (.F ⋆ a)) x := by
      simp only [sfSize, iterApp, Nat.add_comm 1]
    rw [← h4]
    exact (h1.trans h2).trans h3
  | @F2 a b _ _ iha ihb =>
    have h1 := sizeSF_comp (.F2 a b) f x
    have h2 := SFSteps.appR (sizeSF ⋆ (.F ⋆ a) ⋆ f) (ihb x)
    have h3 : SFSteps (sizeSF ⋆ (.F ⋆ a) ⋆ f ⋆ iterApp f (sfSize b) x)
        (iterApp f (sfSize (.F ⋆ a)) (iterApp f (sfSize b) x)) := by
      have hc := sizeSF_comp (.F1 a) f (iterApp f (sfSize b) x)
      have hr := SFSteps.appR (sizeSF ⋆ .F ⋆ f) (iha (iterApp f (sfSize b) x))
      have ha := sizeSF_atom .F f (iterApp f (sfSize a) (iterApp f (sfSize b) x))
      have heq : f ⋆ iterApp f (sfSize a) (iterApp f (sfSize b) x) =
          iterApp f (sfSize (.F ⋆ a)) (iterApp f (sfSize b) x) := by
        simp only [sfSize, iterApp, Nat.add_comm 1]
      rw [← heq]
      exact (hc.trans hr).trans ha
    rw [iterApp_add] at h3
    exact (h1.trans h2).trans h3

/-- Corollary: `sizeSF` distinguishes extensionally equal `S K S` (4 leaves) from `S K K` (5 leaves). -/
theorem sizeSF_sep_SKS_SKK (f x : SFTerm) :
    sfSize SKS_sf = 4 ∧ sfSize SKK_sf = 5 ∧
    SFSteps (sizeSF ⋆ SKS_sf ⋆ f ⋆ x) (iterApp f 4 x) ∧
    SFSteps (sizeSF ⋆ SKK_sf ⋆ f ⋆ x) (iterApp f 5 x) := by
  have hSKS_norm : SFNorm SKS_sf := .S2 (.F1 .F) .S
  have hSKK_norm : SFNorm SKK_sf := .S2 (.F1 .F) (.F1 .F)
  exact ⟨rfl, rfl, sizeSF_spec hSKS_norm f x, sizeSF_spec hSKK_norm f x⟩

/-- Combined `SFBasis` summary theorem. -/
theorem sfBasis_summary :
    (∀ X, sfSize X ≤ 2 → ((∀ t, ∃ e, SFGen X e ∧ SFConv e t) ↔ X = .S ⋆ .F)) ∧
    (∀ t, ∃ e, SFGen (.S ⋆ .F) e ∧ SFSteps e t) ∧
    (∀ u v, SFCompound u v → SFSteps (leftSF ⋆ (u ⋆ v)) u ∧ SFSteps (rightSF ⋆ (u ⋆ v)) v) ∧
    (∀ M f x, SFNorm M → SFSteps (sizeSF ⋆ M ⋆ f ⋆ x) (iterApp f (sfSize M) x)) :=
  ⟨sf_unique_min_single_basis,
   single_combinator_SF_complete_steps,
   fun _ _ hc => ⟨leftSF_spec hc, rightSF_spec hc⟩,
   fun _ f x hM => sizeSF_spec hM f x⟩

end Part2IntensionalPrimitives

end SFBasis
