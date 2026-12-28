import Ski.Conv

/-!
# Sharp Phase Transitions in Weak Combinator Bases (`S` + Minimal Non-Erasing Helpers)

This module maps and formalizes the exact structural and computational phase transitions
when extending pure closed `S` with minimal non-erasing combinators (`I`, `B`, `C`, `W`,
`T`, `J`).

## What is proved

### Part 1 — Native `{S, I}` (`PureSI`) inside `Ski.Term`
- `PureSI`: terms built from `S`, `I`, and application (zero `K`), closed under `Step`,
  `Steps`, `WStep`, and `WSteps`.
- Adding `I` to pure `S` immediately breaks three pure-`S` obstructions:
  1. **Pointwise fixed point** (`pureSI_pointwise_fp`): `I ⬝ t =_β t` (refuting A6 in `{S, I}`).
  2. **Mockingbird** (`mockingbird_wsteps`): `M := S ⬝ I ⬝ I` satisfies `M ⬝ x →* x ⬝ x`
     (breaking `ChurchObstruction` Theorem H1).
  3. **Ground weak loop** (`omega_wstep_cycle`): `Ω := M ⬝ M` has a 3-step weak reduction
     cycle `Ω →³ Ω` (breaking Waldmann's `HeadRec.no_ground_loop` under `WStep`).

### Part 2 — Uniform Weak-Basis Calculus & Five Conservation Laws
Over `BTerm` with combinators `{S, B, C, W, T, I, J}` and free variables `var n`, under
full arbitrary-order reduction `BSteps bs` and full equational conversion `BConv bs`:
1. **Law 1 (Non-Erasing, `varCount_mono`)**: Every subset of `{S, B, C, W, T, I, J}` is
   non-erasing → none can define `K` (`no_K_in_nonerasing`) or `c₀` (`no_c0_in_nonerasing`).
2. **Law 2 (Application Preservation, `isApp_bconv`)**: Every basis without `I` (even all
   six of `{S, B, C, W, T, J}` together) preserves `isApp` under `BConv` → none can define `I`
   (`no_I_without_I`).
3. **Law 3 (2-Element Right-Projection Model `M2`, `evalM2_bconv`)**: Every subset of
   `{S, B, W, I}` preserves `evalM2` (`a · b = b`) under `BConv` → none can define `C`, `T`,
   or `J` (`no_C_in_SBWI`, `no_T_in_SBWI`, `no_J_in_SBWI`).
4. **Law 4 (No Linear Right-Nesting, `noLinRightNest_bsteps`)**: Every subset of
   `{S, C, W, T, I}` preserves `(varCountAll t = 3 → RightVarLe1 t)` for terms with
   `3 ≤ varCountAll t` under `BSteps` → none can define `B` (`no_B_in_SCWTI`).
5. **Law 5 (3-Element `{S, I}` Model `M3` & Church Numerals)**:
   - A single 3-element applicative model `M3` (`Fin 3`) collapses all closed `{S, I}` terms
     to `0` under full `BConv basisSI`, simultaneously proving `{S, I}` cannot define ANY of
     `W`, `B`, `C`, `T`, `K`, `c₀`, `c₂`, or `J` (`no_W_in_SI`, `no_B_in_SI`, `no_C_in_SI`,
     `no_T_in_SI`, `no_K_in_SI`, `no_c0_in_SI`, `no_c2_in_SI`, `no_J_in_SI`).
   - Syntactic invariant `SIOnlyRightX` proves `{S, I}` cannot define ANY Church numeral
     `c_n` for `n ≥ 2` (`no_church_ge_two_in_SI`), lifting `ChurchObstruction` Theorem H3
     from pure `S` to `{S, I}`.

### Part 3 — Minimal Universal Crossings (Sharpness)
1. **`{S, B, I}` crosses the Church-numeral wall** (`churchSBI_spec`): `c₁ = I`,
   `c_{n+1} = S ⬝ B ⬝ c_n` defines `c_n` for every `n ≥ 1`.
2. **`{S, B, C, I}` is a sharp minimal `λI`-complete extension of `S`**
   (`sbci_minimal_phase_transition`): it defines `{B, C, W, I}` (via `W = C ⬝ S ⬝ I`), `T = C ⬝ I`,
   and Curry's fixed-point combinator `Y = B ⬝ M ⬝ (C ⬝ B ⬝ M)` (`Y_sbci_conv`), while
   dropping ANY ONE of `I`, `B`, or `C` breaks `λI`-completeness (by Laws 2, 4, 3).
3. **2-Combinator Collapse — Rosser's `{I, J}`** (`rosser_IJ_lambdaI_complete`):
   just `{I, J}` generates all five of `{T, C, B, W, S}` under `BSteps basisIJ`, showing a
   single 4-ary non-erasing combinator `J` crosses both Law 3 and Law 4 simultaneously.
-/

namespace WeakBases

/-! ## Part 1: Native `{S, I}` (`PureSI`) inside `Ski.Term` -/

section NativeSI
open Term HnfS

/-- Native `{S, I}` fragment inside `Ski.Term`: terms built from `S`, `I`, and application. -/
def PureSI : Term → Prop
  | .S => True
  | .K => False
  | .I => True
  | .app f a => PureSI f ∧ PureSI a

theorem pureSI_of_pureS {t : Term} (h : PureS t) : PureSI t := by
  induction h with
  | S => trivial
  | app _ _ ihf iha => exact ⟨ihf, iha⟩

theorem pureSI_step {t u : Term} (ht : PureSI t) (h : Step t u) : PureSI u := by
  induction h with
  | S f g x => exact ⟨⟨ht.1.1.2, ht.2⟩, ⟨ht.1.2, ht.2⟩⟩
  | K _ _ => exact ht.1.1.elim
  | I _ => exact ht.2
  | left _ _ ih => exact ⟨ih ht.1, ht.2⟩

theorem pureSI_steps {t u : Term} (ht : PureSI t) (h : Steps t u) : PureSI u := by
  induction h with
  | refl _ => exact ht
  | step h1 _ ih => exact ih (pureSI_step ht h1)

theorem pureSI_wstep {t u : Term} (ht : PureSI t) (h : WStep t u) : PureSI u := by
  induction h with
  | S _ _ _ => exact ⟨⟨ht.1.1.2, ht.2⟩, ⟨ht.1.2, ht.2⟩⟩
  | K _ _ => exact ht.1.1.elim
  | I _ => exact ht.2
  | left _ _ ih => exact ⟨ih ht.1, ht.2⟩
  | right _ _ ih => exact ⟨ht.1, ih ht.2⟩

theorem pureSI_wsteps {t u : Term} (ht : PureSI t) (h : WSteps t u) : PureSI u := by
  induction h with
  | refl _ => exact ht
  | step h1 _ ih => exact ih (pureSI_wstep ht h1)

/-- Adding `I` immediately refutes A6 (`f ⬝ t ≠_β t`) inside `PureSI`. -/
theorem pureSI_pointwise_fp (t : Term) :
    PureSI I ∧ Conv.Convertible (I ⬝ t) t :=
  ⟨trivial, .fwd (.I t) (.refl t)⟩

/-- Mockingbird `M := S ⬝ I ⬝ I` in `PureSI`. -/
def M_term : Term := S ⬝ I ⬝ I

theorem pureSI_M : PureSI M_term := ⟨⟨trivial, trivial⟩, trivial⟩

/-- `M ⬝ x →* x ⬝ x` in 3 weak steps (breaking `ChurchObstruction` Theorem H1). -/
theorem mockingbird_wsteps (x : Term) : WSteps (M_term ⬝ x) (x ⬝ x) :=
  .step (.S I I x) (.step (.left (I ⬝ x) (.I x)) (.step (.right x (.I x)) (.refl _)))

/-- `Ω := M ⬝ M` in `PureSI`. -/
def omega_term : Term := M_term ⬝ M_term

theorem pureSI_omega : PureSI omega_term := ⟨pureSI_M, pureSI_M⟩

/-- `Ω` has a non-trivial 3-step weak reduction cycle `Ω →³ Ω`
(breaking `HeadRec.no_ground_loop` under `WStep`). -/
theorem omega_wstep_cycle :
    ∃ u, WStep omega_term u ∧ WSteps u omega_term :=
  ⟨I ⬝ M_term ⬝ (I ⬝ M_term), .S I I M_term,
    .step (.left (I ⬝ M_term) (.I M_term)) (.step (.right M_term (.I M_term)) (.refl _))⟩

/-- Universal self-application conversion `M ⬝ x =_β x ⬝ x` in `PureSI`. -/
theorem mockingbird_conv (x : Term) : Conv.Convertible (M_term ⬝ x) (x ⬝ x) :=
  Conv.Convertible.of_wsteps (mockingbird_wsteps x)

end NativeSI

/-! ## Part 2: Uniform Weak-Basis Calculus (`BTerm`, `BStep`, `BSteps`, `BConv`) -/

/-- Non-erasing combinators extending `S`. -/
inductive Comb
  | S | B | C | W | T | I | J
  deriving DecidableEq, Repr

/-- Combinatory terms with combinators in `Comb` and free variables `var n`. -/
inductive BTerm
  | comb (c : Comb)
  | var (n : Nat)
  | app (f a : BTerm)
  deriving DecidableEq, Repr

infixl:70 " ⋄ " => BTerm.app

abbrev cS : BTerm := .comb .S
abbrev cB : BTerm := .comb .B
abbrev cC : BTerm := .comb .C
abbrev cW : BTerm := .comb .W
abbrev cT : BTerm := .comb .T
abbrev cI : BTerm := .comb .I
abbrev cJ : BTerm := .comb .J
abbrev vx : BTerm := .var 0
abbrev vy : BTerm := .var 1
abbrev vz : BTerm := .var 2
abbrev vw : BTerm := .var 3

/-- A combinator basis is a Boolean subset of `Comb`. -/
abbrev Basis := Comb → Bool

def basisS     : Basis | .S => true | _ => false
def basisSI    : Basis | .S | .I => true | _ => false
def basisST    : Basis | .S | .T => true | _ => false
def basisSBI   : Basis | .S | .B | .I => true | _ => false
def basisSCI   : Basis | .S | .C | .I => true | _ => false
def basisSBWI  : Basis | .S | .B | .W | .I => true | _ => false
def basisSCWTI : Basis | .S | .C | .W | .T | .I => true | _ => false
def basisSBC   : Basis | .S | .B | .C => true | _ => false
def basisSBCI  : Basis | .S | .B | .C | .I => true | _ => false
def basisIJ    : Basis | .I | .J => true | _ => false
def basisNoI   : Basis | .I => false | _ => true
def basisAll   : Basis := fun _ => true

/-- `InBasis bs t`: `t` is a closed term built exclusively from combinators in `bs`. -/
def InBasis (bs : Basis) : BTerm → Prop
  | .comb c => bs c = true
  | .var _ => False
  | .app f a => InBasis bs f ∧ InBasis bs a

/-- Embedding native `Ski.Term` `PureSI` terms into `BTerm` over `basisSI`. -/
def ofTermSI : Term → BTerm
  | .S => cS
  | .I => cI
  | .K => cI -- unused on `PureSI`
  | .app f a => ofTermSI f ⋄ ofTermSI a

theorem ofTermSI_inBasis : ∀ {t : Term}, PureSI t → InBasis basisSI (ofTermSI t)
  | .S, _ => rfl
  | .I, _ => rfl
  | .K, h => h.elim
  | .app _ _, ⟨hf, ha⟩ => ⟨ofTermSI_inBasis hf, ofTermSI_inBasis ha⟩

/-- Full arbitrary-order one-step reduction for a basis `bs`. -/
inductive BStep (bs : Basis) : BTerm → BTerm → Prop
  | S (x y z : BTerm) (h : bs .S = true) : BStep bs (cS ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ (y ⋄ z))
  | B (x y z : BTerm) (h : bs .B = true) : BStep bs (cB ⋄ x ⋄ y ⋄ z) (x ⋄ (y ⋄ z))
  | C (x y z : BTerm) (h : bs .C = true) : BStep bs (cC ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ y)
  | W (x y : BTerm)   (h : bs .W = true) : BStep bs (cW ⋄ x ⋄ y) ((x ⋄ y) ⋄ y)
  | T (x y : BTerm)   (h : bs .T = true) : BStep bs (cT ⋄ x ⋄ y) (y ⋄ x)
  | I (x : BTerm)     (h : bs .I = true) : BStep bs (cI ⋄ x) x
  | J (x y z w : BTerm) (h : bs .J = true) : BStep bs (cJ ⋄ x ⋄ y ⋄ z ⋄ w) ((x ⋄ y) ⋄ ((x ⋄ w) ⋄ z))
  | appL {f f' : BTerm} (a : BTerm) : BStep bs f f' → BStep bs (f ⋄ a) (f' ⋄ a)
  | appR (f : BTerm) {a a' : BTerm} : BStep bs a a' → BStep bs (f ⋄ a) (f ⋄ a')

/-- Multi-step reduction `→*` for a basis `bs`. -/
inductive BSteps (bs : Basis) : BTerm → BTerm → Prop
  | refl (t : BTerm) : BSteps bs t t
  | step {t u v : BTerm} : BStep bs t u → BSteps bs u v → BSteps bs t v

theorem BSteps.single {bs : Basis} {t u : BTerm} (h : BStep bs t u) : BSteps bs t u :=
  .step h (.refl u)

theorem BSteps.trans {bs : Basis} {t u v : BTerm}
    (h1 : BSteps bs t u) (h2 : BSteps bs u v) : BSteps bs t v := by
  induction h1 with
  | refl _ => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem BSteps.appL {bs : Basis} {f f' : BTerm} (a : BTerm) (h : BSteps bs f f') :
    BSteps bs (f ⋄ a) (f' ⋄ a) := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (.appL a s) ih

theorem BSteps.appR {bs : Basis} (f : BTerm) {a a' : BTerm} (h : BSteps bs a a') :
    BSteps bs (f ⋄ a) (f ⋄ a') := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (.appR f s) ih

/-- Faithful embedding of native `Ski.Term` `PureSI` weak reduction into `BStep basisSI`. -/
theorem ofTermSI_wstep {t u : Term} (ht : PureSI t) (h : WStep t u) :
    BStep basisSI (ofTermSI t) (ofTermSI u) := by
  induction h with
  | S x y z => exact .S (ofTermSI x) (ofTermSI y) (ofTermSI z) rfl
  | K _ _ => exact ht.1.1.elim
  | I x => exact .I (ofTermSI x) rfl
  | left a _ ih => exact .appL (ofTermSI a) (ih ht.1)
  | right f _ ih => exact .appR (ofTermSI f) (ih ht.2)

theorem ofTermSI_wsteps {t u : Term} (ht : PureSI t) (h : WSteps t u) :
    BSteps basisSI (ofTermSI t) (ofTermSI u) := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (ofTermSI_wstep ht s) (ih (pureSI_wstep ht s))

/-- Full equational conversion `=_{bs}` (reflexive-symmetric-transitive closure of `BStep bs`). -/
inductive BConv (bs : Basis) : BTerm → BTerm → Prop
  | step {t u : BTerm} : BStep bs t u → BConv bs t u
  | refl (t : BTerm) : BConv bs t t
  | symm {t u : BTerm} : BConv bs t u → BConv bs u t
  | trans {t u v : BTerm} : BConv bs t u → BConv bs u v → BConv bs t v

theorem bconv_of_bsteps {bs : Basis} {t u : BTerm} (h : BSteps bs t u) : BConv bs t u := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .trans (.step s) ih

/-- `iterApp n f x` = `f ⬝ (f ⬝ ... (f ⬝ x))` with `n` applications of `f`. -/
def iterApp : Nat → BTerm → BTerm → BTerm
  | 0, _, x => x
  | n + 1, f, x => f ⋄ iterApp n f x

/-! ## Part 3: The Five Conservation Laws & Separation Theorems -/

/-! ### Law 1: Non-Erasing (`varCount` Monotonicity) -/

/-- Number of occurrences of variable `v` in `t`. -/
def varCount (v : Nat) : BTerm → Nat
  | .comb _ => 0
  | .var n => match Nat.beq n v with | true => 1 | false => 0
  | .app f a => varCount v f + varCount v a

theorem varCount_of_inBasis {bs : Basis} (v : Nat) : ∀ {t : BTerm}, InBasis bs t → varCount v t = 0
  | .comb _, _ => rfl
  | .var _, h => h.elim
  | .app _ _, ⟨hf, ha⟩ => by simp [varCount, varCount_of_inBasis v hf, varCount_of_inBasis v ha]

theorem varCount_mono_step {bs : Basis} (v : Nat) {t u : BTerm} (h : BStep bs t u) :
    varCount v t ≤ varCount v u := by
  induction h with
  | S x y z _ => simp only [varCount]; omega
  | B x y z _ => simp only [varCount]; omega
  | C x y z _ => simp only [varCount]; omega
  | W x y _ => simp only [varCount]; omega
  | T x y _ => simp only [varCount]; omega
  | I x _ => simp only [varCount]; omega
  | J x y z w _ => simp only [varCount]; omega
  | appL _ _ ih => simp only [varCount]; omega
  | appR _ _ ih => simp only [varCount]; omega

/-- **Law 1 (Non-Erasing)**: Variable counts never decrease under `BSteps` for ANY basis `bs`. -/
theorem varCount_mono {bs : Basis} (v : Nat) {t u : BTerm} (h : BSteps bs t u) :
    varCount v t ≤ varCount v u := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step s _ ih => exact Nat.le_trans (varCount_mono_step v s) ih

/-- No non-erasing basis in `{S, B, C, W, T, I, J}` can define `K` (`F ⬝ x ⬝ y →* x`). -/
theorem no_K_in_nonerasing (bs : Basis) (F : BTerm) (hF : InBasis bs F) :
    ¬ BSteps bs (F ⋄ vx ⋄ vy) vx := by
  intro h
  have hle := varCount_mono 1 h
  simp [varCount, varCount_of_inBasis 1 hF] at hle

/-- No non-erasing basis in `{S, B, C, W, T, I, J}` can define `c₀` (`F ⬝ x ⬝ y →* y`). -/
theorem no_c0_in_nonerasing (bs : Basis) (F : BTerm) (hF : InBasis bs F) :
    ¬ BSteps bs (F ⋄ vx ⋄ vy) vy := by
  intro h
  have hle := varCount_mono 0 h
  simp [varCount, varCount_of_inBasis 0 hF] at hle

/-! ### Law 2: Application Preservation (`isApp` Invariance when `I ∉ bs`) -/

def isApp : BTerm → Bool
  | .app _ _ => true
  | _ => false

theorem isApp_bstep {bs : Basis} (hI : bs .I = false) {t u : BTerm} (h : BStep bs t u) :
    isApp t = isApp u := by
  cases h with
  | S _ _ _ _ => rfl
  | B _ _ _ _ => rfl
  | C _ _ _ _ => rfl
  | W _ _ _ => rfl
  | T _ _ _ => rfl
  | I _ hi => rw [hI] at hi; cases hi
  | J _ _ _ _ _ => rfl
  | appL _ _ => rfl
  | appR _ _ => rfl

/-- **Law 2 (Application Preservation)**: Without `I`, `isApp` is invariant under full `BConv`. -/
theorem isApp_bconv {bs : Basis} (hI : bs .I = false) {t u : BTerm} (h : BConv bs t u) :
    isApp t = isApp u := by
  induction h with
  | step s => exact isApp_bstep hI s
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Even ALL SIX of `{S, B, C, W, T, J}` together cannot define `I` (`F ⬝ x = x`). -/
theorem no_I_without_I {bs : Basis} (hI : bs .I = false) (F : BTerm) :
    ¬ BConv bs (F ⋄ vx) vx := by
  intro h
  have heq := isApp_bconv hI h
  simp [isApp] at heq

/-! ### Law 3: 2-Element Right-Projection Model `M2` (`{S, B, W, I}`) -/

/-- Right-projection semantics `a · b = b` into `Fin 2`. -/
def evalM2 (ρ : Nat → Fin 2) : BTerm → Fin 2
  | .comb _ => 0
  | .var n => ρ n
  | .app _ a => evalM2 ρ a

theorem evalM2_bstep {bs : Basis}
    (hC : bs .C = false) (hT : bs .T = false) (hJ : bs .J = false)
    (ρ : Nat → Fin 2) {t u : BTerm} (h : BStep bs t u) :
    evalM2 ρ t = evalM2 ρ u := by
  induction h with
  | S _ _ _ _ => rfl
  | B _ _ _ _ => rfl
  | C _ _ _ hc => rw [hC] at hc; cases hc
  | W _ _ _ => rfl
  | T _ _ ht => rw [hT] at ht; cases ht
  | I _ _ => rfl
  | J _ _ _ _ hj => rw [hJ] at hj; cases hj
  | appL _ _ _ => rfl
  | appR _ _ ih => exact ih

/-- **Law 3 (Right-Projection Invariance)**: Any basis in `{S, B, W, I}` preserves `evalM2`
under full `BConv`. -/
theorem evalM2_bconv {bs : Basis}
    (hC : bs .C = false) (hT : bs .T = false) (hJ : bs .J = false)
    (ρ : Nat → Fin 2) {t u : BTerm} (h : BConv bs t u) :
    evalM2 ρ t = evalM2 ρ u := by
  induction h with
  | step s => exact evalM2_bstep hC hT hJ ρ s
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- `{S, B, W, I}` cannot define `C` (`F ⬝ x ⬝ y ⬝ z = x ⬝ z ⬝ y`). -/
theorem no_C_in_SBWI (F : BTerm) :
    ¬ BConv basisSBWI (F ⋄ vx ⋄ vy ⋄ vz) ((vx ⋄ vz) ⋄ vy) := by
  intro h
  have heq := evalM2_bconv rfl rfl rfl (fun n => match n with | 2 => 1 | _ => 0) h
  simp [evalM2] at heq

/-- `{S, B, W, I}` cannot define `T` (`F ⬝ x ⬝ y = y ⬝ x`). -/
theorem no_T_in_SBWI (F : BTerm) :
    ¬ BConv basisSBWI (F ⋄ vx ⋄ vy) (vy ⋄ vx) := by
  intro h
  have heq := evalM2_bconv rfl rfl rfl (fun n => match n with | 1 => 1 | _ => 0) h
  simp [evalM2] at heq

/-- `{S, B, W, I}` cannot define `J` (`F ⬝ x ⬝ y ⬝ z ⬝ w = x ⬝ y ⬝ (x ⬝ w ⬝ z)`). -/
theorem no_J_in_SBWI (F : BTerm) :
    ¬ BConv basisSBWI (F ⋄ vx ⋄ vy ⋄ vz ⋄ vw) ((vx ⋄ vy) ⋄ ((vx ⋄ vw) ⋄ vz)) := by
  intro h
  have heq := evalM2_bconv rfl rfl rfl (fun n => match n with | 3 => 1 | _ => 0) h
  simp [evalM2] at heq

/-! ### Law 4: No Linear Right-Nesting (`{S, C, W, T, I}` cannot define `B`) -/

/-- Total number of variable occurrences in `t`. -/
def varCountAll : BTerm → Nat
  | .comb _ => 0
  | .var _ => 1
  | .app f a => varCountAll f + varCountAll a

theorem varCountAll_of_inBasis {bs : Basis} : ∀ {t : BTerm}, InBasis bs t → varCountAll t = 0
  | .comb _, _ => rfl
  | .var _, h => h.elim
  | .app _ _, ⟨hf, ha⟩ => by simp [varCountAll, varCountAll_of_inBasis hf, varCountAll_of_inBasis ha]

theorem varCountAll_mono_step {bs : Basis} {t u : BTerm} (h : BStep bs t u) :
    varCountAll t ≤ varCountAll u := by
  induction h with
  | S _ _ _ _ => simp only [varCountAll]; omega
  | B _ _ _ _ => simp only [varCountAll]; omega
  | C _ _ _ _ => simp only [varCountAll]; omega
  | W _ _ _ => simp only [varCountAll]; omega
  | T _ _ _ => simp only [varCountAll]; omega
  | I _ _ => simp only [varCountAll]; omega
  | J _ _ _ _ _ => simp only [varCountAll]; omega
  | appL _ _ ih => simp only [varCountAll]; omega
  | appR _ _ ih => simp only [varCountAll]; omega

/-- `RightVarLe1 t`: every right child `a` of every application `f ⋄ a` in `t` has
`varCountAll a ≤ 1`. -/
def RightVarLe1 : BTerm → Prop
  | .comb _ => True
  | .var _ => True
  | .app f a => RightVarLe1 f ∧ RightVarLe1 a ∧ varCountAll a ≤ 1

theorem rightVarLe1_of_inBasis {bs : Basis} : ∀ {t : BTerm}, InBasis bs t → RightVarLe1 t
  | .comb _, _ => trivial
  | .var _, h => h.elim
  | .app _ _, ⟨hf, ha⟩ =>
    ⟨rightVarLe1_of_inBasis hf, rightVarLe1_of_inBasis ha, by rw [varCountAll_of_inBasis ha]; omega⟩

/-- Key step lemma: if a `{S, C, W, T, I}` step does NOT increase `varCountAll`, it preserves
`RightVarLe1`. -/
theorem rightVarLe1_bstep_eq {bs : Basis} (hB : bs .B = false) (hJ : bs .J = false)
    {t u : BTerm} (h : BStep bs t u) (hr : RightVarLe1 t) (heq : varCountAll t = varCountAll u) :
    RightVarLe1 u := by
  induction h with
  | S x y z _ =>
    have hz : varCountAll z = 0 := by simp only [varCountAll] at heq; omega
    obtain ⟨⟨⟨_, hx, _⟩, hy, hy1⟩, hz_r, _⟩ := hr
    refine ⟨⟨hx, hz_r, by omega⟩, ⟨hy, hz_r, by omega⟩, ?_⟩
    simp only [varCountAll]; omega
  | B _ _ _ hb => rw [hB] at hb; cases hb
  | C x y z _ =>
    obtain ⟨⟨⟨_, hx, _⟩, hy, hy1⟩, hz, hz1⟩ := hr
    exact ⟨⟨hx, hz, hz1⟩, hy, hy1⟩
  | W x y _ =>
    obtain ⟨⟨_, hx, _⟩, hy, hy1⟩ := hr
    exact ⟨⟨hx, hy, hy1⟩, hy, hy1⟩
  | T x y _ =>
    obtain ⟨⟨_, hx, hx1⟩, hy, _⟩ := hr
    exact ⟨hy, hx, hx1⟩
  | I x _ => exact hr.2.1
  | J _ _ _ _ hj => rw [hJ] at hj; cases hj
  | @appL f f' a s ih =>
    have hle := varCountAll_mono_step s
    have hfeq : varCountAll f = varCountAll f' := by simp only [varCountAll] at heq; omega
    exact ⟨ih hr.1 hfeq, hr.2.1, hr.2.2⟩
  | @appR f a a' s ih =>
    have hle := varCountAll_mono_step s
    have haeq : varCountAll a = varCountAll a' := by simp only [varCountAll] at heq; omega
    exact ⟨hr.1, ih hr.2.1 haeq, by rw [← haeq]; exact hr.2.2⟩

/-- **Law 4 (No Linear Right-Nesting)**: Under `{S, C, W, T, I}`, if `varCountAll t ≥ 3`
(e.g. `F ⋄ x ⋄ y ⋄ z`), then `(varCountAll t = 3 → RightVarLe1 t)` is preserved by `BSteps`. -/
theorem noLinRightNest_bsteps {bs : Basis} (hB : bs .B = false) (hJ : bs .J = false)
    {t u : BTerm} (h : BSteps bs t u) (h3 : 3 ≤ varCountAll t)
    (hr : varCountAll t = 3 → RightVarLe1 t) :
    varCountAll u = 3 → RightVarLe1 u := by
  induction h with
  | refl _ => exact hr
  | @step t u v s _ ih =>
    have hle := varCountAll_mono_step s
    intro hu3
    apply ih (Nat.le_trans h3 hle) _ hu3
    intro hmid
    have ht3 : varCountAll t = 3 := by omega
    exact rightVarLe1_bstep_eq hB hJ s (hr ht3) (by omega)

/-- Even ALL FIVE of `{S, C, W, T, I}` together cannot define `B` (`F ⋄ x ⋄ y ⋄ z →* x ⋄ (y ⋄ z)`). -/
theorem no_B_in_SCWTI (F : BTerm) (hF : InBasis basisSCWTI F) :
    ¬ BSteps basisSCWTI (F ⋄ vx ⋄ vy ⋄ vz) (vx ⋄ (vy ⋄ vz)) := by
  intro h
  have hF0 : varCountAll F = 0 := varCountAll_of_inBasis hF
  have hstart : varCountAll (F ⋄ vx ⋄ vy ⋄ vz) = 3 := by simp [varCountAll, hF0]
  have hr0 : RightVarLe1 (F ⋄ vx ⋄ vy ⋄ vz) :=
    ⟨⟨⟨rightVarLe1_of_inBasis hF, trivial, by simp [varCountAll]⟩, trivial, by simp [varCountAll]⟩,
      trivial, by simp [varCountAll]⟩
  have hr_end : RightVarLe1 (vx ⋄ (vy ⋄ vz)) :=
    noLinRightNest_bsteps rfl rfl h (by omega) (fun _ => hr0) (by simp [varCountAll])
  have hbad := hr_end.2.2
  simp [varCountAll] at hbad

/-! ### Law 5: 3-Element `{S, I}` Model `M3` & All Church Numerals `c_n` (`n ≥ 2`) -/

/-- Multiplication table for the 3-element `{S, I}` applicative model `M3`:
`0 · x = x`, `1 · x = x`, `2 · 0 = 1`, `2 · 1 = 0`, `2 · 2 = 2`. -/
def appM3 : Fin 3 → Fin 3 → Fin 3
  | ⟨0, _⟩, x => x
  | ⟨1, _⟩, x => x
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨2, by omega⟩

theorem appM3_I (x : Fin 3) : appM3 ⟨0, by omega⟩ x = x := rfl

theorem appM3_S (x y z : Fin 3) :
    appM3 (appM3 (appM3 ⟨0, by omega⟩ x) y) z = appM3 (appM3 x z) (appM3 y z) := by
  revert x y z
  decide

/-- Evaluation in `M3` with `S ↦ 0` and `I ↦ 0`. -/
def evalM3 (ρ : Nat → Fin 3) : BTerm → Fin 3
  | .comb _ => ⟨0, by omega⟩
  | .var n => ρ n
  | .app f a => appM3 (evalM3 ρ f) (evalM3 ρ a)

theorem evalM3_closed (ρ : Nat → Fin 3) :
    ∀ {t : BTerm}, InBasis basisSI t → evalM3 ρ t = ⟨0, by omega⟩
  | .comb _, _ => rfl
  | .var _, h => h.elim
  | .app _ _, ⟨hf, ha⟩ => by
    simp [evalM3, evalM3_closed ρ hf, evalM3_closed ρ ha, appM3]

theorem evalM3_bstep (ρ : Nat → Fin 3) {t u : BTerm} (h : BStep basisSI t u) :
    evalM3 ρ t = evalM3 ρ u := by
  induction h with
  | S x y z _ => exact appM3_S (evalM3 ρ x) (evalM3 ρ y) (evalM3 ρ z)
  | B _ _ _ hb => cases hb
  | C _ _ _ hc => cases hc
  | W _ _ hw => cases hw
  | T _ _ ht => cases ht
  | I x _ => exact appM3_I (evalM3 ρ x)
  | J _ _ _ _ hj => cases hj
  | appL _ _ ih => simp only [evalM3, ih]
  | appR _ _ ih => simp only [evalM3, ih]

/-- **Law 5 (`M3` Soundness)**: Full `{S, I}` conversion `BConv basisSI` preserves `evalM3`. -/
theorem evalM3_bconv (ρ : Nat → Fin 3) {t u : BTerm} (h : BConv basisSI t u) :
    evalM3 ρ t = evalM3 ρ u := by
  induction h with
  | step s => exact evalM3_bstep ρ s
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private def env202 : Nat → Fin 3
  | 0 => ⟨2, by omega⟩
  | 1 => ⟨0, by omega⟩
  | 2 => ⟨2, by omega⟩
  | _ => ⟨0, by omega⟩

private def env220 : Nat → Fin 3
  | 0 => ⟨2, by omega⟩
  | 1 => ⟨2, by omega⟩
  | 2 => ⟨0, by omega⟩
  | _ => ⟨0, by omega⟩

theorem no_W_in_SI (F : BTerm) (hF : InBasis basisSI F) :
    ¬ BConv basisSI (F ⋄ vx ⋄ vy) ((vx ⋄ vy) ⋄ vy) := by
  intro h
  have heq := evalM3_bconv env202 h
  simp [evalM3, evalM3_closed env202 hF, env202, appM3] at heq

theorem no_B_in_SI (F : BTerm) (hF : InBasis basisSI F) :
    ¬ BConv basisSI (F ⋄ vx ⋄ vy ⋄ vz) (vx ⋄ (vy ⋄ vz)) := by
  intro h
  have heq := evalM3_bconv env220 h
  simp [evalM3, evalM3_closed env220 hF, env220, appM3] at heq

theorem no_C_in_SI (F : BTerm) (hF : InBasis basisSI F) :
    ¬ BConv basisSI (F ⋄ vx ⋄ vy ⋄ vz) ((vx ⋄ vz) ⋄ vy) := by
  intro h
  have heq := evalM3_bconv env202 h
  simp [evalM3, evalM3_closed env202 hF, env202, appM3] at heq

theorem no_T_in_SI (F : BTerm) (hF : InBasis basisSI F) :
    ¬ BConv basisSI (F ⋄ vx ⋄ vy) (vy ⋄ vx) := by
  intro h
  have heq := evalM3_bconv env202 h
  simp [evalM3, evalM3_closed env202 hF, env202, appM3] at heq

theorem no_K_in_SI (F : BTerm) (hF : InBasis basisSI F) :
    ¬ BConv basisSI (F ⋄ vx ⋄ vy) vx := by
  intro h
  have heq := evalM3_bconv env202 h
  simp [evalM3, evalM3_closed env202 hF, env202, appM3] at heq

theorem no_c0_in_SI (F : BTerm) (hF : InBasis basisSI F) :
    ¬ BConv basisSI (F ⋄ vx ⋄ vy) vy := by
  intro h
  have heq := evalM3_bconv env202 h
  simp [evalM3, evalM3_closed env202 hF, env202, appM3] at heq

theorem no_c2_in_SI (F : BTerm) (hF : InBasis basisSI F) :
    ¬ BConv basisSI (F ⋄ vx ⋄ vy) (vx ⋄ (vx ⋄ vy)) := by
  intro h
  have heq := evalM3_bconv env202 h
  simp [evalM3, evalM3_closed env202 hF, env202, appM3] at heq

theorem no_J_in_SI (F : BTerm) (hF : InBasis basisSI F) :
    ¬ BConv basisSI (F ⋄ vx ⋄ vy ⋄ vz ⋄ vw) ((vx ⋄ vy) ⋄ ((vx ⋄ vw) ⋄ vz)) := by
  intro h
  have heq := evalM3_bconv env202 h
  simp [evalM3, evalM3_closed env202 hF, env202, appM3] at heq

/-- Syntactic `{S, I}` invariant for `F ⋄ f ⋄ x` (`f = var 0`, `x = var 1`):
either `varCount 1 u ≥ 2`, or `u = g ⋄ var 1` with `varCount 1 g = 0` and `varCount 0 g ≥ 1`. -/
def SIOnlyRightX (u : BTerm) : Prop :=
  2 ≤ varCount 1 u ∨ ∃ g, u = g ⋄ vy ∧ varCount 1 g = 0 ∧ 1 ≤ varCount 0 g

theorem siOnlyRightX_step {t u : BTerm} (ht : SIOnlyRightX t) (h : BStep basisSI t u) :
    SIOnlyRightX u := by
  rcases ht with h2 | ⟨g, rfl, hg1, hg0⟩
  · exact .inl (Nat.le_trans h2 (varCount_mono_step 1 h))
  · cases h with
    | S a b _ _ =>
      -- `S ⋄ a ⋄ b ⋄ vy → (a ⋄ vy) ⋄ (b ⋄ vy)` has `varCount 1 ≥ 2`
      exact .inl (by simp [varCount]; omega)
    | B _ _ _ hb => cases hb
    | C _ _ _ hc => cases hc
    | W _ _ hw => cases hw
    | T _ _ ht => cases ht
    | I _ _ =>
      -- `g = cI` contradicts `1 ≤ varCount 0 g`
      simp [varCount] at hg0
    | J _ _ _ _ hj => cases hj
    | appL _ s =>
      exact .inr ⟨_, rfl,
        by
          -- Wait: `varCount 1 g = 0` stays `0` under `BStep basisSI`!
          have h0 : ∀ {a b : BTerm}, BStep basisSI a b → varCount 1 a = 0 → varCount 1 b = 0 := by
            intro a b hs
            induction hs with
            | S _ _ _ _ => intro h1; simp only [varCount] at h1 ⊢; omega
            | B _ _ _ hb => cases hb
            | C _ _ _ hc => cases hc
            | W _ _ hw => cases hw
            | T _ _ ht => cases ht
            | I _ _ => intro h1; simp only [varCount] at h1 ⊢; omega
            | J _ _ _ _ hj => cases hj
            | appL _ _ ih => intro h1; simp only [varCount] at h1 ⊢; have := ih (by omega); omega
            | appR _ _ ih => intro h1; simp only [varCount] at h1 ⊢; have := ih (by omega); omega
          exact h0 s hg1,
        Nat.le_trans hg0 (varCount_mono_step 0 s)⟩
    | appR _ s => cases s

theorem siOnlyRightX_bsteps {t u : BTerm} (ht : SIOnlyRightX t) (h : BSteps basisSI t u) :
    SIOnlyRightX u := by
  induction h with
  | refl _ => exact ht
  | step s _ ih => exact ih (siOnlyRightX_step ht s)

theorem varCount_iterApp_1 (n : Nat) : varCount 1 (iterApp n vx vy) = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [iterApp, varCount, ih]

/-- **No Church Numerals `c_n` (`n ≥ 2`) in `{S, I}`**: lifts `ChurchObstruction` Theorem H3
from pure `S` to `{S, I}` for EVERY `n ≥ 2` (both even and odd). -/
theorem no_church_ge_two_in_SI (F : BTerm) (hF : InBasis basisSI F) (n : Nat) (hn : 2 ≤ n) :
    ¬ BSteps basisSI (F ⋄ vx ⋄ vy) (iterApp n vx vy) := by
  intro h
  have hstart : SIOnlyRightX (F ⋄ vx ⋄ vy) :=
    .inr ⟨F ⋄ vx, rfl, by simp [varCount, varCount_of_inBasis 1 hF], by simp [varCount]⟩
  rcases siOnlyRightX_bsteps hstart h with h2 | ⟨g, heq, _, _⟩
  · rw [varCount_iterApp_1] at h2; omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simp [iterApp] at heq

/-! ## Part 4: Sharpness — Minimal Universal Crossings (`{S, B, I}`, `{S, B, C, I}`, `{I, J}`) -/

/-! ### 4.1 `{S, T}` Unlocks `W` and `M` Without `I`, and `{S, B, I}` Crosses the Church-Numeral Wall -/

def W_st : BTerm := cS ⋄ cT
def M_st : BTerm := cS ⋄ cT ⋄ cT

theorem W_st_inBasis : InBasis basisST W_st := ⟨rfl, rfl⟩
theorem M_st_inBasis : InBasis basisST M_st := ⟨⟨rfl, rfl⟩, rfl⟩

theorem W_st_spec (x y : BTerm) : BSteps basisST (W_st ⋄ x ⋄ y) ((x ⋄ y) ⋄ y) :=
  .step (.S cT x y rfl) (.step (.T y (x ⋄ y) rfl) (.refl _))

theorem M_st_spec (x : BTerm) : BSteps basisST (M_st ⋄ x) (x ⋄ x) :=
  .step (.S cT cT x rfl) (.step (.T x (cT ⋄ x) rfl) (.step (.T x x rfl) (.refl _)))

def churchSBI : Nat → BTerm
  | 0 => cI -- c_1
  | n + 1 => cS ⋄ cB ⋄ churchSBI n

theorem churchSBI_inBasis : ∀ n, InBasis basisSBI (churchSBI n)
  | 0 => rfl
  | n + 1 => ⟨⟨rfl, rfl⟩, churchSBI_inBasis n⟩

/-- Adding `B` to `{S, I}` immediately crosses the Church-numeral wall: `c_{n+1} ⋄ f ⋄ x →* f^{n+1} x`. -/
theorem churchSBI_spec : ∀ n (f x : BTerm),
    BSteps basisSBI (churchSBI n ⋄ f ⋄ x) (iterApp (n + 1) f x)
  | 0, f, x =>
    .step (.appL x (.I f rfl)) (.refl _)
  | n + 1, f, x =>
    .step (.appL x (.S cB (churchSBI n) f rfl))
      (.step (.B f (churchSBI n ⋄ f) x rfl)
        (.appR f (churchSBI_spec n f x)))

/-! ### 4.2 `{S, B, C, I}` Achieves Full `λI`-Completeness (`{B, C, W, I}`) & Curry's `Y` -/

def W_sbci : BTerm := cC ⋄ cS ⋄ cI
def T_sbci : BTerm := cC ⋄ cI
def M_sbci : BTerm := cS ⋄ cI ⋄ cI
def Y_sbci : BTerm := cB ⋄ M_sbci ⋄ (cC ⋄ cB ⋄ M_sbci)

theorem W_sbci_inBasis : InBasis basisSBCI W_sbci := ⟨⟨rfl, rfl⟩, rfl⟩
theorem T_sbci_inBasis : InBasis basisSBCI T_sbci := ⟨rfl, rfl⟩
theorem Y_sbci_inBasis : InBasis basisSBCI Y_sbci :=
  ⟨⟨rfl, ⟨⟨rfl, rfl⟩, rfl⟩⟩, ⟨⟨rfl, rfl⟩, ⟨⟨rfl, rfl⟩, rfl⟩⟩⟩

theorem W_sbci_spec (x y : BTerm) : BSteps basisSBCI (W_sbci ⋄ x ⋄ y) ((x ⋄ y) ⋄ y) :=
  .step (.appL y (.C cS cI x rfl))
    (.step (.S x cI y rfl)
      (.step (.appR (x ⋄ y) (.I y rfl)) (.refl _)))

theorem T_sbci_spec (x y : BTerm) : BSteps basisSBCI (T_sbci ⋄ x ⋄ y) (y ⋄ x) :=
  .step (.C cI x y rfl) (.step (.appL x (.I y rfl)) (.refl _))

/-- Curry's fixed-point combinator `Y` in `{S, B, C, I}`: `Y ⋄ f =_{SBCI} f ⋄ (Y ⋄ f)`. -/
theorem Y_sbci_conv (f : BTerm) : BConv basisSBCI (Y_sbci ⋄ f) (f ⋄ (Y_sbci ⋄ f)) := by
  let core := cB ⋄ f ⋄ M_sbci
  have h1 : BSteps basisSBCI (Y_sbci ⋄ f) (M_sbci ⋄ core) :=
    .step (.B M_sbci (cC ⋄ cB ⋄ M_sbci) f rfl)
      (.step (.appR M_sbci (.C cB M_sbci f rfl)) (.refl _))
  have h2 : BSteps basisSBCI (M_sbci ⋄ core) (f ⋄ (M_sbci ⋄ core)) :=
    .step (.S cI cI core rfl)
      (.step (.appL (cI ⋄ core) (.I core rfl))
        (.step (.appR core (.I core rfl))
          (.step (.B f M_sbci core rfl) (.refl _))))
  have h3 : BSteps basisSBCI (f ⋄ (Y_sbci ⋄ f)) (f ⋄ (M_sbci ⋄ core)) :=
    BSteps.appR f h1
  exact .trans (bconv_of_bsteps (h1.trans h2)) (.symm (bconv_of_bsteps h3))

/-- **Sharp Minimal `λI`-Completeness Phase Transition for `{S, B, C, I}`**:
1. `{S, B, C, I}` generates the full `λI`-complete basis `{B, C, W, I}` (specifically `W_sbci`),
2. Dropping `I` (`{S, B, C}`) cannot define `I`,
3. Dropping `C` (`{S, B, W, I}`) cannot define `C`,
4. Dropping `B` (`{S, C, W, T, I}`) cannot define `B`. -/
theorem sbci_minimal_phase_transition :
    (InBasis basisSBCI W_sbci ∧ ∀ x y, BSteps basisSBCI (W_sbci ⋄ x ⋄ y) ((x ⋄ y) ⋄ y)) ∧
    (∀ F, ¬ BConv basisSBC (F ⋄ vx) vx) ∧
    (∀ F, ¬ BConv basisSBWI (F ⋄ vx ⋄ vy ⋄ vz) ((vx ⋄ vz) ⋄ vy)) ∧
    (∀ F, InBasis basisSCWTI F → ¬ BSteps basisSCWTI (F ⋄ vx ⋄ vy ⋄ vz) (vx ⋄ (vy ⋄ vz))) :=
  ⟨⟨W_sbci_inBasis, W_sbci_spec⟩,
   fun F => no_I_without_I (bs := basisSBC) rfl F,
   no_C_in_SBWI,
   no_B_in_SCWTI⟩

/-! ### 4.3 2-Combinator Collapse: Rosser's `{I, J}` Generates ALL of `{T, C, B, W, S}` -/

def T_ij : BTerm := cJ ⋄ cI ⋄ cI
def Q_ij : BTerm := cJ ⋄ cI
def R_ij : BTerm := cJ ⋄ T_ij
def C_ij : BTerm := R_ij ⋄ R_ij ⋄ R_ij
def B_ij : BTerm := C_ij ⋄ (Q_ij ⋄ C_ij) ⋄ Q_ij
def U_ij : BTerm := C_ij ⋄ (B_ij ⋄ cJ ⋄ T_ij)
def V_ij : BTerm := C_ij ⋄ (B_ij ⋄ C_ij ⋄ U_ij) ⋄ cI
def W_ij : BTerm := C_ij ⋄ (B_ij ⋄ C_ij ⋄ V_ij) ⋄ T_ij
def S_ij : BTerm := B_ij ⋄ (B_ij ⋄ (B_ij ⋄ W_ij) ⋄ C_ij) ⋄ (B_ij ⋄ B_ij)

theorem T_ij_inBasis : InBasis basisIJ T_ij := ⟨⟨rfl, rfl⟩, rfl⟩
theorem Q_ij_inBasis : InBasis basisIJ Q_ij := ⟨rfl, rfl⟩
theorem R_ij_inBasis : InBasis basisIJ R_ij := ⟨rfl, T_ij_inBasis⟩
theorem C_ij_inBasis : InBasis basisIJ C_ij := ⟨⟨R_ij_inBasis, R_ij_inBasis⟩, R_ij_inBasis⟩
theorem B_ij_inBasis : InBasis basisIJ B_ij :=
  ⟨⟨C_ij_inBasis, ⟨Q_ij_inBasis, C_ij_inBasis⟩⟩, Q_ij_inBasis⟩
theorem W_ij_inBasis : InBasis basisIJ W_ij := by
  have hU : InBasis basisIJ U_ij := ⟨C_ij_inBasis, ⟨⟨B_ij_inBasis, rfl⟩, T_ij_inBasis⟩⟩
  have hV : InBasis basisIJ V_ij := ⟨⟨C_ij_inBasis, ⟨⟨B_ij_inBasis, C_ij_inBasis⟩, hU⟩⟩, rfl⟩
  exact ⟨⟨C_ij_inBasis, ⟨⟨B_ij_inBasis, C_ij_inBasis⟩, hV⟩⟩, T_ij_inBasis⟩
theorem S_ij_inBasis : InBasis basisIJ S_ij :=
  ⟨⟨B_ij_inBasis, ⟨⟨B_ij_inBasis, ⟨B_ij_inBasis, W_ij_inBasis⟩⟩, C_ij_inBasis⟩⟩,
    ⟨B_ij_inBasis, B_ij_inBasis⟩⟩

theorem T_ij_spec (x y : BTerm) : BSteps basisIJ (T_ij ⋄ x ⋄ y) (y ⋄ x) :=
  .step (.J cI cI x y rfl)
    (.step (.appL ((cI ⋄ y) ⋄ x) (.I cI rfl))
      (.step (.I ((cI ⋄ y) ⋄ x) rfl)
        (.step (.appL x (.I y rfl)) (.refl _))))

theorem Q_ij_spec (x y z : BTerm) : BSteps basisIJ (Q_ij ⋄ x ⋄ y ⋄ z) (x ⋄ (z ⋄ y)) :=
  .step (.J cI x y z rfl)
    (.step (.appL ((cI ⋄ z) ⋄ y) (.I x rfl))
      (.step (.appR x (.appL y (.I z rfl))) (.refl _)))

theorem R_ij_spec (x y z : BTerm) : BSteps basisIJ (R_ij ⋄ x ⋄ y ⋄ z) ((y ⋄ z) ⋄ x) :=
  .step (.J T_ij x y z rfl)
    ((BSteps.appR (T_ij ⋄ x) (T_ij_spec z y)).trans (T_ij_spec x (y ⋄ z)))

theorem C_ij_spec (x y z : BTerm) : BSteps basisIJ (C_ij ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ y) :=
  ((BSteps.appL z (BSteps.appL y (R_ij_spec R_ij R_ij x))).trans
    (BSteps.appL z (R_ij_spec x R_ij y))).trans
      (R_ij_spec y x z)

theorem B_ij_spec (x y z : BTerm) : BSteps basisIJ (B_ij ⋄ x ⋄ y ⋄ z) (x ⋄ (y ⋄ z)) :=
  ((BSteps.appL z (BSteps.appL y (C_ij_spec (Q_ij ⋄ C_ij) Q_ij x))).trans
    (BSteps.appL z (BSteps.appL y (Q_ij_spec C_ij x Q_ij)))).trans
      ((C_ij_spec (Q_ij ⋄ x) y z).trans (Q_ij_spec x z y))

theorem W_ij_spec (x y : BTerm) : BSteps basisIJ (W_ij ⋄ x ⋄ y) ((x ⋄ y) ⋄ y) := by
  have step1 : BSteps basisIJ (W_ij ⋄ x ⋄ y) (V_ij ⋄ x ⋄ y ⋄ T_ij) :=
    ((BSteps.appL y (C_ij_spec (B_ij ⋄ C_ij ⋄ V_ij) T_ij x)).trans
      (BSteps.appL y (B_ij_spec C_ij V_ij x |> fun h => BSteps.appL T_ij h))).trans
        (C_ij_spec (V_ij ⋄ x) T_ij y)
  have step2 : BSteps basisIJ (V_ij ⋄ x ⋄ y ⋄ T_ij) (U_ij ⋄ x ⋄ y ⋄ cI ⋄ T_ij) :=
    BSteps.appL T_ij
      (((BSteps.appL y (C_ij_spec (B_ij ⋄ C_ij ⋄ U_ij) cI x)).trans
        (BSteps.appL y (BSteps.appL cI (B_ij_spec C_ij U_ij x)))).trans
          (C_ij_spec (U_ij ⋄ x) cI y))
  have step3 : BSteps basisIJ (U_ij ⋄ x ⋄ y ⋄ cI ⋄ T_ij) (cJ ⋄ (T_ij ⋄ y) ⋄ x ⋄ cI ⋄ T_ij) :=
    BSteps.appL T_ij (BSteps.appL cI
      ((C_ij_spec (B_ij ⋄ cJ ⋄ T_ij) x y).trans
        (BSteps.appL x (B_ij_spec cJ T_ij y))))
  have step4 : BSteps basisIJ (cJ ⋄ (T_ij ⋄ y) ⋄ x ⋄ cI ⋄ T_ij) ((x ⋄ y) ⋄ y) :=
    .step (.J (T_ij ⋄ y) x cI T_ij rfl)
      ((BSteps.appL ((T_ij ⋄ y ⋄ T_ij) ⋄ cI) (T_ij_spec y x)).trans
        (BSteps.appR (x ⋄ y)
          ((BSteps.appL cI (T_ij_spec y T_ij)).trans
            ((T_ij_spec y cI).trans (.step (.I y rfl) (.refl _))))))
  exact step1.trans (step2.trans (step3.trans step4))

theorem S_ij_spec (x y z : BTerm) : BSteps basisIJ (S_ij ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ (y ⋄ z)) := by
  have step1 : BSteps basisIJ (S_ij ⋄ x ⋄ y ⋄ z)
      ((B_ij ⋄ (B_ij ⋄ W_ij) ⋄ C_ij) ⋄ (B_ij ⋄ B_ij ⋄ x) ⋄ y ⋄ z) :=
    BSteps.appL z (BSteps.appL y (B_ij_spec (B_ij ⋄ (B_ij ⋄ W_ij) ⋄ C_ij) (B_ij ⋄ B_ij) x))
  have step2 : BSteps basisIJ
      ((B_ij ⋄ (B_ij ⋄ W_ij) ⋄ C_ij) ⋄ (B_ij ⋄ B_ij ⋄ x) ⋄ y ⋄ z)
      ((B_ij ⋄ W_ij) ⋄ (C_ij ⋄ (B_ij ⋄ B_ij ⋄ x)) ⋄ y ⋄ z) :=
    BSteps.appL z (BSteps.appL y (B_ij_spec (B_ij ⋄ W_ij) C_ij (B_ij ⋄ B_ij ⋄ x)))
  have step3 : BSteps basisIJ
      ((B_ij ⋄ W_ij) ⋄ (C_ij ⋄ (B_ij ⋄ B_ij ⋄ x)) ⋄ y ⋄ z)
      (W_ij ⋄ (C_ij ⋄ (B_ij ⋄ B_ij ⋄ x) ⋄ y) ⋄ z) :=
    BSteps.appL z (B_ij_spec W_ij (C_ij ⋄ (B_ij ⋄ B_ij ⋄ x)) y)
  have step4 : BSteps basisIJ
      (W_ij ⋄ (C_ij ⋄ (B_ij ⋄ B_ij ⋄ x) ⋄ y) ⋄ z)
      ((C_ij ⋄ (B_ij ⋄ B_ij ⋄ x) ⋄ y ⋄ z) ⋄ z) :=
    W_ij_spec (C_ij ⋄ (B_ij ⋄ B_ij ⋄ x) ⋄ y) z
  have step5 : BSteps basisIJ
      ((C_ij ⋄ (B_ij ⋄ B_ij ⋄ x) ⋄ y ⋄ z) ⋄ z)
      ((B_ij ⋄ B_ij ⋄ x ⋄ z ⋄ y) ⋄ z) :=
    BSteps.appL z (C_ij_spec (B_ij ⋄ B_ij ⋄ x) y z)
  have step6 : BSteps basisIJ
      ((B_ij ⋄ B_ij ⋄ x ⋄ z ⋄ y) ⋄ z)
      ((x ⋄ z) ⋄ (y ⋄ z)) :=
    (BSteps.appL z (BSteps.appL y (B_ij_spec B_ij x z))).trans
      (B_ij_spec (x ⋄ z) y z)
  exact step1.trans (step2.trans (step3.trans (step4.trans (step5.trans step6))))

/-- **2-Combinator Collapse (Rosser's `{I, J}`)**: Just `{I, J}` generates the full
`λI`-complete basis `{B, C, W, I}` together with `S` and `T` under `BSteps basisIJ`. -/
theorem rosser_IJ_lambdaI_complete :
    (InBasis basisIJ B_ij ∧ ∀ x y z, BSteps basisIJ (B_ij ⋄ x ⋄ y ⋄ z) (x ⋄ (y ⋄ z))) ∧
    (InBasis basisIJ C_ij ∧ ∀ x y z, BSteps basisIJ (C_ij ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ y)) ∧
    (InBasis basisIJ W_ij ∧ ∀ x y,   BSteps basisIJ (W_ij ⋄ x ⋄ y) ((x ⋄ y) ⋄ y)) ∧
    (InBasis basisIJ S_ij ∧ ∀ x y z, BSteps basisIJ (S_ij ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ (y ⋄ z))) ∧
    (InBasis basisIJ T_ij ∧ ∀ x y,   BSteps basisIJ (T_ij ⋄ x ⋄ y) (y ⋄ x)) :=
  ⟨⟨B_ij_inBasis, B_ij_spec⟩,
   ⟨C_ij_inBasis, C_ij_spec⟩,
   ⟨W_ij_inBasis, W_ij_spec⟩,
   ⟨S_ij_inBasis, S_ij_spec⟩,
   ⟨T_ij_inBasis, T_ij_spec⟩⟩

end WeakBases
