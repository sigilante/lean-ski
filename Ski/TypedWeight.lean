import Ski.TypedTable

/-!
# With types, `J` adds nothing to the other six

The weight of a type: atoms get integers and `wt (a ⟶ b) = wt b - wt a`.  The type of an
application weighs the sum of the weights of its two parts, so the weight of the type of a term
is the sum over its leaves.  The leaves `B`, `C`, `T`, `I` weigh `0`; `S` and `W` weigh the weight
of the type of the argument they duplicate; `J` at `(a ⟶ b ⟶ b) ⟶ a ⟶ b ⟶ a ⟶ b` weighs `- wt a`.

`lift_step`, `rsteps_of_typed`: follow a reduction of a typed term whose variables weigh at least
`1` down to a term with no combinators.  Going backwards, every leaf weighs at least `0`; so at a
step `J x y z w → x y (x w z)` the terms `x`, `y`, `w` contain no variable.  The reduction is a
chain of restricted steps (`RStep`).

For restricted steps six invariants give seven negative results, all for definability with types
(the word of a term is its variables read from left to right):

* `not_tdefT_noCT`, `not_tdefC_noCT`: inside `{S, B, W, I, J}` a step keeps the word or makes it
  longer;
* `not_tdefS_noSCT`: inside `{B, W, I, J}` a step doubles a (possibly empty) factor of the word;
* `not_tdefB_noB`: without `B`, while the number of variable occurrences does not grow, every
  argument holds at most one variable occurrence;
* `not_tdefS_noSB`: inside `{C, W, T, I, J}` every argument holds at most one distinct variable;
* `not_tdefC_noBC`: inside `{S, W, T, I, J}`, under the same condition and with every argument
  holding at most one variable occurrence, a step keeps the word or swaps its first two letters;
* `not_tdefW_noCWT`: inside `{S, B, I, J}`, while the word is `x y` no combinator stands to the
  right of a variable, and the first doubling does not give `x y y`.

`tdef7_iff`: the table.  `TDef X bs` holds exactly when `tpos7 X` holds of the membership bits.
`tpos7_J_free`: for `X` other than `J` the criterion does not depend on whether `J` is in the
basis.  `tconv7_iff`: the same table for conversion at distinct variables.
-/

set_option autoImplicit false

namespace TypedTable
open WeakBases HelperComplete HelperTable FullTable

/-! ## Restricted steps -/

/-- One-step reduction in which a `J` step needs its first, second and fourth arguments free of
variables. -/
inductive RStep (bs : Basis) : BTerm → BTerm → Prop
  | S (x y z : BTerm) (h : bs .S = true) : RStep bs (cS ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ (y ⋄ z))
  | B (x y z : BTerm) (h : bs .B = true) : RStep bs (cB ⋄ x ⋄ y ⋄ z) (x ⋄ (y ⋄ z))
  | C (x y z : BTerm) (h : bs .C = true) : RStep bs (cC ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ y)
  | W (x y : BTerm)   (h : bs .W = true) : RStep bs (cW ⋄ x ⋄ y) ((x ⋄ y) ⋄ y)
  | T (x y : BTerm)   (h : bs .T = true) : RStep bs (cT ⋄ x ⋄ y) (y ⋄ x)
  | I (x : BTerm)     (h : bs .I = true) : RStep bs (cI ⋄ x) x
  | J (x y z w : BTerm) (h : bs .J = true) (hx : varCountAll x = 0) (hy : varCountAll y = 0)
      (hw : varCountAll w = 0) : RStep bs (cJ ⋄ x ⋄ y ⋄ z ⋄ w) ((x ⋄ y) ⋄ ((x ⋄ w) ⋄ z))
  | appL {f f' : BTerm} (a : BTerm) : RStep bs f f' → RStep bs (f ⋄ a) (f' ⋄ a)
  | appR (f : BTerm) {a a' : BTerm} : RStep bs a a' → RStep bs (f ⋄ a) (f ⋄ a')

inductive RSteps (bs : Basis) : BTerm → BTerm → Prop
  | refl (t : BTerm) : RSteps bs t t
  | step {t u v : BTerm} : RStep bs t u → RSteps bs u v → RSteps bs t v

theorem RStep.toBStep {bs : Basis} {t u : BTerm} (h : RStep bs t u) : BStep bs t u := by
  induction h with
  | S x y z h => exact .S x y z h
  | B x y z h => exact .B x y z h
  | C x y z h => exact .C x y z h
  | W x y h => exact .W x y h
  | T x y h => exact .T x y h
  | I x h => exact .I x h
  | J x y z w h _ _ _ => exact .J x y z w h
  | appL a _ ih => exact .appL a ih
  | appR f _ ih => exact .appR f ih

theorem RStep.count_le {bs : Basis} {t u : BTerm} (h : RStep bs t u) :
    varCountAll t ≤ varCountAll u := varCountAll_mono_step h.toBStep

theorem RSteps.count_le {bs : Basis} {t u : BTerm} (h : RSteps bs t u) :
    varCountAll t ≤ varCountAll u := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step s _ ih => exact Nat.le_trans s.count_le ih

/-! ## Annotated terms and the weight -/

/-- The weight of a type, from weights `aw` of the atoms. -/
def wt (aw : Nat → Int) : Ty → Int
  | .atom k => aw k
  | .arr a b => wt aw b - wt aw a

/-- Terms in which each combinator carries the instance of its principal type. -/
inductive ATerm
  | comb (X : Comb) (a b c : Ty)
  | var (n : Nat)
  | app (f x : ATerm)

def erase : ATerm → BTerm
  | .comb X _ _ _ => .comb X
  | .var n => .var n
  | .app f x => erase f ⋄ erase x

/-- Typing of annotated terms; the variable `n` has the type `Γ n`. -/
inductive ATy (Γ : Nat → Ty) : ATerm → Ty → Prop
  | comb (X : Comb) (a b c : Ty) : ATy Γ (.comb X a b c) (pt X a b c)
  | var (n : Nat) : ATy Γ (.var n) (Γ n)
  | app {f x : ATerm} {a b : Ty} : ATy Γ f (a ⟶ b) → ATy Γ x a → ATy Γ (.app f x) b

/-- The sum of the weights of the leaves. -/
def lw (aw : Nat → Int) (Γ : Nat → Ty) : ATerm → Int
  | .comb X a b c => wt aw (pt X a b c)
  | .var n => wt aw (Γ n)
  | .app f x => lw aw Γ f + lw aw Γ x

theorem lw_eq {aw : Nat → Int} {Γ : Nat → Ty} {A : ATerm} {τ : Ty} (h : ATy Γ A τ) :
    lw aw Γ A = wt aw τ := by
  induction h with
  | comb => rfl
  | var => rfl
  | app _ _ ihf ihx => simp only [lw, wt] at *; omega

/-- Every combinator leaf weighs at least `0`. -/
def Good (aw : Nat → Int) : ATerm → Prop
  | .comb X a b c => 0 ≤ wt aw (pt X a b c)
  | .var _ => True
  | .app f x => Good aw f ∧ Good aw x

theorem good_nonneg {aw : Nat → Int} {Γ : Nat → Ty} (hΓ : ∀ n, 1 ≤ wt aw (Γ n)) :
    ∀ {A : ATerm}, Good aw A → 0 ≤ lw aw Γ A
  | .comb _ _ _ _, h => h
  | .var n, _ => by have := hΓ n; simp only [lw]; omega
  | .app f x, ⟨hf, hx⟩ => by
    have := good_nonneg hΓ hf; have := good_nonneg hΓ hx; simp only [lw]; omega

theorem closed_of_lw_zero {aw : Nat → Int} {Γ : Nat → Ty} (hΓ : ∀ n, 1 ≤ wt aw (Γ n)) :
    ∀ {A : ATerm}, Good aw A → lw aw Γ A = 0 → varCountAll (erase A) = 0
  | .comb _ _ _ _, _, _ => rfl
  | .var n, _, h => by have := hΓ n; simp only [lw] at h; omega
  | .app f x, ⟨hf, hx⟩, h => by
    have := good_nonneg hΓ hf; have := good_nonneg hΓ hx
    simp only [lw] at h
    simp only [erase, varCountAll, closed_of_lw_zero hΓ hf (by omega),
      closed_of_lw_zero hΓ hx (by omega)]

/-- No combinator occurs. -/
def NoComb : BTerm → Prop
  | .comb _ => False
  | .var _ => True
  | .app f a => NoComb f ∧ NoComb a

theorem good_of_noComb {aw : Nat → Int} : ∀ {A : ATerm}, NoComb (erase A) → Good aw A
  | .comb _ _ _ _, h => h.elim
  | .var _, _ => trivial
  | .app _ _, ⟨hf, hx⟩ => ⟨good_of_noComb hf, good_of_noComb hx⟩

theorem erase_app_inv {A : ATerm} {f x : BTerm} (h : erase A = f ⋄ x) :
    ∃ F X, A = .app F X ∧ erase F = f ∧ erase X = x := by
  cases A with
  | comb => cases h
  | var => cases h
  | app F X =>
    simp only [erase, BTerm.app.injEq] at h
    exact ⟨F, X, rfl, h.1, h.2⟩

theorem erase_comb_inv {A : ATerm} {X : Comb} (h : erase A = .comb X) :
    ∃ a b c, A = .comb X a b c := by
  cases A with
  | comb Y a b c =>
    simp only [erase, BTerm.comb.injEq] at h
    subst h
    exact ⟨a, b, c, rfl⟩
  | var => cases h
  | app => cases h

theorem aty_app_inv {Γ : Nat → Ty} {F X : ATerm} {τ : Ty} (h : ATy Γ (.app F X) τ) :
    ∃ a, ATy Γ F (a ⟶ τ) ∧ ATy Γ X a := by
  cases h with
  | app hf hx => exact ⟨_, hf, hx⟩

theorem aty_comb_inv {Γ : Nat → Ty} {X : Comb} {a b c τ : Ty} (h : ATy Γ (.comb X a b c) τ) :
    τ = pt X a b c := by
  cases h
  rfl

/-- One step, followed on an annotated term.  If every leaf of the result weighs at least `0`,
so does every leaf of the source, and the step is a restricted one. -/
theorem lift_step {aw : Nat → Int} {Γ : Nat → Ty} (hΓ : ∀ n, 1 ≤ wt aw (Γ n)) {bs : Basis}
    {t u : BTerm} (h : BStep bs t u) :
    ∀ {A : ATerm} {τ : Ty}, erase A = t → ATy Γ A τ →
      ∃ A', erase A' = u ∧ ATy Γ A' τ ∧ (Good aw A' → Good aw A ∧ RStep bs t u) := by
  induction h with
  | S x y z hS =>
    intro A τ hA hty
    obtain ⟨A3, R, rfl, hA3, rfl⟩ := erase_app_inv hA
    obtain ⟨A2, Q, rfl, hA2, rfl⟩ := erase_app_inv hA3
    obtain ⟨A1, P, rfl, hA1, rfl⟩ := erase_app_inv hA2
    obtain ⟨a, b, c, rfl⟩ := erase_comb_inv hA1
    obtain ⟨t1, h1, hR⟩ := aty_app_inv hty
    obtain ⟨t2, h2, hQ⟩ := aty_app_inv h1
    obtain ⟨t3, h3, hP⟩ := aty_app_inv h2
    have he := aty_comb_inv h3
    simp only [pt, Ty.arr.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    refine ⟨.app (.app P R) (.app Q R), rfl, .app (.app hP hR) (.app hQ hR), ?_⟩
    rintro ⟨⟨gP, gR⟩, gQ, _⟩
    have e1 := lw_eq (aw := aw) hR
    have n1 := good_nonneg hΓ gR
    refine ⟨⟨⟨⟨?_, gP⟩, gQ⟩, gR⟩, .S _ _ _ hS⟩
    simp only [Good, pt, wt]; omega
  | B x y z hB =>
    intro A τ hA hty
    obtain ⟨A3, R, rfl, hA3, rfl⟩ := erase_app_inv hA
    obtain ⟨A2, Q, rfl, hA2, rfl⟩ := erase_app_inv hA3
    obtain ⟨A1, P, rfl, hA1, rfl⟩ := erase_app_inv hA2
    obtain ⟨a, b, c, rfl⟩ := erase_comb_inv hA1
    obtain ⟨t1, h1, hR⟩ := aty_app_inv hty
    obtain ⟨t2, h2, hQ⟩ := aty_app_inv h1
    obtain ⟨t3, h3, hP⟩ := aty_app_inv h2
    have he := aty_comb_inv h3
    simp only [pt, Ty.arr.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    refine ⟨.app P (.app Q R), rfl, .app hP (.app hQ hR), ?_⟩
    rintro ⟨gP, gQ, gR⟩
    refine ⟨⟨⟨⟨?_, gP⟩, gQ⟩, gR⟩, .B _ _ _ hB⟩
    simp only [Good, pt, wt]; omega
  | C x y z hC =>
    intro A τ hA hty
    obtain ⟨A3, R, rfl, hA3, rfl⟩ := erase_app_inv hA
    obtain ⟨A2, Q, rfl, hA2, rfl⟩ := erase_app_inv hA3
    obtain ⟨A1, P, rfl, hA1, rfl⟩ := erase_app_inv hA2
    obtain ⟨a, b, c, rfl⟩ := erase_comb_inv hA1
    obtain ⟨t1, h1, hR⟩ := aty_app_inv hty
    obtain ⟨t2, h2, hQ⟩ := aty_app_inv h1
    obtain ⟨t3, h3, hP⟩ := aty_app_inv h2
    have he := aty_comb_inv h3
    simp only [pt, Ty.arr.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    refine ⟨.app (.app P R) Q, rfl, .app (.app hP hR) hQ, ?_⟩
    rintro ⟨⟨gP, gR⟩, gQ⟩
    refine ⟨⟨⟨⟨?_, gP⟩, gQ⟩, gR⟩, .C _ _ _ hC⟩
    simp only [Good, pt, wt]; omega
  | W x y hW =>
    intro A τ hA hty
    obtain ⟨A2, Q, rfl, hA2, rfl⟩ := erase_app_inv hA
    obtain ⟨A1, P, rfl, hA1, rfl⟩ := erase_app_inv hA2
    obtain ⟨a, b, c, rfl⟩ := erase_comb_inv hA1
    obtain ⟨t1, h1, hQ⟩ := aty_app_inv hty
    obtain ⟨t2, h2, hP⟩ := aty_app_inv h1
    have he := aty_comb_inv h2
    simp only [pt, Ty.arr.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    refine ⟨.app (.app P Q) Q, rfl, .app (.app hP hQ) hQ, ?_⟩
    rintro ⟨⟨gP, gQ⟩, _⟩
    have e1 := lw_eq (aw := aw) hQ
    have n1 := good_nonneg hΓ gQ
    refine ⟨⟨⟨?_, gP⟩, gQ⟩, .W _ _ hW⟩
    simp only [Good, pt, wt]; omega
  | T x y hT =>
    intro A τ hA hty
    obtain ⟨A2, Q, rfl, hA2, rfl⟩ := erase_app_inv hA
    obtain ⟨A1, P, rfl, hA1, rfl⟩ := erase_app_inv hA2
    obtain ⟨a, b, c, rfl⟩ := erase_comb_inv hA1
    obtain ⟨t1, h1, hQ⟩ := aty_app_inv hty
    obtain ⟨t2, h2, hP⟩ := aty_app_inv h1
    have he := aty_comb_inv h2
    simp only [pt, Ty.arr.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    refine ⟨.app Q P, rfl, .app hQ hP, ?_⟩
    rintro ⟨gQ, gP⟩
    refine ⟨⟨⟨?_, gP⟩, gQ⟩, .T _ _ hT⟩
    simp only [Good, pt, wt]; omega
  | I x hI =>
    intro A τ hA hty
    obtain ⟨A1, P, rfl, hA1, rfl⟩ := erase_app_inv hA
    obtain ⟨a, b, c, rfl⟩ := erase_comb_inv hA1
    obtain ⟨t1, h1, hP⟩ := aty_app_inv hty
    have he := aty_comb_inv h1
    simp only [pt, Ty.arr.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨P, rfl, hP, ?_⟩
    intro gP
    refine ⟨⟨?_, gP⟩, .I _ hI⟩
    simp only [Good, pt, wt]; omega
  | J x y z w hJ =>
    intro A τ hA hty
    obtain ⟨A4, W, rfl, hA4, rfl⟩ := erase_app_inv hA
    obtain ⟨A3, Z, rfl, hA3, rfl⟩ := erase_app_inv hA4
    obtain ⟨A2, Y, rfl, hA2, rfl⟩ := erase_app_inv hA3
    obtain ⟨A1, P, rfl, hA1, rfl⟩ := erase_app_inv hA2
    obtain ⟨a, b, c, rfl⟩ := erase_comb_inv hA1
    obtain ⟨t1, h1, hW⟩ := aty_app_inv hty
    obtain ⟨t2, h2, hZ⟩ := aty_app_inv h1
    obtain ⟨t3, h3, hY⟩ := aty_app_inv h2
    obtain ⟨t4, h4, hP⟩ := aty_app_inv h3
    have he := aty_comb_inv h4
    simp only [pt, Ty.arr.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
    refine ⟨.app (.app P Y) (.app (.app P W) Z), rfl, .app (.app hP hY) (.app (.app hP hW) hZ), ?_⟩
    rintro ⟨⟨gP, gY⟩, ⟨_, gW⟩, gZ⟩
    have eP := lw_eq (aw := aw) hP
    have eY := lw_eq (aw := aw) hY
    have eW := lw_eq (aw := aw) hW
    have nP := good_nonneg hΓ gP
    have nY := good_nonneg hΓ gY
    simp only [wt] at eP
    refine ⟨⟨⟨⟨⟨?_, gP⟩, gY⟩, gZ⟩, gW⟩, .J _ _ _ _ hJ (closed_of_lw_zero hΓ gP (by omega))
      (closed_of_lw_zero hΓ gY (by omega)) (closed_of_lw_zero hΓ gW (by omega))⟩
    simp only [Good, pt, wt]; omega
  | @appL f f' a s ih =>
    intro A τ hA hty
    obtain ⟨F, X, rfl, hF, rfl⟩ := erase_app_inv hA
    obtain ⟨t1, h1, hX⟩ := aty_app_inv hty
    obtain ⟨F', hF', hty', hb⟩ := ih hF h1
    refine ⟨.app F' X, by simp only [erase, hF'], .app hty' hX, ?_⟩
    rintro ⟨gF, gX⟩
    obtain ⟨g, r⟩ := hb gF
    exact ⟨⟨g, gX⟩, .appL _ r⟩
  | @appR f a a' s ih =>
    intro A τ hA hty
    obtain ⟨F, X, rfl, rfl, hX⟩ := erase_app_inv hA
    obtain ⟨t1, h1, hXt⟩ := aty_app_inv hty
    obtain ⟨X', hX', hty', hb⟩ := ih hX hXt
    refine ⟨.app F X', by simp only [erase, hX'], .app h1 hty', ?_⟩
    rintro ⟨gF, gX⟩
    obtain ⟨g, r⟩ := hb gX
    exact ⟨⟨gF, g⟩, .appR _ r⟩

/-- **The weight lemma.**  A reduction of a typed term, with variables of weight at least `1`,
to a term with no combinators is a chain of restricted steps. -/
theorem rsteps_of_typed {aw : Nat → Int} {Γ : Nat → Ty} (hΓ : ∀ n, 1 ≤ wt aw (Γ n)) {bs : Basis}
    {t n : BTerm} (h : BSteps bs t n) (hn : NoComb n) :
    ∀ {A : ATerm} {τ : Ty}, erase A = t → ATy Γ A τ → Good aw A ∧ RSteps bs t n := by
  induction h with
  | refl t =>
    intro A τ hA _
    exact ⟨good_of_noComb (by rw [hA]; exact hn), .refl _⟩
  | step s _ ih =>
    intro A τ hA hty
    obtain ⟨A', hA', hty', hb⟩ := lift_step (aw := aw) hΓ s hA hty
    obtain ⟨g', r'⟩ := ih hn hA' hty'
    obtain ⟨g, r⟩ := hb g'
    exact ⟨g, .step r r'⟩

theorem annotate (Γ : Nat → Ty) {F : BTerm} {τ : Ty} (h : HasTy F τ) :
    ∃ A, erase A = F ∧ ATy Γ A τ := by
  induction h with
  | comb X a b c => exact ⟨.comb X a b c, rfl, .comb X a b c⟩
  | app _ _ ihf ihx =>
    obtain ⟨Af, hf, tf⟩ := ihf
    obtain ⟨Ax, hx, tx⟩ := ihx
    exact ⟨.app Af Ax, by simp only [erase, hf, hx], .app tf tx⟩

/-- Atom `k` weighs `k + 1`. -/
def aw1 : Nat → Int := fun k => (k : Int) + 1

/-- The context giving the variables `0`, `1`, `2` the types `t0`, `t1`, `t2`. -/
def ctx (t0 t1 t2 : Ty) : Nat → Ty
  | 0 => t0
  | 1 => t1
  | 2 => t2
  | _ => t0

theorem ctx_pos {t0 t1 t2 : Ty} (h0 : 1 ≤ wt aw1 t0) (h1 : 1 ≤ wt aw1 t1) (h2 : 1 ≤ wt aw1 t2) :
    ∀ n, 1 ≤ wt aw1 (ctx t0 t1 t2 n)
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | _ + 3 => h0

theorem rsteps3 {t0 t1 t2 τ : Ty} (h0 : 1 ≤ wt aw1 t0) (h1 : 1 ≤ wt aw1 t1) (h2 : 1 ≤ wt aw1 t2)
    {bs : Basis} {F n : BTerm} (hF : HasTy F (t0 ⟶ t1 ⟶ t2 ⟶ τ))
    (h : BSteps bs (F ⋄ vx ⋄ vy ⋄ vz) n) (hn : NoComb n) : RSteps bs (F ⋄ vx ⋄ vy ⋄ vz) n := by
  obtain ⟨A, rfl, hA⟩ := annotate (ctx t0 t1 t2) hF
  exact (rsteps_of_typed (ctx_pos h0 h1 h2) h hn
    (A := .app (.app (.app A (.var 0)) (.var 1)) (.var 2)) rfl
    (.app (.app (.app hA (.var 0)) (.var 1)) (.var 2))).2

theorem rsteps2 {t0 t1 τ : Ty} (h0 : 1 ≤ wt aw1 t0) (h1 : 1 ≤ wt aw1 t1)
    {bs : Basis} {F n : BTerm} (hF : HasTy F (t0 ⟶ t1 ⟶ τ))
    (h : BSteps bs (F ⋄ vx ⋄ vy) n) (hn : NoComb n) : RSteps bs (F ⋄ vx ⋄ vy) n := by
  obtain ⟨A, rfl, hA⟩ := annotate (ctx t0 t1 t0) hF
  exact (rsteps_of_typed (ctx_pos h0 h1 h0) h hn
    (A := .app (.app A (.var 0)) (.var 1)) rfl
    (.app (.app hA (.var 0)) (.var 1))).2

/-! ## The word of a term -/

/-- The variables of a term, read from left to right. -/
def word : BTerm → List Nat
  | .comb _ => []
  | .var n => [n]
  | .app f a => word f ++ word a

theorem word_length : ∀ t : BTerm, (word t).length = varCountAll t
  | .comb _ => rfl
  | .var _ => rfl
  | .app f a => by simp only [word, varCountAll, List.length_append, word_length f, word_length a]

theorem word_nil {t : BTerm} (h : varCountAll t = 0) : word t = [] :=
  List.eq_nil_of_length_eq_zero (by rw [word_length]; exact h)

theorem word_of_inBasis {bs : Basis} {F : BTerm} (hF : InBasis bs F) : word F = [] :=
  word_nil (varCountAll_of_inBasis hF)

/-! ## Inside `{S, B, W, I, J}`: the word stays or grows (restricted steps) -/

theorem word_step_noCT {bs : Basis} (hC : bs .C = false) (hT : bs .T = false) {t u : BTerm}
    (h : RStep bs t u) : word u = word t ∨ (word t).length < (word u).length := by
  induction h with
  | S x y z _ =>
    cases hz : word z with
    | nil => left; simp [word, hz]
    | cons a l => right; simp only [word, hz, List.length_append, List.length_cons, List.length_nil]; omega
  | B x y z _ => left; simp [word, List.append_assoc]
  | C _ _ _ h => rw [hC] at h; cases h
  | W x y _ =>
    cases hy : word y with
    | nil => left; simp [word, hy]
    | cons a l => right; simp only [word, hy, List.length_append, List.length_cons, List.length_nil]; omega
  | T _ _ h => rw [hT] at h; cases h
  | I x _ => left; simp [word]
  | J x y z w _ hx hy hw => left; simp [word, word_nil hx, word_nil hy, word_nil hw]
  | appL a _ ih =>
    rcases ih with h | h
    · left; simp only [word, h]
    · right; simp only [word, List.length_append]; omega
  | appR f _ ih =>
    rcases ih with h | h
    · left; simp only [word, h]
    · right; simp only [word, List.length_append]; omega

theorem word_steps_noCT {bs : Basis} (hC : bs .C = false) (hT : bs .T = false) {t n : BTerm}
    (h : RSteps bs t n) :
    (word t).length ≤ (word n).length ∧ ((word n).length = (word t).length → word n = word t) := by
  induction h with
  | refl _ => exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | step s _ ih =>
    obtain ⟨i1, i2⟩ := ih
    rcases word_step_noCT hC hT s with h | h
    · rw [← h]; exact ⟨i1, i2⟩
    · exact ⟨by omega, fun he => absurd he (by omega)⟩

/-- No `T` with types inside `{S, B, W, I, J}`. -/
theorem not_tdefT_noCT {bs : Basis} (hC : bs .C = false) (hT : bs .T = false) : ¬ TDef .T bs := by
  rintro ⟨F, hF, hty, hb⟩
  have hR := rsteps2 (t0 := .atom 0) (t1 := .atom 0 ⟶ .atom 1) (by decide) (by decide)
    (hty (.atom 0) (.atom 1) (.atom 0)) (hb vx vy) ⟨trivial, trivial⟩
  have h := (word_steps_noCT hC hT hR).2
  simp [word, word_of_inBasis hF] at h

/-- No `C` with types inside `{S, B, W, I, J}`. -/
theorem not_tdefC_noCT {bs : Basis} (hC : bs .C = false) (hT : bs .T = false) : ¬ TDef .C bs := by
  rintro ⟨F, hF, hty, hb⟩
  have hR := rsteps3 (t0 := .atom 0 ⟶ .atom 0 ⟶ .atom 2) (t1 := .atom 0) (t2 := .atom 0)
    (by decide) (by decide) (by decide)
    (hty (.atom 0) (.atom 0) (.atom 2)) (hb vx vy vz) ⟨⟨trivial, trivial⟩, trivial⟩
  have h := (word_steps_noCT hC hT hR).2
  simp [word, word_of_inBasis hF] at h

/-! ## Inside `{B, W, I, J}`: a restricted step doubles a (possibly empty) factor of the word -/

theorem word_step_noSCT {bs : Basis} (hS : bs .S = false) (hC : bs .C = false)
    (hT : bs .T = false) {t u : BTerm} (h : RStep bs t u) :
    ∃ p v r, word t = p ++ v ++ r ∧ word u = p ++ v ++ v ++ r := by
  induction h with
  | S _ _ _ h => rw [hS] at h; cases h
  | B x y z _ => exact ⟨word x ++ word y ++ word z, [], [], by simp [word], by simp [word]⟩
  | C _ _ _ h => rw [hC] at h; cases h
  | W x y _ => exact ⟨word x, word y, [], by simp [word], by simp [word]⟩
  | T _ _ h => rw [hT] at h; cases h
  | I x _ => exact ⟨word x, [], [], by simp [word], by simp⟩
  | J x y z w _ hx hy hw =>
    exact ⟨word z, [], [], by simp [word, word_nil hx, word_nil hy, word_nil hw],
      by simp [word, word_nil hx, word_nil hy, word_nil hw]⟩
  | appL a _ ih =>
    obtain ⟨p, v, r, h1, h2⟩ := ih
    exact ⟨p, v, r ++ word a, by simp [word, h1], by simp [word, h2]⟩
  | appR f _ ih =>
    obtain ⟨p, v, r, h1, h2⟩ := ih
    exact ⟨word f ++ p, v, r, by simp [word, h1], by simp [word, h2]⟩

/-- The first of the variables `1`, `2` in a word. -/
def firstYZ (l : List Nat) : Option Nat := (l.filter fun n => n == 1 || n == 2).head?

theorem firstYZ_dup (p v r : List Nat) : firstYZ (p ++ v ++ v ++ r) = firstYZ (p ++ v ++ r) := by
  simp only [firstYZ, List.filter_append]
  generalize p.filter (fun n => n == 1 || n == 2) = P
  generalize v.filter (fun n => n == 1 || n == 2) = V
  cases P <;> cases V <;> simp

theorem firstYZ_steps {bs : Basis} (hS : bs .S = false) (hC : bs .C = false)
    (hT : bs .T = false) {t n : BTerm} (h : RSteps bs t n) :
    firstYZ (word n) = firstYZ (word t) := by
  induction h with
  | refl _ => rfl
  | step s _ ih =>
    obtain ⟨p, v, r, h1, h2⟩ := word_step_noSCT hS hC hT s
    rw [ih, h2, h1, firstYZ_dup]

/-- No `S` with types inside `{B, W, I, J}`. -/
theorem not_tdefS_noSCT {bs : Basis} (hS : bs .S = false) (hC : bs .C = false)
    (hT : bs .T = false) : ¬ TDef .S bs := by
  rintro ⟨F, hF, hty, hb⟩
  have hR := rsteps3 (t0 := .atom 0 ⟶ .atom 1 ⟶ .atom 3) (t1 := .atom 0 ⟶ .atom 1) (t2 := .atom 0)
    (by decide) (by decide) (by decide)
    (hty (.atom 0) (.atom 1) (.atom 3)) (hb vx vy vz) ⟨⟨trivial, trivial⟩, trivial, trivial⟩
  have h := firstYZ_steps hS hC hT hR
  have e1 : word (F ⋄ vx ⋄ vy ⋄ vz) = [0, 1, 2] := by
    rw [show word (F ⋄ vx ⋄ vy ⋄ vz) = word F ++ [0] ++ [1] ++ [2] from rfl, word_of_inBasis hF]
    rfl
  rw [e1] at h
  exact absurd h (by decide)

/-! ## Without `B`: while the count of variables does not grow, an argument holds at most one -/

theorem rightVar_rstep {bs : Basis} (hB : bs .B = false) {t u : BTerm} (h : RStep bs t u)
    (hr : RightVarLe1 t) (heq : varCountAll t = varCountAll u) : RightVarLe1 u := by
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
  | J x y z w _ hx hy hw =>
    obtain ⟨⟨⟨⟨_, hxr, _⟩, hyr, hy1⟩, hzr, hz1⟩, hwr, hw1⟩ := hr
    exact ⟨⟨hxr, hyr, hy1⟩, ⟨⟨hxr, hwr, hw1⟩, hzr, hz1⟩, by simp only [varCountAll]; omega⟩
  | @appL f f' a s ih =>
    have hle := s.count_le
    have hfeq : varCountAll f = varCountAll f' := by simp only [varCountAll] at heq; omega
    exact ⟨ih hr.1 hfeq, hr.2.1, hr.2.2⟩
  | @appR f a a' s ih =>
    have hle := s.count_le
    have haeq : varCountAll a = varCountAll a' := by simp only [varCountAll] at heq; omega
    exact ⟨hr.1, ih hr.2.1 haeq, by rw [← haeq]; exact hr.2.2⟩

theorem rightVar_rsteps {bs : Basis} (hB : bs .B = false) {t n : BTerm} (h : RSteps bs t n)
    (hc : varCountAll n = varCountAll t) (hr : RightVarLe1 t) : RightVarLe1 n := by
  induction h with
  | refl _ => exact hr
  | step s rest ih =>
    have h1 := s.count_le
    have h2 := rest.count_le
    exact ih (by omega) (rightVar_rstep hB s hr (by omega))

theorem rightVar_start3 {bs : Basis} {F : BTerm} (hF : InBasis bs F) :
    RightVarLe1 (F ⋄ vx ⋄ vy ⋄ vz) :=
  ⟨⟨⟨rightVarLe1_of_inBasis hF, trivial, Nat.le_refl _⟩, trivial, Nat.le_refl _⟩, trivial,
    Nat.le_refl _⟩

/-- No `B` with types from a basis without `B`. -/
theorem not_tdefB_noB {bs : Basis} (hB : bs .B = false) : ¬ TDef .B bs := by
  rintro ⟨F, hF, hty, hb⟩
  have hR := rsteps3 (t0 := .atom 1 ⟶ .atom 2) (t1 := .atom 0 ⟶ .atom 1) (t2 := .atom 0)
    (by decide) (by decide) (by decide)
    (hty (.atom 0) (.atom 1) (.atom 2)) (hb vx vy vz) ⟨trivial, trivial, trivial⟩
  have h := rightVar_rsteps hB hR
    (by simp [varCountAll, varCountAll_of_inBasis hF]) (rightVar_start3 hF)
  have := h.2.2
  simp [varCountAll] at this

/-! ## Inside `{C, W, T, I, J}`: an argument holds at most one distinct variable -/

theorem varCount_zero_of_closed (i : Nat) : ∀ {t : BTerm}, varCountAll t = 0 → varCount i t = 0
  | .comb _, _ => rfl
  | .var _, h => by simp [varCountAll] at h
  | .app f a, h => by
    simp only [varCountAll] at h
    simp only [varCount, varCount_zero_of_closed i (t := f) (by omega),
      varCount_zero_of_closed i (t := a) (by omega)]

theorem argOne_rstep {bs : Basis} (hS : bs .S = false) (hB : bs .B = false)
    {t u : BTerm} (h : RStep bs t u) (ht : ArgOne t) : ArgOne u := by
  induction h with
  | S _ _ _ h => rw [hS] at h; cases h
  | B _ _ _ h => rw [hB] at h; cases h
  | J x y z w _ hx hy hw =>
    obtain ⟨⟨⟨⟨_, hxa, _⟩, hya, hyo⟩, hza, hzo⟩, hwa, hwo⟩ := ht
    refine ⟨⟨hxa, hya, hyo⟩, ⟨⟨hxa, hwa, hwo⟩, hza, hzo⟩, ?_⟩
    intro i j hi hj
    simp only [varCount, varCount_zero_of_closed _ hx, varCount_zero_of_closed _ hw] at hi hj
    exact hzo i j (by omega) (by omega)
  | C a b c _ =>
    obtain ⟨⟨⟨_, ha, hao⟩, hb, hbo⟩, hc, hco⟩ := ht
    exact ⟨⟨ha, hc, hco⟩, hb, hbo⟩
  | W a b _ =>
    obtain ⟨⟨_, ha, hao⟩, hb, hbo⟩ := ht
    exact ⟨⟨ha, hb, hbo⟩, hb, hbo⟩
  | T a b _ =>
    obtain ⟨⟨_, ha, hao⟩, hb, hbo⟩ := ht
    exact ⟨hb, ha, hao⟩
  | I a _ => exact ht.2.1
  | appL a _ ih => exact ⟨ih ht.1, ht.2.1, ht.2.2⟩
  | appR f s ih => exact ⟨ht.1, ih ht.2.1, oneVar_step s.toBStep ht.2.2⟩

theorem argOne_rsteps {bs : Basis} (hS : bs .S = false) (hB : bs .B = false)
    {t u : BTerm} (h : RSteps bs t u) (ht : ArgOne t) : ArgOne u := by
  induction h with
  | refl _ => exact ht
  | step s _ ih => exact ih (argOne_rstep hS hB s ht)

/-- No `S` with types inside `{C, W, T, I, J}`. -/
theorem not_tdefS_noSB {bs : Basis} (hS : bs .S = false) (hB : bs .B = false) : ¬ TDef .S bs := by
  rintro ⟨F, hF, hty, hb⟩
  have hR := rsteps3 (t0 := .atom 0 ⟶ .atom 1 ⟶ .atom 3) (t1 := .atom 0 ⟶ .atom 1) (t2 := .atom 0)
    (by decide) (by decide) (by decide)
    (hty (.atom 0) (.atom 1) (.atom 3)) (hb vx vy vz) ⟨⟨trivial, trivial⟩, trivial, trivial⟩
  have h := argOne_rsteps hS hB hR (argOne_start3 hF)
  have := h.2.2 1 2 (by simp [varCount]) (by simp [varCount])
  omega

/-! ## Inside `{S, W, T, I, J}`: under the same conditions a step keeps the word or swaps its
first two letters -/

theorem word_step_noBC {bs : Basis} (hB : bs .B = false) (hC : bs .C = false) {t u : BTerm}
    (h : RStep bs t u) (hr : RightVarLe1 t) (heq : varCountAll t = varCountAll u) :
    word u = word t ∨ ∃ p q r, word t = p :: q :: r ∧ word u = q :: p :: r := by
  induction h with
  | S x y z _ =>
    have hz : varCountAll z = 0 := by simp only [varCountAll] at heq; omega
    left; simp [word, word_nil hz]
  | B _ _ _ h => rw [hB] at h; cases h
  | C _ _ _ h => rw [hC] at h; cases h
  | W x y _ =>
    have hy : varCountAll y = 0 := by simp only [varCountAll] at heq; omega
    left; simp [word, word_nil hy]
  | T x y _ =>
    obtain ⟨⟨_, _, hx1⟩, _, hy1⟩ := hr
    rw [← word_length] at hx1 hy1
    cases hwx : word x with
    | nil => left; simp [word, hwx]
    | cons p px =>
      cases hwy : word y with
      | nil => left; simp [word, hwx, hwy]
      | cons q qy =>
        rw [hwx, List.length_cons] at hx1
        rw [hwy, List.length_cons] at hy1
        have hpx : px = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hqy : qy = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hpx hqy
        right
        exact ⟨p, q, [], by simp [word, hwx, hwy], by simp [word, hwx, hwy]⟩
  | I x _ => left; simp [word]
  | J x y z w _ hx hy hw => left; simp [word, word_nil hx, word_nil hy, word_nil hw]
  | @appL f f' a s ih =>
    have hle := s.count_le
    have hfeq : varCountAll f = varCountAll f' := by simp only [varCountAll] at heq; omega
    rcases ih hr.1 hfeq with h | ⟨p, q, r, h1, h2⟩
    · left; simp only [word, h]
    · right; exact ⟨p, q, r ++ word a, by simp [word, h1], by simp [word, h2]⟩
  | @appR f a a' s ih =>
    have hle := s.count_le
    have haeq : varCountAll a = varCountAll a' := by simp only [varCountAll] at heq; omega
    rcases ih hr.2.1 haeq with h | ⟨p, q, r, h1, _⟩
    · left; simp only [word, h]
    · have h2 := hr.2.2
      rw [← word_length, h1] at h2
      simp only [List.length_cons] at h2
      exact absurd h2 (by omega)

theorem lastZ_rsteps {bs : Basis} (hB : bs .B = false) (hC : bs .C = false) {t n : BTerm}
    (h : RSteps bs t n) (hc : varCountAll n = varCountAll t) (hr : RightVarLe1 t)
    (hw : ∃ p q, word t = [p, q, 2]) : ∃ p q, word n = [p, q, 2] := by
  induction h with
  | refl _ => exact hw
  | step s rest ih =>
    have h1 := s.count_le
    have h2 := rest.count_le
    refine ih (by omega) (rightVar_rstep hB s hr (by omega)) ?_
    obtain ⟨p, q, hpq⟩ := hw
    rcases word_step_noBC hB hC s hr (by omega) with h | ⟨p', q', r, e1, e2⟩
    · exact ⟨p, q, by rw [h, hpq]⟩
    · rw [hpq] at e1
      simp only [List.cons.injEq] at e1
      obtain ⟨rfl, rfl, rfl⟩ := e1
      exact ⟨q, p, e2⟩

/-- No `C` with types inside `{S, W, T, I, J}`. -/
theorem not_tdefC_noBC {bs : Basis} (hB : bs .B = false) (hC : bs .C = false) : ¬ TDef .C bs := by
  rintro ⟨F, hF, hty, hb⟩
  have hR := rsteps3 (t0 := .atom 0 ⟶ .atom 0 ⟶ .atom 2) (t1 := .atom 0) (t2 := .atom 0)
    (by decide) (by decide) (by decide)
    (hty (.atom 0) (.atom 0) (.atom 2)) (hb vx vy vz) ⟨⟨trivial, trivial⟩, trivial⟩
  obtain ⟨p, q, h⟩ := lastZ_rsteps hB hC hR
    (by simp [varCountAll, varCountAll_of_inBasis hF]) (rightVar_start3 hF)
    ⟨0, 1, by simp [word, word_of_inBasis hF]⟩
  simp [word] at h

/-! ## Inside `{S, B, I, J}`: while the word is `x y`, no combinator to the right of a variable -/

/-- No combinator stands to the right of a variable. -/
def Srt : BTerm → Prop
  | .comb _ => True
  | .var _ => True
  | .app f a => Srt f ∧ Srt a ∧ (varCountAll f = 0 ∨ NoComb a)

theorem noComb_pos : ∀ {t : BTerm}, NoComb t → 1 ≤ varCountAll t
  | .comb _, h => h.elim
  | .var _, _ => Nat.le_refl _
  | .app f _, ⟨hf, _⟩ => by have := noComb_pos hf; simp only [varCountAll]; omega

theorem noComb_no_step {bs : Basis} {t u : BTerm} (hn : NoComb t) (h : RStep bs t u) : False := by
  induction h with
  | S _ _ _ _ => exact hn.1.1.1
  | B _ _ _ _ => exact hn.1.1.1
  | C _ _ _ _ => exact hn.1.1.1
  | W _ _ _ => exact hn.1.1
  | T _ _ _ => exact hn.1.1
  | I _ _ => exact hn.1
  | J _ _ _ _ _ _ _ _ => exact hn.1.1.1.1
  | appL _ _ ih => exact ih hn.1
  | appR _ _ ih => exact ih hn.2

theorem srt_of_closed : ∀ {t : BTerm}, varCountAll t = 0 → Srt t
  | .comb _, _ => trivial
  | .var _, _ => trivial
  | .app f a, h => by
    simp only [varCountAll] at h
    exact ⟨srt_of_closed (by omega), srt_of_closed (by omega), .inl (by omega)⟩

theorem srt_step {bs : Basis} (hC : bs .C = false) (hW : bs .W = false) (hT : bs .T = false)
    {t u : BTerm} (h : RStep bs t u) (hs : Srt t) :
    (Srt u ∧ word u = word t) ∨
    ∃ p q r post, r ≠ [] ∧ (p ≠ [] → q ≠ []) ∧ word t = p ++ q ++ r ++ post ∧
      word u = p ++ r ++ q ++ r ++ post := by
  induction h with
  | S x y z _ =>
    obtain ⟨⟨⟨_, sx, _⟩, sy, hxy⟩, sz, hz⟩ := hs
    by_cases hcz : varCountAll z = 0
    · left
      have h0 : varCountAll (cS ⋄ x ⋄ y) = 0 := by
        rcases hz with h | h
        · exact h
        · have := noComb_pos h; omega
      simp only [varCountAll] at h0
      exact ⟨⟨⟨sx, sz, .inl (by omega)⟩, ⟨sy, sz, .inl (by omega)⟩,
        .inl (by simp only [varCountAll]; omega)⟩, by simp [word, word_nil hcz]⟩
    · right
      refine ⟨word x, word y, word z, [], ?_, ?_, by simp [word], by simp [word]⟩
      · intro h; apply hcz; rw [← word_length, h]; rfl
      · intro hx hy
        rcases hxy with h | h
        · simp only [varCountAll] at h
          exact hx (word_nil (by omega))
        · have := noComb_pos h
          rw [← word_length, hy] at this
          simp at this
  | B x y z _ =>
    obtain ⟨⟨⟨_, sx, _⟩, sy, hxy⟩, sz, hz⟩ := hs
    left
    refine ⟨⟨sx, ⟨sy, sz, ?_⟩, ?_⟩, by simp [word]⟩
    · rcases hz with h | h
      · simp only [varCountAll] at h; exact .inl (by omega)
      · exact .inr h
    · by_cases hx0 : varCountAll x = 0
      · exact .inl hx0
      · right
        refine ⟨?_, ?_⟩
        · rcases hxy with h | h
          · simp only [varCountAll] at h; exact absurd h (by omega)
          · exact h
        · rcases hz with h | h
          · simp only [varCountAll] at h; exact absurd h (by omega)
          · exact h
  | C _ _ _ h => rw [hC] at h; cases h
  | W _ _ h => rw [hW] at h; cases h
  | T _ _ h => rw [hT] at h; cases h
  | I x _ => exact .inl ⟨hs.2.1, by simp [word]⟩
  | J x y z w _ hx hy hw =>
    obtain ⟨⟨⟨⟨_, sx, _⟩, sy, _⟩, sz, _⟩, sw, hl⟩ := hs
    left
    have h0 : varCountAll (cJ ⋄ x ⋄ y ⋄ z) = 0 := by
      rcases hl with h | h
      · exact h
      · have := noComb_pos h; omega
    simp only [varCountAll] at h0
    exact ⟨⟨⟨sx, sy, .inl hx⟩, ⟨⟨sx, sw, .inl hx⟩, sz, .inl (by simp only [varCountAll]; omega)⟩,
      .inl (by simp only [varCountAll]; omega)⟩,
      by simp [word, word_nil hx, word_nil hy, word_nil hw, word_nil (t := z) (by omega)]⟩
  | @appL f f' a s ih =>
    obtain ⟨sf, sa, hfa⟩ := hs
    rcases ih sf with ⟨sf', hw'⟩ | ⟨p, q, r, post, hr, hi, h1, h2⟩
    · left
      refine ⟨⟨sf', sa, hfa.imp (fun h0 => ?_) id⟩, by simp only [word, hw']⟩
      rw [← word_length, hw', word_length]; exact h0
    · right
      exact ⟨p, q, r, post ++ word a, hr, hi, by simp [word, h1], by simp [word, h2]⟩
  | @appR f a a' s ih =>
    obtain ⟨sf, sa, hfa⟩ := hs
    rcases hfa with hf0 | hnc
    · rcases ih sa with ⟨sa', hw'⟩ | ⟨p, q, r, post, hr, hi, h1, h2⟩
      · exact .inl ⟨⟨sf, sa', .inl hf0⟩, by simp only [word, hw']⟩
      · right
        exact ⟨p, q, r, post, hr, hi, by simp [word, word_nil hf0, h1],
          by simp [word, word_nil hf0, h2]⟩
    · exact (noComb_no_step hnc s).elim

theorem dup_ne (p q r post : List Nat) (hr : r ≠ []) (hi : p ≠ [] → q ≠ [])
    (h1 : p ++ q ++ r ++ post = [0, 1]) :
    3 ≤ (p ++ r ++ q ++ r ++ post).length ∧ p ++ r ++ q ++ r ++ post ≠ [0, 1, 1] := by
  have hl := congrArg List.length h1
  simp only [List.length_append, List.length_cons, List.length_nil] at hl
  have hrl : 1 ≤ r.length := by
    cases r with
    | nil => exact absurd rfl hr
    | cons _ _ => simp
  refine ⟨by simp only [List.length_append]; omega, ?_⟩
  rcases p with _ | ⟨a, p⟩
  · rcases q with _ | ⟨b, q⟩
    · rcases r with _ | ⟨c, _ | ⟨d, r⟩⟩
      · exact absurd rfl hr
      · simp at h1 ⊢
        obtain ⟨rfl, rfl⟩ := h1
        simp
      · simp at h1 ⊢
        intro _ _ h
        have := congrArg List.length h
        simp at this
        omega
    · rcases r with _ | ⟨c, r⟩
      · exact absurd rfl hr
      · have hq : q = [] := List.eq_nil_of_length_eq_zero (by simp at hl; omega)
        have hr' : r = [] := List.eq_nil_of_length_eq_zero (by simp at hl; omega)
        have hp' : post = [] := List.eq_nil_of_length_eq_zero (by simp at hl; omega)
        subst hq hr' hp'
        simp at h1 ⊢
        obtain ⟨rfl, rfl⟩ := h1
        simp
  · have := hi (by simp)
    rcases q with _ | ⟨b, q⟩
    · exact absurd rfl this
    · simp at hl; omega

/-- While the word is `x y` no combinator stands to the right of a variable; afterwards the word
has at least three letters and is not `x y y`. -/
def InvW (t : BTerm) : Prop :=
  (word t = [0, 1] ∧ Srt t) ∨ (3 ≤ (word t).length ∧ word t ≠ [0, 1, 1])

theorem invW_step {bs : Basis} (hC : bs .C = false) (hW : bs .W = false) (hT : bs .T = false)
    {t u : BTerm} (s : RStep bs t u) (h : InvW t) : InvW u := by
  rcases h with ⟨hw, hs⟩ | ⟨h3, hne⟩
  · rcases srt_step hC hW hT s hs with ⟨hs', hw'⟩ | ⟨p, q, r, post, hr, hi, h1, h2⟩
    · exact .inl ⟨hw'.trans hw, hs'⟩
    · right
      rw [h2]
      exact dup_ne p q r post hr hi (h1.symm.trans hw)
  · rcases word_step_noCT hC hT s with h | h
    · exact .inr ⟨by rw [h]; exact h3, by rw [h]; exact hne⟩
    · refine .inr ⟨by omega, fun he => ?_⟩
      rw [he] at h
      simp at h
      omega

theorem invW_steps {bs : Basis} (hC : bs .C = false) (hW : bs .W = false) (hT : bs .T = false)
    {t n : BTerm} (h : RSteps bs t n) (hi : InvW t) : InvW n := by
  induction h with
  | refl _ => exact hi
  | step s _ ih => exact ih (invW_step hC hW hT s hi)

/-- No `W` with types inside `{S, B, I, J}`. -/
theorem not_tdefW_noCWT {bs : Basis} (hC : bs .C = false) (hW : bs .W = false)
    (hT : bs .T = false) : ¬ TDef .W bs := by
  rintro ⟨F, hF, hty, hb⟩
  have hR := rsteps2 (t0 := .atom 0 ⟶ .atom 0 ⟶ .atom 2) (t1 := .atom 0) (by decide) (by decide)
    (hty (.atom 0) (.atom 2) (.atom 0)) (hb vx vy) ⟨⟨trivial, trivial⟩, trivial⟩
  have hF0 := varCountAll_of_inBasis hF
  have hstart : InvW (F ⋄ vx ⋄ vy) :=
    .inl ⟨by simp [word, word_of_inBasis hF],
      ⟨srt_of_closed hF0, trivial, .inl hF0⟩, trivial, .inr trivial⟩
  rcases invW_steps hC hW hT hR hstart with ⟨h, _⟩ | ⟨_, h⟩
  · simp [word] at h
  · exact h (by simp [word])

/-! ## Without `S` and `W`: the Łukasiewicz chain (no `S`, no `W` with types) -/

theorem matL3_basis {bs : Basis} (hS : bs .S = false) (hW : bs .W = false) :
    ∀ Y, bs Y = true → matL3.Valid Y := by
  intro Y hY
  rw [matL3_valid]
  cases Y
  · rw [hS] at hY; cases hY
  · rfl
  · rfl
  · rw [hW] at hY; cases hY
  · rfl
  · rfl
  · rfl

theorem not_tdefS_noSW {bs : Basis} (hS : bs .S = false) (hW : bs .W = false) : ¬ TDef .S bs :=
  fun hd => by
    have := (matL3_valid .S).1 (matL3.valid_of_tdef matL3_mp (matL3_basis hS hW) hd)
    cases this

theorem not_tdefW_noSW {bs : Basis} (hS : bs .S = false) (hW : bs .W = false) : ¬ TDef .W bs :=
  fun hd => by
    have := (matL3_valid .W).1 (matL3.valid_of_tdef matL3_mp (matL3_basis hS hW) hd)
    cases this

/-! ## The table -/

/-- Condition under which `X` is shown not definable with types. -/
def tneg7 (X : Comb) (s b c w t i j : Bool) : Bool :=
  match X with
  | .S => !s && (!b || !w || (!c && !t))
  | .B => !b
  | .C => !c && (!b || !t)
  | .W => !w && (!s || (!c && !t))
  | .T => !t && (!c || !i)
  | .I => !i
  | .J => !j && (!b || (!c && !t) || (!s && !w))

theorem tneg7_sound {bs : Basis} (X : Comb)
    (h : tneg7 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true) :
    ¬ TDef X bs := by
  cases X <;>
    simp only [tneg7, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  · -- S
    rcases h with ⟨hS, (hB | hW) | ⟨hC, hT⟩⟩
    · exact not_tdefS_noSB hS hB
    · exact not_tdefS_noSW hS hW
    · exact not_tdefS_noSCT hS hC hT
  · exact not_tdefB_noB h
  · -- C
    rcases h with ⟨hC, hB | hT⟩
    · exact not_tdefC_noBC hB hC
    · exact not_tdefC_noCT hC hT
  · -- W
    rcases h with ⟨hW, hS | ⟨hC, hT⟩⟩
    · exact not_tdefW_noSW hS hW
    · exact not_tdefW_noCWT hC hW hT
  · -- T
    rcases h with ⟨hT, hC | hI⟩
    · exact not_tdefT_noCT hC hT
    · exact fun hd => neg7_sound .T (by simp [neg7, hT, hI]) (def7_of_tdef hd)
  · exact fun hd => neg7_sound .I (by simp [neg7, h]) (def7_of_tdef hd)
  · -- J
    exact fun hd => neg7_sound .J
      (by simp only [neg7, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']; exact h)
      (def7_of_tdef hd)

/-- **The typed table.**  For every basis and each of the seven combinators: the basis defines `X`
with types if and only if `tpos7 X` holds of its membership bits. -/
theorem tdef7_iff (bs : Basis) (X : Comb) :
    TDef X bs ↔ tpos7 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true := by
  constructor
  · intro h
    cases hp : tpos7 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) with
    | true => rfl
    | false =>
      have hn : tneg7 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true := by
        revert hp
        cases X <;> cases bs .S <;> cases bs .B <;> cases bs .C <;> cases bs .W <;>
          cases bs .T <;> cases bs .I <;> cases bs .J <;> decide
      exact absurd h (tneg7_sound X hn)
  · exact tpos7_sound X

/-- Counts read off `tpos7`, which is typed definability by `tdef7_iff`.  Of the 448 pairs (basis,
combinator outside it) `tpos7` holds in 86; `pos7` holds and `tpos7` fails in 84; `tpos7` never
holds where `pos7` fails; for 71 bases `tpos7` holds of no combinator outside the basis. -/
theorem ttable7_counts :
    (bases7.flatMap fun (s, b, c, w, t, i, j) =>
      combs7.filter fun X => !member7 X s b c w t i j && tpos7 X s b c w t i j).length = 86 ∧
    (bases7.flatMap fun (s, b, c, w, t, i, j) =>
      combs7.filter fun X => pos7 X s b c w t i j && !tpos7 X s b c w t i j).length = 84 ∧
    (bases7.flatMap fun (s, b, c, w, t, i, j) =>
      combs7.filter fun X => tpos7 X s b c w t i j && !pos7 X s b c w t i j).length = 0 ∧
    (bases7.filter fun (s, b, c, w, t, i, j) =>
      combs7.all fun X => member7 X s b c w t i j || !tpos7 X s b c w t i j).length = 71 := by
  set_option maxRecDepth 100000 in
  decide

/-- With types, `J` adds nothing to the other six: for `X` other than `J` the criterion does not
depend on whether `J` is in the basis. -/
theorem tpos7_J_free (X : Comb) (hX : X ≠ .J) (s b c w t i j : Bool) :
    tpos7 X s b c w t i j = tpos7 X s b c w t i false := by
  cases X
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl hX

/-! ## The table for conversion -/

/-- The term `F` applied to distinct variables converts to the right-hand side of the rule of
`X` at those variables. -/
def BehConv (X : Comb) (bs : Basis) (F : BTerm) : Prop :=
  match X with
  | .S => BConv bs (F ⋄ vx ⋄ vy ⋄ vz) ((vx ⋄ vz) ⋄ (vy ⋄ vz))
  | .B => BConv bs (F ⋄ vx ⋄ vy ⋄ vz) (vx ⋄ (vy ⋄ vz))
  | .C => BConv bs (F ⋄ vx ⋄ vy ⋄ vz) ((vx ⋄ vz) ⋄ vy)
  | .W => BConv bs (F ⋄ vx ⋄ vy) ((vx ⋄ vy) ⋄ vy)
  | .T => BConv bs (F ⋄ vx ⋄ vy) (vy ⋄ vx)
  | .I => BConv bs (F ⋄ vx) vx
  | .J => BConv bs (F ⋄ vx ⋄ vy ⋄ vz ⋄ vw) ((vx ⋄ vy) ⋄ ((vx ⋄ vw) ⋄ vz))

/-- Typed definability by conversion, at distinct variables. -/
def TConv (X : Comb) (bs : Basis) : Prop := ∃ F, InBasis bs F ∧ TyAs X F ∧ BehConv X bs F

open BConfluence in
theorem tconv_iff_tdef (bs : Basis) (X : Comb) : TConv X bs ↔ TDef X bs := by
  constructor
  · rintro ⟨F, hF, hty, h⟩
    refine ⟨F, hF, hty, ?_⟩
    cases X
    · intro x y z
      have r := bsteps_subst (ConvUpgrade.sub4 x y z z)
        (bconv_normal h (normal_of_varOnly (by simp [VarOnly])))
      simp only [subst, subst_closed _ hF] at r
      exact r
    · intro x y z
      have r := bsteps_subst (ConvUpgrade.sub4 x y z z)
        (bconv_normal h (normal_of_varOnly (by simp [VarOnly])))
      simp only [subst, subst_closed _ hF] at r
      exact r
    · intro x y z
      have r := bsteps_subst (ConvUpgrade.sub4 x y z z)
        (bconv_normal h (normal_of_varOnly (by simp [VarOnly])))
      simp only [subst, subst_closed _ hF] at r
      exact r
    · intro x y
      have r := bsteps_subst (ConvUpgrade.sub4 x y y y)
        (bconv_normal h (normal_of_varOnly (by simp [VarOnly])))
      simp only [subst, subst_closed _ hF] at r
      exact r
    · intro x y
      have r := bsteps_subst (ConvUpgrade.sub4 x y y y)
        (bconv_normal h (normal_of_varOnly (by simp [VarOnly])))
      simp only [subst, subst_closed _ hF] at r
      exact r
    · intro x
      have r := bsteps_subst (ConvUpgrade.sub4 x x x x)
        (bconv_normal h (normal_of_varOnly (by simp [VarOnly])))
      simp only [subst, subst_closed _ hF] at r
      exact r
    · intro x y z w
      have r := bsteps_subst (ConvUpgrade.sub4 x y z w)
        (bconv_normal h (normal_of_varOnly (by simp [VarOnly])))
      simp only [subst, subst_closed _ hF] at r
      exact r
  · rintro ⟨F, hF, hty, hb⟩
    refine ⟨F, hF, hty, ?_⟩
    cases X
    · exact bconv_of_bsteps (hb vx vy vz)
    · exact bconv_of_bsteps (hb vx vy vz)
    · exact bconv_of_bsteps (hb vx vy vz)
    · exact bconv_of_bsteps (hb vx vy)
    · exact bconv_of_bsteps (hb vx vy)
    · exact bconv_of_bsteps (hb vx)
    · exact bconv_of_bsteps (hb vx vy vz vw)

/-- **The typed table, for conversion.** -/
theorem tconv7_iff (bs : Basis) (X : Comb) :
    TConv X bs ↔ tpos7 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true :=
  (tconv_iff_tdef bs X).trans (tdef7_iff bs X)

end TypedTable
