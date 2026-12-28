import Ski.WeakBases

/-!
# Confluence of the basis calculus

`WeakBases.BStep bs` contracts, at any position, a redex of one of the combinators `S`, `B`, `C`,
`W`, `T`, `I`, `J` that lie in the basis `bs`.  This module proves that it is confluent
(`church_rosser`), by parallel reduction `Par` and complete development `dev`, as `Ski.Weak` does
for `S`, `K`, `I`.  Consequences: convertible terms have a common reduct (`bconv_join`), and
conversion to a normal form is reduction to it (`bconv_normal`).  Terms without combinators are
normal (`normal_of_varOnly`).  Reduction is closed under substitution for variables
(`bsteps_subst`).
-/

namespace BConfluence
open WeakBases

/-- Contract any set of redexes at once, including redexes inside the arguments of a
contracted one. -/
inductive Par (bs : Basis) : BTerm → BTerm → Prop
  | comb (c : Comb) : Par bs (.comb c) (.comb c)
  | var (n : Nat) : Par bs (.var n) (.var n)
  | app {f f' x x' : BTerm} : Par bs f f' → Par bs x x' → Par bs (f ⋄ x) (f' ⋄ x')
  | I1 {x x' : BTerm} (h : bs .I = true) : Par bs x x' → Par bs (cI ⋄ x) x'
  | T2 {x x' y y' : BTerm} (h : bs .T = true) : Par bs x x' → Par bs y y' →
      Par bs (cT ⋄ x ⋄ y) (y' ⋄ x')
  | W2 {x x' y y' : BTerm} (h : bs .W = true) : Par bs x x' → Par bs y y' →
      Par bs (cW ⋄ x ⋄ y) ((x' ⋄ y') ⋄ y')
  | S3 {x x' y y' z z' : BTerm} (h : bs .S = true) : Par bs x x' → Par bs y y' → Par bs z z' →
      Par bs (cS ⋄ x ⋄ y ⋄ z) ((x' ⋄ z') ⋄ (y' ⋄ z'))
  | B3 {x x' y y' z z' : BTerm} (h : bs .B = true) : Par bs x x' → Par bs y y' → Par bs z z' →
      Par bs (cB ⋄ x ⋄ y ⋄ z) (x' ⋄ (y' ⋄ z'))
  | C3 {x x' y y' z z' : BTerm} (h : bs .C = true) : Par bs x x' → Par bs y y' → Par bs z z' →
      Par bs (cC ⋄ x ⋄ y ⋄ z) ((x' ⋄ z') ⋄ y')
  | J4 {x x' y y' z z' w w' : BTerm} (h : bs .J = true) : Par bs x x' → Par bs y y' →
      Par bs z z' → Par bs w w' →
      Par bs (cJ ⋄ x ⋄ y ⋄ z ⋄ w) ((x' ⋄ y') ⋄ ((x' ⋄ w') ⋄ z'))

theorem Par.refl (bs : Basis) : ∀ t : BTerm, Par bs t t
  | .comb c => .comb c
  | .var n => .var n
  | .app f x => .app (Par.refl bs f) (Par.refl bs x)

theorem par_of_bstep {bs : Basis} {t u : BTerm} (h : BStep bs t u) : Par bs t u := by
  induction h with
  | S x y z h => exact .S3 h (.refl bs x) (.refl bs y) (.refl bs z)
  | B x y z h => exact .B3 h (.refl bs x) (.refl bs y) (.refl bs z)
  | C x y z h => exact .C3 h (.refl bs x) (.refl bs y) (.refl bs z)
  | W x y h => exact .W2 h (.refl bs x) (.refl bs y)
  | T x y h => exact .T2 h (.refl bs x) (.refl bs y)
  | I x h => exact .I1 h (.refl bs x)
  | J x y z w h => exact .J4 h (.refl bs x) (.refl bs y) (.refl bs z) (.refl bs w)
  | appL a _ ih => exact .app ih (.refl bs a)
  | appR f _ ih => exact .app (.refl bs f) ih

theorem bsteps_app {bs : Basis} {f f' x x' : BTerm} (hf : BSteps bs f f') (hx : BSteps bs x x') :
    BSteps bs (f ⋄ x) (f' ⋄ x') :=
  (BSteps.appL x hf).trans (BSteps.appR f' hx)

theorem bsteps_of_par {bs : Basis} {t u : BTerm} (h : Par bs t u) : BSteps bs t u := by
  induction h with
  | comb c => exact .refl _
  | var n => exact .refl _
  | app _ _ ihf ihx => exact bsteps_app ihf ihx
  | I1 h _ ih => exact .step (.I _ h) ih
  | T2 h _ _ ihx ihy => exact .step (.T _ _ h) (bsteps_app ihy ihx)
  | W2 h _ _ ihx ihy => exact .step (.W _ _ h) (bsteps_app (bsteps_app ihx ihy) ihy)
  | S3 h _ _ _ ihx ihy ihz =>
    exact .step (.S _ _ _ h) (bsteps_app (bsteps_app ihx ihz) (bsteps_app ihy ihz))
  | B3 h _ _ _ ihx ihy ihz => exact .step (.B _ _ _ h) (bsteps_app ihx (bsteps_app ihy ihz))
  | C3 h _ _ _ ihx ihy ihz => exact .step (.C _ _ _ h) (bsteps_app (bsteps_app ihx ihz) ihy)
  | J4 h _ _ _ _ ihx ihy ihz ihw =>
    exact .step (.J _ _ _ _ h)
      (bsteps_app (bsteps_app ihx ihy) (bsteps_app (bsteps_app ihx ihw) ihz))

/-- Complete development: contract every redex of the term at once. -/
def dev (bs : Basis) : BTerm → BTerm
  | .app (.comb .I) x => cond (bs .I) (dev bs x) (cI ⋄ dev bs x)
  | .app (.app (.comb .T) x) y => cond (bs .T) (dev bs y ⋄ dev bs x) (cT ⋄ dev bs x ⋄ dev bs y)
  | .app (.app (.comb .W) x) y =>
    cond (bs .W) ((dev bs x ⋄ dev bs y) ⋄ dev bs y) (cW ⋄ dev bs x ⋄ dev bs y)
  | .app (.app (.app (.comb .S) x) y) z =>
    cond (bs .S) ((dev bs x ⋄ dev bs z) ⋄ (dev bs y ⋄ dev bs z)) (cS ⋄ dev bs x ⋄ dev bs y ⋄ dev bs z)
  | .app (.app (.app (.comb .B) x) y) z =>
    cond (bs .B) (dev bs x ⋄ (dev bs y ⋄ dev bs z)) (cB ⋄ dev bs x ⋄ dev bs y ⋄ dev bs z)
  | .app (.app (.app (.comb .C) x) y) z =>
    cond (bs .C) ((dev bs x ⋄ dev bs z) ⋄ dev bs y) (cC ⋄ dev bs x ⋄ dev bs y ⋄ dev bs z)
  | .app (.app (.app (.app (.comb .J) x) y) z) w =>
    cond (bs .J) ((dev bs x ⋄ dev bs y) ⋄ ((dev bs x ⋄ dev bs w) ⋄ dev bs z))
      (cJ ⋄ dev bs x ⋄ dev bs y ⋄ dev bs z ⋄ dev bs w)
  | .app f x => dev bs f ⋄ dev bs x
  | t => t

theorem dev_I (bs : Basis) (x : BTerm) :
    dev bs (cI ⋄ x) = cond (bs .I) (dev bs x) (cI ⋄ dev bs x) := rfl
theorem dev_T (bs : Basis) (x y : BTerm) :
    dev bs (cT ⋄ x ⋄ y) = cond (bs .T) (dev bs y ⋄ dev bs x) (cT ⋄ dev bs x ⋄ dev bs y) := rfl
theorem dev_W (bs : Basis) (x y : BTerm) :
    dev bs (cW ⋄ x ⋄ y) =
      cond (bs .W) ((dev bs x ⋄ dev bs y) ⋄ dev bs y) (cW ⋄ dev bs x ⋄ dev bs y) := rfl
theorem dev_S (bs : Basis) (x y z : BTerm) :
    dev bs (cS ⋄ x ⋄ y ⋄ z) =
      cond (bs .S) ((dev bs x ⋄ dev bs z) ⋄ (dev bs y ⋄ dev bs z))
        (cS ⋄ dev bs x ⋄ dev bs y ⋄ dev bs z) := rfl
theorem dev_B (bs : Basis) (x y z : BTerm) :
    dev bs (cB ⋄ x ⋄ y ⋄ z) =
      cond (bs .B) (dev bs x ⋄ (dev bs y ⋄ dev bs z)) (cB ⋄ dev bs x ⋄ dev bs y ⋄ dev bs z) := rfl
theorem dev_C (bs : Basis) (x y z : BTerm) :
    dev bs (cC ⋄ x ⋄ y ⋄ z) =
      cond (bs .C) ((dev bs x ⋄ dev bs z) ⋄ dev bs y) (cC ⋄ dev bs x ⋄ dev bs y ⋄ dev bs z) := rfl
theorem dev_J (bs : Basis) (x y z w : BTerm) :
    dev bs (cJ ⋄ x ⋄ y ⋄ z ⋄ w) =
      cond (bs .J) ((dev bs x ⋄ dev bs y) ⋄ ((dev bs x ⋄ dev bs w) ⋄ dev bs z))
        (cJ ⋄ dev bs x ⋄ dev bs y ⋄ dev bs z ⋄ dev bs w) := rfl

/-- Every parallel step from `t` can be completed to `dev t`. -/
theorem par_dev {bs : Basis} {t u : BTerm} (h : Par bs t u) : Par bs u (dev bs t) := by
  induction h with
  | comb c => exact .comb c
  | var n => exact .var n
  | I1 h _ ih => rw [dev_I, h]; exact ih
  | T2 h _ _ ihx ihy => rw [dev_T, h]; exact .app ihy ihx
  | W2 h _ _ ihx ihy => rw [dev_W, h]; exact .app (.app ihx ihy) ihy
  | S3 h _ _ _ ihx ihy ihz => rw [dev_S, h]; exact .app (.app ihx ihz) (.app ihy ihz)
  | B3 h _ _ _ ihx ihy ihz => rw [dev_B, h]; exact .app ihx (.app ihy ihz)
  | C3 h _ _ _ ihx ihy ihz => rw [dev_C, h]; exact .app (.app ihx ihz) ihy
  | J4 h _ _ _ _ ihx ihy ihz ihw =>
    rw [dev_J, h]; exact .app (.app ihx ihy) (.app (.app ihx ihw) ihz)
  | @app f f' x x' hf hx ihf ihx =>
    cases f with
    | var n => exact .app ihf ihx
    | comb c =>
      cases c with
      | I =>
        cases hf
        rw [dev_I]
        cases hb : bs .I with
        | true => exact .I1 hb ihx
        | false => exact .app (.comb .I) ihx
      | _ => exact .app ihf ihx
    | app f1 a =>
      cases f1 with
      | var n => exact .app ihf ihx
      | comb c =>
        cases c with
        | T =>
          rw [dev_T]
          cases hb : bs .T with
          | false => exact .app ihf ihx
          | true =>
            cases hf with
            | app hc ha =>
              cases hc
              cases ihf with
              | app _ hda => exact .T2 hb hda ihx
        | W =>
          rw [dev_W]
          cases hb : bs .W with
          | false => exact .app ihf ihx
          | true =>
            cases hf with
            | app hc ha =>
              cases hc
              cases ihf with
              | app _ hda => exact .W2 hb hda ihx
        | _ => exact .app ihf ihx
      | app f2 b =>
        cases f2 with
        | var n => exact .app ihf ihx
        | comb c =>
          cases c with
          | S =>
            rw [dev_S]
            cases hb : bs .S with
            | false => exact .app ihf ihx
            | true =>
              cases hf with
              | app h1 ha =>
                cases h1 with
                | app hc hb' =>
                  cases hc
                  cases ihf with
                  | app h3 hda =>
                    cases h3 with
                    | app _ hdb => exact .S3 hb hdb hda ihx
          | B =>
            rw [dev_B]
            cases hb : bs .B with
            | false => exact .app ihf ihx
            | true =>
              cases hf with
              | app h1 ha =>
                cases h1 with
                | app hc hb' =>
                  cases hc
                  cases ihf with
                  | app h3 hda =>
                    cases h3 with
                    | app _ hdb => exact .B3 hb hdb hda ihx
          | C =>
            rw [dev_C]
            cases hb : bs .C with
            | false => exact .app ihf ihx
            | true =>
              cases hf with
              | app h1 ha =>
                cases h1 with
                | app hc hb' =>
                  cases hc
                  cases ihf with
                  | app h3 hda =>
                    cases h3 with
                    | app _ hdb => exact .C3 hb hdb hda ihx
          | _ => exact .app ihf ihx
        | app f3 d =>
          cases f3 with
          | var n => exact .app ihf ihx
          | app _ _ => exact .app ihf ihx
          | comb c =>
            cases c with
            | J =>
              rw [dev_J]
              cases hb : bs .J with
              | false => exact .app ihf ihx
              | true =>
                cases hf with
                | app h1 ha =>
                  cases h1 with
                  | app h2 hb' =>
                    cases h2 with
                    | app hc hd' =>
                      cases hc
                      cases ihf with
                      | app h3 hda =>
                        cases h3 with
                        | app h4 hdb =>
                          cases h4 with
                          | app _ hdd => exact .J4 hb hdd hdb hda ihx
            | _ => exact .app ihf ihx

/-- Zero or more parallel steps. -/
inductive Pars (bs : Basis) : BTerm → BTerm → Prop
  | refl (t : BTerm) : Pars bs t t
  | step {t t' u : BTerm} (h : Par bs t t') (hs : Pars bs t' u) : Pars bs t u

theorem pars_of_bsteps {bs : Basis} {t u : BTerm} (h : BSteps bs t u) : Pars bs t u := by
  induction h with
  | refl t => exact .refl t
  | step s _ ih => exact .step (par_of_bstep s) ih

theorem bsteps_of_pars {bs : Basis} {t u : BTerm} (h : Pars bs t u) : BSteps bs t u := by
  induction h with
  | refl t => exact .refl t
  | step h _ ih => exact (bsteps_of_par h).trans ih

theorem par_strip {bs : Basis} {t v : BTerm} (hv : Pars bs t v) :
    ∀ {u : BTerm}, Par bs t u → ∃ w, Pars bs u w ∧ Par bs v w := by
  induction hv with
  | refl t => exact fun hu => ⟨_, .refl _, hu⟩
  | step h _ ih =>
    intro u hu
    obtain ⟨w, hw1, hw2⟩ := ih (par_dev h)
    exact ⟨w, .step (par_dev hu) hw1, hw2⟩

theorem pars_confluent {bs : Basis} {t u : BTerm} (hu : Pars bs t u) :
    ∀ {v : BTerm}, Pars bs t v → ∃ w, Pars bs u w ∧ Pars bs v w := by
  induction hu with
  | refl t => exact fun hv => ⟨_, hv, .refl _⟩
  | step h _ ih =>
    intro v hv
    obtain ⟨w1, h1, h2⟩ := par_strip hv h
    obtain ⟨w, hw1, hw2⟩ := ih h1
    exact ⟨w, hw1, .step h2 hw2⟩

/-- **Church–Rosser.**  Reduction over any basis is confluent. -/
theorem church_rosser {bs : Basis} {t u v : BTerm} (hu : BSteps bs t u) (hv : BSteps bs t v) :
    ∃ w, BSteps bs u w ∧ BSteps bs v w := by
  obtain ⟨w, h1, h2⟩ := pars_confluent (pars_of_bsteps hu) (pars_of_bsteps hv)
  exact ⟨w, bsteps_of_pars h1, bsteps_of_pars h2⟩

/-- Convertible terms have a common reduct. -/
theorem bconv_join {bs : Basis} {t u : BTerm} (h : BConv bs t u) :
    ∃ w, BSteps bs t w ∧ BSteps bs u w := by
  induction h with
  | step s => exact ⟨_, .single s, .refl _⟩
  | refl t => exact ⟨t, .refl t, .refl t⟩
  | symm _ ih => obtain ⟨w, h1, h2⟩ := ih; exact ⟨w, h2, h1⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨w1, a1, a2⟩ := ih1
    obtain ⟨w2, b1, b2⟩ := ih2
    obtain ⟨w, c1, c2⟩ := church_rosser a2 b1
    exact ⟨w, a1.trans c1, b2.trans c2⟩

/-- A term that takes no step. -/
def Normal (bs : Basis) (t : BTerm) : Prop := ∀ u, ¬ BStep bs t u

theorem eq_of_bsteps_normal {bs : Basis} {t u : BTerm} (ht : Normal bs t) (h : BSteps bs t u) :
    u = t := by
  cases h with
  | refl _ => rfl
  | step s _ => exact absurd s (ht _)

/-- Conversion to a normal form is reduction to it. -/
theorem bconv_normal {bs : Basis} {t u : BTerm} (h : BConv bs t u) (hu : Normal bs u) :
    BSteps bs t u := by
  obtain ⟨w, h1, h2⟩ := bconv_join h
  rw [eq_of_bsteps_normal hu h2] at h1
  exact h1

/-- Normal forms are unique up to conversion. -/
theorem normal_unique {bs : Basis} {u v : BTerm} (h : BConv bs u v) (hu : Normal bs u)
    (hv : Normal bs v) : u = v :=
  (eq_of_bsteps_normal hu (bconv_normal h hv)).symm

/-- Terms without combinators. -/
def VarOnly : BTerm → Prop
  | .comb _ => False
  | .var _ => True
  | .app f a => VarOnly f ∧ VarOnly a

theorem normal_of_varOnly {bs : Basis} : ∀ {t : BTerm}, VarOnly t → Normal bs t := by
  intro t ht u h
  induction h with
  | S _ _ _ _ => exact ht.1.1.1
  | B _ _ _ _ => exact ht.1.1.1
  | C _ _ _ _ => exact ht.1.1.1
  | W _ _ _ => exact ht.1.1
  | T _ _ _ => exact ht.1.1
  | I _ _ => exact ht.1
  | J _ _ _ _ _ => exact ht.1.1.1.1
  | appL _ _ ih => exact ih ht.1
  | appR _ _ ih => exact ih ht.2

theorem varOnly_iterApp : ∀ k, VarOnly (iterApp k vx vy)
  | 0 => trivial
  | k + 1 => ⟨trivial, varOnly_iterApp k⟩

/-- Substitution of terms for variables. -/
def subst (σ : Nat → BTerm) : BTerm → BTerm
  | .comb c => .comb c
  | .var n => σ n
  | .app f a => subst σ f ⋄ subst σ a

theorem subst_closed {bs : Basis} (σ : Nat → BTerm) : ∀ {t : BTerm}, InBasis bs t → subst σ t = t
  | .comb _, _ => rfl
  | .var _, h => h.elim
  | .app _ _, ⟨hf, ha⟩ => by simp only [subst, subst_closed σ hf, subst_closed σ ha]

theorem bstep_subst {bs : Basis} (σ : Nat → BTerm) {t u : BTerm} (h : BStep bs t u) :
    BStep bs (subst σ t) (subst σ u) := by
  induction h with
  | S x y z h => exact .S _ _ _ h
  | B x y z h => exact .B _ _ _ h
  | C x y z h => exact .C _ _ _ h
  | W x y h => exact .W _ _ h
  | T x y h => exact .T _ _ h
  | I x h => exact .I _ h
  | J x y z w h => exact .J _ _ _ _ h
  | appL a _ ih => exact .appL _ ih
  | appR f _ ih => exact .appR _ ih

theorem bsteps_subst {bs : Basis} (σ : Nat → BTerm) {t u : BTerm} (h : BSteps bs t u) :
    BSteps bs (subst σ t) (subst σ u) := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (bstep_subst σ s) ih

end BConfluence
