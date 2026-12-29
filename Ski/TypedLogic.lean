import Ski.TypedWeight

/-!
# The typed table as a table of logics

`Thm bs τ`: some closed term over the basis `bs` has the type `τ`.  These are the theorems of
the implicational logic whose axioms are the principal types of the combinators of `bs`, with
substitution and detachment (`Hil`, `hil_iff`).

`thm7_iff`: the principal type of `X`, at distinct atoms, is such a theorem if and only if
`tpos7 X` holds of the membership bits.  So the typed table of `Ski.TypedWeight` is also the
table of the logics of the 128 bases.  (Bases with the same typed closure have the same logic.)

The proof has three parts.

* `normalize`: a typed term, in a context whose variables have types `a₁ ⟶ ⋯ ⟶ aₖ ⟶ a` with all
  `aᵢ` atoms, of atomic type, reduces to a typed term with no combinators (`Red`, a reducibility
  predicate; each combinator is reducible because reducibility is closed under expansion).
* For `X` other than `J` the only such term of that type is the right-hand side of the rule of
  `X` (`S_c`, `B_c`, `C_c`, `W_b`, `T_b`, `I_a`), so a term with the type defines `X`
  (`tdef_of_gen`), and `tdef7_iff` applies.
* For `J` every such term of that type has the form `x m₁ (x m₂ (⋯ (x mₖ z)))` with each `mᵢ`
  one of `y`, `w` (`JN`, `J_b`).  If a basis without `J` has a closed `F` such that `F x y z w`
  reduces to a term of this form, the basis contains `B`, one of `S`, `W`, and one of `C`, `T`:
  `noJ_linear` (count), `noJ_last` (the last letter of the word), `noJ_out` (occurrences outside
  the largest argument that contains `z`).
-/

set_option autoImplicit false

namespace TypedTable
open WeakBases HelperComplete HelperTable FullTable

/-! ## Substitution in types -/

def Ty.subst (σ : Nat → Ty) : Ty → Ty
  | .atom k => σ k
  | .arr a b => .arr (a.subst σ) (b.subst σ)

theorem pt_subst (σ : Nat → Ty) (X : Comb) (a b c : Ty) :
    (pt X a b c).subst σ = pt X (a.subst σ) (b.subst σ) (c.subst σ) := by
  cases X <;> rfl

theorem HasTy.subst' (σ : Nat → Ty) {F : BTerm} {τ : Ty} (h : HasTy F τ) :
    HasTy F (τ.subst σ) := by
  induction h with
  | comb X a b c => rw [pt_subst]; exact .comb X _ _ _
  | app _ _ ihf ihx => exact .app ihf ihx

/-- The principal type of `X` at the atoms `0`, `1`, `2`. -/
def gen (X : Comb) : Ty := pt X (.atom 0) (.atom 1) (.atom 2)

/-- A term with the principal type at distinct atoms has every instance. -/
theorem tyAs_of_gen {X : Comb} {F : BTerm} (h : HasTy F (gen X)) : TyAs X F := by
  intro a b c
  have := h.subst' (fun k => match k with | 0 => a | 1 => b | _ => c)
  rw [gen, pt_subst] at this
  exact this

/-- The theorems of the logic of `bs`: the types of closed terms over `bs`. -/
def Thm (bs : Basis) (τ : Ty) : Prop := ∃ F, InBasis bs F ∧ HasTy F τ

/-- The Hilbert system: the principal types of the combinators of `bs` as axioms, with
substitution and detachment. -/
inductive Hil (bs : Basis) : Ty → Prop
  | ax (X : Comb) (h : bs X = true) : Hil bs (gen X)
  | subst (σ : Nat → Ty) {τ : Ty} : Hil bs τ → Hil bs (τ.subst σ)
  | mp {a b : Ty} : Hil bs (a ⟶ b) → Hil bs a → Hil bs b

/-- The theorems of the Hilbert system are the types of closed terms over the basis. -/
theorem hil_iff (bs : Basis) (τ : Ty) : Hil bs τ ↔ Thm bs τ := by
  constructor
  · intro h
    induction h with
    | ax X h => exact ⟨.comb X, h, .comb X _ _ _⟩
    | subst σ _ ih =>
      obtain ⟨F, hF, hty⟩ := ih
      exact ⟨F, hF, hty.subst' σ⟩
    | mp _ _ ihf ihx =>
      obtain ⟨f, hf, tf⟩ := ihf
      obtain ⟨x, hx, tx⟩ := ihx
      exact ⟨f ⋄ x, ⟨hf, hx⟩, .app tf tx⟩
  · rintro ⟨F, hF, h⟩
    induction h with
    | comb X a b c =>
      have := Hil.subst (fun k => match k with | 0 => a | 1 => b | _ => c) (Hil.ax X hF)
      rw [gen, pt_subst] at this
      exact this
    | app _ _ ihf ihx => exact .mp (ihf hF.1) (ihx hF.2)

/-! ## Typing with variables, and normalization -/

/-- Typing of terms with variables over `bs`; the variable `n` has the type `Γ n`. -/
inductive HasTyV (bs : Basis) (Γ : Nat → Ty) : BTerm → Ty → Prop
  | comb (X : Comb) (a b c : Ty) (h : bs X = true) : HasTyV bs Γ (.comb X) (pt X a b c)
  | var (n : Nat) : HasTyV bs Γ (.var n) (Γ n)
  | app {f x : BTerm} {a b : Ty} : HasTyV bs Γ f (a ⟶ b) → HasTyV bs Γ x a → HasTyV bs Γ (f ⋄ x) b

theorem hasTyV_of_hasTy {bs : Basis} (Γ : Nat → Ty) {F : BTerm} {τ : Ty} (h : HasTy F τ) :
    InBasis bs F → HasTyV bs Γ F τ := by
  induction h with
  | comb X a b c => exact fun hF => .comb X a b c hF
  | app _ _ ihf ihx => exact fun hF => .app (ihf hF.1) (ihx hF.2)

/-- A type `a₁ ⟶ ⋯ ⟶ aₖ ⟶ a` with all `aᵢ` atoms. -/
def Flat : Ty → Prop
  | .atom _ => True
  | .arr (.atom _) b => Flat b
  | .arr (.arr _ _) _ => False

/-- Reducibility.  At an atom: the term reduces to a typed term with no combinators. -/
def Red (bs : Basis) (Γ : Nat → Ty) : Ty → BTerm → Prop
  | .atom k, t => ∃ n, BSteps bs t n ∧ NoComb n ∧ HasTyV bs Γ n (.atom k)
  | .arr a b, t => ∀ u, Red bs Γ a u → Red bs Γ b (t ⋄ u)

theorem red_exp {bs : Basis} {Γ : Nat → Ty} :
    ∀ (τ : Ty) {t t' : BTerm}, BStep bs t t' → Red bs Γ τ t' → Red bs Γ τ t
  | .atom _, _, _, s, ⟨n, h, hn, ht⟩ => ⟨n, .step s h, hn, ht⟩
  | .arr _ b, _, _, s, h => fun u hu => red_exp b (.appL u s) (h u hu)

theorem red_neut {bs : Basis} {Γ : Nat → Ty} :
    ∀ (τ : Ty), Flat τ → ∀ {t : BTerm},
      (∃ m, BSteps bs t m ∧ NoComb m ∧ HasTyV bs Γ m τ) → Red bs Γ τ t
  | .atom _, _, _, h => h
  | .arr (.atom _) b, hf, _, ⟨m, hm, hnc, hty⟩ => fun u hu => by
    obtain ⟨u', hu', hunc, huty⟩ := hu
    exact red_neut b hf ⟨m ⋄ u', (BSteps.appL u hm).trans (BSteps.appR m hu'), ⟨hnc, hunc⟩,
      .app hty huty⟩
  | .arr (.arr _ _) _, hf, _, _ => hf.elim

theorem red_comb {bs : Basis} {Γ : Nat → Ty} (X : Comb) (a b c : Ty) (h : bs X = true) :
    Red bs Γ (pt X a b c) (.comb X) := by
  cases X
  · exact fun x hx y hy z hz => red_exp c (.S x y z h) (hx z hz (y ⋄ z) (hy z hz))
  · exact fun x hx y hy z hz => red_exp c (.B x y z h) (hx (y ⋄ z) (hy z hz))
  · exact fun x hx y hy z hz => red_exp c (.C x y z h) (hx z hz y hy)
  · exact fun x hx y hy => red_exp b (.W x y h) (hx y hy y hy)
  · exact fun x hx y hy => red_exp b (.T x y h) (hy x hx)
  · exact fun x hx => red_exp a (.I x h) hx
  · exact fun x hx y hy z hz w hw =>
      red_exp b (.J x y z w h) (hx y hy (x ⋄ w ⋄ z) (hx w hw z hz))

theorem red_of_ty {bs : Basis} {Γ : Nat → Ty} (hΓ : ∀ n, Flat (Γ n)) {t : BTerm} {τ : Ty}
    (h : HasTyV bs Γ t τ) : Red bs Γ τ t := by
  induction h with
  | comb X a b c h => exact red_comb X a b c h
  | var n => exact red_neut _ (hΓ n) ⟨.var n, .refl _, trivial, .var n⟩
  | app _ _ ihf ihx => exact ihf _ ihx

/-- **Normalization.**  A typed term of atomic type, in a context of flat types, reduces to a
typed term with no combinators. -/
theorem normalize {bs : Basis} {Γ : Nat → Ty} (hΓ : ∀ n, Flat (Γ n)) {t : BTerm} {k : Nat}
    (h : HasTyV bs Γ t (.atom k)) :
    ∃ n, BSteps bs t n ∧ NoComb n ∧ HasTyV bs Γ n (.atom k) := red_of_ty hΓ h

/-! ## Typed terms with no combinators -/

/-- The type and the types left when arguments are taken off. -/
def sufs : Ty → List Ty
  | .atom k => [.atom k]
  | .arr a b => .arr a b :: sufs b

theorem self_mem_sufs : ∀ τ : Ty, τ ∈ sufs τ
  | .atom _ => by simp [sufs]
  | .arr _ _ => by simp [sufs]

theorem sufs_tail {σ τ : Ty} : ∀ {ρ : Ty}, (σ ⟶ τ) ∈ sufs ρ → τ ∈ sufs ρ
  | .atom _, h => by simp [sufs] at h
  | .arr a b, h => by
    simp only [sufs, List.mem_cons] at h ⊢
    rcases h with h | h
    · simp only [Ty.arr.injEq] at h
      rw [h.2]
      exact .inr (self_mem_sufs b)
    · exact .inr (sufs_tail h)

theorem nc_suf {bs : Basis} {Γ : Nat → Ty} {t : BTerm} {τ : Ty} (h : HasTyV bs Γ t τ) :
    NoComb t → ∃ n, τ ∈ sufs (Γ n) := by
  induction h with
  | comb => exact fun hn => hn.elim
  | var n => exact fun _ => ⟨n, self_mem_sufs _⟩
  | app _ _ ihf _ =>
    intro hn
    obtain ⟨n, hm⟩ := ihf hn.1
    exact ⟨n, sufs_tail hm⟩

theorem nc_inv {bs : Basis} {Γ : Nat → Ty} {t : BTerm} {τ : Ty} (h : HasTyV bs Γ t τ)
    (hn : NoComb t) :
    (∃ n, t = .var n ∧ τ = Γ n) ∨
    (∃ f u σ, t = f ⋄ u ∧ HasTyV bs Γ f (σ ⟶ τ) ∧ HasTyV bs Γ u σ ∧ NoComb f ∧ NoComb u ∧
      ∃ m, (σ ⟶ τ) ∈ sufs (Γ m)) := by
  cases h with
  | comb => exact hn.elim
  | var n => exact .inl ⟨n, rfl, rfl⟩
  | app hf hu => exact .inr ⟨_, _, _, rfl, hf, hu, hn.1, hn.2, nc_suf hf hn.1⟩

/-- The type of the variables that are not arguments. -/
def dflt : Ty := .atom 7

/-- The context giving the variables `0`–`3` the types `t0`–`t3`. -/
def ctx4 (t0 t1 t2 t3 : Ty) : Nat → Ty
  | 0 => t0
  | 1 => t1
  | 2 => t2
  | 3 => t3
  | _ => dflt

theorem ctx4_flat {t0 t1 t2 t3 : Ty} (h0 : Flat t0) (h1 : Flat t1) (h2 : Flat t2) (h3 : Flat t3) :
    ∀ n, Flat (ctx4 t0 t1 t2 t3 n)
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | 3 => h3
  | _ + 4 => trivial

theorem ctx4_var {t0 t1 t2 t3 τ : Ty} : ∀ {n : Nat}, τ = ctx4 t0 t1 t2 t3 n →
    (n = 0 ∧ τ = t0) ∨ (n = 1 ∧ τ = t1) ∨ (n = 2 ∧ τ = t2) ∨ (n = 3 ∧ τ = t3) ∨ τ = dflt
  | 0, h => .inl ⟨rfl, h⟩
  | 1, h => .inr (.inl ⟨rfl, h⟩)
  | 2, h => .inr (.inr (.inl ⟨rfl, h⟩))
  | 3, h => .inr (.inr (.inr (.inl ⟨rfl, h⟩)))
  | _ + 4, h => .inr (.inr (.inr (.inr h)))

theorem ctx4_suf {t0 t1 t2 t3 ρ : Ty} : ∀ {m : Nat}, ρ ∈ sufs (ctx4 t0 t1 t2 t3 m) →
    ρ ∈ sufs t0 ∨ ρ ∈ sufs t1 ∨ ρ ∈ sufs t2 ∨ ρ ∈ sufs t3 ∨ ρ = dflt
  | 0, h => .inl h
  | 1, h => .inr (.inl h)
  | 2, h => .inr (.inr (.inl h))
  | 3, h => .inr (.inr (.inr (.inl h)))
  | _ + 4, h => .inr (.inr (.inr (.inr (by simpa [ctx4, dflt, sufs] using h))))

-- A term with no combinators and a type that is the type of exactly one variable, and that no
-- application has, is that variable.
set_option hygiene false in
macro "nc_leaf" h:ident hn:ident : tactic => `(tactic|
  (rcases nc_inv $h $hn with ⟨n, rfl, e⟩ | ⟨f, u, σ, rfl, hf, hu, nf, nu, m, hm⟩
   · rcases ctx4_var e with ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | e' <;>
       first | rfl | (exfalso; simp [dflt] at e')
   · exfalso
     rcases ctx4_suf hm with h | h | h | h | h <;> simp [sufs, dflt] at h))

-- The variable case is impossible.
set_option hygiene false in
macro "nc_novar" e:ident : tactic => `(tactic|
  (exfalso
   rcases ctx4_var $e with ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | e' <;> simp [dflt] at e'))

/-! ### The context of `S` -/

abbrev ΓS : Nat → Ty :=
  ctx4 (.atom 0 ⟶ .atom 1 ⟶ .atom 2) (.atom 0 ⟶ .atom 1) (.atom 0) dflt

section
variable {bs : Basis} {t : BTerm}

theorem S_a (h : HasTyV bs ΓS t (.atom 0)) (hn : NoComb t) : t = vz := by nc_leaf h hn
theorem S_ab (h : HasTyV bs ΓS t (.atom 0 ⟶ .atom 1)) (hn : NoComb t) : t = vy := by nc_leaf h hn
theorem S_abc (h : HasTyV bs ΓS t (.atom 0 ⟶ .atom 1 ⟶ .atom 2)) (hn : NoComb t) : t = vx := by
  nc_leaf h hn

theorem S_b (h : HasTyV bs ΓS t (.atom 1)) (hn : NoComb t) : t = vy ⋄ vz := by
  rcases nc_inv h hn with ⟨n, rfl, e⟩ | ⟨f, u, σ, rfl, hf, hu, nf, nu, m, hm⟩
  · nc_novar e
  · have hσ : σ = .atom 0 := by
      rcases ctx4_suf hm with h | h | h | h | h <;> simp [sufs, dflt] at h <;> exact h
    subst hσ
    rw [S_ab hf nf, S_a hu nu]

theorem S_bc (h : HasTyV bs ΓS t (.atom 1 ⟶ .atom 2)) (hn : NoComb t) : t = vx ⋄ vz := by
  rcases nc_inv h hn with ⟨n, rfl, e⟩ | ⟨f, u, σ, rfl, hf, hu, nf, nu, m, hm⟩
  · nc_novar e
  · have hσ : σ = .atom 0 := by
      rcases ctx4_suf hm with h | h | h | h | h <;> simp [sufs, dflt] at h <;> exact h
    subst hσ
    rw [S_abc hf nf, S_a hu nu]

theorem S_c (h : HasTyV bs ΓS t (.atom 2)) (hn : NoComb t) : t = (vx ⋄ vz) ⋄ (vy ⋄ vz) := by
  rcases nc_inv h hn with ⟨n, rfl, e⟩ | ⟨f, u, σ, rfl, hf, hu, nf, nu, m, hm⟩
  · nc_novar e
  · have hσ : σ = .atom 1 := by
      rcases ctx4_suf hm with h | h | h | h | h <;> simp [sufs, dflt] at h <;> exact h
    subst hσ
    rw [S_bc hf nf, S_b hu nu]

/-! ### The context of `B` -/

abbrev ΓB : Nat → Ty := ctx4 (.atom 1 ⟶ .atom 2) (.atom 0 ⟶ .atom 1) (.atom 0) dflt

theorem B_a (h : HasTyV bs ΓB t (.atom 0)) (hn : NoComb t) : t = vz := by nc_leaf h hn
theorem B_ab (h : HasTyV bs ΓB t (.atom 0 ⟶ .atom 1)) (hn : NoComb t) : t = vy := by nc_leaf h hn
theorem B_bc (h : HasTyV bs ΓB t (.atom 1 ⟶ .atom 2)) (hn : NoComb t) : t = vx := by nc_leaf h hn

theorem B_b (h : HasTyV bs ΓB t (.atom 1)) (hn : NoComb t) : t = vy ⋄ vz := by
  rcases nc_inv h hn with ⟨n, rfl, e⟩ | ⟨f, u, σ, rfl, hf, hu, nf, nu, m, hm⟩
  · nc_novar e
  · have hσ : σ = .atom 0 := by
      rcases ctx4_suf hm with h | h | h | h | h <;> simp [sufs, dflt] at h <;> exact h
    subst hσ
    rw [B_ab hf nf, B_a hu nu]

theorem B_c (h : HasTyV bs ΓB t (.atom 2)) (hn : NoComb t) : t = vx ⋄ (vy ⋄ vz) := by
  rcases nc_inv h hn with ⟨n, rfl, e⟩ | ⟨f, u, σ, rfl, hf, hu, nf, nu, m, hm⟩
  · nc_novar e
  · have hσ : σ = .atom 1 := by
      rcases ctx4_suf hm with h | h | h | h | h <;> simp [sufs, dflt] at h <;> exact h
    subst hσ
    rw [B_bc hf nf, B_b hu nu]

/-! ### The context of `C` -/

abbrev ΓC : Nat → Ty := ctx4 (.atom 0 ⟶ .atom 1 ⟶ .atom 2) (.atom 1) (.atom 0) dflt

theorem C_a (h : HasTyV bs ΓC t (.atom 0)) (hn : NoComb t) : t = vz := by nc_leaf h hn
theorem C_b (h : HasTyV bs ΓC t (.atom 1)) (hn : NoComb t) : t = vy := by nc_leaf h hn
theorem C_abc (h : HasTyV bs ΓC t (.atom 0 ⟶ .atom 1 ⟶ .atom 2)) (hn : NoComb t) : t = vx := by
  nc_leaf h hn

theorem C_bc (h : HasTyV bs ΓC t (.atom 1 ⟶ .atom 2)) (hn : NoComb t) : t = vx ⋄ vz := by
  rcases nc_inv h hn with ⟨n, rfl, e⟩ | ⟨f, u, σ, rfl, hf, hu, nf, nu, m, hm⟩
  · nc_novar e
  · have hσ : σ = .atom 0 := by
      rcases ctx4_suf hm with h | h | h | h | h <;> simp [sufs, dflt] at h <;> exact h
    subst hσ
    rw [C_abc hf nf, C_a hu nu]

theorem C_c (h : HasTyV bs ΓC t (.atom 2)) (hn : NoComb t) : t = (vx ⋄ vz) ⋄ vy := by
  rcases nc_inv h hn with ⟨n, rfl, e⟩ | ⟨f, u, σ, rfl, hf, hu, nf, nu, m, hm⟩
  · nc_novar e
  · have hσ : σ = .atom 1 := by
      rcases ctx4_suf hm with h | h | h | h | h <;> simp [sufs, dflt] at h <;> exact h
    subst hσ
    rw [C_bc hf nf, C_b hu nu]

/-! ### The context of `W` -/

abbrev ΓW : Nat → Ty := ctx4 (.atom 0 ⟶ .atom 0 ⟶ .atom 1) (.atom 0) dflt dflt

theorem W_a (h : HasTyV bs ΓW t (.atom 0)) (hn : NoComb t) : t = vy := by nc_leaf h hn
theorem W_aab (h : HasTyV bs ΓW t (.atom 0 ⟶ .atom 0 ⟶ .atom 1)) (hn : NoComb t) : t = vx := by
  nc_leaf h hn

theorem W_ab (h : HasTyV bs ΓW t (.atom 0 ⟶ .atom 1)) (hn : NoComb t) : t = vx ⋄ vy := by
  rcases nc_inv h hn with ⟨n, rfl, e⟩ | ⟨f, u, σ, rfl, hf, hu, nf, nu, m, hm⟩
  · nc_novar e
  · have hσ : σ = .atom 0 := by
      rcases ctx4_suf hm with h | h | h | h | h <;> simp [sufs, dflt] at h <;> exact h
    subst hσ
    rw [W_aab hf nf, W_a hu nu]

theorem W_b (h : HasTyV bs ΓW t (.atom 1)) (hn : NoComb t) : t = (vx ⋄ vy) ⋄ vy := by
  rcases nc_inv h hn with ⟨n, rfl, e⟩ | ⟨f, u, σ, rfl, hf, hu, nf, nu, m, hm⟩
  · nc_novar e
  · have hσ : σ = .atom 0 := by
      rcases ctx4_suf hm with h | h | h | h | h <;> simp [sufs, dflt] at h <;> exact h
    subst hσ
    rw [W_ab hf nf, W_a hu nu]

/-! ### The contexts of `T` and `I` -/

abbrev ΓT : Nat → Ty := ctx4 (.atom 0) (.atom 0 ⟶ .atom 1) dflt dflt

theorem T_a (h : HasTyV bs ΓT t (.atom 0)) (hn : NoComb t) : t = vx := by nc_leaf h hn
theorem T_ab (h : HasTyV bs ΓT t (.atom 0 ⟶ .atom 1)) (hn : NoComb t) : t = vy := by nc_leaf h hn

theorem T_b (h : HasTyV bs ΓT t (.atom 1)) (hn : NoComb t) : t = vy ⋄ vx := by
  rcases nc_inv h hn with ⟨n, rfl, e⟩ | ⟨f, u, σ, rfl, hf, hu, nf, nu, m, hm⟩
  · nc_novar e
  · have hσ : σ = .atom 0 := by
      rcases ctx4_suf hm with h | h | h | h | h <;> simp [sufs, dflt] at h <;> exact h
    subst hσ
    rw [T_ab hf nf, T_a hu nu]

abbrev ΓI : Nat → Ty := ctx4 (.atom 0) dflt dflt dflt

theorem I_a (h : HasTyV bs ΓI t (.atom 0)) (hn : NoComb t) : t = vx := by nc_leaf h hn

end

/-! ## The six columns other than `J` -/

theorem flat_dflt : Flat dflt := trivial

/-- A closed term over `bs` with the principal type of `X`, at distinct atoms, defines `X` with
types (`X` other than `J`). -/
theorem tdef_of_gen {bs : Basis} {X : Comb} (hX : X ≠ .J) {F : BTerm} (hF : InBasis bs F)
    (h : HasTy F (gen X)) : TDef X bs := by
  refine (tconv_iff_tdef bs X).1 ⟨F, hF, tyAs_of_gen h, ?_⟩
  cases X
  · have hv := hasTyV_of_hasTy (bs := bs) ΓS h hF
    obtain ⟨n, hs, hnc, hty⟩ := normalize (Γ := ΓS) (ctx4_flat (by trivial) (by trivial) (by trivial) flat_dflt)
      (.app (.app (.app hv (.var 0)) (.var 1)) (.var 2))
    rw [S_c hty hnc] at hs
    exact bconv_of_bsteps hs
  · have hv := hasTyV_of_hasTy (bs := bs) ΓB h hF
    obtain ⟨n, hs, hnc, hty⟩ := normalize (Γ := ΓB) (ctx4_flat (by trivial) (by trivial) (by trivial) flat_dflt)
      (.app (.app (.app hv (.var 0)) (.var 1)) (.var 2))
    rw [B_c hty hnc] at hs
    exact bconv_of_bsteps hs
  · have hv := hasTyV_of_hasTy (bs := bs) ΓC h hF
    obtain ⟨n, hs, hnc, hty⟩ := normalize (Γ := ΓC) (ctx4_flat (by trivial) (by trivial) (by trivial) flat_dflt)
      (.app (.app (.app hv (.var 0)) (.var 1)) (.var 2))
    rw [C_c hty hnc] at hs
    exact bconv_of_bsteps hs
  · have hv := hasTyV_of_hasTy (bs := bs) ΓW h hF
    obtain ⟨n, hs, hnc, hty⟩ := normalize (Γ := ΓW) (ctx4_flat (by trivial) (by trivial) flat_dflt flat_dflt)
      (.app (.app hv (.var 0)) (.var 1))
    rw [W_b hty hnc] at hs
    exact bconv_of_bsteps hs
  · have hv := hasTyV_of_hasTy (bs := bs) ΓT h hF
    obtain ⟨n, hs, hnc, hty⟩ := normalize (Γ := ΓT) (ctx4_flat (by trivial) (by trivial) flat_dflt flat_dflt)
      (.app (.app hv (.var 0)) (.var 1))
    rw [T_b hty hnc] at hs
    exact bconv_of_bsteps hs
  · have hv := hasTyV_of_hasTy (bs := bs) ΓI h hF
    obtain ⟨n, hs, hnc, hty⟩ := normalize (Γ := ΓI) (ctx4_flat (by trivial) flat_dflt flat_dflt flat_dflt)
      (.app hv (.var 0))
    rw [I_a hty hnc] at hs
    exact bconv_of_bsteps hs
  · exact absurd rfl hX

theorem thm_of_tdef {bs : Basis} {X : Comb} : TDef X bs → Thm bs (gen X)
  | ⟨F, hF, hty, _⟩ => ⟨F, hF, hty _ _ _⟩

/-! ## The column of `J` -/

abbrev ΓJ : Nat → Ty :=
  ctx4 (.atom 0 ⟶ .atom 1 ⟶ .atom 1) (.atom 0) (.atom 1) (.atom 0)

/-- The terms `x m₁ (x m₂ (⋯ (x mₖ z)))`, each `mᵢ` one of `y`, `w`; `k = 0` gives `z`.  Every
combinator-free term of type `b` in the context of `J` is one of these (`J_b`). -/
inductive JN : BTerm → Prop
  | z : JN vz
  | step (m t : BTerm) (hm : m = vy ∨ m = vw) : JN t → JN (vx ⋄ m ⋄ t)

section
variable {bs : Basis}

theorem J_a {t : BTerm} (h : HasTyV bs ΓJ t (.atom 0)) (hn : NoComb t) : t = vy ∨ t = vw := by
  rcases nc_inv h hn with ⟨n, rfl, e⟩ | ⟨f, u, σ, rfl, hf, hu, nf, nu, m, hm⟩
  · rcases ctx4_var e with ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | e'
    · simp at e'
    · exact .inl rfl
    · simp at e'
    · exact .inr rfl
    · simp [dflt] at e'
  · exfalso
    rcases ctx4_suf hm with h | h | h | h | h <;> simp [sufs, dflt] at h

theorem J_abb {t : BTerm} (h : HasTyV bs ΓJ t (.atom 0 ⟶ .atom 1 ⟶ .atom 1)) (hn : NoComb t) :
    t = vx := by nc_leaf h hn

theorem J_bb {t : BTerm} (h : HasTyV bs ΓJ t (.atom 1 ⟶ .atom 1)) (hn : NoComb t) :
    ∃ m, t = vx ⋄ m ∧ (m = vy ∨ m = vw) := by
  rcases nc_inv h hn with ⟨n, rfl, e⟩ | ⟨f, u, σ, rfl, hf, hu, nf, nu, m, hm⟩
  · nc_novar e
  · have hσ : σ = .atom 0 := by
      rcases ctx4_suf hm with h | h | h | h | h <;> simp [sufs, dflt] at h <;> exact h
    subst hσ
    exact ⟨u, by rw [J_abb hf nf], J_a hu nu⟩

theorem J_b : ∀ {t : BTerm}, HasTyV bs ΓJ t (.atom 1) → NoComb t → JN t
  | .comb _, _, hn => hn.elim
  | .var n, h, hn => by
    rcases nc_inv h hn with ⟨n', hv, e⟩ | ⟨f, u, σ, hv, _⟩
    · cases hv
      rcases ctx4_var e with ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | e'
      · simp at e'
      · simp at e'
      · exact .z
      · simp at e'
      · simp [dflt] at e'
    · cases hv
  | .app f u, h, hn => by
    rcases nc_inv h hn with ⟨n', hv, _⟩ | ⟨f', u', σ, hv, hf, hu, nf, nu, m, hm⟩
    · cases hv
    · cases hv
      have hσ : σ = .atom 1 := by
        rcases ctx4_suf hm with h | h | h | h | h <;> simp [sufs, dflt] at h <;> exact h
      subst hσ
      obtain ⟨m', rfl, hm'⟩ := J_bb hf nf
      exact .step m' u hm' (J_b hu nu)

end

/-! ### No `S`, `W`, `J`: the count -/

theorem JN_count : ∀ {n : BTerm}, JN n → varCount 1 n + varCount 3 n = varCount 0 n
  | _, .z => by simp [varCount]
  | _, .step m t hm h => by
    have := JN_count h
    rcases hm with rfl | rfl <;> simp [varCount] <;> omega

theorem noJ_linear {bs : Basis} (hS : bs .S = false) (hW : bs .W = false) (hJ : bs .J = false)
    {F n : BTerm} (hF : InBasis bs F) (h : BSteps bs (F ⋄ vx ⋄ vy ⋄ vz ⋄ vw) n) (hn : JN n) :
    False := by
  have e0 := varCount_eq_steps hS hW hJ 0 h
  have e1 := varCount_eq_steps hS hW hJ 1 h
  have e3 := varCount_eq_steps hS hW hJ 3 h
  have c := JN_count hn
  simp [varCount, varCount_of_inBasis _ hF] at e0 e1 e3
  omega

/-! ### No `C`, `T`, `J`: the last letter of the word -/

/-- The last letter of the word, if any. -/
def lastv : BTerm → Option Nat
  | .comb _ => none
  | .var n => some n
  | .app f a => (lastv a).or (lastv f)

theorem last_step {bs : Basis} (hC : bs .C = false) (hT : bs .T = false) (hJ : bs .J = false)
    {t u : BTerm} (h : BStep bs t u) : lastv u = lastv t := by
  induction h with
  | S x y z _ => simp only [lastv]; cases lastv z <;> cases lastv y <;> simp
  | B x y z _ => simp only [lastv]; cases lastv z <;> cases lastv y <;> simp
  | C _ _ _ h => rw [hC] at h; cases h
  | W x y _ => simp only [lastv]; cases lastv y <;> simp
  | T _ _ h => rw [hT] at h; cases h
  | I x _ => simp only [lastv]; cases lastv x <;> simp
  | J _ _ _ _ h => rw [hJ] at h; cases h
  | appL a _ ih => simp only [lastv, ih]
  | appR f _ ih => simp only [lastv, ih]

theorem last_steps {bs : Basis} (hC : bs .C = false) (hT : bs .T = false) (hJ : bs .J = false)
    {t n : BTerm} (h : BSteps bs t n) : lastv n = lastv t := by
  induction h with
  | refl _ => rfl
  | step s _ ih => rw [ih, last_step hC hT hJ s]

theorem JN_last : ∀ {n : BTerm}, JN n → lastv n = some 2
  | _, .z => rfl
  | _, .step m t _ h => by simp [lastv, JN_last h]

theorem noJ_last {bs : Basis} (hC : bs .C = false) (hT : bs .T = false) (hJ : bs .J = false)
    {F n : BTerm} (h : BSteps bs (F ⋄ vx ⋄ vy ⋄ vz ⋄ vw) n) (hn : JN n) : False := by
  have e := last_steps hC hT hJ h
  rw [JN_last hn] at e
  simp [lastv] at e

/-! ### No `B`, `J`: occurrences outside the largest argument that contains `z` -/

/-- For a term in which the variable `2` occurs once: the number of occurrences of the variable
`v` outside the largest argument that contains the variable `2`.  (When no argument contains the
variable `2`, a variable at the head is not counted.) -/
def out (v : Nat) : BTerm → Nat
  | .comb _ => 0
  | .var _ => 0
  | .app f a => if varCount 2 a = 0 then out v f + varCount v a else varCount v f

theorem out_step {bs : Basis} (hB : bs .B = false) (hJ : bs .J = false) (v : Nat)
    {t u : BTerm} (s : BStep bs t u) (h1 : varCount 2 t = 1) (h2 : varCount 2 u = 1) :
    out v t ≤ out v u := by
  induction s with
  | S x y z _ =>
    simp only [out, varCount] at h1 h2 ⊢
    repeat' split
    all_goals omega
  | B _ _ _ h => rw [hB] at h; cases h
  | C x y z _ =>
    simp only [out, varCount] at h1 h2 ⊢
    repeat' split
    all_goals omega
  | W x y _ =>
    simp only [out, varCount] at h1 h2 ⊢
    repeat' split
    all_goals omega
  | T x y _ =>
    simp only [out, varCount] at h1 h2 ⊢
    repeat' split
    all_goals omega
  | I x _ =>
    simp only [out, varCount] at h1 h2 ⊢
    repeat' split
    all_goals omega
  | J _ _ _ _ h => rw [hJ] at h; cases h
  | @appL f f' a s ih =>
    have m2 := varCount_mono_step 2 s
    have mv := varCount_mono_step v s
    simp only [out, varCount] at h1 h2 ⊢
    by_cases ha : varCount 2 a = 0
    · have := ih (by omega) (by omega)
      simp only [ha, if_true]; omega
    · simp only [ha, if_false]; omega
  | @appR f a a' s ih =>
    have m2 := varCount_mono_step 2 s
    have mv := varCount_mono_step v s
    simp only [out, varCount] at h1 h2 ⊢
    by_cases ha : varCount 2 a = 0
    · have ha' : varCount 2 a' = 0 := by omega
      simp only [ha, ha', if_true]; omega
    · have ha' : ¬ varCount 2 a' = 0 := by omega
      simp only [ha, ha', if_false]; omega

theorem JN_z : ∀ {n : BTerm}, JN n → varCount 2 n = 1
  | _, .z => by simp [varCount]
  | _, .step m t hm h => by
    have := JN_z h
    rcases hm with rfl | rfl <;> simp [varCount] <;> omega

theorem JN_out : ∀ {n : BTerm}, JN n → out 1 n = 0 ∨ out 3 n = 0
  | _, .z => .inl rfl
  | _, .step m t hm h => by
    have hz := JN_z h
    rcases hm with rfl | rfl
    · right; simp [out, varCount, hz]
    · left; simp [out, varCount, hz]

theorem noJ_out {bs : Basis} (hB : bs .B = false) (hJ : bs .J = false)
    {F n : BTerm} (hF : InBasis bs F) (h : BSteps bs (F ⋄ vx ⋄ vy ⋄ vz ⋄ vw) n) (hn : JN n) :
    False := by
  have key : ∀ {t n : BTerm}, BSteps bs t n → varCount 2 t = 1 → varCount 2 n = 1 →
      ∀ v, out v t ≤ out v n := by
    intro t n h
    induction h with
    | refl _ => exact fun _ _ _ => Nat.le_refl _
    | step s rest ih =>
      intro h1 h2 v
      have a := varCount_mono_step 2 s
      have b := varCount_mono 2 rest
      exact Nat.le_trans (out_step hB hJ v s h1 (by omega)) (ih (by omega) h2 v)
  have hF2 := varCount_of_inBasis 2 hF
  have hF1 := varCount_of_inBasis 1 hF
  have hF3 := varCount_of_inBasis 3 hF
  have s2 : varCount 2 (F ⋄ vx ⋄ vy ⋄ vz ⋄ vw) = 1 := by simp [varCount, hF2]
  have o1 := key h s2 (JN_z hn) 1
  have o3 := key h s2 (JN_z hn) 3
  simp [out, varCount, hF1, hF3] at o1 o3
  rcases JN_out hn with e | e <;> omega

/-! ## The table of logics -/

/-- **The table of logics.**  The principal type of `X`, at distinct atoms, is the type of a
closed term over `bs` if and only if `tpos7 X` holds of the membership bits of `bs`. -/
theorem thm7_iff (bs : Basis) (X : Comb) :
    Thm bs (gen X) ↔ tpos7 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true := by
  constructor
  · rintro ⟨F, hF, h⟩
    by_cases hX : X = .J
    · subst hX
      cases hp : tpos7 .J (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) with
      | true => rfl
      | false =>
        exfalso
        have hv := hasTyV_of_hasTy (bs := bs) ΓJ h hF
        obtain ⟨n, hs, hnc, hty⟩ := normalize (Γ := ΓJ) (ctx4_flat (by trivial) (by trivial) (by trivial) (by trivial))
          (.app (.app (.app (.app hv (.var 0)) (.var 1)) (.var 2)) (.var 3))
        have hn := J_b hty hnc
        have hc : bs .J = false ∧ (bs .B = false ∨ (bs .C = false ∧ bs .T = false) ∨
            (bs .S = false ∧ bs .W = false)) := by
          revert hp
          simp only [tpos7]
          cases bs .S <;> cases bs .B <;> cases bs .C <;> cases bs .W <;> cases bs .T <;>
            cases bs .J <;> decide
        obtain ⟨hJ, hB | ⟨hC, hT⟩ | ⟨hS, hW⟩⟩ := hc
        · exact noJ_out hB hJ hF hs hn
        · exact noJ_last hC hT hJ hs hn
        · exact noJ_linear hS hW hJ hF hs hn
    · exact (tdef7_iff bs X).1 (tdef_of_gen hX hF h)
  · exact fun h => thm_of_tdef ((tdef7_iff bs X).2 h)

/-- With `J` in or out, the logic proves the same formulas among the other six. -/
theorem thm7_J_free (bs bs' : Basis) (h : ∀ Y, Y ≠ .J → bs Y = bs' Y) (X : Comb) (hX : X ≠ .J) :
    Thm bs (gen X) ↔ Thm bs' (gen X) := by
  rw [thm7_iff, thm7_iff, tpos7_J_free X hX _ _ _ _ _ _ (bs .J),
    tpos7_J_free X hX _ _ _ _ _ _ (bs' .J), h .S (by decide), h .B (by decide), h .C (by decide),
    h .W (by decide), h .T (by decide), h .I (by decide)]

/-- **The table of logics**, for the Hilbert system. -/
theorem hil7_iff (bs : Basis) (X : Comb) :
    Hil bs (gen X) ↔ tpos7 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true :=
  (hil_iff bs (gen X)).trans (thm7_iff bs X)

/-- The logic of `I` and `J` proves none of the other five formulas. -/
theorem thm_IJ (X : Comb) (hI : X ≠ .I) (hJ : X ≠ .J) : ¬ Thm basisIJ (gen X) := by
  rw [thm7_iff]
  cases X <;> first | exact absurd rfl hI | exact absurd rfl hJ | decide

end TypedTable
