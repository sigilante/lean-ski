import Ski.KTyped

/-!
# `{B, W, I, K}` does not define `T`

Types that count uses (intersection types without idempotence, with lists for multisets):
atoms, and `M ⇒ τ` for a list `M` of types.  A judgment `Ty n U t τ` has a size `n` and a list `U`
of uses, pairs of a variable and the type at which it is used.  An application types its
argument once for each member of `M`; an argument that is not used is not typed.

* `ty_expand`: along any step of `B`, `W`, `I`, `K`, backwards, the type and the set of uses are
  kept.
* `ty_hstep`: a head step keeps them and lowers the size.
* `head_strict`: if a typed term has a use, then applied to as many arbitrary arguments as its
  type has arrows it head-reduces to a term with a used variable at the head.
* `not_defT_BWIK`: a basis inside `{B, W, I, K}` does not define `T`.
-/

set_option autoImplicit false

namespace KTable
open WeakBases HelperComplete HelperTable FullTable TypedTable

/-! ## Types and typing -/

inductive ITy
  | atom (n : Nat)
  | arr (M : List ITy) (τ : ITy)

/-- The number of arrows at the top. -/
def ITy.arity : ITy → Nat
  | .atom _ => 0
  | .arr _ τ => τ.arity + 1

/-- The atom at the end. -/
def ITy.tgt : ITy → Nat
  | .atom n => n
  | .arr _ τ => τ.tgt

abbrev Uses := List (Nat × ITy)

/-- The arrow type of a pair. -/
def parr (p : List ITy × ITy) : ITy := .arr p.1 p.2

mutual
/-- `Ty n U t τ`: `t` has type `τ` by a derivation of size `n` whose variable axioms are `U`. -/
inductive Ty : Nat → Uses → KTerm → ITy → Prop
  | var (x : Nat) (τ : ITy) : Ty 1 [(x, τ)] (.var x) τ
  | I (τ : ITy) : Ty 1 [] kI (.arr [τ] τ)
  | K (τ : ITy) : Ty 1 [] kK (.arr [τ] (.arr [] τ))
  | W (M1 M2 : List ITy) (τ : ITy) :
      Ty 1 [] kW (.arr [.arr M1 (.arr M2 τ)] (.arr (M1 ++ M2) τ))
  | B (ps : List (List ITy × ITy)) (τ : ITy) :
      Ty (ps.length + 1) [] kB
        (.arr [.arr (ps.map (·.2)) τ] (.arr (ps.map parr) (.arr (ps.flatMap (·.1)) τ)))
  | app {n m : Nat} {U Us : Uses} {t u : KTerm} {M : List ITy} {τ : ITy} :
      Ty n U t (.arr M τ) → TyL m Us u M → Ty (n + m + 1) (U ++ Us) (t ◦ u) τ
/-- `TyL m Us u M`: `u` has each type of the list `M`. -/
inductive TyL : Nat → Uses → KTerm → List ITy → Prop
  | nil (u : KTerm) : TyL 0 [] u []
  | cons {n m : Nat} {U Us : Uses} {u : KTerm} {σ : ITy} {M : List ITy} :
      Ty n U u σ → TyL m Us u M → TyL (n + m) (U ++ Us) u (σ :: M)
end

theorem ty_app_inv {n : Nat} {U : Uses} {t u : KTerm} {τ : ITy} (h : Ty n U (t ◦ u) τ) :
    ∃ n1 U1 M m Us, Ty n1 U1 t (.arr M τ) ∧ TyL m Us u M ∧ n = n1 + m + 1 ∧ U = U1 ++ Us := by
  cases h with
  | app h1 h2 => exact ⟨_, _, _, _, _, h1, h2, rfl, rfl⟩

theorem tyL_nil_inv {m : Nat} {Us : Uses} {u : KTerm} (h : TyL m Us u []) : m = 0 ∧ Us = [] := by
  cases h
  exact ⟨rfl, rfl⟩

theorem tyL_cons_inv {m : Nat} {Us : Uses} {u : KTerm} {σ : ITy} {M : List ITy}
    (h : TyL m Us u (σ :: M)) :
    ∃ n U m' Us', Ty n U u σ ∧ TyL m' Us' u M ∧ m = n + m' ∧ Us = U ++ Us' := by
  cases h with
  | cons h1 h2 => exact ⟨_, _, _, _, h1, h2, rfl, rfl⟩

theorem tyL_append {u : KTerm} {M2 : List ITy} {m2 : Nat} {U2 : Uses} (h2 : TyL m2 U2 u M2) :
    ∀ (M1 : List ITy) {m1 : Nat} {U1 : Uses}, TyL m1 U1 u M1 →
      TyL (m1 + m2) (U1 ++ U2) u (M1 ++ M2)
  | [], _, _, h1 => by
    obtain ⟨rfl, rfl⟩ := tyL_nil_inv h1
    simpa using h2
  | σ :: M, _, _, h1 => by
    obtain ⟨n, U, m', Us', hσ, hM, rfl, rfl⟩ := tyL_cons_inv h1
    have := TyL.cons hσ (tyL_append h2 M hM)
    rwa [← Nat.add_assoc, ← List.append_assoc] at this

theorem tyL_split {u : KTerm} {M2 : List ITy} :
    ∀ (M1 : List ITy) {m : Nat} {Us : Uses}, TyL m Us u (M1 ++ M2) →
      ∃ m1 U1 m2 U2, TyL m1 U1 u M1 ∧ TyL m2 U2 u M2 ∧ m = m1 + m2 ∧ Us = U1 ++ U2
  | [], m, Us, h => ⟨0, [], m, Us, .nil u, h, by simp, by simp⟩
  | σ :: M, _, _, h => by
    obtain ⟨n, U, m', Us', hσ, hM, rfl, rfl⟩ := tyL_cons_inv h
    obtain ⟨m1, U1, m2, U2, h1, h2, rfl, rfl⟩ := tyL_split M hM
    exact ⟨n + m1, U ++ U1, m2, U2, .cons hσ h1, h2, by omega, by simp⟩

/-- The same set of uses. -/
def Eqv (U U' : Uses) : Prop := ∀ p, p ∈ U ↔ p ∈ U'

theorem Eqv.refl (U : Uses) : Eqv U U := fun _ => Iff.rfl

theorem Eqv.symm {U U' : Uses} (h : Eqv U U') : Eqv U' U := fun p => (h p).symm

theorem Eqv.trans {U U' U'' : Uses} (h : Eqv U U') (h' : Eqv U' U'') : Eqv U U'' :=
  fun p => (h p).trans (h' p)

theorem Eqv.append {U U' V V' : Uses} (h : Eqv U U') (h' : Eqv V V') : Eqv (U ++ V) (U' ++ V') := by
  intro p
  simp only [List.mem_append, h p, h' p]

/-! ## Expansion -/

theorem tyL_expand {a a' : KTerm}
    (hx : ∀ n' U' σ, Ty n' U' a' σ → ∃ n U, Ty n U a σ ∧ Eqv U U') :
    ∀ (M : List ITy) {m' : Nat} {Us' : Uses}, TyL m' Us' a' M → ∃ m Us, TyL m Us a M ∧ Eqv Us Us'
  | [], _, _, h => by
    obtain ⟨rfl, rfl⟩ := tyL_nil_inv h
    exact ⟨0, [], .nil a, Eqv.refl _⟩
  | σ :: M, _, _, h => by
    obtain ⟨n, U, m', Us', hσ, hM, rfl, rfl⟩ := tyL_cons_inv h
    obtain ⟨n1, U1, h1, e1⟩ := hx _ _ _ hσ
    obtain ⟨m1, Us1, h2, e2⟩ := tyL_expand hx M hM
    exact ⟨_, _, .cons h1 h2, e1.append e2⟩

/-- Typings of `b c` at each type of a list, taken apart. -/
theorem tyL_bc_inv {b c : KTerm} :
    ∀ (N : List ITy) {m : Nat} {U' : Uses}, TyL m U' (b ◦ c) N →
      ∃ (ps : List (List ITy × ITy)) (mb : Nat) (Ub : Uses) (mc : Nat) (Uc : Uses),
        N = ps.map (·.2) ∧ TyL mb Ub b (ps.map parr) ∧ TyL mc Uc c (ps.flatMap (·.1)) ∧
          Eqv (Ub ++ Uc) U'
  | [], _, _, h => by
    obtain ⟨rfl, rfl⟩ := tyL_nil_inv h
    exact ⟨[], 0, [], 0, [], rfl, .nil b, .nil c, Eqv.refl _⟩
  | ν :: N, _, _, h => by
    obtain ⟨n, U, m', Us', hν, hN, rfl, rfl⟩ := tyL_cons_inv h
    obtain ⟨nb, Ub1, M, mc1, Uc1, hb, hc, rfl, rfl⟩ := ty_app_inv hν
    obtain ⟨ps, mb, Ub, mc, Uc, rfl, hbs, hcs, he⟩ := tyL_bc_inv N hN
    refine ⟨(M, ν) :: ps, nb + mb, Ub1 ++ Ub, mc1 + mc, Uc1 ++ Uc, rfl, .cons hb hbs,
      tyL_append hcs M hc, ?_⟩
    intro p
    have := he p
    simp only [List.mem_append] at this ⊢
    rw [← this]
    simp only [or_assoc, or_left_comm]

/-- Typings of `b c` at each type of a list, put together. -/
theorem tyL_bc {b c : KTerm} :
    ∀ (ps : List (List ITy × ITy)) {mb : Nat} {Ub : Uses} {mc : Nat} {Uc : Uses},
      TyL mb Ub b (ps.map parr) → TyL mc Uc c (ps.flatMap (·.1)) →
      ∃ U', TyL (mb + mc + ps.length) U' (b ◦ c) (ps.map (·.2)) ∧ Eqv U' (Ub ++ Uc)
  | [], _, _, _, _, hb, hc => by
    obtain ⟨rfl, rfl⟩ := tyL_nil_inv hb
    obtain ⟨rfl, rfl⟩ := tyL_nil_inv hc
    exact ⟨[], .nil _, Eqv.refl _⟩
  | p :: ps, _, _, _, _, hb, hc => by
    obtain ⟨nb, Ub1, mb', Ub', hb1, hbs, rfl, rfl⟩ := tyL_cons_inv hb
    obtain ⟨mc1, Uc1, mc', Uc', hc1, hcs, rfl, rfl⟩ := tyL_split p.1 hc
    obtain ⟨U', h', he⟩ := tyL_bc ps hbs hcs
    refine ⟨(Ub1 ++ Uc1) ++ U', ?_, ?_⟩
    · have := TyL.cons (Ty.app hb1 hc1) h'
      have e : nb + mc1 + 1 + (mb' + mc' + ps.length) = nb + mb' + (mc1 + mc') + (p :: ps).length := by
        simp only [List.length_cons]; omega
      rw [e] at this
      exact this
    · intro q
      have := he q
      simp only [List.mem_append] at this ⊢
      rw [this]
      simp only [or_assoc, or_left_comm]

/-- Backwards along a step of `B`, `W`, `I` or `K`, the type and the set of uses are kept. -/
theorem ty_expand {bs : Basis8} (hS : bs .S = false) (hC : bs .C = false) (hT : bs .T = false)
    (hJ : bs .J = false) {t t' : KTerm} (h : KStep bs t t') :
    ∀ (n' : Nat) (U' : Uses) (τ : ITy), Ty n' U' t' τ → ∃ n U, Ty n U t τ ∧ Eqv U U' := by
  induction h with
  | rule X x y z w hX =>
    intro n' U' τ ht
    cases X
    · rw [hS] at hX; cases hX
    · have ht' : Ty n' U' (x ◦ (y ◦ z)) τ := ht
      obtain ⟨n1, U1, N, m, Us, hx, hyz, rfl, rfl⟩ := ty_app_inv ht'
      obtain ⟨ps, mb, Ub, mc, Uc, rfl, hb, hc, he⟩ := tyL_bc_inv N hyz
      refine ⟨_, _, (Ty.app (Ty.app (Ty.app (Ty.B ps τ) (TyL.cons hx (.nil x))) hb) hc :
        Ty _ _ (kB ◦ x ◦ y ◦ z) τ), ?_⟩
      intro p
      have := he p
      simp only [List.mem_append, List.nil_append, List.append_nil] at this ⊢
      rw [← this]
      simp only [or_assoc]
    · rw [hC] at hX; cases hX
    · have ht' : Ty n' U' (x ◦ y ◦ y) τ := ht
      obtain ⟨n1, U1, M2, m2, Us2, hxy, hy2, rfl, rfl⟩ := ty_app_inv ht'
      obtain ⟨n0, U0, M1, m1, Us1, hx, hy1, rfl, rfl⟩ := ty_app_inv hxy
      refine ⟨_, _, (Ty.app (Ty.app (Ty.W M1 M2 τ) (TyL.cons hx (.nil x))) (tyL_append hy2 M1 hy1) :
        Ty _ _ (kW ◦ x ◦ y) τ), ?_⟩
      intro p
      simp only [List.mem_append, List.nil_append, List.append_nil, or_assoc]
    · rw [hT] at hX; cases hX
    · have ht' : Ty n' U' x τ := ht
      refine ⟨_, _, (Ty.app (Ty.I τ) (TyL.cons ht' (.nil x)) : Ty _ _ (kI ◦ x) τ), ?_⟩
      intro p
      simp only [List.nil_append, List.append_nil]
    · rw [hJ] at hX; cases hX
    · have ht' : Ty n' U' x τ := ht
      refine ⟨_, _, (Ty.app (Ty.app (Ty.K τ) (TyL.cons ht' (.nil x))) (.nil y) :
        Ty _ _ (kK ◦ x ◦ y) τ), ?_⟩
      intro p
      simp only [List.nil_append, List.append_nil]
  | appL a _ ih =>
    intro n' U' τ ht
    obtain ⟨n1, U1, M, m, Us, hf, ha, rfl, rfl⟩ := ty_app_inv ht
    obtain ⟨n0, U0, hf', e⟩ := ih _ _ _ hf
    exact ⟨_, _, .app hf' ha, e.append (Eqv.refl _)⟩
  | appR f _ ih =>
    intro n' U' τ ht
    obtain ⟨n1, U1, M, m, Us, hf, ha, rfl, rfl⟩ := ty_app_inv ht
    obtain ⟨m0, Us0, ha', e⟩ := tyL_expand ih M ha
    exact ⟨_, _, .app hf ha', (Eqv.refl _).append e⟩

theorem ty_expands {bs : Basis8} (hS : bs .S = false) (hC : bs .C = false) (hT : bs .T = false)
    (hJ : bs .J = false) {t t' : KTerm} (h : KSteps bs t t') :
    ∀ (n' : Nat) (U' : Uses) (τ : ITy), Ty n' U' t' τ → ∃ n U, Ty n U t τ ∧ Eqv U U' := by
  induction h with
  | refl _ => exact fun n' U' τ ht => ⟨n', U', ht, Eqv.refl _⟩
  | step s _ ih =>
    intro n' U' τ ht
    obtain ⟨n1, U1, h1, e1⟩ := ih n' U' τ ht
    obtain ⟨n0, U0, h0, e0⟩ := ty_expand hS hC hT hJ s n1 U1 τ h1
    exact ⟨n0, U0, h0, e0.trans e1⟩

/-! ## Inversion for the leaves -/

theorem ty_var_inv {n : Nat} {U : Uses} {x : Nat} {τ : ITy} (h : Ty n U (.var x) τ) :
    n = 1 ∧ U = [(x, τ)] := by
  cases h
  exact ⟨rfl, rfl⟩

theorem ty_I_inv {n : Nat} {U : Uses} {τ : ITy} (h : Ty n U kI τ) :
    n = 1 ∧ U = [] ∧ ∃ σ, τ = .arr [σ] σ := by
  cases h
  exact ⟨rfl, rfl, _, rfl⟩

theorem ty_K_inv {n : Nat} {U : Uses} {τ : ITy} (h : Ty n U kK τ) :
    n = 1 ∧ U = [] ∧ ∃ σ, τ = .arr [σ] (.arr [] σ) := by
  cases h
  exact ⟨rfl, rfl, _, rfl⟩

theorem ty_W_inv {n : Nat} {U : Uses} {τ : ITy} (h : Ty n U kW τ) :
    n = 1 ∧ U = [] ∧ ∃ M1 M2 σ, τ = .arr [.arr M1 (.arr M2 σ)] (.arr (M1 ++ M2) σ) := by
  cases h
  exact ⟨rfl, rfl, _, _, _, rfl⟩

theorem ty_B_inv {n : Nat} {U : Uses} {τ : ITy} (h : Ty n U kB τ) :
    U = [] ∧ ∃ (ps : List (List ITy × ITy)) (σ : ITy), n = ps.length + 1 ∧
      τ = .arr [.arr (ps.map (·.2)) σ] (.arr (ps.map parr) (.arr (ps.flatMap (·.1)) σ)) := by
  cases h
  exact ⟨rfl, _, _, rfl, rfl⟩

theorem tyL_one {m : Nat} {Us : Uses} {u : KTerm} {σ : ITy} (h : TyL m Us u [σ]) :
    Ty m Us u σ := by
  obtain ⟨n, U, m', Us', h1, h2, rfl, rfl⟩ := tyL_cons_inv h
  obtain ⟨rfl, rfl⟩ := tyL_nil_inv h2
  simpa using h1

/-- A typing at a member of the list. -/
theorem tyL_mem {u : KTerm} {σ : ITy} :
    ∀ (M : List ITy) {m : Nat} {Us : Uses}, TyL m Us u M → σ ∈ M →
      ∃ n U, Ty n U u σ ∧ n ≤ m ∧ ∀ p, p ∈ U → p ∈ Us
  | [], _, _, _, hm => by cases hm
  | τ :: M, _, _, h, hm => by
    obtain ⟨n, U, m', Us', h1, h2, rfl, rfl⟩ := tyL_cons_inv h
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨n, U, h1, by omega, fun p hp => List.mem_append_left _ hp⟩
    · obtain ⟨n', U', h', hle, hsub⟩ := tyL_mem M h2 hm
      exact ⟨n', U', h', by omega, fun p hp => List.mem_append_right _ (hsub p hp)⟩

/-- A use in a list of typings comes from one of them. -/
theorem tyL_use {u : KTerm} {p : Nat × ITy} :
    ∀ (M : List ITy) {m : Nat} {Us : Uses}, TyL m Us u M → p ∈ Us →
      ∃ σ, σ ∈ M ∧ ∃ n U, Ty n U u σ ∧ n ≤ m ∧ p ∈ U
  | [], _, _, h, hp => by
    obtain ⟨_, rfl⟩ := tyL_nil_inv h
    cases hp
  | τ :: M, _, _, h, hp => by
    obtain ⟨n, U, m', Us', h1, h2, rfl, rfl⟩ := tyL_cons_inv h
    rcases List.mem_append.1 hp with hp | hp
    · exact ⟨τ, List.mem_cons_self .., n, U, h1, by omega, hp⟩
    · obtain ⟨σ, hσ, n', U', h', hle, hp'⟩ := tyL_use M h2 hp
      exact ⟨σ, List.mem_cons_of_mem _ hσ, n', U', h', by omega, hp'⟩

/-! ## Head reduction -/

inductive HStep : KTerm → KTerm → Prop
  | I (x : KTerm) : HStep (kI ◦ x) x
  | K (x y : KTerm) : HStep (kK ◦ x ◦ y) x
  | W (x y : KTerm) : HStep (kW ◦ x ◦ y) (x ◦ y ◦ y)
  | B (x y z : KTerm) : HStep (kB ◦ x ◦ y ◦ z) (x ◦ (y ◦ z))
  | appL {f f' : KTerm} (a : KTerm) : HStep f f' → HStep (f ◦ a) (f' ◦ a)

inductive HSteps : KTerm → KTerm → Prop
  | refl (t : KTerm) : HSteps t t
  | step {t u v : KTerm} : HStep t u → HSteps u v → HSteps t v

theorem HSteps.trans {t u v : KTerm} (h1 : HSteps t u) (h2 : HSteps u v) : HSteps t v := by
  induction h1 with
  | refl _ => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem HSteps.appL {f f' : KTerm} (a : KTerm) (h : HSteps f f') : HSteps (f ◦ a) (f' ◦ a) := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (.appL a s) ih

/-- `t` applied to the terms of a list. -/
def apps (t : KTerm) (l : List KTerm) : KTerm := l.foldl (· ◦ ·) t

theorem apps_append (t : KTerm) (l1 l2 : List KTerm) :
    apps t (l1 ++ l2) = apps (apps t l1) l2 := by
  simp [apps, List.foldl_append]

theorem HSteps.apps {t t' : KTerm} (h : HSteps t t') : ∀ l : List KTerm,
    HSteps (apps t l) (apps t' l)
  | [] => h
  | a :: l => HSteps.apps (h.appL a) l

/-- A head step keeps the type and the set of uses and lowers the size. -/
theorem ty_hstep {t t' : KTerm} (h : HStep t t') :
    ∀ (n : Nat) (U : Uses) (τ : ITy), Ty n U t τ → ∃ n' U', Ty n' U' t' τ ∧ n' < n ∧ Eqv U' U := by
  induction h with
  | I x =>
    intro n U τ ht
    obtain ⟨n1, U1, M, m, Us, h1, h2, rfl, rfl⟩ := ty_app_inv ht
    obtain ⟨rfl, rfl, σ, e⟩ := ty_I_inv h1
    cases e
    exact ⟨m, Us, tyL_one h2, by omega, by intro p; simp⟩
  | K x y =>
    intro n U τ ht
    obtain ⟨n1, U1, M, m, Us, h1, h2, rfl, rfl⟩ := ty_app_inv ht
    obtain ⟨n0, U0, M', mx, Usx, h0, hx, rfl, rfl⟩ := ty_app_inv h1
    obtain ⟨rfl, rfl, σ, e⟩ := ty_K_inv h0
    cases e
    obtain ⟨rfl, rfl⟩ := tyL_nil_inv h2
    exact ⟨mx, Usx, tyL_one hx, by omega, by intro p; simp⟩
  | W x y =>
    intro n U τ ht
    obtain ⟨n1, U1, M, m, Us, h1, h2, rfl, rfl⟩ := ty_app_inv ht
    obtain ⟨n0, U0, M', mx, Usx, h0, hx, rfl, rfl⟩ := ty_app_inv h1
    obtain ⟨rfl, rfl, M1, M2, σ, e⟩ := ty_W_inv h0
    cases e
    obtain ⟨m1, V1, m2, V2, hy1, hy2, rfl, rfl⟩ := tyL_split M1 h2
    refine ⟨_, _, Ty.app (Ty.app (tyL_one hx) hy1) hy2, by omega, ?_⟩
    intro p
    simp only [List.mem_append, List.nil_append, or_assoc]
  | B x y z =>
    intro n U τ ht
    obtain ⟨n1, U1, Mc, mc, Uc, h1, hz, rfl, rfl⟩ := ty_app_inv ht
    obtain ⟨n2, U2, Mb, mb, Ub, h2, hy, rfl, rfl⟩ := ty_app_inv h1
    obtain ⟨n3, U3, Ma, ma, Ua, h3, hx, rfl, rfl⟩ := ty_app_inv h2
    obtain ⟨rfl, ps, σ, rfl, e⟩ := ty_B_inv h3
    cases e
    obtain ⟨U', hyz, he⟩ := tyL_bc ps hy hz
    refine ⟨_, _, Ty.app (tyL_one hx) hyz, by omega, ?_⟩
    intro p
    have := he p
    simp only [List.mem_append, List.nil_append] at this ⊢
    rw [this]
    simp only [or_assoc]
  | appL a _ ih =>
    intro n U τ ht
    obtain ⟨n1, U1, M, m, Us, hf, ha, rfl, rfl⟩ := ty_app_inv ht
    obtain ⟨n', U', hf', hlt, e⟩ := ih _ _ _ hf
    exact ⟨_, _, .app hf' ha, by omega, e.append (Eqv.refl _)⟩

theorem ty_hsteps {t t' : KTerm} (h : HSteps t t') :
    ∀ (n : Nat) (U : Uses) (τ : ITy), Ty n U t τ → ∃ n' U', Ty n' U' t' τ ∧ n' ≤ n ∧ Eqv U' U := by
  induction h with
  | refl _ => exact fun n U τ ht => ⟨n, U, ht, Nat.le_refl _, Eqv.refl _⟩
  | step s _ ih =>
    intro n U τ ht
    obtain ⟨n1, U1, h1, hlt, e1⟩ := ty_hstep s n U τ ht
    obtain ⟨n2, U2, h2, hle, e2⟩ := ih n1 U1 τ h1
    exact ⟨n2, U2, h2, by omega, e2.trans e1⟩

/-! ## The head variable -/

/-- The leftmost leaf, if it is a variable. -/
def hdv : KTerm → Option Nat
  | .comb _ => none
  | .var n => some n
  | .app f _ => hdv f

theorem hdv_apps (t : KTerm) : ∀ l : List KTerm, hdv (apps t l) = hdv t
  | [] => rfl
  | a :: l => by
    have := hdv_apps (t ◦ a) l
    simpa [apps, hdv] using this

theorem hdv_hstep {t u : KTerm} (h : HStep t u) : hdv t = none := by
  induction h with
  | I _ => rfl
  | K _ _ => rfl
  | W _ _ => rfl
  | B _ _ _ => rfl
  | appL _ _ ih => exact ih

theorem no_hstep_spine (v : Nat) (cs : List KTerm) (u : KTerm) : ¬ HStep (apps (.var v) cs) u := by
  intro h
  have := hdv_hstep h
  rw [hdv_apps] at this
  cases this

theorem hstep_det {t u1 u2 : KTerm} (h1 : HStep t u1) (h2 : HStep t u2) : u1 = u2 := by
  induction h1 generalizing u2 with
  | I x =>
    cases h2 with
    | I => rfl
    | appL _ h => cases h
  | K x y =>
    cases h2 with
    | K => rfl
    | appL _ h =>
      cases h with
      | appL _ h' => cases h'
  | W x y =>
    cases h2 with
    | W => rfl
    | appL _ h =>
      cases h with
      | appL _ h' => cases h'
  | B x y z =>
    cases h2 with
    | B => rfl
    | appL _ h =>
      cases h with
      | appL _ h' =>
        cases h' with
        | appL _ h'' => cases h''
  | appL a h ih =>
    cases h2 with
    | I => cases h
    | K =>
      cases h with
      | appL _ h' => cases h'
    | W =>
      cases h with
      | appL _ h' => cases h'
    | B =>
      cases h with
      | appL _ h' =>
        cases h' with
        | appL _ h'' => cases h''
    | appL _ h' => rw [ih h']

/-- Two head reductions of one term to terms with no head step end in the same term. -/
theorem hsteps_unique {t n1 n2 : KTerm} (h1 : HSteps t n1) (h2 : HSteps t n2)
    (hn1 : ∀ u, ¬ HStep n1 u) (hn2 : ∀ u, ¬ HStep n2 u) : n1 = n2 := by
  induction h1 with
  | refl _ =>
    cases h2 with
    | refl => rfl
    | step s _ => exact absurd s (hn1 _)
  | step s _ ih =>
    cases h2 with
    | refl => exact absurd s (hn2 _)
    | step s' r' =>
      rw [hstep_det s' s] at r'
      exact ih r' hn1

/-! ## Uses, shapes, variables as arguments -/

theorem tyL_uses {u : KTerm} (hu : ∀ n U τ, Ty n U u τ → ∀ p, p ∈ U → 1 ≤ vc p.1 u) :
    ∀ (M : List ITy) {m : Nat} {Us : Uses}, TyL m Us u M → ∀ p, p ∈ Us → 1 ≤ vc p.1 u
  | [], _, _, h, p, hp => by
    obtain ⟨_, rfl⟩ := tyL_nil_inv h
    cases hp
  | σ :: M, _, _, h, p, hp => by
    obtain ⟨n, U, m', Us', h1, h2, rfl, rfl⟩ := tyL_cons_inv h
    rcases List.mem_append.1 hp with hp | hp
    · exact hu _ _ _ h1 p hp
    · exact tyL_uses hu M h2 p hp

/-- A variable that is used occurs. -/
theorem ty_uses (t : KTerm) : ∀ n U τ, Ty n U t τ → ∀ p, p ∈ U → 1 ≤ vc p.1 t := by
  induction t with
  | comb c =>
    intro n U τ h p hp
    cases h <;> cases hp
  | var x =>
    intro n U τ h p hp
    obtain ⟨_, rfl⟩ := ty_var_inv h
    rw [List.mem_singleton] at hp
    subst hp
    simp [vc]
  | app f a ihf iha =>
    intro n U τ h p hp
    obtain ⟨n1, U1, M, m, Us, hf, ha, rfl, rfl⟩ := ty_app_inv h
    rcases List.mem_append.1 hp with hp | hp
    · have := ihf _ _ _ hf p hp
      simp only [vc]; omega
    · have := tyL_uses iha M ha p hp
      simp only [vc]; omega

/-- A typed term is a variable applied to terms, or has a head step, or is one of `I`, `K`,
`K a`, `W`, `W a`, `B`, `B a`, `B a b`. -/
def Shape (t : KTerm) : Prop :=
  (∃ v cs, t = apps (.var v) cs) ∨ (∃ t', HStep t t') ∨ t = kI ∨ t = kK ∨ (∃ a, t = kK ◦ a) ∨
    t = kW ∨ (∃ a, t = kW ◦ a) ∨ t = kB ∨ (∃ a, t = kB ◦ a) ∨ ∃ a b, t = kB ◦ a ◦ b

theorem ty_shape (t : KTerm) : ∀ n U τ, Ty n U t τ → Shape t := by
  induction t with
  | comb c =>
    intro n U τ h
    cases h
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  | var x => exact fun _ _ _ _ => .inl ⟨x, [], rfl⟩
  | app f a ihf _ =>
    intro n U τ h
    obtain ⟨n1, U1, M, m, Us, hf, ha, rfl, rfl⟩ := ty_app_inv h
    rcases ihf _ _ _ hf with ⟨v, cs, rfl⟩ | ⟨t', s⟩ | rfl | rfl | ⟨b, rfl⟩ | rfl | ⟨b, rfl⟩ | rfl |
      ⟨b, rfl⟩ | ⟨b, c, rfl⟩
    · exact .inl ⟨v, cs ++ [a], by rw [apps_append]; rfl⟩
    · exact .inr (.inl ⟨_, .appL a s⟩)
    · exact .inr (.inl ⟨_, .I a⟩)
    · exact .inr (.inr (.inr (.inr (.inl ⟨a, rfl⟩))))
    · exact .inr (.inl ⟨_, .K b a⟩)
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a, rfl⟩))))))
    · exact .inr (.inl ⟨_, .W b a⟩)
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a, rfl⟩))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨b, a, rfl⟩))))))))
    · exact .inr (.inl ⟨_, .B b c a⟩)

/-- The head variable of a typed term is used, at a type with one arrow for each argument. -/
theorem ty_spine (v : Nat) : ∀ (cs : List KTerm) (h : KTerm) (k : Nat),
    (∀ n U τ, Ty n U h τ → ∃ ν, (v, ν) ∈ U ∧ ν.arity = k + τ.arity ∧ ν.tgt = τ.tgt) →
    ∀ n U τ, Ty n U (apps h cs) τ →
      ∃ ν, (v, ν) ∈ U ∧ ν.arity = k + cs.length + τ.arity ∧ ν.tgt = τ.tgt
  | [], _, _, P => by
    intro n U τ ht
    obtain ⟨ν, h1, h2, h3⟩ := P n U τ ht
    exact ⟨ν, h1, by simpa using h2, h3⟩
  | c :: cs, h, k, P => by
    intro n U τ ht
    have := ty_spine v cs (h ◦ c) (k + 1) (by
      intro n U τ ht
      obtain ⟨n1, U1, M, m, Us, hf, _, rfl, rfl⟩ := ty_app_inv ht
      obtain ⟨ν, h1, h2, h3⟩ := P _ _ _ hf
      exact ⟨ν, List.mem_append_left _ h1, by simp only [ITy.arity] at h2; omega, h3⟩) n U τ ht
    obtain ⟨ν, h1, h2, h3⟩ := this
    exact ⟨ν, h1, by simp only [List.length_cons]; omega, h3⟩

theorem ty_var_spine {v : Nat} {cs : List KTerm} {n : Nat} {U : Uses} {τ : ITy}
    (h : Ty n U (apps (.var v) cs) τ) :
    ∃ ν, (v, ν) ∈ U ∧ ν.arity = cs.length + τ.arity ∧ ν.tgt = τ.tgt := by
  have := ty_spine v cs (.var v) 0 (by
    intro n U τ ht
    obtain ⟨_, rfl⟩ := ty_var_inv ht
    exact ⟨τ, List.mem_singleton.2 rfl, by simp, rfl⟩) n U τ h
  simpa using this

/-- A variable has every list of types. -/
theorem tyL_var (y : Nat) : ∀ M : List ITy, ∃ m Us, TyL m Us (.var y) M ∧ m = M.length ∧
    (∀ p, p ∈ Us → p.1 = y ∧ p.2 ∈ M) ∧ (M ≠ [] → Us ≠ [])
  | [] => ⟨0, [], .nil _, rfl, fun _ hp => (by cases hp), fun h => absurd rfl h⟩
  | σ :: M => by
    obtain ⟨m, Us, h, rfl, hp, _⟩ := tyL_var y M
    refine ⟨_, _, .cons (.var y σ) h, by simp only [List.length_cons]; omega, ?_, by simp⟩
    intro p hp'
    rcases List.mem_append.1 hp' with hp' | hp'
    · rw [List.mem_singleton] at hp'
      subst hp'
      exact ⟨rfl, List.mem_cons_self ..⟩
    · exact ⟨(hp p hp').1, List.mem_cons_of_mem _ (hp p hp').2⟩

/-- A typed term applied to as many variables as its type has arrows is typed at an atom. -/
theorem ty_apps_vars : ∀ (ys : List Nat) (t : KTerm) (n : Nat) (U : Uses) (τ : ITy),
    Ty n U t τ → ys.length = τ.arity →
    ∃ n' U', Ty n' U' (apps t (ys.map .var)) (.atom τ.tgt) ∧
      (∀ p, p ∈ U' → p ∈ U ∨ p.1 ∈ ys) ∧ ∀ p, p ∈ U → p ∈ U'
  | [], t, n, U, τ, h, hl => by
    cases τ with
    | atom k => exact ⟨n, U, h, fun p hp => .inl hp, fun p hp => hp⟩
    | arr M τ' => simp [ITy.arity] at hl
  | y :: ys, t, n, U, τ, h, hl => by
    cases τ with
    | atom k => simp [ITy.arity] at hl
    | arr M τ' =>
      obtain ⟨m, Us, hL, _, hp, _⟩ := tyL_var y M
      obtain ⟨n', U', h', h1, h2⟩ := ty_apps_vars ys (t ◦ .var y) _ _ τ' (.app h hL)
        (by simp only [ITy.arity, List.length_cons] at hl; omega)
      refine ⟨n', U', h', ?_, fun p hp => h2 p (List.mem_append_left _ hp)⟩
      intro p hp'
      rcases h1 p hp' with h | h
      · rcases List.mem_append.1 h with h | h
        · exact .inl h
        · exact .inr (by rw [(hp p h).1]; exact List.mem_cons_self ..)
      · exact .inr (List.mem_cons_of_mem _ h)

/-- A term typed at an atom head-reduces to a variable applied to terms. -/
theorem ty_atom_hnf : ∀ (n : Nat) (U : Uses) (t : KTerm) (k : Nat), Ty n U t (.atom k) →
    ∃ v cs, HSteps t (apps (.var v) cs) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro U t k ht
    rcases ty_shape t _ _ _ ht with ⟨v, cs, rfl⟩ | ⟨t', s⟩ | rfl | rfl | ⟨a, rfl⟩ | rfl | ⟨a, rfl⟩ |
      rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    · exact ⟨v, cs, .refl _⟩
    · obtain ⟨n', U', ht', hlt, _⟩ := ty_hstep s _ _ _ ht
      obtain ⟨v, cs, hs⟩ := ih n' hlt U' t' k ht'
      exact ⟨v, cs, .step s hs⟩
    · obtain ⟨_, _, σ, e⟩ := ty_I_inv ht; cases e
    · obtain ⟨_, _, σ, e⟩ := ty_K_inv ht; cases e
    · obtain ⟨n1, U1, M, m, Us, h1, _, _, _⟩ := ty_app_inv ht
      obtain ⟨_, _, σ, e⟩ := ty_K_inv h1; cases e
    · obtain ⟨_, _, M1, M2, σ, e⟩ := ty_W_inv ht; cases e
    · obtain ⟨n1, U1, M, m, Us, h1, _, _, _⟩ := ty_app_inv ht
      obtain ⟨_, _, M1, M2, σ, e⟩ := ty_W_inv h1; cases e
    · obtain ⟨_, ps, σ, _, e⟩ := ty_B_inv ht; cases e
    · obtain ⟨n1, U1, M, m, Us, h1, _, _, _⟩ := ty_app_inv ht
      obtain ⟨_, ps, σ, _, e⟩ := ty_B_inv h1; cases e
    · obtain ⟨n1, U1, M, m, Us, h1, _, _, _⟩ := ty_app_inv ht
      obtain ⟨n2, U2, M', m', Us', h2, _, _, _⟩ := ty_app_inv h1
      obtain ⟨_, ps, σ, _, e⟩ := ty_B_inv h2; cases e

end KTable
