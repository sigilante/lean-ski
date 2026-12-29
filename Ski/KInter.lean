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
* `not_def_BWIK`: nor `S`, `C` or `J`.
* `def8_iff_upos8`, `tdef8_iff_tpos8`, with `utable8'_counts` and `ttable8'_counts`: the tables
  for eight combinators with these pairs closed.  Untyped: one pair is left undecided by the
  criteria (`B` from `{J, K}`); nothing is proved about it here (`Ski.KJK` settles it).
  Typed: none.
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
/-- `Ty n U t τ`: `t` has type `τ` by a derivation of size `n` whose variable axioms are `U`.
The size is weighted: an axiom of `B` counts one more than the number of types of its second
argument, so that a step of `B` lowers the size. -/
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

/-- The shapes of a typed term (`ty_shape`): a variable applied to terms, a term with a head
step, or one of `I`, `K`,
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
    | arr M τ' => exact absurd hl (by simp only [ITy.arity, List.length_nil]; omega)
  | y :: ys, t, n, U, τ, h, hl => by
    cases τ with
    | atom k => exact absurd hl (by simp only [ITy.arity, List.length_cons]; omega)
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

/-! ## Sizes, fresh variables, substitution -/

theorem ty_pos {n : Nat} {U : Uses} {t : KTerm} {τ : ITy} (h : Ty n U t τ) : 1 ≤ n := by
  cases h <;> omega

theorem tyL_len {u : KTerm} : ∀ (M : List ITy) {m : Nat} {Us : Uses}, TyL m Us u M → M.length ≤ m
  | [], _, _, _ => Nat.zero_le _
  | σ :: M, _, _, h => by
    obtain ⟨n, U, m', Us', h1, h2, rfl, rfl⟩ := tyL_cons_inv h
    have := ty_pos h1
    have := tyL_len M h2
    simp only [List.length_cons]
    omega

/-- Every use in typings of a variable is a use of that variable. -/
theorem tyL_var_uses {y : Nat} (M : List ITy) {m : Nat} {Us : Uses} (h : TyL m Us (.var y) M)
    (p : Nat × ITy) (hp : p ∈ Us) : p.1 = y := by
  obtain ⟨σ, _, n, U, hσ, _, hpU⟩ := tyL_use M h hp
  obtain ⟨_, rfl⟩ := ty_var_inv hσ
  rw [List.mem_singleton] at hpU
  rw [hpU]

theorem eqv_ne {U U' : Uses} (h : Eqv U U') (hU : U ≠ []) : U' ≠ [] := by
  cases U with
  | nil => exact absurd rfl hU
  | cons p l => exact List.ne_nil_of_mem ((h p).1 (List.mem_cons_self ..))

/-- A strict upper bound for the variables of a term. -/
def bd : KTerm → Nat
  | .comb _ => 0
  | .var n => n + 1
  | .app f a => max (bd f) (bd a)

def bdL : List KTerm → Nat
  | [] => 0
  | a :: l => max (bd a) (bdL l)

theorem vc_fresh (v : Nat) : ∀ t : KTerm, bd t ≤ v → vc v t = 0
  | .comb _, _ => rfl
  | .var n, h => by
    have h' : n + 1 ≤ v := h
    simp only [vc]
    rw [if_neg (by omega)]
  | .app f a, h => by
    simp only [vc]
    rw [vc_fresh v f (Nat.le_trans (Nat.le_max_left _ _) h),
      vc_fresh v a (Nat.le_trans (Nat.le_max_right _ _) h)]

theorem vsub_fresh (σ : Nat → KTerm) : ∀ t : KTerm, (∀ i, i < bd t → σ i = .var i) → vsub σ t = t
  | .comb _, _ => rfl
  | .var n, h => h n (Nat.lt_succ_self n)
  | .app f a, h => by
    simp only [vsub]
    rw [vsub_fresh σ f (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))),
      vsub_fresh σ a (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))]

theorem map_vsub_fresh (σ : Nat → KTerm) : ∀ l : List KTerm,
    (∀ i, i < bdL l → σ i = .var i) → l.map (vsub σ) = l
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.map_cons]
    rw [vsub_fresh σ a (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))),
      map_vsub_fresh σ l (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))]

theorem vsub_apps (σ : Nat → KTerm) : ∀ (l : List KTerm) (t : KTerm),
    vsub σ (apps t l) = apps (vsub σ t) (l.map (vsub σ))
  | [], _ => rfl
  | a :: l, t => vsub_apps σ l (t ◦ a)

theorem hstep_vsub (σ : Nat → KTerm) {t u : KTerm} (h : HStep t u) :
    HStep (vsub σ t) (vsub σ u) := by
  induction h with
  | I x => exact .I _
  | K x y => exact .K _ _
  | W x y => exact .W _ _
  | B x y z => exact .B _ _ _
  | appL a _ ih => exact .appL _ ih

theorem hsteps_vsub (σ : Nat → KTerm) {t u : KTerm} (h : HSteps t u) :
    HSteps (vsub σ t) (vsub σ u) := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (hstep_vsub σ s) ih

/-! ## The head lemma -/

/-- `t` applied to `as` head-reduces to a used variable applied to as many terms as its type
has arrows. -/
def Head (U : Uses) (t : KTerm) (as : List KTerm) : Prop :=
  ∃ v ν cs, HSteps (apps t as) (apps (.var v) cs) ∧ (v, ν) ∈ U ∧ ν.arity = cs.length

/-- Given the head lemma below a size `N`: a term with a typing that has a use, of size below
`N`, has no typing without a use (of any size). -/
theorem uses_agree {N : Nat}
    (IH : ∀ n, n < N → ∀ (U : Uses) (t : KTerm) (τ : ITy), Ty n U t τ → U ≠ [] →
      ∀ as : List KTerm, as.length = τ.arity → Head U t as)
    {b : KTerm} {n1 n2 : Nat} {U1 : Uses} {τ1 τ2 : ITy} (h1 : Ty n1 U1 b τ1) (hn : n1 < N)
    (hU : U1 ≠ []) (h2 : Ty n2 [] b τ2) : False := by
  let Z : List Nat := (List.range (τ1.arity + τ2.arity)).map (· + bd b)
  have hZ : ∀ u, u ∈ Z → bd b ≤ u := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hu
    omega
  have hlen : Z.length = τ1.arity + τ2.arity := by simp [Z]
  have e : ∀ k, apps b (Z.map .var) =
      apps (apps b ((Z.take k).map .var)) ((Z.drop k).map .var) := by
    intro k
    rw [← apps_append, ← List.map_append, List.take_append_drop]
  -- the typing with a use
  obtain ⟨v, ν, cs1, hs1, hv, _⟩ := IH n1 hn U1 b τ1 h1 hU ((Z.take τ1.arity).map .var)
    (by rw [List.length_map, List.length_take, hlen]; omega)
  have hvb : 1 ≤ vc v b := ty_uses b _ _ _ h1 (v, ν) hv
  -- the typing without
  obtain ⟨n', U', h', hsub, _⟩ := ty_apps_vars (Z.take τ2.arity) b n2 [] τ2 h2
    (by rw [List.length_take, hlen]; omega)
  obtain ⟨u, cs2, hs2⟩ := ty_atom_hnf _ _ _ _ h'
  obtain ⟨n'', U'', h'', _, e''⟩ := ty_hsteps hs2 _ _ _ h'
  obtain ⟨ν2, hu, _, _⟩ := ty_var_spine h''
  have huZ : u ∈ Z := by
    rcases hsub _ ((e'' _).1 hu) with h | h
    · cases h
    · exact List.mem_of_mem_take h
  have hub : vc u b = 0 := vc_fresh u b (hZ u huZ)
  have H1 : HSteps (apps b (Z.map .var))
      (apps (.var v) (cs1 ++ (Z.drop τ1.arity).map .var)) := by
    rw [e τ1.arity, apps_append]
    exact hs1.apps _
  have H2 : HSteps (apps b (Z.map .var))
      (apps (.var u) (cs2 ++ (Z.drop τ2.arity).map .var)) := by
    rw [e τ2.arity, apps_append]
    exact hs2.apps _
  have := congrArg hdv (hsteps_unique H1 H2 (no_hstep_spine _ _) (no_hstep_spine _ _))
  rw [hdv_apps, hdv_apps] at this
  have hvu : v = u := Option.some.inj this
  rw [hvu, hub] at hvb
  omega

/-- The head lemma: a typed term with a use, applied to as many arbitrary terms as its type has
arrows, head-reduces to a term with a used variable at the head. -/
theorem head_strict : ∀ (n : Nat) (U : Uses) (t : KTerm) (τ : ITy), Ty n U t τ → U ≠ [] →
    ∀ as : List KTerm, as.length = τ.arity → Head U t as := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro U t τ ht hU as hl
    rcases ty_shape t _ _ _ ht with ⟨v, cs, rfl⟩ | ⟨t', s⟩ | rfl | rfl | ⟨a, rfl⟩ | rfl | ⟨a, rfl⟩ |
      rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    · obtain ⟨ν, h1, h2, _⟩ := ty_var_spine ht
      exact ⟨v, ν, cs ++ as, by rw [apps_append]; exact .refl _, h1,
        by rw [List.length_append]; omega⟩
    · obtain ⟨n', U', ht', hlt, e⟩ := ty_hstep s _ _ _ ht
      obtain ⟨v, ν, cs, hs, hv, hc⟩ := ih n' hlt U' t' τ ht' (eqv_ne e.symm hU) as hl
      exact ⟨v, ν, cs, .trans ((HSteps.step s (.refl _)).apps as) hs, (e _).1 hv, hc⟩
    · obtain ⟨_, rfl, _⟩ := ty_I_inv ht
      exact absurd rfl hU
    · obtain ⟨_, rfl, _⟩ := ty_K_inv ht
      exact absurd rfl hU
    · -- K a
      obtain ⟨n1, U1, M, m, Us, h1, h2, rfl, rfl⟩ := ty_app_inv ht
      obtain ⟨rfl, rfl, σ, e⟩ := ty_K_inv h1
      cases e
      have ha := tyL_one h2
      cases as with
      | nil => exact absurd hl (by simp only [ITy.arity, List.length_nil]; omega)
      | cons a0 as' =>
        obtain ⟨v, ν, cs, hs, hv, hc⟩ := ih m (by omega) Us a σ ha (by simpa using hU) as'
          (by simp only [ITy.arity, List.length_cons] at hl; omega)
        have st : HSteps (apps (kK ◦ a) (a0 :: as')) (apps a as') :=
          (HSteps.step (HStep.K a a0) (.refl _)).apps as'
        exact ⟨v, ν, cs, st.trans hs, by simpa using hv, hc⟩
    · obtain ⟨_, rfl, _⟩ := ty_W_inv ht
      exact absurd rfl hU
    · -- W a
      obtain ⟨n1, U1, M, m, Us, h1, h2, rfl, rfl⟩ := ty_app_inv ht
      obtain ⟨rfl, rfl, M1, M2, σ, e⟩ := ty_W_inv h1
      cases e
      have ha := tyL_one h2
      cases as with
      | nil => exact absurd hl (by simp only [ITy.arity, List.length_nil]; omega)
      | cons a0 as' =>
        obtain ⟨v, ν, cs, hs, hv, hc⟩ := ih m (by omega) Us a _ ha (by simpa using hU)
          (a0 :: a0 :: as') (by simp only [ITy.arity, List.length_cons] at hl ⊢; omega)
        have st : HSteps (apps (kW ◦ a) (a0 :: as')) (apps a (a0 :: a0 :: as')) :=
          (HSteps.step (HStep.W a a0) (.refl _)).apps as'
        exact ⟨v, ν, cs, st.trans hs, by simpa using hv, hc⟩
    · obtain ⟨rfl, _⟩ := ty_B_inv ht
      exact absurd rfl hU
    · -- B a
      obtain ⟨n1, U1, M, m, Us, h1, h2, rfl, rfl⟩ := ty_app_inv ht
      obtain ⟨rfl, ps, σ, rfl, e⟩ := ty_B_inv h1
      cases e
      have ha := tyL_one h2
      cases as with
      | nil => exact absurd hl (by simp only [ITy.arity, List.length_nil]; omega)
      | cons b as1 =>
        cases as1 with
        | nil => exact absurd hl (by simp only [ITy.arity, List.length_cons, List.length_nil]; omega)
        | cons c as' =>
          obtain ⟨v, ν, cs, hs, hv, hc⟩ := ih m (by omega) Us a _ ha (by simpa using hU)
            ((b ◦ c) :: as') (by simp only [ITy.arity, List.length_cons] at hl ⊢; omega)
          have st : HSteps (apps (kB ◦ a) (b :: c :: as')) (apps a ((b ◦ c) :: as')) :=
            (HSteps.step (HStep.B a b c) (.refl _)).apps as'
          exact ⟨v, ν, cs, st.trans hs, by simpa using hv, hc⟩
    · -- B a b
      obtain ⟨n1, U1, Mb, mb, Ub, h1, hb, rfl, rfl⟩ := ty_app_inv ht
      obtain ⟨n2, U2, Ma, ma, Ua, h2, ha, rfl, rfl⟩ := ty_app_inv h1
      obtain ⟨rfl, ps, σ, rfl, e⟩ := ty_B_inv h2
      cases e
      have ha' := tyL_one ha
      have hmb := tyL_len _ hb
      rw [List.length_map] at hmb
      cases as with
      | nil => exact absurd hl (by simp only [ITy.arity, List.length_nil]; omega)
      | cons c as' =>
        have hlen : as'.length = σ.arity := by
          simp only [ITy.arity, List.length_cons] at hl; omega
        have st : HSteps (apps (kB ◦ a ◦ b) (c :: as')) (apps a ((b ◦ c) :: as')) :=
          (HSteps.step (HStep.B a b c) (.refl _)).apps as'
        rcases Ua with _ | ⟨q, Ua'⟩
        · -- `a` uses nothing: some typing of `b` has a use
          have hUb : Ub ≠ [] := by simpa using hU
          obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil Ub hUb
          obtain ⟨σ', hσ', n', U', hb', hle', hp'⟩ := tyL_use _ hb hp
          have hps : ∀ qs : List (List ITy × ITy), σ' ∈ qs.map parr → qs.map (·.2) ≠ [] := by
            intro qs h
            cases qs with
            | nil => simp at h
            | cons q qs => simp
          -- run `a` on a fresh variable
          let w : Nat := max (bd a) (bdL as')
          obtain ⟨mw, Uw, hw, hmw, hpw, hne⟩ := tyL_var w (ps.map (·.2))
          rw [List.length_map] at hmw
          have haw : Ty (ma + mw + 1) ([] ++ Uw) (a ◦ .var w) σ := .app ha' hw
          obtain ⟨v, ν, cs, hs, hv, hc⟩ := ih (ma + mw + 1) (by omega) ([] ++ Uw) (a ◦ .var w) σ
            haw (by simpa using hne (hps ps hσ')) as' hlen
          obtain ⟨hvw, hν⟩ := hpw (v, ν) (by simpa using hv)
          have hvw' : v = w := hvw
          subst hvw'
          -- put `b c` for the variable
          let sg : Nat → KTerm := fun i => if i = w then b ◦ c else .var i
          have hsg : ∀ i, i < w → sg i = .var i := by
            intro i hi
            show (if i = w then b ◦ c else KTerm.var i) = .var i
            rw [if_neg (by omega)]
          have hsw : sg w = b ◦ c := by
            show (if w = w then b ◦ c else KTerm.var w) = b ◦ c
            rw [if_pos rfl]
          have hs' := hsteps_vsub sg hs
          rw [vsub_apps, vsub_apps] at hs'
          have e1 : vsub sg (a ◦ .var w) = a ◦ (b ◦ c) := by
            show vsub sg a ◦ sg w = a ◦ (b ◦ c)
            rw [hsw, vsub_fresh sg a (fun i hi =>
              hsg i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)))]
          have e2 : as'.map (vsub sg) = as' := map_vsub_fresh sg as' (fun i hi =>
            hsg i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))
          have e3 : vsub sg (.var w) = b ◦ c := hsw
          rw [e1, e2, e3] at hs'
          -- the typing of `b` that the head variable chose
          obtain ⟨pj, hpj, hpjν⟩ := List.mem_map.1 hν
          have hν' : pj.2 = ν := hpjν
          obtain ⟨nj, Uj, hbj, hlej, hsubj⟩ := tyL_mem _ hb (List.mem_map.2 ⟨pj, hpj, rfl⟩)
          rcases Uj with _ | ⟨q, Uj'⟩
          · exact (uses_agree ih hb' (by omega) (List.ne_nil_of_mem hp') hbj).elim
          · obtain ⟨v2, ν2, cs2, hs2, hv2, hc2⟩ := ih nj (by omega) (q :: Uj') b (parr pj) hbj
              (List.cons_ne_nil _ _) (c :: cs.map (vsub sg)) (by
                simp only [parr, ITy.arity, List.length_cons, List.length_map]
                rw [hν']; omega)
            have st2 : HSteps (apps a ((b ◦ c) :: as')) (apps b (c :: cs.map (vsub sg))) := hs'
            exact ⟨v2, ν2, cs2, st.trans (st2.trans hs2),
              List.mem_append_right _ (hsubj _ hv2), hc2⟩
        · obtain ⟨v, ν, cs, hs, hv, hc⟩ := ih ma (by omega) (q :: Ua') a _ ha'
            (List.cons_ne_nil _ _) ((b ◦ c) :: as')
            (by simp only [ITy.arity, List.length_cons]; omega)
          exact ⟨v, ν, cs, st.trans hs, List.mem_append_left _ (by simpa using hv), hc⟩

/-! ## The theorem -/

/-- Inside `{B, W, I, K}`, `T` is not defined. -/
theorem not_defT_BWIK {bs : Basis8} (hS : bs .S = false) (hC : bs .C = false)
    (hT : bs .T = false) (hJ : bs .J = false) : ¬ Def8 .T bs := by
  rintro ⟨F, hF, hs⟩
  have red : KSteps bs (F ◦ k0 ◦ k1) (k1 ◦ k0) := hs k0 k1 k2 k3
  have ty0 : Ty (1 + (1 + 0) + 1) ([(1, .arr [.atom 0] (.atom 1))] ++ ([(0, .atom 0)] ++ []))
      (k1 ◦ k0) (.atom 1) := .app (.var 1 _) (.cons (.var 0 _) (.nil _))
  obtain ⟨n, U, hty, e⟩ := ty_expands hS hC hT hJ red _ _ _ ty0
  obtain ⟨n1, U1, M, m, Us, h1, hy, rfl, rfl⟩ := ty_app_inv hty
  obtain ⟨n2, U2, M', m', Ux, h2, hx, rfl, rfl⟩ := ty_app_inv h1
  have hF0 : U2 = [] := by
    rcases U2 with _ | ⟨p, l⟩
    · rfl
    · have := ty_uses F _ _ _ h2 p (List.mem_cons_self ..)
      rw [vc_closed p.1 hF] at this
      omega
  subst hF0
  have h0 : (0, ITy.atom 0) ∈ [] ++ Ux := by
    have : (0, ITy.atom 0) ∈ ([] ++ Ux) ++ Us :=
      (e _).2 (List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton.2 rfl)))
    rcases List.mem_append.1 this with h | h
    · exact h
    · have h01 : (0 : Nat) = 1 := tyL_var_uses _ hy _ h
      exact absurd h01 (by decide)
  have hUx : ∀ p, p ∈ [] ++ Ux → p = (0, ITy.atom 0) := by
    intro p hp
    have hp1 : p.1 = 0 := tyL_var_uses _ hx _ (hp : p ∈ Ux)
    rcases List.mem_append.1 ((e p).1 (List.mem_append_left _ hp)) with h | h
    · rw [List.mem_singleton.1 h] at hp1
      have h10 : (1 : Nat) = 0 := hp1
      exact absurd h10 (by decide)
    · rcases List.mem_append.1 h with h | h
      · exact List.mem_singleton.1 h
      · cases h
  obtain ⟨v, ν, cs, hh, hv, hc⟩ := head_strict _ _ _ _ h1 (List.ne_nil_of_mem h0) [k1] rfl
  have hvν := hUx _ hv
  cases hvν
  cases cs with
  | cons c cs => exact absurd hc (by simp only [ITy.arity, List.length_cons]; omega)
  | nil =>
    obtain ⟨n', U', hv', _, e'⟩ := ty_hsteps hh _ _ _ hty
    have hv'' : Ty n' U' (.var 0) (.atom 1) := hv'
    obtain ⟨_, rfl⟩ := ty_var_inv hv''
    have : (1, ITy.arr [.atom 0] (.atom 1)) ∈ [(0, ITy.atom 1)] :=
      (e' _).2 ((e _).2 (List.mem_append_left _ (List.mem_singleton.2 rfl)))
    have h10 : (1 : Nat) = 0 := congrArg Prod.fst (List.mem_singleton.1 this)
    exact absurd h10 (by decide)

/-! ## The tables, with these pairs closed -/

theorem defT_of_CI {bs : Basis8} (hI : bs .I = true) : Def8 .C bs → Def8 .T bs
  | ⟨F, hF, h⟩ => ⟨F ◦ kI, ⟨hF, hI⟩, fun x y _ w =>
      (h kI x y w).trans (.single (.appL x (.rule .I y y y y hI)))⟩

theorem defT_of_SBIK {bs : Basis8} (hB : bs .B = true) (hI : bs .I = true) (hK : bs .K = true) :
    Def8 .S bs → Def8 .T bs
  | ⟨F, hF, h⟩ => ⟨kB ◦ (F ◦ kI) ◦ kK, ⟨⟨hB, hF, hI⟩, hK⟩, fun x y _ w =>
      .step (.appL y (.rule .B (F ◦ kI) kK x x hB))
        ((h kI (kK ◦ x) y w).trans
          (.step (.appL _ (.rule .I y y y y hI)) (.single (.appR y (.rule .K x y y y hK)))))⟩

theorem defT_of_JI {bs : Basis8} (hI : bs .I = true) : Def8 .J bs → Def8 .T bs
  | ⟨F, hF, h⟩ => ⟨F ◦ kI ◦ kI, ⟨⟨hF, hI⟩, hI⟩, fun x y _ _ =>
      (h kI kI x y).trans
        (.step (.appL _ (.rule .I kI kI kI kI hI))
          (.step (.rule .I (kI ◦ y ◦ x) kI kI kI hI) (.single (.appL x (.rule .I y y y y hI)))))⟩

/-- Inside `{B, W, I, K}`, none of `S`, `C`, `T`, `J` is defined. -/
theorem not_def_BWIK {bs : Basis8} (hS : bs .S = false) (hC : bs .C = false)
    (hT : bs .T = false) (hJ : bs .J = false) (X : Comb8)
    (hX : X = .S ∨ X = .C ∨ X = .T ∨ X = .J) : ¬ Def8 X bs := by
  intro hd
  have hs : ∀ c, bs c = true → mk8 false true false true false true false true c = true := by
    intro c h
    cases c
    · rw [hS] at h; cases h
    · rfl
    · rw [hC] at h; cases h
    · rfl
    · rw [hT] at h; cases h
    · rfl
    · rw [hJ] at h; cases h
    · rfl
  have hd' := Def8.mono hs hd
  have nT : ¬ Def8 .T (mk8 false true false true false true false true) :=
    not_defT_BWIK rfl rfl rfl rfl
  rcases hX with rfl | rfl | rfl | rfl
  · exact nT (defT_of_SBIK rfl rfl rfl hd')
  · exact nT (defT_of_CI rfl hd')
  · exact nT hd'
  · exact nT (defT_of_JI rfl hd')

/-- The negative criterion of the untyped table, with the pairs inside `{B, W, I, K}`. -/
def uneg8' (X : Comb8) (s b c w t i j k : Bool) : Bool :=
  uneg8 X s b c w t i j k ||
    match X with
    | .S | .C | .T | .J => !s && !c && !t && !j
    | _ => false

theorem uneg8'_sound {bs : Basis8} (X : Comb8)
    (h : uneg8' X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) = true) :
    ¬ Def8 X bs := by
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact uneg8_sound X h
  · cases hS : bs .S <;> cases hC : bs .C <;> cases hT : bs .T <;> cases hJ : bs .J <;>
      rw [hS, hC, hT, hJ] at h <;> cases X <;>
      first
        | exact absurd h (by decide)
        | exact not_def_BWIK hS hC hT hJ _ (by decide)

/-- The one pair that neither criterion decides: `B` from `{J, K}`. -/
def uopen8' (X : Comb8) (s b c w t i j k : Bool) : Bool :=
  match X with
  | .B => !s && !b && !c && !w && !t && !i && j && k
  | _ => false

/-- Every pair is positive, negative or the open one, and only one of the three. -/
theorem uopen8'_iff :
    bases8.all (fun (s, b, c, w, t, i, j, k) => combs8.all fun X =>
      (upos8 X s b c w t i j k || uneg8' X s b c w t i j k) == !uopen8' X s b c w t i j k &&
        !(upos8 X s b c w t i j k && uneg8' X s b c w t i j k)) = true := by
  set_option maxRecDepth 1000000 in
  decide

/-- Counts over the 1024 pairs of a basis and a combinator outside it: 500 positive, 523 negative,
1 open. -/
theorem utable8'_counts :
    (bases8.flatMap fun (s, b, c, w, t, i, j, k) =>
      combs8.filter fun X => !mk8 s b c w t i j k X && upos8 X s b c w t i j k).length = 500 ∧
    (bases8.flatMap fun (s, b, c, w, t, i, j, k) =>
      combs8.filter fun X => !mk8 s b c w t i j k X && uneg8' X s b c w t i j k).length = 523 ∧
    (bases8.flatMap fun (s, b, c, w, t, i, j, k) =>
      combs8.filter fun X => uopen8' X s b c w t i j k).length = 1 := by
  set_option maxRecDepth 1000000 in
  decide

/-- The negative criterion of the typed table, with the pairs inside `{B, W, I, K}`. -/
def tneg8' (X : Comb8) (s b c w t i j k : Bool) : Bool :=
  match X with
  | .J => uneg8' .J s b c w t i j k
  | X => lneg8 X s b c w t i j k

theorem tneg8'_sound {bs : Basis8} (X : Comb8)
    (h : tneg8' X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) = true) :
    ¬ TDef8 X bs := by
  intro hd
  cases X
  · exact lneg8_sound .S h (thm8_of_tdef8 hd)
  · exact lneg8_sound .B h (thm8_of_tdef8 hd)
  · exact lneg8_sound .C h (thm8_of_tdef8 hd)
  · exact lneg8_sound .W h (thm8_of_tdef8 hd)
  · exact lneg8_sound .T h (thm8_of_tdef8 hd)
  · exact lneg8_sound .I h (thm8_of_tdef8 hd)
  · exact uneg8'_sound .J h (def8_of_tdef8 hd)
  · exact lneg8_sound .K h (thm8_of_tdef8 hd)

set_option maxRecDepth 1000000 in
/-- The typed table is complete: every pair is positive or negative, and not both. -/
theorem ttable8'_total :
    bases8.all (fun (s, b, c, w, t, i, j, k) => combs8.all fun X =>
      (tpos8 X s b c w t i j k != tneg8' X s b c w t i j k)) = true := by
  decide

set_option maxRecDepth 1000000 in
/-- Counts of the typed table over the 1024 pairs: 346 positive, 678 negative. -/
theorem ttable8'_counts :
    (bases8.flatMap fun (s, b, c, w, t, i, j, k) =>
      combs8.filter fun X => !mk8 s b c w t i j k X && tpos8 X s b c w t i j k).length = 346 ∧
    (bases8.flatMap fun (s, b, c, w, t, i, j, k) =>
      combs8.filter fun X => !mk8 s b c w t i j k X && tneg8' X s b c w t i j k).length = 678 := by
  decide

theorem mem_bases8 (s b c w t i j k : Bool) : (s, b, c, w, t, i, j, k) ∈ bases8 := by
  cases s <;> cases b <;> cases c <;> cases w <;> cases t <;> cases i <;> cases j <;> cases k <;>
    decide

theorem mem_combs8 (X : Comb8) : X ∈ combs8 := by cases X <;> decide

/-- The untyped table as a statement about definability: away from the one undecided pair, a
basis defines a combinator exactly when the positive criterion holds. -/
theorem def8_iff_upos8 (bs : Basis8) (X : Comb8)
    (ho : uopen8' X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) = false) :
    Def8 X bs ↔ upos8 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) = true := by
  refine ⟨fun hd => ?_, upos8_sound' X⟩
  have h1 := List.all_eq_true.1 uopen8'_iff _
    (mem_bases8 (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K))
  have h2 := List.all_eq_true.1 h1 X (mem_combs8 X)
  have hn := mt (uneg8'_sound (bs := bs) X) (not_not_intro hd)
  simp only [ho] at h2
  revert h2 hn
  cases upos8 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) <;>
    cases uneg8' X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) <;> simp

/-- The typed table as a statement about definability, for every basis and combinator. -/
theorem tdef8_iff_tpos8 (bs : Basis8) (X : Comb8) :
    TDef8 X bs ↔ tpos8 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) = true := by
  refine ⟨fun hd => ?_, tpos8_sound X⟩
  have h1 := List.all_eq_true.1 ttable8'_total _
    (mem_bases8 (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K))
  have h2 := List.all_eq_true.1 h1 X (mem_combs8 X)
  have hn := mt (tneg8'_sound (bs := bs) X) (not_not_intro hd)
  revert h2 hn
  cases tpos8 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) <;>
    cases tneg8' X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) <;> simp

end KTable
