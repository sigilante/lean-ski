import Ski.KInter

/-!
# `{J, K}` does not define `B`

The counting types of `Ski.KInter`, with axioms for `J` and `K` (`Tj`), give expansion along
steps of `J` and `K` (`tj_expand`) and head normalization of terms typed at an atom
(`tj_atom_hnf`).  The rest is syntactic: neither `J` nor `K` looks at the last argument of a
term (`blind_step`), and along a head reduction that starts at `P z`, with `z` not in `P`, either
`z` disappears or the last argument is `z` or a term `g c`, where `g` equals, or shares its
function part with, a term that head-reduces to the current function part (`vz_step`).

"Defines" is `Def8`: by reduction, not conversion, on all arguments, variables included.

* `not_defB_JK`: a basis inside `{J, K}` does not define `B`.
* `def8_iff_upos8'`, `utable8_total`, `utable8''_counts`: the untyped table for eight
  combinators, complete.
-/

set_option autoImplicit false

namespace KTable
open WeakBases HelperComplete HelperTable FullTable TypedTable

/-! ## Typing for `J` and `K` -/

/-- The data of one use of the third argument of `J`: the types asked of `w`, of `z`, and the
type of `x w z`. -/
abbrev JQ := List ITy × List ITy × ITy

/-- The type of `x` at which `x w z` is formed. -/
def jAi (q : JQ) : ITy := .arr q.1 (.arr q.2.1 q.2.2)

mutual
/-- `Tj n U t τ`: `t` has type `τ` by a derivation of weighted size `n` with variable axioms `U`.
An axiom of `J` counts one more than twice the number of types of `x w z`, so that a step of `J`
lowers the size. -/
inductive Tj : Nat → Uses → KTerm → ITy → Prop
  | var (x : Nat) (τ : ITy) : Tj 1 [(x, τ)] (.var x) τ
  | K (τ : ITy) : Tj 1 [] kK (.arr [τ] (.arr [] τ))
  | J (My : List ITy) (qs : List JQ) (τ : ITy) :
      Tj (2 * qs.length + 1) [] kJ
        (.arr (.arr My (.arr (qs.map (·.2.2)) τ) :: qs.map jAi)
          (.arr My (.arr (qs.flatMap (·.2.1)) (.arr (qs.flatMap (·.1)) τ))))
  | app {n m : Nat} {U Us : Uses} {t u : KTerm} {M : List ITy} {τ : ITy} :
      Tj n U t (.arr M τ) → TjL m Us u M → Tj (n + m + 1) (U ++ Us) (t ◦ u) τ
/-- `TjL m Us u M`: `u` has each type of the list `M`. -/
inductive TjL : Nat → Uses → KTerm → List ITy → Prop
  | nil (u : KTerm) : TjL 0 [] u []
  | cons {n m : Nat} {U Us : Uses} {u : KTerm} {σ : ITy} {M : List ITy} :
      Tj n U u σ → TjL m Us u M → TjL (n + m) (U ++ Us) u (σ :: M)
end

theorem tj_app_inv {n : Nat} {U : Uses} {t u : KTerm} {τ : ITy} (h : Tj n U (t ◦ u) τ) :
    ∃ n1 U1 M m Us, Tj n1 U1 t (.arr M τ) ∧ TjL m Us u M ∧ n = n1 + m + 1 ∧ U = U1 ++ Us := by
  cases h with
  | app h1 h2 => exact ⟨_, _, _, _, _, h1, h2, rfl, rfl⟩

theorem tjL_nil_inv {m : Nat} {Us : Uses} {u : KTerm} (h : TjL m Us u []) : m = 0 ∧ Us = [] := by
  cases h
  exact ⟨rfl, rfl⟩

theorem tjL_cons_inv {m : Nat} {Us : Uses} {u : KTerm} {σ : ITy} {M : List ITy}
    (h : TjL m Us u (σ :: M)) :
    ∃ n U m' Us', Tj n U u σ ∧ TjL m' Us' u M ∧ m = n + m' ∧ Us = U ++ Us' := by
  cases h with
  | cons h1 h2 => exact ⟨_, _, _, _, h1, h2, rfl, rfl⟩

theorem tjL_append {u : KTerm} {M2 : List ITy} {m2 : Nat} {U2 : Uses} (h2 : TjL m2 U2 u M2) :
    ∀ (M1 : List ITy) {m1 : Nat} {U1 : Uses}, TjL m1 U1 u M1 →
      TjL (m1 + m2) (U1 ++ U2) u (M1 ++ M2)
  | [], _, _, h1 => by
    obtain ⟨rfl, rfl⟩ := tjL_nil_inv h1
    simpa using h2
  | σ :: M, _, _, h1 => by
    obtain ⟨n, U, m', Us', hσ, hM, rfl, rfl⟩ := tjL_cons_inv h1
    have := TjL.cons hσ (tjL_append h2 M hM)
    rwa [← Nat.add_assoc, ← List.append_assoc] at this

theorem tjL_split {u : KTerm} {M2 : List ITy} :
    ∀ (M1 : List ITy) {m : Nat} {Us : Uses}, TjL m Us u (M1 ++ M2) →
      ∃ m1 U1 m2 U2, TjL m1 U1 u M1 ∧ TjL m2 U2 u M2 ∧ m = m1 + m2 ∧ Us = U1 ++ U2
  | [], m, Us, h => ⟨0, [], m, Us, .nil u, h, by simp, by simp⟩
  | σ :: M, _, _, h => by
    obtain ⟨n, U, m', Us', hσ, hM, rfl, rfl⟩ := tjL_cons_inv h
    obtain ⟨m1, U1, m2, U2, h1, h2, rfl, rfl⟩ := tjL_split M hM
    exact ⟨n + m1, U ++ U1, m2, U2, .cons hσ h1, h2, by omega, by simp⟩

theorem tj_var_inv {n : Nat} {U : Uses} {x : Nat} {τ : ITy} (h : Tj n U (.var x) τ) :
    n = 1 ∧ U = [(x, τ)] := by
  cases h
  exact ⟨rfl, rfl⟩

theorem tj_K_inv {n : Nat} {U : Uses} {τ : ITy} (h : Tj n U kK τ) :
    n = 1 ∧ U = [] ∧ ∃ σ, τ = .arr [σ] (.arr [] σ) := by
  cases h
  exact ⟨rfl, rfl, _, rfl⟩

theorem tj_J_inv {n : Nat} {U : Uses} {τ : ITy} (h : Tj n U kJ τ) :
    U = [] ∧ ∃ (My : List ITy) (qs : List JQ) (σ : ITy), n = 2 * qs.length + 1 ∧
      τ = .arr (.arr My (.arr (qs.map (·.2.2)) σ) :: qs.map jAi)
        (.arr My (.arr (qs.flatMap (·.2.1)) (.arr (qs.flatMap (·.1)) σ))) := by
  cases h
  exact ⟨rfl, _, _, _, rfl, rfl⟩

theorem tjL_one {m : Nat} {Us : Uses} {u : KTerm} {σ : ITy} (h : TjL m Us u [σ]) :
    Tj m Us u σ := by
  obtain ⟨n, U, m', Us', h1, h2, rfl, rfl⟩ := tjL_cons_inv h
  obtain ⟨rfl, rfl⟩ := tjL_nil_inv h2
  simpa using h1

/-! ## Expansion -/

theorem tjL_expand {a a' : KTerm}
    (hx : ∀ n' U' σ, Tj n' U' a' σ → ∃ n U, Tj n U a σ ∧ Eqv U U') :
    ∀ (M : List ITy) {m' : Nat} {Us' : Uses}, TjL m' Us' a' M → ∃ m Us, TjL m Us a M ∧ Eqv Us Us'
  | [], _, _, h => by
    obtain ⟨rfl, rfl⟩ := tjL_nil_inv h
    exact ⟨0, [], .nil a, Eqv.refl _⟩
  | σ :: M, _, _, h => by
    obtain ⟨n, U, m', Us', hσ, hM, rfl, rfl⟩ := tjL_cons_inv h
    obtain ⟨n1, U1, h1, e1⟩ := hx _ _ _ hσ
    obtain ⟨m1, Us1, h2, e2⟩ := tjL_expand hx M hM
    exact ⟨_, _, .cons h1 h2, e1.append e2⟩

/-- Typings of `a d c` at each type of a list, taken apart. -/
theorem tjL_adc_inv {a d c : KTerm} :
    ∀ (N : List ITy) {m : Nat} {U' : Uses}, TjL m U' (a ◦ d ◦ c) N →
      ∃ (qs : List JQ) (ma : Nat) (Ua : Uses) (md : Nat) (Ud : Uses) (mc : Nat) (Uc : Uses),
        N = qs.map (·.2.2) ∧ TjL ma Ua a (qs.map jAi) ∧ TjL md Ud d (qs.flatMap (·.1)) ∧
          TjL mc Uc c (qs.flatMap (·.2.1)) ∧ Eqv (Ua ++ (Ud ++ Uc)) U'
  | [], _, _, h => by
    obtain ⟨rfl, rfl⟩ := tjL_nil_inv h
    exact ⟨[], 0, [], 0, [], 0, [], rfl, .nil a, .nil d, .nil c, Eqv.refl _⟩
  | ν :: N, _, _, h => by
    obtain ⟨n, U, m', Us', hν, hN, rfl, rfl⟩ := tjL_cons_inv h
    obtain ⟨n1, U1, Mz, mc1, Uc1, had, hc, rfl, rfl⟩ := tj_app_inv hν
    obtain ⟨na, Ua1, Mw, md1, Ud1, ha, hd, rfl, rfl⟩ := tj_app_inv had
    obtain ⟨qs, ma, Ua, md, Ud, mc, Uc, rfl, has, hds, hcs, he⟩ := tjL_adc_inv N hN
    refine ⟨(Mw, Mz, ν) :: qs, na + ma, Ua1 ++ Ua, md1 + md, Ud1 ++ Ud, mc1 + mc, Uc1 ++ Uc, rfl,
      .cons ha has, tjL_append hds Mw hd, tjL_append hcs Mz hc, ?_⟩
    intro p
    have := he p
    simp only [List.mem_append] at this ⊢
    rw [← this]
    simp only [or_assoc, or_left_comm]

/-- Typings of `a d c` at each type of a list, put together. -/
theorem tjL_adc {a d c : KTerm} :
    ∀ (qs : List JQ) {ma : Nat} {Ua : Uses} {md : Nat} {Ud : Uses} {mc : Nat} {Uc : Uses},
      TjL ma Ua a (qs.map jAi) → TjL md Ud d (qs.flatMap (·.1)) →
      TjL mc Uc c (qs.flatMap (·.2.1)) →
      ∃ U', TjL (ma + md + mc + 2 * qs.length) U' (a ◦ d ◦ c) (qs.map (·.2.2)) ∧
        Eqv U' (Ua ++ (Ud ++ Uc))
  | [], _, _, _, _, _, _, ha, hd, hc => by
    obtain ⟨rfl, rfl⟩ := tjL_nil_inv ha
    obtain ⟨rfl, rfl⟩ := tjL_nil_inv hd
    obtain ⟨rfl, rfl⟩ := tjL_nil_inv hc
    exact ⟨[], .nil _, Eqv.refl _⟩
  | q :: qs, _, _, _, _, _, _, ha, hd, hc => by
    obtain ⟨na, Ua1, ma', Ua', ha1, has, rfl, rfl⟩ := tjL_cons_inv ha
    obtain ⟨md1, Ud1, md', Ud', hd1, hds, rfl, rfl⟩ := tjL_split q.1 hd
    obtain ⟨mc1, Uc1, mc', Uc', hc1, hcs, rfl, rfl⟩ := tjL_split q.2.1 hc
    obtain ⟨U', h', he⟩ := tjL_adc qs has hds hcs
    have ha1' : Tj na Ua1 a (.arr q.1 (.arr q.2.1 q.2.2)) := ha1
    refine ⟨((Ua1 ++ Ud1) ++ Uc1) ++ U', ?_, ?_⟩
    · have := TjL.cons (Tj.app (Tj.app ha1' hd1) hc1) h'
      have e : na + md1 + 1 + mc1 + 1 + (ma' + md' + mc' + 2 * qs.length) =
          na + ma' + (md1 + md') + (mc1 + mc') + 2 * (q :: qs).length := by
        simp only [List.length_cons]; omega
      rw [e] at this
      exact this
    · intro p
      have := he p
      simp only [List.mem_append] at this ⊢
      rw [this]
      simp only [or_assoc, or_left_comm]

/-- Backwards along a step of `J` or `K`, the type and the set of uses are kept. -/
theorem tj_expand {bs : Basis8} (hS : bs .S = false) (hB : bs .B = false) (hC : bs .C = false)
    (hW : bs .W = false) (hT : bs .T = false) (hI : bs .I = false) {t t' : KTerm}
    (h : KStep bs t t') :
    ∀ (n' : Nat) (U' : Uses) (τ : ITy), Tj n' U' t' τ → ∃ n U, Tj n U t τ ∧ Eqv U U' := by
  induction h with
  | rule X x y z w hX =>
    intro n' U' τ ht
    cases X
    · rw [hS] at hX; cases hX
    · rw [hB] at hX; cases hX
    · rw [hC] at hX; cases hX
    · rw [hW] at hX; cases hX
    · rw [hT] at hX; cases hX
    · rw [hI] at hX; cases hX
    · have ht' : Tj n' U' (x ◦ y ◦ (x ◦ w ◦ z)) τ := ht
      obtain ⟨n1, U1, N, m, Us, hxy, hE, rfl, rfl⟩ := tj_app_inv ht'
      obtain ⟨n0, U0, My, my, Uy, hx, hy, rfl, rfl⟩ := tj_app_inv hxy
      obtain ⟨qs, ma, Ua, md, Ud, mc, Uc, rfl, hxs, hw, hz, he⟩ := tjL_adc_inv N hE
      refine ⟨_, _, (Tj.app (Tj.app (Tj.app (Tj.app (Tj.J My qs τ) (TjL.cons hx hxs)) hy) hz) hw :
        Tj _ _ (kJ ◦ x ◦ y ◦ z ◦ w) τ), ?_⟩
      intro p
      have := he p
      simp only [List.mem_append, List.nil_append] at this ⊢
      rw [← this]
      simp only [or_assoc, or_left_comm, or_comm]
    · have ht' : Tj n' U' x τ := ht
      refine ⟨_, _, (Tj.app (Tj.app (Tj.K τ) (TjL.cons ht' (.nil x))) (.nil y) :
        Tj _ _ (kK ◦ x ◦ y) τ), ?_⟩
      intro p
      simp only [List.nil_append, List.append_nil]
  | appL a _ ih =>
    intro n' U' τ ht
    obtain ⟨n1, U1, M, m, Us, hf, ha, rfl, rfl⟩ := tj_app_inv ht
    obtain ⟨n0, U0, hf', e⟩ := ih _ _ _ hf
    exact ⟨_, _, .app hf' ha, e.append (Eqv.refl _)⟩
  | appR f _ ih =>
    intro n' U' τ ht
    obtain ⟨n1, U1, M, m, Us, hf, ha, rfl, rfl⟩ := tj_app_inv ht
    obtain ⟨m0, Us0, ha', e⟩ := tjL_expand ih M ha
    exact ⟨_, _, .app hf ha', (Eqv.refl _).append e⟩

theorem tj_expands {bs : Basis8} (hS : bs .S = false) (hB : bs .B = false) (hC : bs .C = false)
    (hW : bs .W = false) (hT : bs .T = false) (hI : bs .I = false) {t t' : KTerm}
    (h : KSteps bs t t') :
    ∀ (n' : Nat) (U' : Uses) (τ : ITy), Tj n' U' t' τ → ∃ n U, Tj n U t τ ∧ Eqv U U' := by
  induction h with
  | refl _ => exact fun n' U' τ ht => ⟨n', U', ht, Eqv.refl _⟩
  | step s _ ih =>
    intro n' U' τ ht
    obtain ⟨n1, U1, h1, e1⟩ := ih n' U' τ ht
    obtain ⟨n0, U0, h0, e0⟩ := tj_expand hS hB hC hW hT hI s n1 U1 τ h1
    exact ⟨n0, U0, h0, e0.trans e1⟩

/-! ## Head reduction -/

inductive JH : KTerm → KTerm → Prop
  | K (x y : KTerm) : JH (kK ◦ x ◦ y) x
  | J (x y z w : KTerm) : JH (kJ ◦ x ◦ y ◦ z ◦ w) (x ◦ y ◦ (x ◦ w ◦ z))
  | appL {f f' : KTerm} (a : KTerm) : JH f f' → JH (f ◦ a) (f' ◦ a)

inductive JHs : KTerm → KTerm → Prop
  | refl (t : KTerm) : JHs t t
  | step {t u v : KTerm} : JH t u → JHs u v → JHs t v

theorem JHs.trans {t u v : KTerm} (h1 : JHs t u) (h2 : JHs u v) : JHs t v := by
  induction h1 with
  | refl _ => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem JHs.appL {f f' : KTerm} (a : KTerm) (h : JHs f f') : JHs (f ◦ a) (f' ◦ a) := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (.appL a s) ih

theorem hdv_jh {t u : KTerm} (h : JH t u) : hdv t = none := by
  induction h with
  | K _ _ => rfl
  | J _ _ _ _ => rfl
  | appL _ _ ih => exact ih

theorem no_jh_spine (v : Nat) (cs : List KTerm) (u : KTerm) : ¬ JH (apps (.var v) cs) u := by
  intro h
  have := hdv_jh h
  rw [hdv_apps] at this
  cases this

theorem jh_det {t u1 u2 : KTerm} (h1 : JH t u1) (h2 : JH t u2) : u1 = u2 := by
  induction h1 generalizing u2 with
  | K x y =>
    cases h2 with
    | K => rfl
    | appL _ h =>
      cases h with
      | appL _ h' => cases h'
  | J x y z w =>
    cases h2 with
    | J => rfl
    | appL _ h =>
      cases h with
      | appL _ h' =>
        cases h' with
        | appL _ h'' =>
          cases h'' with
          | appL _ h3 => cases h3
  | appL a h ih =>
    cases h2 with
    | K =>
      cases h with
      | appL _ h' => cases h'
    | J =>
      cases h with
      | appL _ h' =>
        cases h' with
        | appL _ h'' =>
          cases h'' with
          | appL _ h3 => cases h3
    | appL _ h' => rw [ih h']

/-- Two head reductions of one term to terms with no head step end in the same term. -/
theorem jhs_unique {t n1 n2 : KTerm} (h1 : JHs t n1) (h2 : JHs t n2)
    (hn1 : ∀ u, ¬ JH n1 u) (hn2 : ∀ u, ¬ JH n2 u) : n1 = n2 := by
  induction h1 with
  | refl _ =>
    cases h2 with
    | refl => rfl
    | step s _ => exact absurd s (hn1 _)
  | step s _ ih =>
    cases h2 with
    | refl => exact absurd s (hn2 _)
    | step s' r' =>
      rw [jh_det s' s] at r'
      exact ih r' hn1

/-- A head step keeps the type and the set of uses and lowers the size. -/
theorem tj_hstep {t t' : KTerm} (h : JH t t') :
    ∀ (n : Nat) (U : Uses) (τ : ITy), Tj n U t τ → ∃ n' U', Tj n' U' t' τ ∧ n' < n ∧ Eqv U' U := by
  induction h with
  | K x y =>
    intro n U τ ht
    obtain ⟨n1, U1, M, m, Us, h1, h2, rfl, rfl⟩ := tj_app_inv ht
    obtain ⟨n0, U0, M', mx, Usx, h0, hx, rfl, rfl⟩ := tj_app_inv h1
    obtain ⟨rfl, rfl, σ, e⟩ := tj_K_inv h0
    cases e
    obtain ⟨rfl, rfl⟩ := tjL_nil_inv h2
    exact ⟨mx, Usx, tjL_one hx, by omega, by intro p; simp⟩
  | J x y z w =>
    intro n U τ ht
    obtain ⟨n1, U1, Mw, mw, Uw, h1, hw, rfl, rfl⟩ := tj_app_inv ht
    obtain ⟨n2, U2, Mz, mz, Uz, h2, hz, rfl, rfl⟩ := tj_app_inv h1
    obtain ⟨n3, U3, My, my, Uy, h3, hy, rfl, rfl⟩ := tj_app_inv h2
    obtain ⟨n4, U4, Mx, mx, Ux, h4, hx, rfl, rfl⟩ := tj_app_inv h3
    obtain ⟨rfl, My', qs, σ, rfl, e⟩ := tj_J_inv h4
    cases e
    obtain ⟨nA, UA, ma, Ua, hxA, hxs, rfl, rfl⟩ := tjL_cons_inv hx
    obtain ⟨U', hE, he⟩ := tjL_adc qs hxs hw hz
    refine ⟨_, _, Tj.app (Tj.app hxA hy) hE, by omega, ?_⟩
    intro p
    have := he p
    simp only [List.mem_append, List.nil_append] at this ⊢
    rw [this]
    simp only [or_assoc, or_left_comm, or_comm]
  | appL a _ ih =>
    intro n U τ ht
    obtain ⟨n1, U1, M, m, Us, hf, ha, rfl, rfl⟩ := tj_app_inv ht
    obtain ⟨n', U', hf', hlt, e⟩ := ih _ _ _ hf
    exact ⟨_, _, .app hf' ha, by omega, e.append (Eqv.refl _)⟩

theorem tj_hsteps {t t' : KTerm} (h : JHs t t') :
    ∀ (n : Nat) (U : Uses) (τ : ITy), Tj n U t τ → ∃ n' U', Tj n' U' t' τ ∧ n' ≤ n ∧ Eqv U' U := by
  induction h with
  | refl _ => exact fun n U τ ht => ⟨n, U, ht, Nat.le_refl _, Eqv.refl _⟩
  | step s _ ih =>
    intro n U τ ht
    obtain ⟨n1, U1, h1, hlt, e1⟩ := tj_hstep s n U τ ht
    obtain ⟨n2, U2, h2, hle, e2⟩ := ih n1 U1 τ h1
    exact ⟨n2, U2, h2, by omega, e2.trans e1⟩

/-! ## Uses, shapes, head normal forms -/

theorem tjL_uses {u : KTerm} (hu : ∀ n U τ, Tj n U u τ → ∀ p, p ∈ U → 1 ≤ vc p.1 u) :
    ∀ (M : List ITy) {m : Nat} {Us : Uses}, TjL m Us u M → ∀ p, p ∈ Us → 1 ≤ vc p.1 u
  | [], _, _, h, p, hp => by
    obtain ⟨_, rfl⟩ := tjL_nil_inv h
    cases hp
  | σ :: M, _, _, h, p, hp => by
    obtain ⟨n, U, m', Us', h1, h2, rfl, rfl⟩ := tjL_cons_inv h
    rcases List.mem_append.1 hp with hp | hp
    · exact hu _ _ _ h1 p hp
    · exact tjL_uses hu M h2 p hp

/-- A variable that is used occurs. -/
theorem tj_uses (t : KTerm) : ∀ n U τ, Tj n U t τ → ∀ p, p ∈ U → 1 ≤ vc p.1 t := by
  induction t with
  | comb c =>
    intro n U τ h p hp
    cases h <;> cases hp
  | var x =>
    intro n U τ h p hp
    obtain ⟨_, rfl⟩ := tj_var_inv h
    rw [List.mem_singleton] at hp
    subst hp
    simp [vc]
  | app f a ihf iha =>
    intro n U τ h p hp
    obtain ⟨n1, U1, M, m, Us, hf, ha, rfl, rfl⟩ := tj_app_inv h
    rcases List.mem_append.1 hp with hp | hp
    · have := ihf _ _ _ hf p hp
      simp only [vc]; omega
    · have := tjL_uses iha M ha p hp
      simp only [vc]; omega

/-- The shapes of a typed term (`tj_shape`). -/
def JShape (t : KTerm) : Prop :=
  (∃ v cs, t = apps (.var v) cs) ∨ (∃ t', JH t t') ∨ t = kK ∨ (∃ a, t = kK ◦ a) ∨
    t = kJ ∨ (∃ a, t = kJ ◦ a) ∨ (∃ a b, t = kJ ◦ a ◦ b) ∨ ∃ a b c, t = kJ ◦ a ◦ b ◦ c

theorem tj_shape (t : KTerm) : ∀ n U τ, Tj n U t τ → JShape t := by
  induction t with
  | comb c =>
    intro n U τ h
    cases h
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inr (.inl rfl))))
  | var x => exact fun _ _ _ _ => .inl ⟨x, [], rfl⟩
  | app f a ihf _ =>
    intro n U τ h
    obtain ⟨n1, U1, M, m, Us, hf, ha, rfl, rfl⟩ := tj_app_inv h
    rcases ihf _ _ _ hf with ⟨v, cs, rfl⟩ | ⟨t', s⟩ | rfl | ⟨b, rfl⟩ | rfl | ⟨b, rfl⟩ |
      ⟨b, c, rfl⟩ | ⟨b, c, d, rfl⟩
    · exact .inl ⟨v, cs ++ [a], by rw [apps_append]; rfl⟩
    · exact .inr (.inl ⟨_, .appL a s⟩)
    · exact .inr (.inr (.inr (.inl ⟨a, rfl⟩)))
    · exact .inr (.inl ⟨_, .K b a⟩)
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨a, rfl⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, a, rfl⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨b, c, a, rfl⟩))))))
    · exact .inr (.inl ⟨_, .J b c d a⟩)

/-- The head variable of a typed term is used, at a type with one arrow for each argument and
for each arrow of the type of the term. -/
theorem tj_spine (v : Nat) : ∀ (cs : List KTerm) (h : KTerm) (k : Nat),
    (∀ n U τ, Tj n U h τ → ∃ ν, (v, ν) ∈ U ∧ ν.arity = k + τ.arity ∧ ν.tgt = τ.tgt) →
    ∀ n U τ, Tj n U (apps h cs) τ →
      ∃ ν, (v, ν) ∈ U ∧ ν.arity = k + cs.length + τ.arity ∧ ν.tgt = τ.tgt
  | [], _, _, P => by
    intro n U τ ht
    obtain ⟨ν, h1, h2, h3⟩ := P n U τ ht
    exact ⟨ν, h1, by simpa using h2, h3⟩
  | c :: cs, h, k, P => by
    intro n U τ ht
    have := tj_spine v cs (h ◦ c) (k + 1) (by
      intro n U τ ht
      obtain ⟨n1, U1, M, m, Us, hf, _, rfl, rfl⟩ := tj_app_inv ht
      obtain ⟨ν, h1, h2, h3⟩ := P _ _ _ hf
      exact ⟨ν, List.mem_append_left _ h1, by simp only [ITy.arity] at h2; omega, h3⟩) n U τ ht
    obtain ⟨ν, h1, h2, h3⟩ := this
    exact ⟨ν, h1, by simp only [List.length_cons]; omega, h3⟩

theorem tj_var_spine {v : Nat} {cs : List KTerm} {n : Nat} {U : Uses} {τ : ITy}
    (h : Tj n U (apps (.var v) cs) τ) :
    ∃ ν, (v, ν) ∈ U ∧ ν.arity = cs.length + τ.arity ∧ ν.tgt = τ.tgt := by
  have := tj_spine v cs (.var v) 0 (by
    intro n U τ ht
    obtain ⟨_, rfl⟩ := tj_var_inv ht
    exact ⟨τ, List.mem_singleton.2 rfl, by simp, rfl⟩) n U τ h
  simpa using this

/-- A term typed at an atom head-reduces to a variable applied to terms. -/
theorem tj_atom_hnf : ∀ (n : Nat) (U : Uses) (t : KTerm) (k : Nat), Tj n U t (.atom k) →
    ∃ v cs, JHs t (apps (.var v) cs) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro U t k ht
    rcases tj_shape t _ _ _ ht with ⟨v, cs, rfl⟩ | ⟨t', s⟩ | rfl | ⟨a, rfl⟩ | rfl | ⟨a, rfl⟩ |
      ⟨a, b, rfl⟩ | ⟨a, b, c, rfl⟩
    · exact ⟨v, cs, .refl _⟩
    · obtain ⟨n', U', ht', hlt, _⟩ := tj_hstep s _ _ _ ht
      obtain ⟨v, cs, hs⟩ := ih n' hlt U' t' k ht'
      exact ⟨v, cs, .step s hs⟩
    · obtain ⟨_, _, σ, e⟩ := tj_K_inv ht; cases e
    · obtain ⟨n1, U1, M, m, Us, h1, _, _, _⟩ := tj_app_inv ht
      obtain ⟨_, _, σ, e⟩ := tj_K_inv h1; cases e
    · obtain ⟨_, My, qs, σ, _, e⟩ := tj_J_inv ht; cases e
    · obtain ⟨n1, U1, M, m, Us, h1, _, _, _⟩ := tj_app_inv ht
      obtain ⟨_, My, qs, σ, _, e⟩ := tj_J_inv h1; cases e
    · obtain ⟨n1, U1, M, m, Us, h1, _, _, _⟩ := tj_app_inv ht
      obtain ⟨n2, U2, M', m', Us', h2, _, _, _⟩ := tj_app_inv h1
      obtain ⟨_, My, qs, σ, _, e⟩ := tj_J_inv h2; cases e
    · obtain ⟨n1, U1, M, m, Us, h1, _, _, _⟩ := tj_app_inv ht
      obtain ⟨n2, U2, M', m', Us', h2, _, _, _⟩ := tj_app_inv h1
      obtain ⟨n3, U3, M'', m'', Us'', h3, _, _, _⟩ := tj_app_inv h2
      obtain ⟨_, My, qs, σ, _, e⟩ := tj_J_inv h3; cases e

/-! ## The last argument is not looked at -/

/-- Equal, or applications with the same function part. -/
def Rl (t t' : KTerm) : Prop := t = t' ∨ ∃ P N N', t = P ◦ N ∧ t' = P ◦ N'

theorem blind_step {t t' u : KTerm} (hR : Rl t t') (h : JH t u) : ∃ u', JHs t' u' ∧ Rl u u' := by
  rcases hR with rfl | ⟨P, N, N', rfl, rfl⟩
  · exact ⟨u, .step h (.refl _), .inl rfl⟩
  · generalize ht : P ◦ N = t at h
    cases h with
    | K x y =>
      cases ht
      exact ⟨_, .step (.K _ N') (.refl _), .inl rfl⟩
    | J x y z w =>
      cases ht
      exact ⟨_, .step (.J _ _ _ N') (.refl _), .inr ⟨_, _, _, rfl, rfl⟩⟩
    | appL a s =>
      cases ht
      exact ⟨_ ◦ N', .step (.appL N' s) (.refl _), .inr ⟨_, _, _, rfl, rfl⟩⟩

theorem blind_steps {t u : KTerm} (h : JHs t u) : ∀ t', Rl t t' → ∃ u', JHs t' u' ∧ Rl u u' := by
  induction h with
  | refl _ => exact fun t' hR => ⟨t', .refl _, hR⟩
  | step s _ ih =>
    intro t' hR
    obtain ⟨m', h1, R1⟩ := blind_step hR s
    obtain ⟨u', h2, R2⟩ := ih m' R1
    exact ⟨u', h1.trans h2, R2⟩

/-- If `t` head-reduces to a bare variable, then `t'` head-reduces to the same variable, when
`t'` is `t` or the two are applications with the same function part. -/
theorem blind_var {t t' : KTerm} {v : Nat} (hR : Rl t t') (h : JHs t (.var v)) :
    JHs t' (.var v) := by
  obtain ⟨u', h', R'⟩ := blind_steps h t' hR
  rcases R' with rfl | ⟨P, N, N', e, _⟩
  · exact h'
  · cases e

theorem vc_zero_jh (z : Nat) {t u : KTerm} (h : JH t u) : vc z t = 0 → vc z u = 0 := by
  induction h with
  | K x y =>
    intro h0
    simp only [vc] at h0
    omega
  | J x y c d =>
    intro h0
    simp only [vc] at h0 ⊢
    omega
  | appL a _ ih =>
    intro h0
    simp only [vc] at h0 ⊢
    have := ih (by omega)
    omega

/-- The invariant of a head reduction that starts at `P z` with `z` not in `P`: `z` is gone, or
the term is `P N` with `z` not in `P` and `N` either `z` or `g c`, where `g` equals, or shares its
function part with, a term that head-reduces to `P`. -/
def Vz (z : Nat) (t : KTerm) : Prop :=
  vc z t = 0 ∨ ∃ P N, t = P ◦ N ∧ vc z P = 0 ∧
    (N = .var z ∨ ∃ P0 g c, Rl P0 g ∧ JHs P0 P ∧ N = g ◦ c)

theorem vz_step (z : Nat) {t u : KTerm} (h : JH t u) (hV : Vz z t) : Vz z u := by
  rcases hV with h0 | ⟨P, N, rfl, hP, hc⟩
  · exact .inl (vc_zero_jh z h h0)
  · generalize ht : P ◦ N = t at h
    cases h with
    | K x y =>
      cases ht
      simp only [vc] at hP
      exact .inl (by omega)
    | J x y c d =>
      cases ht
      simp only [vc] at hP
      exact .inr ⟨_ ◦ _, _, rfl, by simp only [vc]; omega,
        .inr ⟨_, _, _, .inr ⟨_, _, _, rfl, rfl⟩, .refl _, rfl⟩⟩
    | appL a s =>
      cases ht
      refine .inr ⟨_, _, rfl, vc_zero_jh z s hP, ?_⟩
      rcases hc with h | ⟨P0, g, c, hR, hs, he⟩
      · exact .inl h
      · exact .inr ⟨P0, g, c, hR, hs.trans (.step s (.refl _)), he⟩

theorem vz_steps (z : Nat) {t u : KTerm} (h : JHs t u) : Vz z t → Vz z u := by
  induction h with
  | refl _ => exact id
  | step s _ ih => exact fun hV => ih (vz_step z s hV)

theorem jhs_var {v : Nat} {w : KTerm} (h : JHs (.var v) w) : w = .var v := by
  cases h with
  | refl => rfl
  | step s _ => cases s

/-! ## The theorem -/

/-- Inside `{J, K}`, `B` is not defined. -/
theorem not_defB_JK {bs : Basis8} (hS : bs .S = false) (hB : bs .B = false)
    (hC : bs .C = false) (hW : bs .W = false) (hT : bs .T = false) (hI : bs .I = false) :
    ¬ Def8 .B bs := by
  rintro ⟨F, hF, hs⟩
  have red : KSteps bs (F ◦ k0 ◦ k1 ◦ k2) (k0 ◦ (k1 ◦ k2)) := hs k0 k1 k2 k3
  -- the three axioms: `x : [1] ⇒ 2`, `y : [0] ⇒ 1`, `z : 0`
  have ty0 : Tj (1 + ((1 + (1 + 0) + 1) + 0) + 1)
      ([(0, .arr [.atom 1] (.atom 2))] ++ (([(1, .arr [.atom 0] (.atom 1))] ++
        ([(2, .atom 0)] ++ [])) ++ []))
      (k0 ◦ (k1 ◦ k2)) (.atom 2) :=
    .app (.var 0 _) (.cons (.app (.var 1 _) (.cons (.var 2 _) (.nil _))) (.nil _))
  have hU0 : ∀ p : Nat × ITy, p ∈ [(0, ITy.arr [.atom 1] (.atom 2))] ++
      (([(1, ITy.arr [.atom 0] (.atom 1))] ++ ([(2, ITy.atom 0)] ++ [])) ++ []) →
      p = (0, .arr [.atom 1] (.atom 2)) ∨ p = (1, .arr [.atom 0] (.atom 1)) ∨ p = (2, .atom 0) := by
    intro p hp
    rcases List.mem_append.1 hp with h | h
    · exact .inl (List.mem_singleton.1 h)
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · exact .inr (.inl (List.mem_singleton.1 h))
        · rcases List.mem_append.1 h with h | h
          · exact .inr (.inr (List.mem_singleton.1 h))
          · cases h
      · cases h
  have hz0 : (2, ITy.atom 0) ∈ [(0, ITy.arr [.atom 1] (.atom 2))] ++
      (([(1, ITy.arr [.atom 0] (.atom 1))] ++ ([(2, ITy.atom 0)] ++ [])) ++ []) :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_singleton.2 rfl))))
  obtain ⟨n, U, hty, e⟩ := tj_expands hS hB hC hW hT hI red _ _ _ ty0
  -- the head normal form is `x N`
  obtain ⟨u, cs, hh⟩ := tj_atom_hnf _ _ _ _ hty
  obtain ⟨n', U', hty', _, e'⟩ := tj_hsteps hh _ _ _ hty
  obtain ⟨ν, hu, har, htg⟩ := tj_var_spine hty'
  have hu0 := hU0 _ ((e _).1 ((e' _).1 hu))
  have hux : u = 0 ∧ cs.length = 1 := by
    rcases hu0 with h | h | h
    · cases h
      exact ⟨rfl, by simp only [ITy.arity] at har; omega⟩
    · cases h
      have h12 : (1 : Nat) = 2 := htg
      exact absurd h12 (by decide)
    · cases h
      have h02 : (0 : Nat) = 2 := htg
      exact absurd h02 (by decide)
  obtain ⟨rfl, hcs⟩ := hux
  cases cs with
  | nil => cases hcs
  | cons N cs' =>
    cases cs' with
    | cons _ _ => simp only [List.length_cons] at hcs; omega
    | nil =>
      have hty'' : Tj n' U' (.var 0 ◦ N) (.atom 2) := hty'
      have hh' : JHs (F ◦ k0 ◦ k1 ◦ k2) (.var 0 ◦ N) := hh
      obtain ⟨n1, U1, M, m, Us, hx, hL, _, rfl⟩ := tj_app_inv hty''
      obtain ⟨_, rfl⟩ := tj_var_inv hx
      -- the type of `x` is `[1] ⇒ 2`, so `N` is typed at the atom `1`
      have hM : M = [.atom 1] := by
        rcases hU0 _ ((e _).1 ((e' _).1 (List.mem_append_left _ (List.mem_singleton.2 rfl))))
          with h | h | h
        · cases h; rfl
        · have h01 : (0 : Nat) = 1 := congrArg Prod.fst h
          exact absurd h01 (by decide)
        · have h02 : (0 : Nat) = 2 := congrArg Prod.fst h
          exact absurd h02 (by decide)
      subst hM
      have hN := tjL_one hL
      -- `z` occurs in `N`
      have hzN : 1 ≤ vc 2 N := by
        rcases List.mem_append.1 ((e' _).2 ((e _).2 hz0)) with h | h
        · have h20 : (2 : Nat) = 0 := congrArg Prod.fst (List.mem_singleton.1 h)
          exact absurd h20 (by decide)
        · exact tj_uses N _ _ _ hN (2, .atom 0) h
      -- the head normal form of `N` has `y` at the head
      obtain ⟨u2, cs2, hhN⟩ := tj_atom_hnf _ _ _ _ hN
      obtain ⟨n2, U2, htyN, _, e2⟩ := tj_hsteps hhN _ _ _ hN
      obtain ⟨ν2, hu2, _, htg2⟩ := tj_var_spine htyN
      have hu2y : u2 = 1 := by
        rcases hU0 _ ((e _).1 ((e' _).1 (List.mem_append_right _ ((e2 _).1 hu2)))) with h | h | h
        · cases h
          have h21 : (2 : Nat) = 1 := htg2
          exact absurd h21 (by decide)
        · cases h; rfl
        · cases h
          have h01 : (0 : Nat) = 1 := htg2
          exact absurd h01 (by decide)
      subst hu2y
      -- the invariant along the head reduction
      have hV0 : Vz 2 (F ◦ k0 ◦ k1 ◦ k2) :=
        .inr ⟨F ◦ k0 ◦ k1, k2, rfl, by
          show vc 2 F + vc 2 k0 + vc 2 k1 = 0
          rw [vc_closed 2 hF]; rfl, .inl rfl⟩
      rcases vz_steps 2 hh' hV0 with h0 | ⟨P, N', heq, _, hc⟩
      · have h0' : vc 2 (KTerm.var 0) + vc 2 N = 0 := h0
        omega
      · cases heq
        rcases hc with h | ⟨P0, g, c, hR, hP0, rfl⟩
        · subst h
          have := congrArg hdv (jhs_var hhN)
          rw [hdv_apps] at this
          exact absurd (Option.some.inj this) (by decide)
        · have hg : JHs (g ◦ c) (apps (.var 0) [c]) := (blind_var hR hP0).appL c
          have := congrArg hdv (jhs_unique hg hhN (no_jh_spine _ _) (no_jh_spine _ _))
          rw [hdv_apps, hdv_apps] at this
          exact absurd (Option.some.inj this) (by decide)

/-! ## The untyped table, complete -/

/-- The negative criterion of the untyped table, with `B` inside `{J, K}`. -/
def uneg8'' (X : Comb8) (s b c w t i j k : Bool) : Bool :=
  uneg8' X s b c w t i j k ||
    match X with
    | .B => !s && !b && !c && !w && !t && !i
    | _ => false

theorem uneg8''_sound {bs : Basis8} (X : Comb8)
    (h : uneg8'' X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) = true) :
    ¬ Def8 X bs := by
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact uneg8'_sound X h
  · cases hS : bs .S <;> cases hB : bs .B <;> cases hC : bs .C <;> cases hW : bs .W <;>
      cases hT : bs .T <;> cases hI : bs .I <;>
      rw [hS, hB, hC, hW, hT, hI] at h <;> cases X <;>
      first
        | exact absurd h (by decide)
        | exact not_defB_JK hS hB hC hW hT hI

/-- The criteria decide every pair: exactly one of them holds. -/
theorem utable8_total :
    bases8.all (fun (s, b, c, w, t, i, j, k) => combs8.all fun X =>
      (upos8 X s b c w t i j k != uneg8'' X s b c w t i j k)) = true := by
  set_option maxRecDepth 1000000 in
  decide

/-- The untyped table for eight combinators: a basis defines a combinator exactly when the
positive criterion holds. -/
theorem def8_iff_upos8' (bs : Basis8) (X : Comb8) :
    Def8 X bs ↔ upos8 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) = true := by
  refine ⟨fun hd => ?_, upos8_sound' X⟩
  have h1 := List.all_eq_true.1 utable8_total _
    (mem_bases8 (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K))
  have h2 := List.all_eq_true.1 h1 X (mem_combs8 X)
  have hn := mt (uneg8''_sound (bs := bs) X) (not_not_intro hd)
  revert h2 hn
  cases upos8 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) <;>
    cases uneg8'' X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) <;> simp

/-- Counts over the pairs of a basis and a combinator outside it (1024 of them, by
`utable8_counts`): 500 positive, 524 negative. -/
theorem utable8''_counts :
    (bases8.flatMap fun (s, b, c, w, t, i, j, k) =>
      combs8.filter fun X => !mk8 s b c w t i j k X && upos8 X s b c w t i j k).length = 500 ∧
    (bases8.flatMap fun (s, b, c, w, t, i, j, k) =>
      combs8.filter fun X => !mk8 s b c w t i j k X && uneg8'' X s b c w t i j k).length = 524 := by
  set_option maxRecDepth 1000000 in
  decide

end KTable
