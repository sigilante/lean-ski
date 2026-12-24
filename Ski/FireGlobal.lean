import Ski.FireTwoStateComplete

/-!
# Global Algebraic Theory of `Univwild.Fire` Impossibility (Arbitrary Finite `TreeAut α`)

Lifts the `Univwild.Fire` impossibility programme from individual observer tables to general,
arbitrary-size (`A.N`) algebraic structure theorems for rational tree-automaton observers:

1. **Master Rational-Certificate Theorem (`no_package_of_bot_cert_aut`)**:
   Any `TreeAut α` `A` and target `a : α` admitting a rational recognizer `B : TreeAut Bool`
   (with `0 < B.N`) that is sound (`B.obs u = true → Eternal A.obs a u`) and complete on
   eternal `fold = 36` pure-`S` terms (`PureS t → fold t = 36 → Eternal A.obs a t → ∃ K,
   B.obs (orb K t) = true`) cannot witness pure-`S` universality (`orAut pureHnfAut B`
   completes the certificate on all 37 HNF blocks automatically!).

2. **Pure-`S` Sub-Algebra & Step-Invariance Impossibility**:
   * `no_package_of_unreachable_subalgebra`: if a sub-algebra `S : Fin A.N → Prop` closed under
     `A.qS` and `A.app` avoids `a` (`∀ q, S q → A.out q ≠ a`, e.g. the `<r>` subgroup inside
     non-abelian `S₃`), then no `Package` with `(A, a)` can witness universality.
   * `no_package_of_step_invariant_obs`: if `A.obs` is invariant under pure-`S` head steps
     (`∀ t u, PureS t → Step t u → A.obs t = A.obs u`, strictly generalizing `IsSModel`), then
     no `Package` with `(A, a)` can witness universality.

3. **Homomorphism / Quotient Transfer (`no_package_of_hom`)**:
   If `φ : Fin A.N → Fin B.N` is a pure-`S` automaton homomorphism (`φ A.qS = B.qS`,
   `φ (A.app x y) = B.app (φ x) (φ y)`) preserving the target letter
   (`∀ q, A.out q = a ↔ B.out (φ q) = b`), then `Fire A.obs a t ↔ Fire B.obs b t` on all
   `PureS t`, and impossibility for `(B, b)` transfers directly to `(A, a)` of arbitrary size
   `A.N`!

4. **Left-Ideal Reset Collapse (`ideal_reset_collapses`, `ideal_reset_outConst`)**:
   Generalizes `FireTwoState.absorbing_reset_collapses` from a single absorbing state to any
   left-ideal `I : Fin A.N → Prop` (`∀ q r, I r → I (A.app q r)`): every `PureS (p ⬝ w)` with
   `fold (p ⬝ w) = 36` and `I (A.eval w)` head-reduces to `f' ⬝ w'` with `fold f' = 36` and
   `I (A.eval w')` (forcing `OutConst A [w']` whenever every `r ∈ I` is right-resetting).

5. **Constructive Pigeonhole & Periodic-Tail Classification for Arbitrary Left-Only `TreeAut`s**:
   * `fin_pigeonhole`: constructive (zero `Classical.choice`) pigeonhole on `f : Nat → Fin N`:
     there exist `i < j ≤ N` with `f i = f j`.
   * `left_only_eventually_periodic`: every finite left-only `TreeAut α` of arbitrary size
     `A.N` (`0 < A.N`) is eventually periodic on `k ↦ iterL A k A.qS` with `0 < p` and
     `μ + p ≤ A.N`.
   * `no_package_of_left_only_size_le_2`: complete unconditional impossibility for ALL left-only
     `TreeAut α` with `A.N ≤ 2` (regardless of `α`, `a`, `qS`, `out`).
-/

namespace FireGlobal

open Term HnfS HnfSound Univwild FireSemidec FireDecidable FireUnbounded FireTwoState
open FireTwoStateComplete
open HeadRec (apps apps_snoc steps_apps)
open ParityStack (Hd)

/-! ## Section 1: Master Rational-Certificate Theorem -/

/-- **Master Rational-Certificate Impossibility Theorem (Arbitrary `A.N`)**:
If `B : TreeAut Bool` (`0 < B.N`) is a rational recognizer that certifies eternity on `fold = 36`
pure-`S` terms (sound on all terms accepted by `B`, complete on all eternal `fold = 36` terms),
then NO `Univwild.Package` with `(A, a)` can witness pure-`S` universality.
(All 37 HNF blocks are handled automatically via `orAut pureHnfAut B`.) -/
theorem no_package_of_bot_cert_aut {α : Type} [DecidableEq α] (A : TreeAut α) (a : α)
    (B : TreeAut Bool) (hBN : 0 < B.N)
    (hBsound : ∀ u, B.obs u = true → Eternal A.obs a u)
    (hBcomp : ∀ t, PureS t → fold t = 36 → Eternal A.obs a t → ∃ K, B.obs (orb K t) = true) :
    ¬ ∃ p : Package α, p.aut = A ∧ p.a = a ∧ p.Witnesses := by
  rintro ⟨p, hA, ha, hw⟩
  let C : TreeAut Bool := orAut pureHnfAut B hBN
  have hsound : SoundCert A.obs a (Cert A a C) := by
    refine ⟨cert_semidec A a C, ?_⟩
    rintro t ⟨K, hCK, hAK⟩ hf
    rw [fire_iff] at hf
    obtain ⟨n, hn⟩ := hf
    have hCK' : pureHnfAut.obs (orb K t) = true ∨ B.obs (orb K t) = true := by
      have e : C.obs (orb K t) = (pureHnfAut.obs (orb K t) || B.obs (orb K t)) :=
        orAut_obs pureHnfAut B hBN (orb K t)
      rw [e, Bool.or_eq_true] at hCK
      exact hCK
    rcases Nat.lt_or_ge K n with hgt | hle
    · have eorb : orb n t = orb (n - K) (orb K t) := by
        rw [← orb_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
      rcases hCK' with hhnf | hB
      · have hH : IsHnf (orb K t) := ((pureHnfAut_iff _).mp hhnf).2
        have eqK : orb n t = orb K t := by rw [eorb, orb_const_of_hnf hH (n - K)]
        rw [eqK] at hn
        exact hAK K (Nat.le_refl K) hn
      · exact hBsound (orb K t) hB ((fire_iff A.obs a (orb K t)).mpr ⟨n - K, by rw [← eorb]; exact hn⟩)
    · exact hAK n hle hn
  have hcomp : ∀ t, PureS t → Eternal A.obs a t → Cert A a C t := by
    intro t ht het
    rcases Nat.decEq (fold t) 36 with hne36 | h36
    · obtain ⟨u, hs, hH⟩ := Conv.reach_frame ht
      rcases hH with hH | ⟨f₀, w₀, eu, hf₀36⟩
      · obtain ⟨K, hK⟩ := steps_to_hd ht hs
        have eK : orb K t = u := orb_of_hd hK
        have hCK : C.obs (orb K t) = true := by
          have e : C.obs (orb K t) = (pureHnfAut.obs (orb K t) || B.obs (orb K t)) :=
            orAut_obs pureHnfAut B hBN (orb K t)
          rw [e, Bool.or_eq_true]
          left
          rw [pureHnfAut_iff, eK]
          exact ⟨InfNF.steps_pure ht hs, hH⟩
        exact ⟨K, hCK, fun n _ hn => het ((fire_iff A.obs a t).mpr ⟨n, hn⟩)⟩
      · exfalso
        have hu36 : fold u = 36 := by
          rw [eu]
          exact fold_app_36 hf₀36 ((eu ▸ InfNF.steps_pure ht hs).app_inv.2)
        exact hne36 ((InfNF.steps_fold ht hs).symm.trans hu36)
    · obtain ⟨K, hBK⟩ := hBcomp t ht h36 het
      have hCK : C.obs (orb K t) = true := by
        have e : C.obs (orb K t) = (pureHnfAut.obs (orb K t) || B.obs (orb K t)) :=
          orAut_obs pureHnfAut B hBN (orb K t)
        rw [e, Bool.or_eq_true]
        exact .inr hBK
      exact ⟨K, hCK, fun n _ hn => het ((fire_iff A.obs a t).mpr ⟨n, hn⟩)⟩
  exact not_universal_of_certifiable A.obs a hsound hcomp
    ⟨p, by show p.aut.obs = A.obs; rw [hA], ha, hw⟩

/-! ## Section 2: Pure-`S` Sub-Algebra & Step-Invariance Impossibility (Arbitrary `A.N`) -/

/-- Any sub-algebra `S : Fin A.N → Prop` closed under `A.qS` and `A.app` contains `A.eval t`
for every closed pure-`S` term `t`. -/
theorem eval_mem_subalgebra {α : Type} (A : TreeAut α) (S : Fin A.N → Prop)
    (hS : S A.qS) (happ : ∀ q₁ q₂, S q₁ → S q₂ → S (A.app q₁ q₂)) :
    ∀ {t : Term}, PureS t → S (A.eval t) := by
  intro t ht
  induction t with
  | S => exact hS
  | K => exact absurd ht PureS.not_K
  | I => exact absurd ht PureS.not_I
  | app f x ihf ihx => exact happ _ _ (ihf ht.app_inv.1) (ihx ht.app_inv.2)

/-- **Unreachable Sub-Algebra Impossibility (Arbitrary `A.N`)**:
If `S : Fin A.N → Prop` is a sub-algebra containing `A.qS` and closed under `A.app` that never
emits `a` (`∀ q, S q → A.out q ≠ a`), then NO `Package` with `(A, a)` can witness universality. -/
theorem no_package_of_unreachable_subalgebra {α : Type} [DecidableEq α] (A : TreeAut α) (a : α)
    (S : Fin A.N → Prop) (hS : S A.qS) (happ : ∀ q₁ q₂, S q₁ → S q₂ → S (A.app q₁ q₂))
    (hav : ∀ q, S q → A.out q ≠ a) :
    ¬ ∃ p : Package α, p.aut = A ∧ p.a = a ∧ p.Witnesses := by
  refine no_package_of_bot_cert_aut A a pureSAut (by decide) ?_ ?_
  · intro u hu hf
    have hpu : PureS u := (pureSAut_iff u).mp hu
    rw [fire_iff] at hf
    obtain ⟨n, hn⟩ := hf
    exact hav _ (eval_mem_subalgebra A S hS happ (orb_pure hpu n)) hn
  · intro t ht _ _
    exact ⟨0, (pureSAut_iff t).mpr ht⟩

/-- **Step-Invariant Observer Impossibility (Arbitrary `A.N`)**:
If `A.obs` is invariant under pure-`S` head steps (`∀ t u, PureS t → Step t u → A.obs t = A.obs u`,
strictly generalizing `IsSModel`), then NO `Package` with `(A, a)` can witness universality. -/
theorem no_package_of_step_invariant_obs {α : Type} [DecidableEq α] (A : TreeAut α) (a : α)
    (hinv : ∀ t u, PureS t → Step t u → A.obs t = A.obs u) :
    ¬ ∃ p : Package α, p.aut = A ∧ p.a = a ∧ p.Witnesses := by
  have hsteps : ∀ {t u : Term}, PureS t → Steps t u → A.obs t = A.obs u := by
    intro t u ht hs
    induction hs with
    | refl _ => rfl
    | step s _ ih =>
      exact (hinv _ _ ht s).trans (ih (wstep_pure s.weak ht).1)
  rintro ⟨p, hA, ha, hw⟩
  have hsound : SoundCert A.obs a (Cert A a pureSAut) := by
    refine ⟨cert_semidec A a pureSAut, ?_⟩
    rintro t ⟨K, hBK, hAK⟩ hf
    rw [fire_iff] at hf
    obtain ⟨n, hn⟩ := hf
    have hpK : PureS (orb K t) := (pureSAut_iff _).mp hBK
    rcases Nat.lt_or_ge K n with hgt | hle
    · have eorb : orb n t = orb (n - K) (orb K t) := by
        rw [← orb_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
      have hobs : A.obs (orb K t) = A.obs (orb n t) := by
        rw [eorb]
        exact hsteps hpK (orb_to_steps hpK (n - K))
      rw [← hobs] at hn
      exact hAK K (Nat.le_refl K) hn
    · exact hAK n hle hn
  have hcomp : ∀ t, PureS t → Eternal A.obs a t → Cert A a pureSAut t := by
    intro t ht het
    refine ⟨0, (pureSAut_iff t).mpr ht, fun n hn => ?_⟩
    rw [Nat.le_zero.mp hn]
    exact fun h0 => het ((fire_iff A.obs a t).mpr ⟨0, h0⟩)
  exact not_universal_of_certifiable A.obs a hsound hcomp
    ⟨p, by show p.aut.obs = A.obs; rw [hA], ha, hw⟩

/-! ## Section 3: Homomorphism / Quotient Transfer (Arbitrary `A.N`) -/

/-- A pure-`S` homomorphism `φ : Fin A.N → Fin B.N` commutes with `eval` on all `PureS t`. -/
theorem eval_hom {α β : Type} (A : TreeAut α) (B : TreeAut β) (φ : Fin A.N → Fin B.N)
    (hqS : φ A.qS = B.qS) (happ : ∀ x y, φ (A.app x y) = B.app (φ x) (φ y)) :
    ∀ {t : Term}, PureS t → φ (A.eval t) = B.eval t := by
  intro t ht
  induction t with
  | S => exact hqS
  | K => exact absurd ht PureS.not_K
  | I => exact absurd ht PureS.not_I
  | app f x ihf ihx =>
    show φ (A.app (A.eval f) (A.eval x)) = B.app (B.eval f) (B.eval x)
    rw [happ, ihf ht.app_inv.1, ihx ht.app_inv.2]

/-- **Homomorphism / Quotient Transfer Theorem (Arbitrary `A.N`)**:
If `φ : Fin A.N → Fin B.N` is a pure-`S` homomorphism preserving the target letter
(`∀ q, A.out q = a ↔ B.out (φ q) = b`), then `Fire A.obs a t ↔ Fire B.obs b t` on all `PureS t`,
and impossibility for `(B, b)` transfers directly to `(A, a)`! -/
theorem fire_iff_of_hom {α β : Type} (A : TreeAut α) (B : TreeAut β) (a : α) (b : β)
    (φ : Fin A.N → Fin B.N) (hqS : φ A.qS = B.qS)
    (happ : ∀ x y, φ (A.app x y) = B.app (φ x) (φ y))
    (hout : ∀ q, A.out q = a ↔ B.out (φ q) = b) {t : Term} (ht : PureS t) :
    Fire A.obs a t ↔ Fire B.obs b t := by
  rw [fire_iff, fire_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hev := eval_hom A B φ hqS happ (orb_pure ht n)
    show B.out (B.eval (orb n t)) = b
    rw [← hev]
    exact (hout _).mp hn
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hev := eval_hom A B φ hqS happ (orb_pure ht n)
    show A.out (A.eval (orb n t)) = a
    exact (hout _).mpr (by rw [hev]; exact hn)

theorem no_package_of_hom {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : TreeAut α) (B : TreeAut β) (a : α) (b : β)
    (φ : Fin A.N → Fin B.N) (hqS : φ A.qS = B.qS)
    (happ : ∀ x y, φ (A.app x y) = B.app (φ x) (φ y))
    (hout : ∀ q, A.out q = a ↔ B.out (φ q) = b)
    (hnoB : ¬ ∃ p : Package β, p.aut = B ∧ p.a = b ∧ p.Witnesses) :
    ¬ ∃ p : Package α, p.aut = A ∧ p.a = a ∧ p.Witnesses := by
  rintro ⟨p, hA, ha, hw⟩
  apply hnoB
  refine ⟨⟨p.e, p.enc, p.pure, B, b⟩, rfl, rfl, fun inst => ?_⟩
  have h1 : Halts inst ↔ Fire p.aut.obs p.a (p.e inst) := hw inst
  have h2 : Fire A.obs a (p.e inst) ↔ Fire B.obs b (p.e inst) :=
    fire_iff_of_hom A B a b φ hqS happ hout (p.pure inst)
  rw [hA, ha] at h1
  exact h1.trans h2

/-! ## Section 4: Left-Ideal Reset Collapse (Arbitrary `A.N`) -/

/-- **Left-Ideal Reset Collapse (Auxiliary Induction)**:
For ANY `TreeAut α` of arbitrary size `A.N` and ANY left-ideal `I : Fin A.N → Prop`
(`∀ q r, I r → I (A.app q r)`), if `u = p ⬝ w` has `I (A.eval w)` and head-reduces to a
`FirstStable` frame `f₀ ⬝ w₀` with `fold f₀ = 36`, then `u` head-reduces to `f' ⬝ w'` with
`fold f' = 36` and `I (A.eval w')`. -/
theorem ideal_reset_collapses_aux {α : Type} (A : TreeAut α) (I : Fin A.N → Prop)
    (hideal : ∀ q r : Fin A.N, I r → I (A.app q r)) :
    ∀ {u v : Term}, Steps u v → PureS u →
      (∃ f₀ w₀, v = f₀ ⬝ w₀ ∧ fold f₀ = 36) →
      (∃ p w, u = p ⬝ w ∧ I (A.eval w)) →
      ∃ f' w', Steps u (f' ⬝ w') ∧ fold f' = 36 ∧ I (A.eval w') := by
  intro u v h
  induction h with
  | refl u =>
    intro _ ⟨f₀, w₀, e1, hf₀36⟩ ⟨p, w, e2, hwI⟩
    subst e1
    injection e2 with ef ew
    subst ef ew
    exact ⟨f₀, w₀, .refl _, hf₀36, hwI⟩
  | @step u u₁ v s rest ih =>
    intro hu hv ⟨p, w, eu, hwI⟩
    subst eu
    rcases Nat.decEq (fold p) 36 with hpne | hp36
    · have hu₁ : PureS u₁ := (wstep_pure s.weak hu).1
      cases s with
      | S x y _ =>
        have hyw : I (A.eval (y ⬝ w)) := hideal (A.eval y) (A.eval w) hwI
        obtain ⟨f', w', hs', hf'36, hw'I⟩ := ih hu₁ hv ⟨x ⬝ w, y ⬝ w, rfl, hyw⟩
        exact ⟨f', w', .step (.S x y w) hs', hf'36, hw'I⟩
      | K _ _ => exact absurd hu.app_inv.1.app_inv.1 PureS.not_K
      | I _ => exact absurd hu.app_inv.1 PureS.not_I
      | left _ sp =>
        obtain ⟨f', w', hs', hf'36, hw'I⟩ := ih hu₁ hv ⟨_, w, rfl, hwI⟩
        exact ⟨f', w', .step (.left _ sp) hs', hf'36, hw'I⟩
    · exact ⟨p, w, .refl _, hp36, hwI⟩

/-- **Left-Ideal Reset Collapse Theorem (Arbitrary `A.N`)**:
Every `PureS (p ⬝ w)` with `fold (p ⬝ w) = 36` and `I (A.eval w)` head-reduces to `f' ⬝ w'`
with `fold f' = 36` and `I (A.eval w')`. -/
theorem ideal_reset_collapses {α : Type} (A : TreeAut α) (I : Fin A.N → Prop)
    (hideal : ∀ q r : Fin A.N, I r → I (A.app q r)) {p w : Term}
    (hpw : PureS (p ⬝ w)) (hpw36 : fold (p ⬝ w) = 36) (hwI : I (A.eval w)) :
    ∃ f' w', Steps (p ⬝ w) (f' ⬝ w') ∧ fold f' = 36 ∧ I (A.eval w') := by
  obtain ⟨T, hsT, hT⟩ := Conv.reach_frame hpw
  rcases hT with hH | ⟨f₀, w₀, eT, hf₀36⟩
  · exact absurd ((InfNF.steps_fold hpw hsT).trans hpw36) (fold_hnf (InfNF.steps_pure hpw hsT) hH)
  · exact ideal_reset_collapses_aux A I hideal hsT hpw ⟨f₀, w₀, eT, hf₀36⟩ ⟨p, w, rfl, hwI⟩

/-- **Left-Ideal `OutConst` Corollary**: if every `r ∈ I` is right-resetting
(`∀ r, I r → ∀ q₁ q₂, A.app q₁ r = A.app q₂ r`), then `p ⬝ w` head-reduces to `f' ⬝ w'` with
`fold f' = 36` and `OutConst A [w']`! -/
theorem ideal_reset_outConst {α : Type} (A : TreeAut α) (I : Fin A.N → Prop)
    (hideal : ∀ q r : Fin A.N, I r → I (A.app q r))
    (hres : ∀ r : Fin A.N, I r → ∀ q₁ q₂ : Fin A.N, A.app q₁ r = A.app q₂ r)
    {p w : Term} (hpw : PureS (p ⬝ w)) (hpw36 : fold (p ⬝ w) = 36) (hwI : I (A.eval w)) :
    ∃ f' w', Steps (p ⬝ w) (f' ⬝ w') ∧ fold f' = 36 ∧ OutConst A [w'] := by
  obtain ⟨f', w', hs', hf'36, hw'I⟩ := ideal_reset_collapses A I hideal hpw hpw36 hwI
  exact ⟨f', w', hs', hf'36, outConst_of_mem_reset A [w'] w' List.mem_cons_self (hres _ hw'I)⟩

/-! ## Section 5: Constructive Pigeonhole & Periodic-Tail Classification for Arbitrary Left-Only `TreeAut`s -/

/-- Decidable check: does `f k` equal `f j` for some `j < k`? -/
def hasPrevMatch {N : Nat} (f : Nat → Fin N) : Nat → Nat → Bool
  | 0, _ => false
  | m + 1, k => decide (f m = f k) || hasPrevMatch f m k

theorem hasPrevMatch_true {N : Nat} (f : Nat → Fin N) :
    ∀ m k, hasPrevMatch f m k = true → ∃ i, i < m ∧ f i = f k := by
  intro m
  induction m with
  | zero => intro _ h; cases h
  | succ m ih =>
    intro k h
    simp only [hasPrevMatch, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with heq | hrest
    · exact ⟨m, Nat.lt_succ_self m, heq⟩
    · obtain ⟨i, hi, heq⟩ := ih k hrest
      exact ⟨i, Nat.lt_succ_of_lt hi, heq⟩

theorem hasPrevMatch_false {N : Nat} (f : Nat → Fin N) :
    ∀ m k, hasPrevMatch f m k = false → ∀ i, i < m → f i ≠ f k := by
  intro m
  induction m with
  | zero => intro _ _ _ hi; exfalso; omega
  | succ m ih =>
    intro k h i hi
    simp only [hasPrevMatch, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact ih k h.2 i hlt
    · exact h.1

/-- Constructive (zero `Classical.choice`!) pigeonhole on `f : Nat → Fin N`:
for any `N`, there exist `i < j ≤ N` with `f i = f j`. -/
theorem fin_pigeonhole : ∀ (N : Nat) (f : Nat → Fin N), ∃ i j, i < j ∧ j ≤ N ∧ f i = f j := by
  intro N
  induction N with
  | zero => intro f; exact Fin.elim0 (f 0)
  | succ N ih =>
    intro f
    cases hm : hasPrevMatch f (N + 1) (N + 1)
    · -- f (N + 1) is distinct from f 0, ..., f N!
      have hne : ∀ i, i < N + 1 → f i ≠ f (N + 1) := hasPrevMatch_false f (N + 1) (N + 1) hm
      -- Map Fin (N + 1) \ {f (N + 1)} into Fin N cleanly:
      let last := f (N + 1)
      let g : Nat → Fin N := fun k =>
        let y := f k
        if hlt : y.val < last.val then ⟨y.val, by have := last.isLt; omega⟩
        else if hgt : last.val < y.val then ⟨y.val - 1, by have := y.isLt; omega⟩
        else ⟨0, by
          -- Only reachable when y = last; on k ≤ N this cannot happen, and we can default to 0 if N > 0
          -- Wait: if N = 0, then f 0 = f 1 contradicts hne 0!
          have h0 := hne 0 (Nat.zero_lt_succ N)
          have h0lt := (f 0).isLt
          have h1lt := last.isLt
          have h0ne : (f 0).val ≠ last.val := fun e => h0 (Fin.ext e)
          omega⟩
      obtain ⟨i, j, hij, hjN, hge⟩ := ih g
      refine ⟨i, j, hij, Nat.le_trans hjN (Nat.le_succ N), ?_⟩
      have hi_ne : (f i).val ≠ last.val := fun e => hne i (by omega) (Fin.ext e)
      have hj_ne : (f j).val ≠ last.val := fun e => hne j (by omega) (Fin.ext e)
      have hval := congrArg Fin.val hge
      dsimp only [g] at hval
      apply Fin.ext
      rcases Nat.lt_or_ge (f i).val last.val with hi1 | hi2 <;>
      rcases Nat.lt_or_ge (f j).val last.val with hj1 | hj2
      · rw [dif_pos hi1, dif_pos hj1] at hval; exact hval
      · have hjgt : last.val < (f j).val := by omega
        rw [dif_pos hi1, dif_neg (by omega), dif_pos hjgt] at hval; dsimp only at hval; exfalso; omega
      · have higt : last.val < (f i).val := by omega
        rw [dif_neg (by omega), dif_pos higt, dif_pos hj1] at hval; dsimp only at hval; exfalso; omega
      · have higt : last.val < (f i).val := by omega
        have hjgt : last.val < (f j).val := by omega
        rw [dif_neg (by omega), dif_pos higt, dif_neg (by omega), dif_pos hjgt] at hval
        dsimp only at hval; omega
    · obtain ⟨i, hi, heq⟩ := hasPrevMatch_true f (N + 1) (N + 1) hm
      exact ⟨i, N + 1, hi, Nat.le_refl _, heq⟩

/-- **Constructive Eventual Periodicity of Every Left-Only `TreeAut` (Arbitrary `A.N`)**:
For ANY finite `TreeAut α`, `k ↦ iterL A k A.qS` is eventually periodic with preperiod `μ` and
period `p > 0` satisfying `μ + p ≤ A.N`. -/
theorem left_only_eventually_periodic {α : Type} (A : TreeAut α) :
    ∃ μ p, 0 < p ∧ μ + p ≤ A.N ∧
      ∀ k, μ ≤ k → iterL A (k + p) A.qS = iterL A k A.qS := by
  obtain ⟨i, j, hij, hjN, heq⟩ := fin_pigeonhole A.N (fun k => iterL A k A.qS)
  refine ⟨i, j - i, by omega, by omega, fun k hk => ?_⟩
  have h1 : k = i + (k - i) := by omega
  have h2 : k + (j - i) = j + (k - i) := by omega
  rw [h2, iterL_add, ← heq, ← iterL_add, ← h1]

/-- **Complete Unconditional Impossibility for ALL Left-Only `TreeAut`s with `A.N ≤ 2`**:
Every left-only `TreeAut α` with `A.N ≤ 2` has period `p ∈ {1, 2}` and therefore CANNOT witness
pure-`S` universality (regardless of `α`, `a`, `qS`, `qK`, `qI`, `out`). -/
theorem no_package_of_left_only_size_le_2 {α : Type} [DecidableEq α] (A : TreeAut α) (a : α)
    (hL : IsLeftOnly A) (hN : A.N ≤ 2) :
    ¬ ∃ p : Package α, p.aut = A ∧ p.a = a ∧ p.Witnesses := by
  obtain ⟨μ, p, hp0, hmp, hper⟩ := left_only_eventually_periodic A
  have hp12 : p = 1 ∨ p = 2 := by omega
  rcases hp12 with rfl | rfl
  · refine no_package_of_left_only_period_1 A a hL μ (fun k hk => ?_)
    have hconst : ∀ d, iterL A (μ + d) A.qS = iterL A μ A.qS := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        have hstep : iterL A (μ + d + 1) A.qS = iterL A (μ + d) A.qS := hper (μ + d) (by omega)
        exact hstep.trans ih
    have ek : k = μ + (k - μ) := by omega
    rw [ek, hconst (k - μ)]
  · exact no_package_of_left_only_period_2 A a hL μ (fun k hk => congrArg A.out (hper k hk))

end FireGlobal
