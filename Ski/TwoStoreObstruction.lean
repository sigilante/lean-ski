import Ski.SteeredLoop

/-!
# Theorem G (`W-INTRINSIC`): Full-Reduction `RightK` Obstruction for Two-Store Pure `S`

This standalone module proves a hereditary invariant (`RightK`) of **full (arbitrary-order)
pure-`S` reduction** (`FullS` / `FullSStar`, contracting `S ⬝ x ⬝ y ⬝ z → x ⬝ z ⬝ (y ⬝ z)` at
**any** subterm position, with `K` and `I` as inert atoms/variables).

## What is proved

1. **`RightK` invariant (`rightK_fullS`, `rightK_fullSStar`, `rightK_subterm`)**:
   Define `RightK t` recursively: for every application `f ⬝ x` in `t`, if `f` contains `K`
   (`hasK f = true`), then `x` either contains `K` (`hasK x = true`) or is built purely from `I`
   (`pureI x = true`, containing zero `S` atoms).
   - `hasK` is exact-invariant under full `S`-reduction (`hasK_fullS`).
   - `RightK` holds for `P ⬝ K ⬝ I` and `P ⬝ g ⬝ K ⬝ I` for all `PureS P`, `PureS g`.
   - `RightK` is preserved by every full `S`-contraction (`rightK_fullS`) and inherited by
     every subterm (`rightK_subterm`).
   - Every head `S`-reduction `ParityStack.Hd n t u` is a `FullSStar t u` (`fullSStar_of_hd`).

2. **Theorem G1 (`rightK_app_forbids`)**:
   In any reduct `t` of a `RightK` term, no subterm `f ⬝ x` can have `hasK f = true`,
   `hasK x = false`, and `hasS x = true`.

3. **Theorem G2 (`no_full_2arg_pureS_B`)**:
   No closed pure-`S` term `P` can reduce `P ⬝ K ⬝ I` under **full** `S`-reduction to any term
   containing `K ⬝ M` as a subterm where `hasK M = false` and `hasS M = true` (in particular,
   `M = g ⬝ I` for any `PureS g`).

4. **Theorem G3 (`no_full_cross_store_hl`, `no_full_cross_store_ss`)**:
   Modeling two independent stores as inert atoms `(K, I)`, no closed pure-`S` term `P` can
   reduce `P ⬝ K ⬝ I` under **full** `S`-reduction to any term containing either
   `S ⬝ (T3 ⬝ K) ⬝ M` (an `hl`-pair keeping Store 1 uncontaminated while applying an `S`-term
   to Store 2) or `S ⬝ (S ⬝ S ⬝ K) ⬝ M` (the `S(S S ·)` pair builder) as a subterm, for any
   `K`-free `S`-containing `M`.

5. **Theorem G4 (`no_full_B_prime`, `no_full_R_combinator`)**:
   For any `PureS P` and `PureS g`, `P ⬝ g ⬝ K ⬝ I` cannot reduce under full `S`-reduction to
   any term containing `K ⬝ (g ⬝ I)` (reverse composition `B'`) or `K ⬝ I ⬝ g` (Robin `R`).

6. **Sharpness (`rightK_contaminated_witness`)**:
   The `hasK M = false` hypothesis in Theorem G2 is sharp: `S ⬝ (S ⬝ S) ⬝ S ⬝ K ⬝ I` head-reduces
   in 4 steps to `K ⬝ (K ⬝ (S ⬝ K) ⬝ I) ⬝ (I ⬝ (K ⬝ (S ⬝ K) ⬝ I))`, where `M = K ⬝ (S ⬝ K) ⬝ I`
   is transformed by `S` precisely because it is contaminated with `K`.

## What this is not

- This module treats `K` and `I` as inert atoms (opaque stores/variables, no `K`/`I` reduction
  rules). It does not rule out active-store architectures where *both* stores are active pure-`S`
  terms that reduce each other without keeping an opaque store uncontaminated (e.g. `LastingPair`
  contaminating `re` with the old pair `h`), nor does it settle the decidability of closed
  pure-`S` normalization.
-/

namespace TwoStoreObstruction
open Term HnfS
open ParityReader (hdS)
open ParityStack (Hd)
open SteeredLoop (on)

/-! ## Full pure-`S` reduction (arbitrary-order, `K` and `I` inert) -/

/-- One pure-`S` contraction `S ⬝ x ⬝ y ⬝ z → x ⬝ z ⬝ (y ⬝ z)` at any subterm position. -/
inductive FullS : Term → Term → Prop
  | redex (x y z : Term) : FullS (S ⬝ x ⬝ y ⬝ z) (x ⬝ z ⬝ (y ⬝ z))
  | appL {f f' : Term} (x : Term) : FullS f f' → FullS (f ⬝ x) (f' ⬝ x)
  | appR (f : Term) {x x' : Term} : FullS x x' → FullS (f ⬝ x) (f ⬝ x')

/-- Reflexive-transitive closure of `FullS`. -/
inductive FullSStar : Term → Term → Prop
  | refl (t : Term) : FullSStar t t
  | step {t u v : Term} : FullS t u → FullSStar u v → FullSStar t v

theorem FullSStar.single {t u : Term} (h : FullS t u) : FullSStar t u :=
  .step h (.refl u)

theorem FullSStar.trans {t u v : Term} (h1 : FullSStar t u) (h2 : FullSStar u v) :
    FullSStar t v := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

theorem fullS_on {t u : Term} (h : FullS t u) : ∀ l : List Term, FullS (on t l) (on u l)
  | [] => h
  | a :: l => fullS_on (.appL a h) l

/-- Every `S`-headed step `Term.step? t = some u` (with `hdS t = true`) is a `FullS` step. -/
theorem fullS_of_step? : ∀ {t u : Term}, step? t = some u → hdS t = true → FullS t u
  | .S, _, h, _ => by cases h
  | .K, _, h, _ => by cases h
  | .I, _, h, _ => by cases h
  | .app f x, u, h, hS => by
    have hfS : hdS f = true := hS
    simp only [step?] at h
    cases hs : step? f with
    | some f' =>
      rw [hs] at h
      injection h with hu
      subst hu
      exact .appL x (fullS_of_step? hs hfS)
    | none =>
      rw [hs] at h
      cases f with
      | S => cases h
      | K => cases hfS
      | I => cases hfS
      | app f1 f2 =>
        cases f1 with
        | S => cases h
        | K => cases hfS
        | I => cases hfS
        | app f11 f12 =>
          cases f11 with
          | S =>
            injection h with hu
            subst hu
            exact .redex f12 f2 x
          | K => cases hfS
          | I => cases hfS
          | app _ _ => cases h

/-- Every head `S`-reduction `ParityStack.Hd n t u` is a `FullSStar t u`. -/
theorem fullSStar_of_hd {n : Nat} {t u : Term} (h : Hd n t u) : FullSStar t u := by
  induction h with
  | refl _ => exact .refl _
  | step hs hS _ ih => exact .step (fullS_of_step? hs hS) ih

/-! ## Subterms and atom predicates -/

/-- `Subterm u t` holds when `u` occurs as a subterm of `t`. -/
inductive Subterm (u : Term) : Term → Prop
  | refl : Subterm u u
  | left {f : Term} (x : Term) : Subterm u f → Subterm u (f ⬝ x)
  | right (f : Term) {x : Term} : Subterm u x → Subterm u (f ⬝ x)

theorem subterm_on_head (h : Term) : ∀ l : List Term, Subterm h (on h l)
  | [] => .refl
  | a :: l => by
    have ih := subterm_on_head (h ⬝ a) l
    exact subterm_trans (.left a .refl) ih
where
  subterm_trans {a b c : Term} (h1 : Subterm a b) (h2 : Subterm b c) : Subterm a c := by
    induction h2 with
    | refl => exact h1
    | left x _ ih => exact .left x ih
    | right f _ ih => exact .right f ih

def hasK : Term → Bool
  | .K => true
  | .S => false
  | .I => false
  | .app f x => hasK f || hasK x

def hasS : Term → Bool
  | .S => true
  | .K => false
  | .I => false
  | .app f x => hasS f || hasS x

def pureI : Term → Bool
  | .I => true
  | .S => false
  | .K => false
  | .app f x => pureI f && pureI x

theorem hasK_of_pureS {t : Term} (h : PureS t) : hasK t = false := by
  induction h with
  | S => rfl
  | app _ _ ih1 ih2 => simp [hasK, ih1, ih2]

theorem hasS_of_pureS {t : Term} (h : PureS t) : hasS t = true := by
  induction h with
  | S => rfl
  | app _ _ ih1 _ => simp [hasS, ih1]

theorem hasS_false_of_pureI : ∀ {t : Term}, pureI t = true → hasS t = false
  | .I, _ => rfl
  | .S, h => by cases h
  | .K, h => by cases h
  | .app f x, h => by
    simp only [pureI, Bool.and_eq_true] at h
    simp only [hasS, hasS_false_of_pureI h.1, hasS_false_of_pureI h.2, Bool.or_self]

theorem hasK_fullS {t t' : Term} (h : FullS t t') : hasK t' = hasK t := by
  induction h with
  | redex x y z =>
    simp only [hasK, Bool.false_or]
    cases hasK x <;> cases hasK y <;> cases hasK z <;> rfl
  | appL x _ ih => simp only [hasK, ih]
  | appR f _ ih => simp only [hasK, ih]

theorem no_fullS_of_pureI {t t' : Term} (hp : pureI t = true) (h : FullS t t') : False := by
  induction h with
  | redex x y z =>
    simp only [pureI, Bool.false_and] at hp
    cases hp
  | appL x _ ih =>
    simp only [pureI, Bool.and_eq_true] at hp
    exact ih hp.1
  | appR f _ ih =>
    simp only [pureI, Bool.and_eq_true] at hp
    exact ih hp.2

/-! ## The hereditary `RightK` invariant -/

/-- `RightK t`: for every application `f ⬝ x` inside `t`, if `f` contains `K`, then `x` either
contains `K` or is built purely from `I` (`pureI x = true`, zero `S` atoms). -/
def RightK : Term → Prop
  | .S => True
  | .K => True
  | .I => True
  | .app f x => RightK f ∧ RightK x ∧ (hasK f = true → hasK x = true ∨ pureI x = true)

theorem rightK_of_pureS {t : Term} (h : PureS t) : RightK t := by
  induction h with
  | S => trivial
  | app hf _ ih1 ih2 =>
    refine ⟨ih1, ih2, fun hkf => ?_⟩
    rw [hasK_of_pureS hf] at hkf
    cases hkf

theorem rightK_P_K_I {P : Term} (hP : PureS P) : RightK (P ⬝ K ⬝ I) := by
  refine ⟨⟨rightK_of_pureS hP, trivial, fun hk => ?_⟩, trivial, fun _ => Or.inr rfl⟩
  rw [hasK_of_pureS hP] at hk
  cases hk

theorem rightK_P_g_K_I {P g : Term} (hP : PureS P) (hg : PureS g) :
    RightK (P ⬝ g ⬝ K ⬝ I) := by
  have hPg : PureS (P ⬝ g) := .app hP hg
  exact rightK_P_K_I hPg

/-- **Core Invariance Theorem**: `RightK` is preserved by every full `S`-contraction `FullS`. -/
theorem rightK_fullS {t t' : Term} (hr : RightK t) (hs : FullS t t') : RightK t' := by
  induction hs with
  | redex x y z =>
    rcases hr with ⟨⟨⟨_, hrx, _⟩, hry, hxy⟩, hrz, hxyz⟩
    have hxz : hasK x = true → hasK z = true ∨ pureI z = true := fun hkx =>
      hxyz (by simp [hasK, hkx])
    have hyz : hasK y = true → hasK z = true ∨ pureI z = true := fun hky =>
      hxyz (by simp [hasK, hky])
    refine ⟨⟨hrx, hrz, hxz⟩, ⟨hry, hrz, hyz⟩, fun hkxz => ?_⟩
    simp only [hasK, Bool.or_eq_true] at hkxz
    rcases hkxz with hkx | hkz
    · rcases hxy (by simp [hasK, hkx]) with hky | hpy
      · exact Or.inl (by simp [hasK, hky])
      · rcases hxz hkx with hkz | hpz
        · exact Or.inl (by simp [hasK, hkz])
        · exact Or.inr (by simp [pureI, hpy, hpz])
    · exact Or.inl (by simp [hasK, hkz])
  | appL x hs ih =>
    rcases hr with ⟨hrf, hrx, hfx⟩
    refine ⟨ih hrf, hrx, fun hkf' => ?_⟩
    rw [hasK_fullS hs] at hkf'
    exact hfx hkf'
  | appR f hs ih =>
    rcases hr with ⟨hrf, hrx, hfx⟩
    refine ⟨hrf, ih hrx, fun hkf => ?_⟩
    rcases hfx hkf with hkx | hpx
    · exact Or.inl (by rw [hasK_fullS hs]; exact hkx)
    · exact (no_fullS_of_pureI hpx hs).elim

theorem rightK_fullSStar {t t' : Term} (hr : RightK t) (hs : FullSStar t t') : RightK t' := by
  induction hs with
  | refl _ => exact hr
  | step h1 _ ih => exact ih (rightK_fullS hr h1)

theorem rightK_subterm {u t : Term} (hr : RightK t) (hs : Subterm u t) : RightK u := by
  induction hs with
  | refl => exact hr
  | left _ _ ih => exact ih hr.1
  | right _ _ ih => exact ih hr.2.1

/-! ## Theorem G1–G5: Full-Reduction Obstructions -/

/-- **Theorem G1**: Inside any `RightK` term `t`, no subterm `f ⬝ x` can have
`hasK f = true`, `hasK x = false`, and `hasS x = true`. -/
theorem rightK_app_forbids {f x t : Term} (hr : RightK t) (hs : Subterm (f ⬝ x) t)
    (hkf : hasK f = true) (hkx : hasK x = false) (hsx : hasS x = true) : False := by
  have hfx := rightK_subterm hr hs
  rcases hfx.2.2 hkf with hkx' | hpx
  · rw [hkx] at hkx'; cases hkx'
  · have hsf := hasS_false_of_pureI hpx
    rw [hsx] at hsf; cases hsf

/-- **Theorem G2 (No 2-Arg Pure-`S` Argument Transformer Under an Inert Head, Full Reduction)**:
No closed pure-`S` term `P` can reduce `P ⬝ K ⬝ I` under full `S`-reduction to any term
containing `K ⬝ M` as a subterm where `hasK M = false` and `hasS M = true` (e.g., `M = g ⬝ I`
for any `PureS g`). -/
theorem no_full_2arg_pureS_B {P M t : Term} (hP : PureS P)
    (hMk : hasK M = false) (hMs : hasS M = true) (hsub : Subterm (K ⬝ M) t) :
    ¬ FullSStar (P ⬝ K ⬝ I) t := fun hred =>
  rightK_app_forbids (rightK_fullSStar (rightK_P_K_I hP) hred) hsub rfl hMk hMs

/-- Standard `T3` tower `S ⬝ (S ⬝ (S ⬝ S))` and `hl y x = S ⬝ (T3 ⬝ y) ⬝ x`. -/
def T3 : Term := S ⬝ (S ⬝ (S ⬝ S))
def hl (y x : Term) : Term := S ⬝ (T3 ⬝ y) ⬝ x

/-- **Theorem G3a (No Full-Reduction Cross-Store `hl` Pair Update)**:
No closed pure-`S` term `P` can reduce `P ⬝ K ⬝ I` under full `S`-reduction to any term
containing `hl K M` (`S ⬝ (T3 ⬝ K) ⬝ M`) as a subterm for any `K`-free `S`-containing `M`. -/
theorem no_full_cross_store_hl {P M t : Term} (hP : PureS P)
    (hMk : hasK M = false) (hMs : hasS M = true) (hsub : Subterm (hl K M) t) :
    ¬ FullSStar (P ⬝ K ⬝ I) t := fun hred =>
  rightK_app_forbids (rightK_fullSStar (rightK_P_K_I hP) hred) hsub rfl hMk hMs

/-- **Theorem G3b (No Full-Reduction Cross-Store `S (S S K) M` Pair Update)**:
No closed pure-`S` term `P` can reduce `P ⬝ K ⬝ I` under full `S`-reduction to any term
containing `S ⬝ (S ⬝ S ⬝ K) ⬝ M` as a subterm for any `K`-free `S`-containing `M`. -/
theorem no_full_cross_store_ss {P M t : Term} (hP : PureS P)
    (hMk : hasK M = false) (hMs : hasS M = true) (hsub : Subterm (S ⬝ (S ⬝ S ⬝ K) ⬝ M) t) :
    ¬ FullSStar (P ⬝ K ⬝ I) t := fun hred =>
  rightK_app_forbids (rightK_fullSStar (rightK_P_K_I hP) hred) hsub rfl hMk hMs

/-- **Theorem G4a (No Full-Reduction `B'` Combinator)**:
For any `PureS P` and `PureS g`, `P ⬝ g ⬝ K ⬝ I` cannot reduce under full `S`-reduction to
any term containing `K ⬝ (g ⬝ I)` as a subterm. -/
theorem no_full_B_prime {P g t : Term} (hP : PureS P) (hg : PureS g)
    (hsub : Subterm (K ⬝ (g ⬝ I)) t) :
    ¬ FullSStar (P ⬝ g ⬝ K ⬝ I) t := fun hred =>
  rightK_app_forbids (rightK_fullSStar (rightK_P_g_K_I hP hg) hred) hsub rfl
    (by simp [hasK, hasK_of_pureS hg]) (by simp [hasS, hasS_of_pureS hg])

/-- **Theorem G4b (No Full-Reduction Robin `R` Combinator)**:
For any `PureS P` and `PureS g`, `P ⬝ g ⬝ K ⬝ I` cannot reduce under full `S`-reduction to
any term containing `K ⬝ I ⬝ g` as a subterm. -/
theorem no_full_R_combinator {P g t : Term} (hP : PureS P) (hg : PureS g)
    (hsub : Subterm (K ⬝ I ⬝ g) t) :
    ¬ FullSStar (P ⬝ g ⬝ K ⬝ I) t := fun hred =>
  rightK_app_forbids (rightK_fullSStar (rightK_P_g_K_I hP hg) hred) hsub rfl
    (hasK_of_pureS hg) (hasS_of_pureS hg)

/-- **Theorem G5a (Head-Reduction Corollary for `no_full_2arg_pureS_B`)**: -/
theorem hd_no_2arg_pureS_B {n : Nat} {P M : Term} {l : List Term} (hP : PureS P)
    (hMk : hasK M = false) (hMs : hasS M = true) :
    ¬ Hd n (P ⬝ K ⬝ I) (on (K ⬝ M) l) := fun h =>
  no_full_2arg_pureS_B hP hMk hMs (subterm_on_head (K ⬝ M) l) (fullSStar_of_hd h)

/-- **Theorem G5b (Head-Reduction Corollary for `no_full_cross_store_hl`)**: -/
theorem hd_no_cross_store_hl {n : Nat} {P G M : Term} {l : List Term} (hP : PureS P)
    (hMk : hasK M = false) (hMs : hasS M = true) :
    ¬ Hd n (P ⬝ K ⬝ I) (on (G ⬝ hl K M) l) := fun h =>
  no_full_cross_store_hl hP hMk hMs
    (subterm_on_head.subterm_trans (.right G .refl) (subterm_on_head (G ⬝ hl K M) l))
    (fullSStar_of_hd h)

/-! ## Positive Sharpness Witness -/

/-- **Sharpness of `hasK M = false` in Theorem G2**:
`S ⬝ (S ⬝ S) ⬝ S ⬝ K ⬝ I` head-reduces in 4 steps to `K ⬝ M ⬝ (I ⬝ M)` where
`M = K ⬝ (S ⬝ K) ⬝ I` has `hasS M = true` and `hasK M = true`. Contamination with `K`
is therefore the *only* escape in 2-argument pure-`S` reduction. -/
theorem rightK_contaminated_witness :
    Hd 4 (S ⬝ (S ⬝ S) ⬝ S ⬝ K ⬝ I)
      (K ⬝ (K ⬝ (S ⬝ K) ⬝ I) ⬝ (I ⬝ (K ⬝ (S ⬝ K) ⬝ I))) :=
  .of_runH rfl

end TwoStoreObstruction
