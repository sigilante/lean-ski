import Ski.SteeredLoop

/-!
# Theorem H (`W-INTRINSIC`): No Mockingbird (`K ⬝ K`) and No Church Numerals `c_n` (`n ≥ 2`) in Pure `S`

This standalone module proves two hereditary invariants (`NoKAppK` and `NoKAppKI`) of **full
(arbitrary-order) pure-`S` reduction** (`FullS` / `FullSStar`, contracting
`S ⬝ x ⬝ y ⬝ z → x ⬝ z ⬝ (y ⬝ z)` at **any** subterm position, with `K` and `I` as inert
atoms/variables).

## What is proved

1. **Full pure-`S` reduction & bridge (`FullS`, `FullSStar`, `fullS_of_step?`, `fullSStar_of_hd`)**:
   - Every head `S`-reduction `ParityStack.Hd k t u` is a `FullSStar t u`.
   - `hasK` is exact-invariant under `FullS` (`hasK_fullS`).
   - No `FullS` step can produce an atom `K` or `I`, nor can it produce `K ⬝ I` (`no_fullS_to_K`,
     `no_fullS_to_I`, `no_fullS_to_KI`).

2. **Theorem H1 — No Mockingbird (`M x = x x`) (`noKAppK_fullSStar`, `no_full_mockingbird`)**:
   Define `NoKAppK t`: no subterm `f ⬝ K` of `t` has `hasK f = true`.
   - `NoKAppK` holds for `P ⬝ K` and `P ⬝ K ⬝ I` for every `PureS P`, is preserved by every
     `FullS` step, and is inherited by every subterm.
   - Consequently, no closed pure-`S` term `P` can reduce `P ⬝ K` (or `P ⬝ K ⬝ I`) under full
     `S`-reduction to any term containing `K ⬝ K` as a subterm.

3. **Theorem H2 & H3 — No Church Numerals `c_n` for `n ≥ 2` (`noKAppKI_fullSStar`,
   `no_full_church_two`, `no_full_church_ge_two`)**:
   Define `NoKAppKI t`: no subterm `f ⬝ x` of `t` with `hasK f = true` has `x = K` or
   `x = K ⬝ I`.
   - `NoKAppKI` holds for `P ⬝ K ⬝ I` for every `PureS P`, is preserved by every `FullS` step,
     and is inherited by every subterm.
   - Define `iterK 0 x = x` and `iterK (n + 1) x = K ⬝ iterK n x`. For every `n ≥ 2`,
     `K ⬝ (K ⬝ I)` is a subterm of `iterK n I`, so no closed pure-`S` term `P` can reduce
     `P ⬝ K ⬝ I` under full `S`-reduction to any term containing `iterK n I` as a subterm.

4. **Head-reduction corollaries (`hd_no_mockingbird`, `hd_no_church_ge_two`)**:
   Direct `ParityStack.Hd` corollaries via `fullSStar_of_hd`.

5. **Exactness / Sharpness (`church_zero_witness`, `church_one_witness`)**:
   Both `c_0` (`S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S) ⬝ K ⬝ I →⁵ on I [...]`) and `c_1`
   (`S ⬝ S ⬝ S ⬝ K ⬝ I →² K ⬝ I ⬝ (S ⬝ K ⬝ I)`) exist in pure `S`, so the `n ≥ 2` threshold
   in Theorem H3 is sharp.

## What this is not

- `K` and `I` are treated as inert atoms (opaque arguments, no `K`/`I` reduction rules).
  This rules out standard Church-numeral iteration `c_n ⬝ f ⬝ x →* f^n(x)` and self-application
  `M ⬝ x →* x ⬝ x` on inert arguments, even under arbitrary-order full `S`-reduction. It does
  not by itself rule out active-data representations where `f` and `x` are active pure-`S` terms
  that cooperate during reduction, nor does it settle the decidability of closed pure-`S`
  normalization.
-/

namespace ChurchObstruction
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

/-- Every head `S`-reduction `ParityStack.Hd k t u` is a `FullSStar t u`. -/
theorem fullSStar_of_hd {k : Nat} {t u : Term} (h : Hd k t u) : FullSStar t u := by
  induction h with
  | refl _ => exact .refl _
  | step hs hS _ ih => exact .step (fullS_of_step? hs hS) ih

/-! ## Subterms, `hasK`, and non-reachability of atoms / `K ⬝ I` -/

/-- `Subterm u t` holds when `u` occurs as a subterm of `t`. -/
inductive Subterm (u : Term) : Term → Prop
  | refl : Subterm u u
  | left {f : Term} (x : Term) : Subterm u f → Subterm u (f ⬝ x)
  | right (f : Term) {x : Term} : Subterm u x → Subterm u (f ⬝ x)

theorem subterm_trans {a b c : Term} (h1 : Subterm a b) (h2 : Subterm b c) : Subterm a c := by
  induction h2 with
  | refl => exact h1
  | left x _ ih => exact .left x ih
  | right f _ ih => exact .right f ih

theorem subterm_on_head (h : Term) : ∀ l : List Term, Subterm h (on h l)
  | [] => .refl
  | a :: l => subterm_trans (.left a .refl) (subterm_on_head (h ⬝ a) l)

def hasK : Term → Bool
  | .K => true
  | .S => false
  | .I => false
  | .app f x => hasK f || hasK x

theorem hasK_of_pureS {t : Term} (h : PureS t) : hasK t = false := by
  induction h with
  | S => rfl
  | app _ _ ih1 ih2 => simp [hasK, ih1, ih2]

theorem hasK_fullS {t t' : Term} (h : FullS t t') : hasK t' = hasK t := by
  induction h with
  | redex x y z =>
    simp only [hasK, Bool.false_or]
    cases hasK x <;> cases hasK y <;> cases hasK z <;> rfl
  | appL _ _ ih => simp only [hasK, ih]
  | appR _ _ ih => simp only [hasK, ih]

theorem no_fullS_to_K {t : Term} (h : FullS t K) : False := by
  cases h

theorem no_fullS_to_I {t : Term} (h : FullS t I) : False := by
  cases h

theorem no_fullS_to_KI {t : Term} (h : FullS t (K ⬝ I)) : False := by
  cases h with
  | appL _ hf => exact no_fullS_to_K hf
  | appR _ hx => exact no_fullS_to_I hx

/-! ## Theorem H1: `NoKAppK` and No Mockingbird (`K ⬝ K`) -/

/-- `NoKAppK t`: no subterm `f ⬝ K` of `t` has `hasK f = true`. -/
def NoKAppK : Term → Prop
  | .S => True
  | .K => True
  | .I => True
  | .app f x => NoKAppK f ∧ NoKAppK x ∧ (hasK f = true → x ≠ K)

theorem noKAppK_of_pureS {t : Term} (h : PureS t) : NoKAppK t := by
  induction h with
  | S => trivial
  | app hf _ ih1 ih2 =>
    refine ⟨ih1, ih2, fun hk => ?_⟩
    rw [hasK_of_pureS hf] at hk
    cases hk

theorem noKAppK_P_K {P : Term} (hP : PureS P) : NoKAppK (P ⬝ K) := by
  refine ⟨noKAppK_of_pureS hP, trivial, fun hk => ?_⟩
  rw [hasK_of_pureS hP] at hk
  cases hk

theorem noKAppK_P_K_I {P : Term} (hP : PureS P) : NoKAppK (P ⬝ K ⬝ I) :=
  ⟨noKAppK_P_K hP, trivial, fun _ h => by cases h⟩

theorem noKAppK_fullS {t t' : Term} (hr : NoKAppK t) (hs : FullS t t') : NoKAppK t' := by
  induction hs with
  | redex x y z =>
    rcases hr with ⟨⟨⟨_, hrx, _⟩, hry, _⟩, hrz, hxyz⟩
    refine ⟨⟨hrx, hrz, fun hkx hz => hxyz (by simp [hasK, hkx]) hz⟩,
      ⟨hry, hrz, fun hky hz => hxyz (by simp [hasK, hky]) hz⟩,
      fun _ h => by cases h⟩
  | appL _ hs ih =>
    rcases hr with ⟨hrf, hrx, hfx⟩
    refine ⟨ih hrf, hrx, fun hkf' => ?_⟩
    rw [hasK_fullS hs] at hkf'
    exact hfx hkf'
  | appR _ hs ih =>
    rcases hr with ⟨hrf, hrx, hfx⟩
    refine ⟨hrf, ih hrx, fun _ hK => ?_⟩
    subst hK
    exact no_fullS_to_K hs

theorem noKAppK_fullSStar {t t' : Term} (hr : NoKAppK t) (hs : FullSStar t t') : NoKAppK t' := by
  induction hs with
  | refl _ => exact hr
  | step h1 _ ih => exact ih (noKAppK_fullS hr h1)

theorem noKAppK_subterm {u t : Term} (hr : NoKAppK t) (hs : Subterm u t) : NoKAppK u := by
  induction hs with
  | refl => exact hr
  | left _ _ ih => exact ih hr.1
  | right _ _ ih => exact ih hr.2.1

/-- **Theorem H1a (No Mockingbird `M x = x x` in Pure `S`, Full Reduction)**:
No closed pure-`S` term `P` can reduce `P ⬝ K` under full `S`-reduction to any term containing
`K ⬝ K` as a subterm. -/
theorem no_full_mockingbird {P t : Term} (hP : PureS P) (hsub : Subterm (K ⬝ K) t) :
    ¬ FullSStar (P ⬝ K) t := fun hred =>
  (noKAppK_subterm (noKAppK_fullSStar (noKAppK_P_K hP) hred) hsub).2.2 rfl rfl

/-- **Theorem H1b**: No closed pure-`S` term `P` can reduce `P ⬝ K ⬝ I` under full `S`-reduction
to any term containing `K ⬝ K` as a subterm. -/
theorem no_full_K_app_K_2arg {P t : Term} (hP : PureS P) (hsub : Subterm (K ⬝ K) t) :
    ¬ FullSStar (P ⬝ K ⬝ I) t := fun hred =>
  (noKAppK_subterm (noKAppK_fullSStar (noKAppK_P_K_I hP) hred) hsub).2.2 rfl rfl

/-! ## Theorem H2 & H3: `NoKAppKI` and No Church Numerals `c_n` (`n ≥ 2`) -/

/-- `NoKAppKI t`: no subterm `f ⬝ x` of `t` with `hasK f = true` has `x = K` or `x = K ⬝ I`. -/
def NoKAppKI : Term → Prop
  | .S => True
  | .K => True
  | .I => True
  | .app f x => NoKAppKI f ∧ NoKAppKI x ∧ (hasK f = true → x ≠ K ∧ x ≠ K ⬝ I)

theorem noKAppKI_of_pureS {t : Term} (h : PureS t) : NoKAppKI t := by
  induction h with
  | S => trivial
  | app hf _ ih1 ih2 =>
    refine ⟨ih1, ih2, fun hk => ?_⟩
    rw [hasK_of_pureS hf] at hk
    cases hk

theorem noKAppKI_P_K_I {P : Term} (hP : PureS P) : NoKAppKI (P ⬝ K ⬝ I) := by
  refine ⟨⟨noKAppKI_of_pureS hP, trivial, fun hk => ?_⟩, trivial,
    fun _ => ⟨fun h => Term.noConfusion h, fun h => Term.noConfusion h⟩⟩
  rw [hasK_of_pureS hP] at hk
  cases hk

/-- **Core Invariance Theorem**: `NoKAppKI` is preserved by every full `S`-contraction `FullS`. -/
theorem noKAppKI_fullS {t t' : Term} (hr : NoKAppKI t) (hs : FullS t t') : NoKAppKI t' := by
  induction hs with
  | redex x y z =>
    rcases hr with ⟨⟨⟨_, hrx, _⟩, hry, hxy⟩, hrz, hxyz⟩
    have hxz : hasK x = true → z ≠ K ∧ z ≠ K ⬝ I := fun hkx =>
      hxyz (by simp [hasK, hkx])
    have hyz : hasK y = true → z ≠ K ∧ z ≠ K ⬝ I := fun hky =>
      hxyz (by simp [hasK, hky])
    refine ⟨⟨hrx, hrz, hxz⟩, ⟨hry, hrz, hyz⟩,
      fun hkxz => ⟨fun h => Term.noConfusion h, fun hyz_eq => ?_⟩⟩
    injection hyz_eq with hyK hzI
    subst hyK; subst hzI
    simp only [hasK, Bool.or_false] at hkxz
    exact (hxy (by simp [hasK, hkxz])).1 rfl
  | appL _ hs ih =>
    rcases hr with ⟨hrf, hrx, hfx⟩
    refine ⟨ih hrf, hrx, fun hkf' => ?_⟩
    rw [hasK_fullS hs] at hkf'
    exact hfx hkf'
  | appR _ hs ih =>
    rcases hr with ⟨hrf, hrx, _⟩
    refine ⟨hrf, ih hrx, fun _ => ⟨fun hK => ?_, fun hKI => ?_⟩⟩
    · subst hK; exact no_fullS_to_K hs
    · subst hKI; exact no_fullS_to_KI hs

theorem noKAppKI_fullSStar {t t' : Term} (hr : NoKAppKI t) (hs : FullSStar t t') :
    NoKAppKI t' := by
  induction hs with
  | refl _ => exact hr
  | step h1 _ ih => exact ih (noKAppKI_fullS hr h1)

theorem noKAppKI_subterm {u t : Term} (hr : NoKAppKI t) (hs : Subterm u t) : NoKAppKI u := by
  induction hs with
  | refl => exact hr
  | left _ _ ih => exact ih hr.1
  | right _ _ ih => exact ih hr.2.1

/-- **Theorem H2 (No Church Numeral `c_2` in Pure `S`, Full Reduction)**:
No closed pure-`S` term `P` can reduce `P ⬝ K ⬝ I` under full `S`-reduction to any term
containing `K ⬝ (K ⬝ I)` as a subterm. -/
theorem no_full_church_two {P t : Term} (hP : PureS P) (hsub : Subterm (K ⬝ (K ⬝ I)) t) :
    ¬ FullSStar (P ⬝ K ⬝ I) t := fun hred =>
  (noKAppKI_subterm (noKAppKI_fullSStar (noKAppKI_P_K_I hP) hred) hsub).2.2 rfl |>.2 rfl

/-- `iterK n x` is `K^n(x) = K ⬝ (K ⬝ ... ⬝ x)`. -/
def iterK : Nat → Term → Term
  | 0, x => x
  | n + 1, x => K ⬝ iterK n x

theorem subterm_c2_iterK : ∀ n : Nat, Subterm (K ⬝ (K ⬝ I)) (iterK (n + 2) I)
  | 0 => .refl
  | n + 1 => .right K (subterm_c2_iterK n)

/-- **Theorem H3 (No Church Numeral `c_n` for Any `n ≥ 2` in Pure `S`, Full Reduction)**:
For every `n ≥ 2`, no closed pure-`S` term `P` can reduce `P ⬝ K ⬝ I` under full `S`-reduction
to any term containing `K^n(I)` (`iterK n I`) as a subterm. -/
theorem no_full_church_ge_two {n : Nat} {P t : Term} (hP : PureS P)
    (hsub : Subterm (iterK (n + 2) I) t) :
    ¬ FullSStar (P ⬝ K ⬝ I) t :=
  no_full_church_two hP (subterm_trans (subterm_c2_iterK n) hsub)

/-! ## Theorem H4: Head-Reduction Corollaries -/

theorem hd_no_mockingbird {k : Nat} {P : Term} {l : List Term} (hP : PureS P) :
    ¬ Hd k (P ⬝ K) (on (K ⬝ K) l) := fun h =>
  no_full_mockingbird hP (subterm_on_head (K ⬝ K) l) (fullSStar_of_hd h)

theorem hd_no_church_ge_two {k n : Nat} {P : Term} {l : List Term} (hP : PureS P) :
    ¬ Hd k (P ⬝ K ⬝ I) (on (iterK (n + 2) I) l) := fun h =>
  no_full_church_ge_two hP (subterm_on_head (iterK (n + 2) I) l) (fullSStar_of_hd h)

/-! ## Sharpness Witnesses: `c_0` and `c_1` Exist in Pure `S` -/

/-- `c_0 := S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S)` reduces `c_0 ⬝ K ⬝ I` to `on I l` in 5 head steps. -/
theorem church_zero_witness :
    ∃ l : List Term, Hd 5 (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S) ⬝ K ⬝ I) (on I l) :=
  ⟨[_, _, _], .of_runH rfl⟩

/-- `c_1 := S ⬝ S ⬝ S` reduces `c_1 ⬝ K ⬝ I` to `K ⬝ I ⬝ (S ⬝ K ⬝ I)` in 2 head steps. -/
theorem church_one_witness :
    Hd 2 (S ⬝ S ⬝ S ⬝ K ⬝ I) (K ⬝ I ⬝ (S ⬝ K ⬝ I)) :=
  .of_runH rfl

end ChurchObstruction
