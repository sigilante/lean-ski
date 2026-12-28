import Ski.HelperComplete
import Ski.CubeInterior

/-!
# Which helpers does each basis define?

For a basis containing `S` and each of the six helpers `B`, `C`, `W`, `T`, `I`, `J`, definability
by reduction (`DefB`, …, `DefJ`, bundled as `Def`) is decided by a Boolean function `pos` of the
helper and the six membership bits: `def_iff`.  A second function `neg` collects the negative
lemmas; `table_complete` checks that exactly one of `pos`, `neg` holds in each of the 384 cases,
and `table_counts` gives the counts (78 of the 192 cells with the helper outside the set are
definable; 21 of the 64 sets define no helper outside themselves).  `Def .S` is `True`.

Constructions new here:
* `W_sc`: `W = C (S (C C) (C C))` from `S` and `C`;
* `J_of`: `J` from `S`, `B` and a term behaving as `C`;
* `R_tj`, `C_tj`, `Q_tj`, `B_tj`: `C` and `B` from `T` and `J`, without `I`;
* `G_tj`, `W_tj`, `S_tj`: `W` and `S` from `T` and `J` alone;
* `B_of`: `B` from `I` and a term behaving as `J` (Rosser's derivation, generic).

Negative results new here:
* `no_pred_C`, `no_pred_B`, `no_pred_W`: targets that no term steps to (`eq_of_no_pred`);
* `lastZ_step`: an invariant on the last argument, for bases inside `{S, W, T, I}`;
* `no_J_without_BJ`: a basis with neither `B` nor `J` does not define `J`.
The negative results are at fixed distinct variables, except `no_J_without_BJ`, which refutes
`DefJ` (all argument terms) and uses it at compound arguments.
-/

namespace HelperTable
open WeakBases HelperComplete CubeInterior

def DefT (bs : Basis) : Prop :=
  ∃ F, InBasis bs F ∧ ∀ x y, BSteps bs (F ⋄ x ⋄ y) (y ⋄ x)

def DefJ (bs : Basis) : Prop :=
  ∃ F, InBasis bs F ∧ ∀ x y z w, BSteps bs (F ⋄ x ⋄ y ⋄ z ⋄ w) ((x ⋄ y) ⋄ ((x ⋄ w) ⋄ z))

theorem defJ_mono {bs bs' : Basis} (h : Sub bs bs') : DefJ bs → DefJ bs'
  | ⟨F, hF, hs⟩ => ⟨F, inBasis_mono h hF, fun x y z w => bsteps_mono h (hs x y z w)⟩

/-! ## `J` from `S`, `B` and any term that behaves as `C` -/

/-- `J_of c = S (B c (B (B B) (B B))) c`. -/
def J_of (c : BTerm) : BTerm :=
  cS ⋄ (cB ⋄ c ⋄ (cB ⋄ (cB ⋄ cB) ⋄ (cB ⋄ cB))) ⋄ c

theorem J_of_inBasis {bs : Basis} (hS : bs .S = true) (hB : bs .B = true) {c : BTerm}
    (hc : InBasis bs c) : InBasis bs (J_of c) :=
  ⟨⟨hS, ⟨⟨hB, hc⟩, ⟨⟨hB, ⟨hB, hB⟩⟩, ⟨hB, hB⟩⟩⟩⟩, hc⟩

/-- If `c x y z ↠ x z y`, then `J_of c x y z w ↠ x y (x w z)`. -/
theorem J_of_spec {bs : Basis} (hS : bs .S = true) (hB : bs .B = true) {c : BTerm}
    (hc : ∀ x y z, BSteps bs (c ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ y)) (x y z w : BTerm) :
    BSteps bs (J_of c ⋄ x ⋄ y ⋄ z ⋄ w) ((x ⋄ y) ⋄ ((x ⋄ w) ⋄ z)) := by
  -- J_of c x → B c G x (c x) → c (G x) (c x), with G = B (B B) (B B)
  have h1 : BSteps bs (J_of c ⋄ x) (c ⋄ (cB ⋄ (cB ⋄ cB) ⋄ (cB ⋄ cB) ⋄ x) ⋄ (c ⋄ x)) :=
    .step (.S _ c x hS) (.step (.appL (c ⋄ x) (.B c _ x hB)) (.refl _))
  -- c (G x) (c x) y → G x y (c x)
  have h2 := hc (cB ⋄ (cB ⋄ cB) ⋄ (cB ⋄ cB) ⋄ x) (c ⋄ x) y
  -- G x y → B B (B B x) y → B (B B x y) → B (B (x y))
  have h3 : BSteps bs (cB ⋄ (cB ⋄ cB) ⋄ (cB ⋄ cB) ⋄ x ⋄ y) (cB ⋄ (cB ⋄ (x ⋄ y))) :=
    .step (.appL y (.B (cB ⋄ cB) (cB ⋄ cB) x hB))
      (.step (.B cB (cB ⋄ cB ⋄ x) y hB)
        (.step (.appR cB (.B cB x y hB)) (.refl _)))
  -- B (B (x y)) (c x) z → B (x y) (c x z);  B (x y) (c x z) w → x y (c x z w) ↠ x y (x w z)
  have h4 : BSteps bs (cB ⋄ (cB ⋄ (x ⋄ y)) ⋄ (c ⋄ x) ⋄ z ⋄ w) ((x ⋄ y) ⋄ ((x ⋄ w) ⋄ z)) :=
    .step (.appL w (.B (cB ⋄ (x ⋄ y)) (c ⋄ x) z hB))
      (.step (.B (x ⋄ y) (c ⋄ x ⋄ z) w hB) (BSteps.appR (x ⋄ y) (hc x z w)))
  exact ((BSteps.appL w (BSteps.appL z (BSteps.appL y h1))).trans
    ((BSteps.appL w (BSteps.appL z h2)).trans
      ((BSteps.appL w (BSteps.appL z (BSteps.appL (c ⋄ x) h3))).trans h4)))

/-! ## `B` from `I` and any term that behaves as `J` (Rosser's derivation) -/

section Rosser
variable {bs : Basis} (j : BTerm)

def T_of : BTerm := j ⋄ cI ⋄ cI
def Q_of : BTerm := j ⋄ cI
def R_of : BTerm := j ⋄ T_of j
def C_of : BTerm := R_of j ⋄ R_of j ⋄ R_of j
def B_of : BTerm := C_of j ⋄ (Q_of j ⋄ C_of j) ⋄ Q_of j

theorem B_of_inBasis (hI : bs .I = true) (hj : InBasis bs j) : InBasis bs (B_of j) :=
  have hT : InBasis bs (T_of j) := ⟨⟨hj, hI⟩, hI⟩
  have hQ : InBasis bs (Q_of j) := ⟨hj, hI⟩
  have hR : InBasis bs (R_of j) := ⟨hj, hT⟩
  have hC : InBasis bs (C_of j) := ⟨⟨hR, hR⟩, hR⟩
  ⟨⟨hC, ⟨hQ, hC⟩⟩, hQ⟩

variable (hI : bs .I = true)
  (hj : ∀ x y z w, BSteps bs (j ⋄ x ⋄ y ⋄ z ⋄ w) ((x ⋄ y) ⋄ ((x ⋄ w) ⋄ z)))
include hI hj

theorem T_of_spec (x y : BTerm) : BSteps bs (T_of j ⋄ x ⋄ y) (y ⋄ x) :=
  (hj cI cI x y).trans
    (.step (.appL ((cI ⋄ y) ⋄ x) (.I cI hI))
      (.step (.I ((cI ⋄ y) ⋄ x) hI)
        (.step (.appL x (.I y hI)) (.refl _))))

theorem Q_of_spec (x y z : BTerm) : BSteps bs (Q_of j ⋄ x ⋄ y ⋄ z) (x ⋄ (z ⋄ y)) :=
  (hj cI x y z).trans
    (.step (.appL ((cI ⋄ z) ⋄ y) (.I x hI))
      (.step (.appR x (.appL y (.I z hI))) (.refl _)))

theorem R_of_spec (x y z : BTerm) : BSteps bs (R_of j ⋄ x ⋄ y ⋄ z) ((y ⋄ z) ⋄ x) :=
  (hj (T_of j) x y z).trans
    ((BSteps.appR (T_of j ⋄ x) (T_of_spec j hI hj z y)).trans (T_of_spec j hI hj x (y ⋄ z)))

theorem C_of_spec (x y z : BTerm) : BSteps bs (C_of j ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ y) :=
  ((BSteps.appL z (BSteps.appL y (R_of_spec j hI hj (R_of j) (R_of j) x))).trans
    (BSteps.appL z (R_of_spec j hI hj x (R_of j) y))).trans
      (R_of_spec j hI hj y x z)

theorem B_of_spec (x y z : BTerm) : BSteps bs (B_of j ⋄ x ⋄ y ⋄ z) (x ⋄ (y ⋄ z)) :=
  ((BSteps.appL z (BSteps.appL y (C_of_spec j hI hj (Q_of j ⋄ C_of j) (Q_of j) x))).trans
    (BSteps.appL z (BSteps.appL y (Q_of_spec j hI hj (C_of j) x (Q_of j))))).trans
      ((C_of_spec j hI hj (Q_of j ⋄ x) y z).trans (Q_of_spec j hI hj x z y))

end Rosser

/-- With `I`, a basis that defines `J` defines `B`. -/
theorem defB_of_defJ {bs : Basis} (hI : bs .I = true) : DefJ bs → DefB bs
  | ⟨F, hF, hs⟩ => ⟨B_of F, B_of_inBasis F hI hF, B_of_spec F hI hs⟩

/-- The basis `bs` with `I` added. -/
def addI (bs : Basis) : Basis := fun c => match c with | .I => true | c => bs c

theorem sub_addI (bs : Basis) : Sub bs (addI bs) := by
  intro c h; cases c <;> first | exact h | rfl

/-- A basis with neither `B` nor `J` does not define `J`. -/
theorem no_J_without_BJ {bs : Basis} (hB : bs .B = false) (hJ : bs .J = false) : ¬ DefJ bs := by
  intro h
  obtain ⟨F, hF, hs⟩ := defB_of_defJ (bs := addI bs) rfl (defJ_mono (sub_addI bs) h)
  exact no_B_without_BJ (bs := addI bs) hB hJ F hF (hs vx vy vz)

/-! ## `W` from `S` and `C` -/

/-- `W_sc = C (S (C C) (C C))`. -/
def W_sc : BTerm := cC ⋄ (cS ⋄ (cC ⋄ cC) ⋄ (cC ⋄ cC))

theorem W_sc_spec {bs : Basis} (hS : bs .S = true) (hC : bs .C = true) (x y : BTerm) :
    BSteps bs (W_sc ⋄ x ⋄ y) ((x ⋄ y) ⋄ y) :=
  .step (.C _ x y hC)
    (.step (.appL x (.S (cC ⋄ cC) (cC ⋄ cC) y hS))
      (.step (.appL x (.C cC y (cC ⋄ cC ⋄ y) hC))
        (.step (.C (cC ⋄ cC ⋄ y) y x hC)
          (.step (.appL y (.C cC y x hC))
            (.step (.C x y y hC) (.refl _))))))

/-! ## `C` and `B` from `T` and `J`, without `I` -/

section TJ
variable {bs : Basis} (hT : bs .T = true) (hJ : bs .J = true)
include hT hJ

def R_tj : BTerm := cJ ⋄ cT
def C_tj : BTerm := R_tj ⋄ R_tj ⋄ R_tj
/-- `Q x y z ↠ x (z y)`, from a term `c` that behaves as `C`. -/
def Q_tj (c : BTerm) : BTerm := cJ ⋄ (c ⋄ cT)
def B_tj : BTerm := C_tj ⋄ (Q_tj C_tj ⋄ C_tj) ⋄ Q_tj C_tj

omit hT hJ in
theorem B_tj_inBasis (hT : bs .T = true) (hJ : bs .J = true) : InBasis bs B_tj :=
  have hR : InBasis bs R_tj := ⟨hJ, hT⟩
  have hC : InBasis bs C_tj := ⟨⟨hR, hR⟩, hR⟩
  have hQ : InBasis bs (Q_tj C_tj) := ⟨hJ, ⟨hC, hT⟩⟩
  ⟨⟨hC, ⟨hQ, hC⟩⟩, hQ⟩

omit hT hJ in
theorem C_tj_inBasis (hT : bs .T = true) (hJ : bs .J = true) : InBasis bs C_tj :=
  have hR : InBasis bs R_tj := ⟨hJ, hT⟩
  ⟨⟨hR, hR⟩, hR⟩

/-- `R x y z ↠ y z x`. -/
theorem R_tj_spec (x y z : BTerm) : BSteps bs (R_tj ⋄ x ⋄ y ⋄ z) ((y ⋄ z) ⋄ x) :=
  .step (.J cT x y z hJ)
    (.step (.T x (cT ⋄ z ⋄ y) hT)
      (.step (.appL x (.T z y hT)) (.refl _)))

theorem C_tj_spec (x y z : BTerm) : BSteps bs (C_tj ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ y) :=
  ((BSteps.appL z (BSteps.appL y (R_tj_spec hT hJ R_tj R_tj x))).trans
    (BSteps.appL z (R_tj_spec hT hJ x R_tj y))).trans
      (R_tj_spec hT hJ y x z)

theorem Q_tj_spec (x y z : BTerm) : BSteps bs (Q_tj C_tj ⋄ x ⋄ y ⋄ z) (x ⋄ (z ⋄ y)) :=
  (BSteps.single (.J (C_tj ⋄ cT) x y z hJ)).trans
    (((C_tj_spec hT hJ cT x (C_tj ⋄ cT ⋄ z ⋄ y)).trans
      (.single (.T (C_tj ⋄ cT ⋄ z ⋄ y) x hT))).trans
        (BSteps.appR x ((C_tj_spec hT hJ cT z y).trans (.single (.T y z hT)))))

theorem B_tj_spec (x y z : BTerm) : BSteps bs (B_tj ⋄ x ⋄ y ⋄ z) (x ⋄ (y ⋄ z)) :=
  ((BSteps.appL z (BSteps.appL y (C_tj_spec hT hJ (Q_tj C_tj ⋄ C_tj) (Q_tj C_tj) x))).trans
    (BSteps.appL z (BSteps.appL y (Q_tj_spec hT hJ C_tj x (Q_tj C_tj))))).trans
      ((C_tj_spec hT hJ (Q_tj C_tj ⋄ x) y z).trans (Q_tj_spec hT hJ x z y))

end TJ

/-! ## Targets without a predecessor -/

theorem no_step_to_var {bs : Basis} (hI : bs .I = false) {t : BTerm} {n : Nat} :
    ¬ BStep bs t (.var n) := by
  intro h
  cases h with
  | I _ h => rw [hI] at h; cases h

/-- If nothing steps to `g`, only `g` reduces to `g`. -/
theorem eq_of_no_pred {bs : Basis} {g : BTerm} (hg : ∀ t, ¬ BStep bs t g) :
    ∀ {t : BTerm}, BSteps bs t g → t = g := by
  intro t h
  generalize hu : g = u at h
  induction h with
  | refl _ => rfl
  | step s _ ih =>
    have := ih hu
    subst this; subst hu
    exact absurd s (hg _)

/-- Without `C`, `T` and `I`, nothing steps to `x z y`. -/
theorem no_pred_C {bs : Basis} (hC : bs .C = false) (hT : bs .T = false) (hI : bs .I = false)
    (t : BTerm) : ¬ BStep bs t ((vx ⋄ vz) ⋄ vy) := by
  intro h
  cases h with
  | C _ _ _ h => rw [hC] at h; cases h
  | T _ _ h => rw [hT] at h; cases h
  | I _ h => rw [hI] at h; cases h
  | appR _ s => exact no_step_to_var hI s
  | appL _ s =>
    cases s with
    | T _ _ h => rw [hT] at h; cases h
    | I _ h => rw [hI] at h; cases h
    | appL _ s => exact no_step_to_var hI s
    | appR _ s => exact no_step_to_var hI s

/-- Without `B`, `T` and `I`, nothing steps to `x (y z)`. -/
theorem no_pred_B {bs : Basis} (hB : bs .B = false) (hT : bs .T = false) (hI : bs .I = false)
    (t : BTerm) : ¬ BStep bs t (vx ⋄ (vy ⋄ vz)) := by
  intro h
  cases h with
  | B _ _ _ h => rw [hB] at h; cases h
  | T _ _ h => rw [hT] at h; cases h
  | I _ h => rw [hI] at h; cases h
  | appL _ s => exact no_step_to_var hI s
  | appR _ s =>
    cases s with
    | T _ _ h => rw [hT] at h; cases h
    | I _ h => rw [hI] at h; cases h
    | appL _ s => exact no_step_to_var hI s
    | appR _ s => exact no_step_to_var hI s

/-- Without `C`, `W`, `T` and `I`, nothing steps to `x y y`. -/
theorem no_pred_W {bs : Basis} (hC : bs .C = false) (hW : bs .W = false) (hT : bs .T = false)
    (hI : bs .I = false) (t : BTerm) : ¬ BStep bs t ((vx ⋄ vy) ⋄ vy) := by
  intro h
  cases h with
  | C _ _ _ h => rw [hC] at h; cases h
  | W _ _ h => rw [hW] at h; cases h
  | T _ _ h => rw [hT] at h; cases h
  | I _ h => rw [hI] at h; cases h
  | appR _ s => exact no_step_to_var hI s
  | appL _ s =>
    cases s with
    | T _ _ h => rw [hT] at h; cases h
    | I _ h => rw [hI] at h; cases h
    | appL _ s => exact no_step_to_var hI s
    | appR _ s => exact no_step_to_var hI s

/-! ## No `C` inside `{S, W, T, I}` -/

theorem varCount_zero_step {bs : Basis} (v : Nat) {a b : BTerm} (h : BStep bs a b) :
    varCount v a = 0 → varCount v b = 0 := by
  induction h with
  | appL _ _ ih => intro h1; simp only [varCount] at h1 ⊢; have := ih (by omega); omega
  | appR _ _ ih => intro h1; simp only [varCount] at h1 ⊢; have := ih (by omega); omega
  | _ => intro h1; simp only [varCount] at h1 ⊢; omega

/-- The invariant: `z` occurs twice, or the term is `P z` with `x` and no `z` in `P`, or it is
`z A`. -/
def LastZ (t : BTerm) : Prop :=
  2 ≤ varCount 2 t ∨ (∃ P, t = P ⋄ vz ∧ varCount 2 P = 0 ∧ 1 ≤ varCount 0 P) ∨ (∃ A, t = vz ⋄ A)

theorem lastZ_step {bs : Basis} (hB : bs .B = false) (hC : bs .C = false) (hJ : bs .J = false)
    {t u : BTerm} (ht : LastZ t) (h : BStep bs t u) : LastZ u := by
  rcases ht with h2 | ⟨P, rfl, hP2, hP0⟩ | ⟨A, rfl⟩
  · exact .inl (Nat.le_trans h2 (varCount_mono_step 2 h))
  · cases h with
    | S a b _ _ => exact .inl (by simp only [varCount]; omega)
    | B _ _ _ h => rw [hB] at h; cases h
    | C _ _ _ h => rw [hC] at h; cases h
    | W a _ _ => exact .inl (by simp only [varCount]; omega)
    | T a _ _ => exact .inr (.inr ⟨a, rfl⟩)
    | I _ _ => simp [varCount] at hP0
    | J _ _ _ _ h => rw [hJ] at h; cases h
    | appL _ s =>
      exact .inr (.inl ⟨_, rfl, varCount_zero_step 2 s hP2,
        Nat.le_trans hP0 (varCount_mono_step 0 s)⟩)
    | appR _ s => cases s
  · cases h with
    | appL _ s => cases s
    | appR _ s => exact .inr (.inr ⟨_, rfl⟩)

theorem lastZ_steps {bs : Basis} (hB : bs .B = false) (hC : bs .C = false) (hJ : bs .J = false)
    {t u : BTerm} (ht : LastZ t) (h : BSteps bs t u) : LastZ u := by
  induction h with
  | refl _ => exact ht
  | step s _ ih => exact ih (lastZ_step hB hC hJ ht s)

/-! ## Sufficient conditions -/

section Pos
variable {bs : Basis} (hS : bs .S = true)
include hS

theorem defW_of (h : bs .W = true ∨ bs .T = true ∨ bs .C = true ∨
    (bs .I = true ∧ bs .J = true)) : DefW bs := by
  rcases h with hW | hT | hC | ⟨hI, hJ⟩
  · exact ⟨cW, hW, fun x y => .single (.W x y hW)⟩
  · have hsub := sub_ST hS hT
    exact ⟨W_st, inBasis_mono hsub W_st_inBasis, fun x y => bsteps_mono hsub (W_st_spec x y)⟩
  · exact ⟨W_sc, ⟨hC, ⟨⟨hS, ⟨hC, hC⟩⟩, ⟨hC, hC⟩⟩⟩, W_sc_spec hS hC⟩
  · have hsub := sub_IJ hI hJ
    exact ⟨W_ij, inBasis_mono hsub W_ij_inBasis, fun x y => bsteps_mono hsub (W_ij_spec x y)⟩

omit hS in
theorem defT_of (h : bs .T = true ∨ (bs .C = true ∧ bs .I = true) ∨
    (bs .I = true ∧ bs .J = true)) : DefT bs := by
  rcases h with hT | ⟨hC, hI⟩ | ⟨hI, hJ⟩
  · exact ⟨cT, hT, fun x y => .single (.T x y hT)⟩
  · exact ⟨cC ⋄ cI, ⟨hC, hI⟩, fun x y =>
      .step (.C cI x y hC) (.step (.appL x (.I y hI)) (.refl _))⟩
  · have hsub := sub_IJ hI hJ
    exact ⟨T_ij, inBasis_mono hsub T_ij_inBasis, fun x y => bsteps_mono hsub (T_ij_spec x y)⟩

omit hS in
theorem defC_of (h : bs .C = true ∨ (bs .B = true ∧ bs .T = true) ∨
    (bs .T = true ∧ bs .J = true) ∨ (bs .I = true ∧ bs .J = true)) : DefC bs := by
  rcases h with hC | ⟨hB, hT⟩ | ⟨hT, hJ⟩ | ⟨hI, hJ⟩
  · exact ⟨cC, hC, fun x y z => .single (.C x y z hC)⟩
  · exact ⟨C_bt, C_bt_inBasis hB hT, C_bt_spec hB hT⟩
  · exact ⟨C_tj, C_tj_inBasis hT hJ, C_tj_spec hT hJ⟩
  · have hsub := sub_IJ hI hJ
    exact ⟨C_ij, inBasis_mono hsub C_ij_inBasis, fun x y z => bsteps_mono hsub (C_ij_spec x y z)⟩

omit hS in
theorem defB_of (h : bs .B = true ∨ (bs .T = true ∧ bs .J = true) ∨
    (bs .I = true ∧ bs .J = true)) : DefB bs := by
  rcases h with hB | ⟨hT, hJ⟩ | ⟨hI, hJ⟩
  · exact ⟨cB, hB, fun x y z => .single (.B x y z hB)⟩
  · exact ⟨B_tj, B_tj_inBasis hT hJ, B_tj_spec hT hJ⟩
  · have hsub := sub_IJ hI hJ
    exact ⟨B_ij, inBasis_mono hsub B_ij_inBasis, fun x y z => bsteps_mono hsub (B_ij_spec x y z)⟩

theorem defJ_of (h : bs .J = true ∨ (bs .B = true ∧ (bs .C = true ∨ bs .T = true))) :
    DefJ bs := by
  rcases h with hJ | ⟨hB, hC | hT⟩
  · exact ⟨cJ, hJ, fun x y z w => .single (.J x y z w hJ)⟩
  · exact ⟨J_of cC, J_of_inBasis hS hB hC,
      J_of_spec hS hB (fun x y z => .single (.C x y z hC))⟩
  · exact ⟨J_of C_bt, J_of_inBasis hS hB (C_bt_inBasis hB hT),
      J_of_spec hS hB (C_bt_spec hB hT)⟩

end Pos

/-! ## Conditions for non-definability -/

theorem not_defI {bs : Basis} (hI : bs .I = false) : ¬ DefI bs
  | ⟨F, _, hs⟩ => no_I_without_I hI F (bconv_of_bsteps (hs vx))

/-- No `C` inside `{S, B, W, I}`. -/
theorem not_defC_noTJ {bs : Basis} (hC : bs .C = false) (hT : bs .T = false)
    (hJ : bs .J = false) : ¬ DefC bs
  | ⟨F, _, hs⟩ => no_C_without_CTJ hC hT hJ F (bconv_of_bsteps (hs vx vy vz))

/-- No `C` inside `{S, B, W, J}`. -/
theorem not_defC_noTI {bs : Basis} (hC : bs .C = false) (hT : bs .T = false)
    (hI : bs .I = false) : ¬ DefC bs
  | ⟨F, _, hs⟩ => by
    have := eq_of_no_pred (no_pred_C hC hT hI) (hs vx vy vz)
    injection this with h1 _; injection h1 with h2 _; cases h2

/-- No `C` inside `{S, W, T, I}`. -/
theorem not_defC_noBJ {bs : Basis} (hB : bs .B = false) (hC : bs .C = false)
    (hJ : bs .J = false) : ¬ DefC bs
  | ⟨F, hF, hs⟩ => by
    have hstart : LastZ (F ⋄ vx ⋄ vy ⋄ vz) :=
      .inr (.inl ⟨_, rfl, by simp [varCount, varCount_of_inBasis 2 hF], by simp [varCount]⟩)
    rcases lastZ_steps hB hC hJ hstart (hs vx vy vz) with h2 | ⟨P, hP, _, _⟩ | ⟨A, hA⟩
    · simp [varCount] at h2
    · injection hP with _ h; cases h
    · injection hA with h _; cases h

/-- No `B` without `B` and `J`. -/
theorem not_defB_noJ {bs : Basis} (hB : bs .B = false) (hJ : bs .J = false) : ¬ DefB bs
  | ⟨F, hF, hs⟩ => no_B_without_BJ hB hJ F hF (hs vx vy vz)

/-- No `B` inside `{S, C, W, J}`. -/
theorem not_defB_noTI {bs : Basis} (hB : bs .B = false) (hT : bs .T = false)
    (hI : bs .I = false) : ¬ DefB bs
  | ⟨F, _, hs⟩ => by
    have := eq_of_no_pred (no_pred_B hB hT hI) (hs vx vy vz)
    injection this with h1 _; cases h1

/-- No `T` inside `{S, B, W, I}`. -/
theorem not_defT_noCJ {bs : Basis} (hC : bs .C = false) (hT : bs .T = false)
    (hJ : bs .J = false) : ¬ DefT bs
  | ⟨F, _, hs⟩ => by
    have heq := evalM2_bconv hC hT hJ (fun n => match n with | 1 => 1 | _ => 0)
      (bconv_of_bsteps (hs vx vy))
    simp [evalM2] at heq

/-- No `T` inside `{S, B, C, W, J}`. -/
theorem not_defT_noI {bs : Basis} (hT : bs .T = false) (hI : bs .I = false) : ¬ DefT bs
  | ⟨F, hF, hs⟩ => by
    have hsub : Sub bs basisSBCWJ := by
      intro c hc; cases c <;> first | rfl | (exfalso; simp_all)
    exact no_T_in_SBCWJ F (inBasis_mono hsub hF)
      (bconv_of_bsteps (bsteps_mono hsub (hs vx vy)))

/-- No `J` inside `{S, B, W, I}`. -/
theorem not_defJ_noCT {bs : Basis} (hC : bs .C = false) (hT : bs .T = false)
    (hJ : bs .J = false) : ¬ DefJ bs
  | ⟨F, _, hs⟩ => by
    have heq := evalM2_bconv hC hT hJ (fun n => match n with | 3 => 1 | _ => 0)
      (bconv_of_bsteps (hs vx vy vz vw))
    simp [evalM2] at heq

/-- No `W` inside `{S, B, I}`. -/
theorem not_defW_noJ {bs : Basis} (hC : bs .C = false) (hW : bs .W = false) (hT : bs .T = false)
    (hJ : bs .J = false) : ¬ DefW bs
  | ⟨F, hF, hs⟩ => by
    have hsub : Sub bs basisSBI := by
      intro c hc
      cases c <;> first | rfl | (exfalso; simp_all)
    exact no_W_in_SBI F (inBasis_mono hsub hF) (bsteps_mono hsub (hs vx vy))

/-- No `W` inside `{S, B, J}`. -/
theorem not_defW_noI {bs : Basis} (hC : bs .C = false) (hW : bs .W = false) (hT : bs .T = false)
    (hI : bs .I = false) : ¬ DefW bs
  | ⟨F, _, hs⟩ => by
    have := eq_of_no_pred (no_pred_W hC hW hT hI) (hs vx vy)
    injection this with h1 _; injection h1 with _ h3; cases h3

/-! ## The table -/

/-- The criterion for the helper `X`, in the bits `b c w t i j` of the basis. -/
def pos (X : Comb) (b c w t i j : Bool) : Bool :=
  match X with
  | .B => b || (t && j) || (i && j)
  | .C => c || (b && t) || (t && j) || (i && j)
  | .W => w || t || c || (i && j)
  | .T => t || (c && i) || (i && j)
  | .I => i
  | .J => j || (b && (c || t))
  | .S => true

/-- Condition under which the helper `X` is shown not definable. -/
def neg (X : Comb) (b c w t i j : Bool) : Bool :=
  match X with
  | .B => !b && (!j || (!t && !i))
  | .C => !c && ((!t && !j) || (!t && !i) || (!b && !j))
  | .W => !c && !w && !t && (!j || !i)
  | .T => !t && (!i || (!c && !j))
  | .I => !i
  | .J => !j && (!b || (!c && !t))
  | .S => false

def helpers : List Comb := [.B, .C, .W, .T, .I, .J]

/-- All 384 cells (helper, helper set). -/
def cells : List (Comb × Bool × Bool × Bool × Bool × Bool × Bool) :=
  helpers.flatMap fun X => helperSets.map fun (b, c, w, t, i, j) => (X, b, c, w, t, i, j)

/-- The table is complete: on each of the 384 cells exactly one of `pos`, `neg` holds. -/
theorem table_complete :
    cells.length = 384 ∧
    cells.all (fun (X, b, c, w, t, i, j) => pos X b c w t i j != neg X b c w t i j) = true := by
  set_option maxRecDepth 100000 in
  decide

/-- Definability of the helper `X` by reduction. -/
def Def (X : Comb) (bs : Basis) : Prop :=
  match X with
  | .B => DefB bs | .C => DefC bs | .W => DefW bs | .T => DefT bs | .I => DefI bs
  | .J => DefJ bs | .S => True

/-- Where `pos` holds, the basis defines the helper. -/
theorem pos_sound {bs : Basis} (hS : bs .S = true) (X : Comb)
    (h : pos X (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true) : Def X bs := by
  cases X <;> simp only [pos, Bool.or_eq_true, Bool.and_eq_true] at h
  · trivial
  · rcases h with (h | h) | h
    · exact defB_of (.inl h)
    · exact defB_of (.inr (.inl h))
    · exact defB_of (.inr (.inr h))
  · rcases h with ((h | h) | h) | h
    · exact defC_of (.inl h)
    · exact defC_of (.inr (.inl h))
    · exact defC_of (.inr (.inr (.inl h)))
    · exact defC_of (.inr (.inr (.inr h)))
  · rcases h with ((h | h) | h) | h
    · exact defW_of hS (.inl h)
    · exact defW_of hS (.inr (.inl h))
    · exact defW_of hS (.inr (.inr (.inl h)))
    · exact defW_of hS (.inr (.inr (.inr h)))
  · rcases h with (h | h) | h
    · exact defT_of (.inl h)
    · exact defT_of (.inr (.inl h))
    · exact defT_of (.inr (.inr h))
  · exact ⟨cI, h, fun x => .single (.I x h)⟩
  · exact defJ_of hS h

/-- Where `neg` holds, the basis does not define the helper. -/
theorem neg_sound {bs : Basis} (X : Comb)
    (h : neg X (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true) : ¬ Def X bs := by
  cases X <;>
    simp only [neg, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.false_eq_true] at h
  · rcases h with ⟨hB, hJ | ⟨hT, hI⟩⟩
    · exact not_defB_noJ hB hJ
    · exact not_defB_noTI hB hT hI
  · rcases h with ⟨hC, (⟨hT, hJ⟩ | ⟨hT, hI⟩) | ⟨hB, hJ⟩⟩
    · exact not_defC_noTJ hC hT hJ
    · exact not_defC_noTI hC hT hI
    · exact not_defC_noBJ hB hC hJ
  · rcases h with ⟨⟨⟨hC, hW⟩, hT⟩, hJ | hI⟩
    · exact not_defW_noJ hC hW hT hJ
    · exact not_defW_noI hC hW hT hI
  · rcases h with ⟨hT, hI | ⟨hC, hJ⟩⟩
    · exact not_defT_noI hT hI
    · exact not_defT_noCJ hC hT hJ
  · exact not_defI h
  · rcases h with ⟨hJ, hB | ⟨hC, hT⟩⟩
    · exact no_J_without_BJ hB hJ
    · exact not_defJ_noCT hC hT hJ

/-- **The table.**  A basis containing `S` defines the helper `X` by reduction if and only if
`pos X` holds of its bits. -/
theorem def_iff {bs : Basis} (hS : bs .S = true) (X : Comb) :
    Def X bs ↔ pos X (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true := by
  constructor
  · intro h
    cases hp : pos X (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) with
    | true => rfl
    | false =>
      have hn : neg X (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true := by
        revert hp
        cases X <;> cases bs .B <;> cases bs .C <;> cases bs .W <;> cases bs .T <;>
          cases bs .I <;> cases bs .J <;> decide
      exact absurd h (neg_sound X hn)
  · exact pos_sound hS X

def member (X : Comb) (b c w t i j : Bool) : Bool :=
  match X with
  | .B => b | .C => c | .W => w | .T => t | .I => i | .J => j | .S => true

/-- Counts read off the criteria: of the 192 cells with the helper outside the set, 78 are
definable and 114 are not; 21 of the 64 helper sets define no helper outside themselves. -/
theorem table_counts :
    (cells.filter fun (X, b, c, w, t, i, j) => !member X b c w t i j).length = 192 ∧
    (cells.filter fun (X, b, c, w, t, i, j) =>
      !member X b c w t i j && pos X b c w t i j).length = 78 ∧
    (helperSets.filter fun (b, c, w, t, i, j) =>
      helpers.all fun X => member X b c w t i j || !pos X b c w t i j).length = 21 := by
  set_option maxRecDepth 100000 in
  decide

/-! ## `T` and `J` alone define `W` and `S` -/

section TJS
variable {bs : Basis} (hT : bs .T = true) (hJ : bs .J = true)
include hT hJ

/-- `G y x ↠ x y y`. -/
def G_tj : BTerm := C_tj ⋄ (C_tj ⋄ (C_tj ⋄ (B_tj ⋄ cJ ⋄ cT) ⋄ (C_tj ⋄ C_tj)) ⋄ C_tj) ⋄ R_tj
def W_tj : BTerm := C_tj ⋄ G_tj
def S_tj : BTerm := B_tj ⋄ (B_tj ⋄ (B_tj ⋄ W_tj) ⋄ C_tj) ⋄ (B_tj ⋄ B_tj)

theorem G_tj_spec (y x : BTerm) : BSteps bs (G_tj ⋄ y ⋄ x) ((x ⋄ y) ⋄ y) := by
  -- G y ↠ J (T y) (C C) C R
  have h1 : BSteps bs (G_tj ⋄ y) (cJ ⋄ (cT ⋄ y) ⋄ (C_tj ⋄ C_tj) ⋄ C_tj ⋄ R_tj) :=
    (C_tj_spec hT hJ _ R_tj y).trans
      ((BSteps.appL R_tj (C_tj_spec hT hJ _ C_tj y)).trans
        ((BSteps.appL R_tj (BSteps.appL C_tj (C_tj_spec hT hJ _ (C_tj ⋄ C_tj) y))).trans
          (BSteps.appL R_tj (BSteps.appL C_tj (BSteps.appL (C_tj ⋄ C_tj)
            (B_tj_spec hT hJ cJ cT y))))))
  -- J (T y) (C C) C R → T y (C C) (T y R C) ↠ C C y (R y C)
  have h2 : BSteps bs (cJ ⋄ (cT ⋄ y) ⋄ (C_tj ⋄ C_tj) ⋄ C_tj ⋄ R_tj)
      (C_tj ⋄ C_tj ⋄ y ⋄ (R_tj ⋄ y ⋄ C_tj)) :=
    .step (.J (cT ⋄ y) (C_tj ⋄ C_tj) C_tj R_tj hJ)
      (.step (.appL _ (.T y (C_tj ⋄ C_tj) hT))
        (.step (.appR _ (.appL C_tj (.T y R_tj hT))) (.refl _)))
  -- C C y (R y C) x ↠ C (R y C) y x ↠ R y C x y ↠ C x y y ↠ x y y
  have h3 : BSteps bs (C_tj ⋄ C_tj ⋄ y ⋄ (R_tj ⋄ y ⋄ C_tj) ⋄ x) ((x ⋄ y) ⋄ y) :=
    (BSteps.appL x (C_tj_spec hT hJ C_tj y (R_tj ⋄ y ⋄ C_tj))).trans
      ((C_tj_spec hT hJ (R_tj ⋄ y ⋄ C_tj) y x).trans
        ((BSteps.appL y (R_tj_spec hT hJ y C_tj x)).trans (C_tj_spec hT hJ x y y)))
  exact (BSteps.appL x (h1.trans h2)).trans h3

theorem W_tj_spec (x y : BTerm) : BSteps bs (W_tj ⋄ x ⋄ y) ((x ⋄ y) ⋄ y) :=
  (C_tj_spec hT hJ G_tj x y).trans (G_tj_spec hT hJ y x)

/-- `T` and `J` alone define `S`. -/
theorem S_tj_spec (x y z : BTerm) : BSteps bs (S_tj ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ (y ⋄ z)) := by
  have h1 : BSteps bs (S_tj ⋄ x) (B_tj ⋄ W_tj ⋄ (C_tj ⋄ (B_tj ⋄ B_tj ⋄ x))) :=
    (B_tj_spec hT hJ _ (B_tj ⋄ B_tj) x).trans
      (B_tj_spec hT hJ (B_tj ⋄ W_tj) C_tj (B_tj ⋄ B_tj ⋄ x))
  have h2 : BSteps bs (S_tj ⋄ x ⋄ y) (W_tj ⋄ (C_tj ⋄ (B_tj ⋄ B_tj ⋄ x) ⋄ y)) :=
    (BSteps.appL y h1).trans (B_tj_spec hT hJ W_tj (C_tj ⋄ (B_tj ⋄ B_tj ⋄ x)) y)
  have h3 : BSteps bs (W_tj ⋄ (C_tj ⋄ (B_tj ⋄ B_tj ⋄ x) ⋄ y) ⋄ z) ((x ⋄ z) ⋄ (y ⋄ z)) :=
    (W_tj_spec hT hJ _ z).trans
      ((BSteps.appL z (C_tj_spec hT hJ (B_tj ⋄ B_tj ⋄ x) y z)).trans
        ((BSteps.appL z (BSteps.appL y (B_tj_spec hT hJ B_tj x z))).trans
          (B_tj_spec hT hJ (x ⋄ z) y z)))
  exact (BSteps.appL z h2).trans h3

omit hT hJ in
theorem S_tj_inBasis (hT : bs .T = true) (hJ : bs .J = true) : InBasis bs S_tj :=
  have hR : InBasis bs R_tj := ⟨hJ, hT⟩
  have hC : InBasis bs C_tj := C_tj_inBasis hT hJ
  have hB : InBasis bs B_tj := B_tj_inBasis hT hJ
  have hG : InBasis bs G_tj := ⟨⟨hC, ⟨⟨hC, ⟨⟨hC, ⟨⟨hB, hJ⟩, hT⟩⟩, ⟨hC, hC⟩⟩⟩, hC⟩⟩, hR⟩
  have hW : InBasis bs W_tj := ⟨hC, hG⟩
  ⟨⟨hB, ⟨⟨hB, ⟨hB, hW⟩⟩, hC⟩⟩, ⟨hB, hB⟩⟩

end TJS

end HelperTable
