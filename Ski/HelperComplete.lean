import Ski.WeakBases

/-!
# Which non-erasing helpers complete `S`

Over the calculus of `Ski.WeakBases` (combinators `S, B, C, W, T, I, J`, a basis being a
subset), call a basis *complete* when it defines each of `B`, `C`, `W` and `I` by reduction:
a closed term over the basis whose application to arbitrary arguments reduces to the
combinator's right-hand side.

## What is proved

- `complete_iff`: a basis containing `S` is complete if and only if it contains `I`, and
  either `J`, or `B` together with one of `C`, `T`.
- `complete_iff_criterion`, `criterion_count`: the criterion as a Boolean function of the six
  helpers `B, C, W, T, I, J`; it holds for 22 of the 64 assignments.
- `C_bt_spec`: `C` from `B` and `T` alone, as `B (T R) R` with `R = B B T`.
- `no_B_without_BJ`, `no_C_without_CTJ`, `W_sci_spec`: three `WeakBases` results restated for
  every basis with the stated members or omissions.

## What this is not

Completeness here is the definability of four combinators, by reduction. That `B, C, W, I`
generate every `λI`-term is the classical theorem and is not proved here. `complete_iff`
concerns reduction. Among its ingredients, `I` and `C` are excluded up to conversion and `B`
for reduction only.
-/

namespace HelperComplete
open WeakBases

/-! ## Monotonicity in the basis -/

/-- `bs` is contained in `bs'`. -/
def Sub (bs bs' : Basis) : Prop := ∀ c, bs c = true → bs' c = true

theorem inBasis_mono {bs bs' : Basis} (h : Sub bs bs') :
    ∀ {t : BTerm}, InBasis bs t → InBasis bs' t
  | .comb c, ht => h c ht
  | .var _, ht => ht.elim
  | .app _ _, ⟨hf, ha⟩ => ⟨inBasis_mono h hf, inBasis_mono h ha⟩

theorem bstep_mono {bs bs' : Basis} (h : Sub bs bs') {t u : BTerm} (s : BStep bs t u) :
    BStep bs' t u := by
  induction s with
  | S x y z hs => exact .S x y z (h _ hs)
  | B x y z hs => exact .B x y z (h _ hs)
  | C x y z hs => exact .C x y z (h _ hs)
  | W x y hs => exact .W x y (h _ hs)
  | T x y hs => exact .T x y (h _ hs)
  | I x hs => exact .I x (h _ hs)
  | J x y z w hs => exact .J x y z w (h _ hs)
  | appL a _ ih => exact .appL a ih
  | appR f _ ih => exact .appR f ih

theorem bsteps_mono {bs bs' : Basis} (h : Sub bs bs') {t u : BTerm} (r : BSteps bs t u) :
    BSteps bs' t u := by
  induction r with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (bstep_mono h s) ih

/-! ## Definability by reduction -/

def DefB (bs : Basis) : Prop :=
  ∃ F, InBasis bs F ∧ ∀ x y z, BSteps bs (F ⋄ x ⋄ y ⋄ z) (x ⋄ (y ⋄ z))

def DefC (bs : Basis) : Prop :=
  ∃ F, InBasis bs F ∧ ∀ x y z, BSteps bs (F ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ y)

def DefW (bs : Basis) : Prop :=
  ∃ F, InBasis bs F ∧ ∀ x y, BSteps bs (F ⋄ x ⋄ y) ((x ⋄ y) ⋄ y)

def DefI (bs : Basis) : Prop :=
  ∃ F, InBasis bs F ∧ ∀ x, BSteps bs (F ⋄ x) x

/-- A basis is complete when it defines `B`, `C`, `W` and `I` by reduction. -/
def Complete (bs : Basis) : Prop := DefB bs ∧ DefC bs ∧ DefW bs ∧ DefI bs

/-! ## `C` from `B` and `T` -/

def R_bt : BTerm := cB ⋄ cB ⋄ cT
def C_bt : BTerm := cB ⋄ (cT ⋄ R_bt) ⋄ R_bt

theorem R_bt_inBasis {bs : Basis} (hB : bs .B = true) (hT : bs .T = true) :
    InBasis bs R_bt := ⟨⟨hB, hB⟩, hT⟩

theorem C_bt_inBasis {bs : Basis} (hB : bs .B = true) (hT : bs .T = true) :
    InBasis bs C_bt := ⟨⟨hB, ⟨hT, R_bt_inBasis hB hT⟩⟩, R_bt_inBasis hB hT⟩

/-- `R x y z →* y z x`. -/
theorem R_bt_spec {bs : Basis} (hB : bs .B = true) (hT : bs .T = true) (x y z : BTerm) :
    BSteps bs (R_bt ⋄ x ⋄ y ⋄ z) ((y ⋄ z) ⋄ x) :=
  .step (.appL z (.appL y (.B cB cT x hB)))
    (.step (.B (cT ⋄ x) y z hB)
      (.step (.T x (y ⋄ z) hT) (.refl _)))

/-- `B (T R) R x y z →* x z y`. -/
theorem C_bt_spec {bs : Basis} (hB : bs .B = true) (hT : bs .T = true) (x y z : BTerm) :
    BSteps bs (C_bt ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ y) :=
  .step (.appL z (.appL y (.B (cT ⋄ R_bt) R_bt x hB)))
    (.step (.appL z (.appL y (.T R_bt (R_bt ⋄ x) hT)))
      ((BSteps.appL z (R_bt_spec hB hT x R_bt y)).trans (R_bt_spec hB hT y x z)))

/-! ## No `B` without `B` and `J` -/

/-- `WeakBases.no_B_in_SCWTI` for every basis that omits `B` and `J`. -/
theorem no_B_without_BJ {bs : Basis} (hB : bs .B = false) (hJ : bs .J = false)
    (F : BTerm) (hF : InBasis bs F) :
    ¬ BSteps bs (F ⋄ vx ⋄ vy ⋄ vz) (vx ⋄ (vy ⋄ vz)) := by
  intro h
  have hF0 : varCountAll F = 0 := varCountAll_of_inBasis hF
  have hr0 : RightVarLe1 (F ⋄ vx ⋄ vy ⋄ vz) :=
    ⟨⟨⟨rightVarLe1_of_inBasis hF, trivial, by simp [varCountAll]⟩, trivial, by simp [varCountAll]⟩,
      trivial, by simp [varCountAll]⟩
  have hr_end : RightVarLe1 (vx ⋄ (vy ⋄ vz)) :=
    noLinRightNest_bsteps hB hJ h (by simp [varCountAll, hF0]) (fun _ => hr0)
      (by simp [varCountAll])
  have hbad := hr_end.2.2
  simp [varCountAll] at hbad

/-! ## The criterion -/

theorem sub_IJ {bs : Basis} (hI : bs .I = true) (hJ : bs .J = true) : Sub basisIJ bs := by
  intro c hc
  cases c <;> first | exact hI | exact hJ | exact absurd hc (by decide)

theorem sub_ST {bs : Basis} (hS : bs .S = true) (hT : bs .T = true) : Sub basisST bs := by
  intro c hc
  cases c <;> first | exact hS | exact hT | exact absurd hc (by decide)

theorem sub_SBCI {bs : Basis} (hS : bs .S = true) (hB : bs .B = true) (hC : bs .C = true)
    (hI : bs .I = true) : Sub basisSBCI bs := by
  intro c hc
  cases c <;> first | exact hS | exact hB | exact hC | exact hI | exact absurd hc (by decide)

/-- **Criterion.** A basis containing `S` defines `B`, `C`, `W` and `I` by reduction if and
only if it contains `I`, and either `J`, or `B` together with one of `C`, `T`. -/
theorem complete_iff (bs : Basis) (hS : bs .S = true) :
    Complete bs ↔
      (bs .I = true ∧ (bs .J = true ∨ (bs .B = true ∧ (bs .C = true ∨ bs .T = true)))) := by
  constructor
  · rintro ⟨⟨FB, hFB, hBspec⟩, ⟨FC, _, hCspec⟩, _, ⟨FI, _, hIspec⟩⟩
    cases hI : bs .I with
    | false => exact absurd (bconv_of_bsteps (hIspec vx)) (no_I_without_I hI FI)
    | true =>
      refine ⟨rfl, ?_⟩
      cases hJ : bs .J with
      | true => exact .inl rfl
      | false =>
        cases hB : bs .B with
        | false => exact absurd (hBspec vx vy vz) (no_B_without_BJ hB hJ FB hFB)
        | true =>
          refine .inr ⟨rfl, ?_⟩
          cases hC : bs .C with
          | true => exact .inl rfl
          | false =>
            cases hT : bs .T with
            | true => exact .inr rfl
            | false =>
              have heq := evalM2_bconv hC hT hJ (fun n => match n with | 2 => 1 | _ => 0)
                (bconv_of_bsteps (hCspec vx vy vz))
              simp [evalM2] at heq
  · rintro ⟨hI, h⟩
    have hDefI : DefI bs := ⟨cI, hI, fun x => .single (.I x hI)⟩
    rcases h with hJ | ⟨hB, hC | hT⟩
    · have hsub := sub_IJ hI hJ
      exact ⟨⟨B_ij, inBasis_mono hsub B_ij_inBasis, fun x y z => bsteps_mono hsub (B_ij_spec x y z)⟩,
        ⟨C_ij, inBasis_mono hsub C_ij_inBasis, fun x y z => bsteps_mono hsub (C_ij_spec x y z)⟩,
        ⟨W_ij, inBasis_mono hsub W_ij_inBasis, fun x y => bsteps_mono hsub (W_ij_spec x y)⟩,
        hDefI⟩
    · have hsub := sub_SBCI hS hB hC hI
      exact ⟨⟨cB, hB, fun x y z => .single (.B x y z hB)⟩,
        ⟨cC, hC, fun x y z => .single (.C x y z hC)⟩,
        ⟨W_sbci, inBasis_mono hsub W_sbci_inBasis, fun x y => bsteps_mono hsub (W_sbci_spec x y)⟩,
        hDefI⟩
    · have hsub := sub_ST hS hT
      exact ⟨⟨cB, hB, fun x y z => .single (.B x y z hB)⟩,
        ⟨C_bt, C_bt_inBasis hB hT, C_bt_spec hB hT⟩,
        ⟨W_st, inBasis_mono hsub W_st_inBasis, fun x y => bsteps_mono hsub (W_st_spec x y)⟩,
        hDefI⟩

/-! ## Generic forms of two `WeakBases` results -/

/-- `WeakBases.no_C_in_SBWI` for every basis that omits `C`, `T` and `J`, and every term `F`. -/
theorem no_C_without_CTJ {bs : Basis} (hC : bs .C = false) (hT : bs .T = false)
    (hJ : bs .J = false) (F : BTerm) :
    ¬ BConv bs (F ⋄ vx ⋄ vy ⋄ vz) ((vx ⋄ vz) ⋄ vy) := by
  intro h
  have heq := evalM2_bconv hC hT hJ (fun n => match n with | 2 => 1 | _ => 0) h
  simp [evalM2] at heq

/-- `W = C S I` in every basis with `S`, `C` and `I` (`WeakBases.W_sbci_spec` without `B`). -/
theorem W_sci_spec {bs : Basis} (hS : bs .S = true) (hC : bs .C = true) (hI : bs .I = true)
    (x y : BTerm) : BSteps bs (W_sbci ⋄ x ⋄ y) ((x ⋄ y) ⋄ y) :=
  .step (.appL y (.C cS cI x hC))
    (.step (.S x cI y hS)
      (.step (.appR (x ⋄ y) (.I y hI)) (.refl _)))

/-! ## Counting -/

/-- The criterion of `complete_iff` as a Boolean function of the six helpers
`B, C, W, T, I, J`, in that order. It does not depend on `W`. -/
def criterion (b c _w t i j : Bool) : Bool := i && (j || (b && (c || t)))

/-- `complete_iff` in terms of the Boolean criterion. -/
theorem complete_iff_criterion (bs : Basis) (hS : bs .S = true) :
    Complete bs ↔ criterion (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true := by
  rw [complete_iff bs hS]
  simp [criterion]

/-- The 64 assignments of the six helpers. -/
def helperSets : List (Bool × Bool × Bool × Bool × Bool × Bool) :=
  [false, true].flatMap fun b => [false, true].flatMap fun c => [false, true].flatMap fun w =>
    [false, true].flatMap fun t => [false, true].flatMap fun i => [false, true].map fun j =>
      (b, c, w, t, i, j)

/-- There are 64 helper sets, and the criterion holds for 22 of them. -/
theorem criterion_count :
    helperSets.length = 64 ∧
    (helperSets.filter fun (b, c, w, t, i, j) => criterion b c w t i j).length = 22 := by
  decide

end HelperComplete
