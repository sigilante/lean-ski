import Ski.BConfluence
import Ski.HelperTable
import Ski.ChurchFloor

/-!
# From reduction to conversion

With confluence (`BConfluence.church_rosser`), a conversion to a normal form is a reduction to
it.  So a result about reduction to a normal target carries over to conversion.  This module does
so for the results below; results about `SI3Decidability.CnSteps` (the black-box iterator, a
different relation) are not covered.

* `defconv_iff`: the table of `HelperTable.def_iff` for definability by conversion at distinct
  variables (`DefConv`), which is equivalent to definability by reduction for all argument terms
  (`defconv_iff_def`);
* `floor_terms_conv`, `no_pred_terms_conv`: the floor of `ChurchFloor` for conversion;
* `no_absorb_conv`: no term over `{S, B, W, I}` converts `F x y` to `x I y`.
-/

namespace ConvUpgrade
open WeakBases HelperComplete HelperTable BConfluence SI3Decidability

/-- Definability of the helper `X` by conversion, at distinct variables.  For `X = S` it is
`True` by convention, as `HelperTable.Def` is. -/
def DefConv (X : Comb) (bs : Basis) : Prop :=
  match X with
  | .B => ∃ F, InBasis bs F ∧ BConv bs (F ⋄ vx ⋄ vy ⋄ vz) (vx ⋄ (vy ⋄ vz))
  | .C => ∃ F, InBasis bs F ∧ BConv bs (F ⋄ vx ⋄ vy ⋄ vz) ((vx ⋄ vz) ⋄ vy)
  | .W => ∃ F, InBasis bs F ∧ BConv bs (F ⋄ vx ⋄ vy) ((vx ⋄ vy) ⋄ vy)
  | .T => ∃ F, InBasis bs F ∧ BConv bs (F ⋄ vx ⋄ vy) (vy ⋄ vx)
  | .I => ∃ F, InBasis bs F ∧ BConv bs (F ⋄ vx) vx
  | .J => ∃ F, InBasis bs F ∧
      BConv bs (F ⋄ vx ⋄ vy ⋄ vz ⋄ vw) ((vx ⋄ vy) ⋄ ((vx ⋄ vw) ⋄ vz))
  | .S => True

/-- The substitution sending the variables `0, 1, 2, 3` to `x, y, z, w`. -/
def sub4 (x y z w : BTerm) : Nat → BTerm
  | 0 => x
  | 1 => y
  | 2 => z
  | _ => w

/-- Conversion at distinct variables to the right side of a rule is the same as reduction for
all arguments. -/
theorem defconv_iff_def {bs : Basis} (X : Comb) : DefConv X bs ↔ Def X bs := by
  cases X
  · exact Iff.rfl
  · constructor
    · rintro ⟨F, hF, h⟩
      refine ⟨F, hF, fun x y z => ?_⟩
      have r := bsteps_subst (sub4 x y z z) (bconv_normal h (normal_of_varOnly (by simp [VarOnly])))
      simp only [subst, subst_closed _ hF] at r
      exact r
    · rintro ⟨F, hF, hs⟩
      exact ⟨F, hF, bconv_of_bsteps (hs vx vy vz)⟩
  · constructor
    · rintro ⟨F, hF, h⟩
      refine ⟨F, hF, fun x y z => ?_⟩
      have r := bsteps_subst (sub4 x y z z) (bconv_normal h (normal_of_varOnly (by simp [VarOnly])))
      simp only [subst, subst_closed _ hF] at r
      exact r
    · rintro ⟨F, hF, hs⟩
      exact ⟨F, hF, bconv_of_bsteps (hs vx vy vz)⟩
  · constructor
    · rintro ⟨F, hF, h⟩
      refine ⟨F, hF, fun x y => ?_⟩
      have r := bsteps_subst (sub4 x y y y) (bconv_normal h (normal_of_varOnly (by simp [VarOnly])))
      simp only [subst, subst_closed _ hF] at r
      exact r
    · rintro ⟨F, hF, hs⟩
      exact ⟨F, hF, bconv_of_bsteps (hs vx vy)⟩
  · constructor
    · rintro ⟨F, hF, h⟩
      refine ⟨F, hF, fun x y => ?_⟩
      have r := bsteps_subst (sub4 x y y y) (bconv_normal h (normal_of_varOnly (by simp [VarOnly])))
      simp only [subst, subst_closed _ hF] at r
      exact r
    · rintro ⟨F, hF, hs⟩
      exact ⟨F, hF, bconv_of_bsteps (hs vx vy)⟩
  · constructor
    · rintro ⟨F, hF, h⟩
      refine ⟨F, hF, fun x => ?_⟩
      have r := bsteps_subst (sub4 x x x x) (bconv_normal h (normal_of_varOnly (by simp [VarOnly])))
      simp only [subst, subst_closed _ hF] at r
      exact r
    · rintro ⟨F, hF, hs⟩
      exact ⟨F, hF, bconv_of_bsteps (hs vx)⟩
  · constructor
    · rintro ⟨F, hF, h⟩
      refine ⟨F, hF, fun x y z w => ?_⟩
      have r := bsteps_subst (sub4 x y z w) (bconv_normal h (normal_of_varOnly (by simp [VarOnly])))
      simp only [subst, subst_closed _ hF] at r
      exact r
    · rintro ⟨F, hF, hs⟩
      exact ⟨F, hF, bconv_of_bsteps (hs vx vy vz vw)⟩

/-- **The table, for conversion.**  A basis containing `S` has a term `F` over it with
`F x₁ … xₙ` convertible to the right side of the rule of `X`, at distinct variables, if and only
if the criterion `pos X` holds. -/
theorem defconv_iff {bs : Basis} (hS : bs .S = true) (X : Comb) :
    DefConv X bs ↔ pos X (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true :=
  (defconv_iff_def X).trans (def_iff hS X)

/-- The floor of the numerals over `{S, B, W, I}`, for conversion; `churchSBI n` is the numeral
`n + 1`. -/
theorem floor_terms_conv (F : BTerm) (hF : InBasis basisSBWI F) (n k : Nat)
    (h : BConv basisSBWI (F ⋄ churchSBI n ⋄ vx ⋄ vy) (iterApp k vx vy)) : n + 1 ≤ k :=
  ChurchFloor.floor_terms F hF n k (bconv_normal h (normal_of_varOnly (varOnly_iterApp k)))

theorem no_pred_terms_conv (F : BTerm) (hF : InBasis basisSBWI F) (n : Nat) :
    ¬ BConv basisSBWI (F ⋄ churchSBI (n + 1) ⋄ vx ⋄ vy) (iterApp (n + 1) vx vy) := by
  intro h
  have := floor_terms_conv F hF (n + 1) (n + 1) h
  omega

theorem normal_xIy {bs : Basis} : Normal bs (vx ⋄ cI ⋄ vy) := by
  intro u h
  cases h with
  | appL _ s =>
    cases s with
    | appL _ s => cases s
    | appR _ s => cases s
  | appR _ s => cases s

/-- No term over `{S, B, W, I}` converts `F x y` to `x I y`. -/
theorem no_absorb_conv (F : BTerm) (hF : InBasis basisSBWI F) :
    ¬ BConv basisSBWI (F ⋄ vx ⋄ vy) (vx ⋄ cI ⋄ vy) :=
  fun h => no_absorb_in_SBWI F hF (bconv_normal h normal_xIy)

theorem no_bounded_test_terms_conv (F : BTerm) (hF : InBasis basisSBWI F) (b : Nat) :
    ¬ ∀ n, ∃ k, k ≤ b ∧ BConv basisSBWI (F ⋄ churchSBI n ⋄ vx ⋄ vy) (iterApp k vx vy) := by
  intro h
  obtain ⟨k, hk, hc⟩ := h b
  have := floor_terms_conv F hF b k hc
  omega

/-- `{S, B, I}` does not define `W`, for conversion. -/
theorem no_W_in_SBI_conv (F : BTerm) (hF : InBasis basisSBI F) :
    ¬ BConv basisSBI (F ⋄ vx ⋄ vy) ((vx ⋄ vy) ⋄ vy) :=
  fun h => absurd ((defconv_iff (bs := basisSBI) rfl .W).1 ⟨F, hF, h⟩) (by decide)

/-- `{S, I}` defines no Church numeral `c_n` with `n ≥ 2`, for conversion, by the syntactic
invariant of `WeakBases` (compare `SINoCompose.church_iff`, by a model). -/
theorem no_church_ge_two_in_SI_conv (F : BTerm) (hF : InBasis basisSI F) (n : Nat) (hn : 2 ≤ n) :
    ¬ BConv basisSI (F ⋄ vx ⋄ vy) (iterApp n vx vy) :=
  fun h => no_church_ge_two_in_SI F hF n hn
    (bconv_normal h (normal_of_varOnly (varOnly_iterApp n)))

/-- Completeness in the sense of `HelperComplete` is the same for conversion. -/
theorem complete_iff_defconv (bs : Basis) :
    (DefConv .B bs ∧ DefConv .C bs ∧ DefConv .W bs ∧ DefConv .I bs) ↔ Complete bs :=
  and_congr (defconv_iff_def .B)
    (and_congr (defconv_iff_def .C) (and_congr (defconv_iff_def .W) (defconv_iff_def .I)))

end ConvUpgrade
