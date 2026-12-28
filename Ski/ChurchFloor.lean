import Ski.SI3Decidability
import Ski.HelperComplete

/-!
# The Church floor of `{S, B, W, I}` is sharp

`SI3Decidability.sbwi_church_lower_bound` says that a term over `{S, B, W, I}` applied to an
`n`-iterator returns at least `n` iterations.  Here: with `C` the bound fails.  The term
`one_sbci = B B (C I I)` over `{S, B, C, I}` sends every positive Church numeral to the first:
`one_sbci c_n f x ↠ c_n I (f x) ↠ f x` (`one_sbci_spec`).
-/

namespace ChurchFloor
open WeakBases SI3Decidability HelperComplete

def one_sbci : BTerm := cB ⋄ cB ⋄ absorb_sbci

theorem one_sbci_inBasis : InBasis basisSBCI one_sbci := ⟨⟨rfl, rfl⟩, absorb_sbci_inBasis⟩

theorem sub_SBI_SBCI : Sub basisSBI basisSBCI := by
  intro c h
  cases c <;> first | rfl | cases h

/-- `one_sbci c f x ↠ c I (f x)` for every term `c`. -/
theorem one_sbci_steps (c f x : BTerm) :
    BSteps basisSBCI (one_sbci ⋄ c ⋄ f ⋄ x) (c ⋄ cI ⋄ (f ⋄ x)) :=
  .step (.appL x (.appL f (.B cB absorb_sbci c rfl)))
    (.step (.B (absorb_sbci ⋄ c) f x rfl) (absorb_sbci_spec c (f ⋄ x)))

/-- Over `{S, B, C, I}` every positive Church numeral is sent to the first. -/
theorem one_sbci_spec (n : Nat) (f x : BTerm) :
    BSteps basisSBCI (one_sbci ⋄ churchSBI n ⋄ f ⋄ x) (f ⋄ x) :=
  (one_sbci_steps (churchSBI n) f x).trans
    (bsteps_mono sub_SBI_SBCI (church_absorb_spec n (f ⋄ x)))

end ChurchFloor
