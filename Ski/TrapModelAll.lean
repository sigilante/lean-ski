import Ski.TrapModel
open Term HnfS

/-!
# Goal Q at every depth: `no_installer` for every store `mus (ba e (nn u)) m`

The trap model of `Ski.TrapModel` (`iv : Term → Fin 7`, `Reach = {1, 4}`, sink `3`).
For pure `e` and an atom `u ≠ S`, the store `ba e (nn u)` has value `6`, and the letter `mu`
keeps value `6` (`iv (mu y) = 6` whenever `iv y = 6`; `F1`, `T3`, `J` are pure).  So
`iv (mus (ba e (nn u)) m) = 6` for every `m`: the orbit is the fixed point `6`.  With an atom
`R ≠ S`, `R ⬝ hl (mus (ba e (nn u)) m) R` has value `A 1 (A (A 0 (A 0 6)) 1) = 3`, the sink.

**Proved here** (`Inst` pure; `u`, `R` atoms other than `S`; `e` pure; `rest`, `n`, `m` any):
* `no_installer_all`: no head run `Inst ⬝ nn u ⬝ R ↠ R ⬝ hl (mus (ba e (nn u)) m) R ⬝ rest`.

**Not proved**: anything about other target shapes, nor about stores not of the form
`mus (ba e (nn u)) m`.  Nothing here says anything about universality.
All table facts are checked by `decide` (kernel), not `native_decide`.
-/

namespace TrapModelAll
open TrapModel
open ParityStack (Hd)
open SameCopy (ba nn)
open MuPair (mus)
open FirstReader (hl)

/-- The base store has value `6`. -/
theorem iv_ba (e u : Term) (he : iv e = 0) (hu : iv u = 1) : iv (ba e (nn u)) = 6 := by
  simp only [ba, nn, RaceRound.U, SteeredLoop.J, iv, he, hu]
  decide

/-- The letter `mu` fixes value `6`. -/
theorem iv_mu (y : Term) (h : iv y = 6) : iv (StackTable.mu y) = 6 := by
  simp only [StackTable.mu, StackTable.fm, Launch.F1, Launch.T3, RaceRound.U, SteeredLoop.J, iv, h]
  decide

/-- **Every depth has value `6`.** -/
theorem iv_mus (e u : Term) (he : iv e = 0) (hu : iv u = 1) : ∀ m, iv (mus (ba e (nn u)) m) = 6
  | 0 => iv_ba e u he hu
  | m + 1 => iv_mu _ (iv_mus e u he hu m)

/-- The value of `R ⬝ W` at every depth is the sink `3`. -/
theorem iv_RW_all (e u R : Term) (he : iv e = 0) (hu : iv u = 1) (hR : iv R = 1) (m : Nat) :
    A (iv R) (iv (hl (mus (ba e (nn u)) m) R)) = 3 := by
  simp only [hl, Launch.T3, iv, iv_mus e u he hu m, hR]
  decide

/-- **No installer at any depth**, without `ChainOK`: for pure `Inst` and `e`, atoms `u`, `R`
other than `S`, any `rest` and `m`, no head run takes `Inst ⬝ nn u ⬝ R` to
`R ⬝ hl (mus (ba e (nn u)) m) R ⬝ rest`. -/
theorem no_installer_all {n : Nat} {Inst u e R rest : Term} (hP : PureS Inst) (he : PureS e)
    (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) (hR : ∀ f x, R ≠ f ⬝ x) (hRS : R ≠ S) (m : Nat) :
    ¬ Hd n (Inst ⬝ nn u ⬝ R) (R ⬝ hl (mus (ba e (nn u)) m) R ⬝ rest) := by
  intro h
  have h1 : Reach (iv (Inst ⬝ nn u ⬝ R)) = true := by
    simp only [iv, nn, iv_pure hP, iv_atom hu hS, iv_atom hR hRS]; decide
  have h2 := hd_reach h h1
  simp only [iv] at h2
  rw [iv_RW_all e u R (iv_pure he) (iv_atom hu hS) (iv_atom hR hRS) m, sink] at h2
  exact absurd h2 (by decide)

end TrapModelAll
