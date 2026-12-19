import Ski.MidOK
open Term HnfS

/-!
# Goal Q, stage 15: the `HG3` route is refuted — `ChainOK` fails two steps after the start

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal Q, stage 15); hand regress in
`notes/checks/p3/chainreg/regress.md`.  `N = nn u`.

**Proved here** (`u` an atom other than `S`):
* `inst0 := S (S (S S S)) S` (pure).  `inst0 ⬝ N ↦ S (S S S) N (S N) ↦ t1 ↦ t2` with
  `t1 = S S S (S N) (N (S N))`, `t2 = S (S N) (S (S N)) (N (S N))` (`hd_t1`, `hd_t2`), so both lie in
  `Cl (inst0 ⬝ N)`.
* `chain_fails`: `¬ ChainOK u t1` (`b = S`, `c = S N`, and `b ⬝ c = S (S N)` is not even `Good`:
  the node `S ⬝ (S ⬝ N)` has left neighbour `S`).
* `hg3_fails`: `¬ HG3 u t2` (its middle `S (S N)` is not `HG3`).  So `HG3` is NOT an invariant of
  `Cl (Inst ⬝ N)`, and the hypothesis of `MidOK.no_installer_of_chain` is false for `inst0`
  (`chain_hyp_false`).  No extension of `ChainOK` can rescue `cl_hg3`: its conclusion is false.

**Not touched.**  `MidOK` (the weaker hypothesis of `NestedLaw.no_installer_of_mid`) is NOT refuted:
at `t2` the middle is `S c` with `c = S N`, and `HG u (S N)` holds (by hand, not mechanized).  No installer is built, and
`no_installer` stays open.  Nothing about universality.
-/

namespace ChainReg
open ParityStack (Hd)
open SameCopy (nn)
open NoInstallerAll (Cl)
open NoInstallerLate (Good CX)
open MidOK (HG3 ChainOK)

/-- A pure installer candidate whose second member breaks `ChainOK`. -/
def inst0 : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ S

def t1 (u : Term) : Term := S ⬝ S ⬝ S ⬝ (S ⬝ nn u) ⬝ (nn u ⬝ (S ⬝ nn u))
def t2 (u : Term) : Term := S ⬝ (S ⬝ nn u) ⬝ (S ⬝ (S ⬝ nn u)) ⬝ (nn u ⬝ (S ⬝ nn u))

theorem inst0_pure : PureS inst0 := .app (.app .S (.app .S (.app (.app .S .S) .S))) .S

theorem hd_t1 (u : Term) : Hd 2 (inst0 ⬝ nn u) (t1 u) :=
  .of_runH (by simp [ParityStack.runH, step?, ParityReader.hdS, inst0, t1, nn])
theorem hd_t2 (u : Term) : Hd 3 (inst0 ⬝ nn u) (t2 u) :=
  .of_runH (by simp [ParityStack.runH, step?, ParityReader.hdS, inst0, t2, nn])

theorem cl_t1 (u : Term) : Cl (inst0 ⬝ nn u) (t1 u) := .run .base (hd_t1 u)
theorem cl_t2 (u : Term) : Cl (inst0 ⬝ nn u) (t2 u) := .run .base (hd_t2 u)

/-- `S ⬝ (S ⬝ N)` is not `Good`: its own node has left neighbour `S`. -/
theorem not_good_SSN {u : Term} (hS : u ≠ S) : ¬ Good u (S ⬝ (S ⬝ nn u)) := fun h => by
  rcases h S S (.refl _) with e | e | ⟨y, a, e, _⟩
  · cases e
  · exact hS e.symm
  · cases e

theorem chain_fails {u : Term} (hS : u ≠ S) : ¬ ChainOK u (t1 u) := fun h =>
  not_good_SSN hS (h S (S ⬝ nn u) _ rfl).good

theorem hg3_fails {u : Term} (hS : u ≠ S) : ¬ HG3 u (t2 u) := fun h =>
  not_good_SSN hS (h.three (.refl _)).good

/-- The hypothesis of `MidOK.no_installer_of_chain` fails for the pure `inst0`. -/
theorem chain_hyp_false {u : Term} (hS : u ≠ S) :
    ¬ ∀ t, Cl (inst0 ⬝ nn u) t → ChainOK u t :=
  fun h => chain_fails hS (h _ (cl_t1 u))

/-- `HG3` is not an invariant of `Cl`: it fails at a two-step member. -/
theorem cl_not_hg3 {u : Term} (hS : u ≠ S) : ¬ ∀ t, Cl (inst0 ⬝ nn u) t → HG3 u t :=
  fun h => hg3_fails hS (h _ (cl_t2 u))

end ChainReg
