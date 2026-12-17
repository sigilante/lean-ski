import Ski.GainTwin
open Term

/-!
# DriverSig: the driver's variable travels with every pushed copy of a conserved slot (kernel facts)

A block-level OBSERVATION on the named certificates, recorded as kernel facts for Goal J (`GainTwin`, THE
OBSTACLE): nothing block-local was known to separate a gain's residue from the junk a conserving block pushes.
The observation: in every conserving instance on record, every push item that carries a non-driver slot variable
`x j` also carries the driver's variable `x drv`, and so does `zn` whenever the template mentions `Z = x k`; in
the gaining block `OrbitImage.CBlock.cb` the residue `zn = Y (S Y)` carries `Y` and NOT the driver.

`Signed c i j`: slot `j` of phase `i` is SIGNED — every push item carrying `x j` carries `x drv`, and `zn`
carries `x drv` if it carries `x j` and `Z` occurs in the template.  `SignedAll c i`: every non-driver slot of
phase `i` is signed.  Decidable; the facts are by `decide`.

WHAT IS PROVED.  `signed15`, `signed39`, `signed21A`, `signed21B`, `signed3`: `SignedAll` on phase 0 of `c15`,
`c39`, `OrbitCouple.c3` and both phases of `ofMulti c21` (all conserving: `Conserve.conserve15/39/21`,
`GainTwin.c3_sink`).  `unsigned_cb`: `¬ SignedAll cb 0`, with the witness `cb_witness` (`Z` in the template,
`zn` carries `x 1` and not `x 0`).

NOT CLAIMED.  That `Conserve` implies `SignedAll`: it does not at block level.  The one-step block
`S g' S Y Z → g' Y (S Y) Z` with driver context `S [·] S` and `Y`'s context `SS [·]` passes its block test,
conserves `Y` (`wr = rd = 0`, `S Y` is not a layer of `SS [·]`), and has `zn = S Y` carrying `Y` without `g'`
(on record as `Arrival.cSxS`; `Arrival.unsigned_cSxS` shows it unsigned; whether a checked certificate closes
around it is not examined).  So `Signed` is a
signature of the five named certificates, not a theorem about conservation.  Nothing about why the signature
holds (the driver context `SS [·]` puts `g'` in the wrapping position of the first step, so every later copy of
the slot item sits inside `g' (SS Y')`; in `cb` the context `S (S [·]) S` puts `g'` in the head position and its
constant `S` in the wrapping position), nothing about universality, census classes, or any other certificate.
-/

namespace DriverSig
open StallLaw (Tm)
open MultiCounter
open OrbitImage.VarLaw (occ)

/-- Slot `j` of phase `i` is signed: every push item that carries `x j` carries the driver's variable, and so
does `zn` when it carries `x j` and the template mentions `Z = x k`. -/
def Signed (c : KCert) (i j : Nat) : Prop :=
  (∀ u ∈ (c.ph i).push, occ j u = true → occ (c.ph i).drv u = true) ∧
  (occ c.k (c.ph i).top = true → occ j (c.ph i).zn = true → occ (c.ph i).drv (c.ph i).zn = true)

instance (c : KCert) (i j : Nat) : Decidable (Signed c i j) := by unfold Signed; exact inferInstance

/-- Every non-driver slot of phase `i` is signed. -/
def SignedAll (c : KCert) (i : Nat) : Prop := ∀ j, j < c.k → j ≠ (c.ph i).drv → Signed c i j

instance (c : KCert) (i : Nat) : Decidable (SignedAll c i) := by unfold SignedAll; exact inferInstance

/-- The conserving instances are signed. -/
theorem signed15 : SignedAll Ex15.c15 0 := by decide
theorem signed39 : SignedAll Ex39.c39 0 := by decide
theorem signed21A : SignedAll (ofMulti Ex21.c21) 0 := by decide
theorem signed21B : SignedAll (ofMulti Ex21.c21) 1 := by decide
theorem signed3 : SignedAll OrbitImage.OrbitCouple.c3 0 := by decide

/-- The gaining block `cb` is not signed. -/
theorem unsigned_cb : ¬ SignedAll OrbitImage.CBlock.cb 0 := by decide

/-- The witness: `Z` is in `cb`'s template, and `zn = Y (S Y)` carries `x 1` and not the driver `x 0`. -/
theorem cb_witness : occ OrbitImage.CBlock.cb.k (OrbitImage.CBlock.cb.ph 0).top = true ∧
    occ 1 (OrbitImage.CBlock.cb.ph 0).zn = true ∧ occ 0 (OrbitImage.CBlock.cb.ph 0).zn = false ∧
    (OrbitImage.CBlock.cb.ph 0).drv = 0 := by decide

end DriverSig
