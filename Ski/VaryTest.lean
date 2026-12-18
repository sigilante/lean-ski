import Ski.OrbitJordan
open Term

/-!
# Under `Uncoupled`, a zero test along a certified run is eventually periodic (Goal P, part 2)

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal P, the Poet's (3), kept by the Hobbit as a corollary).

**Proved** (`zero_periodic`): for a `KCert` `c` with every phase passing, `Uncoupled c`, and at least one phase,
for every counter slot `j` there are `P > 0` and `N₀` with
(at certificate level: `nAt` is the certificate recurrence, transported to the run by `MultiCounter.sound`/RoundLaw, which instantiates the phase template at the counter value; whether a zero counter is a visibly different term depends on the template) `nAt (r + P) j = 0 ↔ nAt r j = 0` for all phases `r ≥ N₀`.  So from some phase on, whether slot `j` is zero at
phase `r` depends only on `r mod P`: the outcome of any zero test of a slot is fixed by the clock, not by the data.
`zero_res` is the per-residue form: on each residue class mod `P` past `N₀`, the slot is either always zero or
never zero.  The proof is `OrbitJordan`'s `nAt_per_res` (counters affine on residue classes, nonnegative drift).

**Not proved, and not claimed.**
* The brief's stronger form (the zero set of a slot is empty, all, or a finite initial segment) is NOT proved:
  the cycle map may move a counter between slots (`srcAt`), so a slot could be zero on alternate cycles.  Whether a
  checked certificate does this is not known here.
* The converse is open: nothing here shows that a coupled certificate (`¬ Uncoupled`) can carry a zero test whose
  outcome is not eventually periodic.  Coupling is necessary for such a test, not shown sufficient.
* Nothing about runs that are not certified, nor about universality.
-/

namespace VaryTest
open MultiCounter

variable (c : KCert)

/-- **Per residue**: past cycle `k + 1 + ℓ`, shifting by `ℓ` cycles keeps the zero test's answer. -/
theorem zero_step (h : ∀ i, c.PhaseOk i) (hu : c.Uncoupled) {ℓ : Nat} (hp : c.IsPeriod ℓ) (i j : Nat) (hj : j < c.k)
    (q : Nat) (hq : c.k + 1 + ℓ ≤ q) :
    (c.nAt ((q + ℓ) * c.len + i) j = 0 ↔ c.nAt (q * c.len + i) j = 0) := by
  have e1 := c.nAt_per_res h hu hp i j hj q (by omega)
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + ℓ := ⟨q - ℓ, by omega⟩
  have e0 := c.nAt_per_res h hu hp i j hj q' (by omega)
  rw [e1, e0]
  generalize c.nAt (q' * c.len + i) j = x
  generalize c.driftAt ℓ i j = d
  exact ⟨fun e => (Nat.add_eq_zero_iff.1 e).1, fun e => by rw [e, (Nat.add_eq_zero_iff.1 e).2]⟩

/-- **The zero test is eventually periodic**, for every slot, under `Uncoupled`. -/
theorem zero_periodic (h : ∀ i, c.PhaseOk i) (hu : c.Uncoupled) (hl : 0 < c.len) (j : Nat) (hj : j < c.k) :
    ∃ P N₀, 0 < P ∧ ∀ r, N₀ ≤ r → (c.nAt (r + P) j = 0 ↔ c.nAt r j = 0) := by
  obtain ⟨ℓ, hℓ, hp⟩ := c.period_exists h
  refine ⟨ℓ * c.len, (c.k + 1 + ℓ) * c.len, Nat.mul_pos hℓ hl, fun r hr => ?_⟩
  have hdm : c.len * (r / c.len) + r % c.len = r := Nat.div_add_mod r c.len
  have hq : c.k + 1 + ℓ ≤ r / c.len := (Nat.le_div_iff_mul_le hl).2 hr
  have e1 : r = r / c.len * c.len + r % c.len := by rw [Nat.mul_comm]; exact hdm.symm
  have e2 : r + ℓ * c.len = (r / c.len + ℓ) * c.len + r % c.len := by
    rw [Nat.add_mul]; conv => lhs; rw [e1]
    generalize r / c.len * c.len = A; generalize ℓ * c.len = B; generalize r % c.len = C
    omega
  rw [e2]; conv => rhs; rw [e1]
  exact zero_step c h hu hp (r % c.len) j hj (r / c.len) hq

/-- **Clock, not data**: past `N₀`, any two phases in one residue class mod `P` give the same answer. -/
theorem zero_res (h : ∀ i, c.PhaseOk i) (hu : c.Uncoupled) (hl : 0 < c.len) (j : Nat) (hj : j < c.k) :
    ∃ P N₀, 0 < P ∧ ∀ r m, N₀ ≤ r → (c.nAt (r + m * P) j = 0 ↔ c.nAt r j = 0) := by
  obtain ⟨P, N₀, hP, hz⟩ := zero_periodic c h hu hl j hj
  refine ⟨P, N₀, hP, fun r m hr => ?_⟩
  induction m with
  | zero => rw [Nat.zero_mul, Nat.add_zero]
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, hz (r + m * P) (Nat.le_trans hr (Nat.le_add_right _ _))]
    exact ih

end VaryTest
