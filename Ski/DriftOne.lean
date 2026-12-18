import Ski.InverseTable
import Ski.OrbitPrim
open Term

/-!
# DriftOne: is the drift of a primitive certified cycle always one?

QUESTION.  Every one of the 44 sample certificates (`OrbitTimes.allCerts`) has drift `x = 1`
(`OrbitTimes.phi_table`).  Powers have drift `k` (`OrbitAlg.drift_pow`), so the certificate format does not
force drift one.  The question here: does every PRIMITIVE passing certificate (phase list not a proper power,
`OrbitPrim.Primitive`, the notion of S38) have drift one; equivalently (by `OrbitPrim.drift_prim`), is the
drift of every passing certificate its exponent `expo c`, the length of its primitive factorization?

ANSWER: NO.  `f21` below is a passing certificate for spine 21's term `t21` (`check f21 t21 = true`), its phase
list is primitive (`expo f21 = 1`), its four phase entries are pairwise distinct (a SIMPLE cycle: not a
concatenation `OrbitAlg.seq` of two closed sub-cycles through one entry), and its drift is 2.

THE MECHANISM: a gauge freedom of the certificate data.  `sh K p` re-reads a phase with its parameter origin
moved by one: `cY`, `ga`, `yb` each grow by 1, and `x 0 ↦ K[x 0]` (`K` the counter context) in `fz` and `fpush`.  Phase `i` read with
`sh` at parameter `n` is the same state as phase `i` read plainly at parameter `n + 1`.  The run is the same;
only the labels differ.  The drift telescopes, `drift = Σ (yb i + s i - cY (i+1) - s (i+1))` for shifts
`s i`, so going twice around `c21`'s run with different shifts on the two passes gives four DISTINCT entries
and drift 2.  `d21` (`c21` with phase 1 shifted once) passes with drift 1; `e21 = seq c21 d21` is primitive
with drift 2 but passes through `c21`'s first entry twice; `f21 = [p0, sh p1, sh p0, sh (sh p1)]` (shifts
`0, 1, 1, 2`; slack `cY (i+1) + s (i+1) ≤ yb i + s i` holds on every edge) is also simple.
`Φ e21 = Φ f21 = (2, 32, 90) = Φ (pow c21 2)` (`OrbitTimes.phi_powers`).

PROVED (kernel facts on NAMED certificates, `decide +kernel`).
* `samples`: each of the 44 in `allCerts` is primitive, has exponent 1 and drift 1, and has pairwise distinct
  entries.  So on the samples, drift = factorization length.
* `others`: `c21s`, `cProg`, `cHd` (primitive, exponent 1, drift 1) and `pow c21 2`, `pow c21 3`,
  `pow c32 2`, `pow c09 2` (not primitive, exponent = drift = 2, 3, 2, 2).
* `d21_ok`, `d21_drift`, `d21_phi` (`Φ d21 = Φ c21`); `e21_check`, `e21_primitive`, `e21_expo`,
  `e21_drift`, `e21_phi`; `f21_check`, `f21_primitive`, `f21_simple`, `f21_expo`, `f21_drift`, `f21_phi`.
* `same_cuts`, `same_states`, `labels_differ`: for `r = 0, …, 8`, `f21` and `pow c21 2` have the same cut
  points (14, 29, 51, 74, 104, 135, 173, 212, 258) and the same round-state terms, with different `nAt`.
* `not_drift_one`: NOT every passing certificate with a primitive phase list has drift 1 (witness `f21`);
  `not_drift_expo`: NOT every passing certificate has `drift = expo` (witness `f21`).

NOT CLAIMED.  Nothing about any census class or about certificates other than those named.  The gauge
reading of `sh` (same run, shifted labels) is the design rationale; it is not proved as a generic theorem
here.  The kernel checks that `f21` passes; `same_cuts`/`same_states` check that `f21` and `pow c21 2` mark
the same cut points and round states for `r ≤ 8` (not proved for all `r`), while their counter labels differ
(`labels_differ`).  Open: whether drift is one on GAUGE CLASSES of
primitive cycles (cycles counted modulo `sh`), i.e. whether every drift-`k` primitive cycle winds `k` times
around one gauge-class cycle.  `f21` does not refute that reading.
-/

namespace DriftOne
open MultiCert (Phase MCert check c21 t21)
open OrbitAlg (pow seq entry)
open OrbitPrim (Primitive expo)
open OrbitHeis (Phi)
open OrbitTimes (allCerts)

/-! ## Step 1: the named certificates -/

/-- The 44 samples: primitive, exponent 1, drift 1, pairwise distinct phase entries. -/
theorem samples : allCerts.all (fun c => decide (Primitive c.phases) && expo c == 1 && c.drift == 1 &&
    decide (c.phases.map entry).Nodup) = true := by decide +kernel

/-- The omitted three and the four powers: (primitive?, exponent, drift). -/
theorem others : [OrbitHeis.c21s, OrbitImage.OrbitClosed.cProg, OrbitImage.OrbitClosed.cHd, pow c21 2,
    pow c21 3, pow MultiCert.c32 2, pow LinearCerts.c09 2].map
      (fun c => (decide (Primitive c.phases), expo c, c.drift)) =
    [(true, 1, 1), (true, 1, 1), (true, 1, 1), (false, 2, 2), (false, 3, 3), (false, 2, 2), (false, 2, 2)] := by
  decide +kernel

/-! ## Step 2: the gauge shift and two drift-2 primitive cycles -/

/-- `x 0 ↦ K[x 0]`, other variables fixed. -/
def up (κ : StallLaw.Tm) : StallLaw.Tm → StallLaw.Tm :=
  RoundCert.subst (RoundCert.sub3 (RoundCert.fill κ (.x 0)) (.x 1) (.x 2))

/-- The gauge shift of a phase: parameter origin moved by one. -/
def sh (κ : StallLaw.Tm) (p : Phase) : Phase :=
  { p with cY := p.cY + 1, ga := p.ga + 1, yb := p.yb + 1, fz := up κ p.fz, fpush := p.fpush.map (up κ) }

def p0 : Phase := c21.phases.getD 0 default
def p1 : Phase := c21.phases.getD 1 default

theorem c21_phases : c21.phases = [p0, p1] := rfl

/-- `c21` with phase 1 shifted once. -/
def d21 : MCert := { c21 with phases := [p0, sh c21.ctx p1] }

/-- Two passes of `c21`'s run, the second through `d21`'s labels (repeats `c21`'s first entry). -/
def e21 : MCert := seq c21 d21

/-- Two passes with shifts `0, 1, 1, 2`: four distinct entries. -/
def f21 : MCert := { c21 with phases := [p0, sh c21.ctx p1, sh c21.ctx p0, sh c21.ctx (sh c21.ctx p1)] }

theorem d21_ok : (List.range 2).all d21.phaseOk = true := by decide +kernel
theorem d21_drift : d21.drift = 1 := by decide +kernel
theorem d21_phi : Phi d21 = Phi c21 := by decide +kernel

theorem e21_check : check e21 t21 = true := by decide +kernel
theorem e21_primitive : Primitive e21.phases := by decide +kernel
theorem e21_expo : expo e21 = 1 := by decide +kernel
theorem e21_drift : e21.drift = 2 := by decide +kernel
theorem e21_phi : Phi e21 = ⟨2, 32, 90⟩ := by decide +kernel

theorem f21_check : check f21 t21 = true := by decide +kernel
theorem f21_primitive : Primitive f21.phases := by decide +kernel
theorem f21_simple : (f21.phases.map entry).Nodup := by decide +kernel
theorem f21_expo : expo f21 = 1 := by decide +kernel
theorem f21_drift : f21.drift = 2 := by decide +kernel
theorem f21_phi : Phi f21 = ⟨2, 32, 90⟩ := by decide +kernel

/-- `f21` certifies that `t21` is endless (as `c21` does). -/
theorem f21_endless : Race.Endless t21 := MultiCert.endless f21_check

/-! ## Step 3: `f21` and `pow c21 2` on the same run, rounds `r ≤ 8` -/

/-- `f21` and `pow c21 2` mark the same cut points for rounds `r = 0, …, 8`. -/
theorem same_cuts : (List.range 9).map f21.steps = (List.range 9).map (pow c21 2).steps ∧
    (List.range 9).map f21.steps = [14, 29, 51, 74, 104, 135, 173, 212, 258] := by decide +kernel

/-- `f21` and `pow c21 2` give the same round-state term for rounds `r = 0, …, 8`. -/
theorem same_states : (List.range 9).all (fun r =>
    f21.R r (f21.nAt r) (f21.stateAt t21 r).1 (f21.stateAt t21 r).2 ==
    (pow c21 2).R r ((pow c21 2).nAt r) ((pow c21 2).stateAt t21 r).1 ((pow c21 2).stateAt t21 r).2) = true := by
  decide +kernel

/-- The counter labels differ: same states, different parameters. -/
theorem labels_differ : (List.range 9).map f21.nAt = [0, 0, 0, 0, 2, 2, 2, 2, 4] ∧
    (List.range 9).map (pow c21 2).nAt = [0, 1, 1, 2, 2, 3, 3, 4, 4] := by decide +kernel

/-- **Drift one fails for primitive cycles**: witness `f21`. -/
theorem not_drift_one : ¬ ∀ (c : MCert) (t : Term), check c t = true → Primitive c.phases → c.drift = 1 :=
  fun h => absurd (h f21 t21 f21_check f21_primitive) (by rw [f21_drift]; decide)

/-- **Drift is not the factorization length**: witness `f21`. -/
theorem not_drift_expo : ¬ ∀ (c : MCert) (t : Term), check c t = true → c.drift = expo c :=
  fun h => absurd (h f21 t21 f21_check) (by rw [f21_drift, f21_expo]; decide)

end DriftOne
