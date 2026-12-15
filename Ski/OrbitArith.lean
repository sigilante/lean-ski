import Ski.LinearCerts
open Term

/-!
# OrbitArith: the arithmetic of certified orbits

Closed forms for the three ROUND-coordinate observables of a `MultiCert.MCert` certificate `c`: the phase index,
the counter value `c.nAt r`, and the head-step count `c.steps r` at the start of round `r`.  A ROUND is one phase
(one frame, then the blocks of the next phase); `L = c.len` rounds make one cycle; `D = c.drift`.

COEFFICIENTS (all finite sums over the certificate's numeric fields; `sum f k = f 0 + … + f (k - 1)`):
* `inc c j  = yb j - cY (j + 1)`                             (counter increment of round `j`);
* `off c i  = Σ_{j<i} inc c j`                               (offset after `i` rounds; `off c L = D`, `drift_eq`;
  NOT periodic: `off c (i + L) = off c i + off c L`, `off_add_len`; the increments `inc` are, `inc_add_len`);
* `blk c i  = Σ_{j<i} blockLen (j + 1)`                      (`blk c L` = the sum of all block lengths, `blk_len`);
* `cost c n j = frameLen j + blockLen (j + 1) * (n + off c j + ga j)`;
* `base c i = Σ_{j<i} cost c 0 j`;
* `tri q = q (q - 1) / 2`, defined by recursion (`two_tri : 2 * tri q = q * (q - 1)`), so no division occurs.

PROVED, for every `c` whose phases pass their tests (`h : ∀ i, c.phaseOk i = true`; this follows from `check`,
`ok_of_check`, `ok_of_checkPath`):
* `nAt_closed`:   `c.nAt (q * L + i) = c.n0 + q * D + off c i` (affine in `q`; the offset depends only on `i`, and for `i < L` takes one of `L` values);
  `nAt_divmod`:   `c.nAt r = c.n0 + r / L * D + off c (r % L)`;
* `steps_closed`: `c.steps (q * L + i) = stepsAt c q i`, where
  `stepsAt c q i = trLen + q * (base c L + blk c L * n0) + blk c L * (D * tri q) + base c i + blk c i * (n0 + q * D)`;
  `two_stepsAt` is the same polynomial with collected coefficients and `q * (q - 1)` in place of `tri q`:
  the coefficient of `q²` in `steps` is `blk c L * D / 2`;
* `lenK_closed`:  one cycle from parameter `n` takes `base c L + blk c L * n` head steps (`k = L`);
* degree 1: `degree_one` (`c.nAt (r + L) = c.nAt r + D` and `c.R (r + L) = c.R r`), `nAt_le_linear`
  (`c.nAt r ≤ c.n0 + (r + 1) * D`; `0 < L` follows from the phase tests, `len_pos_of_ok`), and `no_superlinear`, which needs NO hypothesis: for every
  `MCert` there are `a b` with `c.nAt r ≤ a + b * r` for all `r`;
* definability in round coordinates, by linear arithmetic with residues: `nAt_graph`, `nAt_graph_qf` (the graph
  of `r ↦ c.nAt r`), `nAt_range` (the set of counter values), `phase_rounds` with `R_mod` (the rounds with phase
  index `j`), `steps_graph`, `steps_image` (the step times are the values of the `L` quadratics `stepsAt c · i`);
* head-step coordinates are quadratic, not additive: `steps_second_diff`
  (`c.steps (r + 2 * L) + c.steps r = 2 * c.steps (r + L) + blk c L * D`) and `steps_not_affine` (if
  `0 < blk c L * D`, the times `c.steps (q * L)` of the returns to phase 0 are not `a + b * q`), whereas the
  counter values there are `c.n0 + q * D` (`nAt_cycle`);
* polarization (OBSERVER-LEVEL definability; `ret c q = c.steps (q * L)` is the time of the `q`-th return to
  phase 0): `ret_add` (`ret c (x + y) + ret c 0 = ret c x + ret c y + blk c L * D * (x * y)`), and, if
  `0 < blk c L * D`, `mul_def` (`z = x * y ↔ ret c (x + y) + ret c z + ret c 1 = ret c x + ret c y + ret c (z + 1)`),
  `mul_def_ex` (the same with a witness, `∃ w, …`), `sq_def` (`y := x`).  The right sides use only `+`, `=`, the
  numerals 0 and 1, and `ret c`;
* the step-time set `S = {c.steps r}` contains no infinite arithmetic progression when `0 < blk c L * D`
  (`no_progression`), hence is not ultimately periodic (`not_ultimately_periodic`); from `cycle_gap`
  (`c.steps r + blk c L * D * (r / L) ≤ c.steps (r + L)`) and strict monotonicity of `c.steps`;
* `orbit_closed`: for a checked certificate the head run of `t` reaches, after exactly `stepsAt c q i` steps,
  the round state of phase `i` with parameter `c.n0 + q * D + off c i`.
INSTANCES (`decide` for the coefficients): `MultiCert.c21`, `c32`, `c36` (two phases, drift 1; cycle lengths
`37 + 16 n`, `10 + 4 n`, `12 + 4 n` recovered from `lenK_closed`, as in `MultiCert.cycleLen_21_32_36`) and the
three-phase `LinearCerts.c09`; one-phase (`RoundCert`) case `ofRound_arith`.

NOT CLAIMED.
* Every statement is about ONE certificate `c` (and, in `orbit_closed`, one term `t` with `check c t = true`).
  Nothing is claimed about a census class, about terms without a certificate, or about universality.
* "Presburger-definable" is used only for what is proved here: the graph of `r ↦ c.nAt r`, the set of its values,
  and the set of rounds with a given phase INDEX `r % L` are given by the displayed formulas (linear arithmetic
  with a fixed modulus `L`).  The formulas contain `off c (r % L)` or `off c i` with `i < L`: to read them as
  Presburger formulas one replaces that term by the finite disjunction over the `L` residues, with the `L`
  numerals `off c 0, …, off c (L - 1)`.  That expansion is NOT formalized here (no syntax of Presburger formulas
  is defined); what is proved is the displayed equivalences.  The phase index is the position in the certificate's list; two positions may carry
  equal phases, and no claim is made about when two round states are equal as terms.
* "Not semilinear" for the step-time set `S` is proved in this form only: `S` contains no infinite arithmetic
  progression, and `S` is not ultimately periodic (both under `0 < blk c L * D`).  Every infinite semilinear
  (= ultimately periodic) subset of `Nat` contains an infinite arithmetic progression, and `S` is infinite, so
  these imply that `S` is not semilinear; that last implication, and semilinear sets themselves, are NOT
  formalized.  Gaps between CONSECUTIVE step times are not claimed to grow (a phase with `blockLen = 0` gives a
  constant gap once per cycle); `cycle_gap` is about `L` rounds.
* `mul_def` and `sq_def` are statements about the function `ret c : Nat → Nat` and addition.  They do NOT say that
  the certified term, or any term, computes products, tests a counter for zero, or is universal; and they give no
  undecidability statement (none is formalized) for any theory.
* Nothing is said about the rotating entry and the rest (`stateAt`), which grow with the run.
* The bound in `no_superlinear` is a bound on the parameter of THIS certificate format (one counter, increments
  independent of the counter); it is not a statement about certificate formats with several counters.
-/

namespace OrbitArith
open ParityStack (Hd)
open MultiCert MultiCert.MCert
open SpineLift (follow checkPath)

/-! ## Finite sums and the triangular numbers -/

/-- `sum f k = f 0 + … + f (k - 1)`. -/
def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sum f k + f k

/-- `tri q = 0 + 1 + … + (q - 1) = q (q - 1) / 2`. -/
def tri : Nat → Nat
  | 0 => 0
  | q + 1 => tri q + q

theorem two_tri : ∀ q, 2 * tri q = q * (q - 1)
  | 0 => rfl
  | 1 => rfl
  | q + 2 => by
    have ih := two_tri (q + 1)
    simp only [Nat.add_sub_cancel] at ih
    show 2 * (tri (q + 1) + (q + 1)) = (q + 2) * (q + 1)
    rw [Nat.mul_add, ih, Nat.mul_comm (q + 2) (q + 1), Nat.mul_add (q + 1) q 2, Nat.mul_comm (q + 1) 2]

theorem sum_congr {f g : Nat → Nat} (h : ∀ j, f j = g j) (k : Nat) : sum f k = sum g k := by
  have : f = g := funext h
  rw [this]

theorem sum_shift (f : Nat → Nat) (a : Nat) : ∀ k, sum f (a + k) = sum f a + sum (fun j => f (a + j)) k
  | 0 => rfl
  | k + 1 => by
    show sum f (a + k) + f (a + k) = sum f a + (sum (fun j => f (a + j)) k + f (a + k))
    rw [sum_shift f a k]; omega

theorem sum_add (f g : Nat → Nat) : ∀ k, sum (fun j => f j + g j) k = sum f k + sum g k
  | 0 => rfl
  | k + 1 => by
    show sum (fun j => f j + g j) k + (f k + g k) = sum f k + f k + (sum g k + g k)
    rw [sum_add f g k]; omega

theorem sum_mul (f : Nat → Nat) (a : Nat) : ∀ k, sum (fun j => f j * a) k = sum f k * a
  | 0 => (Nat.zero_mul a).symm
  | k + 1 => by
    show sum (fun j => f j * a) k + f k * a = (sum f k + f k) * a
    rw [sum_mul f a k, Nat.add_mul]

theorem sum_mono (f : Nat → Nat) {i k : Nat} (h : i ≤ k) : sum f i ≤ sum f k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem term_le_sum (f : Nat → Nat) {i k : Nat} (h : i < k) : f i ≤ sum f k :=
  Nat.le_trans (Nat.le_add_left _ _) (sum_mono f (show i + 1 ≤ k from h))

theorem periodic_mul {α : Type} {f : Nat → α} {L : Nat} (hf : ∀ j, f (j + L) = f j) :
    ∀ q j, f (q * L + j) = f j
  | 0, j => by rw [Nat.zero_mul, Nat.zero_add]
  | q + 1, j => by
    rw [show (q + 1) * L + j = q * L + j + L by rw [Nat.add_mul, Nat.one_mul]; omega, hf, periodic_mul hf q j]

/-- A sum of a function of period `L`, cut at `q * L + i`. -/
theorem sum_periodic {f : Nat → Nat} {L : Nat} (hf : ∀ j, f (j + L) = f j) (q i : Nat) :
    sum f (q * L + i) = q * sum f L + sum f i := by
  have cut : ∀ q k, sum f (q * L + k) = sum f (q * L) + sum f k := fun q k => by
    rw [sum_shift, sum_congr (periodic_mul hf q)]
  have whole : ∀ q, sum f (q * L) = q * sum f L := by
    intro q
    induction q with
    | zero => rw [Nat.zero_mul, Nat.zero_mul]; rfl
    | succ q ih => rw [Nat.add_mul, Nat.one_mul, cut, ih, Nat.add_mul, Nat.one_mul]
  rw [cut, whole]

/-- The sum over one period does not depend on where the period starts. -/
theorem sum_rotate {f : Nat → Nat} {L : Nat} (hf : ∀ j, f (j + L) = f j) :
    sum (fun j => f (j + 1)) L = sum f L := by
  have h1 : sum f (1 + L) = sum f 1 + sum (fun j => f (1 + j)) L := sum_shift f 1 L
  have h2 : sum f (1 + L) = sum f L + f L := by rw [Nat.add_comm 1 L]; rfl
  have h3 : sum f 1 = f 0 := by show 0 + f 0 = f 0; omega
  have h4 : f L = f 0 := by have := hf 0; rw [Nat.zero_add] at this; exact this
  have h5 : sum (fun j => f (1 + j)) L = sum (fun j => f (j + 1)) L := sum_congr (fun j => by rw [Nat.add_comm]) L
  omega

/-! ## The coefficients of a certificate -/

variable (c : MCert)

/-- The counter increment of round `j`. -/
def inc (j : Nat) : Nat := (c.ph j).yb - (c.ph (j + 1)).cY

/-- The counter offset after `i` rounds. -/
def off (i : Nat) : Nat := sum (inc c) i

/-- The block lengths met in the first `i` rounds. -/
def blk (i : Nat) : Nat := sum (fun j => (c.ph (j + 1)).blockLen) i

/-- The head steps of round `j` of the first cycle, started (at round 0) with parameter `n`. -/
def cost (n j : Nat) : Nat := (c.ph j).frameLen + (c.ph (j + 1)).blockLen * (n + off c j + (c.ph j).ga)

/-- The head steps of the first `i` rounds from parameter 0. -/
def base (i : Nat) : Nat := sum (cost c 0) i

/-- The closed form of the step count at the start of round `q * len + i`. -/
def stepsAt (q i : Nat) : Nat :=
  c.trLen + q * (base c c.len + blk c c.len * c.n0) + blk c c.len * (c.drift * tri q) + base c i +
    blk c i * (c.n0 + q * c.drift)

/-! ## Periodicity of the data -/

theorem ph_succ_add_len (j : Nat) : c.ph (j + c.len + 1) = c.ph (j + 1) := by
  rw [show j + c.len + 1 = j + 1 + c.len by omega, ph_add_len]

theorem ph_mul_add (q j : Nat) : c.ph (q * c.len + j) = c.ph j :=
  periodic_mul (f := c.ph) c.ph_add_len q j

theorem inc_add_len (j : Nat) : inc c (j + c.len) = inc c j := by
  simp only [inc, ph_add_len, ph_succ_add_len]

/-- The round state depends on the round only through its residue mod `len`. -/
theorem R_mod (r : Nat) : c.R r = c.R (r % c.len) := by
  funext n Z rs; simp only [R, ph_mod]

theorem R_mul_add (q i : Nat) : c.R (q * c.len + i) = c.R i := by
  funext n Z rs; simp only [R, ph_mul_add]

theorem off_closed (q i : Nat) : off c (q * c.len + i) = q * off c c.len + off c i :=
  sum_periodic (inc_add_len c) q i

/-- The offsets are NOT periodic: one more cycle adds the cycle offset (the increments `inc` are periodic). -/
theorem off_add_len (i : Nat) : off c (i + c.len) = off c i + off c c.len := by
  have := off_closed c 1 i
  rw [Nat.one_mul, Nat.one_mul, Nat.add_comm c.len i] at this
  rw [this]; omega

theorem off_mono {i k : Nat} (h : i ≤ k) : off c i ≤ off c k := sum_mono _ h

/-- `blk c len` is the sum of the block lengths of all phases. -/
theorem blk_len : blk c c.len = sum (fun j => (c.ph j).blockLen) c.len :=
  sum_rotate (f := fun j => (c.ph j).blockLen) (fun j => by simp only [ph_add_len])

/-! ## The counter value -/

theorem cY_le (h : ∀ i, c.phaseOk i = true) (i : Nat) : (c.ph (i + 1)).cY ≤ (c.ph i).yb := by
  have := h i
  simp only [phaseOk, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.2

/-- The phase tests force a nonempty phase list: with no phases every `ph i` is the default phase, whose
`frameLen` is 0, against the test `0 < frameLen`. -/
theorem len_pos_of_ok (h : ∀ i, c.phaseOk i = true) : 0 < c.len := by
  cases Nat.eq_zero_or_pos c.len with
  | inr hL => exact hL
  | inl h0 =>
    have hp : c.phases = [] := List.eq_nil_of_length_eq_zero h0
    have hph : c.ph 0 = default := by simp only [ph, hp]; rfl
    have := h 0
    simp only [phaseOk, Bool.and_eq_true, decide_eq_true_eq] at this
    have hf := this.1.2
    rw [hph] at hf
    exact absurd hf (Nat.lt_irrefl 0)

theorem nxt_eq (h : ∀ i, c.phaseOk i = true) (i n : Nat) : c.nxt i n = n + inc c i := by
  have := cY_le c h i
  simp only [nxt, inc]; omega

/-- The counter value at round `r` is `n0` plus the offset. -/
theorem nAt_eq (h : ∀ i, c.phaseOk i = true) : ∀ r, c.nAt r = c.n0 + off c r
  | 0 => rfl
  | r + 1 => by
    show c.nxt r (c.nAt r) = c.n0 + (sum (inc c) r + inc c r)
    rw [nxt_eq c h, nAt_eq h r]; simp only [off]; omega

theorem cnt_snoc : ∀ (k i n : Nat), c.cnt i (k + 1) n = c.nxt (i + k) (c.cnt i k n)
  | 0, _, _ => rfl
  | k + 1, i, n => by
    show c.cnt (i + 1) (k + 1) (c.nxt i n) = c.nxt (i + (k + 1)) (c.cnt (i + 1) k (c.nxt i n))
    rw [cnt_snoc k (i + 1) (c.nxt i n), show i + 1 + k = i + (k + 1) by omega]

theorem cnt_eq (h : ∀ i, c.phaseOk i = true) : ∀ k n, c.cnt 0 k n = n + off c k
  | 0, _ => rfl
  | k + 1, n => by
    rw [cnt_snoc, Nat.zero_add, nxt_eq c h, cnt_eq h k n]
    show n + off c k + inc c k = n + (sum (inc c) k + inc c k)
    simp only [off]; omega

/-- The drift is the offset of one full cycle. -/
theorem drift_eq (h : ∀ i, c.phaseOk i = true) : c.drift = off c c.len := by
  rw [drift, cnt_eq c h, Nat.zero_add]

/-- **Counter value, closed form**: affine in the cycle number `q`, with offsets depending only on `i`. -/
theorem nAt_closed (h : ∀ i, c.phaseOk i = true) (q i : Nat) :
    c.nAt (q * c.len + i) = c.n0 + q * c.drift + off c i := by
  rw [nAt_eq c h, off_closed, drift_eq c h]; omega

theorem nAt_cycle (h : ∀ i, c.phaseOk i = true) (q : Nat) : c.nAt (q * c.len) = c.n0 + q * c.drift := by
  have := nAt_closed c h q 0
  rw [Nat.add_zero] at this
  rw [this]; rfl

/-- **Counter value, by quotient and residue of the round.** -/
theorem nAt_divmod (h : ∀ i, c.phaseOk i = true) (r : Nat) :
    c.nAt r = c.n0 + r / c.len * c.drift + off c (r % c.len) := by
  have := nAt_closed c h (r / c.len) (r % c.len)
  rw [Nat.div_add_mod'] at this
  exact this

/-! ## The head-step count -/

theorem steps_sum : ∀ r, c.steps r = c.trLen + sum (fun j => c.phaseLen j (c.nAt j)) r
  | 0 => rfl
  | r + 1 => by
    show c.steps r + c.phaseLen r (c.nAt r) = c.trLen + (sum (fun j => c.phaseLen j (c.nAt j)) r + c.phaseLen r (c.nAt r))
    rw [steps_sum r]; omega

theorem steps_cost (h : ∀ i, c.phaseOk i = true) (r : Nat) : c.steps r = c.trLen + sum (cost c c.n0) r := by
  rw [steps_sum]
  congr 1
  exact sum_congr (fun j => by simp only [phaseLen, cost, nAt_eq c h]) r

theorem cost_add (n m j : Nat) : cost c (n + m) j = cost c n j + (c.ph (j + 1)).blockLen * m := by
  simp only [cost]
  rw [show n + m + off c j + (c.ph j).ga = n + off c j + (c.ph j).ga + m by omega, Nat.mul_add]
  omega

/-- Round `q * len + j` costs what round `j` costs from a parameter larger by `q` cycle offsets. -/
theorem cost_shift (n q j : Nat) : cost c n (q * c.len + j) = cost c (n + q * off c c.len) j := by
  simp only [cost]
  rw [show q * c.len + j + 1 = q * c.len + (j + 1) by omega, ph_mul_add, ph_mul_add, off_closed,
    show n + (q * off c c.len + off c j) = n + q * off c c.len + off c j by omega]

/-- The first `k` rounds from parameter `n`: affine in `n`. -/
theorem sum_cost (n k : Nat) : sum (cost c n) k = base c k + blk c k * n := by
  have e : ∀ j, cost c n j = cost c 0 j + (c.ph (j + 1)).blockLen * n := fun j => by
    have := cost_add c 0 n j
    rw [Nat.zero_add] at this
    exact this
  rw [sum_congr e, sum_add, sum_mul]; rfl

theorem sum_cost_cut (n q k : Nat) :
    sum (cost c n) (q * c.len + k) = sum (cost c n) (q * c.len) + base c k + blk c k * (n + q * off c c.len) := by
  rw [sum_shift, sum_congr (cost_shift c n q), sum_cost c (n + q * off c c.len) k]; omega

theorem sum_cost_cycles (n : Nat) : ∀ q,
    sum (cost c n) (q * c.len) = q * (base c c.len + blk c c.len * n) + blk c c.len * (off c c.len * tri q)
  | 0 => by simp only [Nat.zero_mul, tri, Nat.mul_zero]; rfl
  | q + 1 => by
    rw [show (q + 1) * c.len = q * c.len + c.len by rw [Nat.add_mul, Nat.one_mul], sum_cost_cut, sum_cost_cycles n q]
    show _ = (q + 1) * (base c c.len + blk c c.len * n) + blk c c.len * (off c c.len * (tri q + q))
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add (off c c.len), Nat.mul_add (blk c c.len),
      Nat.mul_add (blk c c.len) (off c c.len * tri q), Nat.mul_comm q (off c c.len)]
    omega

/-- **Head steps, closed form**: on each residue class `i`, a quadratic polynomial in the cycle number `q`
(through `tri q = q (q - 1) / 2`). -/
theorem steps_closed (h : ∀ i, c.phaseOk i = true) (q i : Nat) : c.steps (q * c.len + i) = stepsAt c q i := by
  rw [steps_cost c h, sum_cost_cut, sum_cost_cycles, stepsAt, drift_eq c h]; omega

theorem steps_divmod (h : ∀ i, c.phaseOk i = true) (r : Nat) : c.steps r = stepsAt c (r / c.len) (r % c.len) := by
  have := steps_closed c h (r / c.len) (r % c.len)
  rw [Nat.div_add_mod'] at this
  exact this

/-- The closed form with collected coefficients and no `tri`: constant term, coefficient of `q`, and
`blk c len * drift` on `q (q - 1)`, i.e. leading coefficient `blk c len * drift / 2`. -/
theorem two_stepsAt (q i : Nat) :
    2 * stepsAt c q i =
      2 * (c.trLen + base c i + blk c i * c.n0) +
      2 * (q * (base c c.len + blk c c.len * c.n0 + blk c i * c.drift)) +
      blk c c.len * c.drift * (q * (q - 1)) := by
  rw [← two_tri, stepsAt]
  have e1 : blk c c.len * c.drift * (2 * tri q) = 2 * (blk c c.len * (c.drift * tri q)) := by
    rw [Nat.mul_left_comm _ 2, Nat.mul_assoc]
  have e2 : q * (base c c.len + blk c c.len * c.n0 + blk c i * c.drift) =
      q * (base c c.len + blk c c.len * c.n0) + blk c i * (q * c.drift) := by
    rw [Nat.mul_add q, Nat.mul_left_comm q]
  rw [e1, e2, Nat.mul_add (blk c i)]
  omega

/-- The step count of `k` phases from phase 0: one more phase at the end. -/
theorem lenK_snoc : ∀ (k i n : Nat), c.lenK i (k + 1) n = c.lenK i k n + c.phaseLen (i + k) (c.cnt i k n)
  | 0, _, _ => by simp only [lenK, cnt, Nat.add_zero, Nat.zero_add]
  | k + 1, i, n => by
    show c.phaseLen i n + c.lenK (i + 1) (k + 1) (c.nxt i n) =
      c.phaseLen i n + c.lenK (i + 1) k (c.nxt i n) + c.phaseLen (i + (k + 1)) (c.cnt (i + 1) k (c.nxt i n))
    rw [lenK_snoc k (i + 1) (c.nxt i n), show i + 1 + k = i + (k + 1) by omega]; omega

/-- **`k` phases from phase 0 and parameter `n`** take `base c k + blk c k * n` head steps; with `k = len` this
is the length of the cycle of `MCert.cycle`. -/
theorem lenK_closed (h : ∀ i, c.phaseOk i = true) (n : Nat) : ∀ k, c.lenK 0 k n = base c k + blk c k * n
  | 0 => by simp only [lenK, base, blk, sum]; omega
  | k + 1 => by
    rw [lenK_snoc, lenK_closed h n k, Nat.zero_add, cnt_eq c h, ← sum_cost, ← sum_cost]
    show _ = sum (cost c n) k + cost c n k
    simp only [phaseLen, cost]

/-! ## Degree one in round coordinates -/

/-- **Degree one.**  Shifting the round by one cycle adds the drift to the counter and leaves the phase (the
whole round-state former) unchanged: the map `r ↦ (phase, counter)` is periodic plus affine. -/
theorem degree_one (h : ∀ i, c.phaseOk i = true) (r : Nat) :
    c.nAt (r + c.len) = c.nAt r + c.drift ∧ c.R (r + c.len) = c.R r := by
  refine ⟨?_, c.R_period r⟩
  have h1 := nAt_closed c h 1 r
  rw [Nat.one_mul, Nat.one_mul, Nat.add_comm c.len r] at h1
  rw [h1, nAt_eq c h r]; omega

/-- The first difference of the counter is the increment, which has period `len`. -/
theorem nAt_succ (h : ∀ i, c.phaseOk i = true) (r : Nat) :
    c.nAt (r + 1) = c.nAt r + inc c r ∧ inc c (r + c.len) = inc c r :=
  ⟨nxt_eq c h r _, inc_add_len c r⟩

/-- **Linear bound**: the counter grows at most by the drift per round (in fact per cycle). -/
theorem nAt_le_linear (h : ∀ i, c.phaseOk i = true) (r : Nat) :
    c.n0 + r / c.len * c.drift ≤ c.nAt r ∧ c.nAt r ≤ c.n0 + (r / c.len + 1) * c.drift ∧
      c.nAt r ≤ c.n0 + (r + 1) * c.drift := by
  have hL := len_pos_of_ok c h
  have e := nAt_divmod c h r
  have h1 : off c (r % c.len) ≤ c.drift := by
    rw [drift_eq c h]; exact off_mono c (Nat.le_of_lt (Nat.mod_lt _ hL))
  have h2 : r / c.len * c.drift ≤ r * c.drift := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  exact ⟨by omega, by omega, by omega⟩

/-- The sum of the `yb` fields over one cycle: a bound for every one-round increment. -/
def ybTot : Nat := sum (fun j => (c.ph j).yb) c.len

theorem yb_le (r : Nat) : (c.ph r).yb ≤ ybTot c := by
  cases Nat.eq_zero_or_pos c.len with
  | inl h0 =>
    have hp : c.phases = [] := List.eq_nil_of_length_eq_zero h0
    have : c.ph r = default := by simp only [ph, hp]; rfl
    rw [this]; exact Nat.zero_le _
  | inr hL =>
    rw [← c.ph_mod r]
    exact term_le_sum (fun j => (c.ph j).yb) (Nat.mod_lt _ hL)

theorem nAt_le_ybTot : ∀ r, c.nAt r ≤ c.n0 + ybTot c * r
  | 0 => Nat.le_refl _
  | r + 1 => by
    have ih := nAt_le_ybTot r
    have hy := yb_le c r
    show c.nAt r + (c.ph r).yb - (c.ph (r + 1)).cY ≤ c.n0 + ybTot c * (r + 1)
    rw [Nat.mul_add, Nat.mul_one]; omega

/-- **No superlinear counter growth**, for every `MCert` (no hypothesis): the counter value is bounded by an
affine function of the round. -/
theorem no_superlinear : ∃ a b, ∀ r, c.nAt r ≤ a + b * r := ⟨c.n0, ybTot c, nAt_le_ybTot c⟩

/-! ## Definability in round coordinates -/

/-- **The graph of the counter**, quantifier-free with quotient and residue by the constant `len`. -/
theorem nAt_graph_qf (h : ∀ i, c.phaseOk i = true) (r n : Nat) :
    c.nAt r = n ↔ n = c.n0 + off c (r % c.len) + r / c.len * c.drift := by
  rw [nAt_divmod c h r]
  exact ⟨fun e => by omega, fun e => by omega⟩

/-- **The graph of the counter** by linear arithmetic with residues. -/
theorem nAt_graph (h : ∀ i, c.phaseOk i = true) (r n : Nat) :
    c.nAt r = n ↔ ∃ q i, r = q * c.len + i ∧ i < c.len ∧ n = c.n0 + off c i + q * c.drift := by
  have hL := len_pos_of_ok c h
  constructor
  · intro e
    exact ⟨r / c.len, r % c.len, (Nat.div_add_mod' r c.len).symm, Nat.mod_lt _ hL, (nAt_graph_qf c h r n).1 e⟩
  · rintro ⟨q, i, rfl, _, rfl⟩
    rw [nAt_closed c h]; omega

/-- **The set of counter values** is a finite union of arithmetic progressions with common difference `drift`. -/
theorem nAt_range (h : ∀ i, c.phaseOk i = true) (n : Nat) :
    (∃ r, c.nAt r = n) ↔ ∃ i q, i < c.len ∧ n = c.n0 + off c i + q * c.drift := by
  constructor
  · rintro ⟨r, e⟩
    obtain ⟨q, i, _, hi, hn⟩ := (nAt_graph c h r n).1 e
    exact ⟨i, q, hi, hn⟩
  · rintro ⟨i, q, hi, hn⟩
    exact ⟨q * c.len + i, (nAt_graph c h _ n).2 ⟨q, i, rfl, hi, hn⟩⟩

/-- **The rounds with phase index `j`** are the arithmetic progression `j + len * ℕ`. -/
theorem phase_rounds {j : Nat} (hj : j < c.len) (r : Nat) : r % c.len = j ↔ ∃ q, r = q * c.len + j := by
  constructor
  · intro e
    exact ⟨r / c.len, by rw [← e]; exact (Nat.div_add_mod' r c.len).symm⟩
  · rintro ⟨q, rfl⟩
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]

/-- **The graph of the step count**: on residue class `i`, the quadratic `stepsAt c · i`. -/
theorem steps_graph (h : ∀ i, c.phaseOk i = true) (r t : Nat) :
    c.steps r = t ↔ ∃ q i, r = q * c.len + i ∧ i < c.len ∧ t = stepsAt c q i := by
  have hL := len_pos_of_ok c h
  constructor
  · intro e
    exact ⟨r / c.len, r % c.len, (Nat.div_add_mod' r c.len).symm, Nat.mod_lt _ hL,
      by rw [← e]; exact steps_divmod c h r⟩
  · rintro ⟨q, i, rfl, _, rfl⟩
    exact steps_closed c h q i

/-- **The set of step times** at which a round starts is the union of the images of `len` quadratics. -/
theorem steps_image (h : ∀ i, c.phaseOk i = true) (t : Nat) :
    (∃ r, c.steps r = t) ↔ ∃ i q, i < c.len ∧ t = stepsAt c q i := by
  constructor
  · rintro ⟨r, e⟩
    obtain ⟨q, i, _, hi, ht⟩ := (steps_graph c h r t).1 e
    exact ⟨i, q, hi, ht⟩
  · rintro ⟨i, q, hi, ht⟩
    exact ⟨q * c.len + i, (steps_graph c h _ t).2 ⟨q, i, rfl, hi, ht⟩⟩

/-! ## Head-step coordinates are quadratic, not additive -/

theorem stepsAt_second_diff (q i : Nat) :
    stepsAt c (q + 2) i + stepsAt c q i = 2 * stepsAt c (q + 1) i + blk c c.len * c.drift := by
  simp only [stepsAt]
  show c.trLen + (q + 2) * (base c c.len + blk c c.len * c.n0) + blk c c.len * (c.drift * (tri q + q + (q + 1))) +
      base c i + blk c i * (c.n0 + (q + 1 + 1) * c.drift) +
      (c.trLen + q * (base c c.len + blk c c.len * c.n0) + blk c c.len * (c.drift * tri q) + base c i +
        blk c i * (c.n0 + q * c.drift)) =
    2 * (c.trLen + (q + 1) * (base c c.len + blk c c.len * c.n0) + blk c c.len * (c.drift * (tri q + q)) +
      base c i + blk c i * (c.n0 + (q + 1) * c.drift)) + blk c c.len * c.drift
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-- **The second difference of the step count over cycles is the constant `blk c len * drift`.** -/
theorem steps_second_diff (h : ∀ i, c.phaseOk i = true) (r : Nat) :
    c.steps (r + 2 * c.len) + c.steps r = 2 * c.steps (r + c.len) + blk c c.len * c.drift := by
  have e0 := Nat.div_add_mod' r c.len
  have e1 : r + c.len = (r / c.len + 1) * c.len + r % c.len := by rw [Nat.add_mul, Nat.one_mul]; omega
  have e2 : r + 2 * c.len = (r / c.len + 2) * c.len + r % c.len := by rw [Nat.add_mul]; omega
  rw [e2, e1, steps_closed c h, steps_closed c h, steps_divmod c h r]
  exact stepsAt_second_diff c _ _

/-- **Step times are not additive.**  If some block has positive length and the drift is positive, the head-step
times of the returns to phase 0 are not an arithmetic progression, while the counter values there are
(`nAt_cycle`). -/
theorem steps_not_affine (h : ∀ i, c.phaseOk i = true) (hpos : 0 < blk c c.len * c.drift) :
    ¬ ∃ a b, ∀ q, c.steps (q * c.len) = a + b * q := by
  rintro ⟨a, b, e⟩
  have h0 := e 0
  have h1 := e 1
  have h2 := e 2
  have hd := steps_second_diff c h 0
  rw [Nat.zero_mul] at h0
  rw [Nat.one_mul] at h1
  rw [Nat.zero_add, Nat.zero_add, h0, h1, h2] at hd
  omega

/-! ## Polarization: multiplication from the return-time function and addition

OBSERVER-LEVEL definability.  `ret c q` is the head-step time of the `q`-th return to phase 0.  The theorems below
say that the graph of multiplication on `Nat` is cut out by an equation between sums of values of `ret c`.  They
are statements about the arithmetic of one function `Nat → Nat` read off a certificate; they do NOT say that the
certified term, or any term, computes a product or tests anything. -/

/-- The head-step time of the `q`-th return to phase 0. -/
def ret (q : Nat) : Nat := c.steps (q * c.len)

theorem tri_add (x : Nat) : ∀ y, tri (x + y) = tri x + tri y + x * y
  | 0 => rfl
  | y + 1 => by
    show tri (x + y) + (x + y) = tri x + (tri y + y) + x * (y + 1)
    rw [tri_add x y, Nat.mul_add, Nat.mul_one]; omega

/-- The return times: constant, linear and triangular part. -/
theorem ret_eq (h : ∀ i, c.phaseOk i = true) (q : Nat) :
    ret c q = c.trLen + q * (base c c.len + blk c c.len * c.n0) + blk c c.len * c.drift * tri q := by
  have e := steps_closed c h q 0
  rw [Nat.add_zero] at e
  rw [ret, e, stepsAt, Nat.mul_assoc]
  show _ + 0 + 0 * _ = _
  rw [Nat.zero_mul]; rfl

/-- **Polarization identity**: the defect of additivity of the return times is the product, scaled by the
second difference `blk c len * drift`. -/
theorem ret_add (h : ∀ i, c.phaseOk i = true) (x y : Nat) :
    ret c (x + y) + ret c 0 = ret c x + ret c y + blk c c.len * c.drift * (x * y) := by
  have ex := ret_eq c h x
  have ey := ret_eq c h y
  have exy := ret_eq c h (x + y)
  have e0 : ret c 0 = c.trLen := by rw [ret_eq c h, Nat.zero_mul]; rfl
  rw [tri_add, Nat.add_mul, Nat.mul_add (blk c c.len * c.drift), Nat.mul_add (blk c c.len * c.drift)] at exy
  rw [exy, ex, ey, e0]; omega

/-- **Multiplication from the return times and addition** (quantifier-free; only `+`, `=`, the numeral 1 and
`ret c`).  Needs a positive second difference `blk c len * drift`. -/
theorem mul_def (h : ∀ i, c.phaseOk i = true) (hpos : 0 < blk c c.len * c.drift) (x y z : Nat) :
    z = x * y ↔ ret c (x + y) + ret c z + ret c 1 = ret c x + ret c y + ret c (z + 1) := by
  have h1 := ret_add c h x y
  have h2 := ret_add c h z 1
  rw [Nat.mul_one] at h2
  constructor
  · intro e
    rw [← e] at h1
    omega
  · intro e
    have : blk c c.len * c.drift * z = blk c c.len * c.drift * (x * y) := by omega
    exact Nat.eq_of_mul_eq_mul_left hpos this

/-- The same with an explicit witness `w` for the scaled product, in the shape `∃ …`. -/
theorem mul_def_ex (h : ∀ i, c.phaseOk i = true) (hpos : 0 < blk c c.len * c.drift) (x y z : Nat) :
    z = x * y ↔ ∃ w, ret c (z + 1) + ret c 0 = ret c z + ret c 1 + w ∧
      ret c (x + y) + ret c 0 = ret c x + ret c y + w := by
  have h1 := ret_add c h x y
  have h2 := ret_add c h z 1
  rw [Nat.mul_one] at h2
  constructor
  · intro e
    rw [← e] at h1
    exact ⟨_, h2, h1⟩
  · rintro ⟨w, e2, e1⟩
    have : blk c c.len * c.drift * z = blk c c.len * c.drift * (x * y) := by omega
    exact Nat.eq_of_mul_eq_mul_left hpos this

/-- **Squaring from the return times and addition.** -/
theorem sq_def (h : ∀ i, c.phaseOk i = true) (hpos : 0 < blk c c.len * c.drift) (x z : Nat) :
    z = x * x ↔ ret c (x + x) + ret c z + ret c 1 = ret c x + ret c x + ret c (z + 1) :=
  mul_def c h hpos x x z

/-! ## The step-time set contains no infinite arithmetic progression

The gap argument, in cycle form.  Consecutive step times need not have growing gaps (a phase with `blockLen = 0`
gives a constant gap once per cycle), but `len` consecutive ones span a growing interval (`cycle_gap`). -/

theorem steps_lt_succ (h : ∀ i, c.phaseOk i = true) (r : Nat) : c.steps r < c.steps (r + 1) := by
  have hf : 0 < (c.ph r).frameLen := by
    have := h r; simp only [phaseOk, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.2
  show c.steps r < c.steps r + c.phaseLen r (c.nAt r)
  simp only [phaseLen]; omega

theorem steps_mono (h : ∀ i, c.phaseOk i = true) {a b : Nat} (hab : a ≤ b) : c.steps a ≤ c.steps b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (steps_lt_succ c h _))

/-- The step count is strictly increasing, so it reflects the order. -/
theorem lt_of_steps_lt (h : ∀ i, c.phaseOk i = true) {a b : Nat} (hs : c.steps a < c.steps b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact absurd (steps_mono c h hge) (Nat.not_le_of_gt hs)

theorem stepsAt_succ (q i : Nat) :
    stepsAt c (q + 1) i =
      stepsAt c q i + (base c c.len + blk c c.len * c.n0) + blk c c.len * (c.drift * q) + blk c i * c.drift := by
  simp only [stepsAt]
  show c.trLen + (q + 1) * (base c c.len + blk c c.len * c.n0) + blk c c.len * (c.drift * (tri q + q)) +
      base c i + blk c i * (c.n0 + (q + 1) * c.drift) = _
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
  omega

/-- **Cycle gap**: `len` rounds after round `r` take at least `blk c len * drift * (r / len)` head steps. -/
theorem cycle_gap (h : ∀ i, c.phaseOk i = true) (r : Nat) :
    c.steps r + blk c c.len * c.drift * (r / c.len) ≤ c.steps (r + c.len) := by
  have e0 := Nat.div_add_mod' r c.len
  have e1 : r + c.len = (r / c.len + 1) * c.len + r % c.len := by rw [Nat.add_mul, Nat.one_mul]; omega
  rw [e1, steps_closed c h, steps_divmod c h r, stepsAt_succ, Nat.mul_assoc]
  omega

/-- Along an arithmetic progression inside the step-time set, the rounds advance at least as fast as the index. -/
theorem progression_rounds (h : ∀ i, c.phaseOk i = true) {a p : Nat} (hp : 0 < p)
    (H : ∀ k, ∃ r, c.steps r = a + p * k) {r0 k0 : Nat} (h0 : c.steps r0 = a + p * k0) :
    ∀ j, ∃ r, c.steps r = a + p * (k0 + j) ∧ r0 + j ≤ r
  | 0 => ⟨r0, h0, Nat.le_refl _⟩
  | j + 1 => by
    obtain ⟨r, hr, hle⟩ := progression_rounds h hp H h0 j
    obtain ⟨r', hr'⟩ := H (k0 + (j + 1))
    have hlt : c.steps r < c.steps r' := by
      rw [hr, hr', show k0 + (j + 1) = k0 + j + 1 from rfl, Nat.mul_succ]; omega
    have := lt_of_steps_lt c h hlt
    exact ⟨r', hr', by omega⟩

/-- **No infinite arithmetic progression.**  If some block has positive length and the drift is positive, the set
of head-step times at which a round starts contains no infinite arithmetic progression `a, a + p, a + 2 p, …`
(`0 < p`). -/
theorem no_progression (h : ∀ i, c.phaseOk i = true) (hpos : 0 < blk c c.len * c.drift) :
    ¬ ∃ a p, 0 < p ∧ ∀ k, ∃ r, c.steps r = a + p * k := by
  rintro ⟨a, p, hp, H⟩
  have hL := len_pos_of_ok c h
  obtain ⟨r0, h0⟩ := H 0
  obtain ⟨r1, h1, hle1⟩ := progression_rounds c h hp H h0 ((p * c.len + 1) * c.len)
  obtain ⟨r2, h2, hle2⟩ := progression_rounds c h hp H h1 c.len
  have hq : p * c.len + 1 ≤ r1 / c.len := (Nat.le_div_iff_mul_le hL).2 (by omega)
  have hg := cycle_gap c h r1
  have hm := steps_mono c h hle2
  have hbig : p * c.len + 1 ≤ blk c c.len * c.drift * (r1 / c.len) :=
    Nat.le_trans hq (Nat.le_mul_of_pos_left _ hpos)
  rw [Nat.mul_add] at h2
  omega

/-- A set closed under `+ p` above `N` contains a progression of difference `p`. -/
theorem periodic_progression (h : ∀ i, c.phaseOk i = true) {N p : Nat}
    (H : ∀ t, N ≤ t → ((∃ r, c.steps r = t) ↔ ∃ r, c.steps r = t + p)) :
    ∀ k, ∃ r, c.steps r = c.steps N + p * k
  | 0 => ⟨N, rfl⟩
  | k + 1 => by
    have hN : N ≤ c.steps N + p * k := Nat.le_trans (steps_ge h N) (Nat.le_add_right _ _)
    obtain ⟨r, hr⟩ := (H _ hN).1 (periodic_progression h H k)
    exact ⟨r, by rw [hr, Nat.mul_succ, Nat.add_assoc]⟩

/-- **The step-time set is not ultimately periodic** (same hypotheses): there are no threshold `N` and period
`p > 0` with `t ∈ S ↔ t + p ∈ S` for all `t ≥ N`, where `S = {c.steps r}`.  Only the direction `→` is used. -/
theorem not_ultimately_periodic (h : ∀ i, c.phaseOk i = true) (hpos : 0 < blk c c.len * c.drift) :
    ¬ ∃ N p, 0 < p ∧ ∀ t, N ≤ t → ((∃ r, c.steps r = t) ↔ ∃ r, c.steps r = t + p) := by
  rintro ⟨N, p, hp, H⟩
  exact no_progression c h hpos ⟨c.steps N, p, hp, periodic_progression c h H⟩

/-! ## The run in closed form -/

theorem ok_of_check {t : Term} (h : check c t = true) : 0 < c.len ∧ ∀ i, c.phaseOk i = true := by
  refine ⟨?_, c.phaseOk_all h⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem ok_of_checkPath {p : List (Nat × Nat)} {t : Term} (h : checkPath (fun v => check c v) p t = true) :
    0 < c.len ∧ ∀ i, c.phaseOk i = true := by
  unfold checkPath at h
  cases hv : follow p t with
  | none => rw [hv] at h; cases h
  | some v => rw [hv] at h; exact ok_of_check c h

/-- **The certified run in closed form**: after exactly `stepsAt c q i` head steps the run of `t` is at the round
state of phase `i` with parameter `n0 + q * drift + off c i`. -/
theorem orbit_closed {t : Term} (h : check c t = true) (q i : Nat) :
    Hd (stepsAt c q i) t
      (c.R i (c.n0 + q * c.drift + off c i) (c.stateAt t (q * c.len + i)).1 (c.stateAt t (q * c.len + i)).2) := by
  have hall := (ok_of_check c h).2
  have hr := run h (q * c.len + i)
  rw [steps_closed c hall, nAt_closed c hall, R_mul_add] at hr
  exact hr

/-! ## The one-phase case (`RoundCert`) -/

/-- A checked `RoundCert` certificate, as a one-phase `MCert`: counter `m0 + r`, and
`steps r = trLen + r * (frameLen + blockLen * m0) + blockLen * tri r`. -/
theorem ofRound_arith {c : RoundCert.Cert} {t : Term} (h : RoundCert.check c t = true) (r : Nat) :
    (ofRound c).nAt r = c.m0 + r ∧
      c.steps r = c.trLen + r * (c.frameLen + c.blockLen * c.m0) + c.blockLen * tri r := by
  have hall := (ok_of_check _ (check_ofRound h)).2
  have hi : inc (ofRound c) 0 = 1 := by simp only [inc, ofRound_ph]
  have hd : (ofRound c).drift = 1 := by
    rw [drift_eq _ hall]; show 0 + inc (ofRound c) 0 = 1; rw [hi]
  have hb : blk (ofRound c) 1 = c.blockLen := by
    show 0 + ((ofRound c).ph (0 + 1)).blockLen = c.blockLen
    rw [ofRound_ph]; exact Nat.zero_add _
  have hc : base (ofRound c) 1 = c.frameLen := by
    show 0 + cost (ofRound c) 0 0 = c.frameLen
    simp only [cost, ofRound_ph, off, sum]; omega
  have hlen : (ofRound c).len = 1 := rfl
  have h1 := nAt_closed _ hall r 0
  have h2 := steps_closed _ hall r 0
  rw [hlen, Nat.mul_one, Nat.add_zero] at h1 h2
  rw [steps_ofRound] at h2
  simp only [stepsAt, hlen, hd, hb, hc, Nat.one_mul, Nat.mul_one] at h1 h2
  refine ⟨by rw [h1]; show c.m0 + r + 0 = c.m0 + r; omega, ?_⟩
  rw [h2]
  show c.trLen + r * (c.frameLen + c.blockLen * c.m0) + c.blockLen * tri r + 0 + 0 * (c.m0 + r) = _
  omega

/-! ## Instances -/

/-- Spine 21 (`MultiCert.c21`, two phases): the coefficients. -/
theorem coeff21 : c21.len = 2 ∧ c21.drift = 1 ∧ off c21 1 = 1 ∧ base c21 1 = 15 ∧ blk c21 1 = 8 ∧
    base c21 2 = 37 ∧ blk c21 2 = 16 := by decide

/-- Spine 21: counter and head steps at every round (cycle `q`, residue 0 and 1); cycle length `37 + 16 n`. -/
theorem arith21 (q : Nat) :
    c21.nAt (q * 2) = q ∧ c21.nAt (q * 2 + 1) = q + 1 ∧
    c21.steps (q * 2) = 14 + 37 * q + 16 * tri q ∧
    c21.steps (q * 2 + 1) = 29 + 45 * q + 16 * tri q ∧
    ∀ n, c21.lenK 0 c21.len n = 37 + 16 * n := by
  have hall := (ok_of_checkPath c21 check21).2
  obtain ⟨hl, hd, ho, hb1, hk1, hb2, hk2⟩ := coeff21
  have n0 := nAt_closed c21 hall q 0
  have n1 := nAt_closed c21 hall q 1
  have s0 := steps_closed c21 hall q 0
  have s1 := steps_closed c21 hall q 1
  have hc := fun n => lenK_closed c21 hall n c21.len
  have hn : c21.n0 = 0 := rfl
  have ht : c21.trLen = 14 := rfl
  have ho0 : off c21 0 = 0 := rfl
  have hb0 : base c21 0 = 0 := rfl
  have hk0 : blk c21 0 = 0 := rfl
  simp only [stepsAt, hl, hd, ho, hb1, hk1, hb2, hk2, hn, ht, ho0, hb0, hk0, Nat.add_zero] at n0 n1 s0 s1 hc
  refine ⟨by omega, by omega, by omega, by omega, fun n => by rw [hl]; exact hc n⟩

/-- Spine 32 (`MultiCert.c32`, two phases): the coefficients. -/
theorem coeff32 : c32.len = 2 ∧ c32.drift = 1 ∧ off c32 1 = 0 ∧ base c32 1 = 3 ∧ blk c32 1 = 2 ∧
    base c32 2 = 10 ∧ blk c32 2 = 4 := by decide

/-- Spine 32: counter and head steps at every round; cycle length `10 + 4 n`. -/
theorem arith32 (q : Nat) :
    c32.nAt (q * 2) = q + 1 ∧ c32.nAt (q * 2 + 1) = q + 1 ∧
    c32.steps (q * 2) = 9 + 14 * q + 4 * tri q ∧
    c32.steps (q * 2 + 1) = 14 + 16 * q + 4 * tri q ∧
    ∀ n, c32.lenK 0 c32.len n = 10 + 4 * n := by
  have hall := (ok_of_checkPath c32 check32).2
  obtain ⟨hl, hd, ho, hb1, hk1, hb2, hk2⟩ := coeff32
  have n0 := nAt_closed c32 hall q 0
  have n1 := nAt_closed c32 hall q 1
  have s0 := steps_closed c32 hall q 0
  have s1 := steps_closed c32 hall q 1
  have hc := fun n => lenK_closed c32 hall n c32.len
  have hn : c32.n0 = 1 := rfl
  have ht : c32.trLen = 9 := rfl
  have ho0 : off c32 0 = 0 := rfl
  have hb0 : base c32 0 = 0 := rfl
  have hk0 : blk c32 0 = 0 := rfl
  simp only [stepsAt, hl, hd, ho, hb1, hk1, hb2, hk2, hn, ht, ho0, hb0, hk0, Nat.add_zero] at n0 n1 s0 s1 hc
  refine ⟨by omega, by omega, by omega, by omega, fun n => by rw [hl]; exact hc n⟩

/-- Spine 36 (`MultiCert.c36`, two phases): the coefficients. -/
theorem coeff36 : c36.len = 2 ∧ c36.drift = 1 ∧ off c36 1 = 0 ∧ base c36 1 = 4 ∧ blk c36 1 = 2 ∧
    base c36 2 = 12 ∧ blk c36 2 = 4 := by decide

/-- Spine 36: counter and head steps at every round; cycle length `12 + 4 n`. -/
theorem arith36 (q : Nat) :
    c36.nAt (q * 2) = q + 1 ∧ c36.nAt (q * 2 + 1) = q + 1 ∧
    c36.steps (q * 2) = 6 + 16 * q + 4 * tri q ∧
    c36.steps (q * 2 + 1) = 12 + 18 * q + 4 * tri q ∧
    ∀ n, c36.lenK 0 c36.len n = 12 + 4 * n := by
  have hall := (ok_of_checkPath c36 check36).2
  obtain ⟨hl, hd, ho, hb1, hk1, hb2, hk2⟩ := coeff36
  have n0 := nAt_closed c36 hall q 0
  have n1 := nAt_closed c36 hall q 1
  have s0 := steps_closed c36 hall q 0
  have s1 := steps_closed c36 hall q 1
  have hc := fun n => lenK_closed c36 hall n c36.len
  have hn : c36.n0 = 1 := rfl
  have ht : c36.trLen = 6 := rfl
  have ho0 : off c36 0 = 0 := rfl
  have hb0 : base c36 0 = 0 := rfl
  have hk0 : blk c36 0 = 0 := rfl
  simp only [stepsAt, hl, hd, ho, hb1, hk1, hb2, hk2, hn, ht, ho0, hb0, hk0, Nat.add_zero] at n0 n1 s0 s1 hc
  refine ⟨by omega, by omega, by omega, by omega, fun n => by rw [hl]; exact hc n⟩

/-- `LinearCerts.c09` (three phases): the coefficients. -/
theorem coeff09 : LinearCerts.c09.len = 3 ∧ LinearCerts.c09.drift = 1 ∧
    off LinearCerts.c09 1 = 0 ∧ off LinearCerts.c09 2 = 1 ∧
    base LinearCerts.c09 1 = 4 ∧ base LinearCerts.c09 2 = 10 ∧ base LinearCerts.c09 3 = 26 ∧
    blk LinearCerts.c09 1 = 4 ∧ blk LinearCerts.c09 2 = 8 ∧ blk LinearCerts.c09 3 = 12 := by decide

/-- `LinearCerts.c09` (three phases, drift 1): counter and head steps at every round; cycle length `26 + 12 n`. -/
theorem arith09 (q : Nat) :
    LinearCerts.c09.nAt (q * 3) = q ∧ LinearCerts.c09.nAt (q * 3 + 1) = q ∧ LinearCerts.c09.nAt (q * 3 + 2) = q + 1 ∧
    LinearCerts.c09.steps (q * 3) = 5 + 26 * q + 12 * tri q ∧
    LinearCerts.c09.steps (q * 3 + 1) = 9 + 30 * q + 12 * tri q ∧
    LinearCerts.c09.steps (q * 3 + 2) = 15 + 34 * q + 12 * tri q ∧
    ∀ n, LinearCerts.c09.lenK 0 LinearCerts.c09.len n = 26 + 12 * n := by
  have hall := (ok_of_checkPath LinearCerts.c09 LinearCerts.check09).2
  obtain ⟨hl, hd, ho1, ho2, hb1, hb2, hb3, hk1, hk2, hk3⟩ := coeff09
  have n0 := nAt_closed LinearCerts.c09 hall q 0
  have n1 := nAt_closed LinearCerts.c09 hall q 1
  have n2 := nAt_closed LinearCerts.c09 hall q 2
  have s0 := steps_closed LinearCerts.c09 hall q 0
  have s1 := steps_closed LinearCerts.c09 hall q 1
  have s2 := steps_closed LinearCerts.c09 hall q 2
  have hc := fun n => lenK_closed LinearCerts.c09 hall n LinearCerts.c09.len
  have hn : LinearCerts.c09.n0 = 0 := rfl
  have ht : LinearCerts.c09.trLen = 5 := rfl
  have ho0 : off LinearCerts.c09 0 = 0 := rfl
  have hb0 : base LinearCerts.c09 0 = 0 := rfl
  have hk0 : blk LinearCerts.c09 0 = 0 := rfl
  simp only [stepsAt, hl, hd, ho1, ho2, hb1, hb2, hb3, hk1, hk2, hk3, hn, ht, ho0, hb0, hk0, Nat.add_zero] at n0 n1 n2 s0 s1 s2 hc
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun n => by rw [hl]; exact hc n⟩

/-- In the four instances the step times of the returns to phase 0 are not an arithmetic progression. -/
theorem not_affine_instances :
    (¬ ∃ a b, ∀ q, c21.steps (q * c21.len) = a + b * q) ∧ (¬ ∃ a b, ∀ q, c32.steps (q * c32.len) = a + b * q) ∧
    (¬ ∃ a b, ∀ q, c36.steps (q * c36.len) = a + b * q) ∧
    (¬ ∃ a b, ∀ q, LinearCerts.c09.steps (q * LinearCerts.c09.len) = a + b * q) :=
  ⟨steps_not_affine c21 (ok_of_checkPath c21 check21).2 (by decide),
   steps_not_affine c32 (ok_of_checkPath c32 check32).2 (by decide),
   steps_not_affine c36 (ok_of_checkPath c36 check36).2 (by decide),
   steps_not_affine LinearCerts.c09 (ok_of_checkPath LinearCerts.c09 LinearCerts.check09).2 (by decide)⟩

/-- In the four instances the step-time set contains no infinite arithmetic progression. -/
theorem no_progression_instances :
    (¬ ∃ a p, 0 < p ∧ ∀ k, ∃ r, c21.steps r = a + p * k) ∧ (¬ ∃ a p, 0 < p ∧ ∀ k, ∃ r, c32.steps r = a + p * k) ∧
    (¬ ∃ a p, 0 < p ∧ ∀ k, ∃ r, c36.steps r = a + p * k) ∧
    (¬ ∃ a p, 0 < p ∧ ∀ k, ∃ r, LinearCerts.c09.steps r = a + p * k) :=
  ⟨no_progression c21 (ok_of_checkPath c21 check21).2 (by decide),
   no_progression c32 (ok_of_checkPath c32 check32).2 (by decide),
   no_progression c36 (ok_of_checkPath c36 check36).2 (by decide),
   no_progression LinearCerts.c09 (ok_of_checkPath LinearCerts.c09 LinearCerts.check09).2 (by decide)⟩

end OrbitArith
