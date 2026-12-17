import Ski.OrbitTimes
import Ski.OrbitClosed
open Term

/-!
# InverseTable: which lower coefficients `(B, C)` occur with a given leading coefficient `A`?

SCOPE.  The NAMED certificates only: the 44 sample certificates `OrbitTimes.allCerts`, the three omitted ones
(`c21s`, `OrbitClosed.cProg`, `OrbitClosed.cHd`) and the powers `pow c21 2`, `pow c21 3`, `pow c32 2`,
`pow c09 2`.  No enumeration or search over terms or certificates.  A finite table SUGGESTS; it decides nothing
about certificates that are not in it.  Everything is about one certificate's cut points (`c.steps n`, the head
step at the start of round `n`); nothing is said about terms without a certificate.  One `set_option synthInstance.maxSize 4096` (instance synthesis for a long list literal; it does not touch the kernel check of `invariants`, axioms propext).

THE OBJECTS.  For a passing `MCert` `c` (`h : ∀ i, c.phaseOk i = true`, `L = c.len`), `OrbitTimes` gives
`c.steps (q L + r) = q_r(q) = C_r + B_r q + A tri q` (`steps_qpoly`): `L` quadratic progressions in the `tri`
basis with one leading coefficient `A = blk L · drift` and lower coefficients `(B_r, C_r)`, `r < L`.  In the
monomial basis over `ℤ`, `q_r(m) = (A m² + (2 B_r - A) m + 2 C_r) / 2` (`two_qpoly`), so the discriminant of
`2 q_r` is `Δ_r = (2 B_r - A)² - 8 A C_r`; the quantity `B_r² - 4 A C_r` asked for in the brief is NOT the
discriminant of anything (the `tri` basis is not the monomial basis) and is tabulated only for the record.

PROVED (generic, every passing `c`; no table involved).
* `steps_coeff`: `c.steps (q L + r) = C_r + B_r q + A tri q` for ALL `q, r` (not only `r < L`).
* `C_eq`: `C_r = c.steps r` (the time of round `r` of the first cycle; `C_0 = trLen`, `C_zero`);
  `C_lt`: `C_r < C_{r+1}` (strictly increasing in `r`).
* `B_eq`: `c.steps (L + r) = c.steps r + B_r`: `B_r` IS the length of the first cycle started at round `r`.
* `A_eq`: `c.steps (2 L + r) = c.steps (L + r) + B_r + A`: the second cycle is longer than the first by `A`,
  for every residue.  So candidate (d) of the brief holds in the form "`C` = first time, `B` = first cycle
  length, second minus first = `A`"; the form "`B - A` = second minus first" is FALSE (`c21`: `53 - 37 = 16 = A`,
  `d_witness`).
* `B_shift`: `B_r = B_0 + blk r · drift`; `B_range`: `B_0 ≤ B_r ≤ B_0 + A` for `r ≤ L`.
* `phi_coeffs`: `A = x · y`, `B_0 = z + y · n0`, `C_0 = trLen` where `Φ c = (x, y, z)` (`OrbitHeis.Phi`).  Of the
  two readings "`A = x · y`" and "`A = y`" only the first is a theorem; the second holds on the table because
  every listed instance has `x = 1` (`OrbitTimes.phi_table`).
* Powers (`pow_A`, `pow_B`, `pow_C`, `pow_B0`; `0 < k`): `A (pow c k) = k² A`,
  `B (pow c k) (j L + i) = k B_i + A (tri k + k j)`, `C (pow c k) (j L + i) = q_i(j) = c.steps (j L + i)`,
  in particular `B (pow c k) 0 = k B_0 + tri k · A`.  This is candidate (e); it agrees with
  `OrbitHeis.Heis.pow_formula` through `phi_coeffs` (`x y ↦ k² x y`, `z ↦ k z + tri k · x y`).
* Factorizations where `Δ_r` is a square (two instances, as theorems about the step function):
  `c29_factor`: `c29.steps n = (n + 1) (3 n + 4)`; `c21_odd_factor`: `c21.steps (2 m + 1) = (m + 1) (8 m + 29)`.
  So every step time of `LinearCerts.c29` is composite, and every odd-round time of `c21` after the first.

TABULATED (kernel, `decide +kernel`; the named certificates only).
* `allOk`: every listed certificate has `0 < len` and every phase passing (so `steps_qpoly` applies to each).
* `table`: `(A; (B_r, C_r)_r)` for the 44; `table_omitted` for `c21s`, `cProg`, `cHd`; `table_pow` for the
  four powers.
* `invariants`: per row `(Δ_r, B_r² - 4 A C_r, B_r mod 2 A, C_r mod gcd (A, B_r), q_r(0), q_r(1))`.
* `grouped`: the values of `A` that occur (`{4, 5, 6, 8, 9, 10, 12, 14, 16}`) and, for each, the distinct
  `(B, C)` pairs.
* Candidate laws.  (a) `B ≡ A (mod 2)`: FALSE, `c21` (`law_a_fails`).  (b) `Δ_r` never a square: FALSE on four
  rows (`squares`: `c21` r=1, `c18`, `c29`, `DupCert.c53` r=0), TRUE on the other 58 (62 rows in all); the naive
  `B² - 4 A C` is a square on thirteen rows.  (c) `B_r / A ≤ 5` on every row, `B_r > A` on every row (`law_c`);
  the bound `B_r ≤ A (L + 1)` FAILS (`LinearCerts.c00`: `20 > 12`).  `B_r / A` is `z / y + n0` up to the block
  shift, not a shape constant: `c15m` has frame length 1 and `B = 49`, `B / A = 4` (integer division, `A = 12`).  (d), (e): proved above, and
  checked on the rows (`law_d_rows`, `law_e_rows`).  (f) `phi_rows`: the `Φ` reading on every row.

THE INVERSE PROBLEM, honestly.  `Realized A B C` := some passing `MCert` has `(A, B_r, C_r) = (A, B, C)` for
some `r < len`.  What is proved: every row of the table is realized (`realized_table`); necessary conditions (`realized_necessary`, with `C_zero`, `C_lt`)
`A = x y`, `C_0 = trLen`, `B_0 = z + y n0`, `B_0 ≤ B_r ≤ B_0 + A`, `C_r` strictly increasing.  What the table
suggests and nothing proves: the leading coefficients `1, 2, 3, 7, 11, 13, 15` are absent (all listed `A` are
`y` with `x = 1`, so `A` is the block-length sum of a passing cycle); `B_r > A` on every row; the square
discriminants come with `C = 0` or with a product structure of the time sequence.  Nothing here says which
`(A, B, C)` are NOT realized; a characterization of the realized triples would need a construction (sufficiency)
and a law on passing phases (necessity), neither attempted.

NOT CLAIMED.  Nothing about `KCert` (several counters; the `heisK` instances of `ClassTwoK` have their own
area terms `dot y x`, e.g. `12` for `c15`, which agrees numerically with `A c15m = 12` but is not identified
here); nothing about terms; no law beyond the proved theorems.
-/

namespace InverseTable
open MultiCert MultiCert.MCert
open OrbitArith (sum tri tri_add blk base stepsAt steps_closed len_pos_of_ok steps_lt_succ sum_mono)
open OrbitHeis (Heis Phi ret_closed)
open OrbitAlg (pow)
open OrbitTimes (A B C quad qpoly qpoly_eq_stepsAt steps_qpoly allCerts)

variable (c : MCert)

/-! ## 1. Generic laws -/

theorem tri0 : tri 0 = 0 := rfl
theorem tri1 : tri 1 = 0 := rfl
theorem tri2 : tri 2 = 1 := rfl

/-- **The closed form by residue and cycle**, for every `q` and `r` (no bound on `r`). -/
theorem steps_coeff (h : ∀ i, c.phaseOk i = true) (q r : Nat) :
    c.steps (q * c.len + r) = C c r + B c r * q + A c * tri q := by
  rw [steps_closed c h, ← qpoly_eq_stepsAt]; rfl

/-- `C_r` is the time of round `r`. -/
theorem C_eq (h : ∀ i, c.phaseOk i = true) (r : Nat) : C c r = c.steps r := by
  have e := steps_coeff c h 0 r
  simp only [Nat.zero_mul, Nat.zero_add, tri0, Nat.mul_zero, Nat.add_zero] at e
  exact e.symm

theorem C_zero : C c 0 = c.trLen := by
  show c.trLen + sum _ 0 + sum _ 0 * c.n0 = c.trLen
  simp only [sum, Nat.zero_mul, Nat.add_zero]

/-- The constant terms increase strictly with the residue. -/
theorem C_lt (h : ∀ i, c.phaseOk i = true) (r : Nat) : C c r < C c (r + 1) := by
  rw [C_eq c h, C_eq c h]; exact steps_lt_succ c h r

/-- **`B_r` is the length of the first cycle started at round `r`.** -/
theorem B_eq (h : ∀ i, c.phaseOk i = true) (r : Nat) : c.steps (c.len + r) = c.steps r + B c r := by
  have e := steps_coeff c h 1 r
  simp only [Nat.one_mul, tri1, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at e
  rw [C_eq c h r] at e
  exact e

/-- **The second cycle is longer than the first by `A`**, on every residue. -/
theorem A_eq (h : ∀ i, c.phaseOk i = true) (r : Nat) :
    c.steps (2 * c.len + r) = c.steps (c.len + r) + B c r + A c := by
  have e := steps_coeff c h 2 r
  simp only [tri2, Nat.mul_one] at e
  rw [e, B_eq c h, C_eq c h r]; omega

/-- `B_r = B_0 + blk r · drift`. -/
theorem B_shift (r : Nat) : B c r = B c 0 + blk c r * c.drift := by
  have h0 : blk c 0 = 0 := rfl
  simp only [B, h0, Nat.zero_mul, Nat.add_zero]

/-- `B_0 ≤ B_r ≤ B_0 + A` for `r ≤ len`. -/
theorem B_range {r : Nat} (hr : r ≤ c.len) : B c 0 ≤ B c r ∧ B c r ≤ B c 0 + A c := by
  rw [B_shift c r]
  refine ⟨Nat.le_add_right _ _, Nat.add_le_add_left ?_ _⟩
  exact Nat.mul_le_mul_right _ (sum_mono _ hr)

/-- **The Heisenberg reading**: `A = x y`, `B_0 = z + y n0`, `C_0 = trLen`. -/
theorem phi_coeffs (h : ∀ i, c.phaseOk i = true) :
    A c = (Phi c).x * (Phi c).y ∧ B c 0 = (Phi c).z + (Phi c).y * c.n0 ∧ C c 0 = c.trLen := by
  have e1 := ret_closed h 1
  have e2 := ret_closed h 2
  have s1 := steps_coeff c h 1 0
  have s2 := steps_coeff c h 2 0
  simp only [Nat.add_zero, tri1, tri2, Nat.mul_zero, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Heis.len]
    at s1 s2 e1 e2
  rw [s1] at e1
  rw [s2] at e2
  have c0 := C_zero c
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ## 2. Powers -/

section pow
variable {k : Nat} (hk : 0 < k) (h : ∀ i, c.phaseOk i = true)
include hk h

theorem ok_pow : ∀ i, (pow c k).phaseOk i = true := by
  rw [OrbitAlg.phaseOk_pow c hk]; exact h

/-- The quadratic of `pow c k` on residue `j L + i` is the quadratic of `c` on `i` at `q k + j`. -/
theorem pow_quad (q j i : Nat) :
    quad (A (pow c k)) (B (pow c k) (j * c.len + i)) (C (pow c k) (j * c.len + i)) q =
      quad (A c) (B c i) (C c i) (q * k + j) := by
  have e1 := steps_coeff (pow c k) (ok_pow c hk h) q (j * c.len + i)
  have e2 := steps_coeff c h (q * k + j) i
  rw [OrbitAlg.steps_pow c hk, OrbitAlg.len_pow] at e1
  rw [show q * (k * c.len) + (j * c.len + i) = (q * k + j) * c.len + i by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]] at e1
  simp only [quad]
  rw [← e1, ← e2]

theorem pow_C (j i : Nat) : C (pow c k) (j * c.len + i) = qpoly c i j := by
  have e := pow_quad c hk h 0 j i
  simp only [quad, tri0, Nat.mul_zero, Nat.add_zero, Nat.zero_mul, Nat.zero_add] at e
  exact e

theorem pow_C_steps (j i : Nat) : C (pow c k) (j * c.len + i) = c.steps (j * c.len + i) := by
  rw [pow_C c hk h, qpoly_eq_stepsAt, steps_closed c h]

theorem pow_B (j i : Nat) : B (pow c k) (j * c.len + i) = k * B c i + A c * (tri k + k * j) := by
  have e0 := pow_quad c hk h 0 j i
  have e1 := pow_quad c hk h 1 j i
  simp only [quad, tri0, tri1, Nat.mul_zero, Nat.add_zero, Nat.zero_mul, Nat.zero_add, Nat.one_mul,
    Nat.mul_one] at e0 e1
  rw [tri_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm (B c i) k] at e1
  rw [Nat.mul_add]
  omega

/-- **`A (pow c k) = k² A c`.** -/
theorem pow_A : A (pow c k) = k * k * A c := by
  have e0 := pow_quad c hk h 0 0 0
  have e1 := pow_quad c hk h 1 0 0
  have e2 := pow_quad c hk h 2 0 0
  simp only [quad, tri0, tri1, tri2, Nat.mul_zero, Nat.add_zero, Nat.zero_mul, Nat.one_mul,
    Nat.mul_one] at e0 e1 e2
  rw [Nat.two_mul, tri_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm (A c) (k * k)] at e2
  omega

/-- The `Φ`-reading of the power law: `B (pow c k) 0 = k B_0 + tri k · A`. -/
theorem pow_B0 : B (pow c k) 0 = k * B c 0 + tri k * A c := by
  have e := pow_B c hk h 0 0
  simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at e
  rw [Nat.mul_comm (A c)] at e
  exact e

end pow

/-! ## 3. Factorizations (square discriminants) -/

theorem ok29 : ∀ i, LinearCerts.c29.phaseOk i = true := (OrbitArith.ok_of_checkPath _ LinearCerts.check29).2

theorem coeff29 : A LinearCerts.c29 = 6 ∧ B LinearCerts.c29 0 = 10 ∧ C LinearCerts.c29 0 = 4 ∧
    LinearCerts.c29.len = 1 := by decide

theorem poly29 : ∀ n, (n + 1) * (3 * n + 4) = 4 + 10 * n + 6 * tri n
  | 0 => rfl
  | n + 1 => by
    have ih := poly29 n
    have e : (n + 1 + 1) * (3 * (n + 1) + 4) = (n + 1) * (3 * n + 4) + (n + 1) * 3 + (3 * n + 4) + 3 := by
      rw [show 3 * (n + 1) + 4 = (3 * n + 4) + 3 by omega]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega
    rw [e, ih]
    show _ = 4 + 10 * (n + 1) + 6 * (tri n + n)
    omega

/-- **`c29.steps n = (n + 1)(3 n + 4)`**: the single progression of `LinearCerts.c29` factors; every step time
is composite (`4, 14, 30, 52, …`). -/
theorem c29_factor (n : Nat) : LinearCerts.c29.steps n = (n + 1) * (3 * n + 4) := by
  have e := steps_coeff LinearCerts.c29 ok29 n 0
  rw [coeff29.2.2.2, Nat.mul_one, Nat.add_zero, coeff29.1, coeff29.2.1, coeff29.2.2.1] at e
  rw [e, poly29]

theorem poly21 : ∀ m, (m + 1) * (8 * m + 29) = 29 + 45 * m + 16 * tri m
  | 0 => rfl
  | m + 1 => by
    have ih := poly21 m
    have e : (m + 1 + 1) * (8 * (m + 1) + 29) = (m + 1) * (8 * m + 29) + (m + 1) * 8 + (8 * m + 29) + 8 := by
      rw [show 8 * (m + 1) + 29 = (8 * m + 29) + 8 by omega]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega
    rw [e, ih]
    show _ = 29 + 45 * (m + 1) + 16 * (tri m + m)
    omega

/-- **`c21.steps (2 m + 1) = (m + 1)(8 m + 29)`**: the odd-residue progression of `c21` factors
(`29, 74, 135, 220, …`). -/
theorem c21_odd_factor (m : Nat) : c21.steps (2 * m + 1) = (m + 1) * (8 * m + 29) := by
  have e := steps_coeff c21 OrbitTimes.ok21 m 1
  rw [OrbitArith.coeff21.1, OrbitTimes.coeffs.1, OrbitTimes.coeffs.2.2.1, OrbitTimes.coeffs.2.2.2.2.1] at e
  rw [Nat.mul_comm 2 m, e, poly21]

/-! ## 4. The table (kernel facts over the named certificates) -/

/-- The coefficient row of a certificate: `(A; (B_r, C_r) for r < len)`. -/
def row (c : MCert) : Nat × List (Nat × Nat) := (A c, (List.range c.len).map fun r => (B c r, C c r))

/-- Every listed certificate has a positive length and every phase passing. -/
theorem allOk : allCerts.all (fun c => decide (0 < c.len) && (List.range c.len).all c.phaseOk) = true := by
  decide +kernel

theorem ok_of_all {c : MCert} (h : (decide (0 < c.len) && (List.range c.len).all c.phaseOk) = true) :
    ∀ i, c.phaseOk i = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  intro i
  rw [← c.phaseOk_mod]
  exact h.2 _ (Nat.mod_lt _ h.1)

theorem ok_table : ∀ c, c ∈ allCerts → ∀ i, c.phaseOk i = true := fun c hc =>
  ok_of_all (List.all_eq_true.1 allOk c hc)

/-- **The table.**  `(A; (B_r, C_r)_r)` over the 44 certificates of `allCerts`, in that order. -/
theorem table : allCerts.map row =
    [(16, [(37, 14), (45, 29)]), (4, [(14, 9), (16, 14)]), (4, [(16, 6), (18, 12)]),
     (6, [(20, 16)]), (8, [(20, 4)]), (6, [(19, 26)]), (14, [(43, 4)]), (9, [(24, 12)]), (8, [(23, 7)]),
     (8, [(22, 27)]), (12, [(26, 5), (30, 9), (34, 15)]), (6, [(19, 14)]), (10, [(26, 2)]), (14, [(33, 10)]),
     (14, [(58, 26)]), (8, [(23, 7)]), (8, [(23, 28)]), (5, [(14, 0)]), (4, [(11, 3)]), (14, [(33, 10)]),
     (14, [(18, 6)]), (6, [(20, 19)]), (14, [(54, 15)]), (14, [(40, 3)]), (6, [(10, 4)]), (8, [(28, 118)]),
     (8, [(23, 14)]), (8, [(23, 7)]), (8, [(22, 27)]), (8, [(23, 18)]), (8, [(25, 39)]), (12, [(43, 13)]),
     (10, [(25, 10), (30, 17)]), (12, [(28, 5)]), (6, [(18, 52)]), (12, [(26, 5), (30, 9), (34, 15)]),
     (6, [(19, 25)]), (6, [(18, 15)]), (6, [(17, 53)]),
     (12, [(36, 16), (39, 24), (42, 34), (45, 43)]), (12, [(40, 19), (43, 28), (46, 39), (49, 49)]),
     (12, [(52, 28), (55, 40), (58, 54), (61, 67)]), (12, [(49, 66)]), (8, [(32, 30), (36, 46)])] := by
  decide +kernel

/-- The three omitted certificates (all passing): `c21s` (the cut of `c21`: residues 1 and 2 share `B = 45`,
the cut phase has block length 0), `cProg`, `cHd`. -/
theorem table_omitted : row OrbitHeis.c21s = (16, [(37, 14), (45, 29), (45, 36)]) ∧
    row OrbitImage.OrbitClosed.cProg = (12, [(26, 6), (30, 9), (34, 16)]) ∧
    row OrbitImage.OrbitClosed.cHd = (12, [(26, 9), (30, 12), (34, 19)]) ∧
    (decide (0 < OrbitHeis.c21s.len) && (List.range OrbitHeis.c21s.len).all OrbitHeis.c21s.phaseOk) = true ∧
    (decide (0 < OrbitImage.OrbitClosed.cProg.len) &&
      (List.range OrbitImage.OrbitClosed.cProg.len).all OrbitImage.OrbitClosed.cProg.phaseOk) = true ∧
    (decide (0 < OrbitImage.OrbitClosed.cHd.len) &&
      (List.range OrbitImage.OrbitClosed.cHd.len).all OrbitImage.OrbitClosed.cHd.phaseOk) = true := by
  decide +kernel

/-- The powers: `A` scales by `k²`, `C` repeats the first-cycle times, `B` by `pow_B`. -/
theorem table_pow : row (pow c21 2) = (64, [(90, 14), (106, 29), (122, 51), (138, 74)]) ∧
    row (pow c21 3) = (144, [(159, 14), (183, 29), (207, 51), (231, 74), (255, 104), (279, 135)]) ∧
    row (pow c32 2) = (16, [(32, 9), (36, 14), (40, 23), (44, 30)]) ∧
    row (pow LinearCerts.c09 2) = (48, [(64, 5), (72, 9), (80, 15), (88, 31), (96, 39), (104, 49)]) := by
  decide +kernel

/-! ### Derived invariants -/

/-- The discriminant of `2 q_r(m) = A m² + (2 B - A) m + 2 C`. -/
def disc (A B C : Nat) : Int := ((2 : Int) * B - A) ^ 2 - 8 * A * C

/-- The quantity `B² - 4 A C` of the brief (NOT a discriminant: the `tri` basis is not the monomial basis). -/
def ndisc (A B C : Nat) : Int := (B : Int) ^ 2 - 4 * A * C

/-- `(Δ, B² - 4AC, B mod 2A, C mod gcd(A, B), q(0), q(1))`. -/
def inv (A B C : Nat) : Int × Int × Nat × Nat × Nat × Nat :=
  (disc A B C, ndisc A B C, B % (2 * A), C % Nat.gcd A B, C, C + B)

def invRow (c : MCert) : Nat × List (Int × Int × Nat × Nat × Nat × Nat) :=
  (A c, (List.range c.len).map fun r => inv (A c) (B c r) (C c r))

/-- The expected invariant rows (a separate definition: a literal this long blocks instance synthesis). -/
def invExpected : List (Nat × List (Int × Int × Nat × Nat × Nat × Nat)) :=
    [(16, [(1572, 473, 5, 0, 14, 51), (1764, 169, 13, 0, 29, 74)]),
     (4, [(288, 52, 6, 1, 9, 23), (336, 32, 0, 2, 14, 30)]), (4, [(592, 160, 0, 2, 6, 22), (640, 132, 2, 0, 12, 30)]),
     (6, [(388, 16, 8, 0, 16, 36)]), (8, [(768, 272, 4, 0, 4, 24)]), (6, [(-224, -263, 7, 0, 26, 45)]),
     (14, [(4736, 1625, 15, 0, 4, 47)]), (9, [(657, 144, 6, 0, 12, 36)]), (8, [(996, 305, 7, 0, 7, 30)]),
     (8, [(-432, -380, 6, 1, 27, 49)]),
     (12, [(1120, 436, 2, 1, 5, 31), (1440, 468, 6, 3, 9, 39), (1696, 436, 10, 1, 15, 49)]),
     (6, [(352, 25, 7, 0, 14, 33)]), (10, [(1604, 596, 6, 0, 2, 28)]), (14, [(1584, 529, 5, 0, 10, 43)]),
     (14, [(7492, 1908, 2, 0, 26, 84)]), (8, [(996, 305, 7, 0, 7, 30)]), (8, [(-348, -367, 7, 0, 28, 51)]),
     (5, [(529, 196, 4, 0, 0, 14)]), (4, [(228, 73, 3, 0, 3, 14)]), (14, [(1584, 529, 5, 0, 10, 43)]),
     (14, [(-188, -12, 18, 0, 6, 24)]), (6, [(244, -56, 8, 1, 19, 39)]), (14, [(7156, 2076, 26, 1, 15, 69)]),
     (14, [(4020, 1432, 12, 1, 3, 43)]), (6, [(4, 4, 10, 0, 4, 14)]), (8, [(-5248, -2992, 12, 2, 118, 146)]),
     (8, [(548, 81, 7, 0, 14, 37)]), (8, [(996, 305, 7, 0, 7, 30)]), (8, [(-432, -380, 6, 1, 27, 49)]),
     (8, [(292, -47, 7, 0, 18, 41)]), (8, [(-732, -623, 9, 0, 39, 64)]), (12, [(4228, 1225, 19, 0, 13, 56)]),
     (10, [(800, 225, 5, 0, 10, 35), (1140, 220, 10, 7, 17, 47)]), (12, [(1456, 544, 4, 1, 5, 33)]),
     (6, [(-1596, -924, 6, 4, 52, 70)]),
     (12, [(1120, 436, 2, 1, 5, 31), (1440, 468, 6, 3, 9, 39), (1696, 436, 10, 1, 15, 49)]),
     (6, [(-176, -239, 7, 0, 25, 44)]), (6, [(180, -36, 6, 3, 15, 33)]), (6, [(-1760, -983, 5, 0, 53, 70)]),
     (12, [(2064, 528, 12, 4, 16, 52), (2052, 369, 15, 0, 24, 63), (1920, 132, 18, 4, 34, 76),
       (1956, -39, 21, 1, 43, 88)]),
     (12, [(2800, 688, 16, 3, 19, 59), (2788, 505, 19, 0, 28, 71), (2656, 244, 22, 1, 39, 85),
       (2692, 49, 1, 0, 49, 98)]),
     (12, [(5776, 1360, 4, 0, 28, 80), (5764, 1105, 7, 0, 40, 95), (5632, 772, 10, 0, 54, 112),
       (5668, 505, 13, 0, 67, 128)]),
     (12, [(1060, -767, 1, 0, 66, 115)]), (8, [(1216, 64, 0, 6, 30, 62), (1152, -176, 4, 2, 46, 82)])]

set_option synthInstance.maxSize 4096 in
theorem invariants : allCerts.map invRow = invExpected := by decide +kernel

/-! ### Grouping by `A` -/

/-- The distinct `(B, C)` pairs over the listed certificates with leading coefficient `a`. -/
def pairsOf (a : Nat) : List (Nat × Nat) :=
  ((allCerts.filter fun c => A c == a).flatMap fun c => (List.range c.len).map fun r => (B c r, C c r)).eraseDups

/-- The leading coefficients that occur, in increasing order (`avals_complete`: no other `A` occurs). -/
def avals : List Nat := [4, 5, 6, 8, 9, 10, 12, 14, 16]

theorem avals_complete : allCerts.all (fun c => avals.contains (A c)) = true ∧
    avals.all (fun a => allCerts.any fun c => A c == a) = true := by decide +kernel

def grouping : List (Nat × List (Nat × Nat)) := avals.map fun a => (a, pairsOf a)

/-- **Grouped by `A`.**  Nine leading coefficients occur; `1, 2, 3, 7, 11, 13, 15` do not. -/
theorem grouped : grouping =
    [(4, [(14, 9), (16, 14), (16, 6), (18, 12), (11, 3)]),
     (5, [(14, 0)]),
     (6, [(20, 16), (19, 26), (19, 14), (20, 19), (10, 4), (18, 52), (19, 25), (18, 15), (17, 53)]),
     (8, [(20, 4), (23, 7), (22, 27), (23, 28), (28, 118), (23, 14), (23, 18), (25, 39), (32, 30), (36, 46)]),
     (9, [(24, 12)]),
     (10, [(26, 2), (25, 10), (30, 17)]),
     (12, [(26, 5), (30, 9), (34, 15), (43, 13), (28, 5), (36, 16), (39, 24), (42, 34), (45, 43),
       (40, 19), (43, 28), (46, 39), (49, 49), (52, 28), (55, 40), (58, 54), (61, 67), (49, 66)]),
     (14, [(43, 4), (33, 10), (58, 26), (18, 6), (54, 15), (40, 3)]),
     (16, [(37, 14), (45, 29)])] := by
  decide +kernel

/-! ### Candidate laws on the rows -/

/-- Every row satisfies `p` (over the residues `r < len`). -/
def rows (p : Nat → Nat → Nat → MCert → Bool) : Bool :=
  allCerts.all fun c => (List.range c.len).all fun r => p (A c) (B c r) (C c r) c

/-- (a) `B ≡ A (mod 2)` FAILS: `c21`, `B_0 = 37`, `A = 16`. -/
theorem law_a_fails : (B c21 0 % 2 == A c21 % 2) = false ∧ B c21 0 = 37 ∧ A c21 = 16 := by decide

/-- Integer square root by bounded ascent (`s` with `s² ≤ n < (s+1)²`). -/
def sqrtFrom (n : Nat) : Nat → Nat → Nat
  | 0, s => s
  | f + 1, s => if (s + 1) * (s + 1) ≤ n then sqrtFrom n f (s + 1) else s

def isSq (z : Int) : Bool := 0 ≤ z && sqrtFrom z.toNat z.toNat 0 * sqrtFrom z.toNat z.toNat 0 == z.toNat

/-- (b) "`Δ_r` is never a square" FAILS on exactly four rows: `c21` r=1 (`42²`), `LinearCerts.c18` (`23²`,
`C = 0`), `LinearCerts.c29` (`2²`), `DupCert.c53` r=0 (`76²`); the naive `B² - 4 A C` is a square on thirteen
rows. -/
theorem squares : (allCerts.map fun c => (List.range c.len).filter fun r => isSq (disc (A c) (B c r) (C c r))) =
      [[1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0], [], [], [], [], [], [], [0], [],
       [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0], [], []] ∧
    disc 16 45 29 = 42 * 42 ∧ disc 5 14 0 = 23 * 23 ∧ disc 6 10 4 = 2 * 2 ∧ disc 12 52 28 = 76 * 76 ∧
    ((allCerts.map fun c => (List.range c.len).filter fun r => isSq (ndisc (A c) (B c r) (C c r))).map
      List.length).sum = 13 := by
  decide +kernel

/-- (c) On every row `B_r / A ≤ 5` and `A < B_r`; the bound `B_r ≤ A (len + 1)` FAILS (`LinearCerts.c00`:
`B = 20`, `A = 6`, `len = 1`). -/
theorem law_c : rows (fun a b _ _ => b / a ≤ 5 && a < b) = true ∧
    rows (fun a b _ c => b ≤ a * (c.len + 1)) = false ∧
    B LinearCerts.c00 0 = 20 ∧ A LinearCerts.c00 = 6 ∧ LinearCerts.c00.len = 1 ∧
    B MultiCounter.Ex15.c15m 0 = 49 ∧ A MultiCounter.Ex15.c15m = 12 ∧ (MultiCounter.Ex15.c15m.ph 0).frameLen = 1 := by
  decide +kernel

/-- (d) on the rows: `C_r = steps r`, `steps (L + r) = steps r + B_r`, `steps (2L + r) = steps (L + r) + B_r + A`
(all proved generically above); the brief's "`B - A` = second minus first" fails on `c21`. -/
theorem law_d_rows : (allCerts.all fun c => (List.range c.len).all fun r =>
      C c r == c.steps r && c.steps (c.len + r) == c.steps r + B c r &&
        c.steps (2 * c.len + r) == c.steps (c.len + r) + B c r + A c) = true ∧
    c21.steps 4 - c21.steps 2 = 53 ∧ c21.steps 2 - c21.steps 0 = 37 ∧ B c21 0 - A c21 = 21 := by
  decide +kernel

theorem d_witness : c21.steps 4 - c21.steps 2 = 53 ∧ c21.steps 2 - c21.steps 0 = 37 ∧ 53 - 37 = A c21 := by
  decide

/-- (e) on the powers: `A` by `k²`, `B_0` by `k B_0 + tri k · A`, `C_0` fixed (`pow_A`, `pow_B0`, `pow_C`). -/
theorem law_e_rows : A (pow c21 2) = 4 * A c21 ∧ B (pow c21 2) 0 = 2 * B c21 0 + 1 * A c21 ∧
    C (pow c21 2) 0 = C c21 0 ∧
    A (pow c21 3) = 9 * A c21 ∧ B (pow c21 3) 0 = 3 * B c21 0 + 3 * A c21 ∧
    A (pow c32 2) = 4 * A c32 ∧ B (pow c32 2) 0 = 2 * B c32 0 + 1 * A c32 ∧
    A (pow LinearCerts.c09 2) = 4 * A LinearCerts.c09 ∧
    B (pow LinearCerts.c09 2) 0 = 2 * B LinearCerts.c09 0 + 1 * A LinearCerts.c09 := by
  decide +kernel

/-- (f) The `Φ` reading on every row (proved generically as `phi_coeffs`; here as a kernel check): `A = x y`,
`B_0 = z + y n0`, `C_0 = trLen`; and `x = 1` on every row, so `A = y` there. -/
theorem phi_rows : allCerts.all (fun c => A c == (Phi c).x * (Phi c).y && B c 0 == (Phi c).z + (Phi c).y * c.n0 &&
    C c 0 == c.trLen && (Phi c).x == 1 && A c == (Phi c).y) = true := by
  decide +kernel

/-! ## 5. The inverse problem -/

/-- `(A, B, C)` is realized: some passing certificate has it as the coefficient triple of one of its residue
classes. -/
def Realized (a b cc : Nat) : Prop :=
  ∃ c : MCert, (∀ i, c.phaseOk i = true) ∧ ∃ r, r < c.len ∧ A c = a ∧ B c r = b ∧ C c r = cc

/-- Every row of the table is realized (the only direction a table can give). -/
theorem realized_table : ∀ c, c ∈ allCerts → ∀ r, r < c.len → Realized (A c) (B c r) (C c r) :=
  fun c hc r hr => ⟨c, ok_table c hc, r, hr, rfl, rfl, rfl⟩

/-- **Necessary conditions** on a realized triple at residue `r` of `c`: `A = x y`; `C_r = steps r` and
`B_0 ≤ B_r ≤ B_0 + A` with `B_0 = z + y n0`, `C_0 = trLen`. -/
theorem realized_necessary {a b cc : Nat} (h : Realized a b cc) :
    ∃ c : MCert, (∀ i, c.phaseOk i = true) ∧ ∃ r, r < c.len ∧
      a = (Phi c).x * (Phi c).y ∧ cc = c.steps r ∧
      (Phi c).z + (Phi c).y * c.n0 ≤ b ∧ b ≤ (Phi c).z + (Phi c).y * c.n0 + a := by
  obtain ⟨c, hc, r, hr, ha, hb, hcc⟩ := h
  have p := phi_coeffs c hc
  have rg := B_range c (Nat.le_of_lt hr)
  refine ⟨c, hc, r, hr, by rw [← ha, p.1], by rw [← hcc, C_eq c hc], ?_, ?_⟩
  · rw [p.2.1, hb] at rg; exact rg.1
  · rw [p.2.1, hb, ha] at rg; exact rg.2

end InverseTable
