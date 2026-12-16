import Ski.OrbitHeis
import Ski.DupCert
import Ski.MultiCounter
open Term

/-!
# OrbitTimes: the number theory of the step times of a certified orbit

For a `MultiCert.MCert` certificate `c` all of whose phases pass (`h : ∀ i, c.phaseOk i = true`), `OrbitArith`
gives the head-step count `c.steps n` at the start of round `n` in closed form.  This module reads that closed
form as number theory: the time set `S = {c.steps n}` is a finite union of quadratic progressions, it misses
residue classes, it has density `O(√X)` when `A c > 0`, and two orbits meet in the solutions of a binary quadratic Diophantine
equation.  Everything about `S` is about ONE certificate's cut points; nothing is said about terms without a
certificate.  `L = c.len`, `D = c.drift`, `tri m = m (m - 1) / 2`.

DEFINITIONS.
* `A c = blk c L * D` (twice the leading coefficient; the same for every residue class),
  `B c r = base c L + blk c L * n0 + blk c r * D`, `C c r = trLen + base c r + blk c r * n0`;
  `qpoly c r m = C c r + B c r * m + A c * tri m`: the quadratic of residue class `r`;
  `quad A B C m = C + B * m + A * tri m`: the same shape with free coefficients (used for the `KCert` case later).
* `quadMisses A B C M a`, `stepsMisses c M a`: the bounded tests of `2 M` (resp. `2 M L`) values of the quadratic
  mod `M` against the residue `a`.
* `countBelow c X k = #{n < k : c.steps n ≤ X}`, `count c X = countBelow c X (X + 1)`: the counting function.
* `times c K`, `commonTimes c d K K' X`: the first `K` step times, and the times `≤ X` common to two certificates.
* `prodH`, `levy`: the product of a list of Heisenberg elements and its area term `Σ_{i<j} x_i y_j`.

PROVED (generic, every passing `c`).
1. Quadratic progressions.  `qpoly_eq_stepsAt`, `steps_qpoly` (`c.steps n = qpoly c (n % L) (n / L)`),
   `times_quadratic_union` (`t ∈ S ↔ ∃ r < L, ∃ m, t = qpoly c r m`), `two_qpoly`
   (`2 q_r(m) + A m = A m² + 2 B_r m + 2 C_r`, i.e. `q_r(m) = (A m² + (2 B_r - A) m + 2 C_r) / 2` over `ℤ`;
   no subtraction is used, the statement is over `Nat`), `A_pos_iff`.
2. Residue obstruction.  `tri_two_mul`, `quad_mod_periodic` (`quad … (m + 2 M) ≡ quad … m (mod M)`: the
   period divides `2 M`, not `M`; `tri M ≢ 0 (mod M)` for even `M`), `quad_misses_sound` (if the bounded test
   passes, NO value of the quadratic is `≡ a (mod M)`), `steps_mod_periodic` (`c.steps (n + 2 M L) ≡ c.steps n`),
   `steps_misses_sound`.  So "`S` misses the class `a mod M`" is certified by `2 M L` evaluations (soundness
   only: a passing test proves the miss; the converse, that a failing test exhibits a hit, is not proved).
3. Density.  `steps_le_iff` (`c.steps n ≤ X ↔ n < count c X`: `S` is enumerated in order, so `count` IS the
   counting function `#{n : c.steps n ≤ X}`), `steps_ge_tri` (`A c * tri (n / L) ≤ c.steps n`), `density`
   (`A c * count² ≤ L² (4 X + 8 A c)`; with `A c > 0` this is `count c X ≤ 2 L √(X / A c + 2)`, so
   `#{t ∈ S : t ≤ X} ≤ C √X` with `C = 2 L √(1/A c + 2)` for `X ≥ 1`).  The square root is only in this prose.
4. Intersections.  `common_time_iff` (`c.steps n = d.steps m` has a solution iff some `qpoly c r a = qpoly d s b`
   with `r < L`, `s < L'`: a binary quadratic Diophantine equation in `(a, b)` per pair of residues),
   `commonTimes_spec` (the list `commonTimes` is exactly the common times `≤ X`, once `K`, `K'` rounds pass `X`),
   `pow_same_times` (`pow c k` has the same time set as `c`: a power is the same rounds grouped into `k`-fold
   cycles).
5. Heisenberg image.  `prodH_x`, `prodH_y`, `prodH_z` (`z = Σ z_i + Σ_{i<j} x_i y_j`), `wPhi_prodH`,
   `Phi_z` (`(Phi c).z = Σ frameLen_i + Σ blockLen_{i+1} ga_i + Σ_{i<j} x_i y_j`: the LÉVY-AREA reading of `z`,
   Chen's iterated sums over the generator word; the Poet's `Σ frameLen + Σ_{i<j} x_i y_j` is the case `ga = 0`).

INSTANCES (kernel facts, `decide`).  Coefficients `A, B, C` of `c21`, `c32`, `c36`, `c09`; missed residue
classes (`missed21`, …: for every `n`, `c21.steps n % M ≠ a` for the listed `(M, a)`); common times `≤ 2000` of
`c21` with `c32` and `c36` (`common21_32`, `common21_36`); the `Φ` table over the 44 sample certificates of
`MultiCert`, `LinearCerts`, `DupCert` and `MultiCounter` (`allCerts`, `phi_table`; omitted: `c21s`,
`OrbitClosed.cProg`, `cHd` with `Φ = (1, 12, 26)`) with the check `x = 1 ∧ 4 ≤ y` (`slopes`); the area term on
`pow c21 2` (`levy_pow21`).

HAND ARGUMENTS [H], not formalized.
* "A quadratic misses a residue class mod `M` whenever its image mod `M` is not all of `ℤ/M`" is the
  definition of missing a class; the content is `quad_mod_periodic`, which makes the image mod `M` a finite
  computation (`2 M` values; the period divides `2 M` and need not divide `M`: `tri m mod 2` has period 4).
  For an odd prime `p` not dividing `A`, the image of `(A m² + (2 B - A) m + 2 C) / 2` mod `p` is a shifted set
  of squares and has `(p + 1) / 2` classes, so `(p - 1) / 2` classes are missed BY THAT QUADRATIC.  `S` is the
  union of the `L` residue quadratics, and it misses only the intersection of their missed sets (`c21` mod 7:
  `q₀` misses `{1, 3, 4}`, `q₁` misses `{3, 5, 6}`, `S` misses only `3`; mod 3 both miss `1`).  Not proved here.
* `c.steps n = d.steps m` is, per residue pair, `A a² + (2 B_r - A) a + 2 C_r = A' b² + (2 B'_s - A') b + 2 C'_s`
  (from `two_qpoly`).  Completing both squares and scaling gives `u² - A A' v² = N` with `u`, `v` affine in
  `a`, `b`: a generalized Pell equation when `A A'` is not a square (`c21`/`c09`: `12 · 16 = 192`; if one
  solution class exists there are infinitely many common times), a factoring problem with finitely many
  solutions when `A A'` is a square and `N ≠ 0` (`c21`/`c32`: `16 · 4 = 64`).  Binary quadratic Diophantine
  equations over `ℤ` are decidable (Lagrange and Gauss for the Pell and factoring cases; in general
  Grunewald–Segal 1981), so "do two certified orbits share a time beyond `X`" is decidable from the
  certificates.  None of this is formalized: only the bounded instance lists are kernel-checked.
* Slopes: on the 44 sample certificates `x = 1` and `y ≥ 4` hold (`slopes`, a kernel check over the list: it tests
  `x == 1 && 4 ≤ y`, which implies `2 x ≤ y` there), but the
  evidence is weak: every instance has drift `x = 1` (`phi_table`), so the check says only `y ≥ 2`, and the
  observed minimum is `y = 4`.  The powers have `x = k`, `y = k y_1`, so they add nothing.  A proof would need
  to say why a passing phase whose frame raises the counter (`yb > cY (next)`) is accompanied by at least two
  block steps per raised layer; no such law is proved; whether an instance with `x ≥ 2` other than a power exists is not checked.
* Nothing here is about `KCert` (several counters).  The generic parts (`quad`, `quadMisses`, `count`) take any
  quadratic; they are ready for the `KCert` closed form once it exists.

NOT CLAIMED.  No semilinearity theory, no Presburger syntax, no statement about terms without certificates, no
universality or decidability theorem (the decidability remark above is a literature remark).  `count` counts
ROUND starts (cut points of the certificate), not all head steps.
-/

namespace OrbitTimes
open MultiCert MultiCert.MCert
open OrbitArith (sum tri two_tri tri_add blk base stepsAt steps_closed steps_divmod len_pos_of_ok steps_lt_succ
  steps_mono lt_of_steps_lt ok_of_checkPath steps_image)
open OrbitHeis (Heis Phi phi gPhi wPhi)
open OrbitAlg (gensOf pow)

variable (c : MCert)

/-! ## 1. The time set as a finite union of quadratic progressions -/

/-- Twice the leading coefficient, `blk c L * D`: the same for every residue class. -/
def A : Nat := blk c c.len * c.drift

/-- The coefficient of `m` on residue class `r` (in the `tri` basis). -/
def B (r : Nat) : Nat := base c c.len + blk c c.len * c.n0 + blk c r * c.drift

/-- The constant term on residue class `r`. -/
def C (r : Nat) : Nat := c.trLen + base c r + blk c r * c.n0

/-- A quadratic in the `tri` basis: `C + B m + A tri m`. -/
def quad (A B C m : Nat) : Nat := C + B * m + A * tri m

/-- The quadratic of residue class `r`: `q_r(m) = C_r + B_r m + A tri m`. -/
def qpoly (r m : Nat) : Nat := quad (A c) (B c r) (C c r) m

theorem qpoly_eq_stepsAt (r m : Nat) : qpoly c r m = stepsAt c m r := by
  simp only [qpoly, quad, A, B, C, stepsAt, Nat.mul_add, Nat.add_mul]
  ac_rfl

/-- **The step count by residue and quotient**: `c.steps n = q_{n % L}(n / L)`. -/
theorem steps_qpoly (h : ∀ i, c.phaseOk i = true) (n : Nat) : c.steps n = qpoly c (n % c.len) (n / c.len) := by
  rw [steps_divmod c h, qpoly_eq_stepsAt]

/-- **The step times are a finite union of `L` quadratic progressions.** -/
theorem times_quadratic_union (h : ∀ i, c.phaseOk i = true) (t : Nat) :
    (∃ n, c.steps n = t) ↔ ∃ r, r < c.len ∧ ∃ m, t = qpoly c r m := by
  rw [steps_image c h]
  constructor
  · rintro ⟨i, q, hi, ht⟩
    exact ⟨i, hi, q, by rw [ht, qpoly_eq_stepsAt]⟩
  · rintro ⟨r, hr, m, ht⟩
    exact ⟨r, m, hr, by rw [ht, qpoly_eq_stepsAt]⟩

theorem mul_pred_add (m : Nat) : m * (m - 1) + m = m * m := by
  cases m with
  | zero => rfl
  | succ k => rw [Nat.add_sub_cancel, Nat.mul_succ]

/-- The quadratic with collected coefficients: `2 q_r(m) + A m = A m² + 2 B_r m + 2 C_r`
(over `ℤ`: `q_r(m) = (A m² + (2 B_r - A) m + 2 C_r) / 2`, leading coefficient `A / 2`). -/
theorem two_quad (A B C m : Nat) : 2 * quad A B C m + A * m = A * (m * m) + 2 * B * m + 2 * C := by
  have e : A * (m * m) = 2 * (A * tri m) + A * m := by
    rw [← mul_pred_add m, Nat.mul_add, ← two_tri, Nat.mul_left_comm]
  rw [e, quad, Nat.mul_assoc 2 B m]
  omega

theorem two_qpoly (r m : Nat) : 2 * qpoly c r m + A c * m = A c * (m * m) + 2 * B c r * m + 2 * C c r :=
  two_quad _ _ _ m

/-- The leading coefficient is positive iff some block has positive length and the drift is positive. -/
theorem A_pos_iff : 0 < A c ↔ 0 < blk c c.len ∧ 0 < c.drift := by
  simp only [A]
  constructor
  · intro h
    exact ⟨Nat.pos_of_mul_pos_right h, Nat.pos_of_mul_pos_left h⟩
  · rintro ⟨h1, h2⟩
    exact Nat.mul_pos h1 h2

/-! ## 2. Residue obstruction -/

theorem tri_two_mul (M : Nat) : tri (2 * M) = M * (2 * M - 1) := by
  have h := two_tri (2 * M)
  rw [Nat.mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide) h

/-- One period of the quadratic modulo `M` is `2 M`: the shift adds a multiple of `M`. -/
theorem quad_shift (A B C M m : Nat) :
    quad A B C (m + 2 * M) = quad A B C m + (2 * B + A * (2 * M - 1) + 2 * A * m) * M := by
  simp only [quad]
  rw [tri_add, tri_two_mul, Nat.mul_add B, Nat.mul_add A, Nat.mul_add A, Nat.add_mul, Nat.add_mul,
    Nat.mul_assoc 2 B M, Nat.mul_comm B (2 * M), Nat.mul_assoc 2 M B, Nat.mul_comm M B,
    Nat.mul_comm (A * (2 * M - 1)) M, ← Nat.mul_assoc M A, Nat.mul_comm M A, Nat.mul_assoc A M,
    Nat.mul_assoc 2 A m, Nat.mul_assoc 2 (A * m) M, Nat.mul_comm (A * m) M, ← Nat.mul_assoc 2 M,
    Nat.mul_comm (2 * M) (A * m), Nat.mul_assoc A m]
  omega

/-- **Periodicity mod `M`**: the values of a quadratic mod `M` have period `2 M` in the argument. -/
theorem quad_mod_periodic (A B C M m : Nat) : quad A B C (m + 2 * M) % M = quad A B C m % M := by
  rw [quad_shift, Nat.add_mul_mod_self_right]

theorem quad_mod_periodic_mul (A B C M : Nat) : ∀ k m, quad A B C (m + k * (2 * M)) % M = quad A B C m % M
  | 0, m => by rw [Nat.zero_mul, Nat.add_zero]
  | k + 1, m => by
    rw [Nat.succ_mul, ← Nat.add_assoc, quad_mod_periodic, quad_mod_periodic_mul A B C M k m]

/-- The bounded test: no `m < 2 M` has `quad A B C m ≡ a (mod M)`. -/
def quadMisses (A B C M a : Nat) : Bool := (List.range (2 * M)).all fun m => quad A B C m % M != a

/-- **Residue obstruction, general form**: if the bounded test passes (`0 < M`), no value of the quadratic is
`≡ a (mod M)`. -/
theorem quad_misses_sound {A B C M a : Nat} (hM : 0 < M) (h : quadMisses A B C M a = true) (m : Nat) :
    quad A B C m % M ≠ a := by
  have h2 : 0 < 2 * M := Nat.mul_pos (by decide) hM
  have e := Nat.div_add_mod' m (2 * M)
  rw [← e, Nat.add_comm, quad_mod_periodic_mul]
  have hx := List.all_eq_true.1 h (m % (2 * M)) (List.mem_range.2 (Nat.mod_lt m h2))
  exact bne_iff_ne.1 hx

/-- **The step count mod `M` has period `2 M L` in the round.** -/
theorem steps_mod_periodic (h : ∀ i, c.phaseOk i = true) (M n : Nat) :
    c.steps (n + 2 * M * c.len) % M = c.steps n % M := by
  have hL := len_pos_of_ok c h
  rw [steps_qpoly c h, steps_qpoly c h, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hL, qpoly, qpoly,
    quad_mod_periodic]

theorem steps_mod_periodic_mul (h : ∀ i, c.phaseOk i = true) (M : Nat) :
    ∀ k n, c.steps (n + k * (2 * M * c.len)) % M = c.steps n % M
  | 0, n => by rw [Nat.zero_mul, Nat.add_zero]
  | k + 1, n => by
    rw [Nat.succ_mul, ← Nat.add_assoc, steps_mod_periodic c h, steps_mod_periodic_mul h M k n]

/-- The bounded test on the step times: `2 M L` values. -/
def stepsMisses (M a : Nat) : Bool := (List.range (2 * M * c.len)).all fun n => c.steps n % M != a

/-- **Residue obstruction for the step times**: if the bounded test passes, no step time is `≡ a (mod M)`. -/
theorem steps_misses_sound (h : ∀ i, c.phaseOk i = true) {M a : Nat} (hM : 0 < M)
    (hs : stepsMisses c M a = true) (n : Nat) : c.steps n % M ≠ a := by
  have hP : 0 < 2 * M * c.len := Nat.mul_pos (Nat.mul_pos (by decide) hM) (len_pos_of_ok c h)
  have e := Nat.div_add_mod' n (2 * M * c.len)
  rw [← e, Nat.add_comm, steps_mod_periodic_mul c h]
  have hx := List.all_eq_true.1 hs (n % (2 * M * c.len)) (List.mem_range.2 (Nat.mod_lt n hP))
  exact bne_iff_ne.1 hx

/-! ## 3. Density: the counting function is `O(√X)` -/

/-- `#{n < k : c.steps n ≤ X}`. -/
def countBelow (X : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countBelow X k + if c.steps k ≤ X then 1 else 0

/-- The counting function `#{n : c.steps n ≤ X}` (every such `n` is `≤ X`, since `n ≤ c.steps n`). -/
def count (X : Nat) : Nat := countBelow c X (X + 1)

theorem countBelow_le (X : Nat) : ∀ k, countBelow c X k ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    have := countBelow_le X k
    simp only [countBelow]
    split <;> omega

theorem countBelow_full (X : Nat) : ∀ k, (∀ n, n < k → c.steps n ≤ X) → countBelow c X k = k
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := countBelow_full X k (fun n hn => hk n (Nat.lt_succ_of_lt hn))
    simp only [countBelow, ih, if_pos (hk k (Nat.lt_succ_self k))]

/-- Below `k`, the times `≤ X` are the first `countBelow c X k` rounds. -/
theorem countBelow_iff (h : ∀ i, c.phaseOk i = true) (X : Nat) :
    ∀ k n, n < k → (c.steps n ≤ X ↔ n < countBelow c X k)
  | 0, n, hn => absurd hn (Nat.not_lt_zero n)
  | k + 1, n, hn => by
    by_cases hk : c.steps k ≤ X
    · have hall : ∀ n, n < k + 1 → c.steps n ≤ X := fun n hn =>
        Nat.le_trans (steps_mono c h (Nat.le_of_lt_succ hn)) hk
      rw [countBelow_full c X (k + 1) hall]
      exact ⟨fun _ => hn, fun _ => hall n hn⟩
    · have e : countBelow c X (k + 1) = countBelow c X k := by
        simp only [countBelow, if_neg hk, Nat.add_zero]
      rw [e]
      cases Nat.lt_or_ge n k with
      | inl hlt => exact countBelow_iff h X k n hlt
      | inr hge =>
        have hnk : n = k := by omega
        subst hnk
        have := countBelow_le c X n
        exact ⟨fun hc => absurd hc hk, fun hc => absurd hc (Nat.not_lt_of_ge this)⟩

/-- **`count` is the counting function**: `c.steps n ≤ X` exactly for the first `count c X` rounds. -/
theorem steps_le_iff (h : ∀ i, c.phaseOk i = true) (X n : Nat) : c.steps n ≤ X ↔ n < count c X := by
  cases Nat.lt_or_ge n (X + 1) with
  | inl hn => exact countBelow_iff c h X (X + 1) n hn
  | inr hn =>
    have h1 : X < c.steps n := Nat.lt_of_lt_of_le hn (steps_ge h n)
    have h2 : count c X ≤ n := Nat.le_trans (countBelow_le c X (X + 1)) hn
    exact ⟨fun hc => absurd hc (Nat.not_le_of_gt h1), fun hc => absurd hc (Nat.not_lt_of_ge h2)⟩

/-- The quadratic lower bound: `A tri (n / L) ≤ c.steps n`. -/
theorem steps_ge_tri (h : ∀ i, c.phaseOk i = true) (n : Nat) : A c * tri (n / c.len) ≤ c.steps n := by
  rw [steps_qpoly c h]
  exact Nat.le_add_left _ _

theorem sq_succ_le (m : Nat) : (m + 1) * (m + 1) ≤ 2 * (m * (m - 1)) + 8 := by
  cases m with
  | zero => decide
  | succ k =>
    rw [Nat.add_sub_cancel]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    cases Nat.lt_or_ge k 2 with
    | inl hk =>
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> decide
    | inr hk =>
      have := Nat.mul_le_mul_right k hk
      omega

/-- **Density**: `A c * count² ≤ L² (4 X + 8 A c)`, i.e. `#{n : c.steps n ≤ X} ≤ 2 L √(X / A c + 2)` when
`0 < A c`. -/
theorem density (h : ∀ i, c.phaseOk i = true) (X : Nat) :
    A c * (count c X * count c X) ≤ c.len * c.len * (4 * X + 8 * A c) := by
  have hL := len_pos_of_ok c h
  cases hN : count c X with
  | zero => simp only [Nat.mul_zero, Nat.zero_le]
  | succ N =>
    -- round `N` has `c.steps N ≤ X`
    have hs : c.steps N ≤ X := (steps_le_iff c h X N).2 (by rw [hN]; exact Nat.lt_succ_self N)
    have hq := steps_ge_tri c h N
    have h2 : A c * (N / c.len * (N / c.len - 1)) ≤ 2 * X := by
      have := two_tri (N / c.len)
      rw [← this, Nat.mul_left_comm]
      omega
    -- `N + 1 ≤ L (m + 1)` with `m = N / L`
    have h1 : N + 1 ≤ c.len * (N / c.len + 1) := by
      have e := Nat.div_add_mod' N c.len
      have := Nat.mod_lt N hL
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
      omega
    have h3 : (N + 1) * (N + 1) ≤ c.len * (N / c.len + 1) * (c.len * (N / c.len + 1)) := Nat.mul_le_mul h1 h1
    have h4 := sq_succ_le (N / c.len)
    have e : c.len * (N / c.len + 1) * (c.len * (N / c.len + 1)) =
        c.len * c.len * ((N / c.len + 1) * (N / c.len + 1)) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm (N / c.len + 1), ← Nat.mul_assoc]
    rw [e] at h3
    have h5 : A c * ((N + 1) * (N + 1)) ≤ A c * (c.len * c.len * ((N / c.len + 1) * (N / c.len + 1))) :=
      Nat.mul_le_mul_left _ h3
    have h6 : A c * (c.len * c.len * ((N / c.len + 1) * (N / c.len + 1))) ≤
        A c * (c.len * c.len * (2 * (N / c.len * (N / c.len - 1)) + 8)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)
    have e2 : A c * (c.len * c.len * (2 * (N / c.len * (N / c.len - 1)) + 8)) =
        c.len * c.len * (2 * (A c * (N / c.len * (N / c.len - 1))) + 8 * A c) := by
      rw [Nat.mul_left_comm, Nat.mul_add, Nat.mul_left_comm (A c) 2, Nat.mul_comm (A c) 8]
    rw [e2] at h6
    have h7 : c.len * c.len * (2 * (A c * (N / c.len * (N / c.len - 1))) + 8 * A c) ≤
        c.len * c.len * (4 * X + 8 * A c) :=
      Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_trans h5 (Nat.le_trans h6 h7)

/-! ## 4. Intersections of two orbits -/

/-- **Common times are solutions of a binary quadratic Diophantine equation**, one per pair of residues. -/
theorem common_time_iff {d : MCert} (hc : ∀ i, c.phaseOk i = true) (hd : ∀ i, d.phaseOk i = true) :
    (∃ n m, c.steps n = d.steps m) ↔
      ∃ r s a b, r < c.len ∧ s < d.len ∧ qpoly c r a = qpoly d s b := by
  constructor
  · rintro ⟨n, m, e⟩
    exact ⟨n % c.len, m % d.len, n / c.len, m / d.len, Nat.mod_lt _ (len_pos_of_ok c hc),
      Nat.mod_lt _ (len_pos_of_ok d hd), by rw [← steps_qpoly c hc, ← steps_qpoly d hd, e]⟩
  · rintro ⟨r, s, a, b, hr, hs, e⟩
    refine ⟨a * c.len + r, b * d.len + s, ?_⟩
    rw [steps_closed c hc, steps_closed d hd, ← qpoly_eq_stepsAt, ← qpoly_eq_stepsAt, e]

/-- A power of a certificate is the same rounds grouped into `k`-fold cycles: the same time set. -/
theorem pow_same_times {k : Nat} (hk : 0 < k) (t : Nat) : (∃ n, (pow c k).steps n = t) ↔ ∃ n, c.steps n = t := by
  rw [OrbitAlg.steps_pow c hk]

/-- The first `K` step times. -/
def times (K : Nat) : List Nat := (List.range K).map c.steps

/-- The times `≤ X` among the first `K` of `c` that are also among the first `K'` of `d`. -/
def commonTimes (d : MCert) (K K' X : Nat) : List Nat :=
  ((times c K).filter fun t => decide (t ≤ X)).filter fun t => (times d K').any fun s => decide (s = t)

theorem mem_times (K t : Nat) : t ∈ times c K ↔ ∃ n, n < K ∧ c.steps n = t := by
  simp only [times, List.mem_map, List.mem_range]

/-- Once `K` rounds of `c` and `K'` rounds of `d` pass `X`, the first `K`, `K'` times hold every time `≤ X`. -/
theorem mem_times_of_le (h : ∀ i, c.phaseOk i = true) {K X : Nat} (hK : X < c.steps K) {t : Nat} (ht : t ≤ X) :
    (∃ n, c.steps n = t) ↔ t ∈ times c K := by
  rw [mem_times]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, lt_of_steps_lt c h (Nat.lt_of_le_of_lt ht hK), rfl⟩
  · rintro ⟨n, _, rfl⟩
    exact ⟨n, rfl⟩

/-- **`commonTimes` is exactly the set of common times `≤ X`** (when `K`, `K'` rounds pass `X`). -/
theorem commonTimes_spec {d : MCert} (hc : ∀ i, c.phaseOk i = true) (hd : ∀ i, d.phaseOk i = true)
    {K K' X : Nat} (hK : X < c.steps K) (hK' : X < d.steps K') (t : Nat) :
    t ∈ commonTimes c d K K' X ↔ t ≤ X ∧ (∃ n, c.steps n = t) ∧ (∃ m, d.steps m = t) := by
  simp only [commonTimes, List.mem_filter, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, s, hs, rfl⟩
    exact ⟨h2, (mem_times_of_le c hc hK h2).2 h1, (mem_times_of_le d hd hK' h2).2 hs⟩
  · rintro ⟨h2, h1, h3⟩
    exact ⟨⟨(mem_times_of_le c hc hK h2).1 h1, h2⟩, t, (mem_times_of_le d hd hK' h2).1 h3, rfl⟩

/-! ## 5. The Heisenberg image: the area term -/

/-- The product of a list of Heisenberg elements. -/
def prodH : List Heis → Heis
  | [] => 1
  | h :: l => h * prodH l

/-- The area term `Σ_{i<j} x_i y_j` of a list. -/
def levy : List Heis → Nat
  | [] => 0
  | h :: l => levy l + h.x * (l.map Heis.y).sum

theorem prodH_x : ∀ l : List Heis, (prodH l).x = (l.map Heis.x).sum
  | [] => rfl
  | h :: l => by
    show h.x + (prodH l).x = h.x + (l.map Heis.x).sum
    rw [prodH_x l]

theorem prodH_y : ∀ l : List Heis, (prodH l).y = (l.map Heis.y).sum
  | [] => rfl
  | h :: l => by
    show h.y + (prodH l).y = h.y + (l.map Heis.y).sum
    rw [prodH_y l]

/-- **Chen's iterated sum**: the `z` of a product is the sum of the `z`'s plus the area `Σ_{i<j} x_i y_j`. -/
theorem prodH_z : ∀ l : List Heis, (prodH l).z = (l.map Heis.z).sum + levy l
  | [] => rfl
  | h :: l => by
    show h.z + (prodH l).z + h.x * (prodH l).y = h.z + (l.map Heis.z).sum + (levy l + h.x * (l.map Heis.y).sum)
    rw [prodH_z l, prodH_y l]
    omega

theorem wPhi_prodH : ∀ w : List OrbitAlg.Gen, wPhi w = prodH (w.map phi)
  | [] => rfl
  | g :: w => by
    show phi g * wPhi w = phi g * prodH (w.map phi)
    rw [wPhi_prodH w]

theorem sum_map_add {α : Type} (f g : α → Nat) : ∀ l : List α, (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.sum_cons]
    rw [sum_map_add f g l]
    omega

/-- **The Lévy-area reading of `Φ`**: `(Φ c).z` is the sum of the frame lengths, plus `Σ blockLen_{i+1} · ga_i`,
plus the area `Σ_{i<j} x_i y_j` over the generator word. -/
theorem Phi_z : (Phi c).z = ((gensOf c).map fun g => g.ph.frameLen).sum +
    ((gensOf c).map fun g => g.exit.blockLen * g.ph.ga).sum + levy ((gensOf c).map phi) := by
  rw [Phi, wPhi_prodH, prodH_z, List.map_map, ← sum_map_add]
  rfl

/-- `Φ c` as a product: drift, slope and the area formula together. -/
theorem Phi_xyz : (Phi c).x = ((gensOf c).map fun g => (phi g).x).sum ∧
    (Phi c).y = ((gensOf c).map fun g => (phi g).y).sum ∧
    (Phi c).z = ((gensOf c).map fun g => (phi g).z).sum + levy ((gensOf c).map phi) := by
  rw [Phi, wPhi_prodH, prodH_x, prodH_y, prodH_z, List.map_map, List.map_map, List.map_map]
  exact ⟨rfl, rfl, rfl⟩

/-! ## Instances (kernel facts) -/

section inst
open LinearCerts (c09) in
theorem ok09 : ∀ i, c09.phaseOk i = true := (ok_of_checkPath c09 LinearCerts.check09).2
theorem ok21 : ∀ i, c21.phaseOk i = true := (ok_of_checkPath c21 check21).2
theorem ok32 : ∀ i, c32.phaseOk i = true := (ok_of_checkPath c32 check32).2
theorem ok36 : ∀ i, c36.phaseOk i = true := (ok_of_checkPath c36 check36).2
theorem ok15m : ∀ i, MultiCounter.Ex15.c15m.phaseOk i = true :=
  (ok_of_checkPath _ MultiCounter.Ex15.check15m).2

/-- The quadratics of the four `OrbitArith` instances: `(A; B_0, …; C_0, …)`.  `c21`: `q_0(m) = 14 + 37 m + 16 tri m`,
`q_1(m) = 29 + 45 m + 16 tri m` (as in `OrbitArith.arith21`). -/
theorem coeffs : A c21 = 16 ∧ B c21 0 = 37 ∧ B c21 1 = 45 ∧ C c21 0 = 14 ∧ C c21 1 = 29 ∧
    A c32 = 4 ∧ B c32 0 = 14 ∧ B c32 1 = 16 ∧ C c32 0 = 9 ∧ C c32 1 = 14 ∧
    A c36 = 4 ∧ B c36 0 = 16 ∧ B c36 1 = 18 ∧ C c36 0 = 6 ∧ C c36 1 = 12 ∧
    A LinearCerts.c09 = 12 ∧ B LinearCerts.c09 0 = 26 ∧ B LinearCerts.c09 1 = 30 ∧ B LinearCerts.c09 2 = 34 ∧
    C LinearCerts.c09 0 = 5 ∧ C LinearCerts.c09 1 = 9 ∧ C LinearCerts.c09 2 = 15 := by decide

/-- **Missed residue classes.**  No step time of `c21` is `≡ 1 (mod 3)` or `≡ 3 (mod 7)`; none of `c32` is
`≡ 0 (mod 4)`; every step time of `c36` is even; every step time of `c09` is odd; none of `c15m` is `≡ 2 (mod 5)`. -/
theorem missed21 (n : Nat) : c21.steps n % 3 ≠ 1 ∧ c21.steps n % 7 ≠ 3 :=
  ⟨steps_misses_sound c21 ok21 (by decide) (by decide) n, steps_misses_sound c21 ok21 (by decide) (by decide) n⟩

theorem missed32 (n : Nat) : c32.steps n % 4 ≠ 0 := steps_misses_sound c32 ok32 (by decide) (by decide) n

theorem missed36 (n : Nat) : c36.steps n % 2 = 0 := by
  have := steps_misses_sound c36 ok36 (M := 2) (a := 1) (by decide) (by decide) n
  omega

theorem missed09 (n : Nat) : LinearCerts.c09.steps n % 2 = 1 := by
  have := steps_misses_sound LinearCerts.c09 ok09 (M := 2) (a := 0) (by decide) (by decide) n
  omega

theorem missed15m (n : Nat) : MultiCounter.Ex15.c15m.steps n % 5 ≠ 2 :=
  steps_misses_sound _ ok15m (by decide) (by decide) n

/-- The bounds used for the intersections: 30, 60, 60, 52 rounds pass time 2000. -/
theorem pass2000 : 2000 < c21.steps 30 ∧ 2000 < c32.steps 60 ∧ 2000 < c36.steps 60 ∧
    2000 < LinearCerts.c09.steps 52 := by decide

/-- **Common times `≤ 2000`** (kernel fact): `c21` and `c32` share exactly `14` and `74`; `c21` and `c36` share
none; `c32` and `c36` share exactly `30`; `c21` and `c09` share exactly `135` and `305`. -/
theorem common_lists : commonTimes c21 c32 30 60 2000 = [14, 74] ∧ commonTimes c21 c36 30 60 2000 = [] ∧
    commonTimes c32 c36 60 60 2000 = [30] ∧ commonTimes c21 LinearCerts.c09 30 52 2000 = [135, 305] := by
  decide

/-- The same as statements about the step functions. -/
theorem common21_32 (t : Nat) (ht : t ≤ 2000) :
    ((∃ n, c21.steps n = t) ∧ ∃ m, c32.steps m = t) ↔ t = 14 ∨ t = 74 := by
  have h := commonTimes_spec c21 ok21 ok32 pass2000.1 pass2000.2.1 t
  rw [common_lists.1] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  exact ⟨fun hc => h.2 ⟨ht, hc⟩, fun ho => (h.1 ho).2⟩

theorem common21_36 (t : Nat) (ht : t ≤ 2000) : ¬ ((∃ n, c21.steps n = t) ∧ ∃ m, c36.steps m = t) := by
  have h := commonTimes_spec c21 ok21 ok36 pass2000.1 pass2000.2.2.1 t
  rw [common_lists.2.1] at h
  exact fun hc => List.not_mem_nil (h.2 ⟨ht, hc⟩)

theorem common21_09 (t : Nat) (ht : t ≤ 2000) :
    ((∃ n, c21.steps n = t) ∧ ∃ m, LinearCerts.c09.steps m = t) ↔ t = 135 ∨ t = 305 := by
  have h := commonTimes_spec c21 ok21 ok09 pass2000.1 pass2000.2.2.2 t
  rw [common_lists.2.2.2] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  exact ⟨fun hc => h.2 ⟨ht, hc⟩, fun ho => (h.1 ho).2⟩

/-- The 44 sample certificates of `MultiCert`, `LinearCerts`, `DupCert` and `MultiCounter`.  Not every `MCert`
in the library: `c21s`, `OrbitClosed.cProg` and `cHd` (`Φ = (1, 12, 26)`) are omitted. -/
def allCerts : List MCert :=
  [c21, c32, c36,
   LinearCerts.c00, LinearCerts.c01, LinearCerts.c02, LinearCerts.c03, LinearCerts.c04, LinearCerts.c05,
   LinearCerts.c06, LinearCerts.c09, LinearCerts.c10, LinearCerts.c12, LinearCerts.c13, LinearCerts.c14,
   LinearCerts.c16, LinearCerts.c17, LinearCerts.c18, LinearCerts.c20, LinearCerts.c24, LinearCerts.c25,
   LinearCerts.c26, LinearCerts.c27, LinearCerts.c28, LinearCerts.c29, LinearCerts.c30, LinearCerts.c31,
   LinearCerts.c32, LinearCerts.c33, LinearCerts.c34, LinearCerts.c35, LinearCerts.c40, LinearCerts.c41,
   LinearCerts.c43, LinearCerts.c45, LinearCerts.c46, LinearCerts.c47, LinearCerts.c49, LinearCerts.c51,
   DupCert.c11, DupCert.c23, DupCert.c53, MultiCounter.Ex15.c15m, MultiCounter.Ex21.c21]

/-- **The `Φ` table** over the 44 sample certificates in `allCerts` (`(x, y, z)` = (drift, slope, constant); the
cycle takes `z + y n` head steps).  Every listed instance has drift `x = 1`. -/
theorem phi_table : allCerts.map Phi =
    [⟨1, 16, 37⟩, ⟨1, 4, 10⟩, ⟨1, 4, 12⟩,
     ⟨1, 6, 14⟩, ⟨1, 8, 4⟩, ⟨1, 6, 13⟩, ⟨1, 14, 29⟩, ⟨1, 9, 15⟩, ⟨1, 8, 15⟩,
     ⟨1, 8, 14⟩, ⟨1, 12, 26⟩, ⟨1, 6, 19⟩, ⟨1, 10, 16⟩, ⟨1, 14, 33⟩, ⟨1, 14, 58⟩,
     ⟨1, 8, 15⟩, ⟨1, 8, 15⟩, ⟨1, 5, 9⟩, ⟨1, 4, 7⟩, ⟨1, 14, 33⟩, ⟨1, 14, 18⟩,
     ⟨1, 6, 14⟩, ⟨1, 14, 54⟩, ⟨1, 14, 26⟩, ⟨1, 6, 10⟩, ⟨1, 8, 20⟩, ⟨1, 8, 15⟩,
     ⟨1, 8, 15⟩, ⟨1, 8, 14⟩, ⟨1, 8, 15⟩, ⟨1, 8, 17⟩, ⟨1, 12, 43⟩, ⟨1, 10, 25⟩,
     ⟨1, 12, 28⟩, ⟨1, 6, 12⟩, ⟨1, 12, 26⟩, ⟨1, 6, 13⟩, ⟨1, 6, 12⟩, ⟨1, 6, 11⟩,
     ⟨1, 12, 36⟩, ⟨1, 12, 40⟩, ⟨1, 12, 52⟩, ⟨1, 12, 25⟩, ⟨1, 8, 16⟩] := by decide +kernel

/-- Powers: `Φ (pow c21 2) = (2, 32, 90)`, `Φ (pow c21 3) = (3, 48, 159)`, `Φ (pow c32 2) = (2, 8, 24)`,
`Φ (pow c09 2) = (2, 24, 64)`. -/
theorem phi_powers : Phi (pow c21 2) = ⟨2, 32, 90⟩ ∧ Phi (pow c21 3) = ⟨3, 48, 159⟩ ∧
    Phi (pow c32 2) = ⟨2, 8, 24⟩ ∧ Phi (pow LinearCerts.c09 2) = ⟨2, 24, 64⟩ := by decide +kernel

/-- **Slopes** (kernel check over the table): on every instance in `allCerts` `x = 1` and `4 ≤ y`, so `2 x ≤ y`
(the Poet's conjecture) holds with room there; the minimum slope `4` is attained by `MultiCert.c32` (not
`LinearCerts.c32`, slope 8), `MultiCert.c36` and `LinearCerts.c20`. -/
theorem slopes : allCerts.all (fun c => (Phi c).x == 1 && 4 ≤ (Phi c).y) = true := by decide +kernel

/-- **The area term on a composite**: for `pow c21 2` the word is `(1,8,15) (0,8,14) (1,8,15) (0,8,14)`,
`Σ z_i = 58`, `Σ_{i<j} x_i y_j = 32`, and `(Φ (pow c21 2)).z = 90 = 58 + 32`; on `c09` (`ga = 0` throughout, so the
`blockLen · ga` term of `Phi_z` is not exercised here): `Σ z_i = 22`, area `4`, `z = 26`. -/
theorem levy_pow21 : (((gensOf (pow c21 2)).map phi).map Heis.z).sum = 58 ∧
    levy ((gensOf (pow c21 2)).map phi) = 32 ∧ (Phi (pow c21 2)).z = 90 ∧
    (((gensOf LinearCerts.c09).map phi).map Heis.z).sum = 22 ∧ levy ((gensOf LinearCerts.c09).map phi) = 4 ∧
    (Phi LinearCerts.c09).z = 26 := by decide +kernel

end inst

end OrbitTimes
