import Ski.OrbitAlg
open Term

/-!
# OrbitPrim: unique primitive factorization of certified cycles

`OrbitAlg.pow c k` repeats the phase list of a `MultiCert` certificate `k` times; the run is unchanged and one
cycle of `pow c k` is `k` cycles of `c`.  This module shows that every certificate is a power of a unique
PRIMITIVE certificate, its primitive root, and that conjugation (`OrbitAlg.conj`) rotates the root.

WORDS (lists over any type with decidable equality).
* `IsPower w u k` is `w = rep k u`.  `Primitive u`: `u ≠ []` and `rep k v ≠ u` for all `k ≥ 2` and all `v`.
* `per w` is the least `d ≥ 1` with `d ∣ |w|` and `w = rep (|w| / d) (take d w)`, found by a bounded search
  (`firstP`); `root w = take (per w) w`, `wexpo w = |w| / per w`.  All three are computable.
* `Per w d` (a cyclic period): `w[i]? = w[(i + d) % |w|]?` for every `i < |w|`.  Cyclic periods are closed
  under `+`, `-`, `%` and hence `gcd` (`per_gcd`, by `Nat.gcd.induction`); this replaces Fine–Wilf, because both
  periods divide `|w|`.  `rep_of_per`: a cyclic period `d ∣ |w|`, `d > 0`, makes `w` the power of `take d w`.

PROVED (words).
* `root_factor`: `w = rep (wexpo w) (root w)` for every `w` (both sides `[]` for `w = []`).
* `root_primitive`, `wexpo_pos`, `exists_primitive`: for `w ≠ []` the root is primitive and the exponent `≥ 1`.
* `eq_of_rep_eq` (uniqueness): `0 < k`, `Primitive u`, `Primitive u'`, `rep k u = rep k' u'` give `u = u'` and
  `k = k'`.  (`0 < k` is needed: `rep 0 u = rep 0 u' = []` for all `u`, `u'`.)  `root_rep`: the root and
  exponent of `rep k u` are `u` and `k`.  `primitive_iff`: `Primitive u ↔ u ≠ [] ∧ root u = u`, which makes
  `Primitive` decidable.
* Rotation (`List.rotateLeft`, core Lean; `IsRot a b := ∃ j, b = a.rotateLeft j`): `getElem?_rotateLeft`,
  `rotateLeft_rep` (rotating `rep k u` by `j` is `rep k` of `u` rotated by `j`), `rotateLeft_inv`, `isRot_symm`;
  `primitive_rotateLeft` (rotations of primitive words are primitive); `root_rotateLeft`: the root of
  `w.rotateLeft j` is `(root w).rotateLeft j` and the exponents agree; `root_isRot`: rotations have rotated
  roots and equal exponents.

CERTIFICATES.  `prim c := { c with phases := root c.phases }`, `expo c := wexpo c.phases`.
"The same" below always means EQUALITY OF CERTIFICATE DATA: the six fields `ctx`, `base`, `phases`, `trLen`,
`n0`, `z0` of `MCert` (`mcert_ext`).  `prim` changes only `phases` (`prim_data`).
* `pow_prim` (factorization): `pow (prim c) (expo c) = c`, for every `c`.  `len_prim`: `c.len = expo c *
  (prim c).len`.  `prim_primitive`, `expo_pos` for `0 < c.len`.
* Same run, same check: `ph_prim` (every index reads the same phase), `phaseOk_prim`, `check_prim`
  (`check (prim c) t = check c t`), `nxt_prim`, `phaseLen_prim`, `phaseOut_prim`, `cnt_prim`, `lenK_prim`,
  `nAt_prim`, `steps_prim`, `zAt_prim` (all via `OrbitAlg.ph_pow` and its consequences, through `pow_prim`).
* Uniqueness: `pow_inj`: `0 < k`, `p.phases` and `p'.phases` primitive, `pow p k = pow p' k'` give `p = p'`
  and `k = k'`; `prim_unique`: if `pow p k = c` with `p.phases` primitive and `0 < k`, then `p = prim c` and
  `k = expo c`; `prim_pow_eq`: `prim (pow p k) = p` and `expo (pow p k) = k` for primitive `p.phases`, `0 < k`.
* Drift and cycle length: `drift_prim`: if every phase passes, `c.drift = expo c * (prim c).drift`;
  `cycLen_prim`: one cycle of `c` is `expo c` CONSECUTIVE cycles of `prim c`,
  `c.lenK 0 c.len n = (prim c).lenK 0 (expo c * (prim c).len) n`; `cycLen_sum` (every phase passes): the
  sub-cycles start at parameters `n, n + d, …, n + (k - 1) d` (`d = (prim c).drift`, `k = expo c`),
  `c.lenK 0 c.len n = cycSum (prim c) n (expo c)`, the sum over `j < k` of `(prim c).lenK 0 (prim c).len (n + j d)`.
  WARNING: "the cycle length of `c` at `n` is `k` times the cycle length of `prim c` at `n`" is FALSE read
  literally (the sub-cycles run at growing parameters); counterexample `cycLen_pow21`, `not_times21`: for
  `c = pow c21 2` (`k = 2`, `d = 1`) one cycle takes `(37 + 16 n) + (37 + 16 (n + 1)) = 90 + 32 n`
  head steps, against `2 (37 + 16 n) = 74 + 32 n`.
  What holds literally with the factor `k`: the number of phases (`len_prim`) and the drift (`drift_prim`).
* Bundled: `passing_factor`: a passing `c` has a primitive passing `p` with the same `ctx`, `base`, `trLen`,
  `n0`, `z0` and `k ≥ 1` with `pow p k = c`, and every such factorization is this one.
* Conjugation: `conj_phases`: `(conj c j).phases = c.phases.rotateLeft j`; `prim_conj`: the root phases of
  `conj c j` are those of `prim c` rotated by `j`, with the same exponent; `prim_conj_comm`:
  `prim (conj c j) = conj (prim c) j` (all six fields; the transients agree because `prim c` has the same run).

INSTANCES.  `primitive21`: `c21.phases` is primitive (`decide +kernel`, through `primitive_iff`);
`prim_pow21`: `prim (pow c21 2)` has the phases of `c21` and `expo (pow c21 2) = 2` (`decide +kernel`), and
`prim_pow21'` (the same, from `prim_pow_eq`); `prim_conj21`: the root phases of `conj c21 1` are `c21.phases`
rotated by one.  `cycLen_pow21`: one cycle of `pow c21 2` takes `90 + 32 n` head
steps; `not_times21`: that is not `2 * (c21` cycle at `n)`.

NOT CLAIMED.  Uniqueness is about certificate data only.  Different certificates (other `ctx` or `base`, other
transient `trLen`/`n0`/`z0`, other phase data, `conj c j` for other `j`) can certify the same term and the same
head run; nothing here says that a term, or a run, has a unique certificate, a unique primitive certificate, or
a unique cycle structure.  Primitivity is a property of the phase LIST (no repetition of a shorter list of
phases), not of the run: a primitive certificate may still have a run with a smaller period in some other
certificate syntax.  Nothing about census classes (PERIODIC, LINEAR, ...), universality, or decidability of
normalization.  The decidability of `Primitive` is for lists with decidable equality (`Phase` derives it here).
-/

namespace OrbitPrim
open ParityStack (Hd runH)
open MultiCert (Phase MCert check)
open OrbitAlg (rep length_rep pow conj zAt)

/-! ## Words -/

section words
variable {α : Type}

/-- `w` is the `k`-th power of `u`. -/
def IsPower (w u : List α) (k : Nat) : Prop := w = rep k u

/-- A primitive word: nonempty and not a power `rep k v` with `k ≥ 2`. -/
def Primitive (u : List α) : Prop := u ≠ [] ∧ ∀ (k : Nat) (v : List α), 2 ≤ k → rep k v ≠ u

theorem rep_one (v : List α) : rep 1 v = v := List.append_nil v

theorem rep_add (v : List α) : ∀ a b, rep (a + b) v = rep a v ++ rep b v
  | 0, b => by rw [Nat.zero_add]; rfl
  | a + 1, b => by
    rw [Nat.add_right_comm]
    show v ++ rep (a + b) v = (v ++ rep a v) ++ rep b v
    rw [rep_add v a b, List.append_assoc]

theorem rep_rep (v : List α) (b : Nat) : ∀ a, rep a (rep b v) = rep (a * b) v
  | 0 => by rw [Nat.zero_mul]; rfl
  | a + 1 => by
    show rep b v ++ rep a (rep b v) = _
    rw [rep_rep v b a, Nat.succ_mul, Nat.add_comm (a * b) b, rep_add]

theorem getElem?_rep (u : List α) : ∀ (k i : Nat), i < k * u.length → (rep k u)[i]? = u[i % u.length]?
  | 0, i, h => by rw [Nat.zero_mul] at h; exact absurd h (Nat.not_lt_zero _)
  | k + 1, i, h => by
    show (u ++ rep k u)[i]? = _
    by_cases hi : i < u.length
    · rw [List.getElem?_append_left hi, Nat.mod_eq_of_lt hi]
    · have hle : u.length ≤ i := Nat.le_of_not_lt hi
      have h' : i - u.length < k * u.length := by rw [Nat.succ_mul] at h; omega
      rw [List.getElem?_append_right hle, getElem?_rep u k (i - u.length) h', ← Nat.mod_eq_sub_mod hle]

/-- The first `j` copies of `v` are the first `j * |v|` letters of `rep m v`, `j ≤ m`. -/
theorem take_rep (v : List α) : ∀ (j m : Nat), j ≤ m → (rep m v).take (j * v.length) = rep j v
  | 0, m, _ => by rw [Nat.zero_mul, List.take_zero]; rfl
  | j + 1, 0, h => absurd h (Nat.not_succ_le_zero j)
  | j + 1, m + 1, h => by
    show (v ++ rep m v).take ((j + 1) * v.length) = v ++ rep j v
    rw [Nat.succ_mul, Nat.add_comm, List.take_length_add_append, take_rep v j m (Nat.le_of_succ_le_succ h)]

/-- `x` is the first `|x|` letters of any `rep a x` with `a ≥ 1`. -/
theorem take_rep_self (x : List α) {a : Nat} (ha : 0 < a) : (rep a x).take x.length = x := by
  have h := take_rep x 1 a ha
  rw [Nat.one_mul, rep_one] at h
  exact h

/-! ### Cyclic periods -/

/-- `d` is a cyclic period of `w`: shifting indices by `d` (mod `|w|`) reads the same letters. -/
def Per (w : List α) (d : Nat) : Prop := ∀ i, i < w.length → w[i]? = w[(i + d) % w.length]?

theorem per_zero (w : List α) : Per w 0 := fun i h => by rw [Nat.add_zero, Nat.mod_eq_of_lt h]

theorem per_add {w : List α} {d e : Nat} (hd : Per w d) (he : Per w e) : Per w (d + e) := by
  intro i hi
  have hn : 0 < w.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  rw [hd i hi, he ((i + d) % w.length) (Nat.mod_lt _ hn), Nat.mod_add_mod, Nat.add_assoc]

theorem per_sub {w : List α} {d e : Nat} (hd : Per w d) (he : Per w e) (hle : e ≤ d) : Per w (d - e) := by
  intro i hi
  have hn : 0 < w.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  rw [he ((i + (d - e)) % w.length) (Nat.mod_lt _ hn), Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel hle]
  exact hd i hi

theorem per_mul {w : List α} {d : Nat} (hd : Per w d) : ∀ m, Per w (m * d)
  | 0 => by rw [Nat.zero_mul]; exact per_zero w
  | m + 1 => by rw [Nat.succ_mul]; exact per_add (per_mul hd m) hd

theorem per_mod {w : List α} {p q : Nat} (hp : Per w p) (hq : Per w q) : Per w (q % p) := by
  have h := Nat.mod_add_div q p
  have e : q % p = q - p * (q / p) := by omega
  have hle : p * (q / p) ≤ q := by omega
  rw [e]
  exact per_sub hq (by rw [Nat.mul_comm]; exact per_mul hp _) hle

/-- Cyclic periods are closed under `gcd`. -/
theorem per_gcd {w : List α} (p q : Nat) (hp : Per w p) (hq : Per w q) : Per w (Nat.gcd p q) :=
  Nat.gcd.induction (P := fun p q => Per w p → Per w q → Per w (Nat.gcd p q)) p q
    (fun n _ hq => by rw [Nat.gcd_zero_left]; exact hq)
    (fun _ _ _ ih hp hq => by rw [Nat.gcd_rec]; exact ih (per_mod hp hq) hp) hp hq

/-- A power has the length of its base as a cyclic period. -/
theorem per_of_rep (u : List α) (k : Nat) : Per (rep k u) u.length := by
  intro i hi
  rw [length_rep] at hi ⊢
  have hn : 0 < k * u.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  rw [getElem?_rep u k i hi, getElem?_rep u k _ (Nat.mod_lt _ hn),
    Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ k), Nat.add_mod_right]

/-- A cyclic period `d > 0` dividing `|w|` makes `w` the `|w| / d`-th power of its first `d` letters. -/
theorem rep_of_per {w : List α} {d : Nat} (hd : 0 < d) (hdvd : d ∣ w.length) (hp : Per w d) :
    w = rep (w.length / d) (w.take d) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < w.length
  · have hn : 0 < w.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
    have hdn : d ≤ w.length := Nat.le_of_dvd hn hdvd
    have hlt : (w.take d).length = d := by rw [List.length_take, Nat.min_eq_left hdn]
    have hi' : i < w.length / d * (w.take d).length := by rw [hlt, Nat.div_mul_cancel hdvd]; exact hi
    rw [getElem?_rep _ _ _ hi', hlt, List.getElem?_take, if_pos (Nat.mod_lt _ hd)]
    have h := per_mul hp (i / d) (i % d) (Nat.lt_of_lt_of_le (Nat.mod_lt _ hd) hdn)
    rw [h, Nat.mul_comm (i / d) d, Nat.mod_add_div, Nat.mod_eq_of_lt hi]
  · have hle : w.length ≤ i := Nat.le_of_not_lt hi
    rw [List.getElem?_eq_none hle, List.getElem?_eq_none]
    rw [length_rep, List.length_take]
    exact Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_left d w.length))
      (Nat.le_of_eq (Nat.div_mul_cancel hdvd))) hle

/-- A primitive `x` with `rep a x = rep m y` (`a ≥ 1`, `y ≠ []`, `|y| ∣ |x|`) has `|x| = |y|`. -/
theorem len_eq_of_prim {x y : List α} {a m : Nat} (hx : Primitive x) (ha : 0 < a) (hy : 0 < y.length)
    (h : rep a x = rep m y) (hdvd : y.length ∣ x.length) : x.length = y.length := by
  have hq : x.length / y.length * y.length = x.length := Nat.div_mul_cancel hdvd
  have hlen : a * x.length = m * y.length := by rw [← length_rep, ← length_rep, h]
  have hqm : x.length / y.length ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ hy
    rw [hq, ← hlen]
    exact Nat.le_mul_of_pos_left _ ha
  have hxq : x = rep (x.length / y.length) y := by
    have e := take_rep_self x ha
    rw [h, ← hq, take_rep y _ _ hqm] at e
    exact e.symm
  have hx0 : 0 < x.length := List.length_pos_iff.2 hx.1
  generalize x.length / y.length = q at hq hxq
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, Nat.zero_mul] at hq; omega
  have hq2 : ¬ 2 ≤ q := fun h2 => hx.2 _ y h2 hxq.symm
  have hq1 : q = 1 := by omega
  rw [hq1, Nat.one_mul] at hq
  exact hq.symm

/-- **Uniqueness of the primitive root**: equal powers (`k ≥ 1`) of primitive words have equal bases and
exponents. -/
theorem eq_of_rep_eq {u u' : List α} {k k' : Nat} (hk : 0 < k) (hu : Primitive u) (hu' : Primitive u')
    (h : rep k u = rep k' u') : u = u' ∧ k = k' := by
  have hL : 0 < u.length := List.length_pos_iff.2 hu.1
  have hlen : k * u.length = k' * u'.length := by rw [← length_rep, ← length_rep, h]
  have hk' : 0 < k' := Nat.pos_of_ne_zero (fun h0 => by
    rw [h0, Nat.zero_mul] at hlen; exact Nat.ne_of_gt (Nat.mul_pos hk hL) hlen)
  have hp : Per (rep k u) u.length := per_of_rep u k
  have hp' : Per (rep k u) u'.length := by rw [h]; exact per_of_rep u' k'
  have hg := per_gcd _ _ hp hp'
  have hg0 : 0 < Nat.gcd u.length u'.length := Nat.gcd_pos_of_pos_left _ hL
  have hgn : Nat.gcd u.length u'.length ∣ (rep k u).length := by
    rw [length_rep]; exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_left _ _)
  have hw := rep_of_per hg0 hgn hg
  have hn : 0 < (rep k u).length := by rw [length_rep]; exact Nat.mul_pos hk hL
  have hy : ((rep k u).take (Nat.gcd u.length u'.length)).length = Nat.gcd u.length u'.length := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_dvd hn hgn)]
  have e1 : u.length = Nat.gcd u.length u'.length := by
    rw [← hy]; exact len_eq_of_prim hu hk (by rw [hy]; exact hg0) hw (by rw [hy]; exact Nat.gcd_dvd_left _ _)
  have e2 : u'.length = Nat.gcd u.length u'.length := by
    rw [← hy]
    exact len_eq_of_prim hu' hk' (by rw [hy]; exact hg0) (h.symm.trans hw) (by rw [hy]; exact Nat.gcd_dvd_right _ _)
  have hu1 : u = (rep k u).take (Nat.gcd u.length u'.length) := by rw [← e1, take_rep_self u hk]
  have hu2 : u' = (rep k u).take (Nat.gcd u.length u'.length) := by rw [← e2, h, take_rep_self u' hk']
  have huu : u = u' := hu1.trans hu2.symm
  refine ⟨huu, ?_⟩
  rw [← huu] at hlen
  exact Nat.eq_of_mul_eq_mul_right hL hlen

/-! ### The computable root -/

/-- The first `d' ∈ [d, d + f]` with `P d'` (or `d + f` if none). -/
def firstP (P : Nat → Bool) : Nat → Nat → Nat
  | d, 0 => d
  | d, f + 1 => bif P d then d else firstP P (d + 1) f

theorem firstP_spec (P : Nat → Bool) : ∀ (f d : Nat), P (d + f) = true → P (firstP P d f) = true
  | 0, d, h => h
  | f + 1, d, h => by
    cases hP : P d
    · show P (bif P d then d else firstP P (d + 1) f) = true
      rw [hP]
      exact firstP_spec P f (d + 1) (by rw [Nat.add_right_comm, Nat.add_assoc]; exact h)
    · show P (bif P d then d else firstP P (d + 1) f) = true
      rw [hP]; exact hP

theorem firstP_min (P : Nat → Bool) : ∀ (f d e : Nat), d ≤ e → e < firstP P d f → P e = false
  | 0, d, e, h1, h2 => absurd h2 (Nat.not_lt_of_le h1)
  | f + 1, d, e, h1, h2 => by
    cases hP : P d
    · have h2' : e < firstP P (d + 1) f := by
        have : firstP P d (f + 1) = firstP P (d + 1) f := by
          show (bif P d then d else firstP P (d + 1) f) = _; rw [hP]; rfl
        rw [this] at h2; exact h2
      by_cases he : e = d
      · rw [he]; exact hP
      · exact firstP_min P f (d + 1) e (by omega) h2'
    · have : firstP P d (f + 1) = d := by
        show (bif P d then d else firstP P (d + 1) f) = _; rw [hP]; rfl
      rw [this] at h2; exact absurd h2 (Nat.not_lt_of_le h1)

theorem firstP_ge (P : Nat → Bool) : ∀ (f d : Nat), d ≤ firstP P d f
  | 0, d => Nat.le_refl d
  | f + 1, d => by
    show d ≤ (bif P d then d else firstP P (d + 1) f)
    cases P d
    · exact Nat.le_trans (Nat.le_succ d) (firstP_ge P f (d + 1))
    · exact Nat.le_refl d

theorem firstP_le (P : Nat → Bool) : ∀ (f d : Nat), firstP P d f ≤ d + f
  | 0, d => Nat.le_refl d
  | f + 1, d => by
    show (bif P d then d else firstP P (d + 1) f) ≤ d + (f + 1)
    cases P d
    · show firstP P (d + 1) f ≤ d + (f + 1); have := firstP_le P f (d + 1); omega
    · exact Nat.le_add_right d _

variable [DecidableEq α]

/-- `d` is a period of `w` in the sense of the root: `0 < d`, `d ∣ |w|`, `w = rep (|w| / d) (take d w)`. -/
def isPer (w : List α) (d : Nat) : Bool :=
  decide (0 < d) && decide (w.length % d = 0) && decide (w = rep (w.length / d) (w.take d))

theorem isPer_iff (w : List α) (d : Nat) :
    isPer w d = true ↔ 0 < d ∧ w.length % d = 0 ∧ w = rep (w.length / d) (w.take d) := by
  simp only [isPer, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- The least period (`1 ≤ per w ≤ |w|` for `w ≠ []`). -/
def per (w : List α) : Nat := firstP (isPer w) 1 (w.length - 1)

/-- The primitive root. -/
def root (w : List α) : List α := w.take (per w)

/-- The exponent of the primitive root. -/
def wexpo (w : List α) : Nat := w.length / per w

theorem per_pos (w : List α) : 0 < per w := firstP_ge _ _ _

theorem per_le {w : List α} (hw : w ≠ []) : per w ≤ w.length := by
  have hn : 0 < w.length := List.length_pos_iff.2 hw
  have := firstP_le (isPer w) (w.length - 1) 1
  unfold per; omega

theorem isPer_len {w : List α} (hw : w ≠ []) : isPer w w.length = true := by
  have hn : 0 < w.length := List.length_pos_iff.2 hw
  rw [isPer_iff, Nat.mod_self, Nat.div_self hn, List.take_length, rep_one]
  exact ⟨hn, rfl, rfl⟩

theorem per_spec {w : List α} (hw : w ≠ []) : isPer w (per w) = true := by
  have hn : 0 < w.length := List.length_pos_iff.2 hw
  apply firstP_spec
  have e : 1 + (w.length - 1) = w.length := by omega
  rw [e]; exact isPer_len hw

theorem per_min (w : List α) {e : Nat} (he : 0 < e) (hlt : e < per w) : isPer w e = false :=
  firstP_min _ _ _ _ he hlt

theorem root_nil : root ([] : List α) = [] := List.take_nil

/-- **Factorization**: every word is the `wexpo`-th power of its root. -/
theorem root_factor (w : List α) : w = rep (wexpo w) (root w) := by
  by_cases hw : w = []
  · rw [hw, root_nil, OrbitAlg.rep_nil]
  · exact ((isPer_iff w (per w)).1 (per_spec hw)).2.2

theorem length_root {w : List α} (hw : w ≠ []) : (root w).length = per w := by
  rw [root, List.length_take, Nat.min_eq_left (per_le hw)]

theorem wexpo_pos {w : List α} (hw : w ≠ []) : 0 < wexpo w := Nat.div_pos (per_le hw) (per_pos w)

/-- The root is primitive. -/
theorem root_primitive {w : List α} (hw : w ≠ []) : Primitive (root w) := by
  refine ⟨fun h => ?_, fun k v hk hv => ?_⟩
  · have := length_root hw; rw [h] at this; exact Nat.ne_of_gt (per_pos w) this.symm
  · have hlen : k * v.length = per w := by rw [← length_root hw, ← hv, length_rep]
    have hv0 : 0 < v.length := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0, Nat.mul_zero] at hlen; exact Nat.ne_of_gt (per_pos w) hlen.symm)
    have hlt : v.length < per w := by
      rw [← hlen]
      exact Nat.lt_of_lt_of_le (by omega : v.length < 2 * v.length) (Nat.mul_le_mul_right _ hk)
    have hw' : w = rep (wexpo w * k) v := by rw [← rep_rep, hv]; exact root_factor w
    generalize wexpo w * k = m at hw'
    have hn : w.length = m * v.length := by rw [hw', length_rep]
    have hm : 0 < m := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0, Nat.zero_mul] at hn; exact hw (List.eq_nil_of_length_eq_zero hn))
    have htake : w.take v.length = v := by rw [hw']; exact take_rep_self v hm
    have hT : isPer w v.length = true := by
      rw [isPer_iff]
      refine ⟨hv0, ?_, ?_⟩
      · rw [hn]; exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left _ _)
      · rw [hn, Nat.mul_div_cancel _ hv0, htake]; exact hw'
    have hF := per_min w hv0 hlt
    rw [hT] at hF
    exact Bool.noConfusion hF

/-- **Existence**: every nonempty word is a power (`k ≥ 1`) of a primitive word. -/
theorem exists_primitive {w : List α} (hw : w ≠ []) : ∃ u k, 0 < k ∧ Primitive u ∧ IsPower w u k :=
  ⟨root w, wexpo w, wexpo_pos hw, root_primitive hw, root_factor w⟩

omit [DecidableEq α] in
theorem rep_ne_nil {u : List α} {k : Nat} (hk : 0 < k) (hu : u ≠ []) : rep k u ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [length_rep, List.length_nil] at this
  exact Nat.ne_of_gt (Nat.mul_pos hk (List.length_pos_iff.2 hu)) this

/-- The root and exponent of `rep k u` (`u` primitive, `k ≥ 1`) are `u` and `k`. -/
theorem root_rep {u : List α} {k : Nat} (hk : 0 < k) (hu : Primitive u) :
    root (rep k u) = u ∧ wexpo (rep k u) = k := by
  have hw := rep_ne_nil hk hu.1
  exact eq_of_rep_eq (wexpo_pos hw) (root_primitive hw) hu (root_factor (rep k u)).symm

theorem primitive_iff (u : List α) : Primitive u ↔ u ≠ [] ∧ root u = u := by
  constructor
  · intro hu
    have h := (root_rep Nat.one_pos hu).1
    rw [rep_one] at h
    exact ⟨hu.1, h⟩
  · intro ⟨h1, h2⟩
    have h := root_primitive h1
    rw [h2] at h; exact h

instance (u : List α) : Decidable (Primitive u) := decidable_of_iff _ (primitive_iff u).symm

end words

/-! ## Rotation -/

section rot
variable {α : Type}

/-- `b` is a rotation of `a`. -/
def IsRot (a b : List α) : Prop := ∃ j, b = a.rotateLeft j

theorem length_rotateLeft (w : List α) (j : Nat) : (w.rotateLeft j).length = w.length := by
  unfold List.rotateLeft
  dsimp only
  split
  · rfl
  · rename_i h
    have hr : j % w.length < w.length := Nat.mod_lt _ (by omega)
    simp only [List.length_append, List.length_drop, List.length_take]
    rw [Nat.min_eq_left (Nat.le_of_lt hr)]
    omega

theorem getElem?_rotateLeft (w : List α) (j : Nat) {i : Nat} (hi : i < w.length) :
    (w.rotateLeft j)[i]? = w[(i + j) % w.length]? := by
  unfold List.rotateLeft
  dsimp only
  split
  · rename_i h
    have hn : w.length = 1 := by omega
    have hi0 : i = 0 := by omega
    rw [hn, Nat.mod_one, hi0]
  · rename_i h
    have hr : j % w.length < w.length := Nat.mod_lt _ (by omega)
    rw [show (i + j) % w.length = (i + j % w.length) % w.length from (Nat.add_mod_mod i j _).symm]
    generalize j % w.length = r at hr ⊢
    by_cases hlt : i < w.length - r
    · have hl : i < (w.drop r).length := by rw [List.length_drop]; exact hlt
      have hm : i + r < w.length := by omega
      rw [List.getElem?_append_left hl, List.getElem?_drop, Nat.mod_eq_of_lt hm, Nat.add_comm]
    · have hl : (w.drop r).length ≤ i := by rw [List.length_drop]; omega
      have h1 : i - (w.length - r) < r := by omega
      have h2 : i + r ≥ w.length := by omega
      have h3 : i + r - w.length < w.length := by omega
      have h4 : i - (w.length - r) = i + r - w.length := by omega
      rw [List.getElem?_append_right hl, List.length_drop, List.getElem?_take,
        if_pos h1, Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt h3, h4]

theorem rotateLeft_add (w : List α) (a b : Nat) : (w.rotateLeft a).rotateLeft b = w.rotateLeft (b + a) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < w.length
  · have hn : 0 < w.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
    rw [getElem?_rotateLeft _ _ (by rw [length_rotateLeft]; exact hi), length_rotateLeft,
      getElem?_rotateLeft _ _ (Nat.mod_lt _ hn), getElem?_rotateLeft _ _ hi, Nat.mod_add_mod, Nat.add_assoc]
  · have hle : w.length ≤ i := Nat.le_of_not_lt hi
    rw [List.getElem?_eq_none (by rw [length_rotateLeft, length_rotateLeft]; exact hle),
      List.getElem?_eq_none (by rw [length_rotateLeft]; exact hle)]

theorem rotateLeft_mul (w : List α) (m : Nat) : w.rotateLeft (m * w.length) = w := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < w.length
  · rw [getElem?_rotateLeft _ _ hi, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  · have hle : w.length ≤ i := Nat.le_of_not_lt hi
    rw [List.getElem?_eq_none (by rw [length_rotateLeft]; exact hle), List.getElem?_eq_none hle]

/-- Rotating by `j * |w| - j` undoes a rotation by `j`. -/
theorem rotateLeft_inv (w : List α) (j : Nat) : (w.rotateLeft j).rotateLeft (j * w.length - j) = w := by
  by_cases hw : w = []
  · rw [hw]; rfl
  · have hn : 0 < w.length := List.length_pos_iff.2 hw
    rw [rotateLeft_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hn), rotateLeft_mul]

theorem isRot_symm {a b : List α} (h : IsRot a b) : IsRot b a := by
  obtain ⟨j, rfl⟩ := h
  exact ⟨j * a.length - j, (rotateLeft_inv a j).symm⟩

/-- Rotating a power rotates its base. -/
theorem rotateLeft_rep (u : List α) (k j : Nat) : (rep k u).rotateLeft j = rep k (u.rotateLeft j) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < k * u.length
  · have hn : 0 < k * u.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
    have hu : 0 < u.length := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at hn; exact Nat.lt_irrefl 0 hn)
    rw [getElem?_rotateLeft _ _ (by rw [length_rep]; exact hi), length_rep,
      getElem?_rep _ _ _ (Nat.mod_lt _ hn), Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ k),
      getElem?_rep _ _ _ (by rw [length_rotateLeft]; exact hi), length_rotateLeft,
      getElem?_rotateLeft _ _ (Nat.mod_lt _ hu), Nat.mod_add_mod]
  · have hle : k * u.length ≤ i := Nat.le_of_not_lt hi
    rw [List.getElem?_eq_none (by rw [length_rotateLeft, length_rep]; exact hle),
      List.getElem?_eq_none (by rw [length_rep, length_rotateLeft]; exact hle)]

/-- Rotations of a primitive word are primitive. -/
theorem primitive_rotateLeft {u : List α} (hu : Primitive u) (j : Nat) : Primitive (u.rotateLeft j) := by
  refine ⟨fun h => ?_, fun k v hk hv => ?_⟩
  · have := length_rotateLeft u j
    rw [h, List.length_nil] at this
    exact hu.1 (List.eq_nil_of_length_eq_zero this.symm)
  · have e := rotateLeft_inv u j
    rw [← hv, rotateLeft_rep] at e
    exact hu.2 k _ hk e

variable [DecidableEq α]

/-- **Rotation of roots**: the root of `w.rotateLeft j` is the root of `w` rotated by `j`, with the same
exponent. -/
theorem root_rotateLeft (w : List α) (j : Nat) :
    root (w.rotateLeft j) = (root w).rotateLeft j ∧ wexpo (w.rotateLeft j) = wexpo w := by
  by_cases hw : w = []
  · rw [hw, List.rotateLeft_nil, root_nil, List.rotateLeft_nil]; exact ⟨rfl, rfl⟩
  · have e : w.rotateLeft j = rep (wexpo w) ((root w).rotateLeft j) := by
      rw [← rotateLeft_rep, ← root_factor w]
    rw [e]
    exact root_rep (wexpo_pos hw) (primitive_rotateLeft (root_primitive hw) j)

/-- Words that are rotations of each other have roots that are rotations of each other, and equal exponents. -/
theorem root_isRot {w w' : List α} (h : IsRot w w') : IsRot (root w) (root w') ∧ wexpo w' = wexpo w := by
  obtain ⟨j, rfl⟩ := h
  exact ⟨⟨j, (root_rotateLeft w j).1⟩, (root_rotateLeft w j).2⟩

end rot

/-! ## Certificates -/

deriving instance DecidableEq for MultiCert.Phase

/-- Equality of certificate data: the six fields. -/
theorem mcert_ext {c d : MCert} (h1 : c.ctx = d.ctx) (h2 : c.base = d.base) (h3 : c.phases = d.phases)
    (h4 : c.trLen = d.trLen) (h5 : c.n0 = d.n0) (h6 : c.z0 = d.z0) : c = d := by
  cases c; cases d
  rw [MCert.mk.injEq]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- The primitive root of a certificate: the same data with the root of the phase list. -/
def prim (c : MCert) : MCert := { c with phases := root c.phases }

/-- The exponent: how many times the root's phases repeat in `c`'s phase list. -/
def expo (c : MCert) : Nat := wexpo c.phases

section cert
variable (c : MCert)

theorem prim_data : (prim c).ctx = c.ctx ∧ (prim c).base = c.base ∧ (prim c).trLen = c.trLen ∧
    (prim c).n0 = c.n0 ∧ (prim c).z0 = c.z0 := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem phases_prim : (prim c).phases = root c.phases := rfl

/-- **Factorization**: every certificate is the `expo c`-th power of its primitive root (all six fields). -/
theorem pow_prim : pow (prim c) (expo c) = c := by
  show { c with phases := rep (wexpo c.phases) (root c.phases) } = c
  rw [← root_factor c.phases]

theorem len_prim : c.len = expo c * (prim c).len := by
  have := OrbitAlg.len_pow (prim c) (expo c)
  rw [pow_prim] at this; exact this

theorem prim_primitive (hL : 0 < c.len) : Primitive (prim c).phases := root_primitive (List.length_pos_iff.1 hL)

theorem expo_pos (hL : 0 < c.len) : 0 < expo c := wexpo_pos (List.length_pos_iff.1 hL)

theorem prim_of_nil (h : c.phases = []) : prim c = c :=
  mcert_ext rfl rfl (by rw [phases_prim, h, root_nil]) rfl rfl rfl

theorem nil_or_pos : c.phases = [] ∨ 0 < expo c := by
  by_cases h : c.phases = []
  · exact Or.inl h
  · exact Or.inr (wexpo_pos h)

theorem ph_prim : (prim c).ph = c.ph := by
  rcases nil_or_pos c with h | hk
  · rw [prim_of_nil c h]
  · have := OrbitAlg.ph_pow (prim c) hk; rw [pow_prim] at this; exact this.symm

theorem phaseOk_prim : (prim c).phaseOk = c.phaseOk := by
  funext i; simp only [MCert.phaseOk, ph_prim]; rfl

/-- **Same check**: the root passes exactly when `c` does. -/
theorem check_prim (t : Term) : check (prim c) t = check c t := by
  rcases nil_or_pos c with h | hk
  · rw [prim_of_nil c h]
  · have := OrbitAlg.check_pow (prim c) hk t; rw [pow_prim] at this; exact this.symm

theorem nxt_prim : (prim c).nxt = c.nxt := by
  rcases nil_or_pos c with h | hk
  · rw [prim_of_nil c h]
  · have := OrbitAlg.nxt_pow (prim c) hk; rw [pow_prim] at this; exact this.symm

theorem phaseLen_prim : (prim c).phaseLen = c.phaseLen := by
  rcases nil_or_pos c with h | hk
  · rw [prim_of_nil c h]
  · have := OrbitAlg.phaseLen_pow (prim c) hk; rw [pow_prim] at this; exact this.symm

theorem phaseOut_prim : (prim c).phaseOut = c.phaseOut := by
  rcases nil_or_pos c with h | hk
  · rw [prim_of_nil c h]
  · have := OrbitAlg.phaseOut_pow (prim c) hk; rw [pow_prim] at this; exact this.symm

theorem cnt_prim : (prim c).cnt = c.cnt := by
  rcases nil_or_pos c with h | hk
  · rw [prim_of_nil c h]
  · have := OrbitAlg.cnt_pow (prim c) hk; rw [pow_prim] at this; exact this.symm

theorem lenK_prim : (prim c).lenK = c.lenK := by
  rcases nil_or_pos c with h | hk
  · rw [prim_of_nil c h]
  · have := OrbitAlg.lenK_pow (prim c) hk; rw [pow_prim] at this; exact this.symm

theorem nAt_prim : (prim c).nAt = c.nAt := by
  rcases nil_or_pos c with h | hk
  · rw [prim_of_nil c h]
  · have := OrbitAlg.nAt_pow (prim c) hk; rw [pow_prim] at this; exact this.symm

theorem steps_prim : (prim c).steps = c.steps := by
  rcases nil_or_pos c with h | hk
  · rw [prim_of_nil c h]
  · have := OrbitAlg.steps_pow (prim c) hk; rw [pow_prim] at this; exact this.symm

theorem zAt_prim : zAt (prim c) = zAt c := by
  funext r
  induction r with
  | zero => rfl
  | succ r ih =>
    show ((prim c).phaseOut r ((prim c).nAt r) (zAt (prim c) r) []).1 = (c.phaseOut r (c.nAt r) (zAt c r) []).1
    rw [phaseOut_prim, nAt_prim, ih]

/-- **Drift**: the drift of `c` is `expo c` times the drift of its root. -/
theorem drift_prim (h : ∀ i, c.phaseOk i = true) : c.drift = expo c * (prim c).drift := by
  rcases nil_or_pos c with h0 | hk
  · have hp : prim c = c := prim_of_nil c h0
    have hl : c.len = 0 := by show c.phases.length = 0; rw [h0]; rfl
    show c.cnt 0 c.len 0 = expo c * (prim c).cnt 0 (prim c).len 0
    rw [hp, hl]; show 0 = expo c * 0; rw [Nat.mul_zero]
  · have hp : ∀ i, (prim c).phaseOk i = true := by rw [phaseOk_prim]; exact h
    have := OrbitAlg.drift_pow (prim c) hk hp
    rw [pow_prim] at this; exact this

/-- **Cycle length**: one cycle of `c` is `expo c` cycles of its root. -/
theorem cycLen_prim (n : Nat) : c.lenK 0 c.len n = (prim c).lenK 0 (expo c * (prim c).len) n := by
  rw [lenK_prim, ← len_prim]

/-- `cycSum p n k`: the lengths of `k` consecutive cycles of `p` from parameter `n`, the `j`-th at `n + j * drift`. -/
def cycSum (p : MCert) (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => cycSum p n k + p.lenK 0 p.len (n + k * p.drift)

theorem lenK_cycSum {p : MCert} (hp : ∀ i, p.phaseOk i = true) (n : Nat) :
    ∀ k, p.lenK 0 (k * p.len) n = cycSum p n k
  | 0 => by rw [Nat.zero_mul]; rfl
  | k + 1 => by
    rw [OrbitAlg.lenK_cycles p hp k n, lenK_cycSum hp n k]; rfl

/-- **Cycle length as a sum**: one cycle of a passing `c` is `expo c` cycles of `prim c` at the parameters
`n, n + d, …` (`d = (prim c).drift`); NOT `expo c` times one cycle at `n` (see `not_times21`). -/
theorem cycLen_sum (h : ∀ i, c.phaseOk i = true) (n : Nat) :
    c.lenK 0 c.len n = cycSum (prim c) n (expo c) := by
  have hp : ∀ i, (prim c).phaseOk i = true := by rw [phaseOk_prim]; exact h
  rw [cycLen_prim, lenK_cycSum hp n]

end cert

/-! ### Uniqueness -/

/-- **Uniqueness of primitive factorization** (certificate data): equal powers (`k ≥ 1`) of certificates with
primitive phase lists have equal bases (all six fields) and equal exponents. -/
theorem pow_inj {p p' : MCert} {k k' : Nat} (hk : 0 < k) (hp : Primitive p.phases) (hp' : Primitive p'.phases)
    (h : pow p k = pow p' k') : p = p' ∧ k = k' := by
  have hph : rep k p.phases = rep k' p'.phases := congrArg MCert.phases h
  obtain ⟨e1, e2⟩ := eq_of_rep_eq hk hp hp' hph
  have h1 := congrArg MCert.ctx h
  have h2 := congrArg MCert.base h
  have h4 := congrArg MCert.trLen h
  have h5 := congrArg MCert.n0 h
  have h6 := congrArg MCert.z0 h
  exact ⟨mcert_ext h1 h2 e1 h4 h5 h6, e2⟩

/-- Any factorization `c = pow p k` with primitive phases and `k ≥ 1` is the primitive root one. -/
theorem prim_unique {c p : MCert} {k : Nat} (hk : 0 < k) (hp : Primitive p.phases) (h : pow p k = c) :
    p = prim c ∧ k = expo c := by
  have hL : 0 < c.len := by
    rw [← h, OrbitAlg.len_pow]; exact Nat.mul_pos hk (List.length_pos_iff.2 hp.1)
  exact pow_inj hk hp (prim_primitive c hL) (h.trans (pow_prim c).symm)

theorem prim_pow_eq {p : MCert} {k : Nat} (hk : 0 < k) (hp : Primitive p.phases) :
    prim (pow p k) = p ∧ expo (pow p k) = k := by
  obtain ⟨e1, e2⟩ := prim_unique hk hp rfl
  exact ⟨e1.symm, e2.symm⟩

/-! ### Conjugation rotates the root -/

section conj
variable (c : MCert) (j : Nat)

/-- The phase list of `conj c j` is the phase list of `c` rotated by `j`. -/
theorem conj_phases : (conj c j).phases = c.phases.rotateLeft j := by
  apply List.ext_getElem?
  intro i
  have hlen : (conj c j).phases.length = c.phases.length := OrbitAlg.len_conj j
  by_cases hi : i < c.phases.length
  · have hn : 0 < c.phases.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
    have hlt : (i + j) % c.phases.length < c.phases.length := Nat.mod_lt _ hn
    rw [getElem?_rotateLeft _ _ hi]
    show ((List.range c.len).map (fun i => c.ph (i + j)))[i]? = _
    rw [List.getElem?_map, List.getElem?_range (show i < c.len from hi), List.getElem?_eq_getElem hlt]
    show some (c.phases.getD ((i + j) % c.phases.length) default) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  · have hle : c.phases.length ≤ i := Nat.le_of_not_lt hi
    rw [List.getElem?_eq_none (by rw [hlen]; exact hle), List.getElem?_eq_none (by rw [length_rotateLeft]; exact hle)]

theorem isRot_conj : IsRot c.phases (conj c j).phases := ⟨j, conj_phases c j⟩

/-- **Conjugation rotates the root**: the root phases of `conj c j` are those of `prim c` rotated by `j`, with
the same exponent. -/
theorem prim_conj : (prim (conj c j)).phases = (prim c).phases.rotateLeft j ∧ expo (conj c j) = expo c := by
  show root (conj c j).phases = (root c.phases).rotateLeft j ∧ wexpo (conj c j).phases = wexpo c.phases
  rw [conj_phases]
  exact root_rotateLeft c.phases j

/-- Taking the root commutes with conjugation (all six fields). -/
theorem prim_conj_comm : prim (conj c j) = conj (prim c) j := by
  refine mcert_ext rfl rfl ?_ ?_ ?_ ?_
  · rw [conj_phases (prim c) j]; exact (prim_conj c j).1
  · show c.steps j = (prim c).steps j; rw [steps_prim]
  · show c.nAt j = (prim c).nAt j; rw [nAt_prim]
  · show zAt c j = zAt (prim c) j; rw [zAt_prim]

end conj

/-! ### Bundled factorization of a passing certificate -/

/-- **Primitive factorization of a passing certificate**: a primitive passing root with the same non-phase data,
an exponent `k ≥ 1`, and uniqueness among all such factorizations (equality of certificate data). -/
theorem passing_factor {c : MCert} {t : Term} (h : check c t = true) :
    ∃ p k, 0 < k ∧ Primitive p.phases ∧ check p t = true ∧
      p.ctx = c.ctx ∧ p.base = c.base ∧ p.trLen = c.trLen ∧ p.n0 = c.n0 ∧ p.z0 = c.z0 ∧
      pow p k = c ∧ ∀ p' k', 0 < k' → Primitive p'.phases → pow p' k' = c → p' = p ∧ k' = k := by
  have hL : 0 < c.len := by
    have h' := h
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.1.1
  refine ⟨prim c, expo c, expo_pos c hL, prim_primitive c hL, by rw [check_prim]; exact h,
    rfl, rfl, rfl, rfl, rfl, pow_prim c, fun p' k' hk' hp' hpow => prim_unique hk' hp' hpow⟩

/-! ## Instances -/

section inst
open MultiCert (c21 t21)

/-- The two phases of `c21` are not a repetition. -/
theorem primitive21 : Primitive c21.phases := by decide +kernel

/-- `prim (pow c21 2)` has the phases of `c21`, exponent 2 (computed by the kernel). -/
theorem prim_pow21 : (prim (OrbitAlg.pow c21 2)).phases = c21.phases ∧ expo (OrbitAlg.pow c21 2) = 2 := by
  decide +kernel

/-- The same, from the generic theorem (all six fields). -/
theorem prim_pow21' : prim (OrbitAlg.pow c21 2) = c21 ∧ expo (OrbitAlg.pow c21 2) = 2 :=
  prim_pow_eq (by decide) primitive21

/-- The root phases of `conj c21 1` are `c21`'s phases rotated by one. -/
theorem prim_conj21 : (prim (conj c21 1)).phases = c21.phases.rotateLeft 1 := by
  rw [(prim_conj c21 1).1, phases_prim, ((primitive_iff _).1 primitive21).2]

/-- The counterexample to the literal "k times" reading: one cycle of `pow c21 2` takes `90 + 32 n` steps. -/
theorem cycLen_pow21 (n : Nat) : (OrbitAlg.pow c21 2).lenK 0 (OrbitAlg.pow c21 2).len n = 90 + 32 * n := by
  have h21 : ∀ i, c21.phaseOk i = true := MultiCert.MCert.phaseOk_all c21 OrbitAlg.check_c21
  have h2 : 0 < 2 := by decide
  have hp : ∀ i, (OrbitAlg.pow c21 2).phaseOk i = true := by rw [OrbitAlg.phaseOk_pow c21 h2]; exact h21
  rw [cycLen_sum _ hp, (prim_pow_eq h2 primitive21).1, (prim_pow_eq h2 primitive21).2]
  show cycSum c21 n 0 + c21.lenK 0 c21.len (n + 0 * c21.drift) + c21.lenK 0 c21.len (n + 1 * c21.drift) = _
  rw [MultiCert.drift_21_32_36.1, (MultiCert.cycleLen_21_32_36 _).1, (MultiCert.cycleLen_21_32_36 _).1]
  show 0 + (37 + 16 * (n + 0 * 1)) + (37 + 16 * (n + 1 * 1)) = 90 + 32 * n
  omega

/-- ... and that is not twice one cycle of `c21` at `n` (`74 + 32 n`). -/
theorem not_times21 : ¬ ∀ n, (OrbitAlg.pow c21 2).lenK 0 (OrbitAlg.pow c21 2).len n = 2 * c21.lenK 0 c21.len n := by
  intro h
  have := h 0
  rw [cycLen_pow21, (MultiCert.cycleLen_21_32_36 0).1] at this
  exact absurd this (by decide)

end inst

end OrbitPrim
