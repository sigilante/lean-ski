import Ski.OrbitPrim
import Ski.OrbitArith
open Term

/-!
# OrbitHeis: sequencing of certified cycles is multiplication in a Heisenberg monoid

`OrbitAlg` reads a `MultiCert` certificate as a closed word of generators (a phase with the entry its frame exits
into) and gives `seq`, `pow`, `conj`.  This module gives the arithmetic of those words a home: the monoid `Heis`
of triples of naturals with `(x, y, z) * (x', y', z') = (x + x', y + y', z + z' + x * y')` (the nonnegative part
of the integer Heisenberg group), and the map `Φ` below.

DEFINITIONS.
* `Heis`, `*`, `1`, `^` (`h ^ (k + 1) = h * h ^ k`); `Heis.len h n = h.z + h.y * n`.
* `gPhi p e = (p.yb - e.cY, e.blockLen, p.frameLen + e.blockLen * p.ga)` for a phase `p` exiting into the entry
  `e`: `x` is the change of the parameter, and `len (gPhi p e) n` is `MCert.phaseLen` at parameter `n`.  The `y`
  and the factor of `ga` are the block length of the EXIT (the next phase), the rest are fields of `p`; the
  subtraction is the truncated one of `Nat` and is exact for passing generators (`cY (next) ≤ yb`).
* `phi g`, `wPhi w` (the product along a word), `Phi c = wPhi (gensOf c)`; `segPhi c i k` (the product of the
  `k` generators from phase `i`, by index).

PROVED (generic; about CERTIFICATE DATA, i.e. shapes, for every certificate; no term is mentioned unless stated).
* `Heis`: `mul_assoc`, `one_mul`, `mul_one`, `pow_add`, the power formula `pow_formula`
  (`h ^ k = (k x, k y, k z + tri k * (x y))`, `tri k = k (k - 1) / 2`), `len_mul`
  (`len (a * b) n = len a n + len b (n + a.x)`: the product is the one forced by running `a` then `b`),
  `eq_of_len` (`x` and the function `len` determine the element), `mul_comm_iff`
  (`a * b = b * a ↔ a.x * b.y = b.x * a.y`), `pow_add_z` (the `z` of `h ^ (a + b)` exceeds the sum of those of
  `h ^ a`, `h ^ b` by `a b (x y)`), `pow_len`.
* `Φ` on words: `wPhi_append` (concatenation goes to the product), `wPhi_rep`.
* Words of the operators: `gensOf_seq` (`gensOf (seq c d) = gensOf c ++ gensOf d` when `c` is nonempty and `d`
  enters where `c` does), `gensOf_pow` (`gensOf (pow c k) = rep k (gensOf c)`, every `c`, `k`); hence `Phi_seq`
  (`Phi (seq c d) = Phi c * Phi d`) and `Phi_pow` (`Phi (pow c k) = Phi c ^ k`).  None of these needs the
  certificate to pass.
* Meaning, for a certificate all of whose phases pass (`∀ i, c.phaseOk i = true`; only `cY (i + 1) ≤ yb i` is
  used): `drift_phi` (`c.drift = (Phi c).x`), `cnt_phi`, `cycLen_phi`
  (`c.lenK 0 c.len n = (Phi c).z + (Phi c).y * n`), and by index `cnt_seg`, `lenK_seg`;
  `cycSum_phi`, `cycSum_closed` (`OrbitPrim.cycSum p n k = k * len (Phi p) n + tri k * (x y)`: `cycLen_sum` is
  the power formula), `ret_closed` (the time of the `q`-th return to phase 0).
* `run_invariants`: two passing certificates with the same return times `steps (q * len)` for all `q` have the
  same `trLen`, the same `len (Phi c) n0` and the same product `x * y` (nothing more is claimed to be invariant).

DETERMINISM (what is proved, and at which level).
* Runs: `hd_det` (the head run is a function of the step count), `run_det`: two passing certificates of the
  same term have the SAME round state at every common step count.  Any difference between two certificates of
  one term is therefore a difference of presentation: which step counts are cut points, and how the state at a
  cut is written as a round state.
* Shapes: `frame_det`: two passing generators over one counter with the same `top`, `cY` and `frameLen` have
  the same open frame end (the open run is a function).  The edges out of an entry are NOT unique:
  `gauge21` (same cut, another `fz`), `split21` (a frame cut in two through a phase with `blockLen = 0`; a
  three-phase passing certificate of `t21` with the same counter, transient, `Phi` and return times as `c21`).
  `phi_cut`: the cut of a frame at `a ≤ frameLen` has the same `Φ` (arithmetic only; that the cut PASSES is
  proved only in the instance `split21`).
* Deterministic sets of generators: `Det S` (at most one generator of `S` per entry).  `walk_prefix`,
  `det_common` (two closed walks over `S` at one entry are powers of a common word), `det_prim` (two nonempty
  certificates with generators in `S` and the same first entry have the same primitive root phases),
  `det_prim_eq` (with the same counter and transient: `prim c = prim c'`).  Instance `det21`, `cyclic21`: every
  nonempty certificate whose generators are generators of `c21` and which enters where `c21` does has the
  phases of `c21` as its root.

INSTANCES.  `phi_c21 = (1, 16, 37)`, `phi_pow21 = (2, 32, 90)` (`cycLen_pow21_heis`: `90 + 32 n`, from
`Phi_pow`), `phi_gens21` (`(1, 8, 15)` and `(0, 8, 14)`), `noncomm21` (their two products differ:
`(1, 16, 37)` against `(1, 16, 29)`), `phi_conj21`.

NOT CLAIMED.  `Φ` is a function of certificate data, not of a term or a run: other certificates of the same
run can have other `Φ` (only the quantities of `run_invariants` are shown invariant, and only for equal return
times).  `Φ` is not injective and no faithfulness on closed walks is stated.  No statement that a term has a
canonical certificate, that a deterministic `S` can be chosen uniformly, or that every cut of a frame passes
(`split21` is one instance).  No Chen–Fox–Lyndon factorization is proved here.  `Phi (conj c j)` is computed
only in the instance `phi_conj21`.  Nothing about census classes, universality or decidability.
-/

namespace OrbitHeis
open ParityStack (Hd runH)
open StallLaw (Tm cl trun)
open RoundCert (subst)
open MultiCert (Phase MCert check)
open OrbitAlg (rep Entry entry Ctr ctrOf gOk Gen gens gensOf entryOr linked seq pow conj)
open OrbitPrim (root wexpo Primitive cycSum prim expo)
open OrbitArith (tri)

/-! ## The monoid -/

/-- Triples of naturals; the product is that of the Heisenberg group. -/
structure Heis where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq

namespace Heis

def mul (a b : Heis) : Heis := ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩

instance : Mul Heis := ⟨mul⟩
instance : One Heis := ⟨⟨0, 0, 0⟩⟩

def npow (h : Heis) : Nat → Heis
  | 0 => 1
  | k + 1 => h * npow h k

instance : Pow Heis Nat := ⟨npow⟩

theorem ext' {a b : Heis} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  obtain ⟨ax, ay, az⟩ := a
  obtain ⟨bx, b_y, bz⟩ := b
  rw [Heis.mk.injEq]
  exact ⟨hx, hy, hz⟩

theorem mul_x (a b : Heis) : (a * b).x = a.x + b.x := rfl
theorem mul_y (a b : Heis) : (a * b).y = a.y + b.y := rfl
theorem mul_z (a b : Heis) : (a * b).z = a.z + b.z + a.x * b.y := rfl

theorem mul_assoc (a b c : Heis) : a * b * c = a * (b * c) :=
  ext' (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _) (by
    show a.z + b.z + a.x * b.y + c.z + (a.x + b.x) * c.y = a.z + (b.z + c.z + b.x * c.y) + a.x * (b.y + c.y)
    rw [Nat.add_mul, Nat.mul_add]; omega)

theorem one_mul (a : Heis) : 1 * a = a :=
  ext' (Nat.zero_add _) (Nat.zero_add _) (by
    show 0 + a.z + 0 * a.y = a.z
    rw [Nat.zero_mul, Nat.zero_add, Nat.add_zero])

theorem mul_one (a : Heis) : a * 1 = a := ext' rfl rfl rfl

theorem pow_zero (h : Heis) : h ^ 0 = 1 := rfl
theorem pow_succ (h : Heis) (k : Nat) : h ^ (k + 1) = h * h ^ k := rfl
theorem pow_one (h : Heis) : h ^ 1 = h := mul_one h

theorem pow_add (h : Heis) : ∀ a b : Nat, h ^ (a + b) = h ^ a * h ^ b
  | 0, b => by rw [Nat.zero_add, pow_zero, one_mul]
  | a + 1, b => by
    rw [Nat.add_right_comm a 1 b, pow_succ, pow_add h a b, pow_succ, mul_assoc]

/-- **Power formula.** -/
theorem pow_formula (h : Heis) : ∀ k, h ^ k = ⟨k * h.x, k * h.y, k * h.z + tri k * (h.x * h.y)⟩
  | 0 => ext' (Nat.zero_mul _).symm (Nat.zero_mul _).symm (by
      show 0 = 0 * h.z + 0 * (h.x * h.y)
      rw [Nat.zero_mul, Nat.zero_mul])
  | k + 1 => by
    rw [pow_succ, pow_formula h k]
    refine ext' ?_ ?_ ?_
    · show h.x + k * h.x = (k + 1) * h.x
      rw [Nat.succ_mul, Nat.add_comm]
    · show h.y + k * h.y = (k + 1) * h.y
      rw [Nat.succ_mul, Nat.add_comm]
    · show h.z + (k * h.z + tri k * (h.x * h.y)) + h.x * (k * h.y) = (k + 1) * h.z + (tri k + k) * (h.x * h.y)
      rw [Nat.succ_mul, Nat.add_mul, Nat.mul_left_comm h.x k h.y]; omega

theorem pow_x (h : Heis) (k : Nat) : (h ^ k).x = k * h.x := by rw [pow_formula]
theorem pow_y (h : Heis) (k : Nat) : (h ^ k).y = k * h.y := by rw [pow_formula]
theorem pow_z (h : Heis) (k : Nat) : (h ^ k).z = k * h.z + tri k * (h.x * h.y) := by rw [pow_formula]

/-- The square: twice `z`, plus the area term `x * y`. -/
theorem pow_two_z (h : Heis) : (h ^ 2).z = 2 * h.z + h.x * h.y := by
  rw [pow_z]
  show 2 * h.z + 1 * (h.x * h.y) = _
  rw [Nat.one_mul]

/-- **Polarization inside the monoid**: the `z` of `h ^ (a + b)` against those of `h ^ a` and `h ^ b`. -/
theorem pow_add_z (h : Heis) (a b : Nat) : (h ^ (a + b)).z = (h ^ a).z + (h ^ b).z + a * b * (h.x * h.y) := by
  rw [pow_add, mul_z, pow_x, pow_y, Nat.mul_mul_mul_comm]

/-- The affine function of an element: the head steps from parameter `n`. -/
def len (h : Heis) (n : Nat) : Nat := h.z + h.y * n

theorem len_one (n : Nat) : (1 : Heis).len n = 0 := by
  show 0 + 0 * n = 0
  rw [Nat.zero_mul]

/-- **The product is sequential composition**: `a` from `n`, then `b` from `n + a.x`. -/
theorem len_mul (a b : Heis) (n : Nat) : (a * b).len n = a.len n + b.len (n + a.x) := by
  show a.z + b.z + a.x * b.y + (a.y + b.y) * n = a.z + a.y * n + (b.z + b.y * (n + a.x))
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm a.x b.y]; omega

/-- An element is determined by `x` and its affine function. -/
theorem eq_of_len {a b : Heis} (hx : a.x = b.x) (h : ∀ n, a.len n = b.len n) : a = b := by
  have h0 : a.z = b.z := by
    have := h 0
    simp only [len, Nat.mul_zero, Nat.add_zero] at this; exact this
  have h1 := h 1
  simp only [len, Nat.mul_one] at h1
  exact ext' hx (by omega) h0

/-- **Commutation**: two elements commute iff their area terms agree. -/
theorem mul_comm_iff (a b : Heis) : a * b = b * a ↔ a.x * b.y = b.x * a.y := by
  constructor
  · intro h
    have hz := congrArg Heis.z h
    rw [mul_z, mul_z] at hz; omega
  · intro h
    exact ext' (Nat.add_comm _ _) (Nat.add_comm _ _) (by rw [mul_z, mul_z]; omega)

theorem pow_len (h : Heis) (k n : Nat) : (h ^ k).len n = k * h.len n + tri k * (h.x * h.y) := by
  show (h ^ k).z + (h ^ k).y * n = k * (h.z + h.y * n) + tri k * (h.x * h.y)
  rw [pow_z, pow_y, Nat.mul_add, Nat.mul_assoc]; omega

end Heis

/-! ## `Φ` on generators and words -/

/-- `Φ` of the phase `p` exiting into the entry `e`. -/
def gPhi (p : Phase) (e : Entry) : Heis := ⟨p.yb - e.cY, e.blockLen, p.frameLen + e.blockLen * p.ga⟩

/-- `Φ` of a generator. -/
def phi (g : Gen) : Heis := gPhi g.ph g.exit

/-- `Φ` of a word: the product along it. -/
def wPhi : List Gen → Heis
  | [] => 1
  | g :: w => phi g * wPhi w

/-- **`Φ` is a homomorphism** from words under concatenation. -/
theorem wPhi_append : ∀ u v : List Gen, wPhi (u ++ v) = wPhi u * wPhi v
  | [], v => (Heis.one_mul _).symm
  | g :: u, v => by
    show phi g * wPhi (u ++ v) = phi g * wPhi u * wPhi v
    rw [wPhi_append u v, Heis.mul_assoc]

theorem wPhi_rep (w : List Gen) : ∀ k, wPhi (rep k w) = wPhi w ^ k
  | 0 => rfl
  | k + 1 => by
    show wPhi (w ++ rep k w) = _
    rw [wPhi_append, wPhi_rep w k]; rfl

/-- `Φ` of a certificate: the product along its generator word. -/
def Phi (c : MCert) : Heis := wPhi (gensOf c)

/-- The product of the `k` generators from phase `i`, by index. -/
def segPhi (c : MCert) : Nat → Nat → Heis
  | _, 0 => 1
  | i, k + 1 => gPhi (c.ph i) (entry (c.ph (i + 1))) * segPhi c (i + 1) k

section meaning
variable (c : MCert)

theorem nxt_phi (h : ∀ i, c.phaseOk i = true) (i n : Nat) :
    c.nxt i n = n + (gPhi (c.ph i) (entry (c.ph (i + 1)))).x := by
  have hc : (c.ph (i + 1)).cY ≤ (c.ph i).yb := by
    have := h i
    simp only [MCert.phaseOk, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.2
  show n + (c.ph i).yb - (c.ph (i + 1)).cY = n + ((c.ph i).yb - (c.ph (i + 1)).cY)
  omega

theorem phaseLen_phi (i n : Nat) : c.phaseLen i n = (gPhi (c.ph i) (entry (c.ph (i + 1)))).len n := by
  show (c.ph i).frameLen + (c.ph (i + 1)).blockLen * (n + (c.ph i).ga) =
    (c.ph i).frameLen + (c.ph (i + 1)).blockLen * (c.ph i).ga + (c.ph (i + 1)).blockLen * n
  rw [Nat.mul_add]; omega

/-- The parameter after `k` phases from phase `i`. -/
theorem cnt_seg (h : ∀ i, c.phaseOk i = true) : ∀ k i n, c.cnt i k n = n + (segPhi c i k).x
  | 0, _, _ => rfl
  | k + 1, i, n => by
    show c.cnt (i + 1) k (c.nxt i n) = n + ((gPhi (c.ph i) (entry (c.ph (i + 1)))).x + (segPhi c (i + 1) k).x)
    rw [cnt_seg h k (i + 1), nxt_phi c h, Nat.add_assoc]

/-- The head steps of `k` phases from phase `i`. -/
theorem lenK_seg (h : ∀ i, c.phaseOk i = true) : ∀ k i n, c.lenK i k n = (segPhi c i k).len n
  | 0, _, n => (Heis.len_one n).symm
  | k + 1, i, n => by
    show c.phaseLen i n + c.lenK (i + 1) k (c.nxt i n) =
      (gPhi (c.ph i) (entry (c.ph (i + 1))) * segPhi c (i + 1) k).len n
    rw [Heis.len_mul, lenK_seg h k (i + 1), nxt_phi c h, phaseLen_phi]

theorem drop_getD {α : Type} (d : α) : ∀ (l : List α) (j : Nat), j < l.length →
    l.drop j = l.getD j d :: l.drop (j + 1)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, j + 1, h => by
    rw [List.drop_succ_cons, List.getD_cons_succ, List.drop_succ_cons]
    exact drop_getD d l j (Nat.lt_of_succ_lt_succ h)

theorem wPhi_drop : ∀ m j, j + m = c.len →
    wPhi (gens (c.phases.drop j) (entry (c.ph 0))) = segPhi c j m
  | 0, j, e => by
    have : c.phases.drop j = [] := List.drop_eq_nil_of_le (by show c.len ≤ j; omega)
    rw [this]; rfl
  | m + 1, j, e => by
    have hj : j < c.len := by omega
    have hd : c.phases.drop j = c.ph j :: c.phases.drop (j + 1) := by
      rw [OrbitAlg.ph_lt c hj]; exact drop_getD _ _ _ hj
    rw [hd]
    show gPhi (c.ph j) (entryOr (c.phases.drop (j + 1)) (entry (c.ph 0))) *
      wPhi (gens (c.phases.drop (j + 1)) (entry (c.ph 0))) = gPhi (c.ph j) (entry (c.ph (j + 1))) * segPhi c (j + 1) m
    rw [wPhi_drop m (j + 1) (by omega)]
    by_cases h1 : j + 1 < c.len
    · rw [OrbitAlg.entryOr_drop_lt _ _ _ h1, OrbitAlg.ph_lt c h1]
    · have e1 : j + 1 = c.len := by omega
      rw [OrbitAlg.entryOr_drop_ge _ _ _ (by show c.len ≤ j + 1; omega), e1, OrbitAlg.ph_len]

/-- The word product is the indexed product over one cycle. -/
theorem Phi_seg : Phi c = segPhi c 0 c.len := wPhi_drop c c.len 0 (Nat.zero_add _)

/-- **Drift** is the `x` of `Φ`. -/
theorem drift_phi (h : ∀ i, c.phaseOk i = true) : c.drift = (Phi c).x := by
  rw [Phi_seg]
  show c.cnt 0 c.len 0 = _
  rw [cnt_seg c h, Nat.zero_add]

theorem cnt_phi (h : ∀ i, c.phaseOk i = true) (n : Nat) : c.cnt 0 c.len n = n + (Phi c).x := by
  rw [Phi_seg]; exact cnt_seg c h _ _ _

/-- **Cycle length** is the affine function of `Φ`. -/
theorem cycLen_phi (h : ∀ i, c.phaseOk i = true) (n : Nat) : c.lenK 0 c.len n = (Phi c).z + (Phi c).y * n := by
  rw [Phi_seg]; exact lenK_seg c h _ _ _

end meaning

/-! ## The operators on words -/

theorem gens_append (e : Entry) : ∀ ps qs : List Phase, gens (ps ++ qs) e = gens ps (entryOr qs e) ++ gens qs e
  | [], _ => rfl
  | p :: ps, qs => by
    show (⟨p, entryOr (ps ++ qs) e⟩ : Gen) :: gens (ps ++ qs) e =
      ⟨p, entryOr ps (entryOr qs e)⟩ :: (gens ps (entryOr qs e) ++ gens qs e)
    rw [gens_append e ps qs, OrbitAlg.entryOr_append]

/-- The first entry of a certificate's phase list, read cyclically. -/
theorem entryOr_self (c : MCert) : entryOr c.phases (entry (c.ph 0)) = entry (c.ph 0) := by
  by_cases h : 0 < c.len
  · have h3 := OrbitAlg.entryOr_drop_lt (entry (c.ph 0)) c.phases 0 h
    rw [List.drop_zero] at h3
    rw [h3, OrbitAlg.ph_lt c h]
  · have hn : c.phases = [] := List.eq_nil_of_length_eq_zero (by show c.len = 0; omega)
    rw [hn]; rfl

/-- **The word of `seq`** is the concatenation. -/
theorem gensOf_seq {c d : MCert} (hc : 0 < c.len) (he : entry (d.ph 0) = entry (c.ph 0)) :
    gensOf (seq c d) = gensOf c ++ gensOf d := by
  show gens (c.phases ++ d.phases) (entry ((seq c d).ph 0)) =
    gens c.phases (entry (c.ph 0)) ++ gens d.phases (entry (d.ph 0))
  have h := entryOr_self d
  rw [he] at h
  rw [OrbitAlg.ph_seq_lt c d hc, gens_append, h, he]

/-- **`Φ (seq c d) = Φ c * Φ d`** (the hypotheses on phases of `check_seq`; no test is needed). -/
theorem Phi_seq {c d : MCert} (hc : 0 < c.len) (he : entry (d.ph 0) = entry (c.ph 0)) :
    Phi (seq c d) = Phi c * Phi d := by
  show wPhi (gensOf (seq c d)) = _
  rw [gensOf_seq hc he, wPhi_append]; rfl

theorem entryOr_rep (e : Entry) (ps : List Phase) (h : entryOr ps e = e) : ∀ k, entryOr (rep k ps) e = e
  | 0 => rfl
  | k + 1 => by
    show entryOr (ps ++ rep k ps) e = e
    rw [OrbitAlg.entryOr_append, entryOr_rep e ps h k, h]

theorem gens_rep (e : Entry) (ps : List Phase) (h : entryOr ps e = e) : ∀ k, gens (rep k ps) e = rep k (gens ps e)
  | 0 => rfl
  | k + 1 => by
    show gens (ps ++ rep k ps) e = gens ps e ++ rep k (gens ps e)
    rw [gens_append, gens_rep e ps h k, entryOr_rep e ps h k]

/-- **The word of `pow`** is the repeated word. -/
theorem gensOf_pow (c : MCert) : ∀ k, gensOf (pow c k) = rep k (gensOf c)
  | 0 => rfl
  | k + 1 => by
    show gens (rep (k + 1) c.phases) (entry ((pow c (k + 1)).ph 0)) = _
    rw [OrbitAlg.ph_pow c (Nat.succ_pos k)]
    exact gens_rep _ _ (entryOr_self c) _

/-- **`Φ (pow c k) = (Φ c) ^ k`.** -/
theorem Phi_pow (c : MCert) (k : Nat) : Phi (pow c k) = Phi c ^ k := by
  show wPhi (gensOf (pow c k)) = _
  rw [gensOf_pow, wPhi_rep]; rfl

/-! ## Consecutive cycles and return times -/

/-- `k` consecutive cycles are the `k`-th power (this is `OrbitPrim.cycLen_sum` read in `Heis`). -/
theorem cycSum_phi {p : MCert} (hp : ∀ i, p.phaseOk i = true) (n : Nat) : ∀ k, cycSum p n k = (Phi p ^ k).len n
  | 0 => (Heis.len_one n).symm
  | k + 1 => by
    have hk : 0 < k + 1 := Nat.succ_pos k
    have hpow : ∀ i, (pow p (k + 1)).phaseOk i = true := by rw [OrbitAlg.phaseOk_pow p hk]; exact hp
    rw [← OrbitPrim.lenK_cycSum hp n (k + 1), ← OrbitAlg.cycLen_pow p hk n, cycLen_phi _ hpow, Phi_pow]; rfl

theorem cycSum_closed {p : MCert} (hp : ∀ i, p.phaseOk i = true) (n k : Nat) :
    cycSum p n k = k * (Phi p).len n + tri k * ((Phi p).x * (Phi p).y) := by
  rw [cycSum_phi hp, Heis.pow_len]

/-- The time of the `q`-th return to phase 0. -/
theorem ret_closed {c : MCert} (h : ∀ i, c.phaseOk i = true) (q : Nat) :
    c.steps (q * c.len) = c.trLen + q * (Phi c).len c.n0 + tri q * ((Phi c).x * (Phi c).y) := by
  rw [OrbitAlg.steps_eq, OrbitPrim.lenK_cycSum h, cycSum_closed h, Nat.add_assoc]

/-- **What equal return times fix**: the transient, the first cycle length, and the product `x * y`. -/
theorem run_invariants {c c' : MCert} (h : ∀ i, c.phaseOk i = true) (h' : ∀ i, c'.phaseOk i = true)
    (e : ∀ q, c.steps (q * c.len) = c'.steps (q * c'.len)) :
    c.trLen = c'.trLen ∧ (Phi c).len c.n0 = (Phi c').len c'.n0 ∧
      (Phi c).x * (Phi c).y = (Phi c').x * (Phi c').y := by
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  rw [ret_closed h, ret_closed h'] at e0 e1 e2
  have t1 : tri 1 = 0 := rfl
  have t2 : tri 2 = 1 := rfl
  have t0 : tri 0 = 0 := rfl
  rw [t0] at e0
  rw [t1] at e1
  rw [t2] at e2
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at e0 e1 e2
  refine ⟨e0, ?_, ?_⟩ <;> omega

/-! ## Determinism -/

/-- The head run is a function of the step count. -/
theorem hd_det {n : Nat} {a b b' : Term} (h : Hd n a b) (h' : Hd n a b') : b = b' := by
  have e := OrbitAlg.runH_of_Hd h
  rw [OrbitAlg.runH_of_Hd h'] at e
  exact (Option.some.inj e).symm

/-- **Runs**: two passing certificates of one term have the same round state at every common step count. -/
theorem run_det {c c' : MCert} {t : Term} (h : check c t = true) (h' : check c' t = true) {r r' : Nat}
    (e : c.steps r = c'.steps r') :
    c.R r (c.nAt r) (c.stateAt t r).1 (c.stateAt t r).2 =
      c'.R r' (c'.nAt r') (c'.stateAt t r').1 (c'.stateAt t r').2 := by
  have h1 := MultiCert.run h r
  have h2 := MultiCert.run h' r'
  rw [← e] at h2
  exact hd_det h1 h2

/-- **Shapes**: over one counter, the open frame end is a function of `top`, `cY` and `frameLen`. -/
theorem frame_det {K : Ctr} {p p' : Phase} {e e' : Entry} (h : gOk K p e = true) (h' : gOk K p' e' = true)
    (ht : p.top = p'.top) (hc : p.cY = p'.cY) (hl : p.frameLen = p'.frameLen) :
    K.bare.frameEnd p e.stub = K.bare.frameEnd p' e'.stub := by
  simp only [gOk, Bool.and_eq_true, decide_eq_true_eq] at h h'
  have e1 : K.bare.frameStart p = K.bare.frameStart p' := by simp only [MCert.frameStart, ht, hc]
  have h1 := h.1.1.2
  rw [e1, hl, h'.1.1.2] at h1
  exact (Option.some.inj h1).symm

/-- A walk in the quiver of generators: from the entry `v`, along `w`, to the entry `e`. -/
def Walk : Entry → List Gen → Entry → Prop
  | v, [], e => v = e
  | v, g :: w, e => entry g.ph = v ∧ Walk g.exit w e

theorem walk_of_linked : ∀ (w : List Gen) (e : Entry), linked w e = true →
    Walk (entryOr (w.map Gen.ph) e) w e
  | [], _, _ => rfl
  | g :: w, e, h => by
    rw [linked, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨rfl, ?_⟩
    rw [h.1]; exact walk_of_linked w e h.2

/-- The generator word of a certificate is a closed walk at its first entry. -/
theorem walk_gensOf (c : MCert) : Walk (entry (c.ph 0)) (gensOf c) (entry (c.ph 0)) := by
  have h := walk_of_linked _ _ (OrbitAlg.linked_gens (entry (c.ph 0)) c.phases)
  rw [OrbitAlg.map_gens, entryOr_self] at h
  exact h

/-- A set of generators is DETERMINISTIC: at most one of them leaves each entry. -/
def Det (S : Gen → Prop) : Prop := ∀ g g', S g → S g' → entry g.ph = entry g'.ph → g = g'

/-- Two walks over a deterministic set from one entry: the shorter is a prefix of the longer. -/
theorem walk_prefix {S : Gen → Prop} (hS : Det S) : ∀ (w w' : List Gen) (v e e' : Entry),
    (∀ g, g ∈ w → S g) → (∀ g, g ∈ w' → S g) → Walk v w e → Walk v w' e' → w.length ≤ w'.length →
    ∃ u, w' = w ++ u ∧ Walk e u e'
  | [], w', _, _, _, _, _, h, h', _ => ⟨w', rfl, by cases h; exact h'⟩
  | _ :: _, [], _, _, _, _, _, _, _, hl => absurd hl (Nat.not_succ_le_zero _)
  | g :: w, g' :: w', _, e, e', hs, hs', h, h', hl => by
    have hg : g = g' := hS g g' (hs g (List.mem_cons.2 (Or.inl rfl))) (hs' g' (List.mem_cons.2 (Or.inl rfl)))
      (h.1.trans h'.1.symm)
    subst hg
    obtain ⟨u, hu, hw⟩ := walk_prefix hS w w' g.exit e e' (fun x hx => hs x (List.mem_cons.2 (Or.inr hx)))
      (fun x hx => hs' x (List.mem_cons.2 (Or.inr hx))) h.2 h'.2 (Nat.le_of_succ_le_succ hl)
    exact ⟨u, by rw [hu]; rfl, hw⟩

/-- **Closed walks over a deterministic set are powers of one word.** -/
theorem det_common {S : Gen → Prop} (hS : Det S) (v : Entry) : ∀ (n : Nat) (w w' : List Gen),
    w.length + w'.length ≤ n → (∀ g, g ∈ w → S g) → (∀ g, g ∈ w' → S g) → Walk v w v → Walk v w' v →
    ∃ u a b, w = rep a u ∧ w' = rep b u := by
  intro n
  induction n with
  | zero =>
    intro w w' hn _ _ _ _
    have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨w', 0, 1, hw, (OrbitPrim.rep_one w').symm⟩
  | succ n ih =>
    intro w w' hn hs hs' hw hw'
    cases w with
    | nil => exact ⟨w', 0, 1, rfl, (OrbitPrim.rep_one w').symm⟩
    | cons g w =>
      cases w' with
      | nil => exact ⟨g :: w, 1, 0, (OrbitPrim.rep_one _).symm, rfl⟩
      | cons g' w' =>
        rcases Nat.le_total (g :: w).length (g' :: w').length with hle | hle
        · obtain ⟨u', hu', hwu⟩ := walk_prefix hS _ _ v v v hs hs' hw hw' hle
          have hlen : (g' :: w').length = (g :: w).length + u'.length := by rw [hu', List.length_append]
          have hsu : ∀ x, x ∈ u' → S x := fun x hx => hs' x (by rw [hu']; exact List.mem_append.2 (Or.inr hx))
          obtain ⟨u, a, b, e1, e2⟩ := ih (g :: w) u' (by simp only [List.length_cons] at hlen hn ⊢; omega) hs hsu hw hwu
          refine ⟨u, a, a + b, e1, ?_⟩
          rw [hu', OrbitPrim.rep_add, ← e1, ← e2]
        · obtain ⟨u', hu', hwu⟩ := walk_prefix hS _ _ v v v hs' hs hw' hw hle
          have hlen : (g :: w).length = (g' :: w').length + u'.length := by rw [hu', List.length_append]
          have hsu : ∀ x, x ∈ u' → S x := fun x hx => hs x (by rw [hu']; exact List.mem_append.2 (Or.inr hx))
          obtain ⟨u, a, b, e1, e2⟩ := ih u' (g' :: w') (by simp only [List.length_cons] at hlen hn ⊢; omega) hsu hs' hwu hw'
          refine ⟨u, b + a, b, ?_, e2⟩
          rw [hu', OrbitPrim.rep_add, ← e1, ← e2]

theorem map_rep {α β : Type} (f : α → β) (u : List α) : ∀ k, (rep k u).map f = rep k (u.map f)
  | 0 => rfl
  | k + 1 => by
    show (u ++ rep k u).map f = u.map f ++ rep k (u.map f)
    rw [List.map_append, map_rep f u k]

/-- Nonempty powers of one word have the same primitive root. -/
theorem root_common {α : Type} [DecidableEq α] {w w' u : List α} {a b : Nat} (hw : w = rep a u)
    (hw' : w' = rep b u) (h : w ≠ []) (h' : w' ≠ []) : root w = root w' := by
  have hu : u ≠ [] := by
    intro hu; rw [hu, OrbitAlg.rep_nil] at hw; exact h hw
  have key : ∀ k, rep k u ≠ [] → root (rep k u) = root u := by
    intro k hk
    have hk0 : 0 < k := by
      cases k with
      | zero => exact absurd rfl hk
      | succ k => exact Nat.succ_pos k
    have e : rep k u = rep (k * wexpo u) (root u) := by rw [← OrbitPrim.rep_rep, ← OrbitPrim.root_factor]
    rw [e]
    exact (OrbitPrim.root_rep (Nat.mul_pos hk0 (OrbitPrim.wexpo_pos hu)) (OrbitPrim.root_primitive hu)).1
  rw [hw, hw', key a (hw ▸ h), key b (hw' ▸ h')]

/-- **Determinism collapses closed walks to one loop**: two nonempty certificates whose generators lie in a
deterministic set, with the same first entry, have the same primitive root phases. -/
theorem det_prim {S : Gen → Prop} (hS : Det S) {c c' : MCert} (hL : 0 < c.len) (hL' : 0 < c'.len)
    (hc : ∀ g, g ∈ gensOf c → S g) (hc' : ∀ g, g ∈ gensOf c' → S g) (he : entry (c.ph 0) = entry (c'.ph 0)) :
    (prim c).phases = (prim c').phases := by
  have w1 := walk_gensOf c
  have w2 := walk_gensOf c'
  rw [← he] at w2
  obtain ⟨u, a, b, e1, e2⟩ := det_common hS _ _ _ _ (Nat.le_refl _) hc hc' w1 w2
  have p1 : c.phases = rep a (u.map Gen.ph) := by
    rw [← map_rep, ← e1]; exact (OrbitAlg.map_gens _ _).symm
  have p2 : c'.phases = rep b (u.map Gen.ph) := by
    rw [← map_rep, ← e2]; exact (OrbitAlg.map_gens _ _).symm
  exact root_common p1 p2 (List.length_pos_iff.1 hL) (List.length_pos_iff.1 hL')

/-- The same with the counter and the transient shared: one primitive certificate, of which both are powers
(`OrbitPrim.pow_prim`). -/
theorem det_prim_eq {S : Gen → Prop} (hS : Det S) {c c' : MCert} (hL : 0 < c.len) (hL' : 0 < c'.len)
    (hc : ∀ g, g ∈ gensOf c → S g) (hc' : ∀ g, g ∈ gensOf c' → S g) (he : entry (c.ph 0) = entry (c'.ph 0))
    (h1 : c.ctx = c'.ctx) (h2 : c.base = c'.base) (h4 : c.trLen = c'.trLen) (h5 : c.n0 = c'.n0)
    (h6 : c.z0 = c'.z0) : prim c = prim c' :=
  OrbitPrim.mcert_ext h1 h2 (det_prim hS hL hL' hc hc' he) h4 h5 h6

/-! ## Cutting a frame (arithmetic only) -/

/-- The renaming `x 0 ↦ x 1`. -/
def up : Nat → Tm
  | 0 => .x 1
  | i => .x i

/-- The first part of the frame of `p` cut after `a` steps: same entry, the counter passed on unchanged. -/
def cutA (p : Phase) (a : Nat) : Phase :=
  { p with frameLen := a, ga := 0, yb := 0, fz := .x 2, fpush := [] }

/-- The second part: a phase whose template is the open term after `a` steps of the frame of `p` (the counter
moved to `x 1`), with an empty block. -/
def cutMid (K : Ctr) (p : Phase) (a : Nat) : Phase :=
  { top := subst up ((trun a (K.bare.frameStart p)).getD .S), blockLen := 0, zn := .x 2, push := [],
    frameLen := p.frameLen - a, cY := 0, ga := p.ga, yb := p.yb, fz := p.fz, fpush := p.fpush }

theorem entry_cutA (p : Phase) (a : Nat) : entry (cutA p a) = entry p := rfl

/-- **`Φ` does not see the cut** (`a ≤ frameLen`).  Arithmetic only: that the two parts pass is not claimed. -/
theorem phi_cut (K : Ctr) (p : Phase) (e : Entry) {a : Nat} (ha : a ≤ p.frameLen) :
    gPhi (cutA p a) (entry (cutMid K p a)) * gPhi (cutMid K p a) e = gPhi p e := by
  refine Heis.ext' ?_ ?_ ?_
  · show 0 - 0 + (p.yb - e.cY) = p.yb - e.cY
    omega
  · show 0 + e.blockLen = e.blockLen
    omega
  · show a + 0 * 0 + (p.frameLen - a + e.blockLen * p.ga) + (0 - 0) * e.blockLen = p.frameLen + e.blockLen * p.ga
    omega

/-! ## Instances (spine 21) -/

section inst
open MultiCert (c21 t21)

deriving instance DecidableEq for OrbitAlg.Gen

theorem ok21 : ∀ i, c21.phaseOk i = true := MultiCert.MCert.phaseOk_all c21 OrbitAlg.check_c21

/-- `Φ c21 = (1, 16, 37)`: drift 1, cycle `37 + 16 n`. -/
theorem phi_c21 : Phi c21 = ⟨1, 16, 37⟩ := by decide +kernel

/-- Its two generators. -/
theorem phi_gens21 : (gensOf c21).map phi = [⟨1, 8, 15⟩, ⟨0, 8, 14⟩] := by decide +kernel

/-- `Φ (pow c21 2) = (2, 32, 90)`, computed. -/
theorem phi_pow21 : Phi (pow c21 2) = ⟨2, 32, 90⟩ := by decide +kernel

/-- The same from `Phi_pow` and the product. -/
theorem phi_pow21' : Phi (pow c21 2) = ⟨2, 32, 90⟩ := by
  rw [Phi_pow, phi_c21]; decide

/-- `OrbitPrim.cycLen_pow21` again, through `Φ`. -/
theorem cycLen_pow21_heis (n : Nat) : (pow c21 2).lenK 0 (pow c21 2).len n = 90 + 32 * n := by
  have hp : ∀ i, (pow c21 2).phaseOk i = true := by rw [OrbitAlg.phaseOk_pow c21 (by decide)]; exact ok21
  rw [cycLen_phi _ hp, phi_pow21]

/-- The two generators of `c21` do not commute. -/
theorem noncomm21 : (⟨1, 8, 15⟩ : Heis) * ⟨0, 8, 14⟩ = ⟨1, 16, 37⟩ ∧ (⟨0, 8, 14⟩ : Heis) * ⟨1, 8, 15⟩ = ⟨1, 16, 29⟩ := by
  decide

/-- The cycle read from phase 1 has the other product. -/
theorem phi_conj21 : Phi (conj c21 1) = ⟨1, 16, 29⟩ := by decide +kernel

/-- Phase 0 of `c21` with another `fz`. -/
def p0g : Phase := { c21.ph 0 with fz := .S }

/-- **Gauge**: a second passing generator out of the first entry of `c21`, with the same frame length, exit
and `Φ`. -/
theorem gauge21 : gOk (ctrOf c21) p0g (entry (c21.ph 1)) = true ∧ p0g ≠ c21.ph 0 ∧
    entry p0g = entry (c21.ph 0) ∧ p0g.frameLen = (c21.ph 0).frameLen ∧
    gPhi p0g (entry (c21.ph 1)) = gPhi (c21.ph 0) (entry (c21.ph 1)) := by decide +kernel

/-- `c21` with the frame of phase 1 cut after 7 of its 14 steps. -/
def c21s : MCert :=
  { c21 with phases := [c21.ph 0, cutA (c21.ph 1) 7, cutMid (ctrOf c21) (c21.ph 1) 7] }

/-- **Cut**: a three-phase passing certificate of `t21` with the counter and transient of `c21`. -/
theorem split21 : check c21s t21 = true := by decide +kernel

theorem phi_split21 : Phi c21s = Phi c21 := by decide +kernel

/-- Its phase list is primitive, so it is not a power of `c21`'s (three phases against two). -/
theorem split21_len : c21s.len = 3 ∧ c21.len = 2 := by decide

/-- The two certificates return to phase 0 at the same step counts. -/
theorem split21_ret (q : Nat) : c21s.steps (q * c21s.len) = c21.steps (q * c21.len) := by
  rw [ret_closed (MultiCert.MCert.phaseOk_all c21s split21), ret_closed ok21, phi_split21]; rfl

/-- The generators of `c21` are a deterministic set. -/
theorem det21 : Det (fun g => g ∈ gensOf c21) := fun g g' hg hg' =>
  (by decide +kernel : ∀ g, g ∈ gensOf c21 → ∀ g', g' ∈ gensOf c21 → entry g.ph = entry g'.ph → g = g') g hg g' hg'

/-- **Over the generators of `c21`, closed walks at its first entry are powers of `c21`.** -/
theorem cyclic21 {c : MCert} (hL : 0 < c.len) (hc : ∀ g, g ∈ gensOf c → g ∈ gensOf c21)
    (he : entry (c.ph 0) = entry (c21.ph 0)) : (prim c).phases = c21.phases := by
  have h := det_prim det21 hL (by decide) hc (fun _ hg => hg) he
  rw [h]
  exact ((OrbitPrim.primitive_iff _).1 OrbitPrim.primitive21).2

end inst

end OrbitHeis
