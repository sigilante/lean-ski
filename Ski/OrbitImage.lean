import Ski.MultiCounter
import Ski.OrbitNest
open Term

/-!
# OrbitImage: leaving the translations (coupling and nesting), as proved properties

Goal (B) of the orbit-algebra program: do certified pure-S orbits ever leave degree one ("the translations")?
This module makes "coupled" and "nested" proved properties of checked certificates, proves that degree-one
certificates are affine in rounds and that coupled-with-feed and non-degenerate nested certificates are not,
exhibits a kernel-checked coupled BLOCK on pure-S terms, and proves a law about frames.  It does NOT exhibit a
pure-S term with a checked GENUINELY coupled or genuinely nested certificate (outcome (iii); see the residual
below).  Bare `Coupled` and bare `Nested` are properties of the bookkeeping: `Genuine.phantom15` is a checked,
`Coupled` certificate on sample 15 that is not genuinely coupled.

DEFINITIONS.
* `OrbitImage.Degree1 f := ∃ A B, ∀ r, f r ≤ A + B * r` (degree at most one).
* `KCert.CopyConst c i j := ∃ s b, s < k ∧ ∀ n, c.nxt i n j = c.hat i n s + b` (phase `i` updates slot `j` by a
  copy of one slot plus a constant; the driver reads as `0`, so a constant update is included);
  `KCert.Coupled c := ∃ i j, j < k ∧ ¬ c.CopyConst i j` (semantic: the update is not of the form `n_s + b`).
  `KCert.CoupledAt c i j` is the structural test `j ≠ drv' ∧ src drv' ≠ drv ∧ 1 ≤ w ∧ (src j ≠ drv ∨ 2 ≤ w)`,
  `w = wr' j - rd' j`.
* `OrbitImage.NonDeg ctx := hasVar ctx ∧ ctx is an application`; `OrbitImage.Nested c t := check c t ∧
  NonDeg c.ictx ∧ NonDeg c.octx` (for `OrbitNest.NCert`).
* `Genuine.GenuineCoupledAt c i j := CoupledAt i j ∧ occ j top' ∧ NonDeg (cx j) ∧ occ drv' top' ∧ NonDeg (cx drv')`
  (`top'` = the template of phase `i + 1`); `Genuine.GenuineCoupled c t := check c t = true ∧ ∃ i j, j < k ∧
  GenuineCoupledAt c i j`.  `Genuine.GenuineNested c t := Nested c t ∧ occ 1 c.top ∧ occ 2 c.top ∧ occ 3 c.top`.

PROVED (axioms `propext`, `Quot.sound` only).
* Degree one: `mcert_cycles_affine` (`MultiCert`: `nAt (k * len) = n0 + k * drift`), `mcert_degree1`;
  `KCert.degree1_of_uncoupled` (a checked `KCert` with `¬ Coupled` has every slot of degree one; strengthens
  `nAt_le_linear` from `wr = rd` to the semantic condition).
* Coupling: `KCert.nxt_form` (`nxt i n j = hat σ + hat s* · w + kst`), `KCert.not_copyConst_iff`
  (`¬ CopyConst i j ↔ CoupledAt i j`), `KCert.coupled_iff` (decidable from the data), `KCert.nxt_ge` (lower
  bound), `KCert.not_degree1_of_feed` (coupled slot copied into itself with `w ≥ 1` and a feed slot `s*` holding
  `≥ r` at phase `r`: not degree one), `KCert.not_degree1_of_self` (self-feeding: doubles).
* Nesting: `itr_inj` (non-degenerate contexts give injective counters, by size), `Xi_inj`, `Xo_inj`,
  `pAt_not_degree1` (every `NCert`), `nested_not_degree1` (non-degenerate: the inner counter TERM's size is not of
  degree one in rounds; counters injective; the round states are reached).  `Genuine.genuine_nested`: for a
  GENUINELY nested certificate the reached round state at round `r` contains `Xi (pAt r)` and `Xo (mAt r)` as
  subterms (`Sub`).
* Coupled block (`OrbitImage.CBlock`): contexts `S (S [·]) S` (driver) and `S [·]` (second slot), template
  `g Y Z`; `block_ok` (kernel-checked open run, 2 steps: `S (S g') S Y Z → g' (S Y) (Y (S Y)) Z`, `rd = [1,0]`,
  `wr = [0,1]`), `loop_coupled` (`J` blocks: `2 J` head steps, `Y` gains `J` layers, for every driver value `J`,
  every counter value `y` of `Y` (`Y = X 1 y`), every closed `Z` and rest).  So an open pure-S block CAN write back more layers of a non-driver slot than it reads.
* Frame law (`OrbitImage.VarLaw`): `occ_trun` (an open head run creates no variable), `not_occ_frameStart`,
  `src_ne_drv` (a slot that the next template mentions, with a hole-keeping context, is never copied from the
  consumed driver), `coupledAt_iff` (for slots the next template mentions: `CoupledAt i j ↔ j ≠ drv' ∧ wr' j >
  rd' j`, under the hypotheses that the next template mentions `j` and `drv'` and their contexts keep the hole;
  coupling never hides in `bvec`).
* Genuineness (`OrbitImage.Genuine`): `genuine_coupled` (genuine ⇒ `Coupled`), `genuineCoupledAt_iff`,
  `phantom15` (checked and `Coupled`), `phantom15_not_genuine`, `genuine_nested`.

RESIDUAL (open, exact).  EITHER a checked `KCert` `c` on a pure-S term with some phase `i` and slot `j < k` such
that `j` occurs in `top(i+1)` with `NonDeg (cx j)`, `drv'` occurs in `top(i+1)` with `NonDeg (cx drv')`,
`j ≠ drv'` and `wr' j > rd' j` (by `genuineCoupledAt_iff` this is exactly `GenuineCoupled c t`); OR a checked
`NCert` on a pure-S term with `NonDeg ictx`, `NonDeg octx` and `x 1`, `x 2`, `x 3` occurring in `top`
(`GenuineNested`).  In `CBlock` the written slot's context (`S [·]`) differs from the driver's (`S (S [·]) S`),
so it cannot refill the driver; a third slot of the driver's context would have to survive the block in the
template (see `notes/P3-B-image.md`, [H]; this is now proved in `Ski/OrbitLaw.lean`: `genuine_twin`,
`genuine_third_slot`, and no lone-driver or two-slot-with-distinct-contexts certificate is `GenuineCoupled`).  `cb` is not a checked certificate (it refutes "wr ≤ rd" only for
open blocks in isolation).

NOT CLAIMED.  No pure-S term is shown to have a `GenuineCoupled` or `GenuineNested` certificate (`phantom15` is
Coupled only as bookkeeping).  Nothing about
universality, about any census class, or about the decidability of normalization.  `loop_coupled` is a law about
finite head runs of the closed terms it names (it is not a divergence result).  A missing certificate says
nothing.
-/

namespace OrbitImage
open StallLaw (Tm inst)

/-! ## Degree one -/

/-- `f` is at most affine (degree at most one in the round number). -/
def Degree1 (f : Nat → Nat) : Prop := ∃ A B : Nat, ∀ r, f r ≤ A + B * r

/-- Increments at least `r` force `r² ≤ 2 f r + r`. -/
theorem sq_le_of_incr {f : Nat → Nat} (h : ∀ r, f r + r ≤ f (r + 1)) : ∀ r, r * r ≤ 2 * f r + r
  | 0 => Nat.zero_le _
  | r + 1 => by
    have ih := sq_le_of_incr h r
    have h1 := h r
    have e : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    rw [e]; omega

/-- A sequence with `r ↦ r * r ≤ 2 f r + r` is not of degree one. -/
theorem not_degree1_of_sq {f : Nat → Nat} (h : ∀ r, r * r ≤ 2 * f r + r) : ¬ Degree1 f := by
  intro ⟨A, B, hAB⟩
  have h1 := h (2 * A + 2 * B + 2)
  have h2 := hAB (2 * A + 2 * B + 2)
  generalize hr : 2 * A + 2 * B + 2 = r at h1 h2
  have e : r * r = r * (2 * A) + 2 * (B * r) + 2 * r := by
    have : r * r = r * (2 * A + 2 * B + 2) := by rw [hr]
    rw [this, Nat.mul_add, Nat.mul_add, Nat.mul_comm r (2 * B), Nat.mul_assoc, Nat.mul_comm 2 r]
  have h3 : 2 * A ≤ r * (2 * A) := Nat.le_mul_of_pos_left _ (by omega)
  generalize r * (2 * A) = x at e h3
  generalize B * r = y at e h2
  omega

/-- **Superlinear increments rule out degree one.** -/
theorem not_degree1_of_incr {f : Nat → Nat} (h : ∀ r, f r + r ≤ f (r + 1)) : ¬ Degree1 f :=
  not_degree1_of_sq (sq_le_of_incr h)

/-- Doubling from a positive start rules out degree one. -/
theorem not_degree1_of_double {f : Nat → Nat} (h0 : 1 ≤ f 0) (h : ∀ r, 2 * f r ≤ f (r + 1)) : ¬ Degree1 f := by
  have hge : ∀ r, r + 1 ≤ f r := by
    intro r; induction r with
    | zero => exact h0
    | succ r ih => have := h r; omega
  exact not_degree1_of_incr (fun r => by have := h r; have := hge r; omega)

/-! ## Bounds on list data -/

theorem getD_le_sum : ∀ (l : List Nat) (n : Nat), l.getD n 0 ≤ l.sum
  | [], _ => Nat.zero_le _
  | a :: l, 0 => by simp only [List.getD_cons_zero, List.sum_cons]; omega
  | a :: l, n + 1 => by
    simp only [List.getD_cons_succ, List.sum_cons]; have := getD_le_sum l n; omega

theorem getD_map_le_sum {α : Type} (f : α → Nat) (d : α) :
    ∀ (l : List α) (n : Nat), n < l.length → f (l.getD n d) ≤ (l.map f).sum
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: l, 0, _ => by simp only [List.getD_cons_zero, List.map_cons, List.sum_cons]; omega
  | a :: l, n + 1, h => by
    simp only [List.getD_cons_succ, List.map_cons, List.sum_cons]
    have := getD_map_le_sum f d l n (Nat.lt_of_succ_lt_succ h); omega

/-! ## One-counter certificates (`MultiCert`) are of degree one -/

section mcert
open MultiCert

/-- **`MultiCert` counters are affine in cycles** (`OrbitAlg.nAt_cycles`): sampled once per cycle, the counter
is `n0 + k * drift`. -/
theorem mcert_cycles_affine {c : MCert} {t : Term} (h : check c t = true) (k : Nat) :
    c.nAt (k * c.len) = c.n0 + k * c.drift :=
  OrbitAlg.nAt_cycles c (c.phaseOk_all h) k

/-- **`MultiCert` counters are of degree one in phases.** -/
theorem mcert_degree1 {c : MCert} {t : Term} (h : check c t = true) : Degree1 c.nAt := by
  have hall := c.phaseOk_all h
  have hlen : 0 < c.len := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
  refine ⟨c.n0, (c.phases.map Phase.yb).sum, ?_⟩
  intro r
  induction r with
  | zero => simp only [MCert.nAt, Nat.mul_zero, Nat.add_zero]; exact Nat.le_refl _
  | succ r ih =>
    have hb : (c.ph r).yb ≤ (c.phases.map Phase.yb).sum :=
      getD_map_le_sum Phase.yb default c.phases _ (Nat.mod_lt _ hlen)
    show c.nAt r + (c.ph r).yb - (c.ph (r + 1)).cY ≤ _
    rw [Nat.mul_succ]; omega

end mcert

/-! ## Coupling in `KCert`, defined semantically -/

end OrbitImage

namespace MultiCounter.KCert
open StallLaw (Tm inst)
open OrbitImage (Degree1)
variable (c : KCert)

/-- Phase `i`'s update of slot `j` COPIES ONE SLOT AND ADDS A CONSTANT: `n ↦ hat n s + b` for every counter
vector `n` (the driver slot reads as `0`, so a constant update is the case `s = drv`). -/
def CopyConst (i j : Nat) : Prop :=
  ∃ s b : Nat, s < c.k ∧ ∀ n : Nat → Nat, c.nxt i n j = c.hat i n s + b

/-- The coupling coefficient of slot `j` in phase `i + 1`'s block. -/
def wgt (i j : Nat) : Nat := (c.ph (i + 1)).wrAt j - (c.ph (i + 1)).rdAt j

/-- The structural test: `j` is not the next driver, the next driver is refilled from a live slot `s*`
(`src drv' ≠ drv`), the next block writes back at least one more layer of `j` than it reads (`w ≥ 1`), and
either `j` is itself copied from a live slot or `w ≥ 2`. -/
def CoupledAt (i j : Nat) : Prop :=
  j ≠ (c.ph (i + 1)).drv ∧ (c.ph i).srcAt (c.ph (i + 1)).drv ≠ (c.ph i).drv ∧ 1 ≤ c.wgt i j ∧
  ((c.ph i).srcAt j ≠ (c.ph i).drv ∨ 2 ≤ c.wgt i j)

instance instDecCoupledAt (i j : Nat) : Decidable (c.CoupledAt i j) := by
  unfold CoupledAt; exact inferInstance

/-- A certificate is COUPLED when some phase's update of some slot is not a copy plus a constant. -/
def Coupled : Prop := ∃ i j, j < c.k ∧ ¬ c.CopyConst i j

/-- The constant of the update of slot `j` in phase `i`. -/
def kst (i j : Nat) : Nat :=
  (c.ph i).exAt j + (c.ph i).exAt (c.ph (i + 1)).drv * c.wgt i j - (c.ph (i + 1)).crAt j

/-- **Update, normal form**: off the next driver, `nxt i n j = hat n σ + hat n s* · w + kst`. -/
theorem nxt_form (h : ∀ i, c.PhaseOk i) (i : Nat) (n : Nat → Nat) (j : Nat) (hj : j < c.k)
    (hd : j ≠ (c.ph (i + 1)).drv) :
    c.nxt i n j = c.hat i n ((c.ph i).srcAt j) + c.hat i n ((c.ph i).srcAt (c.ph (i + 1)).drv) * c.wgt i j +
      c.kst i j := by
  have hc := ((h i).2.2.2.2.2.2.2.2.2 j hj hd).1
  simp only [nxt, if_neg hd, slotIn, kst, wgt, Nat.add_mul]
  generalize c.hat i n ((c.ph i).srcAt (c.ph (i + 1)).drv) * ((c.ph (i + 1)).wrAt j - (c.ph (i + 1)).rdAt j) = P
  generalize (c.ph i).exAt (c.ph (i + 1)).drv * ((c.ph (i + 1)).wrAt j - (c.ph (i + 1)).rdAt j) = Q
  omega

/-- **Coupling lower bound**: off the next driver, slot `j` receives at least `w` times the slot `s*` that
refills the next driver, on top of its own copy. -/
theorem nxt_ge (h : ∀ i, c.PhaseOk i) (i : Nat) (n : Nat → Nat) (j : Nat) (hj : j < c.k)
    (hd : j ≠ (c.ph (i + 1)).drv) :
    c.hat i n ((c.ph i).srcAt j) + c.hat i n ((c.ph i).srcAt (c.ph (i + 1)).drv) * c.wgt i j ≤ c.nxt i n j := by
  rw [c.nxt_form h i n j hj hd]; exact Nat.le_add_right _ _

theorem hat_zero (i s : Nat) : c.hat i (fun _ => 0) s = 0 := by
  simp only [hat]; split <;> rfl

/-- The unit vector at `l`. -/
def ev (l : Nat) (m : Nat) : Nat := if m = l then 1 else 0

theorem hat_ev (i l s : Nat) : c.hat i (ev l) s = if s = (c.ph i).drv then 0 else if s = l then 1 else 0 := rfl

/-- **Characterisation**: for `j < k`, the update of slot `j` in phase `i` is NOT a copy plus a constant exactly
when the structural test `CoupledAt i j` holds. -/
theorem not_copyConst_iff (h : ∀ i, c.PhaseOk i) (i j : Nat) (hj : j < c.k) :
    ¬ c.CopyConst i j ↔ c.CoupledAt i j := by
  have hdi : (c.ph i).drv < c.k := (h i).1
  have hd1 : (c.ph (i + 1)).drv < c.k := (h (i + 1)).1
  have hs := (h i).2.2.2.2.2.2.2.1
  constructor
  · intro hn
    by_cases hd : j = (c.ph (i + 1)).drv
    · exact absurd ⟨(c.ph i).drv, 0, hdi, fun n => by
        simp only [nxt, if_pos hd, hat, if_true]⟩ hn
    by_cases h2 : (c.ph i).srcAt (c.ph (i + 1)).drv = (c.ph i).drv
    · refine absurd ⟨(c.ph i).srcAt j, c.kst i j, (hs j hj).1, fun n => ?_⟩ hn
      rw [c.nxt_form h i n j hj hd, h2]; simp only [hat, if_true, Nat.zero_mul, Nat.add_zero]
    by_cases h3 : 1 ≤ c.wgt i j
    · by_cases h4 : (c.ph i).srcAt j ≠ (c.ph i).drv ∨ 2 ≤ c.wgt i j
      · exact ⟨hd, h2, h3, h4⟩
      · have h5 : (c.ph i).srcAt j = (c.ph i).drv := by
          by_cases h6 : (c.ph i).srcAt j = (c.ph i).drv
          · exact h6
          · exact absurd (Or.inl h6) h4
        have h7 : c.wgt i j = 1 := by
          by_cases h8 : 2 ≤ c.wgt i j
          · exact absurd (Or.inr h8) h4
          · omega
        refine absurd ⟨(c.ph i).srcAt (c.ph (i + 1)).drv, c.kst i j, (hs _ hd1).1, fun n => ?_⟩ hn
        rw [c.nxt_form h i n j hj hd, h5, h7]; simp only [hat, if_true, Nat.zero_add, Nat.mul_one]
    · have h7 : c.wgt i j = 0 := by omega
      refine absurd ⟨(c.ph i).srcAt j, c.kst i j, (hs j hj).1, fun n => ?_⟩ hn
      rw [c.nxt_form h i n j hj hd, h7, Nat.mul_zero, Nat.add_zero]
  · intro ⟨hd, h2, h3, h4⟩ ⟨s, b, _, hall⟩
    have e0 := hall (fun _ => 0)
    have e1 := hall (ev ((c.ph i).srcAt (c.ph (i + 1)).drv))
    have e2 := hall (ev ((c.ph i).srcAt j))
    rw [c.nxt_form h i _ j hj hd, hat_zero, hat_zero, hat_zero] at e0
    rw [c.nxt_form h i _ j hj hd, hat_ev, hat_ev, hat_ev] at e1 e2
    generalize c.kst i j = K at e0 e1 e2
    generalize (c.ph i).srcAt (c.ph (i + 1)).drv = sx at e1 e2 h2
    generalize (c.ph i).srcAt j = sg at e1 e2 h4
    generalize c.wgt i j = w at e0 e1 e2 h3 h4
    generalize (c.ph i).drv = d at e1 e2 h2 h4
    rw [Nat.zero_mul, Nat.zero_add, Nat.zero_add] at e0
    rw [if_neg h2, if_pos rfl, Nat.one_mul] at e1
    have hx1 : ∀ q, (if s = d then 0 else if s = q then 1 else 0) ≤ 1 := by
      intro q; split
      · exact Nat.zero_le _
      · split
        · exact Nat.le_refl _
        · exact Nat.zero_le _
    by_cases hsg : sg = d
    · rw [if_pos hsg] at e1
      have := hx1 sx
      rcases h4 with h4 | h4
      · exact h4 hsg
      · omega
    · rw [if_neg hsg] at e1 e2
      rw [if_pos rfl] at e2
      by_cases hgx : sg = sx
      · rw [if_pos hgx] at e1; have := hx1 sx; omega
      · rw [if_neg hgx] at e1
        have hxs : ¬ sx = sg := fun e => hgx e.symm
        rw [if_neg h2, if_neg hxs, Nat.zero_mul] at e2
        by_cases hs1 : s = d
        · rw [if_pos hs1] at e1; omega
        · rw [if_neg hs1] at e1 e2
          by_cases hs2 : s = sx
          · have hs3 : ¬ s = sg := fun e => hgx (e ▸ hs2)
            rw [if_neg hs3] at e2; omega
          · rw [if_neg hs2] at e1; omega

/-- Constructive converse: if the structural test fails, the update is a copy plus a constant (witnesses given). -/
theorem copyConst_of_not_coupledAt (h : ∀ i, c.PhaseOk i) (i j : Nat) (hj : j < c.k) (hn : ¬ c.CoupledAt i j) :
    c.CopyConst i j := by
  have hdi : (c.ph i).drv < c.k := (h i).1
  have hd1 : (c.ph (i + 1)).drv < c.k := (h (i + 1)).1
  have hs := (h i).2.2.2.2.2.2.2.1
  by_cases hd : j = (c.ph (i + 1)).drv
  · exact ⟨(c.ph i).drv, 0, hdi, fun n => by simp only [nxt, if_pos hd, hat, if_true]⟩
  by_cases h2 : (c.ph i).srcAt (c.ph (i + 1)).drv = (c.ph i).drv
  · refine ⟨(c.ph i).srcAt j, c.kst i j, (hs j hj).1, fun n => ?_⟩
    rw [c.nxt_form h i n j hj hd, h2]; simp only [hat, if_true, Nat.zero_mul, Nat.add_zero]
  by_cases h3 : 1 ≤ c.wgt i j
  · have h5 : (c.ph i).srcAt j = (c.ph i).drv := by
      by_cases h6 : (c.ph i).srcAt j = (c.ph i).drv
      · exact h6
      · exact absurd ⟨hd, h2, h3, Or.inl h6⟩ hn
    have h7 : c.wgt i j = 1 := by
      by_cases h8 : 2 ≤ c.wgt i j
      · exact absurd ⟨hd, h2, h3, Or.inr h8⟩ hn
      · omega
    refine ⟨(c.ph i).srcAt (c.ph (i + 1)).drv, c.kst i j, (hs _ hd1).1, fun n => ?_⟩
    rw [c.nxt_form h i n j hj hd, h5, h7]; simp only [hat, if_true, Nat.zero_add, Nat.mul_one]
  · have h7 : c.wgt i j = 0 := by omega
    refine ⟨(c.ph i).srcAt j, c.kst i j, (hs j hj).1, fun n => ?_⟩
    rw [c.nxt_form h i n j hj hd, h7, Nat.mul_zero, Nat.add_zero]

/-- **Coupling is decidable from the data**: for a certificate whose phases pass their tests, `Coupled` holds
iff some phase `i < len` and slot `j < k` pass the structural test `CoupledAt`. -/
theorem coupled_iff (h : ∀ i, c.PhaseOk i) (hlen : 0 < c.len) :
    c.Coupled ↔ ∃ i, i < c.len ∧ ∃ j, j < c.k ∧ c.CoupledAt i j := by
  constructor
  · intro ⟨i, j, hj, hn⟩
    refine ⟨i % c.len, Nat.mod_lt _ hlen, j, hj, ?_⟩
    have e : c.CoupledAt (i % c.len) j ↔ c.CoupledAt i j := by
      simp only [CoupledAt, wgt, ph_mod, ph_succ_mod]
    exact e.2 ((c.not_copyConst_iff h i j hj).1 hn)
  · intro ⟨i, _, j, hj, hc⟩
    exact ⟨i, j, hj, (c.not_copyConst_iff h i j hj).2 hc⟩

/-- A bound on every frame increment `ex`. -/
def exB : Nat := (c.phases.map (fun p => p.ex.sum)).sum
/-- A bound on every coupling weight `wr - rd` (by `wr`). -/
def wrB : Nat := (c.phases.map (fun p => p.wr.sum)).sum
/-- A bound on the initial counters. -/
def n0B : Nat := c.n0.sum

theorem exAt_le (hlen : 0 < c.len) (i j : Nat) : (c.ph i).exAt j ≤ c.exB :=
  Nat.le_trans (OrbitImage.getD_le_sum _ j)
    (OrbitImage.getD_map_le_sum (fun p => p.ex.sum) default c.phases _ (Nat.mod_lt _ hlen))

theorem wgt_le (hlen : 0 < c.len) (i j : Nat) : (c.ph i).wrAt j - (c.ph i).rdAt j ≤ c.wrB :=
  Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (OrbitImage.getD_le_sum _ j)
    (OrbitImage.getD_map_le_sum (fun p => p.wr.sum) default c.phases _ (Nat.mod_lt _ hlen)))

/-- **Uncoupled certificates are of degree one**: if no phase couples (every update of every slot is a copy
plus a constant), every counter slot grows at most linearly in the phase number. -/
theorem degree1_of_uncoupled {t : Term} (hc : check c t = true) (hu : ¬ c.Coupled) (j : Nat) (hj : j < c.k) :
    Degree1 (fun r => c.nAt r j) := by
  have h := c.phaseOk_all hc
  have hlen : 0 < c.len := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1
  have hcc : ∀ i j, j < c.k → c.CopyConst i j := by
    intro i j hj
    exact c.copyConst_of_not_coupledAt h i j hj (fun hc => hu ⟨i, j, hj, (c.not_copyConst_iff h i j hj).2 hc⟩)
  let Bm := (0 + c.exB) * (1 + c.wrB)
  have hb : ∀ i j, j < c.k → c.nxt i (fun _ => 0) j ≤ Bm := fun i j hj =>
    c.nxt_le h i (fun _ _ => Nat.le_refl 0) (fun j _ => c.exAt_le hlen i j)
      (fun j _ => c.wgt_le hlen (i + 1) j) j hj
  have key : ∀ r l, l < c.k → c.nAt r l ≤ c.n0B + Bm * r := by
    intro r
    induction r with
    | zero => intro l _; exact Nat.le_trans (OrbitImage.getD_le_sum _ l) (Nat.le_add_right _ _)
    | succ r ih =>
      intro l hl
      obtain ⟨s, b, hs, hall⟩ := hcc r l hl
      have e0 := hall (fun _ => 0)
      rw [hat_zero, Nat.zero_add] at e0
      have hbb : b ≤ Bm := e0 ▸ hb r l hl
      show c.nxt r (c.nAt r) l ≤ _
      rw [hall (c.nAt r)]
      have : c.hat r (c.nAt r) s ≤ c.nAt r s := by simp only [hat]; split <;> omega
      have := ih s hs
      rw [Nat.mul_succ]; omega
  exact ⟨c.n0B, Bm, fun r => key r j hj⟩

/-- **Coupling with a growing feed is not of degree one.**  Suppose that along the run slot `j` is never the
driver, is copied into itself at every frame (`src j = j`), and every block writes back at least one more layer of
`j` than it reads, while the slot `s*` that refills the next driver is live and at phase `r` holds at least `r`.
Then slot `j` gains at least `r` in phase `r`, so it is not of degree one. -/
theorem not_degree1_of_feed (h : ∀ i, c.PhaseOk i) (j : Nat) (hj : j < c.k)
    (hd : ∀ r, j ≠ (c.ph r).drv) (hsrc : ∀ r, (c.ph r).srcAt j = j)
    (hw : ∀ r, 1 ≤ c.wgt r j) (hlive : ∀ r, (c.ph r).srcAt (c.ph (r + 1)).drv ≠ (c.ph r).drv)
    (hfeed : ∀ r, r ≤ c.nAt r ((c.ph r).srcAt (c.ph (r + 1)).drv)) :
    ¬ Degree1 (fun r => c.nAt r j) := by
  apply OrbitImage.not_degree1_of_incr
  intro r
  have h1 := c.nxt_ge h r (c.nAt r) j hj (hd (r + 1))
  rw [hsrc r] at h1
  have e1 : c.hat r (c.nAt r) j = c.nAt r j := by simp only [hat, if_neg (hd r)]
  have e2 : c.hat r (c.nAt r) ((c.ph r).srcAt (c.ph (r + 1)).drv) = c.nAt r ((c.ph r).srcAt (c.ph (r + 1)).drv) := by
    simp only [hat, if_neg (hlive r)]
  rw [e1, e2] at h1
  have h2 : c.nAt r ((c.ph r).srcAt (c.ph (r + 1)).drv) ≤
      c.nAt r ((c.ph r).srcAt (c.ph (r + 1)).drv) * c.wgt r j := Nat.le_mul_of_pos_right _ (hw r)
  have h3 := hfeed r
  show c.nAt r j + r ≤ c.nxt r (c.nAt r) j
  omega

/-- **Self-feeding coupling doubles.**  If slot `j` is never the driver, is copied into itself, refills the next
driver (`src drv' = j`), and every block writes back at least one more layer of it than it reads, then slot `j`
at least doubles every phase; from a positive start it is not of degree one. -/
theorem not_degree1_of_self (h : ∀ i, c.PhaseOk i) (j : Nat) (hj : j < c.k)
    (hd : ∀ r, j ≠ (c.ph r).drv) (hsrc : ∀ r, (c.ph r).srcAt j = j) (hfill : ∀ r, (c.ph r).srcAt (c.ph (r + 1)).drv = j)
    (hw : ∀ r, 1 ≤ c.wgt r j) (h0 : 1 ≤ c.nAt 0 j) :
    ¬ Degree1 (fun r => c.nAt r j) := by
  apply OrbitImage.not_degree1_of_double (f := fun r => c.nAt r j) h0
  intro r
  have h1 := c.nxt_ge h r (c.nAt r) j hj (hd (r + 1))
  rw [hsrc r, hfill r] at h1
  have e1 : c.hat r (c.nAt r) j = c.nAt r j := by simp only [hat, if_neg (hd r)]
  rw [e1] at h1
  have h2 : c.nAt r j ≤ c.nAt r j * c.wgt r j := Nat.le_mul_of_pos_right _ (hw r)
  show 2 * c.nAt r j ≤ c.nxt r (c.nAt r) j
  omega

end MultiCounter.KCert

/-! ## Nesting, with non-degenerate counters -/

namespace OrbitImage
open StallLaw (Tm inst)

/-- `t` contains a variable. -/
def hasVar : Tm → Bool
  | .x _ => true
  | .app f a => hasVar f || hasVar a
  | _ => false

/-- A NON-DEGENERATE counter context: it contains the hole (some variable) and is an application (not a bare
variable, not an atom). -/
def NonDeg (ctx : Tm) : Prop := hasVar ctx = true ∧ ∃ f a, ctx = Tm.app f a

/-- Size (number of atoms) of a closed term. -/
def tsz : Term → Nat
  | .app f a => tsz f + tsz a
  | _ => 1

theorem tsz_pos : ∀ u : Term, 1 ≤ tsz u
  | .S | .K | .I => Nat.le_refl 1
  | .app f _ => Nat.le_trans (tsz_pos f) (Nat.le_add_right _ _)

theorem tsz_inst_ge (u : Term) : ∀ c : Tm, hasVar c = true → tsz u ≤ tsz (inst (fun _ => u) c)
  | .x _, _ => Nat.le_refl _
  | .app f a, h => by
    show tsz u ≤ tsz (inst (fun _ => u) f) + tsz (inst (fun _ => u) a)
    cases hf : hasVar f with
    | true => have := tsz_inst_ge u f hf; omega
    | false =>
      have ha : hasVar a = true := by simp only [hasVar, hf, Bool.false_or] at h; exact h
      have := tsz_inst_ge u a ha; omega
  | .S, h | .K, h | .I, h => by simp [hasVar] at h

/-- Filling a non-degenerate context strictly grows the size. -/
theorem tsz_inst_gt (u : Term) (c : Tm) (h : NonDeg c) : tsz u < tsz (inst (fun _ => u) c) := by
  obtain ⟨hv, f, a, rfl⟩ := h
  show tsz u < tsz (inst (fun _ => u) f) + tsz (inst (fun _ => u) a)
  have p1 := tsz_pos (inst (fun _ => u) f)
  have p2 := tsz_pos (inst (fun _ => u) a)
  cases hf : hasVar f with
  | true => have := tsz_inst_ge u f hf; omega
  | false =>
    have ha : hasVar a = true := by simp only [hasVar, hf, Bool.false_or] at hv; exact hv
    have := tsz_inst_ge u a ha; omega

theorem itr_size_step (ctx : Tm) (b : Term) (h : NonDeg ctx) (p : Nat) :
    tsz (OrbitNest.itr ctx b p) < tsz (OrbitNest.itr ctx b (p + 1)) :=
  tsz_inst_gt _ ctx h

theorem itr_size_lt (ctx : Tm) (b : Term) (h : NonDeg ctx) (p : Nat) :
    ∀ d, tsz (OrbitNest.itr ctx b p) < tsz (OrbitNest.itr ctx b (p + d + 1))
  | 0 => itr_size_step ctx b h p
  | d + 1 => Nat.lt_trans (itr_size_lt ctx b h p d) (itr_size_step ctx b h (p + d + 1))

/-- The size of the counter grows at least with its value. -/
theorem itr_size_ge (ctx : Tm) (b : Term) (h : NonDeg ctx) : ∀ p, p ≤ tsz (OrbitNest.itr ctx b p)
  | 0 => Nat.zero_le _
  | p + 1 => Nat.le_trans (Nat.succ_le_succ (itr_size_ge ctx b h p)) (itr_size_step ctx b h p)

/-- **Non-degenerate counters are injective**: distinct values are distinct terms. -/
theorem itr_inj (ctx : Tm) (b : Term) (h : NonDeg ctx) : ∀ p q, OrbitNest.itr ctx b p = OrbitNest.itr ctx b q → p = q := by
  intro p q e
  by_cases hpq : p < q
  · have := itr_size_lt ctx b h p (q - p - 1)
    rw [show p + (q - p - 1) + 1 = q by omega, e] at this
    exact absurd this (Nat.lt_irrefl _)
  · by_cases hqp : q < p
    · have := itr_size_lt ctx b h q (p - q - 1)
      rw [show q + (p - q - 1) + 1 = p by omega, e] at this
      exact absurd this (Nat.lt_irrefl _)
    · omega

open OrbitNest

/-- A checked nested certificate with non-degenerate inner and outer counter contexts. -/
def Nested (c : NCert) (t : Term) : Prop := OrbitNest.check c t = true ∧ NonDeg c.ictx ∧ NonDeg c.octx

theorem Xi_inj {c : NCert} (h : NonDeg c.ictx) (p q : Nat) (e : c.Xi p = c.Xi q) : p = q :=
  itr_inj c.ictx c.ibase h p q e

theorem Xo_inj {c : NCert} (h : NonDeg c.octx) (p q : Nat) (e : c.Xo p = c.Xo q) : p = q :=
  itr_inj c.octx c.obase h p q e

/-- **The inner counter of every nested certificate is not of degree one** (it gains `m0 + r ≥ r` in round `r`;
`pAt_closed`). -/
theorem pAt_not_degree1 (c : NCert) : ¬ Degree1 c.pAt :=
  not_degree1_of_incr (fun r => by show c.pAt r + r ≤ c.pAt r + (c.m0 + r); omega)

/-- **Nested certificates leave degree one, as terms**: for a non-degenerate nested certificate the inner
counter TERM at round `r` (`Xi (pAt r)`; that the reached state contains it needs `GenuineNested`) has size not of degree one in
`r`, and the counter terms of distinct values are distinct. -/
theorem nested_not_degree1 {c : NCert} {t : Term} (h : Nested c t) :
    ¬ Degree1 (fun r => tsz (c.Xi (c.pAt r))) ∧ (∀ p q, c.Xi p = c.Xi q → p = q) ∧
      (∀ p q, c.Xo p = c.Xo q → p = q) ∧
      ∀ r, ParityStack.Hd (c.steps r) t (c.R (c.mAt r) (c.pAt r) (c.rsAt t r)) := by
  refine ⟨?_, Xi_inj h.2.1, Xo_inj h.2.2, OrbitNest.run h.1⟩
  intro ⟨A, B, hAB⟩
  exact pAt_not_degree1 c ⟨A, B, fun r => Nat.le_trans (itr_size_ge c.ictx c.ibase h.2.1 (c.pAt r)) (hAB r)⟩

end OrbitImage

/-! ## A coupled block on pure-S terms (open run, kernel-checked)

The driver slot `g` has context `S (S [·]) S`, the second slot `Y` has context `S [·]`; the template is `g Y Z`.
One block is two head steps, generic in `g'`, `Y`, `Z`:
`S (S g') S Y Z → S g' Y (S Y) Z → g' (S Y) (Y (S Y)) Z`,
so it consumes one layer of the driver and writes back ONE MORE layer of `Y` than it reads (`rd = [1, 0]`,
`wr = [0, 1]`). -/
namespace OrbitImage.CBlock
open StallLaw (Tm cl trun)
open MultiCounter

abbrev ap (f a : Tm) : Tm := .app f a

/-- The block of the coupled phase (its frame fields are not used here). -/
def phA : Phase :=
  { top := ap (ap (.x 0) (.x 1)) (.x 2), drv := 0, blockLen := 2, rd := [1, 0], wr := [0, 1],
    zn := ap (.x 1) (ap .S (.x 1)), push := [.x 2], frameLen := 1, cr := [0, 0], src := [0, 1], ex := [0, 0],
    fz := .S, fpush := [] }

/-- Two slots: the driver with context `S (S [·]) S`, the coupled slot with context `S [·]`. -/
def cb : KCert :=
  { ctxs := [ap (ap .S (ap .S (.x 0))) .S, ap .S (.x 0)], bases := [Term.S, Term.S], phases := [phA],
    trLen := 0, n0 := [0, 0], z0 := Term.S }

/-- **The coupled block passes its open-run test** (kernel-checked). -/
theorem block_ok : trun phA.blockLen (cb.blockStart phA) = some (cb.blockEnd phA) := by decide +kernel

theorem coupled_weight : phA.wrAt 1 - phA.rdAt 1 = 1 := rfl

/-- **Coupled loop on closed pure-S terms**: for any driver value `J`, any value `y` of `Y`, any `Z` and rest,
`J` blocks take `2 J` head steps and leave `Y` with `y + J` layers: the second counter gains the driver's
value. -/
theorem loop_coupled (J y : Nat) (Z : Term) (rs : List Term) :
    ParityStack.Hd (2 * J)
      (SteeredLoop.on (phA.topI cb.k (fun j => cb.X j (if j = 0 then J else y)) Z) rs)
      (SteeredLoop.on (phA.topI cb.k (fun j => cb.X j (if j = 0 then 0 else y + J)) (cb.loopOut phA J
        (fun j => if j = 0 then J else y) Z).1)
        ((cb.loopOut phA J (fun j => if j = 0 then J else y) Z).2 ++ rs)) := by
  have h := cb.loop phA block_ok rfl rfl
    (fun j hj hne => by
      match j, hj, hne with
      | 0, _, hne => exact absurd rfl hne
      | 1, _, _ => exact Nat.zero_le _)
    J (fun j => if j = 0 then J else y) Z rs rfl
    (fun j hj hne => by
      match j, hj, hne with
      | 0, _, hne => exact absurd rfl hne
      | 1, _, _ => exact Nat.zero_le _)
  have e : ∀ Zo, phA.topI cb.k (fun j => cb.X j (MultiCounter.KCert.aft phA J (fun j => if j = 0 then J else y) j)) Zo =
      phA.topI cb.k (fun j => cb.X j (if j = 0 then 0 else y + J)) Zo := by
    intro Zo; apply Phase.topI_congr; intro j hj
    match j, hj with
    | 0, _ => rfl
    | 1, _ =>
      show cb.X 1 (if 1 = 0 then 0 else y + J * (1 - 0)) = cb.X 1 (if 1 = 0 then 0 else y + J)
      rw [if_neg (by decide), if_neg (by decide), Nat.sub_zero, Nat.mul_one]
  rw [e] at h
  exact h

end OrbitImage.CBlock

/-! ## Law: a frame never refills a slot from the consumed driver

The frame's open run starts from a term in which the driver's variable does not occur (its hole is the closed
base), and an open head run creates no variables.  So a slot that the next template mentions, with a context that
keeps its hole, is copied from a slot other than the driver.  In particular the next driver is refilled from a
live slot (`src drv' ≠ drv`), and coupling cannot hide in the constant `bvec` (Wizard note G1). -/
namespace OrbitImage.VarLaw
open StallLaw (Tm cl trun tstep thdS ton)
open RoundCert (subst fill)
open MultiCounter

/-- The variable `x i` occurs in `t`. -/
def occ (i : Nat) : Tm → Bool
  | .x j => decide (j = i)
  | .app f a => occ i f || occ i a
  | _ => false

theorem occ_app {i : Nat} {f a : Tm} : occ i (.app f a) = true ↔ occ i f = true ∨ occ i a = true := by
  simp only [occ, Bool.or_eq_true]

/-- One head step creates no variable. -/
theorem occ_tstep (i : Nat) : ∀ {t t' : Tm}, tstep t = some t' → occ i t' = true → occ i t = true
  | .app f a, t', h, ho => by
    rw [MultiCounter.tstep_app] at h
    cases hf : tstep f with
    | some f' =>
      rw [hf] at h; simp only [Option.some.injEq] at h; subst h
      rcases occ_app.1 ho with h1 | h1
      · exact occ_app.2 (Or.inl (occ_tstep i hf h1))
      · exact occ_app.2 (Or.inr h1)
    | none =>
      rw [hf] at h
      match f, h with
      | .app (.app .S y) z, h =>
        simp only [Option.some.injEq] at h; subst h
        simp only [occ, Bool.or_eq_true] at ho ⊢
        rcases ho with (h1 | h1) | (h1 | h1)
        · exact Or.inl (Or.inl (Or.inr h1))
        · exact Or.inr h1
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1
      | .S, h | .K, h | .I, h | .x _, h => simp at h
      | .app .S _, h | .app .K _, h | .app .I _, h | .app (.x _) _, h => simp at h
      | .app (.app .K _) _, h | .app (.app .I _) _, h | .app (.app (.x _) _) _, h => simp at h
      | .app (.app (.app _ _) _) _, h => simp at h
  | .S, _, h, _ | .K, _, h, _ | .I, _, h, _ | .x _, _, h, _ => by simp [tstep] at h

/-- **An open head run creates no variable.** -/
theorem occ_trun (i : Nat) : ∀ {m : Nat} {t v : Tm}, trun m t = some v → occ i v = true → occ i t = true
  | 0, t, v, h, ho => by simp only [trun, Option.some.injEq] at h; subst h; exact ho
  | m + 1, t, v, h, ho => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        exact occ_tstep i h1 (occ_trun i h ho)

theorem occ_subst (i : Nat) (σ : Nat → Tm) : ∀ t : Tm, occ i (subst σ t) = true → ∃ l, occ l t = true ∧ occ i (σ l) = true
  | .x l, h => ⟨l, by simp [occ], h⟩
  | .app f a, h => by
    rcases occ_app.1 h with h1 | h1
    · obtain ⟨l, h2, h3⟩ := occ_subst i σ f h1; exact ⟨l, occ_app.2 (Or.inl h2), h3⟩
    · obtain ⟨l, h2, h3⟩ := occ_subst i σ a h1; exact ⟨l, occ_app.2 (Or.inr h2), h3⟩
  | .S, h | .K, h | .I, h => by simp [subst, occ] at h

theorem occ_subst_of (i : Nat) (σ : Nat → Tm) : ∀ (t : Tm) (l : Nat), occ l t = true → occ i (σ l) = true →
    occ i (subst σ t) = true
  | .x l', l, h1, h2 => by simp only [occ, decide_eq_true_eq] at h1; subst h1; exact h2
  | .app f a, l, h1, h2 => by
    rcases occ_app.1 h1 with h3 | h3
    · exact occ_app.2 (Or.inl (occ_subst_of i σ f l h3 h2))
    · exact occ_app.2 (Or.inr (occ_subst_of i σ a l h3 h2))
  | .S, _, h1, _ | .K, _, h1, _ | .I, _, h1, _ => by simp [occ] at h1

theorem occ_cl (i : Nat) : ∀ t : Term, occ i (cl t) = false
  | .S | .K | .I => rfl
  | .app f a => by simp only [cl, occ, occ_cl i f, occ_cl i a, Bool.or_false]

theorem occ_ton (i : Nat) : ∀ (l : List Tm) (t : Tm), occ i t = true → occ i (ton t l) = true
  | [], _, h => h
  | a :: l, t, h => occ_ton i l (.app t a) (occ_app.2 (Or.inl h))

theorem occ_fill (i : Nat) (u : Tm) (hu : occ i u = true) : ∀ c : Tm, OrbitImage.hasVar c = true →
    occ i (subst (fun _ => u) c) = true
  | .x _, _ => hu
  | .app f a, h => by
    cases hf : OrbitImage.hasVar f with
    | true => exact occ_app.2 (Or.inl (occ_fill i u hu f hf))
    | false =>
      have ha : OrbitImage.hasVar a = true := by simp only [OrbitImage.hasVar, hf, Bool.false_or] at h; exact h
      exact occ_app.2 (Or.inr (occ_fill i u hu a ha))
  | .S, h | .K, h | .I, h => by simp [OrbitImage.hasVar] at h

/-- A context that keeps its hole: iterating it keeps the variables of what it is applied to. -/
theorem occ_itrT (i : Nat) (c t : Tm) (hc : OrbitImage.hasVar c = true) (ht : occ i t = true) :
    ∀ m, occ i (MultiCert.itrT c t m) = true
  | 0 => ht
  | m + 1 => occ_fill i _ (occ_itrT i c t hc ht m) c hc

/-- Every variable of `itrT c t m` comes from `t` (all variables of a context are its hole). -/
theorem occ_itrT_inv (i : Nat) (c t : Tm) : ∀ m, occ i (MultiCert.itrT c t m) = true → occ i t = true
  | 0, h => h
  | m + 1, h => by
    obtain ⟨_, _, h2⟩ := occ_subst i _ c h
    exact occ_itrT_inv i c t m h2

/-- **The driver's variable does not occur in the frame start.** -/
theorem not_occ_frameStart (c : KCert) (p : Phase) (hd : p.drv < c.k) : occ p.drv (c.frameStart p) = false := by
  cases h : occ p.drv (c.frameStart p) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨l, _, h2⟩ := occ_subst p.drv _ p.top h
    simp only [subK] at h2
    by_cases hl : l < c.k
    · rw [if_pos hl] at h2
      have h3 := occ_itrT_inv p.drv _ _ _ h2
      by_cases hld : l = p.drv
      · rw [if_pos hld, occ_cl] at h3; exact Bool.false_ne_true h3
      · rw [if_neg hld] at h3; simp only [occ, decide_eq_true_eq] at h3; exact hld h3
    · rw [if_neg hl] at h2
      by_cases hk : l = c.k
      · rw [if_pos hk] at h2; simp only [occ, decide_eq_true_eq] at h2; omega
      · rw [if_neg hk] at h2; simp only [occ, decide_eq_true_eq] at h2; omega

/-- **Law (no refill from the consumed driver).**  In a phase that passes its tests, a slot `j` that the next
template mentions, and whose context keeps its hole (or gets no new layer), is copied from a slot other than the
consumed driver: `src j ≠ drv`. -/
theorem src_ne_drv (c : KCert) (i : Nat) (h : c.PhaseOk i) (j : Nat) (hj : j < c.k)
    (hocc : occ j (c.ph (i + 1)).top = true)
    (hv : OrbitImage.hasVar (c.cx j) = true ∨ (c.ph i).exAt j = 0) : (c.ph i).srcAt j ≠ (c.ph i).drv := by
  intro he
  have hf := h.2.2.2.2.2.1
  have h1 : occ ((c.ph i).srcAt j) (c.frameEnd (c.ph i) (c.ph (i + 1))) = true := by
    apply occ_ton
    apply occ_subst_of _ _ _ j hocc
    simp only [subK, if_pos hj]
    rcases hv with hv | hv
    · exact occ_itrT _ _ _ hv (by simp [occ]) _
    · rw [hv]; simp [MultiCert.itrT, occ]
  have h2 := occ_trun _ hf h1
  rw [he, not_occ_frameStart c (c.ph i) h.1] at h2
  exact Bool.false_ne_true h2

/-- **Coupling is exactly `wr > rd`** for slots the next template mentions: if the next template mentions slot
`j` and the next driver, and their contexts keep the hole, then phase `i`'s update of `j` is not a copy plus a
constant iff `j` is not the next driver and the next block writes back more layers of `j` than it reads. -/
theorem coupledAt_iff (c : KCert) (h : ∀ i, c.PhaseOk i) (i j : Nat) (hj : j < c.k)
    (hoj : occ j (c.ph (i + 1)).top = true) (hod : occ (c.ph (i + 1)).drv (c.ph (i + 1)).top = true)
    (hvj : OrbitImage.hasVar (c.cx j) = true) (hvd : OrbitImage.hasVar (c.cx (c.ph (i + 1)).drv) = true) :
    c.CoupledAt i j ↔ j ≠ (c.ph (i + 1)).drv ∧ 1 ≤ (c.ph (i + 1)).wrAt j - (c.ph (i + 1)).rdAt j := by
  have s1 := src_ne_drv c i (h i) j hj hoj (Or.inl hvj)
  have s2 := src_ne_drv c i (h i) _ (h (i + 1)).1 hod (Or.inl hvd)
  constructor
  · intro ⟨a, _, b, _⟩; exact ⟨a, b⟩
  · intro ⟨a, b⟩; exact ⟨a, s2, b, Or.inl s1⟩

end OrbitImage.VarLaw

/-! ## Genuine coupling and genuine nesting (Wizard M1–M3)

Bare `Coupled` is a property of the certificate's bookkeeping: a slot that no template mentions can be declared
to grow by the driver's value (`phantom15`).  `GenuineCoupledAt` asks in addition that the next template mention
the coupled slot and the next driver, with non-degenerate contexts. -/
namespace OrbitImage.Genuine
open StallLaw (Tm cl)
open MultiCounter
open OrbitImage.VarLaw (occ)

/-- Coupling at phase `i`, slot `j`, on slots the next template actually mentions, with non-degenerate contexts. -/
def GenuineCoupledAt (c : KCert) (i j : Nat) : Prop :=
  c.CoupledAt i j ∧ occ j (c.ph (i + 1)).top = true ∧ NonDeg (c.cx j) ∧
    occ (c.ph (i + 1)).drv (c.ph (i + 1)).top = true ∧ NonDeg (c.cx (c.ph (i + 1)).drv)

/-- A checked certificate on `t` with a genuinely coupled phase. -/
def GenuineCoupled (c : KCert) (t : Term) : Prop :=
  check c t = true ∧ ∃ i j, j < c.k ∧ GenuineCoupledAt c i j

/-- Genuine coupling is coupling. -/
theorem genuine_coupled (c : KCert) (t : Term) (h : GenuineCoupled c t) : c.Coupled := by
  obtain ⟨hc, i, j, hj, hg, _⟩ := h
  exact ⟨i, j, hj, (c.not_copyConst_iff (c.phaseOk_all hc) i j hj).2 hg⟩

/-- **Genuine coupling is `wr > rd` on mentioned, non-degenerate slots** (`VarLaw.coupledAt_iff`). -/
theorem genuineCoupledAt_iff (c : KCert) {t : Term} (hc : check c t = true) (i j : Nat) (hj : j < c.k) :
    GenuineCoupledAt c i j ↔
      j ≠ (c.ph (i + 1)).drv ∧ 1 ≤ (c.ph (i + 1)).wrAt j - (c.ph (i + 1)).rdAt j ∧
      occ j (c.ph (i + 1)).top = true ∧ NonDeg (c.cx j) ∧
      occ (c.ph (i + 1)).drv (c.ph (i + 1)).top = true ∧ NonDeg (c.cx (c.ph (i + 1)).drv) := by
  have h := c.phaseOk_all hc
  constructor
  · intro ⟨hca, ho, hn, hod, hnd⟩
    have e := (OrbitImage.VarLaw.coupledAt_iff c h i j hj ho hod hn.1 hnd.1).1 hca
    exact ⟨e.1, e.2, ho, hn, hod, hnd⟩
  · intro ⟨a, b, ho, hn, hod, hnd⟩
    exact ⟨(OrbitImage.VarLaw.coupledAt_iff c h i j hj ho hod hn.1 hnd.1).2 ⟨a, b⟩, ho, hn, hod, hnd⟩

/-! ### The phantom certificate: sample 15 with an unmentioned third slot -/

/-- `Ex15.c15`'s phase with a third slot that no template mentions, declared to gain one layer per block. -/
def p15 : Phase :=
  { top := Ex15.ap (Ex15.ap (.x 0) (.x 1)) (cl Ex15.W), drv := 0, blockLen := 12, rd := [1, 1, 0],
    wr := [0, 1, 1], zn := .S, push := Ex15.push15, frameLen := 1, cr := [0, 0, 0], src := [1, 1, 2],
    ex := [1, 1, 0], fz := .S, fpush := [] }

def c15p : KCert where
  ctxs := [Ex15.D, Ex15.D, Ex15.D]
  bases := [Ex15.B, Ex15.B, Ex15.B]
  phases := [p15]
  trLen := 66
  n0 := [0, 3, 0]
  z0 := .S

theorem check15p : check c15p Ex15.t15 = true := by decide +kernel

theorem c15p_ph (i : Nat) : c15p.ph i = p15 := by
  simp only [KCert.ph, KCert.len, c15p, List.length_cons, List.length_nil, Nat.zero_add, Nat.mod_one]; rfl

/-- **Bare `Coupled` is cheap**: the phantom certificate passes `check` on `t15` (by `c15`'s own computation) and is
`Coupled` (phase 0, slot 2). -/
theorem phantom15 : check c15p Ex15.t15 = true ∧ c15p.Coupled := by
  refine ⟨check15p, ?_⟩
  have h := c15p.phaseOk_all check15p
  refine ⟨0, 2, by decide, (c15p.not_copyConst_iff h 0 2 (by decide)).2 ?_⟩
  decide

/-- **…but not genuinely coupled**: no phase and slot pass `GenuineCoupledAt` (slot 0 is the driver, slot 1 is
written back as read, slot 2 is mentioned by no template). -/
theorem phantom15_not_genuine : ¬ GenuineCoupled c15p Ex15.t15 := by
  intro ⟨_, i, j, hj, hg⟩
  simp only [GenuineCoupledAt, KCert.CoupledAt, KCert.wgt, c15p_ph] at hg
  have hk : c15p.k = 3 := rfl
  rw [hk] at hj
  match j, hj with
  | 0, _ => exact hg.1.1 rfl
  | 1, _ => exact absurd hg.1.2.2.1 (by decide)
  | 2, _ => exact absurd hg.2.1 (by decide)

/-! ### Genuine nesting: the counters occur in the template, so the run reaches the counter terms -/

/-- `u` is a subterm of `t`. -/
inductive Sub (u : Term) : Term → Prop
  | refl : Sub u u
  | left {f a : Term} : Sub u f → Sub u (f ⬝ a)
  | right {f a : Term} : Sub u a → Sub u (f ⬝ a)

theorem sub_inst (e : Nat → Term) (i : Nat) : ∀ t : Tm, occ i t = true → Sub (e i) (StallLaw.inst e t)
  | .x j, h => by simp only [occ, decide_eq_true_eq] at h; subst h; exact Sub.refl
  | .app f a, h => by
    rcases OrbitImage.VarLaw.occ_app.1 h with h1 | h1
    · exact Sub.left (sub_inst e i f h1)
    · exact Sub.right (sub_inst e i a h1)
  | .S, h | .K, h | .I, h => by simp [occ] at h

theorem sub_on {u : Term} : ∀ (rs : List Term) (t : Term), Sub u t → Sub u (SteeredLoop.on t rs)
  | [], _, h => h
  | a :: rs, t, h => sub_on rs (t ⬝ a) (Sub.left h)

open OrbitNest

/-- A non-degenerate nested certificate whose template mentions `Y` (`x 1`), `h` (`x 2`) and `P` (`x 3`). -/
def GenuineNested (c : NCert) (t : Term) : Prop :=
  Nested c t ∧ occ 1 c.top = true ∧ occ 2 c.top = true ∧ occ 3 c.top = true

/-- **The run reaches the counter terms**: for a genuinely nested certificate, at round `r` the run reaches a
state containing the inner counter term `Xi (pAt r)` and the outer counter term `Xo (mAt r)` as subterms; the
former has size not of degree one in `r`, and distinct values give distinct terms. -/
theorem genuine_nested (c : NCert) {t : Term} (h : GenuineNested c t) :
    (∀ r, ParityStack.Hd (c.steps r) t (c.R (c.mAt r) (c.pAt r) (c.rsAt t r)) ∧
      Sub (c.Xi (c.pAt r)) (c.R (c.mAt r) (c.pAt r) (c.rsAt t r)) ∧
      Sub (c.Xo (c.mAt r)) (c.R (c.mAt r) (c.pAt r) (c.rsAt t r))) ∧
    ¬ Degree1 (fun r => tsz (c.Xi (c.pAt r))) ∧ (∀ p q, c.Xi p = c.Xi q → p = q) ∧
    (∀ p q, c.Xo p = c.Xo q → p = q) := by
  obtain ⟨hn, h1, _, h3⟩ := h
  obtain ⟨d, i1, i2, _⟩ := nested_not_degree1 hn
  refine ⟨fun r => ⟨OrbitNest.run hn.1 r, ?_, ?_⟩, d, i1, i2⟩
  · exact sub_on _ _ (sub_inst (env4 c.obase (c.Xo (c.mAt r)) c.ibase (c.Xi (c.pAt r))) 3 c.top h3)
  · exact sub_on _ _ (sub_inst (env4 c.obase (c.Xo (c.mAt r)) c.ibase (c.Xi (c.pAt r))) 1 c.top h1)

end OrbitImage.Genuine
