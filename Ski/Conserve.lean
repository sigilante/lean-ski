import Ski.OrbitJordan
import Ski.OrbitCouple
open Term

/-!
# Conserve: the layer-conservation law as the bridge to the degree theorem

Goal J ("class two for every checked pure-S certificate") restated.  `OrbitJordan` proves the degree theorem for a
checked `KCert` under `Uncoupled c` (`∀ i j, j < k → ¬ CoupledAt i j`): counters affine on every residue class,
time quadratic, second difference of the step count constant.  `OrbitImage.VarLaw.coupledAt_iff` says that on
slots the next template mentions with hole-keeping contexts, `CoupledAt i j` is exactly `j ≠ drv' ∧ wr' j > rd' j`.
This module names the right-hand side and proves the equivalence under `Visible`.

DEFINITIONS (namespace `Conserve`, `c : KCert`).
* `ConserveAt c i := ∀ j, j < k → j ≠ (ph i).drv → (ph i).wrAt j = (ph i).rdAt j`: the block of phase `i` writes
  back every non-driver slot with exactly as many layers as it read (LAYER CONSERVATION).
* `Conserve c := ∀ i, ConserveAt c i`.  `ConserveAt` is decidable; `Conserve` follows from `ConserveAt` on `i < len` (`conserve_of_lt`, given `0 < len`).

INDEX CONVENTION.  `CoupledAt i j` and `Uncoupled` speak of the BLOCK of phase `i + 1` (`wgt i j = wr' j - rd' j`
with `wr' = (ph (i + 1)).wrAt`): phase `i`'s update of the counter vector is read off the next block.  `ConserveAt`
is indexed by the block's own phase.  `conserve_succ_iff` (for `0 < len`) converts: `Conserve c ↔ ∀ i j, j < k →
j ≠ (ph (i + 1)).drv → (ph (i + 1)).wrAt j = (ph (i + 1)).rdAt j`.

PROVED (axioms `propext`, `Quot.sound` only).
* `uncoupled_of_conserve` (no hypothesis on `c`): `Conserve c → Uncoupled c`.  `CoupledAt i j` contains
  `1 ≤ wr' j - rd' j` and `j ≠ drv'` outright.
* `conserve_of_uncoupled`: for `c` with every phase passing its tests and `Visible c` (every slot mentioned by
  every template, with a non-degenerate context), `Uncoupled c → Conserve c`, by `coupledAt_iff` and the test
  `rd ≤ wr` off the driver in `PhaseOk`.  `conserve_iff`: for a checked `Visible` certificate,
  `Uncoupled c ↔ Conserve c`.
* `driver_twin`: in a checked `Visible` certificate every phase's driver has a TWIN: a slot `h ≠ drv i`, `h < k`,
  mentioned by `(ph i).top`, with the driver's context and base (`OrbitLaw.twin` at the live driver; `twin_at_gain` is `OrbitLaw.genuine_twin` applied to its own first part).
  `twin_at_gain`: if moreover the block of phase `i + 1` gains on some slot `j ≠ drv'` (`wr' j > rd' j`), then
  `(i, j)` is `GenuineCoupledAt` and the twin of `drv'` exists; if `cx j ≠ cx drv'` the twin is a third slot
  (`h ≠ j`).  The gain hypothesis is used only for `GenuineCoupledAt`: under `Visible` the twin exists at every
  phase.
* `conserve_of_noGenuine`, `conserve_of_not_genuine`: for checked `Visible` `c`, `NoGenuine c` (or
  `¬ GenuineCoupled c t`) gives `Conserve c`.  So the three classes of `OrbitCouple` conserve layers once
  `Visible`: `conserve_of_headSy` (`HeadSy`, by `OrbitCouple.headSyAt_wr_eq_rd`, which is the statement
  `wrAt j = rdAt j` for every mentioned non-driver slot of non-degenerate context in a `HeadSy` phase that passes
  its tests), `conserve_of_headSS` (`HeadSS`, by `headSSAt_wr_eq_rd`, the same form), `conserve_of_breed3`
  (`Breed3`, through `breed3_not_genuine`, which is about `GenuineCoupled`, not `wr = rd` directly).
* Degree theorem under conservation (thin wrappers over `OrbitJordan`, through `uncoupled_of_conserve`, so NO
  `Visible` hypothesis is needed here): `degree_one_of_conserve` (`∃ a b, ∀ r, nAt r j ≤ a + b r`),
  `time_quadratic_of_conserve` (`∃ a b, ∀ r, steps r ≤ a + b r + b r²`), `steps_second_diff_of_conserve`
  (`steps ((q + 2ℓ) len) + steps (q len) = 2 steps ((q + ℓ) len) + ℓ Dk ℓ` for `q ≥ k + 1`, `ℓ` a period),
  `nAt_per_of_conserve` (counters affine per residue class), `degree_of_conserve` (`degree_eq_jordan`).
* Instances by `decide`: `conserve15`, `conserve39`, `conserve21` (`Ex15.c15`, `Ex39.c39`, `ofMulti Ex21.c21`
  conserve layers), `visible15`, `visible39`, `visible21`.  The phantom `OrbitImage.Genuine.c15p` is NOT `Visible`
  (`phantom_not_visible`: slot 2 occurs in no template) and NOT `Conserve` (`phantom_not_conserve`: `wr 2 = 1`,
  `rd 2 = 0`), while it is checked; it is also not `Uncoupled` (`phantom_witness`).  So the phantom refutes
  "every checked certificate conserves layers" once `Visible` is dropped.  It does NOT show that `conserve_iff`
  needs `Visible`: both `Uncoupled` and `Conserve` fail for it, so the equivalence holds there.

OPEN (Goal J's target, restated).  `Conserve c` for EVERY checked `Visible` `KCert` (a pure-S restriction on `t` would be an explicit extra hypothesis; `check` imposes none).  By
`conserve_iff` this is exactly `Uncoupled` for such certificates, hence the degree theorem (affine counters per residue class, quadratic time); class two of `PhiK` across certificates remains OrbitJordan's separate conjecture; the single-orbit form is `ClassTwoK.eventual_heis_of_conserve`.  Nothing here
proves it; the three conserving classes are those of `OrbitCouple`, and the three instances conserve by
computation.  The route sketched in Goal J (junk is unread, cross items are junk, a read of a copy is a copy) is
not taken here.

NOT CLAIMED.  Nothing about universality, census classes, decidability of normalization, or `KCert`s outside
`Visible`.  `Visible` excludes the phantom's unmentioned slot by design; a certificate with an unmentioned slot
can be checked, `NoGenuine`, and coupled (`OrbitJordan.Phantom`).  No new pure-S term is examined.
-/

namespace Conserve
open StallLaw (Tm)
open MultiCounter MultiCounter.KCert
open OrbitImage (NonDeg hasVar)
open OrbitImage.VarLaw (occ)
open OrbitImage.OrbitLaw (Live twin len_pos)
open OrbitImage.Genuine (GenuineCoupledAt GenuineCoupled genuineCoupledAt_iff)
open OrbitImage.OrbitCouple (HeadSy HeadSS Breed3 headSyAt_wr_eq_rd headSSAt_wr_eq_rd breed3_not_genuine)

variable (c : KCert)

/-! ## The law -/

/-- **Layer conservation at phase `i`**: the block writes back every non-driver slot with exactly as many layers
as it read. -/
def ConserveAt (i : Nat) : Prop :=
  ∀ j, j < c.k → j ≠ (c.ph i).drv → (c.ph i).wrAt j = (c.ph i).rdAt j

instance instDecConserveAt (i : Nat) : Decidable (ConserveAt c i) := by
  unfold ConserveAt; exact inferInstance

/-- **Layer conservation**: every phase conserves. -/
def Conserve : Prop := ∀ i, ConserveAt c i

theorem conserveAt_mod (i : Nat) : ConserveAt c (i % c.len) ↔ ConserveAt c i := by
  simp only [ConserveAt, ph_mod]

/-- `Conserve` is decided on the phases `i < len`. -/
theorem conserve_of_lt (h0 : ∀ i, i < c.len → ConserveAt c i) (hlen : 0 < c.len) : Conserve c :=
  fun i => (conserveAt_mod c i).1 (h0 (i % c.len) (Nat.mod_lt _ hlen))

/-- The index convention of `Uncoupled`: phase `i`'s update is read off the block of phase `i + 1`. -/
theorem conserve_succ_iff (hlen : 0 < c.len) :
    Conserve c ↔ ∀ i j, j < c.k → j ≠ (c.ph (i + 1)).drv → (c.ph (i + 1)).wrAt j = (c.ph (i + 1)).rdAt j := by
  constructor
  · intro hco i j hj hd; exact hco (i + 1) j hj hd
  · intro h i j hj hd
    have e : i + (c.len - 1) + 1 = i + c.len := by omega
    have := h (i + (c.len - 1)) j hj
    rw [e, ph_add_len] at this
    exact this hd

/-! ## Conservation and coupling -/

/-- **Conservation gives no coupling**, with no hypothesis on `c`: `CoupledAt i j` asserts `j ≠ drv'` and a gain
`1 ≤ wr' j - rd' j`, which conservation forbids. -/
theorem uncoupled_of_conserve (hco : Conserve c) : c.Uncoupled := by
  intro i j hj ⟨hd, _, hw, _⟩
  have e := hco (i + 1) j hj hd
  simp only [wgt] at hw
  rw [e, Nat.sub_self] at hw
  exact absurd hw (Nat.not_succ_le_zero 0)

/-- **No coupling gives conservation** when every slot is visible: `coupledAt_iff` turns `¬ CoupledAt` into
`wr' ≤ rd'`, and the phase test gives `rd' ≤ wr'` off the driver. -/
theorem conserve_of_uncoupled (h : ∀ i, c.PhaseOk i) (hv : c.Visible) (hu : c.Uncoupled) (hlen : 0 < c.len) :
    Conserve c := by
  rw [conserve_succ_iff c hlen]
  intro i j hj hd
  have hd1 : (c.ph (i + 1)).drv < c.k := (h (i + 1)).1
  have hle : (c.ph (i + 1)).rdAt j ≤ (c.ph (i + 1)).wrAt j := (h (i + 1)).2.2.2.2.1 j hj hd
  have hn := hu i j hj
  rw [OrbitImage.VarLaw.coupledAt_iff c h i j hj (hv (i + 1) j hj).1 (hv (i + 1) _ hd1).1
    (hv (i + 1) j hj).2.1 (hv (i + 1) _ hd1).2.1] at hn
  have hge : (c.ph (i + 1)).wrAt j ≤ (c.ph (i + 1)).rdAt j := by
    by_cases hw : 1 ≤ (c.ph (i + 1)).wrAt j - (c.ph (i + 1)).rdAt j
    · exact absurd ⟨hd, hw⟩ hn
    · omega
  exact Nat.le_antisymm hge hle

/-- **The bridge**: for a checked `Visible` certificate, `Uncoupled` is exactly layer conservation. -/
theorem conserve_iff {t : Term} (hc : check c t = true) (hv : c.Visible) : c.Uncoupled ↔ Conserve c :=
  ⟨fun hu => conserve_of_uncoupled c (c.phaseOk_all hc) hv hu (len_pos hc), uncoupled_of_conserve c⟩

/-- For a checked `Visible` certificate, `NoGenuine` gives conservation (`uncoupled_of_noGenuine`). -/
theorem conserve_of_noGenuine {t : Term} (hc : check c t = true) (hv : c.Visible) (hg : c.NoGenuine) :
    Conserve c :=
  (conserve_iff c hc hv).1 (c.uncoupled_of_noGenuine (c.phaseOk_all hc) hg hv)

/-- For a checked `Visible` certificate, `¬ GenuineCoupled c t` gives conservation. -/
theorem conserve_of_not_genuine {t : Term} (hc : check c t = true) (hv : c.Visible)
    (hg : ¬ GenuineCoupled c t) : Conserve c :=
  conserve_of_noGenuine c hc hv (fun i j hj hga => hg ⟨hc, i, j, hj, hga⟩)

/-! ## The twin at every phase, and at every gain -/

/-- **The driver has a twin**: in a checked `Visible` certificate, every phase `i` has a slot `h ≠ drv i`,
`h < k`, mentioned by its template, with the driver's context and base. -/
theorem driver_twin {t : Term} (hc : check c t = true) (hv : c.Visible) (i : Nat) :
    ∃ h, h < c.k ∧ h ≠ (c.ph i).drv ∧ occ h (c.ph i).top = true ∧
      c.cx h = c.cx (c.ph i).drv ∧ c.bs h = c.bs (c.ph i).drv := by
  have hd : (c.ph i).drv < c.k := (c.phaseOk_all hc i).1
  have hl : Live c i (c.ph i).drv := ⟨hd, (hv i _ hd).1, (hv i _ hd).2.1⟩
  obtain ⟨h, ⟨a, b, _⟩, d, e1, e2⟩ := twin c hc i _ hl
  exact ⟨h, a, d, b, e1, e2⟩

/-- **A gain is a genuine coupling, and the next driver has a twin.**  In a checked `Visible` certificate, if
the block of phase `i + 1` writes back more layers of a non-driver slot `j < k` than it reads, then `(i, j)` is
`GenuineCoupledAt`, and the next driver `drv'` has a twin `h ≠ drv'` mentioned by the next template, with the
context and base of `drv'`; if `j`'s context differs from the driver's, `h` is a third slot (`h ≠ j`). -/
theorem twin_at_gain {t : Term} (hc : check c t = true) (hv : c.Visible) (i j : Nat) (hj : j < c.k)
    (hd : j ≠ (c.ph (i + 1)).drv) (hw : (c.ph (i + 1)).rdAt j < (c.ph (i + 1)).wrAt j) :
    GenuineCoupledAt c i j ∧
    ∃ h, h < c.k ∧ h ≠ (c.ph (i + 1)).drv ∧ occ h (c.ph (i + 1)).top = true ∧
      c.cx h = c.cx (c.ph (i + 1)).drv ∧ c.bs h = c.bs (c.ph (i + 1)).drv ∧
      (c.cx j ≠ c.cx (c.ph (i + 1)).drv → h ≠ j) := by
  have hd1 : (c.ph (i + 1)).drv < c.k := (c.phaseOk_all hc (i + 1)).1
  refine ⟨(genuineCoupledAt_iff c hc i j hj).2 ⟨hd, by omega, (hv (i + 1) j hj).1, (hv (i + 1) j hj).2,
    (hv (i + 1) _ hd1).1, (hv (i + 1) _ hd1).2⟩, ?_⟩
  obtain ⟨h, a, d, b, e1, e2⟩ := driver_twin c hc hv (i + 1)
  refine ⟨h, a, d, b, e1, e2, fun hne hhj => ?_⟩
  subst hhj; exact hne e1

/-! ## The degree theorem under conservation (thin wrappers over `OrbitJordan`) -/

/-- **Degree one under conservation**: every slot is bounded by an affine function of the phase number. -/
theorem degree_one_of_conserve {t : Term} (hc : check c t = true) (hco : Conserve c) (j : Nat) (hj : j < c.k) :
    ∃ a b, ∀ r, c.nAt r j ≤ a + b * r :=
  c.degree_one_K hc (uncoupled_of_conserve c hco) j hj

/-- **Counters affine on every residue class under conservation**: from cycle `k + 1` on, `m` periods add
`m · driftAt ℓ i j`. -/
theorem nAt_per_of_conserve (h : ∀ i, c.PhaseOk i) (hco : Conserve c) {ℓ : Nat} (hp : c.IsPeriod ℓ) (i j : Nat)
    (hj : j < c.k) (q : Nat) (hq : c.k + 1 ≤ q) (m : Nat) :
    c.nAt ((q + m * ℓ) * c.len + i) j = c.nAt (q * c.len + i) j + m * c.driftAt ℓ i j :=
  c.nAt_res_pow h (uncoupled_of_conserve c hco) hp i j hj q hq m

/-- **Quadratic time under conservation.** -/
theorem time_quadratic_of_conserve {t : Term} (hc : check c t = true) (hco : Conserve c) :
    ∃ a b, ∀ r, c.steps r ≤ a + b * r + b * (r * r) :=
  c.time_quadratic_K hc (uncoupled_of_conserve c hco)

/-- **Constant second difference of the step count under conservation**, from cycle `k + 1` on. -/
theorem steps_second_diff_of_conserve (h : ∀ i, c.PhaseOk i) (hco : Conserve c) {ℓ : Nat} (hp : c.IsPeriod ℓ)
    (q : Nat) (hq : c.k + 1 ≤ q) :
    c.steps ((q + 2 * ℓ) * c.len) + c.steps (q * c.len) = 2 * c.steps ((q + ℓ) * c.len) + ℓ * c.Dk ℓ :=
  c.steps_second_diff_K h (uncoupled_of_conserve c hco) hp q hq

/-- **The degree theorem under conservation** (`OrbitJordan.degree_eq_jordan`): eventually periodic cycle map,
degree-one counters, degree-two time. -/
theorem degree_of_conserve {t : Term} (hc : check c t = true) (hco : Conserve c) :
    (∃ ℓ, 0 < ℓ ∧ ∀ j, j < c.k → ∀ q, c.k + 1 ≤ q → (c.cyc.pow (q + ℓ)).src j = (c.cyc.pow q).src j) ∧
    (∀ j, j < c.k → OrbitImage.Degree1 (fun r => c.nAt r j)) ∧
    (∃ a b, ∀ r, c.steps r ≤ a + b * r + b * (r * r)) :=
  c.degree_eq_jordan hc (uncoupled_of_conserve c hco)

/-! ## The conserving classes of `OrbitCouple` -/

/-- A `HeadSy` certificate with every phase passing its tests conserves layers (under `Visible`)
(`OrbitCouple.headSyAt_wr_eq_rd`). -/
theorem conserve_of_headSy (h : ∀ i, c.PhaseOk i) (hv : c.Visible) (hH : HeadSy c) : Conserve c :=
  fun i j hj hd => headSyAt_wr_eq_rd c i (h i) (hH i) j hj hd (hv i j hj).1 (hv i j hj).2

/-- A `HeadSS` certificate with every phase passing its tests conserves layers (under `Visible`)
(`OrbitCouple.headSSAt_wr_eq_rd`). -/
theorem conserve_of_headSS (h : ∀ i, c.PhaseOk i) (hv : c.Visible) (hH : HeadSS c) : Conserve c :=
  fun i j hj hd => headSSAt_wr_eq_rd c i (h i) (hH i) j hj hd (hv i j hj).1 (hv i j hj).2

/-- A checked `Visible` `Breed3` certificate conserves layers (through `OrbitCouple.breed3_not_genuine`). -/
theorem conserve_of_breed3 {t : Term} (hc : check c t = true) (hv : c.Visible) (hB : Breed3 c) : Conserve c :=
  conserve_of_not_genuine c hc hv (breed3_not_genuine c t hB)

/-! ## Deciding `Visible` -/

/-- `t` is an application. -/
def isApp : Tm → Bool
  | .app _ _ => true
  | _ => false

theorem nonDeg_iff (ctx : Tm) : NonDeg ctx ↔ hasVar ctx = true ∧ isApp ctx = true := by
  constructor
  · intro ⟨h, f, a, e⟩; subst e; exact ⟨h, rfl⟩
  · intro ⟨h, ha⟩
    refine ⟨h, ?_⟩
    cases ctx with
    | app f a => exact ⟨f, a, rfl⟩
    | x _ => cases ha
    | S => cases ha
    | K => cases ha
    | I => cases ha

instance instDecNonDeg (ctx : Tm) : Decidable (NonDeg ctx) :=
  decidable_of_iff _ (nonDeg_iff ctx).symm

/-- `Visible` is decided on the phases `i < len`. -/
theorem visible_of_lt (h0 : ∀ i, i < c.len → ∀ j, j < c.k → occ j (c.ph i).top = true ∧ NonDeg (c.cx j))
    (hlen : 0 < c.len) : c.Visible := by
  intro i j hj
  have := h0 (i % c.len) (Nat.mod_lt _ hlen) j hj
  rw [ph_mod] at this
  exact this

/-! ## Instances -/

section Inst
open OrbitImage.Genuine (c15p p15 c15p_ph check15p)

theorem conserve15 : Conserve Ex15.c15 := conserve_of_lt Ex15.c15 (by decide) (by decide)
theorem conserve39 : Conserve Ex39.c39 := conserve_of_lt Ex39.c39 (by decide) (by decide)
theorem conserve21 : Conserve (ofMulti Ex21.c21) := conserve_of_lt (ofMulti Ex21.c21) (by decide) (by decide)

theorem visible15 : Ex15.c15.Visible := visible_of_lt Ex15.c15 (by decide) (by decide)
theorem visible39 : Ex39.c39.Visible := visible_of_lt Ex39.c39 (by decide) (by decide)
theorem visible21 : (ofMulti Ex21.c21).Visible := visible_of_lt (ofMulti Ex21.c21) (by decide) (by decide)

/-- The three instances: checked, visible, conserving, hence uncoupled by `uncoupled_of_conserve`. -/
theorem instances_conserve :
    (Ex15.c15.Visible ∧ Conserve Ex15.c15 ∧ Ex15.c15.Uncoupled) ∧
    (Ex39.c39.Visible ∧ Conserve Ex39.c39 ∧ Ex39.c39.Uncoupled) ∧
    ((ofMulti Ex21.c21).Visible ∧ Conserve (ofMulti Ex21.c21) ∧ (ofMulti Ex21.c21).Uncoupled) :=
  ⟨⟨visible15, conserve15, uncoupled_of_conserve Ex15.c15 conserve15⟩,
   ⟨visible39, conserve39, uncoupled_of_conserve Ex39.c39 conserve39⟩,
   ⟨visible21, conserve21, uncoupled_of_conserve (ofMulti Ex21.c21) conserve21⟩⟩

/-- **The phantom is not visible**: its slot 2 occurs in no template. -/
theorem phantom_not_visible : ¬ c15p.Visible := by
  intro hv
  have h := (hv 0 2 (by decide)).1
  rw [c15p_ph] at h
  exact absurd h (by decide)

/-- **The phantom does not conserve**: its block writes one layer of slot 2 and reads none. -/
theorem phantom_not_conserve : ¬ Conserve c15p := by
  intro hco
  have h := hco 0 2 (by decide) (by rw [c15p_ph]; decide)
  rw [c15p_ph] at h
  exact absurd h (by decide)

/-- The phantom is checked (for `t15`), not `Visible`, not `Conserve`, and not `Uncoupled`.  So without `Visible`,
a checked certificate need not conserve layers.  This is not a counterexample to `conserve_iff` without `Visible`:
`Uncoupled ↔ Conserve` holds for the phantom, both sides being false. -/
theorem phantom_witness : check c15p Ex15.t15 = true ∧ ¬ c15p.Visible ∧ ¬ Conserve c15p ∧ ¬ c15p.Uncoupled :=
  ⟨check15p, phantom_not_visible, phantom_not_conserve, OrbitJordan.Phantom.phantom_not_uncoupled⟩

end Inst

end Conserve
