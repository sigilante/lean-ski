import Ski.Conserve
open Term

/-!
# B1Spec: the interface of a genuinely coupled, doubling certificate (blueprint B1)

Notes: `notes/P3-ORBIT-ALGEBRA.md` (2026-12-21, goal "GenuineCoupled certificate on a pure-S term", Step (1)).

The blueprint B1 ("doubling transfer") is a one-phase `KCert` with two slots that share ONE context and base: a
driver (slot 0) and an accumulator (slot 1).  Each block reads one layer of the driver and writes one layer onto the
accumulator; the frame copies the accumulator into both slots.  This module states the blueprint as a predicate
`B1` on certificate DATA (no terms) and proves what any checked certificate meeting it gives.

PROVED (from `OrbitImage.Genuine.genuineCoupledAt_iff` and `KCert.not_degree1_of_self`):
* `genuine`: a checked certificate meeting `B1` is `GenuineCoupled` (phase `0`, slot `1`).
* `not_degree1`: if moreover the accumulator starts with at least one layer, its value is not of degree one in
  rounds (the proof, through `not_degree1_of_self`, shows it at least doubles; the theorem states only `¬ Degree1`).
* `visible`, `not_conserve`: a B1 certificate is `Visible` and does not conserve layers (`Conserve.Conserve`).
* `ctx_eq`, `base_eq` are also forced by `check` (the frame clause at slot 0 with `src 0 = 1`); kept for convenience.

WHAT THIS IS NOT.  No certificate meeting `B1` is built here, and none is known; whether one exists is the open
goal (components K1 block, K2 frame, K3 transient in the notes).  `B1` constrains certificate DATA only: it says
nothing about the template shape (the notes use `top = G x0 x1 x2`, `G` closed) and nothing about purity (`Tm` and
`check` admit `K`, `I`); "on a pure-S term" is a separate requirement.  By `visible` and `not_conserve`, a checked B1
certificate would refute the open conjecture that every checked visible `KCert` conserves layers (S43, Goal J).  The proved
conservation laws that assume a driver-headed template (BlockShape, GainTwin, HeadSy, LawTwo, BadWindow,
CBlockLaw2) do not apply to B1 when its template is not driver-headed (Wizard review, 2026-12-21).  Nothing about
universality.
-/

namespace B1Spec
open MultiCounter OrbitImage
open OrbitImage.VarLaw (occ)
open OrbitImage.Genuine

/-- **Blueprint B1** on certificate data. -/
structure B1 (c : KCert) : Prop where
  two : c.ctxs.length = 2
  ctx_eq : c.cx 1 = c.cx 0
  base_eq : c.bs 1 = c.bs 0
  one : c.phases.length = 1
  drv : (c.ph 0).drv = 0
  rd1 : (c.ph 0).rdAt 1 = 0
  wr1 : (c.ph 0).wrAt 1 = 1
  src0 : (c.ph 0).srcAt 0 = 1
  src1 : (c.ph 0).srcAt 1 = 1
  occ0 : occ 0 (c.ph 0).top = true
  occ1 : occ 1 (c.ph 0).top = true
  nondeg : NonDeg (c.cx 0)

/-- With one phase, every phase index names phase `0`. -/
theorem ph_all {c : KCert} (h : B1 c) (i : Nat) : c.ph i = c.ph 0 := by
  simp only [KCert.ph, KCert.len, h.one, Nat.mod_one]

/-- **A checked B1 certificate is genuinely coupled** (phase `0`, slot `1`). -/
theorem genuine {c : KCert} {t : Term} (h : B1 c) (hc : check c t = true) : GenuineCoupled c t := by
  have hk : 1 < c.k := by simp only [KCert.k, h.two]; decide
  refine ⟨hc, 0, 1, hk, (genuineCoupledAt_iff c hc 0 1 hk).2 ?_⟩
  rw [ph_all h (0 + 1), h.drv]
  refine ⟨by decide, ?_, h.occ1, h.ctx_eq ▸ h.nondeg, h.occ0, h.nondeg⟩
  rw [h.wr1, h.rd1]; decide

/-- **A checked B1 certificate is not of degree one** (the accumulator slot). -/
theorem not_degree1 {c : KCert} {t : Term} (h : B1 c) (hc : check c t = true) (h0 : 1 ≤ c.nAt 0 1) :
    ¬ Degree1 (fun r => c.nAt r 1) := by
  have hk : 1 < c.k := by simp only [KCert.k, h.two]; decide
  refine c.not_degree1_of_self (c.phaseOk_all hc) 1 hk ?_ ?_ ?_ ?_ h0
  · intro r; rw [ph_all h r, h.drv]; decide
  · intro r; rw [ph_all h r, h.src1]
  · intro r; rw [ph_all h (r + 1), h.drv, ph_all h r, h.src0]
  · intro r; simp only [KCert.wgt, ph_all h (r + 1), h.wr1, h.rd1]; decide

/-- A B1 certificate is `Visible`: both slots occur in the (only) template and have a non-degenerate context. -/
theorem visible {c : KCert} (h : B1 c) : c.Visible := by
  intro i j hj
  have hj2 : j < 2 := by simpa only [KCert.k, h.two] using hj
  rw [ph_all h i]
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact ⟨h.occ0, h.nondeg⟩
  · exact ⟨h.occ1, h.ctx_eq ▸ h.nondeg⟩

/-- A B1 certificate does not conserve layers: its block writes one more layer of slot `1` than it reads. -/
theorem not_conserve {c : KCert} (h : B1 c) : ¬ Conserve.Conserve c := fun hc => by
  have hk : 1 < c.k := by simp only [KCert.k, h.two]; decide
  have e := hc 0 1 hk (by rw [h.drv]; decide)
  rw [h.wr1, h.rd1] at e
  exact absurd e (by decide)

end B1Spec
