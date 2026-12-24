import Ski.FireSubgrammar

/-!
# Parametric `Aperiodic3` Shielding (`shieldBomb`) & `t13` Two-Parameter `XNOR` Breakout (`6(k+m)+16`)

Resolves both sides of the sub-grammar completeness vs. counter-breakout fork beyond
`Ski.FireSubgrammar` (#201):

1. **Parametric Shielding Refutes `GEven2Frozen` Completeness for 3-State `Aperiodic3` (`ap3Aut`, Target `2`)**:
   * `shield (u : Term) := S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ u)`:
     for **EVERY** `PureS u` with `ap3Aut.eval u = ⟨1, _⟩` — including a 1-step `ap3 = 2`-firing
     bomb `uBomb := S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ S)` — `shield u` runs a genuinely **non-periodic**
     triangular-period (`4k + 12`) counting loop `shA u k` that shields `u` from ever reaching
     head position and pushes only `ap3 = 1` identity terms into the frozen suffix `L`:
     - `shield_ap3_eternal`: `Eternal ap3Aut.obs ⟨2, by decide⟩ (shield u)`
     - `uBomb_fires_one`: `ap3Aut.obs (orb 1 uBomb) = ⟨2, by decide⟩`
     - `shieldBomb_fold`: `fold shieldBomb = 36` (16 leaves)
     - `shieldBomb_not_cert_gEvenAut2`: `¬ Cert ap3Aut ⟨2, by decide⟩ gEvenAut2 shieldBomb`
       (and `shieldBomb_not_gEven2Frozen_0`: `¬ GEven2Frozen shieldBomb`) — formally refuting
       completeness of `gEvenAut2` for `ap3Aut` target `2`!

2. **Two-Parameter `t13` Counter Breakout & Exact Linear-Delay `XNOR` Firing (`6(k + m) + 16`)**:
   * `D : Nat → Term` (`D 0 = S ⬝ S ⬝ S`, `D (m + 1) = S ⬝ S ⬝ D m`) and
     `breakout (k m : Nat) := C k ⬝ D m ⬝ (S ⬝ S ⬝ S)` (pure closed `S`, `fold = 36`):
     using the exact same `C k` counter from `t13` (`Ski.FireSubgrammar`), replacing the base
     of the second tower from `C 0 = S(SS)(SS)` (which is eternal for `XNOR = true`) to
     `D 0 = S ⬝ S ⬝ S` causes the machine to count down `k` and then `m` at 6 steps per tick
     while staying `leaves % 2 = 1` (ODD) the entire time, and then **break out and fire
     2-state `XNOR = true` (even leaves) at EXACT step `6 * (k + m) + 16`**:
     - `breakout_fold`: `fold (breakout k m) = 36`
     - `breakout_odd_before`: `∀ j < 6 * (k + m) + 16, leaves (orb j (breakout k m)) % 2 = 1`
     - `breakout_fires_exact`: `leaves (orb (6 * (k + m) + 16) (breakout k m)) % 2 = 0`
     - `no_bounded_step_xnor_bot`: no bounded-step (`≤ N`) simulation can decide
       `Fire xnorAut.obs true` on `fold = 36` closed pure-`S` terms.
-/

namespace FireCertComplete

open Term HnfS HnfSound Univwild FireSemidec FireDecidable FireUnbounded FireTwoState
open FireTwoStateComplete FireGlobal FireNonCollapsing FireSubgrammar
open HeadRec (apps apps_snoc steps_apps)
open ParityStack (Hd)

/-! ## Section 1: Parametric `Aperiodic3` Shielding & Refutation of `GEven2Frozen` Completeness -/

/-- `ap3Aut.eval` on `apps g L` when every `w ∈ L` evaluates to the identity state `1`. -/
theorem ap3_apps_ones : ∀ (L : List Term) {g : Term},
    (∀ w ∈ L, ap3Aut.eval w = ⟨1, by decide⟩) →
    ap3Aut.eval (apps g L) = ap3Aut.eval g := by
  intro L
  induction L with
  | nil => intro _ _; rfl
  | cons w L ih =>
    intro g hL
    have hw : ap3Aut.eval w = ⟨1, by decide⟩ := hL w (List.mem_cons_self ..)
    have htl : ∀ z ∈ L, ap3Aut.eval z = ⟨1, by decide⟩ :=
      fun z hz => hL z (List.mem_cons_of_mem w hz)
    have hstep : ap3Aut.eval (g ⬝ w) = ap3Aut.eval g := by
      show ap3Aut.app (ap3Aut.eval g) (ap3Aut.eval w) = ap3Aut.eval g
      rw [hw]; rfl
    exact (ih htl).trans hstep

/-- Helper: `ap3Aut.eval (a ⬝ b) = 1` whenever `ap3Aut.eval a = 1` and `ap3Aut.eval b = 1`. -/
theorem ap3_app_11 {a b : Term}
    (ha : ap3Aut.eval a = ⟨1, by decide⟩) (hb : ap3Aut.eval b = ⟨1, by decide⟩) :
    ap3Aut.eval (a ⬝ b) = ⟨1, by decide⟩ := by
  show ap3Aut.app (ap3Aut.eval a) (ap3Aut.eval b) = ⟨1, by decide⟩
  rw [ha, hb]; rfl

/-- Helper: `ap3Aut.eval (S ⬝ a) = 0` whenever `ap3Aut.eval a = 1`. -/
theorem ap3_S_1 {a : Term} (ha : ap3Aut.eval a = ⟨1, by decide⟩) :
    ap3Aut.eval (S ⬝ a) = ⟨0, by decide⟩ := by
  show ap3Aut.app ⟨0, by decide⟩ (ap3Aut.eval a) = ⟨0, by decide⟩
  rw [ha]; rfl

/-- Helper: `ap3Aut.eval (S ⬝ a ⬝ b) = 0` whenever `ap3Aut.eval a = 1` and `ap3Aut.eval b = 1`. -/
theorem ap3_S_11 {a b : Term}
    (ha : ap3Aut.eval a = ⟨1, by decide⟩) (hb : ap3Aut.eval b = ⟨1, by decide⟩) :
    ap3Aut.eval (S ⬝ a ⬝ b) = ⟨0, by decide⟩ := by
  show ap3Aut.app (ap3Aut.eval (S ⬝ a)) (ap3Aut.eval b) = ⟨0, by decide⟩
  rw [ap3_S_1 ha, hb]; rfl

/-- Helper: `ap3Aut.eval (S ⬝ a ⬝ b ⬝ c) = 0` whenever `a, b, c` all have `ap3 = 1`. -/
theorem ap3_S_111 {a b c : Term}
    (ha : ap3Aut.eval a = ⟨1, by decide⟩) (hb : ap3Aut.eval b = ⟨1, by decide⟩)
    (hc : ap3Aut.eval c = ⟨1, by decide⟩) :
    ap3Aut.eval (S ⬝ a ⬝ b ⬝ c) = ⟨0, by decide⟩ := by
  show ap3Aut.app (ap3Aut.eval (S ⬝ a ⬝ b)) (ap3Aut.eval c) = ⟨0, by decide⟩
  rw [ap3_S_11 ha hb, hc]; rfl

/-- Parametric shielding components for any `PureS u` with `ap3Aut.eval u = 1`. -/
def shY (u : Term) : Term := S ⬝ S ⬝ u
def shX (u : Term) : Term := S ⬝ S ⬝ (S ⬝ S) ⬝ shY u

def shA (u : Term) : Nat → Term
  | 0 => S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ shY u
  | k + 1 => S ⬝ S ⬝ shY u ⬝ shA u k

/-- The parametric shielding envelope `shield u := SS(SS)(SS(SS))(SS u)`. -/
def shield (u : Term) : Term :=
  S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ shY u

theorem shY_pure {u : Term} (hu : PureS u) : PureS (shY u) :=
  .app (.app .S .S) hu

theorem shY_ap3 {u : Term} (hu : ap3Aut.eval u = ⟨1, by decide⟩) :
    ap3Aut.eval (shY u) = ⟨1, by decide⟩ :=
  ap3_app_11 (by decide) hu

theorem shX_pure {u : Term} (hu : PureS u) : PureS (shX u) :=
  .app (.app (.app .S .S) (.app .S .S)) (shY_pure hu)

theorem shX_ap3 {u : Term} (hu : ap3Aut.eval u = ⟨1, by decide⟩) :
    ap3Aut.eval (shX u) = ⟨1, by decide⟩ :=
  ap3_app_11 (by decide) (shY_ap3 hu)

theorem shA_pure {u : Term} (hu : PureS u) : ∀ k, PureS (shA u k)
  | 0 => .app (.app (.app .S .S) (.app (.app .S .S) (.app .S .S))) (shY_pure hu)
  | k + 1 => .app (.app (.app .S .S) (shY_pure hu)) (shA_pure hu k)

theorem shA_ap3 {u : Term} (hu : ap3Aut.eval u = ⟨1, by decide⟩) :
    ∀ k, ap3Aut.eval (shA u k) = ⟨1, by decide⟩
  | 0 => ap3_app_11 (by decide) (shY_ap3 hu)
  | k + 1 => ap3_app_11 (ap3_app_11 (by decide) (shY_ap3 hu)) (shA_ap3 hu k)

theorem shield_pure {u : Term} (hu : PureS u) : PureS (shield u) :=
  .app (.app (.app (.app .S .S) (.app .S .S)) (.app (.app .S .S) (.app .S .S))) (shY_pure hu)

theorem gEvenAut2_app_err_left {a b : Term} (ha : (gEvenAut2.eval a).val = 3) :
    (gEvenAut2.eval (a ⬝ b)).val = 3 := by
  change (if (gEvenAut2.eval a).val = 0 ∧ (gEvenAut2.eval b).val = 0 then (⟨1, by decide⟩ : Fin 4)
          else if (gEvenAut2.eval a).val = 1 ∧ (gEvenAut2.eval b).val = 1 then ⟨1, by decide⟩
          else if (gEvenAut2.eval a).val = 0 ∧ (gEvenAut2.eval b).val = 2 then ⟨1, by decide⟩
          else if (gEvenAut2.eval a).val = 0 ∧ (gEvenAut2.eval b).val = 1 then ⟨2, by decide⟩
          else if (gEvenAut2.eval a).val = 2 ∧ (gEvenAut2.eval b).val = 1 then ⟨2, by decide⟩
          else ⟨3, by decide⟩).val = 3
  rw [ha]; simp; rfl

theorem gEvenAut2_app_err_right {a b : Term} (hb : (gEvenAut2.eval b).val = 3) :
    (gEvenAut2.eval (a ⬝ b)).val = 3 := by
  change (if (gEvenAut2.eval a).val = 0 ∧ (gEvenAut2.eval b).val = 0 then (⟨1, by decide⟩ : Fin 4)
          else if (gEvenAut2.eval a).val = 1 ∧ (gEvenAut2.eval b).val = 1 then ⟨1, by decide⟩
          else if (gEvenAut2.eval a).val = 0 ∧ (gEvenAut2.eval b).val = 2 then ⟨1, by decide⟩
          else if (gEvenAut2.eval a).val = 0 ∧ (gEvenAut2.eval b).val = 1 then ⟨2, by decide⟩
          else if (gEvenAut2.eval a).val = 2 ∧ (gEvenAut2.eval b).val = 1 then ⟨2, by decide⟩
          else ⟨3, by decide⟩).val = 3
  rw [hb]; simp; rfl

theorem gEvenAut2_apps_err : ∀ (L : List Term) {g : Term},
    (gEvenAut2.eval g).val = 3 → (gEvenAut2.eval (apps g L)).val = 3 := by
  intro L
  induction L with
  | nil => intro _ h; exact h
  | cons w L ih => intro g hg; exact ih (gEvenAut2_app_err_left hg)

theorem shY_err {u : Term} (hu : (gEvenAut2.eval u).val = 3) :
    (gEvenAut2.eval (shY u)).val = 3 :=
  gEvenAut2_app_err_right hu

theorem shX_err {u : Term} (hu : (gEvenAut2.eval u).val = 3) :
    (gEvenAut2.eval (shX u)).val = 3 :=
  gEvenAut2_app_err_right (shY_err hu)

theorem shA_err {u : Term} (hu : (gEvenAut2.eval u).val = 3) :
    ∀ k, (gEvenAut2.eval (shA u k)).val = 3
  | 0 => gEvenAut2_app_err_right (shY_err hu)
  | k + 1 => gEvenAut2_app_err_right (shA_err hu k)

/-- Phase 1 (2 steps): `shA u (k + 1) ⬝ Z →² shA u k ⬝ Z ⬝ (shY u ⬝ shA u k ⬝ Z)`. -/
theorem shield_phase_A_succ {u Z : Term} {k : Nat} {L : List Term}
    (hu1 : ap3Aut.eval u = ⟨1, by decide⟩) (hZ1 : ap3Aut.eval Z = ⟨1, by decide⟩)
    (hL1 : ∀ w ∈ L, ap3Aut.eval w = ⟨1, by decide⟩)
    (hp : PureS (apps (shA u (k + 1) ⬝ Z) L)) :
    let w := shY u ⬝ shA u k ⬝ Z
    orb 2 (apps (shA u (k + 1) ⬝ Z) L) = apps (shA u k ⬝ Z) (w :: L) ∧
    (∀ z ∈ (w :: L), ap3Aut.eval z = ⟨1, by decide⟩) ∧
    (∀ j, j ≤ 2 → ap3Aut.eval (orb j (apps (shA u (k + 1) ⬝ Z) L)) ≠ ⟨2, by decide⟩) ∧
    ((gEvenAut2.eval u).val = 3 →
      ∀ j, j ≤ 2 → (gEvenAut2.eval (orb j (apps (shA u (k + 1) ⬝ Z) L))).val = 3) := by
  intro w
  have e1 : orb 1 (apps (shA u (k + 1) ⬝ Z) L) =
            apps (S ⬝ shA u k ⬝ (shY u ⬝ shA u k) ⬝ Z) L := orb_one_S_apps (L := Z :: L) hp
  have hp1 : PureS (apps (S ⬝ shA u k ⬝ (shY u ⬝ shA u k) ⬝ Z) L) := e1 ▸ orb_pure hp 1
  have e2 : orb 1 (apps (S ⬝ shA u k ⬝ (shY u ⬝ shA u k) ⬝ Z) L) =
            apps (shA u k ⬝ Z ⬝ w) L := orb_one_S_apps (L := L) hp1
  have o2 : orb 2 (apps (shA u (k + 1) ⬝ Z) L) = apps (shA u k ⬝ Z) (w :: L) := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add, e1, e2]; rfl
  have hw1 : ap3Aut.eval w = ⟨1, by decide⟩ :=
    ap3_app_11 (ap3_app_11 (shY_ap3 hu1) (shA_ap3 hu1 k)) hZ1
  have hL' : ∀ z ∈ (w :: L), ap3Aut.eval z = ⟨1, by decide⟩ := by
    intro z hz; rcases List.mem_cons.mp hz with rfl | h; exact hw1; exact hL1 z h
  refine ⟨o2, hL', fun j hj => ?_, fun hu3 j hj => ?_⟩
  · match j with
    | 0 =>
      rw [orb, ap3_apps_ones L hL1, ap3_app_11 (shA_ap3 hu1 (k + 1)) hZ1]; decide
    | 1 =>
      rw [e1, ap3_apps_ones L hL1, ap3_S_111 (shA_ap3 hu1 k) (ap3_app_11 (shY_ap3 hu1) (shA_ap3 hu1 k)) hZ1]
      decide
    | 2 =>
      rw [o2, ap3_apps_ones (w :: L) hL', ap3_app_11 (shA_ap3 hu1 k) hZ1]; decide
    | j' + 3 => exfalso; omega
  · match j with
    | 0 => exact gEvenAut2_apps_err L (gEvenAut2_app_err_left (shA_err hu3 (k + 1)))
    | 1 => rw [e1]; exact gEvenAut2_apps_err L (gEvenAut2_app_err_left (gEvenAut2_app_err_left (gEvenAut2_app_err_right (shA_err hu3 k))))
    | 2 => rw [o2]; exact gEvenAut2_apps_err (w :: L) (gEvenAut2_app_err_left (shA_err hu3 k))
    | j' + 3 => exfalso; omega

/-- Phase 2 (2 steps): `shA u 0 ⬝ Z →² shY u ⬝ Z ⬝ (shX u ⬝ Z)`. -/
theorem shield_phase_A_zero {u Z : Term} {L : List Term}
    (hu1 : ap3Aut.eval u = ⟨1, by decide⟩) (hZ1 : ap3Aut.eval Z = ⟨1, by decide⟩)
    (hL1 : ∀ w ∈ L, ap3Aut.eval w = ⟨1, by decide⟩)
    (hp : PureS (apps (shA u 0 ⬝ Z) L)) :
    orb 2 (apps (shA u 0 ⬝ Z) L) = apps (shY u ⬝ Z ⬝ (shX u ⬝ Z)) L ∧
    (∀ j, j ≤ 2 → ap3Aut.eval (orb j (apps (shA u 0 ⬝ Z) L)) ≠ ⟨2, by decide⟩) ∧
    ((gEvenAut2.eval u).val = 3 →
      ∀ j, j ≤ 2 → (gEvenAut2.eval (orb j (apps (shA u 0 ⬝ Z) L))).val = 3) := by
  have e1 : orb 1 (apps (shA u 0 ⬝ Z) L) =
            apps (S ⬝ shY u ⬝ shX u ⬝ Z) L := orb_one_S_apps (L := Z :: L) hp
  have hp1 : PureS (apps (S ⬝ shY u ⬝ shX u ⬝ Z) L) := e1 ▸ orb_pure hp 1
  have e2 : orb 1 (apps (S ⬝ shY u ⬝ shX u ⬝ Z) L) =
            apps (shY u ⬝ Z ⬝ (shX u ⬝ Z)) L := orb_one_S_apps (L := L) hp1
  have o2 : orb 2 (apps (shA u 0 ⬝ Z) L) = apps (shY u ⬝ Z ⬝ (shX u ⬝ Z)) L := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add, e1, e2]
  refine ⟨o2, fun j hj => ?_, fun hu3 j hj => ?_⟩
  · match j with
    | 0 =>
      rw [orb, ap3_apps_ones L hL1, ap3_app_11 (shA_ap3 hu1 0) hZ1]; decide
    | 1 =>
      rw [e1, ap3_apps_ones L hL1, ap3_S_111 (shY_ap3 hu1) (shX_ap3 hu1) hZ1]; decide
    | 2 =>
      rw [o2, ap3_apps_ones L hL1, ap3_app_11 (ap3_app_11 (shY_ap3 hu1) hZ1) (ap3_app_11 (shX_ap3 hu1) hZ1)]
      decide
    | j' + 3 => exfalso; omega
  · match j with
    | 0 => exact gEvenAut2_apps_err L (gEvenAut2_app_err_left (shA_err hu3 0))
    | 1 => rw [e1]; exact gEvenAut2_apps_err L (gEvenAut2_app_err_left (gEvenAut2_app_err_left (gEvenAut2_app_err_right (shY_err hu3))))
    | 2 => rw [o2]; exact gEvenAut2_apps_err L (gEvenAut2_app_err_left (gEvenAut2_app_err_left (shY_err hu3)))
    | j' + 3 => exfalso; omega

/-- Phase 3 (2 steps): `shY u ⬝ B ⬝ C →² B ⬝ C ⬝ (u ⬝ B ⬝ C)`. -/
theorem shield_phase_Y {u B C : Term} {L : List Term}
    (hu1 : ap3Aut.eval u = ⟨1, by decide⟩) (hB1 : ap3Aut.eval B = ⟨1, by decide⟩)
    (hC1 : ap3Aut.eval C = ⟨1, by decide⟩)
    (hL1 : ∀ w ∈ L, ap3Aut.eval w = ⟨1, by decide⟩)
    (hp : PureS (apps (shY u ⬝ B ⬝ C) L)) :
    let w := u ⬝ B ⬝ C
    orb 2 (apps (shY u ⬝ B ⬝ C) L) = apps (B ⬝ C) (w :: L) ∧
    (∀ z ∈ (w :: L), ap3Aut.eval z = ⟨1, by decide⟩) ∧
    (∀ j, j ≤ 2 → ap3Aut.eval (orb j (apps (shY u ⬝ B ⬝ C) L)) ≠ ⟨2, by decide⟩) ∧
    ((gEvenAut2.eval u).val = 3 →
      ∀ j, j ≤ 2 → (gEvenAut2.eval (orb j (apps (shY u ⬝ B ⬝ C) L))).val = 3) := by
  intro w
  have e1 : orb 1 (apps (shY u ⬝ B ⬝ C) L) =
            apps (S ⬝ B ⬝ (u ⬝ B) ⬝ C) L := orb_one_S_apps (L := C :: L) hp
  have hp1 : PureS (apps (S ⬝ B ⬝ (u ⬝ B) ⬝ C) L) := e1 ▸ orb_pure hp 1
  have e2 : orb 1 (apps (S ⬝ B ⬝ (u ⬝ B) ⬝ C) L) =
            apps (B ⬝ C ⬝ w) L := orb_one_S_apps (L := L) hp1
  have o2 : orb 2 (apps (shY u ⬝ B ⬝ C) L) = apps (B ⬝ C) (w :: L) := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add, e1, e2]; rfl
  have hw1 : ap3Aut.eval w = ⟨1, by decide⟩ := ap3_app_11 (ap3_app_11 hu1 hB1) hC1
  have hL' : ∀ z ∈ (w :: L), ap3Aut.eval z = ⟨1, by decide⟩ := by
    intro z hz; rcases List.mem_cons.mp hz with rfl | h; exact hw1; exact hL1 z h
  refine ⟨o2, hL', fun j hj => ?_, fun hu3 j hj => ?_⟩
  · match j with
    | 0 =>
      rw [orb, ap3_apps_ones L hL1, ap3_app_11 (ap3_app_11 (shY_ap3 hu1) hB1) hC1]; decide
    | 1 =>
      rw [e1, ap3_apps_ones L hL1, ap3_S_111 hB1 (ap3_app_11 hu1 hB1) hC1]; decide
    | 2 =>
      rw [o2, ap3_apps_ones (w :: L) hL', ap3_app_11 hB1 hC1]; decide
    | j' + 3 => exfalso; omega
  · match j with
    | 0 => exact gEvenAut2_apps_err L (gEvenAut2_app_err_left (gEvenAut2_app_err_left (shY_err hu3)))
    | 1 => rw [e1]; exact gEvenAut2_apps_err L (gEvenAut2_app_err_left (gEvenAut2_app_err_right (gEvenAut2_app_err_left hu3)))
    | 2 => rw [o2]; exact gEvenAut2_apps_err L (gEvenAut2_app_err_right (gEvenAut2_app_err_left (gEvenAut2_app_err_left hu3)))
    | j' + 3 => exfalso; omega

/-- Phase 4 (2 steps): `shX u ⬝ shA u k →² shY u ⬝ shA u k ⬝ shA u (k + 1)`. -/
theorem shield_phase_X {u : Term} {k : Nat} {L : List Term}
    (hu1 : ap3Aut.eval u = ⟨1, by decide⟩)
    (hL1 : ∀ w ∈ L, ap3Aut.eval w = ⟨1, by decide⟩)
    (hp : PureS (apps (shX u ⬝ shA u k) L)) :
    orb 2 (apps (shX u ⬝ shA u k) L) = apps (shY u ⬝ shA u k ⬝ shA u (k + 1)) L ∧
    (∀ j, j ≤ 2 → ap3Aut.eval (orb j (apps (shX u ⬝ shA u k) L)) ≠ ⟨2, by decide⟩) ∧
    ((gEvenAut2.eval u).val = 3 →
      ∀ j, j ≤ 2 → (gEvenAut2.eval (orb j (apps (shX u ⬝ shA u k) L))).val = 3) := by
  have e1 : orb 1 (apps (shX u ⬝ shA u k) L) =
            apps (S ⬝ shY u ⬝ (S ⬝ S ⬝ shY u) ⬝ shA u k) L :=
    orb_one_S_apps (L := shA u k :: L) hp
  have hp1 : PureS (apps (S ⬝ shY u ⬝ (S ⬝ S ⬝ shY u) ⬝ shA u k) L) := e1 ▸ orb_pure hp 1
  have e2 : orb 1 (apps (S ⬝ shY u ⬝ (S ⬝ S ⬝ shY u) ⬝ shA u k) L) =
            apps (shY u ⬝ shA u k ⬝ shA u (k + 1)) L := orb_one_S_apps (L := L) hp1
  have o2 : orb 2 (apps (shX u ⬝ shA u k) L) = apps (shY u ⬝ shA u k ⬝ shA u (k + 1)) L := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add, e1, e2]
  refine ⟨o2, fun j hj => ?_, fun hu3 j hj => ?_⟩
  · match j with
    | 0 =>
      rw [orb, ap3_apps_ones L hL1, ap3_app_11 (shX_ap3 hu1) (shA_ap3 hu1 k)]; decide
    | 1 =>
      rw [e1, ap3_apps_ones L hL1,
          ap3_S_111 (shY_ap3 hu1) (ap3_app_11 (by decide) (shY_ap3 hu1)) (shA_ap3 hu1 k)]
      decide
    | 2 =>
      rw [o2, ap3_apps_ones L hL1,
          ap3_app_11 (ap3_app_11 (shY_ap3 hu1) (shA_ap3 hu1 k)) (shA_ap3 hu1 (k + 1))]
      decide
    | j' + 3 => exfalso; omega
  · match j with
    | 0 => exact gEvenAut2_apps_err L (gEvenAut2_app_err_left (shX_err hu3))
    | 1 => rw [e1]; exact gEvenAut2_apps_err L (gEvenAut2_app_err_left (gEvenAut2_app_err_left (gEvenAut2_app_err_right (shY_err hu3))))
    | 2 => rw [o2]; exact gEvenAut2_apps_err L (gEvenAut2_app_err_left (gEvenAut2_app_err_left (shY_err hu3)))
    | j' + 3 => exfalso; omega

/-- Full countdown `apps (shA u k ⬝ Z) L →^{2k + 2} apps (shY u ⬝ Z ⬝ (shX u ⬝ Z)) L'`
with all intermediate steps avoiding `ap3 = 2`, all new frozen args having `ap3 = 1`,
and `(gEvenAut2.eval u).val = 3` preserved across all steps! -/
theorem shield_countdown {u : Term} (hu1 : ap3Aut.eval u = ⟨1, by decide⟩) :
    ∀ (k : Nat) {Z : Term} {L : List Term},
      ap3Aut.eval Z = ⟨1, by decide⟩ →
      (∀ w ∈ L, ap3Aut.eval w = ⟨1, by decide⟩) →
      PureS (apps (shA u k ⬝ Z) L) →
      ∃ L', orb (2 * k + 2) (apps (shA u k ⬝ Z) L) = apps (shY u ⬝ Z ⬝ (shX u ⬝ Z)) L' ∧
            (∀ w ∈ L', ap3Aut.eval w = ⟨1, by decide⟩) ∧
            (∀ j, j ≤ 2 * k + 2 → ap3Aut.eval (orb j (apps (shA u k ⬝ Z) L)) ≠ ⟨2, by decide⟩) ∧
            ((gEvenAut2.eval u).val = 3 →
              ∀ j, j ≤ 2 * k + 2 → (gEvenAut2.eval (orb j (apps (shA u k ⬝ Z) L))).val = 3) := by
  intro k
  induction k with
  | zero =>
    intro Z L hZ1 hL1 hp
    obtain ⟨o2, hne, herr⟩ := shield_phase_A_zero hu1 hZ1 hL1 hp
    exact ⟨L, o2, hL1, hne, herr⟩
  | succ k ih =>
    intro Z L hZ1 hL1 hp
    obtain ⟨o2, hL1', hne2, herr2⟩ := shield_phase_A_succ hu1 hZ1 hL1 hp
    have hp2 : PureS (apps (shA u k ⬝ Z) (shY u ⬝ shA u k ⬝ Z :: L)) := o2 ▸ orb_pure hp 2
    obtain ⟨L', orec, hL'1, hnerec, herrrec⟩ := ih hZ1 hL1' hp2
    refine ⟨L', ?_, hL'1, fun j hj => ?_, fun hu3 j hj => ?_⟩
    · rw [show 2 * (k + 1) + 2 = 2 + (2 * k + 2) from by omega, orb_add, o2, orec]
    · rcases Nat.lt_or_ge 2 j with hgt | hle
      · rw [show j = 2 + (j - 2) from by omega, orb_add, o2]
        exact hnerec (j - 2) (by omega)
      · exact hne2 j hle
    · rcases Nat.lt_or_ge 2 j with hgt | hle
      · rw [show j = 2 + (j - 2) from by omega, orb_add, o2]
        exact herrrec hu3 (j - 2) (by omega)
      · exact herr2 hu3 j hle

/-- **One full cycle (`4k + 14` steps)** from `apps (shA u k ⬝ shA u (k + 1)) L` to
`apps (shA u (k + 1) ⬝ shA u (k + 2)) L''`. -/
theorem shield_full_cycle {u : Term} (hu1 : ap3Aut.eval u = ⟨1, by decide⟩)
    {k : Nat} {L : List Term}
    (hL1 : ∀ w ∈ L, ap3Aut.eval w = ⟨1, by decide⟩)
    (hp : PureS (apps (shA u k ⬝ shA u (k + 1)) L)) :
    ∃ L', orb (4 * k + 14) (apps (shA u k ⬝ shA u (k + 1)) L) =
          apps (shA u (k + 1) ⬝ shA u (k + 2)) L' ∧
          (∀ w ∈ L', ap3Aut.eval w = ⟨1, by decide⟩) ∧
          (∀ j, j ≤ 4 * k + 14 →
            ap3Aut.eval (orb j (apps (shA u k ⬝ shA u (k + 1)) L)) ≠ ⟨2, by decide⟩) ∧
          ((gEvenAut2.eval u).val = 3 →
            ∀ j, j ≤ 4 * k + 14 →
              (gEvenAut2.eval (orb j (apps (shA u k ⬝ shA u (k + 1)) L))).val = 3) := by
  let A1 := shA u (k + 1)
  let A2 := shA u (k + 2)
  let X1 := shX u ⬝ A1
  have hA1 : ap3Aut.eval A1 = ⟨1, by decide⟩ := shA_ap3 hu1 (k + 1)
  have hA2 : ap3Aut.eval A2 = ⟨1, by decide⟩ := shA_ap3 hu1 (k + 2)
  have hX1 : ap3Aut.eval X1 = ⟨1, by decide⟩ := ap3_app_11 (shX_ap3 hu1) hA1
  obtain ⟨L1, oA, hL1_1, hneA, herrA⟩ := shield_countdown hu1 k hA1 hL1 hp
  have hp1 : PureS (apps (shY u ⬝ A1 ⬝ X1) L1) := oA ▸ orb_pure hp (2 * k + 2)
  obtain ⟨oB, hL1_2, hneB, herrB⟩ := shield_phase_Y hu1 hA1 hX1 hL1_1 hp1
  let L2 := (u ⬝ A1 ⬝ X1) :: L1
  have hp2 : PureS (apps (A1 ⬝ X1) L2) := oB ▸ orb_pure hp1 2
  obtain ⟨L3, oC, hL1_3, hneC, herrC⟩ := shield_countdown hu1 (k + 1) hX1 hL1_2 hp2
  have hp3 : PureS (apps (shY u ⬝ X1 ⬝ (shX u ⬝ X1)) L3) := oC ▸ orb_pure hp2 (2 * (k + 1) + 2)
  have hXX1 : ap3Aut.eval (shX u ⬝ X1) = ⟨1, by decide⟩ := ap3_app_11 (shX_ap3 hu1) hX1
  obtain ⟨oD, hL1_4, hneD, herrD⟩ := shield_phase_Y hu1 hX1 hXX1 hL1_3 hp3
  let L4 := (shX u ⬝ X1) :: (u ⬝ X1 ⬝ (shX u ⬝ X1)) :: L3
  have hL1_4' : ∀ w ∈ L4, ap3Aut.eval w = ⟨1, by decide⟩ := by
    intro w hw; rcases List.mem_cons.mp hw with rfl | h; exact hXX1; exact hL1_4 w h
  have oD' : orb 2 (apps (shY u ⬝ X1 ⬝ (shX u ⬝ X1)) L3) = apps X1 L4 := oD
  have hp4 : PureS (apps X1 L4) := oD' ▸ orb_pure hp3 2
  obtain ⟨oE, hneE, herrE⟩ := shield_phase_X hu1 hL1_4' hp4
  have hp5 : PureS (apps (shY u ⬝ A1 ⬝ A2) L4) := oE ▸ orb_pure hp4 2
  obtain ⟨oF, hL1_5, hneF, herrF⟩ := shield_phase_Y hu1 hA1 hA2 hL1_4' hp5
  let L5 := (u ⬝ A1 ⬝ A2) :: L4
  have o2 : orb (2 * k + 4) (apps (shA u k ⬝ A1) L) = apps (A1 ⬝ X1) L2 := by
    rw [show 2 * k + 4 = (2 * k + 2) + 2 from by omega, orb_add, oA, oB]
  have o3 : orb (4 * k + 8) (apps (shA u k ⬝ A1) L) = apps (shY u ⬝ X1 ⬝ (shX u ⬝ X1)) L3 := by
    rw [show 4 * k + 8 = (2 * k + 4) + (2 * (k + 1) + 2) from by omega, orb_add, o2, oC]
  have o4 : orb (4 * k + 10) (apps (shA u k ⬝ A1) L) = apps X1 L4 := by
    rw [show 4 * k + 10 = (4 * k + 8) + 2 from by omega, orb_add, o3, oD']
  have o5 : orb (4 * k + 12) (apps (shA u k ⬝ A1) L) = apps (shY u ⬝ A1 ⬝ A2) L4 := by
    rw [show 4 * k + 12 = (4 * k + 10) + 2 from by omega, orb_add, o4, oE]
  have o6 : orb (4 * k + 14) (apps (shA u k ⬝ A1) L) = apps (A1 ⬝ A2) L5 := by
    rw [show 4 * k + 14 = (4 * k + 12) + 2 from by omega, orb_add, o5, oF]
  refine ⟨L5, o6, hL1_5, fun j hj => ?_, fun hu3 j hj => ?_⟩
  · rcases Nat.lt_or_ge (2 * k + 2) j with h1 | h1
    · rcases Nat.lt_or_ge (2 * k + 4) j with h2 | h2
      · rcases Nat.lt_or_ge (4 * k + 8) j with h3 | h3
        · rcases Nat.lt_or_ge (4 * k + 10) j with h4 | h4
          · rcases Nat.lt_or_ge (4 * k + 12) j with h5 | h5
            · rw [show j = (4 * k + 12) + (j - (4 * k + 12)) from by omega, orb_add, o5]
              exact hneF (j - (4 * k + 12)) (by omega)
            · rw [show j = (4 * k + 10) + (j - (4 * k + 10)) from by omega, orb_add, o4]
              exact hneE (j - (4 * k + 10)) (by omega)
          · rw [show j = (4 * k + 8) + (j - (4 * k + 8)) from by omega, orb_add, o3]
            exact hneD (j - (4 * k + 8)) (by omega)
        · rw [show j = (2 * k + 4) + (j - (2 * k + 4)) from by omega, orb_add, o2]
          exact hneC (j - (2 * k + 4)) (by omega)
      · rw [show j = (2 * k + 2) + (j - (2 * k + 2)) from by omega, orb_add, oA]
        exact hneB (j - (2 * k + 2)) (by omega)
    · exact hneA j h1
  · rcases Nat.lt_or_ge (2 * k + 2) j with h1 | h1
    · rcases Nat.lt_or_ge (2 * k + 4) j with h2 | h2
      · rcases Nat.lt_or_ge (4 * k + 8) j with h3 | h3
        · rcases Nat.lt_or_ge (4 * k + 10) j with h4 | h4
          · rcases Nat.lt_or_ge (4 * k + 12) j with h5 | h5
            · rw [show j = (4 * k + 12) + (j - (4 * k + 12)) from by omega, orb_add, o5]
              exact herrF hu3 (j - (4 * k + 12)) (by omega)
            · rw [show j = (4 * k + 10) + (j - (4 * k + 10)) from by omega, orb_add, o4]
              exact herrE hu3 (j - (4 * k + 10)) (by omega)
          · rw [show j = (4 * k + 8) + (j - (4 * k + 8)) from by omega, orb_add, o3]
            exact herrD hu3 (j - (4 * k + 8)) (by omega)
        · rw [show j = (2 * k + 4) + (j - (2 * k + 4)) from by omega, orb_add, o2]
          exact herrC hu3 (j - (2 * k + 4)) (by omega)
      · rw [show j = (2 * k + 2) + (j - (2 * k + 2)) from by omega, orb_add, oA]
        exact herrB hu3 (j - (2 * k + 2)) (by omega)
    · exact herrA hu3 j h1

/-- Global `ap3 ≠ 2` & `gEvenAut2 = 3` invariance for `apps (shA u k ⬝ shA u (k + 1)) L` across ALL `n : Nat`. -/
theorem shield_loop_never_2 {u : Term} (hu1 : ap3Aut.eval u = ⟨1, by decide⟩) :
    ∀ (n : Nat) {k : Nat} {L : List Term},
      (∀ w ∈ L, ap3Aut.eval w = ⟨1, by decide⟩) →
      PureS (apps (shA u k ⬝ shA u (k + 1)) L) →
      ap3Aut.eval (orb n (apps (shA u k ⬝ shA u (k + 1)) L)) ≠ ⟨2, by decide⟩ ∧
      ((gEvenAut2.eval u).val = 3 →
        (gEvenAut2.eval (orb n (apps (shA u k ⬝ shA u (k + 1)) L))).val = 3) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k L hL1 hp
    obtain ⟨L', ocyc, hL'1, hne, herr⟩ := shield_full_cycle hu1 hL1 hp
    rcases Nat.lt_or_ge (4 * k + 14) n with hgt | hle
    · rw [show n = (4 * k + 14) + (n - (4 * k + 14)) from by omega, orb_add, ocyc]
      have hp' : PureS (apps (shA u (k + 1) ⬝ shA u (k + 2)) L') := ocyc ▸ orb_pure hp (4 * k + 14)
      exact ih (n - (4 * k + 14)) (by omega) hL'1 hp'
    · exact ⟨hne n hle, fun hu3 => herr hu3 n hle⟩

/-- 6-step preamble: `shield u →⁶ apps (shA u 0 ⬝ shA u 1) [u ⬝ shA u 0 ⬝ shA u 1]`,
all steps `0..6` avoiding `ap3 = 2` and preserving `gEvenAut2.eval = 3`! -/
theorem shield_preamble {u : Term} (hu : PureS u) (hu1 : ap3Aut.eval u = ⟨1, by decide⟩) :
    let w := u ⬝ shA u 0 ⬝ shA u 1
    orb 6 (shield u) = apps (shA u 0 ⬝ shA u 1) [w] ∧
    ap3Aut.eval w = ⟨1, by decide⟩ ∧
    (∀ j, j ≤ 6 → ap3Aut.eval (orb j (shield u)) ≠ ⟨2, by decide⟩) ∧
    ((gEvenAut2.eval u).val = 3 → ∀ j, j ≤ 6 → (gEvenAut2.eval (orb j (shield u))).val = 3) := by
  intro w
  have hp0 : PureS (shield u) := shield_pure hu
  have e1 : orb 1 (shield u) =
            S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝ shY u :=
    orb_one_S_apps (L := [shY u]) hp0
  have hp1 := e1 ▸ orb_pure hp0 1
  have e2 : orb 1 (S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝ shY u) =
            shX u ⬝ shA u 0 := orb_one_S_apps (L := []) hp1
  have o2 : orb 2 (shield u) = apps (shX u ⬝ shA u 0) [] := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add, e1, e2]; rfl
  have hp2 : PureS (apps (shX u ⬝ shA u 0) []) := o2 ▸ orb_pure hp0 2
  obtain ⟨oX, hneX, herrX⟩ := shield_phase_X hu1 (L := []) (fun _ h => by cases h) hp2
  have hp4 : PureS (apps (shY u ⬝ shA u 0 ⬝ shA u 1) []) := oX ▸ orb_pure hp2 2
  obtain ⟨oY, hLw, hneY, herrY⟩ := shield_phase_Y hu1 (shA_ap3 hu1 0) (shA_ap3 hu1 1)
    (L := []) (fun _ h => by cases h) hp4
  have o4 : orb 4 (shield u) = apps (shY u ⬝ shA u 0 ⬝ shA u 1) [] := by
    rw [show (4 : Nat) = 2 + 2 from rfl, orb_add, o2, oX]
  have o6 : orb 6 (shield u) = apps (shA u 0 ⬝ shA u 1) [w] := by
    rw [show (6 : Nat) = 4 + 2 from rfl, orb_add, o4, oY]
  refine ⟨o6, hLw w (List.mem_cons_self ..), fun j hj => ?_, fun hu3 j hj => ?_⟩
  · match j with
    | 0 =>
      rw [orb]; show ap3Aut.eval (shield u) ≠ ⟨2, by decide⟩
      rw [show ap3Aut.eval (shield u) = ⟨1, by decide⟩ from ap3_app_11 (by decide) (shY_ap3 hu1)]
      decide
    | 1 =>
      rw [e1, ap3_S_111 (by decide) (by decide) (shY_ap3 hu1)]; decide
    | 2 => rw [o2]; exact hneX 0 (by omega)
    | 3 =>
      have e3 : orb 3 (shield u) = orb 1 (orb 2 (shield u)) := by rw [← orb_add]
      rw [e3, o2]; exact hneX 1 (by omega)
    | 4 =>
      have e4 : orb 4 (shield u) = orb 2 (orb 2 (shield u)) := by rw [← orb_add]
      rw [e4, o2]; exact hneX 2 (by omega)
    | 5 =>
      have e5 : orb 5 (shield u) = orb 1 (orb 4 (shield u)) := by rw [← orb_add]
      rw [e5, o4]; exact hneY 1 (by omega)
    | 6 =>
      have e6 : orb 6 (shield u) = orb 2 (orb 4 (shield u)) := by rw [← orb_add]
      rw [e6, o4]; exact hneY 2 (by omega)
    | j' + 7 => exfalso; omega
  · match j with
    | 0 => exact gEvenAut2_app_err_right (shY_err hu3)
    | 1 => rw [e1]; exact gEvenAut2_app_err_right (shY_err hu3)
    | 2 => rw [o2]; exact herrX hu3 0 (by omega)
    | 3 =>
      have e3 : orb 3 (shield u) = orb 1 (orb 2 (shield u)) := by rw [← orb_add]
      rw [e3, o2]; exact herrX hu3 1 (by omega)
    | 4 =>
      have e4 : orb 4 (shield u) = orb 2 (orb 2 (shield u)) := by rw [← orb_add]
      rw [e4, o2]; exact herrX hu3 2 (by omega)
    | 5 =>
      have e5 : orb 5 (shield u) = orb 1 (orb 4 (shield u)) := by rw [← orb_add]
      rw [e5, o4]; exact herrY hu3 1 (by omega)
    | 6 =>
      have e6 : orb 6 (shield u) = orb 2 (orb 4 (shield u)) := by rw [← orb_add]
      rw [e6, o4]; exact herrY hu3 2 (by omega)
    | j' + 7 => exfalso; omega

/-- **Parametric Shielding Theorem for `Aperiodic3` (Target `2`)**:
For EVERY `PureS u` with `ap3Aut.eval u = 1`, `shield u` is **ETERNAL** for `ap3Aut` target `2`! -/
theorem shield_ap3_eternal {u : Term} (hu : PureS u) (hu1 : ap3Aut.eval u = ⟨1, by decide⟩) :
    Eternal ap3Aut.obs ⟨2, by decide⟩ (shield u) := by
  intro hf
  rw [fire_iff] at hf
  obtain ⟨n, hn⟩ := hf
  obtain ⟨o6, hw1, hne6, _⟩ := shield_preamble hu hu1
  rcases Nat.lt_or_ge 6 n with hgt | hle
  · have en : orb n (shield u) = orb (n - 6) (orb 6 (shield u)) := by
      rw [← orb_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
    rw [en, o6] at hn
    have hp6 : PureS (apps (shA u 0 ⬝ shA u 1) [u ⬝ shA u 0 ⬝ shA u 1]) :=
      o6 ▸ orb_pure (shield_pure hu) 6
    have hL1 : ∀ w ∈ ([u ⬝ shA u 0 ⬝ shA u 1] : List Term), ap3Aut.eval w = ⟨1, by decide⟩ := by
      intro z hz; rcases List.mem_cons.mp hz with rfl | h; exact hw1; cases h
    exact (shield_loop_never_2 hu1 (n - 6) hL1 hp6).1 hn
  · exact hne6 n hle hn

/-- **Incompleteness of `Cert ap3Aut ⟨2, _⟩ gEvenAut2`**:
For ANY `PureS u` with `ap3Aut.eval u = 1` and `(gEvenAut2.eval u).val = 3`, `shield u`
NEVER enters `gEvenAut2` at ANY step `n : Nat`! -/
theorem shield_never_gEvenAut2 {u : Term} (hu : PureS u)
    (hu1 : ap3Aut.eval u = ⟨1, by decide⟩) (hu3 : (gEvenAut2.eval u).val = 3) (n : Nat) :
    gEvenAut2.obs (orb n (shield u)) = false := by
  obtain ⟨o6, hw1, _, herr6⟩ := shield_preamble hu hu1
  have h3 : (gEvenAut2.eval (orb n (shield u))).val = 3 := by
    rcases Nat.lt_or_ge 6 n with hgt | hle
    · have en : orb n (shield u) = orb (n - 6) (orb 6 (shield u)) := by
        rw [← orb_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
      rw [en, o6]
      have hp6 : PureS (apps (shA u 0 ⬝ shA u 1) [u ⬝ shA u 0 ⬝ shA u 1]) :=
        o6 ▸ orb_pure (shield_pure hu) 6
      have hL1 : ∀ w ∈ ([u ⬝ shA u 0 ⬝ shA u 1] : List Term), ap3Aut.eval w = ⟨1, by decide⟩ := by
        intro z hz; rcases List.mem_cons.mp hz with rfl | h; exact hw1; cases h
      exact (shield_loop_never_2 hu1 (n - 6) hL1 hp6).2 hu3
    · exact herr6 hu3 n hle
  show decide ((gEvenAut2.eval (orb n (shield u))).val < 3) = false
  rw [h3]; rfl

/-- `uBomb := S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ S)`: 6-leaf closed pure-`S` term with `ap3 = 1` that
**fires `ap3Aut = 2` in 1 step** on its own! -/
def uBomb : Term := S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ S)

theorem uBomb_pure : PureS uBomb :=
  .app (.app (.app .S (.app .S .S)) .S) (.app .S .S)

theorem uBomb_ap3 : ap3Aut.eval uBomb = ⟨1, by decide⟩ := by decide +kernel

theorem uBomb_fires_one : ap3Aut.obs (orb 1 uBomb) = ⟨2, by decide⟩ := by decide +kernel

/-- `shieldBomb := shield uBomb` (16 leaves, `fold = 36`): eternal for `ap3Aut` target `2`
despite embedding the 1-step firing bomb `uBomb` inside its active head forever! -/
def shieldBomb : Term := shield uBomb

theorem shieldBomb_pure : PureS shieldBomb := shield_pure uBomb_pure

theorem shieldBomb_fold : fold shieldBomb = 36 := by decide +kernel

theorem shieldBomb_eternal : Eternal ap3Aut.obs ⟨2, by decide⟩ shieldBomb :=
  shield_ap3_eternal uBomb_pure uBomb_ap3

theorem gEvenAut2_eval_uBomb : (gEvenAut2.eval uBomb).val = 3 := by decide +kernel

/-- **Strict Incompleteness of `Cert ap3Aut ⟨2, _⟩ gEvenAut2` on `fold = 36`**:
`shieldBomb` (16 leaves, `fold = 36`, eternal for `ap3Aut` target `2`) is NEVER certified by
`gEvenAut2` at ANY step `K : Nat`! -/
theorem shieldBomb_not_cert_gEvenAut2 : ¬ Cert ap3Aut ⟨2, by decide⟩ gEvenAut2 shieldBomb := by
  rintro ⟨K, hBK, _⟩
  have hf : gEvenAut2.obs (orb K shieldBomb) = false :=
    shield_never_gEvenAut2 uBomb_pure uBomb_ap3 gEvenAut2_eval_uBomb K
  rw [hf] at hBK; cases hBK

/-- **Refutation of `gEvenAut2` Completeness**: `shieldBomb` is eternal for `ap3Aut` target `2`
and NEVER satisfies `gEvenAut2.obs (orb n shieldBomb) = true` at ANY step `n`!
(In fact, `gEvenAut2` is strictly `Step`-closed on `< 3`, and even `GEven2Frozen` cannot capture
`shieldBomb` at step `0`, since `fold shieldBomb = 36` has no proper `fold = 36` prefix!) -/
theorem shieldBomb_not_gEven2Frozen_0 : ¬ GEven2Frozen shieldBomb := by
  rintro ⟨g, L, eq, hobs, hg36, hrest⟩
  cases L with
  | nil =>
    have e : g = shieldBomb := eq.symm
    subst e
    have h3 : (gEvenAut2.eval shieldBomb).val = 3 := by decide +kernel
    have hlt : (gEvenAut2.eval shieldBomb).val < 3 := of_decide_eq_true hobs
    omega
  | cons w L' =>
    have hlast : ∃ M x, w :: L' = M ++ [x] := by
      rcases list_snoc_cases (w :: L') with h | h
      · cases h
      · exact h
    obtain ⟨M, x, hMx⟩ := hlast
    rw [hMx, ← apps_append] at eq
    have hgf : fold (apps g M) = 36 := by
      have hp : PureS (apps g M) := (eq ▸ shieldBomb_pure).app_inv.1
      clear eq hobs hMx hrest
      induction M generalizing g with
      | nil => exact hg36
      | cons y M ih =>
        exact ih (g := g ⬝ y) (fold_app_36 hg36 (pure_head_of_apps M hp).app_inv.2) hp
    have heq : S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S)) = apps g M := by
      injection eq
    rw [← heq] at hgf
    have hne : fold (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S))) ≠ 36 := by decide +kernel
    exact hne hgf

/-! ## Section 2: `t13` Two-Parameter Counter Breakout & Exact Linear-Delay `XNOR` Firing -/

/-- Second unary tower `D m := (S ⬝ S)^m ⬝ (S ⬝ S ⬝ S)` (all odd leaves!). -/
def D : Nat → Term
  | 0 => S ⬝ S ⬝ S
  | m + 1 => S ⬝ S ⬝ D m

theorem D_pure : ∀ m, PureS (D m)
  | 0 => .app (.app .S .S) .S
  | m + 1 => .app (.app .S .S) (D_pure m)

theorem D_leaves_odd : ∀ m, leaves (D m) % 2 = 1
  | 0 => rfl
  | m + 1 => by
    have ih := D_leaves_odd m
    show (1 + 1 + leaves (D m)) % 2 = 1
    omega

/-- **Two-parameter `t13` breakout family** `breakout k m := C k ⬝ D m ⬝ (S ⬝ S ⬝ S)`.
Counts down `k` then `m` at 6 steps per tick while staying `leaves % 2 = 1`, then fires
`leaves % 2 = 0` (`xnorAut.obs = true`) at EXACT step `6 * (k + m) + 16`! -/
def breakout (k m : Nat) : Term := C k ⬝ D m ⬝ (S ⬝ S ⬝ S)

theorem breakout_pure (k m : Nat) : PureS (breakout k m) :=
  .app (.app (C_pure k) (D_pure m)) (.app (.app .S .S) .S)

/-- Every `C k` has `fold (C 0) = 13` and `fold (C (k + 1)) = 12`;
every `D m` has `fold (D 0) = 3` and `fold (D (m + 1)) = 12`. -/
theorem C_fold : ∀ k, fold (C k) = if k = 0 then 13 else 12 := by
  intro k
  cases k with
  | zero => decide +kernel
  | succ k =>
    induction k with
    | zero => decide +kernel
    | succ k ih =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at ih ⊢
      show β (fold (S ⬝ S)) (fold (C (k + 1))) = 12
      rw [ih]; decide +kernel

theorem D_fold : ∀ m, fold (D m) = if m = 0 then 3 else 12 := by
  intro m
  cases m with
  | zero => decide +kernel
  | succ m =>
    induction m with
    | zero => decide +kernel
    | succ m ih =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at ih ⊢
      show β (fold (S ⬝ S)) (fold (D (m + 1))) = 12
      rw [ih]; decide +kernel

theorem breakout_fold (k m : Nat) : fold (breakout k m) = 36 := by
  show β (β (fold (C k)) (fold (D m))) (fold (S ⬝ S ⬝ S)) = 36
  rw [C_fold k, D_fold m]
  cases k <;> cases m <;> simp only [Nat.succ_ne_zero, ↓reduceIte] <;> decide +kernel

/-- **Unified 6-step countdown lemma**: for ANY odd-leaf `a` and odd-leaf `b`,
`apps ((S ⬝ S ⬝ a) ⬝ (S ⬝ S ⬝ b) ⬝ (S ⬝ S ⬝ S)) L →⁶ apps (a ⬝ (S ⬝ S ⬝ b) ⬝ (S ⬝ S ⬝ S)) L'`
preserving `leaves % 2` across ALL 6 steps! (Covers BOTH `C (k + 1) ⬝ D m ⬝ (S S S)` and
`D (j + 1) ⬝ D (m + 2) ⬝ (S S S)` simultaneously!) -/
theorem ss_countdown_steps {a b : Term} {L : List Term}
    (ha : leaves a % 2 = 1) (hb : leaves b % 2 = 1)
    (hp : PureS (apps ((S ⬝ S ⬝ a) ⬝ (S ⬝ S ⬝ b) ⬝ (S ⬝ S ⬝ S)) L)) :
    let u := S ⬝ S ⬝ b
    let x := S ⬝ S ⬝ S
    let y := a ⬝ u ⬝ x
    let z := b ⬝ x ⬝ y
    orb 6 (apps ((S ⬝ S ⬝ a) ⬝ u ⬝ x) L) = apps y (z :: (S ⬝ y ⬝ z) :: L) ∧
    ∀ j, j ≤ 6 → leaves (orb j (apps ((S ⬝ S ⬝ a) ⬝ u ⬝ x) L)) % 2 =
                 leaves (apps ((S ⬝ S ⬝ a) ⬝ u ⬝ x) L) % 2 := by
  intro u x y z
  have huo : leaves u % 2 = 1 := by show (1 + 1 + leaves b) % 2 = 1; omega
  have hxo : leaves x % 2 = 1 := by decide +kernel
  have hyo : leaves y % 2 = 1 := by show (leaves a + leaves u + leaves x) % 2 = 1; omega
  have hzo : leaves z % 2 = 1 := by show (leaves b + leaves x + leaves y) % 2 = 1; omega
  have e1 : orb 1 (apps ((S ⬝ S ⬝ a) ⬝ u ⬝ x) L) =
            apps (S ⬝ u ⬝ (a ⬝ u) ⬝ x) L := orb_one_S_apps (L := x :: L) hp
  have hp1 := e1 ▸ orb_pure hp 1
  have e2 : orb 1 (apps (S ⬝ u ⬝ (a ⬝ u) ⬝ x) L) =
            apps (S ⬝ S ⬝ b ⬝ x ⬝ y) L := orb_one_S_apps (L := L) hp1
  have hp2 := e2 ▸ orb_pure hp1 1
  have e3 : orb 1 (apps (S ⬝ S ⬝ b ⬝ x ⬝ y) L) =
            apps (S ⬝ x ⬝ (b ⬝ x) ⬝ y) L := orb_one_S_apps (L := y :: L) hp2
  have hp3 := e3 ▸ orb_pure hp2 1
  have e4 : orb 1 (apps (S ⬝ x ⬝ (b ⬝ x) ⬝ y) L) =
            apps (x ⬝ y ⬝ z) L := orb_one_S_apps (L := L) hp3
  have hp4 := e4 ▸ orb_pure hp3 1
  have e5 : orb 1 (apps (S ⬝ S ⬝ S ⬝ y ⬝ z) L) =
            apps (S ⬝ y ⬝ (S ⬝ y) ⬝ z) L := orb_one_S_apps (L := z :: L) hp4
  have hp5 := e5 ▸ orb_pure hp4 1
  have e6 : orb 1 (apps (S ⬝ y ⬝ (S ⬝ y) ⬝ z) L) =
            apps (y ⬝ z ⬝ (S ⬝ y ⬝ z)) L := orb_one_S_apps (L := L) hp5
  have o2 : orb 2 (apps ((S ⬝ S ⬝ a) ⬝ u ⬝ x) L) = apps (S ⬝ S ⬝ b ⬝ x ⬝ y) L := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add, e1, e2]
  have o3 : orb 3 (apps ((S ⬝ S ⬝ a) ⬝ u ⬝ x) L) = apps (S ⬝ x ⬝ (b ⬝ x) ⬝ y) L := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add, o2, e3]
  have o4 : orb 4 (apps ((S ⬝ S ⬝ a) ⬝ u ⬝ x) L) = apps (x ⬝ y ⬝ z) L := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add, o3, e4]
  have o5 : orb 5 (apps ((S ⬝ S ⬝ a) ⬝ u ⬝ x) L) = apps (S ⬝ y ⬝ (S ⬝ y) ⬝ z) L := by
    rw [show (5 : Nat) = 4 + 1 from rfl, orb_add, o4, e5]
  have o6 : orb 6 (apps ((S ⬝ S ⬝ a) ⬝ u ⬝ x) L) = apps y (z :: (S ⬝ y ⬝ z) :: L) := by
    rw [show (6 : Nat) = 5 + 1 from rfl, orb_add, o5, e6]; rfl
  refine ⟨o6, fun j hj => ?_⟩
  match j with
  | 0 => rfl
  | 1 => rw [e1, leaves_apps, leaves_apps]; simp only [leaves]; omega
  | 2 => rw [o2, leaves_apps, leaves_apps]; simp only [leaves, y, u, x]; omega
  | 3 => rw [o3, leaves_apps, leaves_apps]; simp only [leaves, y, u, x]; omega
  | 4 => rw [o4, leaves_apps, leaves_apps]; simp only [leaves, z, y, u, x]; omega
  | 5 => rw [o5, leaves_apps, leaves_apps]; simp only [leaves, z, y, u, x]; omega
  | 6 => rw [o6, leaves_apps, leaves_apps]; simp only [leaves, List.map_cons, List.sum_cons, z, y, u, x]; omega
  | j' + 7 => exfalso; omega

/-- Helper: every `D m` has the form `S ⬝ S ⬝ b` with `leaves b % 2 = 1`. -/
theorem D_eq_SS (m : Nat) : ∃ b, D m = S ⬝ S ⬝ b ∧ leaves b % 2 = 1 := by
  cases m with
  | zero => exact ⟨S, rfl, rfl⟩
  | succ m => exact ⟨D m, rfl, D_leaves_odd m⟩

/-- `k`-countdown (`6k` steps): `apps (C k ⬝ D m ⬝ (S S S)) L →^{6k} apps (C 0 ⬝ D m ⬝ (S S S)) L'`,
preserving `leaves % 2` across all steps `j ≤ 6k`. -/
theorem breakout_k_countdown : ∀ (k m : Nat) {L : List Term},
    PureS (apps (C k ⬝ D m ⬝ (S ⬝ S ⬝ S)) L) →
    ∃ L', orb (6 * k) (apps (C k ⬝ D m ⬝ (S ⬝ S ⬝ S)) L) =
          apps (C 0 ⬝ D m ⬝ (S ⬝ S ⬝ S)) L' ∧
          ∀ j, j ≤ 6 * k →
            leaves (orb j (apps (C k ⬝ D m ⬝ (S ⬝ S ⬝ S)) L)) % 2 =
            leaves (apps (C k ⬝ D m ⬝ (S ⬝ S ⬝ S)) L) % 2 := by
  intro k
  induction k with
  | zero =>
    intro m L _
    refine ⟨L, rfl, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | succ k ih =>
    intro m L hp
    obtain ⟨b, hb, hbo⟩ := D_eq_SS m
    have hp' : PureS (apps ((S ⬝ S ⬝ C k) ⬝ (S ⬝ S ⬝ b) ⬝ (S ⬝ S ⬝ S)) L) := by
      rw [← hb]; exact hp
    obtain ⟨o6, hle6⟩ := ss_countdown_steps (C_leaves_odd k) hbo hp'
    rw [← hb] at o6 hle6
    have o6' : orb 6 (apps (C (k + 1) ⬝ D m ⬝ (S ⬝ S ⬝ S)) L) =
        apps (C k ⬝ D m ⬝ (S ⬝ S ⬝ S))
          ((b ⬝ (S ⬝ S ⬝ S) ⬝ (C k ⬝ D m ⬝ (S ⬝ S ⬝ S))) ::
           (S ⬝ (C k ⬝ D m ⬝ (S ⬝ S ⬝ S)) ⬝ (b ⬝ (S ⬝ S ⬝ S) ⬝ (C k ⬝ D m ⬝ (S ⬝ S ⬝ S)))) :: L) := o6
    have hp6 : PureS (apps (C k ⬝ D m ⬝ (S ⬝ S ⬝ S))
        ((b ⬝ (S ⬝ S ⬝ S) ⬝ (C k ⬝ D m ⬝ (S ⬝ S ⬝ S))) ::
         (S ⬝ (C k ⬝ D m ⬝ (S ⬝ S ⬝ S)) ⬝ (b ⬝ (S ⬝ S ⬝ S) ⬝ (C k ⬝ D m ⬝ (S ⬝ S ⬝ S)))) :: L)) :=
      o6' ▸ orb_pure hp 6
    obtain ⟨L', orec, hlerec⟩ := ih m hp6
    refine ⟨L', ?_, fun j hj => ?_⟩
    · rw [show 6 * (k + 1) = 6 + 6 * k from by omega, orb_add, o6', orec]
    · rcases Nat.lt_or_ge 6 j with hgt | hle
      · rw [show j = 6 + (j - 6) from by omega, orb_add, o6']
        exact (hlerec (j - 6) (by omega)).trans (by rw [← o6']; exact hle6 6 (Nat.le_refl 6))
      · exact hle6 j hle

/-- 7-step launch (ALL `m : Nat`!):
`apps (C 0 ⬝ D m ⬝ (S S S)) L →⁷ apps (D m ⬝ D (m + 1) ⬝ (S S S)) L'`,
preserving `leaves % 2` across all 7 steps! -/
theorem breakout_m_launch {m : Nat} {L : List Term}
    (hp : PureS (apps (C 0 ⬝ D m ⬝ (S ⬝ S ⬝ S)) L)) :
    let u := D m
    let x := S ⬝ S ⬝ S
    let y := u ⬝ D (m + 1) ⬝ x
    let z := u ⬝ x ⬝ y
    orb 7 (apps (C 0 ⬝ u ⬝ x) L) = apps y (z :: (S ⬝ y ⬝ z) :: L) ∧
    ∀ j, j ≤ 7 → leaves (orb j (apps (C 0 ⬝ u ⬝ x) L)) % 2 =
                 leaves (apps (C 0 ⬝ u ⬝ x) L) % 2 := by
  intro u x y z
  have huo : leaves (D m) % 2 = 1 := D_leaves_odd m
  have hu1o : leaves (D (m + 1)) % 2 = 1 := D_leaves_odd (m + 1)
  have hxo : leaves x % 2 = 1 := by decide +kernel
  have hyo : leaves y % 2 = 1 := by show (leaves (D m) + leaves (D (m + 1)) + leaves x) % 2 = 1; omega
  have hzo : leaves z % 2 = 1 := by show (leaves (D m) + leaves x + leaves y) % 2 = 1; omega
  have e1 : orb 1 (apps (C 0 ⬝ u ⬝ x) L) =
            apps (S ⬝ S ⬝ u ⬝ (S ⬝ S ⬝ u) ⬝ x) L := orb_one_S_apps (L := x :: L) hp
  have hp1 := e1 ▸ orb_pure hp 1
  have e2 : orb 1 (apps (S ⬝ S ⬝ u ⬝ (S ⬝ S ⬝ u) ⬝ x) L) =
            apps (S ⬝ (S ⬝ S ⬝ u) ⬝ (u ⬝ (S ⬝ S ⬝ u)) ⬝ x) L := orb_one_S_apps (L := x :: L) hp1
  have hp2 := e2 ▸ orb_pure hp1 1
  have e3 : orb 1 (apps (S ⬝ (S ⬝ S ⬝ u) ⬝ (u ⬝ (S ⬝ S ⬝ u)) ⬝ x) L) =
            apps (S ⬝ S ⬝ u ⬝ x ⬝ y) L := orb_one_S_apps (L := L) hp2
  have hp3 := e3 ▸ orb_pure hp2 1
  have e4 : orb 1 (apps (S ⬝ S ⬝ u ⬝ x ⬝ y) L) =
            apps (S ⬝ x ⬝ (u ⬝ x) ⬝ y) L := orb_one_S_apps (L := y :: L) hp3
  have hp4 := e4 ▸ orb_pure hp3 1
  have e5 : orb 1 (apps (S ⬝ x ⬝ (u ⬝ x) ⬝ y) L) =
            apps (x ⬝ y ⬝ z) L := orb_one_S_apps (L := L) hp4
  have hp5 := e5 ▸ orb_pure hp4 1
  have e6 : orb 1 (apps (x ⬝ y ⬝ z) L) =
            apps (S ⬝ y ⬝ (S ⬝ y) ⬝ z) L := orb_one_S_apps (L := z :: L) hp5
  have hp6 := e6 ▸ orb_pure hp5 1
  have e7 : orb 1 (apps (S ⬝ y ⬝ (S ⬝ y) ⬝ z) L) =
            apps (y ⬝ z ⬝ (S ⬝ y ⬝ z)) L := orb_one_S_apps (L := L) hp6
  have o2 : orb 2 (apps (C 0 ⬝ u ⬝ x) L) = apps (S ⬝ (S ⬝ S ⬝ u) ⬝ (u ⬝ (S ⬝ S ⬝ u)) ⬝ x) L := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add, e1, e2]
  have o3 : orb 3 (apps (C 0 ⬝ u ⬝ x) L) = apps (S ⬝ S ⬝ u ⬝ x ⬝ y) L := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add, o2, e3]
  have o4 : orb 4 (apps (C 0 ⬝ u ⬝ x) L) = apps (S ⬝ x ⬝ (u ⬝ x) ⬝ y) L := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add, o3, e4]
  have o5 : orb 5 (apps (C 0 ⬝ u ⬝ x) L) = apps (x ⬝ y ⬝ z) L := by
    rw [show (5 : Nat) = 4 + 1 from rfl, orb_add, o4, e5]
  have o6 : orb 6 (apps (C 0 ⬝ u ⬝ x) L) = apps (S ⬝ y ⬝ (S ⬝ y) ⬝ z) L := by
    rw [show (6 : Nat) = 5 + 1 from rfl, orb_add, o5, e6]
  have o7 : orb 7 (apps (C 0 ⬝ u ⬝ x) L) = apps y (z :: (S ⬝ y ⬝ z) :: L) := by
    rw [show (7 : Nat) = 6 + 1 from rfl, orb_add, o6, e7]; rfl
  refine ⟨o7, fun j hj => ?_⟩
  match j with
  | 0 => rfl
  | 1 => rw [e1, leaves_apps, leaves_apps]; simp only [C, leaves, u, x]; omega
  | 2 => rw [o2, leaves_apps, leaves_apps]; simp only [C, leaves, u, x]; omega
  | 3 => rw [o3, leaves_apps, leaves_apps]; simp only [C, leaves, y, D, u, x]; omega
  | 4 => rw [o4, leaves_apps, leaves_apps]; simp only [C, leaves, y, D, u, x]; omega
  | 5 => rw [o5, leaves_apps, leaves_apps]; simp only [C, leaves, z, y, D, u, x]; omega
  | 6 => rw [o6, leaves_apps, leaves_apps]; simp only [C, leaves, z, y, D, u, x]; omega
  | 7 => rw [o7, leaves_apps, leaves_apps]; simp only [C, leaves, List.map_cons, List.sum_cons, z, y, D, u, x]; omega
  | j' + 8 => exfalso; omega

/-- `j`-countdown on `D`: `apps (D j ⬝ D (m + 1) ⬝ (S S S)) L →^{6j} apps (D 0 ⬝ D (m + 1) ⬝ (S S S)) L'`. -/
theorem breakout_d_countdown : ∀ (j m : Nat) {L : List Term},
    PureS (apps (D j ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S)) L) →
    ∃ L', orb (6 * j) (apps (D j ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S)) L) =
          apps (D 0 ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S)) L' ∧
          ∀ i, i ≤ 6 * j →
            leaves (orb i (apps (D j ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S)) L)) % 2 =
            leaves (apps (D j ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S)) L) % 2 := by
  intro j
  induction j with
  | zero =>
    intro m L _
    refine ⟨L, rfl, fun i hi => ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  | succ j ih =>
    intro m L hp
    obtain ⟨o6, hle6⟩ := ss_countdown_steps (D_leaves_odd j) (D_leaves_odd m) hp
    have o6' : orb 6 (apps (D (j + 1) ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S)) L) =
        apps (D j ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S))
          ((D m ⬝ (S ⬝ S ⬝ S) ⬝ (D j ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S))) ::
           (S ⬝ (D j ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S)) ⬝
            (D m ⬝ (S ⬝ S ⬝ S) ⬝ (D j ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S)))) :: L) := o6
    have hp6 : PureS (apps (D j ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S))
        ((D m ⬝ (S ⬝ S ⬝ S) ⬝ (D j ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S))) ::
         (S ⬝ (D j ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S)) ⬝
          (D m ⬝ (S ⬝ S ⬝ S) ⬝ (D j ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S)))) :: L)) :=
      o6' ▸ orb_pure hp 6
    obtain ⟨L', orec, hlerec⟩ := ih m hp6
    refine ⟨L', ?_, fun i hi => ?_⟩
    · rw [show 6 * (j + 1) = 6 + 6 * j from by omega, orb_add, o6', orec]
    · rcases Nat.lt_or_ge 6 i with hgt | hle
      · rw [show i = 6 + (i - 6) from by omega, orb_add, o6']
        exact (hlerec (i - 6) (by omega)).trans (by rw [← o6']; exact hle6 6 (Nat.le_refl 6))
      · exact hle6 i hle

/-- 9-step firing of `apps (D 0 ⬝ (S ⬝ S ⬝ u) ⬝ (S S S)) L` for ANY odd-leaf `u`:
preserves `leaves % 2` for `j < 9` and **FLIPS `leaves % 2` at exact step `9`**! -/
theorem breakout_d0_fires {u : Term} {L : List Term}
    (huo : leaves u % 2 = 1)
    (hp : PureS (apps (D 0 ⬝ (S ⬝ S ⬝ u) ⬝ (S ⬝ S ⬝ S)) L)) :
    (∀ j, j < 9 → leaves (orb j (apps (D 0 ⬝ (S ⬝ S ⬝ u) ⬝ (S ⬝ S ⬝ S)) L)) % 2 =
                  leaves (apps (D 0 ⬝ (S ⬝ S ⬝ u) ⬝ (S ⬝ S ⬝ S)) L) % 2) ∧
    leaves (orb 9 (apps (D 0 ⬝ (S ⬝ S ⬝ u) ⬝ (S ⬝ S ⬝ S)) L)) % 2 ≠
    leaves (apps (D 0 ⬝ (S ⬝ S ⬝ u) ⬝ (S ⬝ S ⬝ S)) L) % 2 := by
  let v := S ⬝ S ⬝ u
  let x := S ⬝ S ⬝ S
  let p := S ⬝ v ⬝ x
  let q := u ⬝ x ⬝ p
  have hvo : leaves v % 2 = 1 := by show (1 + 1 + leaves u) % 2 = 1; omega
  have hxo : leaves x % 2 = 1 := by decide +kernel
  have hpo : leaves p % 2 = 1 := by show (1 + leaves v + leaves x) % 2 = 1; omega
  have hqo : leaves q % 2 = 1 := by show (leaves u + leaves x + leaves p) % 2 = 1; omega
  have e1 : orb 1 (apps (D 0 ⬝ v ⬝ x) L) = apps (S ⬝ v ⬝ (S ⬝ v) ⬝ x) L :=
    orb_one_S_apps (L := x :: L) hp
  have hp1 := e1 ▸ orb_pure hp 1
  have e2 : orb 1 (apps (S ⬝ v ⬝ (S ⬝ v) ⬝ x) L) = apps (v ⬝ x ⬝ p) L :=
    orb_one_S_apps (L := L) hp1
  have hp2 := e2 ▸ orb_pure hp1 1
  have e3 : orb 1 (apps (v ⬝ x ⬝ p) L) = apps (S ⬝ x ⬝ (u ⬝ x) ⬝ p) L :=
    orb_one_S_apps (L := p :: L) hp2
  have hp3 := e3 ▸ orb_pure hp2 1
  have e4 : orb 1 (apps (S ⬝ x ⬝ (u ⬝ x) ⬝ p) L) = apps (x ⬝ p ⬝ q) L :=
    orb_one_S_apps (L := L) hp3
  have hp4 := e4 ▸ orb_pure hp3 1
  have e5 : orb 1 (apps (x ⬝ p ⬝ q) L) = apps (S ⬝ p ⬝ (S ⬝ p) ⬝ q) L :=
    orb_one_S_apps (L := q :: L) hp4
  have hp5 := e5 ▸ orb_pure hp4 1
  have e6 : orb 1 (apps (S ⬝ p ⬝ (S ⬝ p) ⬝ q) L) = apps (p ⬝ q ⬝ (S ⬝ p ⬝ q)) L :=
    orb_one_S_apps (L := L) hp5
  have hp6 := e6 ▸ orb_pure hp5 1
  have e7 : orb 1 (apps (p ⬝ q ⬝ (S ⬝ p ⬝ q)) L) =
            apps (v ⬝ q ⬝ (x ⬝ q) ⬝ (S ⬝ p ⬝ q)) L :=
    orb_one_S_apps (L := (S ⬝ p ⬝ q) :: L) hp6
  have hp7 := e7 ▸ orb_pure hp6 1
  have e8 : orb 1 (apps (v ⬝ q ⬝ (x ⬝ q) ⬝ (S ⬝ p ⬝ q)) L) =
            apps (S ⬝ q ⬝ (u ⬝ q) ⬝ (x ⬝ q) ⬝ (S ⬝ p ⬝ q)) L :=
    orb_one_S_apps (L := (x ⬝ q) :: (S ⬝ p ⬝ q) :: L) hp7
  have hp8 := e8 ▸ orb_pure hp7 1
  -- Step 9: third argument is `x ⬝ q`, which has EVEN leaves (3 + odd = even)!
  have e9 : orb 1 (apps (S ⬝ q ⬝ (u ⬝ q) ⬝ (x ⬝ q) ⬝ (S ⬝ p ⬝ q)) L) =
            apps ((q ⬝ (x ⬝ q)) ⬝ (u ⬝ q ⬝ (x ⬝ q)) ⬝ (S ⬝ p ⬝ q)) L :=
    orb_one_S_apps (L := (S ⬝ p ⬝ q) :: L) hp8
  have o2 : orb 2 (apps (D 0 ⬝ v ⬝ x) L) = apps (v ⬝ x ⬝ p) L := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add, e1, e2]
  have o3 : orb 3 (apps (D 0 ⬝ v ⬝ x) L) = apps (S ⬝ x ⬝ (u ⬝ x) ⬝ p) L := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add, o2, e3]
  have o4 : orb 4 (apps (D 0 ⬝ v ⬝ x) L) = apps (x ⬝ p ⬝ q) L := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add, o3, e4]
  have o5 : orb 5 (apps (D 0 ⬝ v ⬝ x) L) = apps (S ⬝ p ⬝ (S ⬝ p) ⬝ q) L := by
    rw [show (5 : Nat) = 4 + 1 from rfl, orb_add, o4, e5]
  have o6 : orb 6 (apps (D 0 ⬝ v ⬝ x) L) = apps (p ⬝ q ⬝ (S ⬝ p ⬝ q)) L := by
    rw [show (6 : Nat) = 5 + 1 from rfl, orb_add, o5, e6]
  have o7 : orb 7 (apps (D 0 ⬝ v ⬝ x) L) = apps (v ⬝ q ⬝ (x ⬝ q) ⬝ (S ⬝ p ⬝ q)) L := by
    rw [show (7 : Nat) = 6 + 1 from rfl, orb_add, o6, e7]
  have o8 : orb 8 (apps (D 0 ⬝ v ⬝ x) L) = apps (S ⬝ q ⬝ (u ⬝ q) ⬝ (x ⬝ q) ⬝ (S ⬝ p ⬝ q)) L := by
    rw [show (8 : Nat) = 7 + 1 from rfl, orb_add, o7, e8]
  have o9 : orb 9 (apps (D 0 ⬝ v ⬝ x) L) = apps ((q ⬝ (x ⬝ q)) ⬝ (u ⬝ q ⬝ (x ⬝ q)) ⬝ (S ⬝ p ⬝ q)) L := by
    rw [show (9 : Nat) = 8 + 1 from rfl, orb_add, o8, e9]
  refine ⟨fun j hj => ?_, ?_⟩
  · match j with
    | 0 => rfl
    | 1 => rw [e1, leaves_apps, leaves_apps]; simp only [D, leaves, v, x]; omega
    | 2 => rw [o2, leaves_apps, leaves_apps]; simp only [D, leaves, p, v, x]; omega
    | 3 => rw [o3, leaves_apps, leaves_apps]; simp only [D, leaves, p, v, x]; omega
    | 4 => rw [o4, leaves_apps, leaves_apps]; simp only [D, leaves, q, p, v, x]; omega
    | 5 => rw [o5, leaves_apps, leaves_apps]; simp only [D, leaves, q, p, v, x]; omega
    | 6 => rw [o6, leaves_apps, leaves_apps]; simp only [D, leaves, q, p, v, x]; omega
    | 7 => rw [o7, leaves_apps, leaves_apps]; simp only [D, leaves, q, p, v, x]; omega
    | 8 => rw [o8, leaves_apps, leaves_apps]; simp only [D, leaves, q, p, v, x]; omega
    | j' + 9 => exfalso; omega
  · rw [o9, leaves_apps, leaves_apps]
    simp only [D, leaves, q, p, v, x]
    omega

theorem breakout_leaves_odd_0 (k m : Nat) : leaves (breakout k m) % 2 = 1 := by
  have hc := C_leaves_odd k
  have hd := D_leaves_odd m
  show (leaves (C k) + leaves (D m) + (1 + 1 + 1)) % 2 = 1
  omega

/-- **Exact Two-Parameter `XNOR` Breakout Theorem (`6 * (k + m) + 16`)**:
For EVERY `k, m : Nat`, `breakout k m = C k ⬝ D m ⬝ (S ⬝ S ⬝ S)` (pure closed `S`, `fold = 36`)
maintains `leaves % 2 = 1` (ODD) for ALL steps `j < 6 * (k + m) + 16` and **flips to
`leaves % 2 = 0` (EVEN) at EXACT step `6 * (k + m) + 16`**! -/
theorem breakout_exact (k m : Nat) :
    (∀ j, j < 6 * (k + m) + 16 → leaves (orb j (breakout k m)) % 2 = 1) ∧
    leaves (orb (6 * (k + m) + 16) (breakout k m)) % 2 = 0 := by
  have hp0 : PureS (apps (C k ⬝ D m ⬝ (S ⬝ S ⬝ S)) []) := breakout_pure k m
  have hodd0 : leaves (apps (C k ⬝ D m ⬝ (S ⬝ S ⬝ S)) []) % 2 = 1 := breakout_leaves_odd_0 k m
  -- Phase 1: 6k steps -> C 0 ⬝ D m ⬝ (S S S)
  obtain ⟨L1, o1, h1⟩ := breakout_k_countdown k m hp0
  have hp1 : PureS (apps (C 0 ⬝ D m ⬝ (S ⬝ S ⬝ S)) L1) := o1 ▸ orb_pure hp0 (6 * k)
  have hodd1 : leaves (apps (C 0 ⬝ D m ⬝ (S ⬝ S ⬝ S)) L1) % 2 = 1 := by
    rw [← o1, h1 (6 * k) (Nat.le_refl _), hodd0]
  -- Phase 2: 7 steps -> D m ⬝ D (m + 1) ⬝ (S S S)
  obtain ⟨o2, h2⟩ := breakout_m_launch hp1
  let L2 := (D m ⬝ (S ⬝ S ⬝ S) ⬝ (D m ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S))) ::
            (S ⬝ (D m ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S)) ⬝
             (D m ⬝ (S ⬝ S ⬝ S) ⬝ (D m ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S)))) :: L1
  have hp2 : PureS (apps (D m ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S)) L2) := o2 ▸ orb_pure hp1 7
  have hodd2 : leaves (apps (D m ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S)) L2) % 2 = 1 := by
    rw [← o2, h2 7 (Nat.le_refl _), hodd1]
  -- Phase 3: 6m steps -> D 0 ⬝ D (m + 1) ⬝ (S S S)
  obtain ⟨L3, o3, h3⟩ := breakout_d_countdown m m hp2
  have hp3 : PureS (apps (D 0 ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S)) L3) := o3 ▸ orb_pure hp2 (6 * m)
  have hodd3 : leaves (apps (D 0 ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S)) L3) % 2 = 1 := by
    rw [← o3, h3 (6 * m) (Nat.le_refl _), hodd2]
  -- Phase 4: 9 steps -> FIRES EVEN!
  obtain ⟨h4lt, h4ne⟩ := breakout_d0_fires (D_leaves_odd m) hp3
  -- Combine timestamps:
  have e_p2 : orb (6 * k + 7) (breakout k m) = apps (D m ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S)) L2 := by
    change orb (6 * k + 7) (apps (C k ⬝ D m ⬝ (S ⬝ S ⬝ S)) []) = _
    rw [orb_add, o1, o2]
  have e_p3 : orb (6 * k + 7 + 6 * m) (breakout k m) = apps (D 0 ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S)) L3 := by
    rw [orb_add, e_p2, o3]
  refine ⟨fun j hj => ?_, ?_⟩
  · rcases Nat.lt_or_ge (6 * k) j with hgt1 | hle1
    · rcases Nat.lt_or_ge (6 * k + 7) j with hgt2 | hle2
      · rcases Nat.lt_or_ge (6 * k + 7 + 6 * m) j with hgt3 | hle3
        · rw [show j = (6 * k + 7 + 6 * m) + (j - (6 * k + 7 + 6 * m)) from by omega,
              orb_add, e_p3]
          exact (h4lt (j - (6 * k + 7 + 6 * m)) (by omega)).trans hodd3
        · rw [show j = (6 * k + 7) + (j - (6 * k + 7)) from by omega, orb_add, e_p2,
              h3 (j - (6 * k + 7)) (by omega), hodd2]
      · rw [show j = 6 * k + (j - 6 * k) from by omega, orb_add]
        change leaves (orb (j - 6 * k) (orb (6 * k) (apps (C k ⬝ D m ⬝ (S ⬝ S ⬝ S)) []))) % 2 = 1
        rw [o1, h2 (j - 6 * k) (by omega), hodd1]
    · exact (h1 j hle1).trans hodd0
  · rw [show 6 * (k + m) + 16 = (6 * k + 7 + 6 * m) + 9 from by omega, orb_add, e_p3]
    have h4ne' : leaves (orb 9 (apps (D 0 ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S)) L3)) % 2 ≠
                 leaves (apps (D 0 ⬝ D (m + 1) ⬝ (S ⬝ S ⬝ S)) L3) % 2 := h4ne
    rw [hodd3] at h4ne'
    omega

theorem breakout_odd_before (k m j : Nat) (hj : j < 6 * (k + m) + 16) :
    leaves (orb j (breakout k m)) % 2 = 1 :=
  (breakout_exact k m).1 j hj

theorem breakout_fires_exact (k m : Nat) :
    leaves (orb (6 * (k + m) + 16) (breakout k m)) % 2 = 0 :=
  (breakout_exact k m).2

theorem breakout_xnor_fires (k m : Nat) : Fire xnorAut.obs true (breakout k m) := by
  rw [fire_iff]
  refine ⟨6 * (k + m) + 16, ?_⟩
  have hev := xnorAut_eval (orb_pure (breakout_pure k m) (6 * (k + m) + 16))
  have h0 := breakout_fires_exact k m
  rw [if_pos h0] at hev
  show decide ((xnorAut.eval (orb (6 * (k + m) + 16) (breakout k m))).val = 1) = true
  rw [hev]; rfl

/-- **No Bounded-Step Decider for `Fire xnorAut.obs true` on `fold = 36`**:
For EVERY step bound `N : Nat`, there exists a closed pure-`S` term `t` with `fold t = 36`
that stays `xnorAut.obs = false` for ALL `j ≤ N` and THEN fires `xnorAut.obs = true`! -/
theorem no_bounded_step_xnor_bot (N : Nat) :
    ∃ t, PureS t ∧ fold t = 36 ∧
         (∀ j, j ≤ N → xnorAut.obs (orb j t) = false) ∧
         Fire xnorAut.obs true t := by
  refine ⟨breakout N 0, breakout_pure N 0, breakout_fold N 0, ?_, breakout_xnor_fires N 0⟩
  intro j hj
  have hodd := breakout_odd_before N 0 j (by omega)
  have hev := xnorAut_eval (orb_pure (breakout_pure N 0) j)
  rw [if_neg (by omega)] at hev
  show decide ((xnorAut.eval (orb j (breakout N 0))).val = 1) = false
  rw [hev]; rfl

end FireCertComplete
