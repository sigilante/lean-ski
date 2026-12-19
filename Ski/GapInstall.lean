import Ski.NoInstallerLate
import Ski.EntryCalc
open Term HnfS

/-!
# Goal Q, stage 9: the installer through the zero-step gap is unbuildable

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal Q, stage 9).  `N = nn u = S ⬝ S ⬝ u`,
`Y = mus (ba e N) 0 = S ⬝ (S ⬝ M₀) ⬝ (S ⬝ (S ⬝ S ⬝ N))` with `M₀ = J e ⬝ (S ⬝ S)`.

**The design tested.**  `NoInstallerLate.gap_run` reaches `R ⬝ W ⬝ …` from the zero-step contact
`S ⬝ α ⬝ β ⬝ R` with `α = S (S (S S S)) (S (T3 Y))`.  An installer by that route needs `Inst ⬝ N`
to reach `S ⬝ (S ⬝ α ⬝ β) ⬝ a₂` when `R` is first used, i.e. (`ReloadFix.hd_two`) to pass through
`S ⬝ S ⬝ y ⬝ (S ⬝ α ⬝ β)`.  The same holds for the shorter route through `cb`'s inner part
`S (S S S) (S (T3 Y))`.

**Proved here** (`Inst` pure `S`, `u` an atom other than `S` standing for a free variable; all of
`e`, `y`, `β`, `a₂`, `R` arbitrary):
* `gap_unbuildable`: if `Y` lies on `α`'s right spine, no head run goes from `Inst ⬝ N` to
  `S ⬝ S ⬝ y ⬝ (S ⬝ α ⬝ β)`.
* `first_contact_unbuildable`: no head run goes from `Inst ⬝ N ⬝ R` to `S ⬝ (S ⬝ α ⬝ β) ⬝ a₂ ⬝ R`
  (zero steps included).  Both `α` above qualify, so neither design gives an installer.

**Why** (the proof): the last argument `S ⬝ α ⬝ β` was made by a wrap `S ⬝ y₀ ⬝ (S ⬝ α) ⬝ β`; then
`β = N` puts `u` into the closed prefix, and `β = c ⬝ x` makes `x` an earlier last argument with `x` on
the right spine of `S ⬝ α` through a run from `y₁ ⬝ x`.  `x` is `Good`, so `x` sits strictly below
`S ⬝ (S ⬝ S ⬝ N)`; then the two-wrap law on that run fails at `S ⬝ (S ⬝ S ⬝ N)` (`x = N`) or at `Y`
(`x = S ⬝ S ⬝ N`).

**Not proved.**  An installer through a LATER zero-step contact (left part of a left part, …) is not
excluded; `no_installer` stays open.  No `Inst` is built; no endless run.  Nothing about universality.
-/

namespace GapInstall
open ParityStack (Hd)
open SameCopy (ba nn)
open MuPair (mus)
open ReloadKeep (Rt last hd_last)
open Installer (rt_sz sz_wrap keep_prefix hd_zero)
open NoInstallerLate (Good wrap_origin' two_wrap_any no_S_wrap_any good_run good_start sz_u_lt)
open NoInstaller (rt_comp)

theorem y_eq (e u : Term) : mus (ba e (nn u)) 0 =
    S ⬝ (S ⬝ (SteeredLoop.J e ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S ⬝ nn u)) := rfl

theorem pure_hd : ∀ {n : Nat} {a b : Term}, Hd n a b → PureS a → PureS b
  | _, _, _, .refl _, h => h
  | _, _, _, .step h1 _ h3, h => pure_hd h3 (EntryCalc.pure_step h1 h)

theorem pure_rt {a b : Term} (h : Rt a b) (hb : PureS b) : PureS a := by
  induction h with
  | refl _ => exact hb
  | app c _ ih => exact ih (PureS.app_inv hb).2

theorem not_pure_u {u : Term} (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) : ¬ PureS u := fun h => by
  cases h with
  | S => exact hS rfl
  | app => exact hu _ _ rfl

/-- A term with `Y` on its right spine is not pure. -/
theorem not_pure_Y {e u α : Term} (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) (hα : Rt (mus (ba e (nn u)) 0) α) :
    ¬ PureS α := fun h => not_pure_u hu hS (pure_rt ((Rt.app _ (.app _ (.refl _))).trans
  ((Rt.app _ (.app _ (.refl _))).trans hα) : Rt u α) h)

/-- `S ⬝ (S ⬝ S ⬝ N)` on a `Good` term's right spine is impossible. -/
theorem good_node {u q : Term} (hS : u ≠ S) (hg : Good u q) (h : Rt (S ⬝ (S ⬝ S ⬝ nn u)) q) : False := by
  rcases hg S (S ⬝ S) h with h | h | ⟨_, _, h, _⟩
  · simp [nn] at h
  · exact hS h.symm
  · cases h

/-- The second wrapper `S ⬝ M₀` of `Y` does not carry `S ⬝ S ⬝ N`. -/
theorem no_ssn (e u : Term) : ¬ Rt (S ⬝ S ⬝ nn u) (S ⬝ (SteeredLoop.J e ⬝ (S ⬝ S))) := fun h => by
  cases h with
  | app _ h =>
    cases h with
    | app _ h =>
      cases h with
      | app _ h => cases h

/-- **The gap shape is never the last argument before `R`.** -/
theorem gap_unbuildable {n : Nat} {Inst u e y α β : Term} (hP : PureS Inst) (hu : ∀ f x, u ≠ f ⬝ x)
    (hS : u ≠ S) (hα : Rt (mus (ba e (nn u)) 0) α) : ¬ Hd n (Inst ⬝ nn u) (S ⬝ S ⬝ y ⬝ (S ⬝ α ⬝ β)) := by
  intro h
  have hl : Rt (nn u) (S ⬝ α ⬝ β) := hd_last h
  cases hl with
  | refl =>
    have hα' : TransferLoop.sz (S ⬝ (S ⬝ (SteeredLoop.J e ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ u)))) ≤
      TransferLoop.sz S := rt_sz hα
    simp only [TransferLoop.sz] at hα'
    omega
  | app _ hβ =>
    cases hβ with
    | refl =>
      obtain ⟨m, _, y₀, h1, _⟩ := wrap_origin' h (.refl (S ⬝ α ⬝ nn u)) (.refl (nn u))
      have hp := pure_hd (keep_prefix h1) hP
      exact not_pure_Y hu hS hα (PureS.app_inv (PureS.app_inv hp).2).2
    | app c hx =>
      rename_i x
      obtain ⟨_, _, y₀, h1, _⟩ := wrap_origin' h (.refl (S ⬝ α ⬝ (c ⬝ x))) (.app c hx)
      obtain ⟨_, k, y₁, h2, h3⟩ := wrap_origin' h1 (.refl (c ⬝ x)) hx
      have hg : Good u x := good_run hu (good_start Inst u) h2
      cases k with
      | zero =>
        have e0 := hd_zero h3
        injection e0 with _ e1
        exact sz_wrap c x (Nat.le_of_eq (congrArg TransferLoop.sz e1).symm)
      | succ k =>
        cases h3 with
        | step hs _ h4 =>
          simp only [step?, Option.some.injEq] at hs
          subst hs
          have h5 := keep_prefix h4
          have hY : Rt (mus (ba e (nn u)) 0) (S ⬝ α) := .app S hα
          have hN : Rt (S ⬝ (S ⬝ S ⬝ nn u)) (mus (ba e (nn u)) 0) := .app _ (.refl _)
          rcases rt_comp (hd_last h5) hY with hxY | hYx
          · rw [y_eq] at hxY
            cases hxY with
            | refl => exact good_node hS hg (.app _ (.refl _))
            | app _ h6 =>
              cases h6 with
              | refl => exact good_node hS hg (.refl _)
              | app _ h7 =>
                cases h7 with
                | refl =>
                  rcases two_wrap_any (Z := S ⬝ (S ⬝ (SteeredLoop.J e ⬝ (S ⬝ S)))) (Kw := S) h5 (.refl _) hY
                    with e2 | ⟨_, _, e2, h8⟩
                  · injection e2 with e3; cases e3
                  · injection e2 with _ e3; subst e3; exact no_ssn e u h8
                | app _ h8 =>
                  cases h8 with
                  | refl => exact no_S_wrap_any h5 (.refl _) (fun h => by cases h) (hN.trans hY)
                  | app _ h9 =>
                    have := rt_sz (hx.trans h9)
                    have := sz_u_lt u
                    omega
          · exact good_node hS (hg.mono hYx) hN

/-- **R's first use cannot be the gap's contact** (zero steps included). -/
theorem first_contact_unbuildable {n : Nat} {Inst u e α β a₂ R : Term} (hP : PureS Inst)
    (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) (hα : Rt (mus (ba e (nn u)) 0) α) :
    ¬ Hd n (Inst ⬝ nn u ⬝ R) (S ⬝ (S ⬝ α ⬝ β) ⬝ a₂ ⬝ R) := fun h => by
  have h1 := keep_prefix h
  cases n with
  | zero =>
    have e0 := hd_zero h1
    injection e0 with e1
    subst e1
    exact not_pure_Y hu hS hα (PureS.app_inv (PureS.app_inv (PureS.app_inv hP).2).1).2
  | succ n =>
    obtain ⟨y, _, h2⟩ := ReloadFix.hd_two h1
    exact gap_unbuildable hP hu hS hα h2

/-- Both designs carry `Y` on `α`'s right spine. -/
theorem gap_alpha (e u : Term) : Rt (mus (ba e (nn u)) 0)
    (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (Launch.T3 ⬝ mus (ba e (nn u)) 0))) := .app _ (.app _ (.app _ (.refl _)))
theorem cb_alpha (e u : Term) : Rt (mus (ba e (nn u)) 0)
    (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (Launch.T3 ⬝ mus (ba e (nn u)) 0))) := .app _ (.app _ (.app _ (.refl _)))

end GapInstall
