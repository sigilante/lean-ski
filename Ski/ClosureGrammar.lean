import Ski.ClosureRoute
open Term HnfS

/-!
# Goal Q, stage 12: an induction over `Cl` merging both installer routes into one

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal Q, stage 12).  `N = nn u`, `V = S (T3 Y)`,
`Y = mus (ba e N) 0`.  `Good u q` (from `NoInstallerLate`): every node `Z ⬝ (Kw ⬝ N)` on `q`'s right
spine, `q` itself included, has `Z = N`, `Z = u`, or `Z = y ⬝ a'` with `N` on `a'`'s right spine.

**Proved here** (`u` an atom other than `S`; `Inst` pure; `R` an atom, `R ≠ S`, `R ≠ u`; `e`, `rest` any):
* `good_step`, `good_hd`: `Good u` of the WHOLE term is kept by every head step and run.
* `good_pure`: pure terms are `Good`.  `not_good_V`: `V` is not `Good`.
* `cl_nested` (induction on the `Cl` derivation): for every member `t` of `Cl (Inst ⬝ N)`, if `t` is not
  `Good`, or `t = S a b` with `a` not `Good`, then some `S c d` with `c` not `Good` is a direct part of a
  two-argument `S` member of `Cl (Inst ⬝ N)`.
* `installer_nested`: so an installer (head run `Inst ⬝ N ⬝ R ↠ R ⬝ W ⬝ rest`) gives such an `S c d`.
  Both routes of `ClosureRoute.installer_route` reduce to this one route.

**Not proved.**  That no such nested part exists; hence `no_installer` stays open.  `Good` is NOT kept by
left parts of members obtained as parts (zero steps): that is exactly the remaining gap.  Nothing about
universality.
-/

namespace ClosureGrammar
open ParityStack (Hd)
open SameCopy (ba nn)
open MuPair (mus)
open Launch (T3)
open FirstReader (hl)
open ParityReader (hdS)
open ReloadKeep (Rt last)
open NoInstallerAll (Cl)
open NoInstallerLate (Good CX cx_of_rt)
open ClosureV (rt_inv)

/-- `Good u` of the whole term survives one head step. -/
theorem good_step {u t t' : Term} (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) (hh : hdS t = true)
    (hs : step? t = some t') (hg : Good u t) : Good u t' := by
  intro Z Kw hz
  rcases ReloadFix.step_cases hh hs with ⟨y, z, x, rfl, rfl⟩ | ⟨f, x0, f', rfl, rfl, hf, h1⟩
  · rcases rt_inv hz with e | h2
    · injection e with e1 e2
      injection e2 with _ e3
      subst e1; subst e3
      exact .inr (.inr ⟨y, _, rfl, .refl _⟩)
    · rcases rt_inv h2 with e | h3
      · injection e with e1 e2
        subst e1; subst e2
        rcases hg (S ⬝ y ⬝ Z) Kw (.refl _) with e | e | ⟨y', a', e, hr⟩
        · unfold nn at e
          injection e with _ e4
          exact .inr (.inl e4)
        · exact (hu _ _ e.symm).elim
        · injection e with _ e4
          subst e4
          exact cx_of_rt hr
      · exact hg Z Kw (.app _ h3)
  · rcases rt_inv hz with e | h2
    · injection e with e1 e2
      subst e1; subst e2
      rcases hg f Kw (.refl _) with e | e | ⟨y', a', e, hr⟩
      · subst e; simp [step?, nn] at h1
      · subst e
        cases f with
        | app p q => exact (hu p q rfl).elim
        | S => exact (hS rfl).elim
        | K => simp [hdS] at hf
        | I => simp [hdS] at hf
      · subst e
        rcases ReloadFix.step_cases hf h1 with ⟨y1, z1, x1, e, rfl⟩ | ⟨f2, x2, f2', e, rfl, _, _⟩
        · injection e with _ e5
          subst e5
          exact .inr (.inr ⟨_, _, rfl, .app z1 hr⟩)
        · injection e with _ e5
          subst e5
          exact .inr (.inr ⟨_, _, rfl, hr⟩)
    · exact hg Z Kw (.app _ h2)

theorem good_hd {u : Term} (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) :
    ∀ {n : Nat} {a b : Term}, Hd n a b → Good u a → Good u b
  | _, _, _, .refl _, h => h
  | _, _, _, .step h1 h2 h3, h => good_hd hu hS h3 (good_step hu hS h2 h1 h)

theorem good_pure {u a : Term} (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) (ha : PureS a) : Good u a :=
  fun _ _ hz => (GapInstall.not_pure_u hu hS
    (PureS.app_inv (PureS.app_inv (PureS.app_inv (GapInstall.pure_rt hz ha)).2).2).2).elim

theorem not_good_V {u : Term} (hS : u ≠ S) (e : Term) :
    ¬ Good u (S ⬝ (T3 ⬝ mus (ba e (nn u)) 0)) := fun hg =>
  GapInstall.good_node hS hg (NoInstallerLate.rt_W e u)

/-- The single remaining route: a non-`Good` left part `c` of an `S c d` that is a direct part of a
two-argument `S` member of `Cl q₀`. -/
def Nested (u q₀ : Term) : Prop :=
  ∃ c d A B, Cl q₀ (S ⬝ A ⬝ B) ∧ (S ⬝ c ⬝ d = A ∨ S ⬝ c ⬝ d = B) ∧ ¬ Good u c

/-- **Induction over `Cl`.** -/
theorem cl_nested {Inst u t : Term} (hP : PureS Inst) (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S)
    (h : Cl (Inst ⬝ nn u) t) :
    (¬ Good u t → Nested u (Inst ⬝ nn u)) ∧
    (∀ a b, t = S ⬝ a ⬝ b → ¬ Good u a → Nested u (Inst ⬝ nn u)) := by
  induction h with
  | base =>
    refine ⟨fun hn => (hn (NoInstallerLate.good_start Inst u)).elim, fun a b e hn => ?_⟩
    injection e with e1 _
    rw [e1] at hP
    exact (hn (good_pure hu hS (PureS.app_inv hP).2)).elim
  | @run n m' m h1 h2 ih =>
    refine ⟨fun hn => ih.1 (fun hg => hn (good_hd hu hS h2 hg)), fun a b e hn => ?_⟩
    subst e
    cases n with
    | zero => have e0 := Installer.hd_zero h2; subst e0; exact ih.2 a b rfl hn
    | succ k =>
      obtain ⟨y, _, h3, _⟩ := ClosureV.two_reached h2
      exact ih.1 (fun hg => hn ((good_hd hu hS h3 hg).mono (.app _ (.refl _))))
  | @left a b h1 ih =>
    refine ⟨fun hn => ih.2 a b rfl hn, fun c d e hn => ?_⟩
    exact ⟨c, d, a, b, h1, .inl e.symm, hn⟩
  | @right a b h1 ih =>
    refine ⟨fun hn => ih.1 (fun hg => hn (hg.mono (.app _ (.refl _)))), fun c d e hn => ?_⟩
    exact ⟨c, d, a, b, h1, .inr e.symm, hn⟩

/-- **Both installer routes reduce to `Nested`.** -/
theorem installer_nested {n : Nat} {Inst u e R rest : Term} (hP : PureS Inst)
    (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) (hR : ∀ f x, R ≠ f ⬝ x) (hRS : R ≠ S) (hRu : R ≠ u)
    (h : Hd n (Inst ⬝ nn u ⬝ R) (R ⬝ hl (mus (ba e (nn u)) 0) R ⬝ rest)) :
    Nested u (Inst ⬝ nn u) :=
  (cl_nested hP hu hS (NoInstallerAll.installer_needs_cl hP hu hR hRS hRu h)).1 (not_good_V hS e)

end ClosureGrammar
