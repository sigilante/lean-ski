import Ski.ClosureV
open Term HnfS

/-!
# Goal Q, stage 11 (cont.): the routes by which `V` could enter `Cl (Inst ⬝ N)`

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal Q, stage 11).  `V = S (T3 Y)`, `Y = mus (ba e N) 0`.

**Proved here** (`Inst` pure, `u` an atom other than `S`; `R` an atom with `R ≠ S`, `R ≠ u`; `e`, `rest` arbitrary; `W = hl (mus (ba e N) 0) R`; `cl_cases` is one-level inversion, not an induction principle):
* `cl_cases`: a member of `Cl q₀` is `q₀`, or is reached in ≥ 1 head step from a member, or is a part
  of a two-argument `S` member.
* `installer_route`: if the head run from `Inst ⬝ N ⬝ R` reaches `R ⬝ W ⬝ rest`, then some member of
  `Cl (Inst ⬝ N)` has last argument `V` or `T3 Y`, or some pair `S V b` / `S a V` is a part of a
  two-argument `S` member of `Cl (Inst ⬝ N)`.

**Not proved.**  Neither route is excluded, so `V ∉ Cl (Inst ⬝ N)` and `no_installer` stay open.
Nothing about universality.
-/

namespace ClosureRoute
open ParityStack (Hd)
open SameCopy (ba nn)
open MuPair (mus)
open Launch (T3)
open FirstReader (hl)
open ReloadKeep (Rt last)
open NoInstallerAll (Cl)

/-- The three ways into `Cl`. -/
theorem cl_cases {q₀ t : Term} (h : Cl q₀ t) :
    t = q₀ ∨ (∃ m n, Cl q₀ m ∧ Hd (n + 1) m t) ∨
    ∃ c d, Cl q₀ (S ⬝ c ⬝ d) ∧ (t = c ∨ t = d) := by
  induction h with
  | base => exact .inl rfl
  | @run n _ _ h1 h2 ih =>
    cases n with
    | zero => have e := Installer.hd_zero h2; subst e; exact ih
    | succ k => exact .inr (.inl ⟨_, k, h1, h2⟩)
  | left h1 _ => exact .inr (.inr ⟨_, _, h1, .inl rfl⟩)
  | right h1 _ => exact .inr (.inr ⟨_, _, h1, .inr rfl⟩)

/-- **The routes left for an installer.** -/
theorem installer_route {n : Nat} {Inst u e R rest : Term} (hP : PureS Inst)
    (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) (hR : ∀ f x, R ≠ f ⬝ x) (hRS : R ≠ S) (hRu : R ≠ u)
    (h : Hd n (Inst ⬝ nn u ⬝ R) (R ⬝ hl (mus (ba e (nn u)) 0) R ⬝ rest)) :
    (∃ m, Cl (Inst ⬝ nn u) m ∧
      (last m = S ⬝ (T3 ⬝ mus (ba e (nn u)) 0) ∨ last m = T3 ⬝ mus (ba e (nn u)) 0)) ∨
    ∃ c d P, Cl (Inst ⬝ nn u) (S ⬝ c ⬝ d) ∧ (P = c ∨ P = d) ∧
      ((∃ b, P = S ⬝ (S ⬝ (T3 ⬝ mus (ba e (nn u)) 0)) ⬝ b) ∨
        ∃ a, P = S ⬝ a ⬝ (S ⬝ (T3 ⬝ mus (ba e (nn u)) 0))) := by
  have hVi : ¬ PureS (S ⬝ (T3 ⬝ mus (ba e (nn u)) 0)) :=
    GapInstall.not_pure_Y hu hS (.app S (.app T3 (.refl _)))
  rcases NoInstallerAll.installer_needs_pair hP hu hR hRS hRu h with ⟨b, hb⟩ | ⟨a, ha⟩
  · rcases cl_cases hb with e0 | ⟨m, k, hm, hk⟩ | ⟨c, d, hcd, hp⟩
    · injection e0 with e1 _
      rw [← e1] at hP
      exact (hVi (PureS.app_inv hP).2).elim
    · exact .inl ⟨m, hm, ClosureV.v_part hu hk (.inl rfl)⟩
    · exact .inr ⟨c, d, _, hcd, hp, .inl ⟨b, rfl⟩⟩
  · rcases cl_cases ha with e0 | ⟨m, k, hm, hk⟩ | ⟨c, d, hcd, hp⟩
    · injection e0 with _ e1
      simp [nn] at e1
    · exact .inl ⟨m, hm, ClosureV.v_part hu hk (.inr rfl)⟩
    · exact .inr ⟨c, d, _, hcd, hp, .inr ⟨a, rfl⟩⟩

end ClosureRoute
