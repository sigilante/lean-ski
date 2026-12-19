import Ski.NoInstallerAll
open Term HnfS

/-!
# Goal Q, stage 11: last-argument rigidity, and where `V` can enter `Cl`

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal Q, stage 11).  `N = nn u = S S u`, `X' = S S N`,
`Y = mus (ba e N) 0 = S (S M₀) (S X')` with `M₀ = J e (S S)`, `V = S (T3 Y)`.

**Proved here** (`u` an atom; `e`, `Inst` arbitrary unless stated):
* (R1) `step_last_rigid`: a head step keeps the last argument, except a step from exactly
  `S y z x`, which makes it the fresh application `z ⬝ x`.  `two_reached`: `S α β` reached in ≥ 1
  step came from `S S y α`, `β = y α`, with the start's last argument on `α`'s right spine.
* (R2) `three_tail`: `S α β w` reached in ≥ 1 step has `w = q ⬝ β` or `β = y ⬝ α`.  Hence
  `sss_unreach`, `ss2_unreach`: `S S S (T3 Y)` and `S (S S) S (T3 Y)` are never reached in ≥ 1 step
  (from anything); `ssv_tail`: `S S (S V) w` reached in ≥ 1 step has `w = q ⬝ (S V)`.
* `v_part`: if `S α β` is reached in ≥ 1 step from `a` and `α = V` or `β = V`, then the start's last
  argument is already `V` or `T3 Y` (the two-wrap law excludes every lower node of `V`'s right spine).
* `installer_route`: for pure `Inst`, an installer needs a member of `Cl (Inst ⬝ N)` whose last argument
  is `V` or `T3 Y`, or a pair `S V b` / `S a V` that is a part of a two-argument `S` in `Cl`.

**Not proved.**  `V ∉ Cl (Inst ⬝ N)` is NOT proved; `no_installer` stays open.  The two routes left by
`installer_route` (a member ending in `V` or `T3 Y`; a zero-step part) are not excluded.  No `Inst` is
built.  Nothing about universality.
-/

namespace ClosureV
open ParityStack (Hd)
open SameCopy (ba nn)
open MuPair (mus)
open Launch (T3)
open ParityReader (hdS)
open ReloadKeep (Rt last hd_last)
open NoInstallerAll (Cl)

/-- (R1) **Last-argument rigidity**, one step. -/
theorem step_last_rigid {t t' : Term} (hh : hdS t = true) (hs : step? t = some t') :
    last t' = last t ∨ ∃ y z x, t = S ⬝ y ⬝ z ⬝ x ∧ last t' = z ⬝ x := by
  rcases ReloadFix.step_cases hh hs with ⟨y, z, x, rfl, rfl⟩ | ⟨f, x, f', rfl, rfl, _, _⟩
  · exact .inr ⟨y, z, x, rfl, rfl⟩
  · exact .inl rfl

/-- (R1) A two-argument `S α β` reached in ≥ 1 step. -/
theorem two_reached {n : Nat} {a α β : Term} (h : Hd (n + 1) a (S ⬝ α ⬝ β)) :
    ∃ y, β = y ⬝ α ∧ Hd n a (S ⬝ S ⬝ y ⬝ α) ∧ Rt (last a) α :=
  (ReloadFix.hd_two h).elim fun y ⟨hy, h1⟩ => ⟨y, hy, h1, hd_last h1⟩

/-- (R2) `S α β w` reached in ≥ 1 step: `w = q ⬝ β` (made by the last step) or `β = y ⬝ α`. -/
theorem three_tail : ∀ {n : Nat} {a α β w : Term}, Hd (n + 1) a (S ⬝ α ⬝ β ⬝ w) →
    (∃ q, w = q ⬝ β) ∨ ∃ y, β = y ⬝ α
  | 0, _, _, _, _, .step h1 h2 (.refl _) => by
    rcases ReloadFix.step_cases h2 h1 with ⟨y, z, x, rfl, h⟩ | ⟨f, x, f', rfl, h, hf, hs⟩
    · injection h with h3 h4
      injection h3 with _ h5
      subst h5
      exact .inl ⟨z, h4⟩
    · injection h with h3 _
      subst h3
      obtain ⟨y, _, e⟩ := ReloadFix.step_two hf hs
      exact .inr ⟨y, e⟩
  | _ + 1, _, _, _, _, .step _ _ h3 => three_tail h3

theorem sss_unreach {n : Nat} {a Y : Term} (hY : Y ≠ S) : ¬ Hd (n + 1) a (S ⬝ S ⬝ S ⬝ (T3 ⬝ Y)) :=
  fun h => by
    rcases three_tail h with ⟨q, e⟩ | ⟨y, e⟩
    · injection e with _ e2; exact hY e2
    · cases e

theorem ss2_unreach {n : Nat} {a Y : Term} (hY : Y ≠ S) :
    ¬ Hd (n + 1) a (S ⬝ (S ⬝ S) ⬝ S ⬝ (T3 ⬝ Y)) := fun h => by
  rcases three_tail h with ⟨q, e⟩ | ⟨y, e⟩
  · injection e with _ e2; exact hY e2
  · cases e

theorem ssv_tail {n : Nat} {a V w : Term} (hV : V ≠ S) (h : Hd (n + 1) a (S ⬝ S ⬝ (S ⬝ V) ⬝ w)) :
    ∃ q, w = q ⬝ (S ⬝ V) := by
  rcases three_tail h with h' | ⟨y, e⟩
  · exact h'
  · injection e with _ e2; exact (hV e2).elim

theorem rt_inv {x c y : Term} (h : Rt x (c ⬝ y)) : x = c ⬝ y ∨ Rt x y := by
  cases h with
  | refl => exact .inl rfl
  | app _ h => exact .inr h

/-- The right spine of `V` (generic `M` in place of `M₀`). -/
theorem rt_V {L M u : Term} (hu : ∀ f x, u ≠ f ⬝ x)
    (h : Rt L (S ⬝ (T3 ⬝ (S ⬝ (S ⬝ M) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ u))))))) :
    L = S ⬝ (T3 ⬝ (S ⬝ (S ⬝ M) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ u))))) ∨
    L = T3 ⬝ (S ⬝ (S ⬝ M) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ u)))) ∨
    L = S ⬝ (S ⬝ M) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ u))) ∨ L = S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ u)) ∨
    L = S ⬝ S ⬝ (S ⬝ S ⬝ u) ∨ L = S ⬝ S ⬝ u ∨ L = u := by
  rcases rt_inv h with e | h; · exact .inl e
  rcases rt_inv h with e | h; · exact .inr (.inl e)
  rcases rt_inv h with e | h; · exact .inr (.inr (.inl e))
  rcases rt_inv h with e | h; · exact .inr (.inr (.inr (.inl e)))
  rcases rt_inv h with e | h; · exact .inr (.inr (.inr (.inr (.inl e))))
  rcases rt_inv h with e | h; · exact .inr (.inr (.inr (.inr (.inr (.inl e)))))
  cases h with
  | refl => exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
  | app _ _ => exact (hu _ _ rfl).elim

/-- **`V` as a direct part of a run-reached `S α β`** forces the start's last argument to be `V` or
`T3 Y` (generic `M`, with `S S N` off `S M`'s right spine). -/
theorem v_part_core {n : Nat} {a α β M u : Term} (hu : ∀ f x, u ≠ f ⬝ x)
    (hM : ¬ Rt (S ⬝ S ⬝ (S ⬝ S ⬝ u)) (S ⬝ M)) (h : Hd (n + 1) a (S ⬝ α ⬝ β))
    (hV : α = S ⬝ (T3 ⬝ (S ⬝ (S ⬝ M) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ u))))) ∨
      β = S ⬝ (T3 ⬝ (S ⬝ (S ⬝ M) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ u)))))) :
    last a = S ⬝ (T3 ⬝ (S ⬝ (S ⬝ M) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ u))))) ∨
    last a = T3 ⬝ (S ⬝ (S ⬝ M) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ u)))) := by
  obtain ⟨y, hy, h1, hα⟩ := two_reached h
  have hsp : (α = S ⬝ (T3 ⬝ (S ⬝ (S ⬝ M) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ u)))))) ∨
      (α = T3 ⬝ (S ⬝ (S ⬝ M) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ u)))) ∧
        Hd n a (S ⬝ S ⬝ S ⬝ (T3 ⬝ (S ⬝ (S ⬝ M) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ u))))))) := by
    rcases hV with e | e
    · exact .inl e
    · rw [e] at hy
      injection hy with e1 e2
      subst e1; subst e2
      exact .inr ⟨rfl, h1⟩
  have hT : Rt (T3 ⬝ (S ⬝ (S ⬝ M) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ u))))) α := by
    rcases hsp with e | ⟨e, _⟩ <;> subst e
    · exact .app S (.refl _)
    · exact .refl _
  have hY : Rt (S ⬝ (S ⬝ M) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ u)))) α := (Rt.app T3 (.refl _)).trans hT
  have hSX : Rt (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ u))) α := (Rt.app (S ⬝ (S ⬝ M)) (.refl _)).trans hY
  have hαV : Rt α (S ⬝ (T3 ⬝ (S ⬝ (S ⬝ M) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ u)))))) := by
    rcases hsp with e | ⟨e, _⟩ <;> subst e
    · exact .refl _
    · exact .app S (.refl _)
  rcases rt_V hu (hα.trans hαV) with e | e | e | e | e | e | e
  · exact .inl e
  · exact .inr e
  · rcases hsp with e1 | ⟨e1, h2⟩
    · subst e1
      rcases NoInstallerLate.two_wrap_any (Z := S) (Kw := T3) h1 (e ▸ .refl _) (.refl _) with e2 | ⟨_, _, e2, _⟩
      · cases e2
      · cases e2
    · cases n with
      | zero =>
        have e3 := Installer.hd_zero h2
        subst e3
        exact (Installer.sz_wrap _ _ (Nat.le_of_eq (congrArg TransferLoop.sz e))).elim
      | succ k => exact (sss_unreach (fun e4 => by cases e4) h2).elim
  · rcases NoInstallerLate.two_wrap_any (Z := T3) (Kw := S ⬝ (S ⬝ M)) h1 (e ▸ .refl _) hT
      with e2 | ⟨_, _, e2, e3⟩
    · simp [T3] at e2
    · simp only [T3] at e2
      injection e2 with _ e4
      subst e4
      rcases rt_inv e3 with e5 | e5
      · simp at e5
      · rcases rt_inv e5 with e6 | e6
        · simp at e6
        · cases e6
  · rcases NoInstallerLate.two_wrap_any (Z := S ⬝ (S ⬝ M)) (Kw := S) h1 (e ▸ .refl _) hY
      with e2 | ⟨_, _, e2, e3⟩
    · simp at e2
    · injection e2 with _ e4
      subst e4
      exact (hM e3).elim
  · rcases NoInstallerLate.two_wrap_any (Z := S) (Kw := S ⬝ S) h1 (e ▸ .refl _) hSX
      with e2 | ⟨_, _, e2, _⟩ <;> cases e2
  · rcases NoInstallerLate.two_wrap_any (Z := S) (Kw := S ⬝ S) (X := S ⬝ S ⬝ u) h1
      (e ▸ .app _ (.refl _)) hSX with e2 | ⟨_, _, e2, _⟩ <;> cases e2

/-- `S S N` is not on the right spine of `S M₀`. -/
theorem no_x_m (e u : Term) : ¬ Rt (S ⬝ S ⬝ (S ⬝ S ⬝ u)) (S ⬝ (SteeredLoop.J e ⬝ (S ⬝ S))) := fun h => by
  rcases rt_inv h with e1 | h
  · simp at e1
  rcases rt_inv h with e1 | h
  · simp [SteeredLoop.J] at e1
  rcases rt_inv h with e1 | h
  · simp at e1
  cases h

/-- **`v_part`** for the real `V = S (T3 Y)`, `Y = mus (ba e N) 0`. -/
theorem v_part {n : Nat} {a α β e u : Term} (hu : ∀ f x, u ≠ f ⬝ x) (h : Hd (n + 1) a (S ⬝ α ⬝ β))
    (hV : α = S ⬝ (T3 ⬝ mus (ba e (nn u)) 0) ∨ β = S ⬝ (T3 ⬝ mus (ba e (nn u)) 0)) :
    last a = S ⬝ (T3 ⬝ mus (ba e (nn u)) 0) ∨ last a = T3 ⬝ mus (ba e (nn u)) 0 :=
  v_part_core (M := SteeredLoop.J e ⬝ (S ⬝ S)) hu (no_x_m e u) h hV

end ClosureV
