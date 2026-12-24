import Ski.FireTwoState27

/-!
# First-Firing Minimality for the `Aperiodic3` Shield (`exact step 3`)

`Ski.FireTwoState27` proves that `shield u` fires `ap3Aut = 2` **at** head step `3` when
`ap3Aut.eval u = 0` (`shield_fires_3_of_ap3_zero`), and its docstrings describe that as firing at
*exact* step `3`. The word *exact* asserts more than that theorem: `Fire` unfolds, via
`FireSemidec.fire_iff`, to `∃ n, ω (orb n t) = a`, so "exact step `3`" additionally requires that
no earlier step fires. Nothing in `Ski.FireTwoState27` or its imports establishes that:
`FireCertComplete.shield_preamble` excludes early steps only on the branch
`ap3Aut.eval u = 1`, and there is no analogue for `ap3Aut.eval u = 0`.

This module supplies the missing half and so makes *exact* a theorem rather than a reading:

* `shield_not_fires_before_3` --- for `ap3Aut.eval u = 0`, no `j < 3` has
  `ap3Aut.obs (orb j (shield u)) = 2`;
* `shield_first_fire_eq_3` --- the conjunction with `shield_fires_3_of_ap3_zero`, which is the
  statement the word *exact* names;
* `shield_sPow_first_fire_eq_3` --- the same for the parametric family `shield (sPow k (S ⬝ S))`
  at odd `k`, which is the family `FireTwoState27.shield_parity_fire_iff` is about.

The proof needs no new idea. `TreeAut.eval` is a homomorphism on the application tree, so
`ap3Aut.eval (orb j (shield u))` is a function of `ap3Aut.eval u` alone; the orbit terms for
`j = 1, 2` are already computed inside `shield_fires_3_of_ap3_zero`, and `ap3Aut` sends every
application whose right argument evaluates to `2` to `0`. Concretely, with `ap3Aut.eval u = 0`:
`eval (shY u) = 2`, hence `eval (orb 0 (shield u)) = 0`, `eval (orb 1 (shield u)) = 0` and
`eval (orb 2 (shield u)) = 1` --- none of them `2`, and `eval (orb 3 (shield u)) = 2`.
-/

namespace FireStep3

set_option autoImplicit false

open Term HnfS HnfSound Univwild FireSemidec FireDecidable FireUnbounded FireTwoState
  FireNonCollapsing FireCertComplete FireTwoState27

/-- With `ap3Aut.eval u = 0`, the shield's own state is `0`: the envelope's last argument
`shY u` evaluates to `2`, and `ap3Aut` sends `x ⬝ 2` to `0`. -/
theorem eval_shY_of_zero {u : Term} (hu0 : ap3Aut.eval u = ⟨0, by decide⟩) :
    ap3Aut.eval (shY u) = ⟨2, by decide⟩ := by
  show ap3Aut.app (ap3Aut.eval (S ⬝ S)) (ap3Aut.eval u) = ⟨2, by decide⟩
  rw [hu0]; rfl

/-- Step `0`: `shield u` itself is in state `0`. -/
theorem eval_orb_zero {u : Term} (hu0 : ap3Aut.eval u = ⟨0, by decide⟩) :
    ap3Aut.eval (orb 0 (shield u)) = ⟨0, by decide⟩ := by
  have hY := eval_shY_of_zero hu0
  show ap3Aut.app (ap3Aut.eval (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S)))) (ap3Aut.eval (shY u))
      = ⟨0, by decide⟩
  rw [hY]; rfl

/-- Step `1`: the first head reduct is in state `0`. -/
theorem eval_orb_one {u : Term} (hu : PureS u) (hu0 : ap3Aut.eval u = ⟨0, by decide⟩) :
    ap3Aut.eval (orb 1 (shield u)) = ⟨0, by decide⟩ := by
  have hY := eval_shY_of_zero hu0
  have e1 : orb 1 (shield u) =
            S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝ shY u :=
    orb_one_S_apps (L := [shY u]) (shield_pure hu)
  rw [e1]
  show ap3Aut.app (ap3Aut.app (ap3Aut.app (ap3Aut.eval S) (ap3Aut.eval (S ⬝ S ⬝ (S ⬝ S))))
       (ap3Aut.eval (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (ap3Aut.eval (shY u)) = ⟨0, by decide⟩
  rw [hY]; rfl

/-- Step `2`: the second head reduct is in state `1`. -/
theorem eval_orb_two {u : Term} (hu : PureS u) (hu0 : ap3Aut.eval u = ⟨0, by decide⟩) :
    ap3Aut.eval (orb 2 (shield u)) = ⟨1, by decide⟩ := by
  have hY := eval_shY_of_zero hu0
  have hp0 : PureS (shield u) := shield_pure hu
  have e1 : orb 1 (shield u) =
            S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝ shY u :=
    orb_one_S_apps (L := [shY u]) hp0
  have hp1 := e1 ▸ orb_pure hp0 1
  have e2 : orb 1 (S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝ shY u) =
            shX u ⬝ shA u 0 := orb_one_S_apps (L := []) hp1
  have o2 : orb 2 (shield u) = shX u ⬝ shA u 0 := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add, e1, e2]
  rw [o2]
  have hX : ap3Aut.eval (shX u) = ⟨0, by decide⟩ := by
    show ap3Aut.app (ap3Aut.eval (S ⬝ S ⬝ (S ⬝ S))) (ap3Aut.eval (shY u)) = ⟨0, by decide⟩
    rw [hY]; rfl
  have hA0 : ap3Aut.eval (shA u 0) = ⟨0, by decide⟩ := by
    show ap3Aut.app (ap3Aut.eval (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)))) (ap3Aut.eval (shY u)) = ⟨0, by decide⟩
    rw [hY]; rfl
  show ap3Aut.app (ap3Aut.eval (shX u)) (ap3Aut.eval (shA u 0)) = ⟨1, by decide⟩
  rw [hX, hA0]; rfl

/-- **No early firing.** For `PureS u` with `ap3Aut.eval u = 0`, the shield does not reach
`ap3Aut = 2` at any head step before `3`. -/
theorem shield_not_fires_before_3 {u : Term} (hu : PureS u)
    (hu0 : ap3Aut.eval u = ⟨0, by decide⟩) :
    ∀ j, j < 3 → ap3Aut.obs (orb j (shield u)) ≠ ⟨2, by decide⟩ := by
  intro j hj
  rcases j with _ | _ | _ | j
  · show ap3Aut.eval (orb 0 (shield u)) ≠ ⟨2, by decide⟩
    rw [eval_orb_zero hu0]; decide
  · show ap3Aut.eval (orb 1 (shield u)) ≠ ⟨2, by decide⟩
    rw [eval_orb_one hu hu0]; decide
  · show ap3Aut.eval (orb 2 (shield u)) ≠ ⟨2, by decide⟩
    rw [eval_orb_two hu hu0]; decide
  · exact absurd hj (by omega)

/-- **`shield u` fires `ap3Aut = 2` at exact step `3`.** This is the statement the word
*exact* names: step `3` fires and no earlier step does. -/
theorem shield_first_fire_eq_3 {u : Term} (hu : PureS u)
    (hu0 : ap3Aut.eval u = ⟨0, by decide⟩) :
    ap3Aut.obs (orb 3 (shield u)) = ⟨2, by decide⟩ ∧
      ∀ j, j < 3 → ap3Aut.obs (orb j (shield u)) ≠ ⟨2, by decide⟩ :=
  ⟨shield_fires_3_of_ap3_zero hu hu0, shield_not_fires_before_3 hu hu0⟩

/-- **The parametric family at odd `k` fires at exact step `3`.** For odd `k`,
`ap3Aut.eval (sPow k (S ⬝ S)) = 0`, so `shield (sPow k (S ⬝ S))` --- which has `fold = 36` for
every `k` (`FireTwoState27.shield_sPow_fold`) --- fires at step `3` and at no earlier step. -/
theorem shield_sPow_first_fire_eq_3 {k : Nat} (hk : k % 2 = 1) :
    ap3Aut.obs (orb 3 (shield (sPow k (S ⬝ S)))) = ⟨2, by decide⟩ ∧
      ∀ j, j < 3 → ap3Aut.obs (orb j (shield (sPow k (S ⬝ S)))) ≠ ⟨2, by decide⟩ := by
  have hp := sPow_pure (.app .S .S) k
  have hap : ap3Aut.eval (sPow k (S ⬝ S)) = ⟨0, by decide⟩ := by
    have h := sPow_SS_ap3 k
    rwa [if_neg (by omega)] at h
  exact shield_first_fire_eq_3 hp hap

end FireStep3
