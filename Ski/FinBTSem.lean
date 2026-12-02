import Ski.FinBTBase
import Ski.HnfSound
open Term

/-!
# Half (A) of the FIN_BT structure theorem, relative to the table checks

`M_d` is the 226-state S-algebra of `notes/UNIV-STRUCT-AUTO.md` (learned; how it was learned plays no
role here).  `foldM t` is the value of a closed pure-S term in `M_d`, and `isAcc` its accepting set `F`.

**Half (A)** (`half_a`): if `foldM t ∉ F` then the Böhm tree of `t` is infinite, i.e. `¬ FinBT t`.

`FinBT t` is the inductive "finite Böhm tree" predicate: `t` has no head normal form (a `⊥` leaf), or
`t` reduces to `S`, to `S a` with `FinBT a`, or to `S a b` with `FinBT a` and `FinBT b`.  Remark (not
proved here): by confluence of weak reduction, the head normal form of `t`, when it exists, has a
unique shape and arguments unique up to conversion, so `FinBT t` holds exactly when the Böhm tree of
`t` is finite.  Only the direction used by `half_a` matters for the statement as given: `FinBT` is
the least predicate closed under these rules, so `¬ FinBT t` is the strongest form of "the Böhm tree
is not finite" expressible without choosing hnfs.  The proof is by induction on `FinBT` and uses no
choice.

Everything here is relative to `Checks`, the kernel-checked table conditions; `Ski/FinBT.lean`
discharges them.  The other premise is S1 (`HnfSound.sound`).
-/

namespace MD
open HnfS HnfSound

/-- The kernel-checked table conditions (`FinBTBase`, `FinBTK/`). -/
structure Checks : Prop where
  slaw : ∀ k, k < 904 → slawChunk k = true
  cols : ∀ c, c < 226 → colsRow c = true
  closed : ∀ a, a < 226 → closedRow a = true
  hom : ∀ a, a < 226 → homRow a = true
  acc2 : ∀ x, x < 226 → acc2Row x = true

/-! ## Table facts -/

theorem τ_lt (C : Checks) {a b : Nat} (ha : a < 226) (hb : b < 226) : τ a b < 226 := by
  have h := C.closed a ha
  simp only [closedRow, force_eq, allB_spec] at h
  exact Nat.le_of_ble_eq_true (h b hb)

theorem col_eq (C : Checks) {c y : Nat} (hc : c < 226) (hy : y < 226) : get (colN c) y = τ y c := by
  have h := C.cols c hc
  simp only [colsRow, force_eq] at h
  have h2 := colsIn_spec h y (by rw [rows_len]; exact hy)
  rw [Nat.zero_add] at h2
  exact h2

/-- `M_d` is an S-model: all 226³ = 11,543,176 triples. -/
theorem slaw (C : Checks) {a b c : Nat} (ha : a < 226) (hb : b < 226) (hc : c < 226) :
    τ (τ (τ 0 a) b) c = τ (τ a c) (τ b c) := by
  have h := C.slaw (a * 4 + c / 57) (by omega)
  have e1 : (a * 4 + c / 57) / 4 = a := by omega
  have e2 : (a * 4 + c / 57) % 4 = c / 57 := by omega
  simp only [slawChunk, e1, e2, slawPart, force_eq, allB_spec] at h
  have h2 := h (c % 57) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod c 57] at h2
  have e4 : Nat.ble 226 c = false := by
    cases hh : Nat.ble 226 c with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true hh) (by omega)
  simp only [e4, Bool.false_or, slawIn, allB_spec] at h2
  have h3 : get (colN c) (τ (τ 0 a) b) = τ (τ a c) (get (colN c) b) := Nat.eq_of_beq_eq_true (h2 b hb)
  rw [col_eq C hc (τ_lt C (τ_lt C (by decide) ha) hb), col_eq C hc hb] at h3
  exact h3

theorem hom (C : Checks) {a b : Nat} (ha : a < 226) (hb : b < 226) :
    φM (τ a b) = β (φM a) (φM b) := by
  have h := C.hom a ha
  simp only [homRow, force_eq, allB_spec] at h
  exact Nat.eq_of_beq_eq_true (h b hb)

/-- (ii): `s ∈ F`. -/
theorem acc_s : isAcc 0 = true := by
  have h := acc1B_eq
  simp only [acc1B, Bool.and_eq_true] at h
  exact h.1

/-- (ii): `x ∈ F → s·x ∈ F`. -/
theorem acc_one {x : Nat} (hx : x < 226) (h : isAcc x = true) : isAcc (τ 0 x) = true := by
  have h1 := acc1B_eq
  simp only [acc1B, Bool.and_eq_true, allB_spec] at h1
  have h2 := h1.2 x hx
  rw [h] at h2
  simpa using h2

/-- (ii): `x, y ∈ F → s·x·y ∈ F`. -/
theorem acc_two (C : Checks) {x y : Nat} (hx : x < 226) (hy : y < 226) (h1 : isAcc x = true)
    (h2 : isAcc y = true) : isAcc (τ (τ 0 x) y) = true := by
  have h := C.acc2 x hx
  simp only [acc2Row, h1, force_eq, allB_spec, Bool.not_true, Bool.false_or] at h
  have h3 := h y hy
  rw [h2] at h3
  simpa [τ] using h3

/-- (ii): every element over S1's block ⊥ is in `F`. -/
theorem acc_bot {d : Nat} (hd : d < 226) (h : φM d = 36) : isAcc d = true := by
  have h1 := botB_eq
  simp only [botB, allB_spec] at h1
  have h2 := h1 d hd
  rw [h] at h2
  simpa using h2

/-! ## The fold -/

/-- The value of a term in `M_d` (`K` and `I` are sent to `0`; only pure S-terms matter). -/
def foldM : Term → Nat
  | .S => 0
  | .app f x => τ (foldM f) (foldM x)
  | _ => 0

theorem foldM_lt (C : Checks) {t : Term} (ht : PureS t) : foldM t < 226 := by
  induction ht with
  | S => decide
  | app _ _ ihf ihx => exact τ_lt C ihf ihx

theorem wstep_foldM (C : Checks) {t t' : Term} (h : WStep t t') (ht : PureS t) :
    foldM t' = foldM t := by
  induction h with
  | S f g x =>
    obtain ⟨h1, hx⟩ := ht.app_inv
    obtain ⟨h2, hg⟩ := h1.app_inv
    obtain ⟨_, hf⟩ := h2.app_inv
    simp only [foldM]
    exact (slaw C (foldM_lt C hf) (foldM_lt C hg) (foldM_lt C hx)).symm
  | K x y => exact absurd ht.app_inv.1.app_inv.1 PureS.not_K
  | I x => exact absurd ht.app_inv.1 PureS.not_I
  | left x _ ih => simp only [foldM, ih ht.app_inv.1]
  | right f _ ih => simp only [foldM, ih ht.app_inv.2]

/-- Weak reduction preserves purity. -/
theorem wsteps_pure {t u : Term} (h : WSteps t u) (ht : PureS t) : PureS u := by
  induction h with
  | refl => exact ht
  | step s _ ih => exact ih (wstep_pure s ht).1

/-- `foldM` is invariant under weak reduction (step 1 of the pencil proof). -/
theorem wsteps_foldM (C : Checks) {t u : Term} (h : WSteps t u) (ht : PureS t) :
    foldM u = foldM t := by
  induction h with
  | refl => rfl
  | step h1 _ ih =>
    have hp := (wstep_pure h1 ht).1
    exact (ih hp).trans (wstep_foldM C h1 ht)

/-- S1's 38-block model is a quotient of `M_d`. -/
theorem fold_eq (C : Checks) {t : Term} (ht : PureS t) : fold t = φM (foldM t) := by
  induction ht with
  | S => exact phi0.symm
  | @app f x hf hx ihf ihx =>
    simp only [fold, foldM]
    rw [hom C (foldM_lt C hf) (foldM_lt C hx), ihf, ihx]

/-! ## Finite Böhm trees and half (A) -/

/-- `t` has a finite Böhm tree (see the module docstring). -/
inductive FinBT : Term → Prop
  | bot {t : Term} : ¬ HasHnf t → FinBT t
  | s {t : Term} : WSteps t S → FinBT t
  | s1 {t a : Term} : WSteps t (S ⬝ a) → FinBT a → FinBT t
  | s2 {t a b : Term} : WSteps t (S ⬝ a ⬝ b) → FinBT a → FinBT b → FinBT t

/-- A rejected term has an hnf (step 2: its S1 block is not ⊥, then S1). -/
theorem rejected_hasHnf (C : Checks) {t : Term} (ht : PureS t) (hr : isAcc (foldM t) = false) :
    HasHnf t := by
  apply sound t ht
  intro h36
  rw [fold_eq C ht] at h36
  rw [acc_bot (foldM_lt C ht) h36] at hr
  exact Bool.noConfusion hr

/-- **Half (A), relative to the table checks.**  If `M_d` rejects a closed pure-S term, its Böhm tree
is not finite. -/
theorem half_a_of (C : Checks) {t : Term} (ht : PureS t) (hr : isAcc (foldM t) = false) :
    ¬ FinBT t := by
  intro hf
  induction hf with
  | bot hn => exact hn (rejected_hasHnf C ht hr)
  | s h =>
    rw [← wsteps_foldM C h ht] at hr
    rw [show foldM S = 0 from rfl, acc_s] at hr
    exact Bool.noConfusion hr
  | @s1 t a h _ iha =>
    have hp := wsteps_pure h ht
    have hpa := hp.app_inv.2
    rw [← wsteps_foldM C h ht] at hr
    apply iha hpa
    cases hc : isAcc (foldM a) with
    | false => rfl
    | true =>
      have := acc_one (foldM_lt C hpa) hc
      simp only [foldM] at hr
      rw [this] at hr
      exact Bool.noConfusion hr
  | @s2 t a b h _ _ iha ihb =>
    have hp := wsteps_pure h ht
    have hpa := hp.app_inv.1.app_inv.2
    have hpb := hp.app_inv.2
    rw [← wsteps_foldM C h ht] at hr
    cases hca : isAcc (foldM a) with
    | false => exact iha hpa hca
    | true =>
      cases hcb : isAcc (foldM b) with
      | false => exact ihb hpb hcb
      | true =>
        have := acc_two C (foldM_lt C hpa) (foldM_lt C hpb) hca hcb
        simp only [foldM] at hr
        rw [this] at hr
        exact Bool.noConfusion hr

end MD
