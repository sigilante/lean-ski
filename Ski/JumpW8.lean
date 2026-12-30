import Ski.SpineJumpWord

/-!
# The exact jump word of a stage of `w8`

Stage `m` of `w8 = S S S (S S) S S S` has the jump word `4 · 1^m · P · 1^(m+2) · P`, with
`P = 0, 0, 1, 0, -1, 2, 1, 0, -1, 0` (`w8_stage_word`, `w8_stage_word_orbit`).
-/

open Term

namespace JumpW8
open FireSemidec FireUnbounded FireDecidable
open HeadRec (apps)
open SDynamicsMin SpineJumpWord

/-- The ten jumps of the block `S x0 (S x0) Z`. -/
def P : List Int := [0, 0, 1, 0, -1, 2, 1, 0, -1, 0]

/-- The jump word of stage `m`. -/
def word8 (m : Nat) : List Int :=
  [4] ++ List.replicate m 1 ++ P ++ List.replicate (m + 2) 1 ++ P

theorem J_block10 (Z : Term) (L : List Term) :
    J (apps (S ⬝ x0 ⬝ (S ⬝ x0) ⬝ Z) L) 10 = P := by
  have h := (seg Z S 10 (S ⬝ x0 ⬝ (S ⬝ x0) ⬝ K) L (by decide +kernel)).2
  have e : J (S ⬝ x0 ⬝ (S ⬝ x0) ⬝ K) 10 = P := by decide +kernel
  rw [e] at h; exact h

theorem J_unwind : ∀ (m : Nat) (Y Z : Term) (L : List Term),
    J (apps (S ⬝ U8 m ⬝ Y ⬝ Z) L) m = List.replicate m 1
  | 0, _, _, _ => rfl
  | k + 1, Y, Z, L => by
    have h1 : nxt (apps (S ⬝ U8 (k + 1) ⬝ Y ⬝ Z) L) =
        apps (S ⬝ U8 k ⬝ V8 k ⬝ Z) ((Y ⬝ Z) :: L) :=
      orb_S_apps (S ⬝ U8 k ⬝ V8 k) Y Z L
    show _ :: J (nxt (apps (S ⬝ U8 (k + 1) ⬝ Y ⬝ Z) L)) k = 1 :: List.replicate k 1
    rw [h1, J_unwind k (V8 k) Z ((Y ⬝ Z) :: L), spineLen_apps_add, spineLen_apps_add]
    congr 1
    simp [spineLen]; omega

theorem w8_stage_word (m : Nat) (L : List Term) :
    J (apps (stageTerm8 m) L) (23 + 2 * m) = word8 m := by
  -- phase 0
  let L1 : List Term := u2_8 m :: (S ⬝ x0 ⬝ R8 m) :: C8 m :: (B8 m ⬝ C8 m) :: L
  have h1 : nxt (apps (stageTerm8 m) L) = apps (S ⬝ U8 m ⬝ V8 m ⬝ u2_8 m) L1 :=
    orb_S_apps (A8 m) (B8 m) (C8 m) L
  have j1 : J (apps (stageTerm8 m) L) 1 = [4] := by
    show [_] = [4]
    rw [h1, spineLen_apps_add, spineLen_apps_add]
    congr 1
    simp [L1, stageTerm8, spineLen]; omega
  -- unwind m
  obtain ⟨⟨L2, h2⟩, _⟩ := w8_unwind m (V8 m) (u2_8 m) L1 (fun h => by subst h; rfl)
  -- block
  obtain ⟨⟨e1, e2, h3⟩, _⟩ := w8_block10 (u2_8 m) L2
  -- the block lands on `S (U8 (m+2)) Y Z'`
  let K1 : Term := u2_8 m ⬝ (S ⬝ x0 ⬝ u2_8 m)
  have hK : K1 = U8 (m + 2) := rfl
  let L3 : List Term := e1 :: e2 :: L2
  obtain ⟨⟨L4, h4⟩, _⟩ := w8_unwind (m + 2) (S ⬝ K1) (K1 ⬝ (S ⬝ K1) ⬝ (S ⬝ K1)) L3
    (fun h => by omega)
  rw [show 23 + 2 * m = 1 + (m + (10 + ((m + 2) + 10))) by omega]
  rw [J_add, j1]
  show [4] ++ J (nxt (apps (stageTerm8 m) L)) _ = _
  rw [h1, J_add, J_unwind, h2, J_add, J_block10, h3]
  show [4] ++ (List.replicate m 1 ++ (P ++ J (apps (S ⬝ U8 (m + 2) ⬝ (S ⬝ K1) ⬝ (K1 ⬝ (S ⬝ K1) ⬝ (S ⬝ K1))) L3) _)) = _
  rw [J_add, J_unwind, h4, J_block10]
  simp [word8]

theorem w8_stage_word_orbit (m : Nat) :
    J (orb (stageStep8 m) w8) (23 + 2 * m) = word8 m := by
  obtain ⟨L, hL⟩ := w8_stage_orbit m
  rw [hL]; exact w8_stage_word m L

/-- The words of stages `0, …, n - 1`, one after another. -/
def words8 : Nat → List Int
  | 0 => []
  | n + 1 => words8 n ++ word8 n

theorem stageStep8_ge : ∀ n : Nat, 104 ≤ stageStep8 n
  | 0 => Nat.le_refl _
  | n + 1 => Nat.le_trans (stageStep8_ge n) (Nat.le_add_right _ _)

/-- From step `104` the jumps of `w8` are the stage words in order. -/
theorem w8_jumps_from_104 : ∀ n : Nat, J (orb 104 w8) (stageStep8 n - 104) = words8 n
  | 0 => rfl
  | n + 1 => by
    have hge := stageStep8_ge n
    rw [show stageStep8 (n + 1) - 104 = (stageStep8 n - 104) + (23 + 2 * n) by
      show stageStep8 n + (23 + 2 * n) - 104 = _; omega]
    rw [J_add, w8_jumps_from_104 n, ← orb_add,
      show 104 + (stageStep8 n - 104) = stageStep8 n by omega, w8_stage_word_orbit]
    rfl

end JumpW8
