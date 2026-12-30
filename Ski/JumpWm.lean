import Ski.SpineJumpWord

/-!
# The exact jump word of a stage of `Wm r`

Stage `j` of `Wm r = S A (iterS (2r+1) S) A` has the jump word `0 · Q^(j+1)`, with the peel block
`Q = -1, 1, -1, 1, 0^(2r), -1, r+3` of length `2r + 6` (`wm_stage_word`, `wm_stage_word_orbit`,
`wm_jumps_from_1`).  The word holds for every argument list `L`, with no condition on its length.
-/

open Term

namespace JumpWm
open FireSemidec FireDecidable
open FireUnbounded (spineLen)
open HeadRec (apps)
open SDynamics (A B)
open SDynamicsMin SDynamicsGrowth SpineJumpWord

/-- The tail of a block: the `2r + 3` jumps of the macro `S (T A) U V`. -/
def macroW (r : Nat) : List Int := [1] ++ List.replicate (2 * r) 0 ++ [-1, (r : Int) + 3]

/-- The `2r + 6` jumps of one peel. -/
def Q (r : Nat) : List Int := [-1, 1, -1] ++ macroW r

/-- The jump word of stage `j`: a first block of length `2r + 7`, then `j` peel blocks. -/
def wordW (r j : Nat) : List Int := 0 :: Q r ++ (List.replicate j (Q r)).flatten

/-- One jump, from the next state. -/
theorem J_one (f g : Term) (L M : List Term) (d : Int) (h : orb 1 (apps f L) = apps g M)
    (hd : ((spineLen g + M.length : Nat) : Int) - ((spineLen f + L.length : Nat) : Int) = d) :
    J (apps f L) 1 = [d] := by
  show [(spineLen (orb 1 (apps f L)) : Int) - (spineLen (apps f L) : Int)] = _
  rw [h, spineLen_apps_add, spineLen_apps_add, hd]

theorem J_succ (t : Term) (n : Nat) : J t (n + 1) = J t 1 ++ J (orb 1 t) n := rfl

theorem J_iterS_unwind : ∀ (k : Nat) (x y : Term) (L : List Term),
    J (apps (S ⬝ iterS k S ⬝ x ⬝ y) L) k = List.replicate k 0
  | 0, _, _, _ => rfl
  | k + 1, x, y, L => by
    have h1 : orb 1 (apps (S ⬝ iterS (k + 1) S ⬝ x ⬝ y) L) =
        apps (S ⬝ iterS k S ⬝ y ⬝ (x ⬝ y)) L := orb_S_apps (iterS (k + 1) S) x y L
    rw [J_succ, J_one _ _ _ _ 0 h1 (by show ((3 + L.length : Nat) : Int) - ((3 + L.length : Nat) : Int) = 0; omega), h1,
      J_iterS_unwind k y (x ⬝ y) L]
    rfl

theorem spineLen_B2 (j : Nat) (X Y : Term) : spineLen (B j ⬝ X ⬝ Y) = 4 := by
  cases j <;> rfl

/-- The macro `S (T A) U V`, when `V` has spine length `4`. -/
theorem J_macro (r : Nat) (U V : Term) (L : List Term) (hV : spineLen V = 4) :
    J (apps (S ⬝ (iterS (2 * r + 1) S ⬝ A) ⬝ U ⬝ V) L) (2 * r + 3) = macroW r := by
  have h1 : orb 1 (apps (S ⬝ (iterS (2 * r + 1) S ⬝ A) ⬝ U ⬝ V) L) =
      apps (S ⬝ iterS (2 * r) S ⬝ A ⬝ V) ((U ⬝ V) :: L) :=
    orb_S_apps (iterS (2 * r + 1) S ⬝ A) U V L
  have hunw := (iterS_unwind (2 * r) A V ((U ⬝ V) :: L)).1
  have h2 : orb 1 (apps (S ⬝ S ⬝ fibT (2 * r) A V ⬝ fibT (2 * r + 1) A V) ((U ⬝ V) :: L)) =
      apps (S ⬝ fibT (2 * r + 1) A V ⬝ (fibT (2 * r) A V ⬝ fibT (2 * r + 1) A V) ⬝ (U ⬝ V)) L :=
    orb_S_apps S (fibT (2 * r) A V) (fibT (2 * r + 1) A V) ((U ⬝ V) :: L)
  obtain ⟨R, hR, hM, _⟩ := macroT r U V L
  have h3 : orb 1 (apps (S ⬝ fibT (2 * r + 1) A V ⬝
      (fibT (2 * r) A V ⬝ fibT (2 * r + 1) A V) ⬝ (U ⬝ V)) L) = apps V (R ++ L) := by
    rw [show 2 * r + 3 = 1 + (2 * r + (1 + 1)) by omega, orb_add, orb_add, orb_add, h1, hunw, h2]
      at hM
    exact hM
  have j1 := J_one _ _ _ _ 1 h1
    (by show ((3 + (L.length + 1) : Nat) : Int) - ((3 + L.length : Nat) : Int) = 1; omega)
  have j2 := J_one _ _ _ _ (-1) h2
    (by show ((3 + L.length : Nat) : Int) - ((3 + (L.length + 1) : Nat) : Int) = -1; omega)
  have j3 := J_one _ _ _ _ ((r : Int) + 3) h3
    (by rw [hV, List.length_append, hR]
        show ((4 + (r + 2 + L.length) : Nat) : Int) - ((3 + L.length : Nat) : Int) = r + 3; omega)
  rw [show 2 * r + 3 = 1 + (2 * r + (1 + 1)) by omega, J_add, j1, h1, J_add,
    J_iterS_unwind, hunw, J_add, j2, h2, j3]
  rfl

/-- One peel block. -/
theorem J_peel_one (r j k : Nat) (L : List Term) :
    J (apps (B (j + 1) ⬝ B (k + 1) ⬝ (iterS (2 * r + 1) S ⬝ A)) L) (2 * r + 6) = Q r := by
  have h1 : orb 1 (apps (B (j + 1) ⬝ B (k + 1) ⬝ (iterS (2 * r + 1) S ⬝ A)) L) =
      apps (S ⬝ B (k + 1) ⬝ (B j ⬝ B (k + 1)) ⬝ (iterS (2 * r + 1) S ⬝ A)) L :=
    orb_S_apps S (B j) (B (k + 1)) ((iterS (2 * r + 1) S ⬝ A) :: L)
  have h2 : orb 1 (apps (S ⬝ B (k + 1) ⬝ (B j ⬝ B (k + 1)) ⬝ (iterS (2 * r + 1) S ⬝ A)) L) =
      apps (S ⬝ S ⬝ B k ⬝ (iterS (2 * r + 1) S ⬝ A) ⬝ (B j ⬝ B (k + 1) ⬝ (iterS (2 * r + 1) S ⬝ A))) L :=
    orb_S_apps (B (k + 1)) (B j ⬝ B (k + 1)) (iterS (2 * r + 1) S ⬝ A) L
  have h3 : orb 1 (apps (S ⬝ S ⬝ B k ⬝ (iterS (2 * r + 1) S ⬝ A) ⬝ (B j ⬝ B (k + 1) ⬝ (iterS (2 * r + 1) S ⬝ A))) L) =
      apps (S ⬝ (iterS (2 * r + 1) S ⬝ A) ⬝ (B k ⬝ (iterS (2 * r + 1) S ⬝ A)) ⬝ (B j ⬝ B (k + 1) ⬝ (iterS (2 * r + 1) S ⬝ A))) L :=
    orb_S_apps S (B k) (iterS (2 * r + 1) S ⬝ A) ((B j ⬝ B (k + 1) ⬝ (iterS (2 * r + 1) S ⬝ A)) :: L)
  show J (apps (B (j + 1) ⬝ B (k + 1) ⬝ (iterS (2 * r + 1) S ⬝ A)) L) (2 * r + 6) = _
  have j1 := J_one _ _ _ _ (-1) h1
    (by show ((3 + L.length : Nat) : Int) - ((4 + L.length : Nat) : Int) = -1; omega)
  have j2 := J_one _ _ _ _ 1 h2
    (by show ((4 + L.length : Nat) : Int) - ((3 + L.length : Nat) : Int) = 1; omega)
  have j3 := J_one _ _ _ _ (-1) h3
    (by show ((3 + L.length : Nat) : Int) - ((4 + L.length : Nat) : Int) = -1; omega)
  rw [show 2 * r + 6 = 1 + (1 + (1 + (2 * r + 3))) by omega, J_add, j1, h1,
    J_add, j2, h2, J_add, j3, h3, J_macro r _ _ L (spineLen_B2 j _ _)]
  rfl

/-- `j` peel blocks. -/
theorem J_peel (r k : Nat) : ∀ (j : Nat) (L : List Term),
    J (apps (B j ⬝ B (k + 1) ⬝ (iterS (2 * r + 1) S ⬝ A)) L) ((2 * r + 6) * j) =
      (List.replicate j (Q r)).flatten
  | 0, _ => rfl
  | j + 1, L => by
    obtain ⟨R, _, h1, _⟩ := W_peel_one r j k L
    rw [show (2 * r + 6) * (j + 1) = (2 * r + 6) + (2 * r + 6) * j by rw [Nat.mul_succ]; omega,
      J_add, J_peel_one, h1, J_peel r k j (R ++ L)]
    rfl

/-- **The jump word of stage `j`**, for every argument list. -/
theorem wm_stage_word (r j : Nat) (L : List Term) :
    J (apps (A ⬝ B j ⬝ (iterS (2 * r + 1) S ⬝ A)) L) (wStageGap r j) = wordW r j := by
  have h1 : orb 1 (apps (A ⬝ B j ⬝ (iterS (2 * r + 1) S ⬝ A)) L) = apps (B (j + 1) ⬝ B (j + 1) ⬝ (iterS (2 * r + 1) S ⬝ A)) L :=
    orb_S_apps (S ⬝ S) (S ⬝ S) (B j) ((iterS (2 * r + 1) S ⬝ A) :: L)
  obtain ⟨R, _, h2, _⟩ := W_peel_one r j j L
  show J (apps (A ⬝ B j ⬝ (iterS (2 * r + 1) S ⬝ A)) L) ((2 * r + 7) + (2 * r + 6) * j) = _
  rw [show (2 * r + 7) + (2 * r + 6) * j = 1 + ((2 * r + 6) + (2 * r + 6) * j) by omega,
    J_add, J_one _ _ _ _ 0 h1
      (by show ((4 + L.length : Nat) : Int) - ((4 + L.length : Nat) : Int) = 0; omega),
    h1, J_add, J_peel_one, h2, J_peel]
  rfl

theorem wm_stage_word_orbit (r j : Nat) :
    J (orb (wStageStep r j) (Wm r)) (wStageGap r j) = wordW r j := by
  obtain ⟨L, _, hL⟩ := Wm_orb_stage r j
  rw [hL]; exact wm_stage_word r j L

/-- The words of stages `0, …, n - 1`, one after another. -/
def wordsW (r : Nat) : Nat → List Int
  | 0 => []
  | n + 1 => wordsW r n ++ wordW r n

theorem wStageStep_ge (r : Nat) : ∀ n : Nat, 1 ≤ wStageStep r n
  | 0 => Nat.le_refl _
  | n + 1 => Nat.le_trans (wStageStep_ge r n) (Nat.le_add_right _ _)

/-- From step `1` the jumps of `Wm r` are the stage words in order. -/
theorem wm_jumps_from_1 (r : Nat) : ∀ n : Nat,
    J (orb 1 (Wm r)) (wStageStep r n - 1) = wordsW r n
  | 0 => rfl
  | n + 1 => by
    have hge := wStageStep_ge r n
    rw [show wStageStep r (n + 1) - 1 = (wStageStep r n - 1) + wStageGap r n by
      show wStageStep r n + wStageGap r n - 1 = _; omega]
    rw [J_add, wm_jumps_from_1 r n, ← orb_add,
      show 1 + (wStageStep r n - 1) = wStageStep r n by omega, wm_stage_word_orbit]
    rfl

end JumpWm
