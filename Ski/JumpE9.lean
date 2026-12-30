import Ski.SpineJumpWord

/-!
# The exact jump word of a stage of `e9`

Stage `m` of `e9 = S S S (S (S (S S S))) S` has the jump word `X m ++ [1, 1] ++ X m ++ [2]`, where
`X m = uW9 m` satisfies `X 0 = [0,1,0,0,1,-1,3,1,0,0,1,-1]` and
`X (m + 1) = [0, 1] ++ X m ++ [3, 1] ++ X m` (`uW9_zero`, `uW9_succ`, `e9_stage_word`,
`e9_stage_word_orbit`, `e9_jumps_from_30`).
-/

open Term

namespace JumpE9
open FireSemidec FireUnbounded FireDecidable
open HeadRec (apps)
open SDynamicsMin SpineJumpWord SDynamicsHighGrowth

/-- All jumps but the last of the run of `A9 m ⬝ X ⬝ Y` (`aSteps9 m - 1` jumps). -/
def aW9 : Nat → List Int
  | 0 => [1, 0, 0, 1, -1]
  | m + 1 => [1, 0] ++ aW9 m ++ [3] ++ aW9 m

/-- All jumps but the last of the run of `S ⬝ A9 m ⬝ B9 m ⬝ X` (`uSteps9 m - 1` jumps). -/
def uW9 (m : Nat) : List Int := [0] ++ aW9 m ++ [3] ++ aW9 m

/-- The jump word of stage `m`. -/
def wordE9 (m : Nat) : List Int := uW9 m ++ [1, 1] ++ uW9 m ++ [2]

theorem uW9_zero : uW9 0 = [0, 1, 0, 0, 1, -1, 3, 1, 0, 0, 1, -1] := rfl

theorem uW9_succ (m : Nat) : uW9 (m + 1) = [0, 1] ++ uW9 m ++ [3, 1] ++ uW9 m := by
  simp [uW9, aW9]

theorem J_cons (t : Term) (n : Nat) :
    J t (n + 1) = ((spineLen (nxt t) : Int) - (spineLen t : Int)) :: J (nxt t) n := rfl

/-- The six jumps of `A9 0 ⬝ X ⬝ Y`: the last one is the spine length of `Y`. -/
theorem J_a0 (X Y : Term) (L : List Term) :
    J (apps (A9 0 ⬝ X ⬝ Y) L) 6 = aW9 0 ++ [(spineLen Y : Int)] := by
  obtain ⟨h5, j5⟩ := seg X Y 5 (A9 0 ⬝ K ⬝ I) L (by decide +kernel)
  have e : J (A9 0 ⬝ K ⬝ I) 5 = aW9 0 := by decide +kernel
  have hs : sub X Y (A9 0 ⬝ K ⬝ I) = A9 0 ⬝ X ⬝ Y := rfl
  rw [hs] at h5 j5
  rw [e] at j5
  have h6 := (e9_a0_step X Y L).1
  have hh : headS (orb 5 (A9 0 ⬝ K ⬝ I)) = true := by decide +kernel
  have hl : spineLen (orb 5 (A9 0 ⬝ K ⬝ I)) = 4 := by decide +kernel
  rw [show (6 : Nat) = 5 + 1 from rfl, J_add, j5]
  show _ ++ [(spineLen (orb 1 (orb 5 _)) : Int) - (spineLen (orb 5 _) : Int)] = _
  rw [← orb_add, h6, h5, spineLen_inst X Y hh L, hl, spineLen_apps_add]
  congr 2
  simp only [List.length_cons]; omega

/-- The jumps of `A9 m ⬝ X ⬝ Y`: the word `aW9 m`, then the spine length of `Y`. -/
theorem J_a : ∀ (m : Nat) (X Y : Term) (L : List Term),
    J (apps (A9 m ⬝ X ⬝ Y) L) (aSteps9 m) = aW9 m ++ [(spineLen Y : Int)]
  | 0, X, Y, L => J_a0 X Y L
  | m + 1, X, Y, L => by
    have h1 : nxt (apps (A9 (m + 1) ⬝ X ⬝ Y) L) = apps (S ⬝ A9 m ⬝ B9 m ⬝ Y) ((X ⬝ Y) :: L) :=
      orb_S_apps (S ⬝ A9 m ⬝ B9 m) X Y L
    have h2 : nxt (apps (S ⬝ A9 m ⬝ B9 m ⬝ Y) ((X ⬝ Y) :: L)) =
        apps (A9 m ⬝ Y ⬝ (B9 m ⬝ Y)) ((X ⬝ Y) :: L) :=
      orb_S_apps (A9 m) (B9 m) Y ((X ⬝ Y) :: L)
    obtain ⟨R₁, hA, _, _⟩ := e9_a_step m Y (B9 m ⬝ Y) ((X ⬝ Y) :: L)
    have hA' : orb (aSteps9 m) (apps (A9 m ⬝ Y ⬝ (B9 m ⬝ Y)) ((X ⬝ Y) :: L)) =
        apps (A9 m ⬝ (S ⬝ A9 m) ⬝ Y)
          (p9 (B9 m ⬝ Y) :: q9 (B9 m ⬝ Y) :: (R₁ ++ (X ⬝ Y) :: L)) := hA
    have hst : aSteps9 (m + 1) = (aSteps9 m + aSteps9 m) + 1 + 1 := by
      have hp := two_pow_pos_hg m
      simp only [aSteps9, Nat.pow_succ]; omega
    have s0 : spineLen (A9 (m + 1) ⬝ X ⬝ Y) = 3 := by
      show spineLen (A9 (m + 1)) + 1 + 1 = 3; rw [spineLen_A9]
    have s1 : spineLen (S ⬝ A9 m ⬝ B9 m ⬝ Y) = 3 := rfl
    have s2 : spineLen (A9 m ⬝ Y ⬝ (B9 m ⬝ Y)) = 3 := by
      show spineLen (A9 m) + 1 + 1 = 3; rw [spineLen_A9]
    have s3 : spineLen (B9 m ⬝ Y) = 3 := by
      show spineLen (B9 m) + 1 = 3; rw [spineLen_B9]
    rw [hst, J_cons, h1, J_cons, h2, J_add, J_a m Y (B9 m ⬝ Y), hA', J_a m (S ⬝ A9 m) Y,
      spineLen_apps_add, spineLen_apps_add, spineLen_apps_add, s0, s1, s2, s3]
    have e1 : ((3 + ((X ⬝ Y) :: L).length : Nat) : Int) - ((3 + L.length : Nat) : Int) = 1 := by
      simp only [List.length_cons]; omega
    have e2 : ((3 + ((X ⬝ Y) :: L).length : Nat) : Int) -
        ((3 + ((X ⬝ Y) :: L).length : Nat) : Int) = 0 := by
      simp only [List.length_cons]; omega
    rw [e1, e2]
    simp [aW9]

/-- The jumps of `S ⬝ A9 m ⬝ B9 m ⬝ X`: the word `uW9 m`, then the spine length of `X`. -/
theorem J_u (m : Nat) (X : Term) (L : List Term) :
    J (apps (S ⬝ A9 m ⬝ B9 m ⬝ X) L) (uSteps9 m) = uW9 m ++ [(spineLen X : Int)] := by
  have h1 : nxt (apps (S ⬝ A9 m ⬝ B9 m ⬝ X) L) = apps (A9 m ⬝ X ⬝ (B9 m ⬝ X)) L :=
    orb_S_apps (A9 m) (B9 m) X L
  obtain ⟨R₁, hA, _, _⟩ := e9_a_step m X (B9 m ⬝ X) L
  have hA' : orb (aSteps9 m) (apps (A9 m ⬝ X ⬝ (B9 m ⬝ X)) L) =
      apps (A9 m ⬝ (S ⬝ A9 m) ⬝ X) (p9 (B9 m ⬝ X) :: q9 (B9 m ⬝ X) :: (R₁ ++ L)) := hA
  have hst : uSteps9 m = (aSteps9 m + aSteps9 m) + 1 := by
    have hp := two_pow_pos_hg m
    simp only [uSteps9, aSteps9]; omega
  have s0 : spineLen (S ⬝ A9 m ⬝ B9 m ⬝ X) = 3 := rfl
  have s1 : spineLen (A9 m ⬝ X ⬝ (B9 m ⬝ X)) = 3 := by
    show spineLen (A9 m) + 1 + 1 = 3; rw [spineLen_A9]
  have s3 : spineLen (B9 m ⬝ X) = 3 := by
    show spineLen (B9 m) + 1 = 3; rw [spineLen_B9]
  rw [hst, J_cons, h1, J_add, J_a m X (B9 m ⬝ X), hA', J_a m (S ⬝ A9 m) X,
    spineLen_apps_add, spineLen_apps_add, s0, s1, s3]
  have e1 : ((3 + L.length : Nat) : Int) - ((3 + L.length : Nat) : Int) = 0 := by omega
  rw [e1]
  simp [uW9]

theorem e9_stage_word (m : Nat) (L : List Term) :
    J (apps (S ⬝ A9 m ⬝ B9 m ⬝ A9 (m + 1)) L) (e9Gap m) = wordE9 m := by
  obtain ⟨R₁, hP1, _, _⟩ := e9_u_step m (A9 (m + 1)) L
  have hbr : nxt (apps (A9 (m + 1)) (p9 (A9 (m + 1)) :: q9 (A9 (m + 1)) :: (R₁ ++ L))) =
      apps (S ⬝ A9 m ⬝ B9 m ⬝ q9 (A9 (m + 1)))
        ((S ⬝ A9 (m + 1) ⬝ q9 (A9 (m + 1))) :: (R₁ ++ L)) :=
    orb_S_apps (S ⬝ A9 m ⬝ B9 m) (S ⬝ A9 (m + 1)) (q9 (A9 (m + 1))) (R₁ ++ L)
  have hgap : e9Gap m = uSteps9 m + (uSteps9 m + 1) := by
    have hp := two_pow_pos_hg m
    simp only [e9Gap, uSteps9]; omega
  have s0 : spineLen (A9 (m + 1)) = 1 := spineLen_A9 (m + 1)
  have s1 : spineLen (S ⬝ A9 m ⬝ B9 m ⬝ q9 (A9 (m + 1))) = 3 := rfl
  rw [hgap, J_add, J_u, hP1, J_cons, hbr, J_u, spineLen_apps_add, spineLen_apps_add, s0, s1,
    spineLen_q9]
  have e1 : ((3 + ((S ⬝ A9 (m + 1) ⬝ q9 (A9 (m + 1))) :: (R₁ ++ L)).length : Nat) : Int) -
      ((1 + (p9 (A9 (m + 1)) :: q9 (A9 (m + 1)) :: (R₁ ++ L)).length : Nat) : Int) = 1 := by
    simp only [List.length_cons]; omega
  rw [e1]
  simp [wordE9]

theorem e9_stage_word_orbit (m : Nat) :
    J (orb (e9StageTime m) e9) (e9Gap m) = wordE9 m := by
  obtain ⟨L, hL⟩ := e9_stage_orb m
  rw [hL]; exact e9_stage_word m L

/-- The words of stages `0, …, n - 1`, one after another. -/
def wordsE9 : Nat → List Int
  | 0 => []
  | n + 1 => wordsE9 n ++ wordE9 n

theorem e9StageTime_succ (n : Nat) : e9StageTime (n + 1) = e9StageTime n + e9Gap n := by
  simp only [e9StageTime, e9SpikeTime]; omega

theorem e9StageTime_ge : ∀ n : Nat, 30 ≤ e9StageTime n
  | 0 => Nat.le_refl _
  | n + 1 => by rw [e9StageTime_succ]; exact Nat.le_trans (e9StageTime_ge n) (Nat.le_add_right _ _)

/-- From step `30` the jumps of `e9` are the stage words in order. -/
theorem e9_jumps_from_30 : ∀ n : Nat, J (orb 30 e9) (e9StageTime n - 30) = wordsE9 n
  | 0 => rfl
  | n + 1 => by
    have hge := e9StageTime_ge n
    rw [show e9StageTime (n + 1) - 30 = (e9StageTime n - 30) + e9Gap n by
      rw [e9StageTime_succ]; omega]
    rw [J_add, e9_jumps_from_30 n, ← orb_add,
      show 30 + (e9StageTime n - 30) = e9StageTime n by omega, e9_stage_word_orbit]
    rfl

end JumpE9
