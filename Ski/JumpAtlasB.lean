import Ski.SpineJumpWord
import Ski.SDynamicsAtlas8

/-!
# Exact stage jump words of three 8-leaf terms

Each stage word is stated for the stage term with any arguments appended (`_stage_word`), along
the orbit (`_stage_word_orbit`), and as a concatenation from the first stage on (`_jumps_from_N`).

* `bot8_7 = S S S (S (S S)) S S`, stage length `2 m + 29`:
  `word7 m = 1^(m+1) · Q7 · 1^(m+3) · Q7 · 3`.
* `bot8_9 = S (S S) S (S S) S S`, stage length `3 m + 49`:
  `word9 m = 1^m · Q9 · 1^(m+2) · Q9 · 4 · V9 · 1^(m+2) · Q9 · 4`.
* `bot8_5 = S (S S S) S (S S) S`, stage length `5 m + 84`: `word5 m = word5a m ++ word5b m`, with
  `word5a m = T5 0 · 1 · T5 2 · 1^m · Q5 · 2 · 1 · T5 1 · 1^m · Q5 · 3` (`2 m + 39` jumps) and
  `word5b m = 1^m · Q5 · 0 · 1^(m+1) · Q5 · 2 · T5 2 · 1^(m+1) · Q5 · 1 · T5 3` (`3 m + 45` jumps).
-/

open Term

namespace JumpAtlasB
open FireSemidec FireUnbounded FireDecidable
open HeadRec (apps)
open SDynamicsMin SpineJumpWord
open SDynamicsSharp (bot8_7 bot8_9 bot8_5)
open SDynamicsAtlas8

/-! ## `bot8_7` -/

/-- The first twelve jumps of the block `C7_0 X Y`. -/
def Q7 : List Int := [1, 0, 0, 2, -1, 1, 0, 1, 0, 0, -1, 1]

/-- The jump word of stage `m` of `bot8_7`. -/
def word7 (m : Nat) : List Int :=
  [1] ++ List.replicate m 1 ++ Q7 ++ [1, 1] ++ List.replicate (m + 1) 1 ++ Q7 ++ [3]

theorem J_one (t : Term) : J t 1 = [(spineLen (nxt t) : Int) - (spineLen t : Int)] := rfl

theorem orb_one (t : Term) : orb 1 t = nxt t := rfl

theorem okN_C7_0 : okN 12 (C7_0 ⬝ K ⬝ I) = true := by decide +kernel

theorem J_C7_0_skel : J (C7_0 ⬝ K ⬝ I) 12 = Q7 := by decide +kernel

theorem J_C7_0 (X Y : Term) (L : List Term) :
    J (apps (C7_0 ⬝ X ⬝ Y) L) 13 = Q7 ++ [(spineLen Y : Int)] := by
  have h := (seg X Y 12 (C7_0 ⬝ K ⬝ I) L okN_C7_0).2
  rw [show sub X Y (C7_0 ⬝ K ⬝ I) = C7_0 ⬝ X ⬝ Y from rfl, J_C7_0_skel] at h
  obtain ⟨_, _, _, hsp⟩ := bot8_7_C0_step X Y L
  have hsp' : spineLen (orb (12 + 1) (apps (C7_0 ⬝ X ⬝ Y) L)) =
      spineLen (orb 12 (apps (C7_0 ⬝ X ⬝ Y) L)) + spineLen Y := hsp
  rw [orb_add 12 1] at hsp'
  rw [show (13 : Nat) = 12 + 1 from rfl, J_add, h, J_one, ← orb_one, hsp']
  generalize spineLen (orb 12 (apps (C7_0 ⬝ X ⬝ Y) L)) = a
  rw [show ((a + spineLen Y : Nat) : Int) - (a : Int) = (spineLen Y : Int) by omega]

theorem J_C7 : ∀ (m : Nat) (X Y : Term) (L : List Term),
    J (apps (C7 m ⬝ X ⬝ Y) L) (m + 13) = List.replicate m 1 ++ Q7 ++ [(spineLen Y : Int)]
  | 0, X, Y, L => J_C7_0 X Y L
  | m + 1, X, Y, L => by
    have h1 : nxt (apps (C7 (m + 1) ⬝ X ⬝ Y) L) =
        apps (C7 m ⬝ (B7_0 ⬝ C7 m) ⬝ Y) ((X ⬝ Y) :: L) :=
      orb_S_apps (C7 m ⬝ (B7_0 ⬝ C7 m)) X Y L
    have hspC : spineLen (C7 m) = 1 := by cases m <;> rfl
    rw [show m + 1 + 13 = (m + 13) + 1 by omega]
    show _ :: J (nxt (apps (C7 (m + 1) ⬝ X ⬝ Y) L)) (m + 13) = _
    rw [h1, J_C7 m, spineLen_apps_add, spineLen_apps_add]
    show _ = 1 :: (List.replicate m 1 ++ Q7 ++ [(spineLen Y : Int)])
    congr 1
    simp [spineLen, hspC, C7]; omega

theorem bot8_7_stage_word (m : Nat) (L : List Term) :
    J (apps (stageTerm7 m) L) (2 * m + 29) = word7 m := by
  let cm := C7 m
  let bm1 := B7_0 ⬝ cm
  let cm1 := S ⬝ (cm ⬝ bm1)
  let bm2 := B7_0 ⬝ cm1
  let cm2 := S ⬝ (cm1 ⬝ bm2)
  let bm3 := B7_0 ⬝ cm2
  have hsp_cm : spineLen cm = 1 := by cases m <;> rfl
  -- step 1
  let L0 : List Term := (bm2 ⬝ cm2) :: L
  have h1 : nxt (apps (stageTerm7 m) L) = apps (C7 m ⬝ bm1 ⬝ cm2) L0 :=
    orb_S_apps (cm ⬝ bm1) bm2 cm2 L
  have j1 : J (apps (stageTerm7 m) L) 1 = [1] := by
    rw [J_one, h1, spineLen_apps_add, spineLen_apps_add,
      show spineLen (C7 m ⬝ bm1 ⬝ cm2) = spineLen cm + 1 + 1 from rfl, hsp_cm,
      show spineLen (stageTerm7 m) = 3 from rfl,
      show L0.length = L.length + 1 from rfl]
    congr 1
    omega
  -- phase 1
  obtain ⟨R1, hp1, _, _⟩ := bot8_7_C_step m bm1 cm2 L0
  let W1 := cm2 ⬝ bm3
  let Y2 := W1 ⬝ (S ⬝ W1)
  let L1 : List Term := (S ⬝ (S ⬝ W1) ⬝ Y2) :: (R1 ++ L0)
  have hp1' : orb (m + 13) (apps (C7 m ⬝ bm1 ⬝ cm2) L0) =
      apps (S ⬝ (cm1 ⬝ bm2) ⬝ bm3 ⬝ Y2) L1 := hp1
  -- middle step
  let L2 : List Term := (bm3 ⬝ Y2) :: L1
  have h2 : nxt (apps (S ⬝ (cm1 ⬝ bm2) ⬝ bm3 ⬝ Y2) L1) = apps (C7 (m + 1) ⬝ bm2 ⬝ Y2) L2 :=
    orb_S_apps (cm1 ⬝ bm2) bm3 Y2 L1
  have j2 : J (apps (S ⬝ (cm1 ⬝ bm2) ⬝ bm3 ⬝ Y2) L1) 1 = [1] := by
    show [_] = [1]
    rw [h2, spineLen_apps_add, spineLen_apps_add,
      show spineLen (C7 (m + 1) ⬝ bm2 ⬝ Y2) = 3 from rfl,
      show spineLen (S ⬝ (cm1 ⬝ bm2) ⬝ bm3 ⬝ Y2) = 3 from rfl,
      show L2.length = L1.length + 1 from rfl]
    congr 1
    omega
  rw [show 2 * m + 29 = 1 + ((m + 13) + (1 + (m + 1 + 13))) by omega, J_add, j1]
  show [1] ++ J (nxt (apps (stageTerm7 m) L)) _ = _
  rw [h1, J_add, J_C7, hp1', J_add, j2]
  show [1] ++ (_ ++ ([1] ++ J (nxt (apps (S ⬝ (cm1 ⬝ bm2) ⬝ bm3 ⬝ Y2) L1)) _)) = _
  rw [h2, J_C7, show spineLen cm2 = 1 from rfl, show spineLen Y2 = 3 from rfl]
  simp [word7]

theorem bot8_7_stage_word_orbit (m : Nat) :
    J (orb (stageStep7 m) bot8_7) (2 * m + 29) = word7 m := by
  obtain ⟨L, hL⟩ := bot8_7_stage_orbit m
  rw [hL]; exact bot8_7_stage_word m L

/-- The words of stages `0, …, n - 1` of `bot8_7`, one after another. -/
def words7 : Nat → List Int
  | 0 => []
  | n + 1 => words7 n ++ word7 n

theorem stageStep7_ge : ∀ n : Nat, 121 ≤ stageStep7 n
  | 0 => Nat.le_refl _
  | n + 1 => Nat.le_trans (stageStep7_ge n) (Nat.le_add_right _ _)

/-- From step `121` the jumps of `bot8_7` are the stage words in order. -/
theorem bot8_7_jumps_from_121 : ∀ n : Nat,
    J (orb 121 bot8_7) (stageStep7 n - 121) = words7 n
  | 0 => rfl
  | n + 1 => by
    have hge := stageStep7_ge n
    rw [show stageStep7 (n + 1) - 121 = (stageStep7 n - 121) + (2 * n + 29) by
      show stageStep7 n + (2 * n + 29) - 121 = _; omega]
    rw [J_add, bot8_7_jumps_from_121 n, ← orb_add,
      show 121 + (stageStep7 n - 121) = stageStep7 n by omega, bot8_7_stage_word_orbit]
    rfl

/-! ## `bot8_9` -/

/-- One `S` step: the jump is `spineLen a - 1`. -/
theorem J_S (a b c : Term) (L : List Term) (n : Nat) :
    J (apps (S ⬝ a ⬝ b ⬝ c) L) (n + 1) =
      ((spineLen a : Int) - 1) :: J (apps (a ⬝ c ⬝ (b ⬝ c)) L) n := by
  have h1 : nxt (apps (S ⬝ a ⬝ b ⬝ c) L) = apps (a ⬝ c ⬝ (b ⬝ c)) L := orb_S_apps a b c L
  have e : (spineLen (apps (a ⬝ c ⬝ (b ⬝ c)) L) : Int) - (spineLen (apps (S ⬝ a ⬝ b ⬝ c) L) : Int) =
      (spineLen a : Int) - 1 := by
    rw [spineLen_apps_add, spineLen_apps_add,
      show spineLen (a ⬝ c ⬝ (b ⬝ c)) = spineLen a + 2 from rfl,
      show spineLen (S ⬝ a ⬝ b ⬝ c) = 3 from rfl]
    omega
  show _ :: J (nxt (apps (S ⬝ a ⬝ b ⬝ c) L)) n = _
  rw [h1, e]

/-- The first thirteen jumps of the block `S A9_0 B9_0 Y`. -/
def Q9 : List Int := [0, 0, 2, 2, -1, -1, -1, 1, 0, 2, -1, -1, 0]

/-- The four jumps of the block `S (S S) S (S W) (W (S W))`. -/
def V9 : List Int := [0, -1, 0, 0]

/-- The jump word of stage `m` of `bot8_9`. -/
def word9 (m : Nat) : List Int :=
  List.replicate m 1 ++ Q9 ++ [1] ++ List.replicate (m + 1) 1 ++ Q9 ++ [4] ++
    V9 ++ [1] ++ List.replicate (m + 1) 1 ++ Q9 ++ [4]

theorem okN_SA9_0 : okN 13 (S ⬝ A9_0 ⬝ B9_0 ⬝ K) = true := by decide +kernel

theorem J_SA9_0_skel : J (S ⬝ A9_0 ⬝ B9_0 ⬝ K) 13 = Q9 := by decide +kernel

theorem J_SA9_0 (Y : Term) (L : List Term) :
    J (apps (S ⬝ A9_0 ⬝ B9_0 ⬝ Y) L) 14 = Q9 ++ [(spineLen Y : Int)] := by
  have h := (seg Y S 13 (S ⬝ A9_0 ⬝ B9_0 ⬝ K) L okN_SA9_0).2
  rw [show sub Y S (S ⬝ A9_0 ⬝ B9_0 ⬝ K) = S ⬝ A9_0 ⬝ B9_0 ⬝ Y from rfl, J_SA9_0_skel] at h
  obtain ⟨_, _, _, hsp⟩ := bot8_9_SA_step 0 Y L
  have hsp' : spineLen (orb (13 + 1) (apps (S ⬝ A9_0 ⬝ B9_0 ⬝ Y) L)) =
      spineLen (orb 13 (apps (S ⬝ A9_0 ⬝ B9_0 ⬝ Y) L)) + spineLen Y := hsp
  rw [orb_add 13 1] at hsp'
  rw [show (14 : Nat) = 13 + 1 from rfl, J_add, h, J_one, ← orb_one, hsp']
  generalize spineLen (orb 13 (apps (S ⬝ A9_0 ⬝ B9_0 ⬝ Y) L)) = a
  rw [show ((a + spineLen Y : Nat) : Int) - (a : Int) = (spineLen Y : Int) by omega]

theorem J_SA9 : ∀ (m : Nat) (Y : Term) (L : List Term),
    J (apps (S ⬝ (ABX9 m).1 ⬝ (ABX9 m).2.1 ⬝ Y) L) (m + 14) =
      List.replicate m 1 ++ Q9 ++ [(spineLen Y : Int)]
  | 0, Y, L => J_SA9_0 Y L
  | m + 1, Y, L => by
    have e := J_S (S ⬝ (ABX9 m).1 ⬝ (ABX9 m).2.1) (B9_0 ⬝ (ABX9 m).2.2) Y L (m + 14)
    have ih := J_SA9 m Y ((B9_0 ⬝ (ABX9 m).2.2 ⬝ Y) :: L)
    refine e.trans ?_
    show _ :: J (apps (S ⬝ (ABX9 m).1 ⬝ (ABX9 m).2.1 ⬝ Y) ((B9_0 ⬝ (ABX9 m).2.2 ⬝ Y) :: L))
      (m + 14) = _
    rw [ih]; rfl

theorem J_X9 : ∀ (m : Nat) (X Y : Term) (L : List Term),
    J (apps ((ABX9 m).2.2 ⬝ X ⬝ Y) L) (m + 15) =
      List.replicate (m + 1) 1 ++ Q9 ++ [(spineLen Y : Int)]
  | 0, X, Y, L => by
    have e := J_S (S ⬝ A9_0 ⬝ B9_0) X Y L 14
    have ih := J_SA9_0 Y ((X ⬝ Y) :: L)
    refine e.trans ?_
    show _ :: J (apps (S ⬝ A9_0 ⬝ B9_0 ⬝ Y) ((X ⬝ Y) :: L)) 14 = _
    rw [ih]; rfl
  | m + 1, X, Y, L => by
    have hspX : spineLen (ABX9 m).2.2 = 1 := by cases m <;> rfl
    have e := J_S ((ABX9 m).2.2 ⬝ (B9_0 ⬝ (ABX9 m).2.2)) X Y L (m + 15)
    have ih := J_X9 m (B9_0 ⬝ (ABX9 m).2.2) Y ((X ⬝ Y) :: L)
    refine e.trans ?_
    show _ :: J (apps ((ABX9 m).2.2 ⬝ (B9_0 ⬝ (ABX9 m).2.2) ⬝ Y) ((X ⬝ Y) :: L)) (m + 15) = _
    rw [ih, show spineLen ((ABX9 m).2.2 ⬝ (B9_0 ⬝ (ABX9 m).2.2)) = spineLen (ABX9 m).2.2 + 1
      from rfl, hspX]
    rfl

theorem block9 (W : Term) (L : List Term) :
    orb 4 (apps (S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ W) ⬝ (W ⬝ (S ⬝ W))) L) =
      apps (S ⬝ W ⬝ (S ⬝ W ⬝ (S ⬝ (S ⬝ W)) ⬝ (W ⬝ (S ⬝ W))) ⬝
        (W ⬝ (S ⬝ W) ⬝ (S ⬝ W ⬝ (S ⬝ (S ⬝ W)) ⬝ (W ⬝ (S ⬝ W))))) L ∧
    J (apps (S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ W) ⬝ (W ⬝ (S ⬝ W))) L) 4 = V9 := by
  have h := seg W S 4 (S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ K) ⬝ (K ⬝ (S ⬝ K))) L (by decide +kernel)
  rw [show J (S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ K) ⬝ (K ⬝ (S ⬝ K))) 4 = V9 from by decide +kernel,
    show orb 4 (S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ K) ⬝ (K ⬝ (S ⬝ K))) =
      S ⬝ K ⬝ (S ⬝ K ⬝ (S ⬝ (S ⬝ K)) ⬝ (K ⬝ (S ⬝ K))) ⬝
        (K ⬝ (S ⬝ K) ⬝ (S ⬝ K ⬝ (S ⬝ (S ⬝ K)) ⬝ (K ⬝ (S ⬝ K)))) from by decide +kernel] at h
  exact h

theorem bot8_9_stage_word (m : Nat) (L : List Term) :
    J (apps (stageTerm9 m) L) (3 * m + 49) = word9 m := by
  let x := (ABX9 m).2.2
  let b1 := B9_0 ⬝ x
  let x1 := S ⬝ (x ⬝ b1)
  have hsp_x : spineLen x = 1 := by cases m <;> rfl
  -- phase 1
  obtain ⟨R1, h1, _, _⟩ := bot8_9_SA_step m x L
  let W1 := x ⬝ b1
  let P1 := S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ W1) ⬝ (W1 ⬝ (S ⬝ W1))
  let L1 : List Term := (W1 ⬝ (S ⬝ W1) ⬝ P1) :: (R1 ++ L)
  have h1' : orb (m + 14) (apps (S ⬝ (ABX9 m).1 ⬝ (ABX9 m).2.1 ⬝ x) L) =
      apps (x ⬝ b1 ⬝ P1) L1 := h1
  -- phase 2
  obtain ⟨R2, h2, _, _⟩ := bot8_9_X_step m b1 P1 L1
  let W2 := P1 ⬝ (B9_0 ⬝ P1)
  let P2 := S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ W2) ⬝ (W2 ⬝ (S ⬝ W2))
  let L2 : List Term := (B9_0 ⬝ P1) :: P2 :: (W2 ⬝ (S ⬝ W2) ⬝ P2) :: (R2 ++ L1)
  have h2' : orb (m + 15) (apps (x ⬝ b1 ⬝ P1) L1) =
      apps (S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ W1) ⬝ (W1 ⬝ (S ⬝ W1))) L2 := h2
  -- the block of four, then one step
  obtain ⟨h3, j3⟩ := block9 W1 L2
  let Q3 := x1 ⬝ (S ⬝ x1) ⬝ (W1 ⬝ x1)
  let Y3 := W1 ⬝ x1 ⬝ Q3
  have h3' : orb 4 (apps (S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ W1) ⬝ (W1 ⬝ (S ⬝ W1))) L2) =
      apps (S ⬝ W1 ⬝ Q3 ⬝ Y3) L2 := h3
  have j4 : J (apps (S ⬝ W1 ⬝ Q3 ⬝ Y3) L2) (m + 15 + 1) =
      ((spineLen W1 : Int) - 1) :: J (apps (x ⬝ b1 ⬝ Y3) ((Q3 ⬝ Y3) :: L2)) (m + 15) :=
    J_S W1 Q3 Y3 L2 (m + 15)
  have hspW : spineLen W1 = 2 := by show spineLen x + 1 = 2; omega
  have hspY : spineLen Y3 = 4 := by show spineLen x + 1 + 1 + 1 = 4; omega
  rw [show 3 * m + 49 = (m + 14) + ((m + 15) + (4 + (m + 15 + 1))) by omega, J_add]
  show J (apps (S ⬝ (ABX9 m).1 ⬝ (ABX9 m).2.1 ⬝ x) L) (m + 14) ++
    J (orb (m + 14) (apps (S ⬝ (ABX9 m).1 ⬝ (ABX9 m).2.1 ⬝ x) L)) _ = _
  rw [J_SA9, h1', J_add, J_X9, h2', J_add, j3, h3', j4, J_X9, hsp_x, hspW, hspY,
    show spineLen P1 = 4 from rfl]
  simp [word9]

theorem bot8_9_stage_word_orbit (m : Nat) :
    J (orb (stageStep9 m) bot8_9) (3 * m + 49) = word9 m := by
  obtain ⟨L, hL⟩ := bot8_9_stage_orbit m
  rw [hL]; exact bot8_9_stage_word m L

/-- The words of stages `0, …, n - 1` of `bot8_9`, one after another. -/
def words9 : Nat → List Int
  | 0 => []
  | n + 1 => words9 n ++ word9 n

theorem stageStep9_ge : ∀ n : Nat, 151 ≤ stageStep9 n
  | 0 => Nat.le_refl _
  | n + 1 => Nat.le_trans (stageStep9_ge n) (Nat.le_add_right _ _)

/-- From step `151` the jumps of `bot8_9` are the stage words in order. -/
theorem bot8_9_jumps_from_151 : ∀ n : Nat,
    J (orb 151 bot8_9) (stageStep9 n - 151) = words9 n
  | 0 => rfl
  | n + 1 => by
    have hge := stageStep9_ge n
    rw [show stageStep9 (n + 1) - 151 = (stageStep9 n - 151) + (3 * n + 49) by
      show stageStep9 n + (3 * n + 49) - 151 = _; omega]
    rw [J_add, bot8_9_jumps_from_151 n, ← orb_add,
      show 151 + (stageStep9 n - 151) = stageStep9 n by omega, bot8_9_stage_word_orbit]
    rfl

/-! ## `bot8_5` -/

/-- Join a phase to the rest of a run. -/
theorem J_chain {t t' : Term} {a b : Nat} {w w' : List Int}
    (hj : J t a = w) (ho : orb a t = t') (hr : J t' b = w') : J t (a + b) = w ++ w' := by
  rw [J_add, hj, ho, hr]

/-- One `S` step whose first argument has spine length `k + 1` jumps by `k`. -/
theorem J_S1 (a b c : Term) (L : List Term) (k : Nat) (hk : spineLen a = k + 1) :
    J (apps (S ⬝ a ⬝ b ⬝ c) L) 1 = [(k : Int)] := by
  rw [J_S a b c L 0, hk]
  show [((k + 1 : Nat) : Int) - 1] = _
  rw [show ((k + 1 : Nat) : Int) - 1 = (k : Int) by omega]

/-- The five jumps of the block `S P5 X Y`, the last one given. -/
def T5 (k : Int) : List Int := [1, 0, -1, 0, k]

/-- The first ten jumps of the block `S q5_0 X Y`. -/
def Q5 : List Int := [2, 0, -1, 2, 0, -1, 1, 0, -1, 0]

/-- The jump word of the first half of stage `m` of `bot8_5`. -/
def word5a (m : Nat) : List Int :=
  T5 0 ++ [1] ++ T5 2 ++ (List.replicate m 1 ++ Q5 ++ [2]) ++ [1] ++ T5 1 ++
    (List.replicate m 1 ++ Q5 ++ [3])

/-- The jump word of the second half of stage `m` of `bot8_5`. -/
def word5b (m : Nat) : List Int :=
  (List.replicate m 1 ++ Q5 ++ [0]) ++ (List.replicate (m + 1) 1 ++ Q5 ++ [2]) ++ T5 2 ++
    (List.replicate (m + 1) 1 ++ Q5 ++ [1]) ++ T5 3

/-- The jump word of stage `m` of `bot8_5`. -/
def word5 (m : Nat) : List Int := word5a m ++ word5b m

theorem seg_SP5 (X Y : Term) (L : List Term) :
    orb 4 (apps (S ⬝ P5 ⬝ X ⬝ Y) L) = apps (S ⬝ Y ⬝ (X ⬝ Y) ⬝ (Y ⬝ (S ⬝ Y) ⬝ (X ⬝ Y))) L ∧
    J (apps (S ⬝ P5 ⬝ X ⬝ Y) L) 4 = [1, 0, -1, 0] := by
  have h := seg X Y 4 (S ⬝ P5 ⬝ K ⬝ I) L (by decide +kernel)
  rw [show J (S ⬝ P5 ⬝ K ⬝ I) 4 = [1, 0, -1, 0] from by decide +kernel,
    show orb 4 (S ⬝ P5 ⬝ K ⬝ I) = S ⬝ I ⬝ (K ⬝ I) ⬝ (I ⬝ (S ⬝ I) ⬝ (K ⬝ I))
      from by decide +kernel] at h
  exact h

theorem J_SP5 (X Y : Term) (L : List Term) (k : Nat) (hk : spineLen Y = k + 1) :
    J (apps (S ⬝ P5 ⬝ X ⬝ Y) L) 5 = T5 k :=
  J_chain (seg_SP5 X Y L).2 (seg_SP5 X Y L).1
    (J_S1 Y (X ⬝ Y) (Y ⬝ (S ⬝ Y) ⬝ (X ⬝ Y)) L k hk)

theorem orb_SP5 (X Y : Term) (L : List Term) :
    orb 5 (apps (S ⬝ P5 ⬝ X ⬝ Y) L) =
      apps Y ((Y ⬝ (S ⬝ Y) ⬝ (X ⬝ Y)) :: (X ⬝ Y ⬝ (Y ⬝ (S ⬝ Y) ⬝ (X ⬝ Y))) :: L) :=
  (bot8_5_SP5_step X Y L).1

theorem J_Sq0 (X Y : Term) (L : List Term) (k : Nat) (hk : spineLen Y = k + 1) :
    J (apps (S ⬝ q5_0 ⬝ X ⬝ Y) L) 11 = Q5 ++ [(k : Int)] := by
  have h := seg X Y 10 (S ⬝ q5_0 ⬝ K ⬝ I) L (by decide +kernel)
  rw [show J (S ⬝ q5_0 ⬝ K ⬝ I) 10 = Q5 from by decide +kernel,
    show orb 10 (S ⬝ q5_0 ⬝ K ⬝ I) =
      S ⬝ I ⬝ (S ⬝ P5 ⬝ I) ⬝ (I ⬝ (S ⬝ I) ⬝ (S ⬝ P5 ⬝ I)) ⬝
        (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ S) ⬝ I) ⬝ (K ⬝ I) from by decide +kernel] at h
  exact J_chain h.2 h.1 (J_S1 Y (S ⬝ P5 ⬝ Y) (Y ⬝ (S ⬝ Y) ⬝ (S ⬝ P5 ⬝ Y))
    ((S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ S) ⬝ Y) :: (X ⬝ Y) :: L) k hk)

theorem J_Sq : ∀ (m : Nat) (X Y : Term) (L : List Term) (k : Nat), spineLen Y = k + 1 →
    J (apps (S ⬝ q5 m ⬝ X ⬝ Y) L) (m + 11) = List.replicate m 1 ++ Q5 ++ [(k : Int)]
  | 0, X, Y, L, k, hk => J_Sq0 X Y L k hk
  | m + 1, X, Y, L, k, hk => by
    have e := J_S (S ⬝ q5 m ⬝ r5 m) X Y L (m + 11)
    have ih := J_Sq m (r5 m) Y ((X ⬝ Y) :: L) k hk
    refine e.trans ?_
    show _ :: J (apps (S ⬝ q5 m ⬝ r5 m ⬝ Y) ((X ⬝ Y) :: L)) (m + 11) = _
    rw [ih]; rfl

theorem bot8_5_half1_word (m : Nat) (L : List Term) :
    J (apps (stageTerm5 m) L) (2 * m + 39) = word5a m := by
  let qm := q5 m
  let rm := r5 m
  let qm1 := q5 (m + 1)
  let W1 := rm ⬝ (S ⬝ rm) ⬝ (S ⬝ qm ⬝ rm)
  let X2 := S ⬝ qm ⬝ rm ⬝ W1
  have o1 : orb 5 (apps (S ⬝ P5 ⬝ (S ⬝ qm) ⬝ rm) L) =
      apps (S ⬝ (S ⬝ P5 ⬝ (S ⬝ qm)) ⬝ W1 ⬝ X2) L := orb_SP5 (S ⬝ qm) rm L
  have j1 := J_SP5 (S ⬝ qm) rm L 0 rfl
  have o2 : orb 1 (apps (S ⬝ (S ⬝ P5 ⬝ (S ⬝ qm)) ⬝ W1 ⬝ X2) L) =
      apps (S ⬝ P5 ⬝ (S ⬝ qm) ⬝ X2) ((W1 ⬝ X2) :: L) := orb_S_apps _ _ _ _
  have j2 := J_S1 (S ⬝ P5 ⬝ (S ⬝ qm)) W1 X2 L 1 rfl
  let W3 := X2 ⬝ (S ⬝ X2) ⬝ (S ⬝ qm ⬝ X2)
  let L3 : List Term := W3 :: (S ⬝ qm ⬝ X2 ⬝ W3) :: (W1 ⬝ X2) :: L
  have o3 : orb 5 (apps (S ⬝ P5 ⬝ (S ⬝ qm) ⬝ X2) ((W1 ⬝ X2) :: L)) =
      apps (S ⬝ qm ⬝ rm ⬝ W1) L3 := orb_SP5 (S ⬝ qm) X2 ((W1 ⬝ X2) :: L)
  have j3 := J_SP5 (S ⬝ qm) X2 ((W1 ⬝ X2) :: L) 2 rfl
  obtain ⟨R4, h4, _, _⟩ := bot8_5_Sq_step m rm W1 L3
  let W4 := W1 ⬝ (S ⬝ W1) ⬝ (S ⬝ P5 ⬝ W1)
  let L5 : List Term := W4 :: (S ⬝ P5 ⬝ W1 ⬝ W4) :: (R4 ++ L3)
  have o4 : orb (m + 11) (apps (S ⬝ qm ⬝ rm ⬝ W1) L3) =
      apps (S ⬝ (S ⬝ P5 ⬝ (S ⬝ qm)) ⬝ (S ⬝ rm) ⬝ qm1) L5 := h4
  have j4 := J_Sq m rm W1 L3 2 rfl
  have o5 : orb 1 (apps (S ⬝ (S ⬝ P5 ⬝ (S ⬝ qm)) ⬝ (S ⬝ rm) ⬝ qm1) L5) =
      apps (S ⬝ P5 ⬝ (S ⬝ qm) ⬝ qm1) ((S ⬝ rm ⬝ qm1) :: L5) := orb_S_apps _ _ _ _
  have j5 := J_S1 (S ⬝ P5 ⬝ (S ⬝ qm)) (S ⬝ rm) qm1 L5 1 rfl
  let W6 := qm1 ⬝ (S ⬝ qm1) ⬝ (S ⬝ qm ⬝ qm1)
  let L6 : List Term := (S ⬝ qm ⬝ qm1 ⬝ W6) :: (S ⬝ rm ⬝ qm1) :: L5
  have o6 : orb 5 (apps (S ⬝ P5 ⬝ (S ⬝ qm) ⬝ qm1) ((S ⬝ rm ⬝ qm1) :: L5)) =
      apps (S ⬝ qm ⬝ rm ⬝ W6) L6 := orb_SP5 (S ⬝ qm) qm1 ((S ⬝ rm ⬝ qm1) :: L5)
  have j6 := J_SP5 (S ⬝ qm) qm1 ((S ⬝ rm ⬝ qm1) :: L5) 1 rfl
  have j7 := J_Sq m rm W6 L6 3 rfl
  have key := J_chain j1 o1 (J_chain j2 o2 (J_chain j3 o3 (J_chain j4 o4
    (J_chain j5 o5 (J_chain j6 o6 j7)))))
  rw [show 2 * m + 39 = 5 + (1 + (5 + ((m + 11) + (1 + (5 + (m + 11)))))) by omega]
  refine key.trans ?_
  simp [word5a, T5]

theorem bot8_5_half2_word (m : Nat) (L : List Term) :
    J (apps (S ⬝ q5 m ⬝ r5 m ⬝ (S ⬝ q5 (m + 1))) L) (3 * m + 45) = word5b m := by
  let qm := q5 m
  let rm := r5 m
  let qm1 := q5 (m + 1)
  obtain ⟨R1, h1, _, _⟩ := bot8_5_Sq_step m rm (S ⬝ qm1) L
  let W1 := S ⬝ qm1 ⬝ (S ⬝ (S ⬝ qm1)) ⬝ (S ⬝ P5 ⬝ (S ⬝ qm1))
  let X1 := S ⬝ P5 ⬝ (S ⬝ qm1) ⬝ W1
  let L1 : List Term := R1 ++ L
  have o1 : orb (m + 11) (apps (S ⬝ qm ⬝ rm ⬝ (S ⬝ qm1)) L) =
      apps (S ⬝ qm1 ⬝ W1 ⬝ X1) L1 := h1
  have j1 := J_Sq m rm (S ⬝ qm1) L 0 rfl
  obtain ⟨R2, h2, _, _⟩ := bot8_5_Sq_step (m + 1) W1 X1 L1
  let W2 := X1 ⬝ (S ⬝ X1) ⬝ (S ⬝ P5 ⬝ X1)
  let L2 : List Term := W2 :: (S ⬝ P5 ⬝ X1 ⬝ W2) :: (R2 ++ L1)
  have o2 : orb (m + 1 + 11) (apps (S ⬝ qm1 ⬝ W1 ⬝ X1) L1) =
      apps (S ⬝ P5 ⬝ (S ⬝ qm1) ⬝ W1) L2 := h2
  have j2 := J_Sq (m + 1) W1 X1 L1 2 rfl
  let W3 := W1 ⬝ (S ⬝ W1) ⬝ (S ⬝ qm1 ⬝ W1)
  let L3 : List Term := W3 :: (S ⬝ qm1 ⬝ W1 ⬝ W3) :: L2
  have o3 : orb 5 (apps (S ⬝ P5 ⬝ (S ⬝ qm1) ⬝ W1) L2) =
      apps (S ⬝ qm1 ⬝ (S ⬝ (S ⬝ qm1)) ⬝ (S ⬝ P5 ⬝ (S ⬝ qm1))) L3 := orb_SP5 (S ⬝ qm1) W1 L2
  have j3 := J_SP5 (S ⬝ qm1) W1 L2 2 rfl
  obtain ⟨R4, h4, _, _⟩ :=
    bot8_5_Sq_step (m + 1) (S ⬝ (S ⬝ qm1)) (S ⬝ P5 ⬝ (S ⬝ qm1)) L3
  let Z4 := S ⬝ P5 ⬝ (S ⬝ qm1)
  let W4 := Z4 ⬝ (S ⬝ Z4) ⬝ (S ⬝ P5 ⬝ Z4)
  let L4 : List Term := (S ⬝ P5 ⬝ Z4 ⬝ W4) :: (R4 ++ L3)
  have o4 : orb (m + 1 + 11)
      (apps (S ⬝ qm1 ⬝ (S ⬝ (S ⬝ qm1)) ⬝ (S ⬝ P5 ⬝ (S ⬝ qm1))) L3) =
      apps (S ⬝ P5 ⬝ (S ⬝ qm1) ⬝ W4) L4 := h4
  have j4 := J_Sq (m + 1) (S ⬝ (S ⬝ qm1)) (S ⬝ P5 ⬝ (S ⬝ qm1)) L3 1 rfl
  have j5 := J_SP5 (S ⬝ qm1) W4 L4 3 rfl
  have key := J_chain j1 o1 (J_chain j2 o2 (J_chain j3 o3 (J_chain j4 o4 j5)))
  rw [show 3 * m + 45 = (m + 11) + ((m + 1 + 11) + (5 + ((m + 1 + 11) + 5))) by omega]
  refine key.trans ?_
  simp [word5b, T5]

theorem bot8_5_stage_word (m : Nat) (L : List Term) :
    J (apps (stageTerm5 m) L) (5 * m + 84) = word5 m := by
  obtain ⟨R, hR, _, _⟩ := bot8_5_half1 m L
  rw [show 5 * m + 84 = (2 * m + 39) + (3 * m + 45) by omega]
  exact J_chain (bot8_5_half1_word m L) hR (bot8_5_half2_word m (R ++ L))

theorem bot8_5_stage_word_orbit (m : Nat) :
    J (orb (stageStep5 m) bot8_5) (5 * m + 84) = word5 m := by
  obtain ⟨L, hL⟩ := bot8_5_stage_orbit m
  rw [hL]; exact bot8_5_stage_word m L

/-- The words of stages `0, …, n - 1` of `bot8_5`, one after another. -/
def words5 : Nat → List Int
  | 0 => []
  | n + 1 => words5 n ++ word5 n

theorem stageStep5_ge : ∀ n : Nat, 64 ≤ stageStep5 n
  | 0 => Nat.le_refl _
  | n + 1 => Nat.le_trans (stageStep5_ge n) (Nat.le_add_right _ _)

/-- From step `64` the jumps of `bot8_5` are the stage words in order. -/
theorem bot8_5_jumps_from_64 : ∀ n : Nat,
    J (orb 64 bot8_5) (stageStep5 n - 64) = words5 n
  | 0 => rfl
  | n + 1 => by
    have hge := stageStep5_ge n
    rw [show stageStep5 (n + 1) - 64 = (stageStep5 n - 64) + (5 * n + 84) by
      show stageStep5 n + (5 * n + 84) - 64 = _; omega]
    rw [J_add, bot8_5_jumps_from_64 n, ← orb_add,
      show 64 + (stageStep5 n - 64) = stageStep5 n by omega, bot8_5_stage_word_orbit]
    rfl

end JumpAtlasB
