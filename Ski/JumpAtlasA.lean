import Ski.SpineJumpWord
import Ski.SDynamicsAtlas8

/-!
# Exact stage jump words of `bot8_0`, `bot8_1`, `bot8_4`

Each stage of the three terms has an explicit jump word (`J`, the list of spine-length jumps of
the head run), given as a formula in the stage index `m`:

* `bot8_0`: `word0 m`, of length `6 * m + 13` (`bot8_0_stage_word`, `bot8_0_stage_word_orbit`,
  `bot8_0_jumps_from_19`);
* `bot8_1`: `word1 m`, of length `3 * m + 28` (`bot8_1_stage_word`, `bot8_1_stage_word_orbit`,
  `bot8_1_jumps_from_40`);
* `bot8_4`: `word4 m`, of length `6 * m + 20` (`bot8_4_stage_word`, `bot8_4_stage_word_orbit`,
  `bot8_4_jumps_from_19`).

The orbit shapes are those of the stage theorems of `SDynamicsAtlas8`; this file adds the words.
-/

open Term

namespace JumpAtlasA
open FireSemidec FireUnbounded FireDecidable
open HeadRec (apps)
open SDynamicsMin SpineJumpWord SDynamicsAtlas8
open SDynamicsSharp (bot8_0 bot8_1 bot8_4)

/-- `w` repeated `n` times. -/
def rep (w : List Int) : Nat → List Int
  | 0 => []
  | n + 1 => w ++ rep w n

theorem rep_snoc (w : List Int) : ∀ n : Nat, rep w (n + 1) = rep w n ++ w
  | 0 => by simp [rep]
  | n + 1 => by
    show w ++ rep w (n + 1) = (w ++ rep w n) ++ w
    rw [rep_snoc w n, List.append_assoc]

/-- `a (b a)^n = (a b)^n a`. -/
theorem rep_rotate (a b : List Int) : ∀ n : Nat, a ++ rep (b ++ a) n = rep (a ++ b) n ++ a
  | 0 => by simp [rep]
  | n + 1 => by
    show a ++ ((b ++ a) ++ rep (b ++ a) n) = ((a ++ b) ++ rep (a ++ b) n) ++ a
    rw [List.append_assoc, List.append_assoc, List.append_assoc, rep_rotate a b n]

/-! ## `bot8_0 = S (S S S) S (S S S)` -/

/-- The jump word of stage `m` of `bot8_0`. -/
def word0 (m : Nat) : List Int :=
  [1, -1, 2, 1, -1, 1, 1, -1] ++ rep [1, 1, -1, 2, 1, -1] m ++ [1, 1, -1, 2, 0]

/-- The same word, cut so that the repeated block ends on the jump `2`. -/
theorem word0_eq (m : Nat) :
    word0 m = [1, -1, 2, 1, -1, 1] ++ rep [1, -1, 1, 1, -1, 2] (m + 1) ++ [0] := by
  have h := rep_rotate [1, -1] [1, 1, -1, 2] m
  have e1 : ([1, -1] : List Int) ++ [1, 1, -1, 2] = [1, -1, 1, 1, -1, 2] := rfl
  have e2 : ([1, 1, -1, 2] : List Int) ++ [1, -1] = [1, 1, -1, 2, 1, -1] := rfl
  rw [e1, e2] at h
  rw [rep_snoc]
  show [1, -1, 2, 1, -1, 1] ++ ([1, -1] ++ rep [1, 1, -1, 2, 1, -1] m) ++ [1, 1, -1, 2, 0] = _
  rw [h]
  simp

/-- One layer of the unwinding loop: six steps. -/
theorem peel0 (Y Z : Term) (L : List Term) :
    (∃ L', orb 6 (apps (S ⬝ (ST0 ⬝ Y) ⬝ (S ⬝ (ST0 ⬝ Y)) ⬝ (ST0 ⬝ Z ⬝ (ST0 ⬝ Y))) L) =
      apps (S ⬝ (ST0 ⬝ Y) ⬝ (S ⬝ (ST0 ⬝ Y)) ⬝ (Z ⬝ (ST0 ⬝ Y))) L') ∧
    J (apps (S ⬝ (ST0 ⬝ Y) ⬝ (S ⬝ (ST0 ⬝ Y)) ⬝ (ST0 ⬝ Z ⬝ (ST0 ⬝ Y))) L) 6 =
      [1, 1, -1, 2, 1, -1] := by
  obtain ⟨o, j⟩ := seg Y Z 6 (S ⬝ (ST0 ⬝ K) ⬝ (S ⬝ (ST0 ⬝ K)) ⬝ (ST0 ⬝ I ⬝ (ST0 ⬝ K))) L
    (by decide +kernel)
  rw [show J (S ⬝ (ST0 ⬝ K) ⬝ (S ⬝ (ST0 ⬝ K)) ⬝ (ST0 ⬝ I ⬝ (ST0 ⬝ K))) 6 = [1, 1, -1, 2, 1, -1]
    by decide +kernel] at j
  exact ⟨⟨_ :: _ :: _ :: L, o⟩, j⟩

theorem unwind0 (Y : Term) : ∀ (m : Nat) (L : List Term),
    (∃ L', orb (6 * m) (apps (S ⬝ (ST0 ⬝ Y) ⬝ (S ⬝ (ST0 ⬝ Y)) ⬝ (X0 m ⬝ (ST0 ⬝ Y))) L) =
      apps (S ⬝ (ST0 ⬝ Y) ⬝ (S ⬝ (ST0 ⬝ Y)) ⬝ (X0_seed ⬝ (ST0 ⬝ Y))) L') ∧
    J (apps (S ⬝ (ST0 ⬝ Y) ⬝ (S ⬝ (ST0 ⬝ Y)) ⬝ (X0 m ⬝ (ST0 ⬝ Y))) L) (6 * m) =
      rep [1, 1, -1, 2, 1, -1] m
  | 0, L => ⟨⟨L, rfl⟩, rfl⟩
  | m + 1, L => by
    obtain ⟨⟨L1, o1⟩, j1⟩ := peel0 Y (X0 m) L
    obtain ⟨⟨L2, o2⟩, j2⟩ := unwind0 Y m L1
    have e : 6 * (m + 1) = 6 + 6 * m := by omega
    refine ⟨⟨L2, ?_⟩, ?_⟩
    · rw [e, orb_add]
      show orb (6 * m) (orb 6 (apps (S ⬝ (ST0 ⬝ Y) ⬝ (S ⬝ (ST0 ⬝ Y)) ⬝ (ST0 ⬝ X0 m ⬝ (ST0 ⬝ Y))) L)) = _
      rw [o1, o2]
    · rw [e, J_add]
      show J (apps (S ⬝ (ST0 ⬝ Y) ⬝ (S ⬝ (ST0 ⬝ Y)) ⬝ (ST0 ⬝ X0 m ⬝ (ST0 ⬝ Y))) L) 6 ++
        J (orb 6 (apps (S ⬝ (ST0 ⬝ Y) ⬝ (S ⬝ (ST0 ⬝ Y)) ⬝ (ST0 ⬝ X0 m ⬝ (ST0 ⬝ Y))) L)) (6 * m) = _
      rw [j1, o1, j2]; rfl

theorem bot8_0_stage_word (m : Nat) (L : List Term) :
    J (apps (stageTerm0 m) L) (6 * m + 13) = word0 m := by
  let Y : Term := ST0 ⬝ X0 m
  let A : Term := ST0 ⬝ Y
  -- the first eight steps
  obtain ⟨o1, j1⟩ := seg (X0 m) S 8 (S ⬝ T0 ⬝ (ST0 ⬝ K) ⬝ (ST0 ⬝ ST0 ⬝ (ST0 ⬝ K))) L
    (by decide +kernel)
  rw [show J (S ⬝ T0 ⬝ (ST0 ⬝ K) ⬝ (ST0 ⬝ ST0 ⬝ (ST0 ⬝ K))) 8 = [1, -1, 2, 1, -1, 1, 1, -1]
    by decide +kernel] at j1
  have o1' : orb 8 (apps (stageTerm0 m) L) =
      apps (S ⬝ A ⬝ (S ⬝ A) ⬝ (X0 m ⬝ A)) (_ :: _ :: _ :: L) := o1
  have j1' : J (apps (stageTerm0 m) L) 8 = [1, -1, 2, 1, -1, 1, 1, -1] := j1
  -- the loop
  obtain ⟨⟨L2, o2⟩, j2⟩ := unwind0 Y m (_ :: _ :: _ :: L)
  -- the last five steps
  obtain ⟨_, j3⟩ := seg Y S 5 (S ⬝ (ST0 ⬝ K) ⬝ (S ⬝ (ST0 ⬝ K)) ⬝ (X0_seed ⬝ (ST0 ⬝ K))) L2
    (by decide +kernel)
  rw [show J (S ⬝ (ST0 ⬝ K) ⬝ (S ⬝ (ST0 ⬝ K)) ⬝ (X0_seed ⬝ (ST0 ⬝ K))) 5 = [1, 1, -1, 2, 0]
    by decide +kernel] at j3
  have j3' : J (apps (S ⬝ A ⬝ (S ⬝ A) ⬝ (X0_seed ⬝ A)) L2) 5 = [1, 1, -1, 2, 0] := j3
  rw [show 6 * m + 13 = 8 + (6 * m + 5) by omega, J_add, j1', o1', J_add, j2, o2, j3']
  simp [word0]

theorem bot8_0_stage_word_orbit (m : Nat) :
    J (orb (stageStep0 m) bot8_0) (6 * m + 13) = word0 m := by
  obtain ⟨L, hL⟩ := bot8_0_stage_orbit m
  rw [hL]; exact bot8_0_stage_word m L

/-- The words of stages `0, …, n - 1` of `bot8_0`, one after another. -/
def words0 : Nat → List Int
  | 0 => []
  | n + 1 => words0 n ++ word0 n

theorem stageStep0_ge : ∀ n : Nat, 19 ≤ stageStep0 n
  | 0 => Nat.le_refl _
  | n + 1 => Nat.le_trans (stageStep0_ge n) (Nat.le_add_right _ _)

/-- From step `19` the jumps of `bot8_0` are the stage words in order. -/
theorem bot8_0_jumps_from_19 : ∀ n : Nat, J (orb 19 bot8_0) (stageStep0 n - 19) = words0 n
  | 0 => rfl
  | n + 1 => by
    have hge := stageStep0_ge n
    rw [show stageStep0 (n + 1) - 19 = (stageStep0 n - 19) + (6 * n + 13) by
      show stageStep0 n + (6 * n + 13) - 19 = _; omega]
    rw [J_add, bot8_0_jumps_from_19 n, ← orb_add,
      show 19 + (stageStep0 n - 19) = stageStep0 n by omega, bot8_0_stage_word_orbit]
    rfl


/-! ## `bot8_1 = S S S (S (S S S)) S` -/

/-- The eight jumps that end a pass, apart from the last one. -/
def Q1 : List Int := [0, 0, 1, 0, 1, -1, 0]

/-- The jump word of stage `m` of `bot8_1`. -/
def word1 (m : Nat) : List Int :=
  List.replicate m 1 ++ [0, 0, 1, 0, 1, -1, 0, 1, 1] ++
  List.replicate m 1 ++ [0, 0, 1, 0, 1, -1, 0, 2, 0, 1, 1] ++
  List.replicate m 1 ++ [0, 0, 1, 0, 1, -1, 0, 4]

/-- Unwinding the `m` layers of `AB1 m`: `m` steps, each of jump `1`. -/
theorem unwind1 : ∀ (m : Nat) (Y : Term) (L : List Term),
    (∃ L', orb m (apps (S ⬝ (AB1 m).1 ⬝ (AB1 m).2 ⬝ Y) L) = apps (S ⬝ A1_0 ⬝ B1_0 ⬝ Y) L') ∧
    J (apps (S ⬝ (AB1 m).1 ⬝ (AB1 m).2 ⬝ Y) L) m = List.replicate m 1
  | 0, _, L => ⟨⟨L, rfl⟩, rfl⟩
  | m + 1, Y, L => by
    let b' : Term := B1_0 ⬝ (S ⬝ (S ⬝ (AB1 m).1 ⬝ (AB1 m).2))
    have h1 : nxt (apps (S ⬝ (AB1 (m + 1)).1 ⬝ (AB1 (m + 1)).2 ⬝ Y) L) =
        apps (S ⬝ (AB1 m).1 ⬝ (AB1 m).2 ⬝ Y) ((b' ⬝ Y) :: L) :=
      orb_S_apps (S ⬝ (AB1 m).1 ⬝ (AB1 m).2) b' Y L
    obtain ⟨⟨L2, o2⟩, j2⟩ := unwind1 m Y ((b' ⬝ Y) :: L)
    refine ⟨⟨L2, ?_⟩, ?_⟩
    · show orb m (nxt (apps (S ⬝ (AB1 (m + 1)).1 ⬝ (AB1 (m + 1)).2 ⬝ Y) L)) = _
      rw [h1, o2]
    · show _ :: J (nxt (apps (S ⬝ (AB1 (m + 1)).1 ⬝ (AB1 (m + 1)).2 ⬝ Y) L)) m =
        1 :: List.replicate m 1
      rw [h1, j2, spineLen_apps_add, spineLen_apps_add]
      congr 1
      simp [spineLen]; omega

/-- The eight steps after the unwinding; the last jump is the spine length of `Y`. -/
theorem tail1 (Y : Term) (L : List Term) :
    J (apps (S ⬝ A1_0 ⬝ B1_0 ⬝ Y) L) 8 = Q1 ++ [(spineLen Y : Int)] := by
  obtain ⟨o, j⟩ := seg Y S 7 (S ⬝ A1_0 ⬝ B1_0 ⬝ K) L (by decide +kernel)
  rw [show J (S ⬝ A1_0 ⬝ B1_0 ⬝ K) 7 = Q1 by decide +kernel] at j
  let Z : Term := B1_0 ⬝ Y
  let W : Term := Y ⬝ Z
  have o' : orb 7 (apps (S ⬝ A1_0 ⬝ B1_0 ⬝ Y) L) =
      apps (S ⬝ W ⬝ (W ⬝ (S ⬝ W)) ⬝ (S ⬝ (S ⬝ W) ⬝ (W ⬝ (S ⬝ W)))) ((Z ⬝ W) :: L) := o
  have j' : J (apps (S ⬝ A1_0 ⬝ B1_0 ⬝ Y) L) 7 = Q1 := j
  rw [show (8 : Nat) = 7 + 1 from rfl, J_add, j', o']
  congr 1
  show [_] = [_]
  have hn : nxt (apps (S ⬝ W ⬝ (W ⬝ (S ⬝ W)) ⬝ (S ⬝ (S ⬝ W) ⬝ (W ⬝ (S ⬝ W)))) ((Z ⬝ W) :: L)) =
      apps (W ⬝ (S ⬝ (S ⬝ W) ⬝ (W ⬝ (S ⬝ W))) ⬝ (W ⬝ (S ⬝ W) ⬝ (S ⬝ (S ⬝ W) ⬝ (W ⬝ (S ⬝ W)))))
        ((Z ⬝ W) :: L) := orb_S_apps _ _ _ _
  rw [hn, spineLen_apps_add, spineLen_apps_add]
  congr 1
  simp [W, spineLen]; omega

/-- A whole pass: `m + 8` steps. -/
theorem pass1 (m : Nat) (Y : Term) (L : List Term) :
    J (apps (S ⬝ (AB1 m).1 ⬝ (AB1 m).2 ⬝ Y) L) (m + 8) =
      List.replicate m 1 ++ (Q1 ++ [(spineLen Y : Int)]) := by
  obtain ⟨⟨L', o⟩, j⟩ := unwind1 m Y L
  rw [J_add, j, o, tail1]

theorem bot8_1_stage_word (m : Nat) (L : List Term) :
    J (apps (stageTerm1 m) L) (3 * m + 28) = word1 m := by
  let a : Term := (AB1 m).1
  let b : Term := (AB1 m).2
  let a1 : Term := S ⬝ a ⬝ b
  let b1 : Term := B1_0 ⬝ (S ⬝ a1)
  let a2 : Term := S ⬝ a1 ⬝ b1
  let Y2 : Term := S ⬝ (S ⬝ a2) ⬝ (a2 ⬝ (S ⬝ a2))
  let Y3 : Term := a2 ⬝ (S ⬝ a2) ⬝ (B1_0 ⬝ Y2)
  -- pass 1, on `S a1`
  obtain ⟨R1, h1, _, _⟩ := bot8_1_S_step m (S ⬝ a1) L
  let L1 : List Term := (a2 ⬝ (S ⬝ a2) ⬝ Y2) :: (R1 ++ L)
  have o1 : orb (m + 8) (apps (stageTerm1 m) L) = apps (S ⬝ a1 ⬝ b1 ⬝ Y2) L1 := h1
  have j1 : J (apps (stageTerm1 m) L) (m + 8) = List.replicate m 1 ++ (Q1 ++ [1]) :=
    pass1 m (S ⬝ a1) L
  -- pass 2, on `Y2`
  obtain ⟨R2, h2, _, _⟩ := bot8_1_S_step (m + 1) Y2 L1
  let W2 : Term := Y2 ⬝ (B1_0 ⬝ Y2)
  let L2 : List Term :=
    (S ⬝ (S ⬝ W2) ⬝ (W2 ⬝ (S ⬝ W2))) ::
      (W2 ⬝ (S ⬝ W2) ⬝ (S ⬝ (S ⬝ W2) ⬝ (W2 ⬝ (S ⬝ W2)))) :: (R2 ++ L1)
  have o2 : orb (m + 1 + 8) (apps (S ⬝ a1 ⬝ b1 ⬝ Y2) L1) =
      apps (S ⬝ (S ⬝ a2) ⬝ (a2 ⬝ (S ⬝ a2)) ⬝ (B1_0 ⬝ Y2)) L2 := h2
  have j2 : J (apps (S ⬝ a1 ⬝ b1 ⬝ Y2) L1) (m + 1 + 8) =
      List.replicate (m + 1) 1 ++ (Q1 ++ [2]) := pass1 (m + 1) Y2 L1
  -- two steps
  obtain ⟨o3, j3⟩ := seg a1 b1 2
    (S ⬝ (S ⬝ (S ⬝ K ⬝ I)) ⬝ (S ⬝ K ⬝ I ⬝ (S ⬝ (S ⬝ K ⬝ I))) ⬝
      (B1_0 ⬝ (S ⬝ (S ⬝ (S ⬝ K ⬝ I)) ⬝ (S ⬝ K ⬝ I ⬝ (S ⬝ (S ⬝ K ⬝ I)))))) L2 (by decide +kernel)
  rw [show J (S ⬝ (S ⬝ (S ⬝ K ⬝ I)) ⬝ (S ⬝ K ⬝ I ⬝ (S ⬝ (S ⬝ K ⬝ I))) ⬝
      (B1_0 ⬝ (S ⬝ (S ⬝ (S ⬝ K ⬝ I)) ⬝ (S ⬝ K ⬝ I ⬝ (S ⬝ (S ⬝ K ⬝ I)))))) 2 = [0, 1]
    by decide +kernel] at j3
  let L3 : List Term := (B1_0 ⬝ Y2 ⬝ Y3) :: L2
  have o3' : orb 2 (apps (S ⬝ (S ⬝ a2) ⬝ (a2 ⬝ (S ⬝ a2)) ⬝ (B1_0 ⬝ Y2)) L2) =
      apps (S ⬝ a1 ⬝ b1 ⬝ Y3) L3 := o3
  have j3' : J (apps (S ⬝ (S ⬝ a2) ⬝ (a2 ⬝ (S ⬝ a2)) ⬝ (B1_0 ⬝ Y2)) L2) 2 = [0, 1] := j3
  -- pass 3, on `Y3`
  have j4 : J (apps (S ⬝ a1 ⬝ b1 ⬝ Y3) L3) (m + 1 + 8) =
      List.replicate (m + 1) 1 ++ (Q1 ++ [4]) := pass1 (m + 1) Y3 L3
  rw [show 3 * m + 28 = (m + 8) + ((m + 1 + 8) + (2 + (m + 1 + 8))) by omega,
    J_add, j1, o1, J_add, j2, o2, J_add, j3', o3', j4]
  simp [word1, Q1, List.replicate_succ]

theorem bot8_1_stage_word_orbit (m : Nat) :
    J (orb (stageStep1 m) bot8_1) (3 * m + 28) = word1 m := by
  obtain ⟨L, hL⟩ := bot8_1_stage_orbit m
  rw [hL]; exact bot8_1_stage_word m L

/-- The words of stages `0, …, n - 1` of `bot8_1`, one after another. -/
def words1 : Nat → List Int
  | 0 => []
  | n + 1 => words1 n ++ word1 n

theorem stageStep1_ge : ∀ n : Nat, 40 ≤ stageStep1 n
  | 0 => Nat.le_refl _
  | n + 1 => Nat.le_trans (stageStep1_ge n) (Nat.le_add_right _ _)

/-- From step `40` the jumps of `bot8_1` are the stage words in order. -/
theorem bot8_1_jumps_from_40 : ∀ n : Nat, J (orb 40 bot8_1) (stageStep1 n - 40) = words1 n
  | 0 => rfl
  | n + 1 => by
    have hge := stageStep1_ge n
    rw [show stageStep1 (n + 1) - 40 = (stageStep1 n - 40) + (3 * n + 28) by
      show stageStep1 n + (3 * n + 28) - 40 = _; omega]
    rw [J_add, bot8_1_jumps_from_40 n, ← orb_add,
      show 40 + (stageStep1 n - 40) = stageStep1 n by omega, bot8_1_stage_word_orbit]
    rfl


/-! ## `bot8_4 = S S S (S S) (S S) S` -/

/-- The jump word of stage `m` of `bot8_4`. -/
def word4 (m : Nat) : List Int :=
  [-1, -1, 1, 2, -1, -1, 2, 1, -1, 3] ++ rep [-1, -1, 3] m ++ [-1, -1, 1, 2] ++
    rep [-1, -1, 3] (m + 2)

/-- Peeling one `P4` layer: three steps. -/
theorem peel4 (X Y : Term) (L : List Term) :
    (∃ L', orb 3 (apps (P4 ⬝ (P4 ⬝ X) ⬝ Y) L) = apps (P4 ⬝ X ⬝ Y) L') ∧
    J (apps (P4 ⬝ (P4 ⬝ X) ⬝ Y) L) 3 = [-1, -1, 3] := by
  obtain ⟨o, j⟩ := seg X Y 3 (P4 ⬝ (P4 ⬝ K) ⬝ I) L (by decide +kernel)
  rw [show J (P4 ⬝ (P4 ⬝ K) ⬝ I) 3 = [-1, -1, 3] by decide +kernel] at j
  exact ⟨⟨_ :: L, o⟩, j⟩

/-- Unwinding `k` layers of `P4`: `3 * k` steps. -/
theorem unwind4 : ∀ (k : Nat) (Y : Term) (L : List Term),
    (∃ L', orb (3 * k) (apps (iterP4 (k + 1) X4_0 ⬝ Y) L) = apps (P4 ⬝ X4_0 ⬝ Y) L') ∧
    J (apps (iterP4 (k + 1) X4_0 ⬝ Y) L) (3 * k) = rep [-1, -1, 3] k
  | 0, _, L => ⟨⟨L, rfl⟩, rfl⟩
  | k + 1, Y, L => by
    obtain ⟨⟨L1, o1⟩, j1⟩ := peel4 (iterP4 k X4_0) Y L
    obtain ⟨⟨L2, o2⟩, j2⟩ := unwind4 k Y L1
    have e : 3 * (k + 1) = 3 + 3 * k := by omega
    refine ⟨⟨L2, ?_⟩, ?_⟩
    · rw [e, orb_add]
      show orb (3 * k) (orb 3 (apps (P4 ⬝ (P4 ⬝ iterP4 k X4_0) ⬝ Y) L)) = _
      rw [o1]; exact o2
    · rw [e, J_add]
      show J (apps (P4 ⬝ (P4 ⬝ iterP4 k X4_0) ⬝ Y) L) 3 ++
        J (orb 3 (apps (P4 ⬝ (P4 ⬝ iterP4 k X4_0) ⬝ Y) L)) (3 * k) = _
      rw [j1, o1]
      show _ ++ J (apps (iterP4 (k + 1) X4_0 ⬝ Y) L1) (3 * k) = _
      rw [j2]; rfl

theorem bot8_4_stage_word (m : Nat) (L : List Term) :
    J (apps (stageTerm4 m) L) (6 * m + 20) = word4 m := by
  let Y : Term := iterP4 (m + 1) X4_0
  let Z2 : Term := P4 ⬝ Y
  let W2 : Term := S ⬝ (S ⬝ S ⬝ S) ⬝ P4 ⬝ Z2
  -- the first ten steps
  obtain ⟨o1, j1⟩ := seg (iterP4 m X4_0) S 10
    (S ⬝ S ⬝ A4 ⬝ S ⬝ X4_0 ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ P4 ⬝ (P4 ⬝ K))) L (by decide +kernel)
  rw [show J (S ⬝ S ⬝ A4 ⬝ S ⬝ X4_0 ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ P4 ⬝ (P4 ⬝ K))) 10 =
    [-1, -1, 1, 2, -1, -1, 2, 1, -1, 3] by decide +kernel] at j1
  have o1' : orb 10 (apps (stageTerm4 m) L) = apps (Y ⬝ Z2) (_ :: _ :: _ :: _ :: L) := o1
  have j1' : J (apps (stageTerm4 m) L) 10 = [-1, -1, 1, 2, -1, -1, 2, 1, -1, 3] := j1
  -- unwind `m` layers
  obtain ⟨⟨L2, o2⟩, j2⟩ := unwind4 m Z2 (_ :: _ :: _ :: _ :: L)
  -- seven steps
  obtain ⟨o3, j3⟩ := seg Y S 7 (P4 ⬝ X4_0 ⬝ (P4 ⬝ K)) L2 (by decide +kernel)
  rw [show J (P4 ⬝ X4_0 ⬝ (P4 ⬝ K)) 7 = [-1, -1, 1, 2, -1, -1, 3] by decide +kernel] at j3
  have o3' : orb 7 (apps (P4 ⬝ X4_0 ⬝ Z2) L2) =
      apps (iterP4 (m + 1 + 1) X4_0 ⬝ W2) (_ :: _ :: L2) := o3
  have j3' : J (apps (P4 ⬝ X4_0 ⬝ Z2) L2) 7 = [-1, -1, 1, 2, -1, -1, 3] := j3
  -- unwind `m + 1` layers
  obtain ⟨_, j4⟩ := unwind4 (m + 1) W2 (_ :: _ :: L2)
  rw [show 6 * m + 20 = 10 + (3 * m + (7 + 3 * (m + 1))) by omega,
    J_add, j1', o1', J_add, j2, o2, J_add, j3', o3', j4]
  simp [word4, rep]

theorem bot8_4_stage_word_orbit (m : Nat) :
    J (orb (stageStep4 m) bot8_4) (6 * m + 20) = word4 m := by
  obtain ⟨L, hL⟩ := bot8_4_stage_orbit m
  rw [hL]; exact bot8_4_stage_word m L

/-- The words of stages `0, …, n - 1` of `bot8_4`, one after another. -/
def words4 : Nat → List Int
  | 0 => []
  | n + 1 => words4 n ++ word4 n

theorem stageStep4_ge : ∀ n : Nat, 19 ≤ stageStep4 n
  | 0 => Nat.le_refl _
  | n + 1 => Nat.le_trans (stageStep4_ge n) (Nat.le_add_right _ _)

/-- From step `19` the jumps of `bot8_4` are the stage words in order. -/
theorem bot8_4_jumps_from_19 : ∀ n : Nat, J (orb 19 bot8_4) (stageStep4 n - 19) = words4 n
  | 0 => rfl
  | n + 1 => by
    have hge := stageStep4_ge n
    rw [show stageStep4 (n + 1) - 19 = (stageStep4 n - 19) + (6 * n + 20) by
      show stageStep4 n + (6 * n + 20) - 19 = _; omega]
    rw [J_add, bot8_4_jumps_from_19 n, ← orb_add,
      show 19 + (stageStep4 n - 19) = stageStep4 n by omega, bot8_4_stage_word_orbit]
    rfl

end JumpAtlasA
