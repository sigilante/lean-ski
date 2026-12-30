import Ski.JumpAtlasA

/-!
# The joining row: `bot8_2 = S (S S) S (S S S) S`

After six steps `bot8_2` is `bot8_1` with two arguments appended (`bot8_2_embeds_bot8_1`), so from
step `46` its jumps are the stage words of `bot8_1` (`bot8_2_jumps_from_46`).  `J_apps_frozen`:
appending pure arguments to a pure term without head normal form does not change its jumps.
-/

open Term

namespace JumpAtlasC
open FireSemidec FireUnbounded FireDecidable HnfS
open HeadRec (apps)
open SDynamicsMin (spineLen_apps_add)
open SDynamicsSharp SDynamicsAtlas8 SpineJumpWord JumpAtlasA

theorem J_apps_frozen {v : Term} (hvP : PureS v) (hv36 : fold v = 36)
    (L : List Term) (hL : ∀ x ∈ L, PureS x) (n : Nat) : J (apps v L) n = J v n := by
  rw [J_eq_map, J_eq_map]
  apply List.map_congr_left
  intro j _
  rw [orb_apps_frozen hvP hv36 L hL (j + 1), orb_apps_frozen hvP hv36 L hL j,
    spineLen_apps_add, spineLen_apps_add]
  omega

theorem bot8_2_jumps_from_46 (n : Nat) :
    J (orb 46 bot8_2) (stageStep1 n - 40) = words1 n := by
  obtain ⟨a, b, ha, hb, heq⟩ := bot8_2_embeds_bot8_1
  have h1P : PureS bot8_1 :=
    .app (.app (.app (.app .S .S) .S) (.app .S (.app (.app .S .S) .S))) .S
  have h36 : fold bot8_1 = 36 := by decide +kernel
  have hL : ∀ x ∈ [a, b], PureS x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact absurd hx (List.not_mem_nil)
  have e46 : orb 46 bot8_2 = orb 40 (apps bot8_1 [a, b]) := by
    rw [show (46 : Nat) = 6 + 40 from rfl, orb_add, heq]
  have hfull := J_apps_frozen h1P h36 [a, b] hL (40 + (stageStep1 n - 40))
  rw [J_add, J_add, J_apps_frozen h1P h36 [a, b] hL 40] at hfull
  rw [e46, List.append_cancel_left hfull]
  exact bot8_1_jumps_from_40 n

end JumpAtlasC
