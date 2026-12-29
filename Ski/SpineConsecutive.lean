import Ski.SDynamicsGrowth
import Ski.SmallestDivergent
open Term

/-!
# Two consecutive spine lengths along every endless pure-`S` head run

`FireUnbounded.spine_len_parity_both` shows that the spine length of a pure-`S` term without head
normal form (`fold t = 36`) takes both parities along the head run.  The same induction, with the
lengths compared exactly instead of mod 2, gives more:

* `spine_len_consecutive`: there are steps `n`, `m` with
  `spineLen (orb m t) = spineLen (orb n t) + 1`;
* `spine_len_two_residues`: so for every modulus `m ≥ 2` two steps have spine lengths with
  different residues mod `m`.

Nothing is said here about which of the two steps comes first, nor about how many residues occur
beyond two.

The module also records three facts about the runs of `Ski.SDynamicsMin` and
`Ski.SDynamicsGrowth`:

* `W_both_residues`: for `m ≥ 3` the run of `W m` takes both `3` and `4` mod `m`;
* `stageStep8_closed`, `expStageStep_closed`: stage `m` of `w8` starts at step `m² + 22m + 104`,
  and stage `m` of `e11` at step `96 · 2^m − 4m − 47` (stated without subtraction);
* `w8_link`, `w8_follows_B`, `w8_phase_start`: after 25 head steps `w8` is
  `SmallestDivergent.B` under five arguments (`linkArgs`), its run from there is the run of `B`
  with those arguments appended, and phase `j` of `SmallestDivergent.run` starts at step
  `j² + 22j + 105` of the run of `w8`.

"Two consecutive spine lengths" means two consecutive integers, not lengths at consecutive steps.
"Without head normal form" is `fold t = 36` throughout; for pure-`S` terms this holds exactly when
the head run never stops (`endless_iff`; one direction is `HnfS.no_hnf_of_bot`).  Further:
`two_residues_consecutive` (if only two residues occur they are consecutive), `w8_linkChain` (the
terms at steps 8 to 25 of `w8`), `w8_phase_after_stage`, `x_eq_U8`, `W_steps_zero_one`.
-/

namespace SpineConsecutive
open HnfS HnfSound Conv Ncfp Univwild Requote FireSemidec FireDecidable FireUnbounded
open HeadRec (apps apps_snoc steps_apps)
open ParityStack (Hd)

/-- Along the head run of a pure-`S` term with `fold t = 36`, two steps have spine lengths that
differ by exactly one.  Induction on an upper bound `N` for the number of leaves. -/
theorem spine_len_consecutive_aux : ∀ (N : Nat) {t : Term}, tsize t ≤ N → PureS t → fold t = 36 →
    ∃ n m, spineLen (orb m t) = spineLen (orb n t) + 1 := by
  intro N
  induction N with
  | zero =>
    intro t hsz _ _
    have := tsize_pos t; exfalso; omega
  | succ N ih =>
    intro t hsz ht h36
    have hnh : ¬ IsHnf t := fun hh => fold_hnf ht hh h36
    obtain ⟨a, b, c, L, et, ha, hb, hc⟩ := decompose_non_hnf ht hnh
    obtain ⟨k, v, ea, hv, hnv, hszv⟩ := strip_leading_S a ha
    have hv_lt : tsize v ≤ N := by
      have h1 : tsize (S ⬝ a ⬝ b ⬝ c) ≤ tsize t := by rw [et]; exact tsize_apps_ge _ L
      have h2 : tsize a < tsize (S ⬝ a ⬝ b ⬝ c) := by
        show tsize a < ((1 + tsize a) + tsize b) + tsize c
        have := tsize_pos b; have := tsize_pos c; omega
      omega
    obtain ⟨B, C, hstrip⟩ := strip_S_steps k v b c L
    rw [← ea, ← et] at hstrip
    have hstep1 : Steps t (apps (v ⬝ C ⬝ (B ⬝ C)) L) :=
      hstrip.trans (steps_apps L (.step (.S v B C) (.refl _)))
    obtain ⟨m0, hm0⟩ := steps_to_hd ht hstrip
    obtain ⟨m1, hm1⟩ := steps_to_hd ht hstep1
    have esp0 : spineLen (orb m0 t) = 3 + L.length := by
      rw [orb_of_hd hm0, spineLen_apps]; rfl
    rcases v with _ | _ | _ | ⟨vf, vx⟩
    · -- `v = S`: lengths `3 + |L|` and then `2 + |L|`
      have esp1 : spineLen (orb m1 t) = 2 + L.length := by
        rw [orb_of_hd hm1, spineLen_apps]; rfl
      exact ⟨m1, m0, by omega⟩
    · exact absurd hv PureS.not_K
    · exact absurd hv PureS.not_I
    · cases vf with
      | S => exact absurd rfl (hnv vx)
      | K => exact absurd hv.app_inv.1 PureS.not_K
      | I => exact absurd hv.app_inv.1 PureS.not_I
      | app vf₁ vy =>
        cases vf₁ with
        | S =>
          -- `v = S vy vx`: lengths `3 + |L|` and then `4 + |L|`
          have esp1 : spineLen (orb m1 t) = 4 + L.length := by
            rw [orb_of_hd hm1, spineLen_apps]; rfl
          exact ⟨m0, m1, by omega⟩
        | K => exact absurd hv.app_inv.1.app_inv.1 PureS.not_K
        | I => exact absurd hv.app_inv.1.app_inv.1 PureS.not_I
        | app vf₂ vz =>
          have hnhv : ¬ IsHnf (vf₂ ⬝ vz ⬝ vy ⬝ vx) := by
            rintro (e | ⟨_, e⟩ | ⟨_, _, e⟩)
            · cases e
            · cases e
            · injection e with e1 _; injection e1 with e2 _; cases e2
          rcases Nat.decEq (fold (vf₂ ⬝ vz ⬝ vy ⬝ vx)) 36 with hvne | hv36
          · -- `v` has a head normal form `H`, reached in at least one step: `spineLen H = 2`
            obtain ⟨H, hsH, hT⟩ := Conv.reach_frame hv
            have hH : IsHnf H := by
              rcases hT with hH | ⟨f₁, w₁, rfl, hf₁36⟩
              · exact hH
              · have h1 := InfNF.steps_fold hv hsH
                have h2 := Full.fold_frame (InfNF.steps_pure hv hsH).app_inv.2 hf₁36
                exact absurd (h1.symm.trans h2) hvne
            have hneH : vf₂ ⬝ vz ⬝ vy ⬝ vx ≠ H := fun e => hnhv (e ▸ hH)
            have hge2 : 2 ≤ spineLen H := spineLen_steps_pos_ge_two hv hsH hneH
            have hspH : spineLen H = 2 := by
              rcases hH with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
              · exact absurd hge2 (by show ¬ 2 ≤ 0; omega)
              · exact absurd hge2 (by show ¬ 2 ≤ 0 + 1; omega)
              · rfl
            have hsAll : Steps t (apps H (C :: (B ⬝ C) :: L)) :=
              hstep1.trans (steps_apps (C :: (B ⬝ C) :: L) hsH)
            obtain ⟨m2, hm2⟩ := steps_to_hd ht hsAll
            have esp2 : spineLen (orb m2 t) = 4 + L.length := by
              rw [orb_of_hd hm2, spineLen_apps, hspH]
              simp only [List.length_cons]; omega
            exact ⟨m0, m2, by omega⟩
          · -- `v` has none: the induction hypothesis, with `2 + |L|` arguments appended
            obtain ⟨j0, j1, hj⟩ := ih hv_lt hv hv36
            have hs0 : Steps t (apps (orb j0 (vf₂ ⬝ vz ⬝ vy ⬝ vx)) (C :: (B ⬝ C) :: L)) :=
              hstep1.trans (steps_apps (C :: (B ⬝ C) :: L) (orb_to_steps hv j0))
            have hs1 : Steps t (apps (orb j1 (vf₂ ⬝ vz ⬝ vy ⬝ vx)) (C :: (B ⬝ C) :: L)) :=
              hstep1.trans (steps_apps (C :: (B ⬝ C) :: L) (orb_to_steps hv j1))
            obtain ⟨n0, hn0⟩ := steps_to_hd ht hs0
            obtain ⟨n1, hn1⟩ := steps_to_hd ht hs1
            have esp0' : spineLen (orb n0 t) =
                spineLen (orb j0 (vf₂ ⬝ vz ⬝ vy ⬝ vx)) + (L.length + 2) := by
              rw [orb_of_hd hn0, spineLen_apps]; simp only [List.length_cons]
            have esp1' : spineLen (orb n1 t) =
                spineLen (orb j1 (vf₂ ⬝ vz ⬝ vy ⬝ vx)) + (L.length + 2) := by
              rw [orb_of_hd hn1, spineLen_apps]; simp only [List.length_cons]
            exact ⟨n0, n1, by omega⟩

/-- **Two consecutive spine lengths.**  For every pure-`S` term `t` with `fold t = 36`, two steps
of the head run have spine lengths that differ by exactly one. -/
theorem spine_len_consecutive {t : Term} (ht : PureS t) (h36 : fold t = 36) :
    ∃ n m, spineLen (orb m t) = spineLen (orb n t) + 1 :=
  spine_len_consecutive_aux (tsize t) (Nat.le_refl _) ht h36

/-- Consecutive integers differ mod every `m ≥ 2`. -/
theorem succ_mod_ne (a m : Nat) (hm : 2 ≤ m) : (a + 1) % m ≠ a % m := by
  intro h
  have h1 : (a + 1 - a) % m = 0 := Nat.sub_mod_eq_zero_of_mod_eq h
  have h2 : a + 1 - a = 1 := by omega
  rw [h2, Nat.mod_eq_of_lt (by omega)] at h1
  exact absurd h1 (by decide)

/-- **Two residues mod every `m ≥ 2`.**  For every pure-`S` term `t` with `fold t = 36` and every
modulus `m ≥ 2`, two steps of the head run have spine lengths with different residues mod `m`. -/
theorem spine_len_two_residues {t : Term} (ht : PureS t) (h36 : fold t = 36)
    (m : Nat) (hm : 2 ≤ m) :
    ∃ n n', spineLen (orb n' t) % m ≠ spineLen (orb n t) % m := by
  obtain ⟨n, n', h⟩ := spine_len_consecutive ht h36
  exact ⟨n, n', by rw [h]; exact succ_mod_ne _ m hm⟩

/-- No residue class mod `m ≥ 2` holds the whole run: the spine length is not constant mod `m`. -/
theorem spine_len_not_const_mod {t : Term} (ht : PureS t) (h36 : fold t = 36)
    (m : Nat) (hm : 2 ≤ m) (r : Nat) :
    ¬ ∀ n, spineLen (orb n t) % m = r := by
  intro hall
  obtain ⟨n, n', h⟩ := spine_len_two_residues ht h36 m hm
  exact h ((hall n').trans (hall n).symm)

/-! ## The family `W m` takes both of its residues -/

/-- For `m ≥ 3` the run of `SDynamicsGrowth.W m`, whose spine lengths are all `3` or `4` mod `m`
(`W_only_two_residues_mod_m`), takes both residues. -/
theorem W_both_residues {m : Nat} (hm : 3 ≤ m) :
    (∃ n, spineLen (orb n (SDynamicsGrowth.W m)) % m = 3 % m) ∧
    (∃ n, spineLen (orb n (SDynamicsGrowth.W m)) % m = 4 % m) := by
  obtain ⟨n, n', hne⟩ := spine_len_two_residues (SDynamicsGrowth.W_pure m)
    (SDynamicsGrowth.W_fold m) m (by omega)
  rcases SDynamicsGrowth.W_only_two_residues_mod_m hm n with h | h
  · rcases SDynamicsGrowth.W_only_two_residues_mod_m hm n' with h' | h'
    · exact absurd (h'.trans h.symm) hne
    · exact ⟨⟨n, h⟩, ⟨n', h'⟩⟩
  · rcases SDynamicsGrowth.W_only_two_residues_mod_m hm n' with h' | h'
    · exact ⟨⟨n', h'⟩, ⟨n, h⟩⟩
    · exact absurd (h'.trans h.symm) hne

/-! ## Closed forms of the stage starts of `w8` and `e11` -/

/-- Stage `m` of `w8` starts at step `m² + 22m + 104`. -/
theorem stageStep8_closed : ∀ m : Nat, SDynamicsMin.stageStep8 m = m * m + 22 * m + 104
  | 0 => rfl
  | m + 1 => by
    have ih := stageStep8_closed m
    have e : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    show SDynamicsMin.stageStep8 m + (23 + 2 * m) = _
    omega

/-- Stage `m` of `e11` starts at step `96 · 2^m − 4m − 47`. -/
theorem expStageStep_closed : ∀ m : Nat,
    SDynamicsGrowth.expStageStep m + 4 * m + 47 = 96 * 2 ^ m
  | 0 => rfl
  | m + 1 => by
    have ih := expStageStep_closed m
    have hp : 1 ≤ 2 ^ m := SDynamicsGrowth.two_pow_pos m
    have e : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    show SDynamicsGrowth.expStageStep m + (96 * 2 ^ m - 4) + 4 * (m + 1) + 47 = _
    omega

/-! ## The run of `w8` joins the run of `SmallestDivergent.B` after 25 steps -/

/-- The two definitions of iterated application agree. -/
theorem apps_eq : ∀ (t : Term) (l : List Term), PureSBasics.apps t l = apps t l
  | _, [] => rfl
  | t, x :: l => apps_eq (t ⬝ x) l

/-- On pure-`S` terms the head run `orb` follows `iter`. -/
theorem orb_of_iter : ∀ (k : Nat) {t v : Term}, PureS t → iter k t = some v → orb k t = v
  | 0, _, _, _, h => by cases h; rfl
  | k + 1, t, v, ht, h => by
    cases hs : step? t with
    | none => rw [iter, hs] at h; cases h
    | some u =>
      rw [iter, hs] at h
      have hst : Step t u := step?_sound hs
      have hu : PureS u := (wstep_pure hst.weak ht).1
      have e : nxt t = u := by simp [nxt, hs, hdS_of_pureS ht]
      show orb k (nxt t) = v
      rw [e]; exact orb_of_iter k hu h

/-- A term without head normal form keeps its run under any list of pure arguments. -/
theorem orb_apps_frozen : ∀ (L : List Term) {f : Term}, PureS f → fold f = 36 →
    (∀ x, x ∈ L → PureS x) → ∀ n, orb n (apps f L) = apps (orb n f) L
  | [], _, _, _, _, _ => rfl
  | x :: L, f, hf, h36, hL, n => by
    have hx : PureS x := hL x (List.mem_cons_self ..)
    show orb n (apps (f ⬝ x) L) = apps (orb n f ⬝ x) L
    rw [orb_apps_frozen L (.app hf hx) (SmallestDivergent.fold_bot_app h36 hx)
      (fun y hy => hL y (List.mem_cons_of_mem _ hy)) n,
      SDynamics.orb_app_frozen hf h36 x hx n]

/-- The five arguments under which `w8` runs `SmallestDivergent.B`: with `D = B S`,
`A∘ = S (S S) (S S)`, `F = S S A∘ D`, `Q = D (S S D) F`, `E = S (c S) D`, where `c` is
`SmallestDivergent.c`, they are `S, Q, A∘ D Q, D F Q, E`. -/
def linkArgs : List Term :=
  let B := SmallestDivergent.B
  let Ao := S ⬝ (S ⬝ S) ⬝ (S ⬝ S)
  let D := B ⬝ S
  let F := S ⬝ S ⬝ Ao ⬝ D
  let Q := D ⬝ (S ⬝ S ⬝ D) ⬝ F
  let E := S ⬝ (SmallestDivergent.c ⬝ S) ⬝ D
  [S, Q, Ao ⬝ D ⬝ Q, D ⬝ F ⬝ Q, E]

theorem linkArgs_pure : ∀ x, x ∈ linkArgs → PureS x := by
  have hB := SmallestDivergent.pure_B
  have hc := SmallestDivergent.pure_c
  have hS : PureS S := .S
  have hAo : PureS (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) := .app (.app .S (.app .S .S)) (.app .S .S)
  have hD : PureS (SmallestDivergent.B ⬝ S) := .app hB .S
  have hF := PureS.app (.app (.app hS hS) hAo) hD
  have hQ := PureS.app (.app hD (.app (.app hS hS) hD)) hF
  intro x hx
  simp only [linkArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact hS
  · exact hQ
  · exact .app (.app hAo hD) hQ
  · exact .app (.app hD hF) hQ
  · exact .app (.app hS (.app hc hS)) hD

/-- Twenty-five head steps take `w8` to `SmallestDivergent.B` under the five arguments. -/
theorem w8_link : orb 25 SDynamicsMin.w8 = apps SmallestDivergent.B linkArgs := by decide +kernel

/-- From step 25 on, the run of `w8` is the run of `SmallestDivergent.B` with the five arguments
appended. -/
theorem w8_follows_B (n : Nat) :
    orb (25 + n) SDynamicsMin.w8 = apps (orb n SmallestDivergent.B) linkArgs := by
  rw [orb_add, w8_link]
  exact orb_apps_frozen linkArgs SmallestDivergent.pure_B SmallestDivergent.fold_B linkArgs_pure n

/-- Phase `j` of the run of `SmallestDivergent.B` (`SmallestDivergent.run`) starts at step
`j² + 22j + 105` of the run of `w8`.  With `stageStep8_closed` this is one step after stage `j`
of `w8` starts (`w8_phase_after_stage`). -/
theorem w8_phase_start (j : Nat) :
    orb (j * j + 22 * j + 105) SDynamicsMin.w8 =
      apps (apps (SmallestDivergent.x j ⬝ (S ⬝ SmallestDivergent.x j)) (SmallestDivergent.args j))
        linkArgs := by
  have h := orb_of_iter _ SmallestDivergent.pure_B (SmallestDivergent.run j)
  have e : j * j + 22 * j + 105 = 25 + (j * j + 22 * j + 80) := by omega
  rw [e, w8_follows_B, h, SmallestDivergent.state, apps_eq]

/-- `SmallestDivergent.x j` is `SDynamicsMin.U8 (j + 1)`, and `SmallestDivergent.e j` is
`SDynamicsMin.V8 (j + 1)`. -/
theorem x_eq_U8 : ∀ j, SmallestDivergent.x j = SDynamicsMin.U8 (j + 1) ∧
    SmallestDivergent.e j = SDynamicsMin.V8 (j + 1)
  | 0 => ⟨rfl, rfl⟩
  | j + 1 => by
    obtain ⟨h1, h2⟩ := x_eq_U8 j
    have h3 : SmallestDivergent.x (j + 1) = SDynamicsMin.U8 (j + 2) := by
      show S ⬝ SmallestDivergent.x j ⬝ SmallestDivergent.e j =
        S ⬝ SDynamicsMin.U8 (j + 1) ⬝ SDynamicsMin.V8 (j + 1)
      rw [h1, h2]
    refine ⟨h3, ?_⟩
    show S ⬝ SmallestDivergent.a ⬝ (S ⬝ SmallestDivergent.x (j + 1)) =
      S ⬝ SDynamicsMin.x0 ⬝ (S ⬝ SDynamicsMin.U8 (j + 2))
    rw [h3]; rfl

/-- Phase `j` of `SmallestDivergent.run` starts one step after stage `j` of `w8`
(`SDynamicsMin.w8_stage_orbit`). -/
theorem w8_phase_after_stage (j : Nat) :
    orb (SDynamicsMin.stageStep8 j + 1) SDynamicsMin.w8 =
      apps (apps (SmallestDivergent.x j ⬝ (S ⬝ SmallestDivergent.x j)) (SmallestDivergent.args j))
        linkArgs := by
  rw [stageStep8_closed]; exact w8_phase_start j

/-- The eighteen terms at steps `8, …, 25` of the run of `w8`, from `S A B S` to `B` under the
five arguments, with `A`, `B`, `c` those of `SmallestDivergent`. -/
def linkChain : List Term :=
  let b := SmallestDivergent.c
  let a := S ⬝ (S ⬝ S)
  let A' := SmallestDivergent.A
  let B' := SmallestDivergent.B
  let D := B' ⬝ S
  let E := S ⬝ (b ⬝ S) ⬝ D
  let Ao := S ⬝ (S ⬝ S) ⬝ (S ⬝ S)
  let F := S ⬝ S ⬝ Ao ⬝ D
  let Q := D ⬝ (S ⬝ S ⬝ D) ⬝ F
  [S ⬝ A' ⬝ B' ⬝ S,
   S ⬝ (S ⬝ S) ⬝ b ⬝ S ⬝ D, S ⬝ S ⬝ S ⬝ (b ⬝ S) ⬝ D, S ⬝ (b ⬝ S) ⬝ (S ⬝ (b ⬝ S)) ⬝ D,
   b ⬝ S ⬝ D ⬝ E, S ⬝ (S ⬝ S) ⬝ S ⬝ S ⬝ (S ⬝ S) ⬝ D ⬝ E, S ⬝ S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ D ⬝ E,
   S ⬝ (S ⬝ S) ⬝ a ⬝ (S ⬝ S) ⬝ D ⬝ E, S ⬝ S ⬝ (S ⬝ S) ⬝ Ao ⬝ D ⬝ E, S ⬝ Ao ⬝ (S ⬝ S ⬝ Ao) ⬝ D ⬝ E,
   Ao ⬝ D ⬝ F ⬝ E, S ⬝ S ⬝ D ⬝ (S ⬝ S ⬝ D) ⬝ F ⬝ E, S ⬝ (S ⬝ S ⬝ D) ⬝ (D ⬝ (S ⬝ S ⬝ D)) ⬝ F ⬝ E,
   S ⬝ S ⬝ D ⬝ F ⬝ Q ⬝ E, S ⬝ F ⬝ (D ⬝ F) ⬝ Q ⬝ E, S ⬝ S ⬝ Ao ⬝ D ⬝ Q ⬝ (D ⬝ F ⬝ Q) ⬝ E,
   S ⬝ D ⬝ (Ao ⬝ D) ⬝ Q ⬝ (D ⬝ F ⬝ Q) ⬝ E, B' ⬝ S ⬝ Q ⬝ (Ao ⬝ D ⬝ Q) ⬝ (D ⬝ F ⬝ Q) ⬝ E]

/-- Steps `8` to `25` of the run of `w8` are the terms of `linkChain`, in order. -/
theorem w8_linkChain :
    (List.range 18).map (fun i => orb (8 + i) SDynamicsMin.w8) = linkChain := by decide +kernel

/-- The twenty-five steps are real steps: `iter` does not stop before the link. -/
theorem w8_link_iter : iter 25 SDynamicsMin.w8 = some (apps SmallestDivergent.B linkArgs) := by
  decide +kernel

/-! ## Exactly two residues are consecutive; endless runs; steps 0 and 1 of `W m` -/

/-- If the spine lengths along the run take only the residues `r` and `s` mod `m ≥ 2`, then `r`
and `s` are consecutive mod `m`. -/
theorem two_residues_consecutive {t : Term} (ht : PureS t) (h36 : fold t = 36) (m : Nat)
    (hm : 2 ≤ m) (r s : Nat)
    (h : ∀ n, spineLen (orb n t) % m = r ∨ spineLen (orb n t) % m = s) :
    r = (s + 1) % m ∨ s = (r + 1) % m := by
  obtain ⟨n, n', e⟩ := spine_len_consecutive ht h36
  have key : spineLen (orb n' t) % m = (spineLen (orb n t) % m + 1) % m := by
    rw [e, Nat.mod_add_mod]
  have hne : spineLen (orb n' t) % m ≠ spineLen (orb n t) % m := by
    rw [e]; exact succ_mod_ne _ m hm
  rcases h n with h1 | h1 <;> rcases h n' with h2 | h2
  · exact absurd (h2.trans h1.symm) hne
  · right; rw [← h2, key, h1]
  · left; rw [← h2, key, h1]
  · exact absurd (h2.trans h1.symm) hne

/-- For a pure-`S` term, `fold t = 36` exactly when the head run never stops. -/
theorem endless_iff {t : Term} (ht : PureS t) :
    fold t = 36 ↔ ∀ n, (step? (orb n t)).isSome := by
  constructor
  · intro h n
    have hp := orb_pure ht n
    have hf : fold (orb n t) = 36 := (fold_wsteps (orb_to_steps ht n).weak ht).2.trans h
    rcases SDynamics.pureS_hnf_or_step hp with hh | ⟨u, hu⟩
    · exact absurd hf (fold_hnf hp hh)
    · rw [step?_of_step hp hu]; rfl
  · intro h
    refine (Conv.stable_iff ht).2 ?_
    rintro ⟨w, hs, hw⟩
    obtain ⟨v, he, _⟩ := eval_back hs ⟨Steps.refl w, SmallestDivergent.isHnf_whnf hw⟩
    obtain ⟨k, hk⟩ := steps_to_hd ht he.1
    have := h k
    rw [orb_of_hd hk, whnf_iff_step?_none.mp he.2] at this
    cases this

/-- The run of `W m` starts with spine lengths `3` and `4`. -/
theorem W_steps_zero_one (m : Nat) :
    spineLen (orb 0 (SDynamicsGrowth.W m)) = 3 ∧ spineLen (orb 1 (SDynamicsGrowth.W m)) = 4 :=
  ⟨rfl, rfl⟩

end SpineConsecutive
