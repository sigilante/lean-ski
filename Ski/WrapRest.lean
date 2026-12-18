import Ski.TapeCell
import Ski.ColourOrd
import Ski.MultiCounter

/-!
# WrapRest: cheap kill tests for the wrapped-rest route (filters, not a construction)

`TapeCell` left one route open: in the program-first layout `P C0 C1 (X R)` (the `Spec` state `u t` with
`u = P C0 C1`, `t = X R`), can a run end at `C_a (M_a R) …` with `M_a R` read like `R`?  This file runs the
Poet's cheap tests (`notes/P3-ORBIT-ALGEBRA.md`, 2026-12-18).  Nothing here builds a cell; no universality claim.

WHAT IS PROVED.
1. `self_pop` (any `z R A`): `S S z R A ↠ R A (z R A)` in two `S` head steps (`StallLaw.trun`).  With `z`
   closed the start satisfies `TapeCell.Arg 0` (`self_pop_arg`), so the argument law does NOT forbid a second
   read: the tape `R` reaches the head, with the program's argument `A` as its first argument.
2. DUALITY, program first (`prog_first_tape_needs_tape`, from `ColourOrd.cord_steps`).  `block` takes closed data
   only, so it is not used; the start is labelled directly (`lstart`): `P ↦ 0`, `C0 = var 1 ↦ 1`,
   `C1 = var 2 ↦ 2`, tape `X ↦ 3`, `R = var 3 ↦ 3` (variables carry their index as label, so `R` is `var 3` here,
   not `x 0` as in `TapeCell`).  Invariant I holds there (`lstart_nodes`), hence in every reduct (any position,
   `LSteps`): a subterm containing a label-`≥ 3` leaf (a copy of tape material) is applied only to arguments that
   contain one.  Unlabelled corollaries (any `VSteps` reduct, and the head run via `RoutingLaw.emb`):
   `no_bare_callback`, `no_tape_drive_clean` — a subterm containing `R` is never applied to an argument built
   from `C0`, `C1` alone; in particular `R C0' C1' …` with bare continuations is unreachable.
   Hypotheses: `P`, `X` closed pure-`S` (`Routing.vc`), tail `J = []`.
3. CALLBACK.  The substitution part is already `MultiCounter.trun_subst` (unconditional: `trun` steps only on an
   `S` head, so no variable is at the head before the end).  `callback_point`: every instance agrees with the
   open run up to the first variable at the head, and the open run stops there (`trun_var_head`).  The corollary
   as posed is FALSE: `passive_wrapped` reaches `C1 (X R) (C0 C1 (X R))` (the end shape `C_a (M R)` with
   `M = X`) with no continuation at the head before the end; `TapeCell.no_wrapped_first` is about the `R`-first
   layout only.  The gap: excluding it needs "`M R` is read like `R`", which is not a property of the run.
4. PROBES (no claim beyond the runs).  `probe_one`: closed `Q = S (S S) (S S)`, `Q C T ↠ T (C (S S C) T) …`
   (one continuation).  `probe_two`: the program state `u = S (S S) (S (S S C0)) C1` (NOT of the form `P C0 C1`
   with `P` closed) gives `u T ↠ T (C1 T) (C0 T (C1 T)) …`: the tape at the head with signed continuations.
   OPEN: a closed `P` with `P C0 C1 T ↠ T …` under `trun`; none was found by hand.
-/

namespace WrapRest

open StallLaw (Tm trun tstep thdS ton)
open TapeCell (Arg nv v arg_of_nv)

/-! ## 1. The self-pop letter -/

/-- **Self-pop.**  `S S z R A → S R (z R) A → R A (z R A)`: two `S` head steps, for every `z R A`. -/
theorem self_pop (z R A : Tm) :
    trun 2 (ton .S [.S, z, R, A]) = some (ton R [A, ton z [R, A]]) := rfl

/-- **The argument law allows a second read.**  For closed `z` the start `S S z R A` (`R = x 0`, `A = x 1`)
satisfies `Arg 0`, and two steps put the tape `R` at the head with `A` as its first argument; `Arg 0` still
holds there. -/
theorem self_pop_arg {z : Tm} (hz : nv z = true) :
    Arg 0 (ton .S [.S, z, v 0, v 1]) ∧
      trun 2 (ton .S [.S, z, v 0, v 1]) = some (ton (v 0) [v 1, ton z [v 0, v 1]]) ∧
      Arg 0 (ton (v 0) [v 1, ton z [v 0, v 1]]) := by
  have hSSz : nv (.app (.app .S .S) z) = true := by simp [nv, hz]
  have hA : Arg 0 (ton .S [.S, z, v 0, v 1]) :=
    ⟨⟨arg_of_nv hSSz, trivial, fun _ => hSSz⟩, trivial, fun e => by cases e⟩
  exact ⟨hA, self_pop z (v 0) (v 1), TapeCell.trun_arg 2 (self_pop z (v 0) (v 1)) hA⟩

/-! ## 2. Duality in the program-first layout (colour-ORD) -/

section Duality
open PureSBasics.Open
open ColourOrd (LTerm LSteps Nodes Ord mu paint erase cord_steps lift_steps mu_paint paint_nodes erase_paint
  node_of_sub erase_eq_app)

/-- The program-first start, labelled: `P` by `0`, `C0 = var 1`, `C1 = var 2`, the tape `X` by `3`, `R = var 3`. -/
def lstart (P X : VTerm) : LTerm :=
  .app (.app (.app (paint 0 P) (.var 1)) (.var 2)) (.app (paint 3 X) (.var 3))

/-- The unlabelled start `P C0 C1 (X R)`. -/
def vstart (P X : VTerm) : VTerm :=
  .app (.app (.app P (.var 1)) (.var 2)) (.app X (.var 3))

theorem erase_lstart (P X : VTerm) : erase (lstart P X) = vstart P X := by
  simp only [lstart, vstart, erase, erase_paint]

/-- Invariant I holds at the labelled start. -/
theorem lstart_nodes {P X : VTerm} (hP : Routing.vc P = true) (hX : Routing.vc X = true) :
    Nodes Ord (lstart P X) := by
  refine Nodes.mk ?_ (Nodes.mk ?_ (Nodes.mk ?_ (paint_nodes 0 hP) trivial) trivial)
    (Nodes.mk ?_ (paint_nodes 3 hX) trivial)
  all_goals
    show mu _ ≤ mu _
    simp only [mu, mu_paint 0 hP, mu_paint 3 hX]
    decide

/-- **Duality, program first.**  In every reduct `u` of the labelled start (any position), a subterm `f a`
whose function part contains tape material (a leaf of label `≥ 3`) has tape material in its argument. -/
theorem prog_first_tape_needs_tape {P X : VTerm} (hP : Routing.vc P = true) (hX : Routing.vc X = true)
    {u : LTerm} (h : LSteps (lstart P X) u) {f a : LTerm} (hs : ColourOrd.Sub (.app f a) u)
    (hf : 3 ≤ mu f) : 3 ≤ mu a :=
  Nat.le_trans hf (node_of_sub (cord_steps h (lstart_nodes hP hX)).1 hs)

/-- `cont t`: `t` is built by application from `C0 = var 1` and `C1 = var 2` alone (no `S`, no tape). -/
def cont : VTerm → Bool
  | .S => false
  | .var m => decide (1 ≤ m ∧ m ≤ 2)
  | .app f a => cont f && cont a

/-- A subterm of an erased term is the erasure of a labelled subterm. -/
theorem sub_lift : ∀ {x : LTerm} {s : VTerm}, Routing.Sub s (erase x) →
    ∃ s', ColourOrd.Sub s' x ∧ erase s' = s
  | .S l, s, h => by
    change Routing.Sub s .S at h
    cases h; exact ⟨.S l, .refl _, rfl⟩
  | .var n, s, h => by
    change Routing.Sub s (.var n) at h
    cases h; exact ⟨.var n, .refl _, rfl⟩
  | .app f a, s, h => by
    change Routing.Sub s (.app (erase f) (erase a)) at h
    cases h with
    | refl => exact ⟨.app f a, .refl _, rfl⟩
    | left _ h' => obtain ⟨s', hs', e⟩ := sub_lift h'; exact ⟨s', .left a hs', e⟩
    | right _ h' => obtain ⟨s', hs', e⟩ := sub_lift h'; exact ⟨s', .right f hs', e⟩

/-- A variable `var n` occurring in the erasure gives a label `≥ n`. -/
theorem le_mu_of_occ {n : Nat} : ∀ {x : LTerm}, 0 < occ n (erase x) → n ≤ mu x
  | .S _, h => by simp [erase, occ] at h
  | .var m, h => by
    simp only [erase, occ] at h
    by_cases e : m = n
    · subst e; exact Nat.le_refl _
    · simp [e] at h
  | .app f a, h => by
    simp only [erase, occ] at h
    show n ≤ max (mu f) (mu a)
    rcases Nat.eq_zero_or_pos (occ n (erase f)) with h0 | h0
    · rw [h0, Nat.zero_add] at h
      exact Nat.le_trans (le_mu_of_occ h) (Nat.le_max_right _ _)
    · exact Nat.le_trans (le_mu_of_occ h0) (Nat.le_max_left _ _)

/-- A term built from the continuations alone has every label `≤ 2`, in any labelling. -/
theorem mu_le_of_cont : ∀ {x : LTerm}, cont (erase x) = true → mu x ≤ 2
  | .S _, h => by simp [erase, cont] at h
  | .var m, h => by simp only [erase, cont, decide_eq_true_eq] at h; exact h.2
  | .app f a, h => by
    simp only [erase, cont, Bool.and_eq_true] at h
    exact Nat.max_le.2 ⟨mu_le_of_cont h.1, mu_le_of_cont h.2⟩

/-- **No bare callback** (unlabelled, any reduct).  From `P C0 C1 (X R)` (`P`, `X` closed pure `S`;
`C0 C1 R = var 1, var 2, var 3`), no reduct has a subterm `f a` with `R` in `f` and `a` built from `C0`, `C1`
alone. -/
theorem no_bare_callback {P X : VTerm} (hP : Routing.vc P = true) (hX : Routing.vc X = true) {u : VTerm}
    (h : VSteps (vstart P X) u) {f a : VTerm} (hs : Routing.Sub (.app f a) u) (hf : 0 < occ 3 f)
    (ha : cont a = true) : False := by
  obtain ⟨u', hu', e⟩ := lift_steps h (erase_lstart P X)
  subst e
  obtain ⟨s', hs', es⟩ := sub_lift hs
  obtain ⟨f', a', rfl, rfl, rfl⟩ := erase_eq_app es
  have h3 := prog_first_tape_needs_tape hP hX hu' hs' (le_mu_of_occ hf)
  exact absurd (Nat.le_trans h3 (mu_le_of_cont ha)) (by decide)

open RoutingLaw (emb trun_emb) in
/-- **The tape cannot drive with clean continuations** (head run).  The `S`-only head run from
`P C0 C1 (X R)` never reaches `R C' …` with `C'` built from `C0`, `C1` alone (e.g. `R C0 C1 …`). -/
theorem no_tape_drive_clean {P X : VTerm} (hP : Routing.vc P = true) (hX : Routing.vc X = true) {n : Nat}
    {u' : Tm} (h : trun n (emb (vstart P X)) = some u') {a : VTerm} (ha : cont a = true) (rest : List Tm) :
    u' ≠ ton (.x 3) (emb a :: rest) := fun e => by
  obtain ⟨u, eu, hs⟩ := trun_emb n h
  rw [e] at eu
  obtain ⟨s, hsub, es⟩ := TapeCell.ton_sub rest (T := .app (.x 3) (emb a)) eu
  have : s = .app (.var 3) a := TapeCell.emb_inj es
  subst this
  exact no_bare_callback hP hX (TapeCell.hsteps_vsteps hs) hsub (by simp [occ]) ha

end Duality

/-! ## 3. Callback: the substitution part, and the corollary as posed fails -/

open RoundCert (subst)

theorem thdS_ton : ∀ (l : List Tm) (t : Tm), thdS (ton t l) = thdS t
  | [], _ => rfl
  | a :: l, t => (thdS_ton l (.app t a)).trans rfl

/-- The open head run stops at a variable head. -/
theorem trun_var_head (i : Nat) (args : List Tm) (m : Nat) : trun (m + 1) (ton (.x i) args) = none := by
  simp [trun, thdS_ton, thdS]

/-- **Callback point.**  If the open run reaches a variable head `x i` after `n` steps, every instance run
(`σ` substituted for the variables) agrees with it up to there, with `σ i` at the head.  Before the end no
variable is at the head (`trun` steps only on an `S` head), so the instance can differ from the open run only
after a variable reaches the head. -/
theorem callback_point (σ : Nat → Tm) {n i : Nat} {t : Tm} {args : List Tm}
    (h : trun n t = some (ton (.x i) args)) :
    trun n (subst σ t) = some (ton (σ i) (args.map (subst σ))) := by
  rw [MultiCounter.trun_subst σ h, MultiCounter.subst_ton]; rfl

/-- `S S C0 C1 T → S C1 (C0 C1) T → C1 T (C0 C1 T)` for all `C0 C1 T`. -/
theorem passive_wrapped (C0 C1 T : Tm) :
    trun 2 (ton (.app .S .S) [C0, C1, T]) = some (ton C1 [T, ton C0 [C1, T]]) := rfl

/-- **The callback corollary as posed fails** in the program-first layout: with `P = S S` and `X = S` (closed
pure `S`), the run from `P C0 C1 (X R)` reaches `C1 (X R) …`, the end shape `C_a (M R)` with `M = X`, and
(`trun`) no variable is at the head before the end. -/
theorem callback_as_posed_fails :
    trun 2 (ton (.app .S .S) [.x 1, .x 2, .app .S (.x 0)]) =
      some (ton (.x 2) [.app .S (.x 0), ton (.x 1) [.x 2, .app .S (.x 0)]]) :=
  passive_wrapped _ _ _

/-! ## 4. Probes of the signed-continuation design (kernel-checked runs, no further claim) -/

/-- `Q = S (S S) (S S)`. -/
def Q : Tm := .app (.app .S (.app .S .S)) (.app .S .S)

/-- **One continuation.**  `Q C T ↠ T Y (C T Y)` with `Y = C (S S C) T`, in five steps. -/
theorem probe_one (C T : Tm) :
    trun 5 (ton Q [C, T]) = some (ton T [ton C [ton (.app .S .S) [C], T],
      ton C [T, ton C [ton (.app .S .S) [C], T]]]) := rfl

/-- `g C0 = S (S S C0)`. -/
def g (C0 : Tm) : Tm := .app .S (.app (.app .S .S) C0)

/-- **Two signed continuations.**  The program state `u = S (S S) (g C0) C1` (not of the form `P C0 C1` with
`P` closed) gives `u T ↠ T (C1 T) (C0 T (C1 T)) Y`, `Y = C1 (g C0 C1) T`, in six steps. -/
theorem probe_two (C0 C1 T : Tm) :
    trun 6 (ton .S [.app .S .S, g C0, C1, T]) =
      some (ton T [.app C1 T, ton C0 [T, .app C1 T], ton C1 [.app (g C0) C1, T]]) := rfl

end WrapRest
