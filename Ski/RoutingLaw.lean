import Ski.Horizon
import Ski.RoutingQ
open Term

/-!
# RoutingLaw: the routing law in the open form, from the two-argument horizon (Goal F, target (L))

THE LAW.  Let `b` be a pure-S term whose only variable is `x 0`, and let `σ = x 1`, `su = x 2` be variables.
In the head reduction of `b σ su r₁ … r_m` (any further arguments), no variable other than `x 0`, `σ`, `su`
ever comes to the head.  In particular, with `A = x 3`, `B = x 4` as further arguments: **no head run of
`b σ su A B` reaches a term with `A` at the head** (so none with `A` at the head and first argument `B`).

PROVED.
* `routing_law` (`Horizon.HSteps` on `PureSBasics.Open.VTerm`): the statement above, for every `b` with
  `only0 b`, every list of further arguments and every variable `c ∉ {0, 1, 2}`.  Proof: put `S` for `x 0`
  (`sub0`); head steps are kept (`hstep_sub`), `b` becomes closed, and `Horizon.horizon_ne` applies.
* `routing_law_trun`: the same for `StallLaw.trun` on the image `emb` of these terms in `StallLaw.Tm`:
  `trun n (emb b ⋆ x 1 ⋆ x 2 ⋆ x 3 ⋆ x 4) = some u → thd u ≠ x 3`.

WHICH PREFIXES ARE COVERED.  Exactly the prefixes `f = b σ` with `b` over `x 0` only and `σ` a variable, followed
by the variable `su`.  The law is false for `f = S S` (`RoutingQ.ce_SS`: there `A` is the SECOND argument of the
closed term `S S`) and for a closed prefix followed directly by `A` (`RoutingQ.ce_closed`).

Not covered: prefixes holding `σ` other than as the last argument, e.g. `S (S S σ)` (`S σ` IS covered: `b = S`).  For
`S (S S σ)` the conclusion is FALSE: `S (S S σ) su A B →³ A (su A) (σ A (su A)) B` (`A_head_open`), with first
argument `su A`, not `B`; so there only target (L)
("`A` at the head with first argument `B`") is proved in `Ski/FifthArg.lean` (`law_L`).

CONTROL (step 3).  With the rules of `K` and `I` the law FAILS: the closed SKI term `K (K (S S S))` routes
outright (`routing_fails_K`: `K (K (S S S)) σ su A B` reaches `A B (S A B)` in 4 steps).  So the law is about
`S`: it is the two-argument horizon, which `K` breaks.  (`UnitLaw.unit_K`, a different statement, the unit
spec, is also satisfiable with `K`; it brings no new variable to the head and is not a failure of this law.)

STATUS OF THIS LAW.  It is `Horizon.horizon_ne` with the names of the routing question attached, plus the
variable `x 0` inside `b`.  It answers the letter of target (L), not its substance (next paragraph).

WHAT THE LAW DOES NOT DO (open case 3 of the goal).  It is about the OPEN form: `σ` and `su` are variables,
and the run stops when one of them reaches the head.  In `UnitProtocol.Spec` they are the closed terms
`S (tw S (k + 1))` (as used in `round_of_spec`) and `S (tw P n)`, which the unit may fire, and the protocol
itself fires `σ` (`UnitProtocol.entry1`).  No reduction from the closed spec to the open form is given.  By
hand (substitution commutes with head steps while the head is `S`), the law bounds the closed run only until
`σ`, `su` (or `x 0`, itself a firing term in the tower) first reaches the head; so a pure-S solution of `Spec`
must bring `σ` or `su` to the head of `b σ su A B` first, which `Horizon.horizon_total` already gives.  After
that the open run stops and the closed run goes on.
So this law does NOT show that `Spec` has no pure-S solution.  Nothing about universality.
-/

namespace RoutingLaw
open PureSBasics.Open
open Horizon (HStep HSteps hv apps horizon_ne)
open Routing (vc)
open StallLaw (Tm trun tstep thdS thd)
open OrbitImage.KControl (krun)

local infixl:70 " ∙ " => VTerm.app
local infixl:100 " ⋆ " => Tm.app

/-- Only the variable `x 0` occurs. -/
def only0 : VTerm → Bool
  | .S => true
  | .var n => decide (n = 0)
  | .app f a => only0 f && only0 a

/-- `S` for the variable `x 0`. -/
def sub0 : VTerm → VTerm
  | .S => .S
  | .var 0 => .S
  | .var (n + 1) => .var (n + 1)
  | .app f a => sub0 f ∙ sub0 a

theorem vc_sub0 : ∀ {b : VTerm}, only0 b = true → vc (sub0 b) = true
  | .S, _ => rfl
  | .var 0, _ => rfl
  | .var (n + 1), h => by cases h
  | .app f a, h => by
    have h' : (only0 f && only0 a) = true := h
    simp only [Bool.and_eq_true] at h'
    show (vc (sub0 f) && vc (sub0 a)) = true
    rw [vc_sub0 h'.1, vc_sub0 h'.2]; rfl

theorem hstep_sub {t u : VTerm} (h : HStep t u) : HStep (sub0 t) (sub0 u) := by
  induction h with
  | S f g x => exact HStep.S _ _ _
  | left r _ ih => exact HStep.left _ ih

theorem hsteps_sub {t u : VTerm} (h : HSteps t u) : HSteps (sub0 t) (sub0 u) := by
  induction h with
  | refl t => exact .refl _
  | step h _ ih => exact .step (hstep_sub h) ih

theorem hv_sub : ∀ {t : VTerm} {c : Nat}, hv t = some c → c ≠ 0 → hv (sub0 t) = some c
  | .var 0, c, h, hc => by
    have : c = 0 := (Option.some.inj h).symm
    exact absurd this hc
  | .var (n + 1), _, h, _ => h
  | .app f _, _, h, hc => hv_sub (t := f) h hc
  | .S, _, h, _ => by cases h

theorem sub0_apps : ∀ (l : List VTerm) (t : VTerm), sub0 (apps t l) = apps (sub0 t) (l.map sub0)
  | [], _ => rfl
  | r :: l, t => sub0_apps l (t ∙ r)

/-- **The routing law, open form.**  For `b` over `x 0` only: in the head reduction of `b σ su ρ` no variable
other than `x 0`, `σ = x 1`, `su = x 2` comes to the head. -/
theorem routing_law {b : VTerm} (hb : only0 b = true) (ρ : List VTerm) {t : VTerm} {c : Nat}
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc2 : c ≠ 2)
    (h : HSteps (apps (b ∙ .var 1 ∙ .var 2) ρ) t) : hv t ≠ some c := by
  intro hv'
  have h' := hsteps_sub h
  rw [sub0_apps] at h'
  exact horizon_ne (vc_sub0 hb) hc1 hc2 (ρ.map sub0) h' (hv_sub hv' hc0)

/-! ## The same for `StallLaw.trun` -/

/-- Pure-S terms with variables as open terms of `StallLaw`. -/
def emb : VTerm → Tm
  | .S => .S
  | .var n => .x n
  | .app f a => emb f ⋆ emb a

theorem emb_S : ∀ {g : VTerm}, emb g = .S → g = .S
  | .S, _ => rfl
  | .var _, h => by cases h
  | .app _ _, h => by cases h

/-- A head step of the image is the image of a head step. -/
theorem tstep_emb : ∀ {t : VTerm} {u' : Tm}, tstep (emb t) = some u' → ∃ u, emb u = u' ∧ HStep t u
  | .app f a, u', h => by
    have h' : tstep (emb f ⋆ emb a) = some u' := h
    rw [MultiCounter.tstep_app] at h'
    cases hf : tstep (emb f) with
    | some f' =>
      rw [hf] at h'; simp only [Option.some.injEq] at h'; subst h'
      obtain ⟨fu, e, hs⟩ := tstep_emb hf
      exact ⟨fu ∙ a, by rw [← e]; rfl, HStep.left a hs⟩
    | none =>
      rw [hf] at h'
      match f, h' with
      | .app (.app g p) q, h' =>
        have hg : emb g = .S := by
          cases hgg : emb g with
          | S => rfl
          | K => rw [show emb (VTerm.app (VTerm.app g p) q) = emb g ⋆ emb p ⋆ emb q from rfl, hgg] at h'; simp at h'
          | I => rw [show emb (VTerm.app (VTerm.app g p) q) = emb g ⋆ emb p ⋆ emb q from rfl, hgg] at h'; simp at h'
          | x _ => rw [show emb (VTerm.app (VTerm.app g p) q) = emb g ⋆ emb p ⋆ emb q from rfl, hgg] at h'; simp at h'
          | app _ _ => rw [show emb (VTerm.app (VTerm.app g p) q) = emb g ⋆ emb p ⋆ emb q from rfl, hgg] at h'; simp at h'
        have eg := emb_S hg
        subst eg
        have h'' : some (emb p ⋆ emb a ⋆ (emb q ⋆ emb a)) = some u' := h'
        simp only [Option.some.injEq] at h''
        exact ⟨p ∙ a ∙ (q ∙ a), h'', HStep.S p q a⟩
      | .S, h' => simp [emb] at h'
      | .var _, h' => simp [emb] at h'
      | .app .S _, h' => simp [emb] at h'
      | .app (.var _) _, h' => simp [emb] at h'
  | .S, _, h => by simp [emb, tstep] at h
  | .var _, _, h => by simp [emb, tstep] at h

theorem trun_emb : ∀ (n : Nat) {t : VTerm} {u' : Tm}, trun n (emb t) = some u' → ∃ u, emb u = u' ∧ HSteps t u
  | 0, t, u', h => by
    simp only [trun, Option.some.injEq] at h
    exact ⟨t, h, .refl t⟩
  | n + 1, t, u', h => by
    cases hs : thdS (emb t) with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep (emb t) with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        obtain ⟨v, ev, hv1⟩ := tstep_emb h1
        subst ev
        obtain ⟨u, eu, hu⟩ := trun_emb n h
        exact ⟨u, eu, .step hv1 hu⟩

theorem thd_emb : ∀ {t : VTerm} {c : Nat}, thd (emb t) = .x c → hv t = some c
  | .var n, c, h => by
    have h' : Tm.x n = Tm.x c := h
    injection h' with e
    rw [e]; rfl
  | .app f _, c, h => thd_emb (t := f) h
  | .S, _, h => by cases h

/-- **The routing law for `trun`**: `A = x 3` never comes to the head of `b σ su A B`. -/
theorem routing_law_trun {b : VTerm} (hb : only0 b = true) {n : Nat} {u : Tm}
    (h : trun n (emb b ⋆ .x 1 ⋆ .x 2 ⋆ .x 3 ⋆ .x 4) = some u) : thd u ≠ .x 3 := by
  intro hd
  have h' : trun n (emb (apps (b ∙ .var 1 ∙ .var 2) [.var 3, .var 4])) = some u := h
  obtain ⟨v, ev, hv1⟩ := trun_emb n h'
  subst ev
  exact routing_law hb [.var 3, .var 4] (by decide) (by decide) (by decide) hv1 (thd_emb hd)

/-- Control: with the rule of `K` a prefix that drops `σ` and `su` routes. -/
theorem routing_fails_K :
    krun 4 (.K ⋆ (.K ⋆ (.S ⋆ .S ⋆ .S)) ⋆ .x 1 ⋆ .x 2 ⋆ .x 3 ⋆ .x 4) =
      some (Tm.x 3 ⋆ .x 4 ⋆ (.S ⋆ .x 3 ⋆ .x 4)) := rfl

/-- With `σ` not last in the prefix, `A` can reach the head: `S (S S σ) su A B →³ A (su A) (σ A (su A)) B`.  The
first argument is `su A`, not `B`, as `FifthArg.law_L` requires. -/
theorem A_head_open : trun 3 (.S ⋆ (.S ⋆ .S ⋆ .x 1) ⋆ .x 2 ⋆ .x 3 ⋆ .x 4) =
    some (Tm.x 3 ⋆ (.x 2 ⋆ .x 3) ⋆ (.x 1 ⋆ .x 3 ⋆ (.x 2 ⋆ .x 3)) ⋆ .x 4) := rfl

end RoutingLaw
