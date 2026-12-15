import Ski.FifthArg
import Ski.RoutingLaw
open Term

/-!
# FifthGoal: Goal F in its own words (corollaries of `Ski/FifthArg.lean`)

`order_law` (step 1: the order invariant), `goal_L` (target (L) with the goal's hypotheses; `occ 2 f` is given in the goal and not used), `order_needs_S`, `control_K`
(step 3: the law fails with the rule of `K`).  Nothing new is proved here beyond `FifthArg.run_inv`.
-/

namespace FifthArg
open StallLaw (Tm trun tstep thdS ton thd targs cl)
open OrbitImage.VarLaw (occ)
open OrbitImage.KControl (krun)
open SpecBound (A B)
local infixl:100 " ⋆ " => Tm.app


/-- **The order law (step 1 of Goal F).**  In an `S`-headed term reached from `f ⋆ su ⋆ A ⋆ B` (hypotheses of
`no_route`), `B` is at none of the indices 0, 1, 2 of the argument list.  So no reached `S`-headed state has `A` at index 0
or 1 and `B` at index 2: the two states `S A q B …` and `S p A B …` from which `A B` could be formed do not occur.
The restriction to `S`-headed states is needed (`order_needs_S`); a state with another head has no step. -/
theorem order_law {f su : Tm} (hf : lf B f = false) (hsu : lf B su = false) (cf : chain f = false)
    (csu : chain su = false) {n : Nat} {u : Tm} (h : trun n (f ⋆ su ⋆ A ⋆ B) = some u) (hu : thd u = .S)
    (i : Nat) (hi : i ≤ 2) : (targs u)[i]? ≠ some B := by
  obtain ⟨F, N, e, hF, hN, _, hfr⟩ := run_inv h (start_inv ⟨hf, hsu, rfl, cf, csu, rfl⟩)
  intro hB
  rw [e] at hB
  have key : ∀ y, y ∈ F ++ [N] → y ≠ B := by
    intro y hy e'
    rcases List.mem_append.1 hy with h1 | h1
    · have := hF y h1; rw [e'] at this; cases this
    · rw [List.mem_singleton.1 h1] at e'; rw [e'] at hN; cases hN
  have hlen : 3 ≤ (F ++ [N]).length := by
    rcases hfr hu with ⟨p, q, rfl, _⟩ | ⟨pre, L, rfl, hl, _⟩
    · simp
    · simp; omega
  have e2 : F ++ [N, B] = (F ++ [N]) ++ [B] := by simp
  rw [e2, List.getElem?_append_left (by omega)] at hB
  exact key B (List.mem_of_getElem? hB) rfl

/-- **Target (L) as Goal F states it**: `f` holds `σ = x 1` and `su = x 2`, and `B` does not occur in it. -/
theorem goal_L {f : Tm} (h1 : occ 1 f = true) (_h2 : occ 2 f = true) (hf : lf B f = false) {n : Nat} {u : Tm}
    (h : trun n (f ⋆ .x 2 ⋆ A ⋆ B) = some u) : ¬ (thd u = A ∧ ∃ rest, targs u = B :: rest) :=
  law_L 1 h1 hf h

/-- The order law is about `S`-headed states only: from `S S (σ su) su A B` the run stops after 2 steps with `su`
at the head, `A` at index 0 and `B` at index 2. -/
theorem order_needs_S : trun 2 (.S ⋆ .S ⋆ (.x 1 ⋆ .x 2) ⋆ .x 2 ⋆ A ⋆ B) =
    some (Tm.x 2 ⋆ A ⋆ (.x 1 ⋆ .x 2 ⋆ .x 2 ⋆ A) ⋆ B) := rfl

/-- **Control (step 3 of Goal F)**: with the rule of `K` the law fails.  The prefix `K (K (S S S)) (σ su)` meets
the hypotheses of `goal_L` (it holds `σ` and `su`, not `B`) and, followed by `su`, `A`, `B`, reaches
`A B (S A B)` in 4 steps.  The witness has to hold `K`: on a pure-S start the rules of `K` and `I` never fire. -/
theorem control_K : occ 1 (Tm.K ⋆ (.K ⋆ (.S ⋆ .S ⋆ .S)) ⋆ (.x 1 ⋆ .x 2)) = true ∧
    occ 2 (Tm.K ⋆ (.K ⋆ (.S ⋆ .S ⋆ .S)) ⋆ (.x 1 ⋆ .x 2)) = true ∧
    lf B (Tm.K ⋆ (.K ⋆ (.S ⋆ .S ⋆ .S)) ⋆ (.x 1 ⋆ .x 2)) = false ∧
    krun 4 (Tm.K ⋆ (.K ⋆ (.S ⋆ .S ⋆ .S)) ⋆ (.x 1 ⋆ .x 2) ⋆ .x 2 ⋆ A ⋆ B) = some (A ⋆ B ⋆ (.S ⋆ A ⋆ B)) :=
  ⟨rfl, rfl, rfl, rfl⟩
end FifthArg
