import Ski.UpThenDown
open Term HnfS

/-!
# A law for writing: a two-argument `S` head made by head reduction holds its first part in its second (§236, Part 2 (i))

No script (no candidate design was run; see the report in UNIV-P4-FEEDBACK).  `Hd` is head reduction of `S`-headed terms.

THE LAW.  `step_spine`, `made_spine`: if one or more head steps lead from `t` to `S P Q` (the whole term: `S` with exactly two
arguments), then `Q = y P` for some `y`; the last step was `S S y P → S P (y P)`.  `uu_not_made`: the write unit
`uu σ A = S (S (σ A)) (S sg)` is the result of no positive number of head steps, from any term.  `layer_spine`: a made spine
`S P (S h)` has `P = h`.  (`step_app`, `step_not_S1`: a head step of an `S`-headed term yields neither an atom nor `S` with
one argument.)

WHAT IT SAYS ABOUT WRITING (a reading, not a theorem).  A walk call with the text on `[t₀, B]` and the accumulator `B` as the
next argument can wrap `B` by an `S` spine only when `t₀` comes to `S P Q` with `B` as third argument, giving `P B (Q B)`.  As
head reduction is deterministic and works on `t₀` until `t₀` is a head normal form, that spine is `t₀`'s own head normal form;
by `made_spine` it is either `t₀` itself (zero steps) or `S P (y P)`, so the written layer `y P B` holds `P`.  If `P` holds the
mark (as it must when `P` itself brings the mark to the head with the next position, `S (σ X)` in the unit), the written layer
holds the mark: marked layers, as in `ReRead2`.  For a layer applied to a visitor, `t₀ = S h x V`, zero steps is impossible.
ESCAPES (not excluded): (E4, found in review) a spine made as a SUBTERM earlier in the run and then brought to the head whole: `sg (S (K sg)) (S sg)` makes `uu K sg` as a subterm in two steps and, after one call, has it at the head, where it writes a mark-free wrapper `S sg ·`; (E1) `P` mark-free, the mark reached through `y` or the arguments behind `B`; (E2) an accumulator that is
not a trailing argument (inside the visitor, as `ReRead`'s bottom and `ReRead2` do; a third entry); (E3) a spine that is a
subterm of the start brought to the head whole (as `UpThenDown`'s units, which hold the mark).
WHAT THIS IS NOT.  Not an impossibility of writing.  Only whole terms equal to `S P Q` are covered; the step from "the run of
`t₀ B r` passes through `t₀`'s head normal form" to the walk is the reading above, not proved here.  Nothing about machines.

-/

namespace WriteLaw
open PausedCounter (sg)
open ParityReader (hdS)
open ParityStack (Hd)
open UpThenDown (uu)

/-- A head step of an `S`-headed term never yields a bare atom. -/
theorem step_app : ∀ {t u : Term}, hdS t = true → step? t = some u → ∃ a b, u = a ⬝ b
  | .S, _, _, h => by simp [step?] at h
  | .K, _, h, _ => by simp [hdS] at h
  | .I, _, h, _ => by simp [hdS] at h
  | .app f x, u, hs, h => by
    cases hf : step? f with
    | some f' =>
      simp only [step?, hf] at h
      exact ⟨f', x, (Option.some.inj h).symm⟩
    | none =>
      simp only [step?, hf] at h
      match f, hs, h with
      | .app (.app .S y) z, _, h => exact ⟨y ⬝ x, z ⬝ x, (Option.some.inj h).symm⟩
      | .I, hs, _ => simp [hdS] at hs
      | .app .K y, hs, _ => simp [hdS] at hs
      | .S, _, h => simp at h
      | .app .S _, _, h => simp at h
      | .app .I _, _, h => simp at h
      | .app (.app .K _) _, _, h => simp at h
      | .app (.app .I _) _, _, h => simp at h
      | .app (.app (.app _ _) _) _, _, h => simp at h
      | .K, hs, _ => simp [hdS] at hs

/-- A head step of an `S`-headed term never yields `S` applied to one argument. -/
theorem step_not_S1 {t P : Term} (hs : hdS t = true) (h : step? t = some (S ⬝ P)) : False := by
  cases t with
  | S => simp [step?] at h
  | K => simp [hdS] at hs
  | I => simp [hdS] at hs
  | app f x =>
    cases hf : step? f with
    | some f' =>
      simp only [step?, hf, Option.some.injEq, Term.app.injEq] at h
      obtain ⟨a, b, e⟩ := step_app (show hdS f = true from hs) hf
      rw [e] at h
      cases h.1
    | none =>
      simp only [step?, hf] at h
      split at h
      · simp [hdS] at hs
      · simp [hdS] at hs
      · simp only [Option.some.injEq, Term.app.injEq] at h
        cases h.1
      · simp at h

/-- **ONE STEP.**  If a head step of an `S`-headed term yields `S P Q`, then `Q = y P` for some `y`: the step was
`S S y P → S P (y P)`. -/
theorem step_spine {t P Q : Term} (hs : hdS t = true) (h : step? t = some (S ⬝ P ⬝ Q)) : ∃ y, Q = y ⬝ P := by
  cases t with
  | S => simp [step?] at h
  | K => simp [hdS] at hs
  | I => simp [hdS] at hs
  | app f x =>
    cases hf : step? f with
    | some f' =>
      simp only [step?, hf, Option.some.injEq, Term.app.injEq] at h
      obtain ⟨e1, _⟩ := h
      subst e1
      exact (step_not_S1 (show hdS f = true from hs) hf).elim
    | none =>
      simp only [step?, hf] at h
      split at h
      · simp [hdS] at hs
      · simp [hdS] at hs
      · rename_i y z
        simp only [Option.some.injEq, Term.app.injEq] at h
        obtain ⟨⟨e1, e2⟩, e3⟩ := h
        subst e1; subst e2
        exact ⟨z, e3.symm⟩
      · simp at h

/-- **THE LAW (head reduction).**  If at least one head step leads from `t` to `S P Q`, then `Q = y P` for some `y`. -/
theorem made_spine : ∀ {n : Nat} {t P Q : Term}, Hd (n + 1) t (S ⬝ P ⬝ Q) → ∃ y, Q = y ⬝ P
  | 0, _, _, _, .step h1 hs h2 => by cases h2; exact step_spine hs h1
  | _ + 1, _, _, _, .step _ _ h2 => made_spine h2

/-- **The write unit is never made.**  `uu σ A = S (S (σ A)) (S sg)` (the pattern that wraps the next argument `d` into the
mark-free layer `S sg d`) is not the result of any positive number of head steps, from any term, for any `σ`, `A`. -/
theorem uu_not_made {n : Nat} {t σ A : Term} : ¬ Hd (n + 1) t (uu σ A) := by
  intro h
  obtain ⟨y, e⟩ := made_spine h
  simp only [sg, Term.app.injEq] at e
  cases e.2.1

/-- The same for any write spine `S P (S h)` whose first part `P` is not `h`: if it is made by head steps, `P = h`. -/
theorem layer_spine {n : Nat} {t P h : Term} (hm : Hd (n + 1) t (S ⬝ P ⬝ (S ⬝ h))) : P = h := by
  obtain ⟨y, e⟩ := made_spine hm
  simp only [Term.app.injEq] at e
  exact e.2.symm

end WriteLaw
