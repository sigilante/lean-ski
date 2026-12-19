import Ski.RFed
import Ski.Forget
open Term ParityStack RFed

/-!
# RTail: a last atom only ever receives terms that end in it (Goal R, D3 variant)

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal R, D3 variant); evidence `notes/checks/p3/goalr/`.

**Proved (right-end law).**  `rl t` is the rightmost leaf of `t`.  `RL R t`: every subterm of `t` that contains `R` has
rightmost leaf `R`.  It strengthens `RFed.Ord`.
* `rl_step`: one step of `step?` (any head step: `S`, `K` or `I`, any `R`) keeps `RL R` and adds no occurrence of `R`;
  `rl_hd`: so does every head run.  `rl_start`: `Tc ⬝ p ⬝ R` has `RL R` for an atom `R` and `Tc`, `p` free of `R`.
* `fed_end`: in every term `R ⬝ x ⬝ rest` reached by a head run from `Tc ⬝ p ⬝ R`, EVERY argument (`x` and each of `rest`)
  has rightmost leaf `R`.  So `R` only ever receives terms of the form `… R` (its own continuation re-applied, e.g. `S p R`
  or `p ⬝ R`), and `never_bare`: the original pair `p` is never an argument of `R` in any position, first or later.

**Proved (reuse gives the same bit).**  The pair is `p = S τ Q_l P_a` (`Forget.Tl` with no further arguments).
* `reround_le` (`2 ≤ a ≤ l`, base `S u` on `a`), `reround_gt` (`1 ≤ l < a`, base `S q` on `l`): if a continuation hands the
  argument `S ⬝ p ⬝ R'` (any `R'`) any `y` and any further arguments, one `S` step gives `p ⬝ y ⬝ (R' ⬝ y) ⋯`, the same race
  on the same numbers, and it enters the same exit as every other run of `p` (`Forget.exit_le`, `exit_gt` hold for all
  further arguments), with the same leftover `nn c Q d` (`d = l - a`) or `nn c P d` (`d = a - l - 1`).

**Argument, not formalized.**  Reusing the
  untouched pair by application yields the comparison already known; on a tie `a = l` the leftover is the bare base
  `nn c Q 0 = Q`, so separating `a = l` from `a < l` is a zero test of the leftover at the exit (`u` must tell `Q` from
  `L c N`), which is the Goal R question itself.

**What this is not.**  `R` is an atom, i.e. `K` or `I` (with `R = S` the theorems are vacuous), with `Tc`, `p` free of it; `fed_end` covers `Hd` runs (S steps) only; a real loop body is a term, and these laws treat it as opaque only
until it comes to the head.  `reround_*` covers reuse of `p` through `S ⬝ p ⬝ R'` applied to arguments, not terms built
from `p` in other ways (any use of a closed `p` is by application, but other wrappers are not covered here), and not a
pair whose numbers have been grown.  Nothing about universality.
-/

namespace RTail
open Forget

/-- Rightmost leaf. -/
def rl : Term → Term
  | app _ x => rl x
  | t => t

/-- Every subterm that contains `R` ends in `R`. -/
def RL (R : Term) : Term → Prop
  | app f x => (occ R (app f x) → rl x = R) ∧ RL R f ∧ RL R x
  | _ => True

theorem rl_free {R : Term} : ∀ {t : Term}, ¬ occ R t → RL R t
  | app _ _, h => ⟨fun h1 => absurd h1 h, rl_free fun hf => h (Or.inl hf), rl_free fun hx => h (Or.inr hx)⟩
  | S, _ => trivial
  | K, _ => trivial
  | I, _ => trivial

/-- A term ending in `R` contains `R`. -/
theorem occ_of_rl {R : Term} : ∀ {t : Term}, rl t = R → occ R t
  | app _ _, h => Or.inr (occ_of_rl h)
  | S, h => h
  | K, h => h
  | I, h => h

/-- One step keeps `RL`, and adds no occurrence of `R`. -/
theorem rl_step {R : Term} : ∀ {t t' : Term}, step? t = some t' → RL R t → RL R t' ∧ (occ R t' → occ R t)
  | S, _, h, _ => by simp [step?] at h
  | K, _, h, _ => by simp [step?] at h
  | I, _, h, _ => by simp [step?] at h
  | app f x, t', h, ⟨hfx, hf, hx⟩ => by
    cases e : step? f with
    | some f' =>
      simp only [step?, e, Option.some.injEq] at h; subst h
      obtain ⟨o', s'⟩ := rl_step e hf
      have s2 : occ R (app f' x) → occ R (app f x) := fun h1 => h1.elim (fun h2 => Or.inl (s' h2)) Or.inr
      exact ⟨⟨fun h1 => hfx (s2 h1), o', hx⟩, s2⟩
    | none =>
      simp only [step?, e] at h
      split at h
      · cases h; exact ⟨hx, Or.inr⟩
      · cases h; exact ⟨hf.2.2, fun h1 => Or.inl (Or.inr h1)⟩
      · rename_i y z
        cases h
        obtain ⟨-, ⟨-, -, hy⟩, hz⟩ := hf
        have e1 : occ R y ∨ occ R z ∨ occ R x → rl x = R := fun h1 =>
          hfx (h1.elim (fun h2 => Or.inl (Or.inl (Or.inr h2))) (fun h2 => h2.elim (fun h3 => Or.inl (Or.inr h3)) Or.inr))
        refine ⟨⟨fun h1 => e1 ?_, ⟨fun h1 => e1 ?_, hy, hx⟩, ⟨fun h1 => e1 ?_, hz, hx⟩⟩, ?_⟩
        · exact h1.elim (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3)))
            (fun h2 => h2.elim (fun h3 => Or.inr (Or.inl h3)) (fun h3 => Or.inr (Or.inr h3)))
        · exact h1.elim Or.inl (fun h2 => Or.inr (Or.inr h2))
        · exact h1.elim (fun h2 => Or.inr (Or.inl h2)) (fun h2 => Or.inr (Or.inr h2))
        · rintro ((h1 | h1) | (h1 | h1))
          · exact Or.inl (Or.inl (Or.inr h1))
          · exact Or.inr h1
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h1
      · cases h

/-- Every head run keeps `RL`. -/
theorem rl_hd {R : Term} : ∀ {n : Nat} {t t' : Term}, Hd n t t' → RL R t → RL R t'
  | _, _, _, .refl _, h => h
  | _, _, _, .step e _ h', h => rl_hd h' (rl_step e h).1

theorem rl_self {R : Term} (hR : ∀ f y, R ≠ f ⬝ y) : rl R = R ∧ RL R R := by
  cases R with
  | app f y => exact absurd rfl (hR f y)
  | _ => exact ⟨rfl, trivial⟩

theorem rl_start {R Tc p : Term} (hR : ∀ f y, R ≠ f ⬝ y) (hT : ¬ occ R Tc) (hp : ¬ occ R p) :
    RL R (Tc ⬝ p ⬝ R) :=
  ⟨fun _ => (rl_self hR).1, ⟨fun h => h.elim (fun h1 => absurd h1 hT) (fun h1 => absurd h1 hp), rl_free hT, rl_free hp⟩, (rl_self hR).2⟩

theorem rl_on {R : Term} : ∀ (rest : List Term) (t : Term), RL R (List.foldl Term.app t rest) → RL R t
  | [], _, h => h
  | a :: rest, t, h => (rl_on rest (t ⬝ a) h).2.1

/-- Once a head contains `R`, every later argument ends in `R`. -/
theorem rest_end {R : Term} : ∀ (rest : List Term) (t : Term), RL R (List.foldl Term.app t rest) → occ R t →
    ∀ y ∈ rest, rl y = R
  | [], _, _, _, _, hy => by simp at hy
  | a :: rest, t, h, ht, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy'
    · exact (rl_on rest (t ⬝ y) h).1 (Or.inl ht)
    · exact rest_end rest (t ⬝ a) h (Or.inl ht) y hy'

/-- **`R` only receives terms ending in `R`**: every argument of `R ⬝ x ⬝ rest`, reached from `Tc ⬝ p ⬝ R`. -/
theorem fed_end {R Tc p x : Term} (hR : ∀ f y, R ≠ f ⬝ y) (hT : ¬ occ R Tc) (hp : ¬ occ R p)
    {n : Nat} {rest : List Term} (h : Hd n (Tc ⬝ p ⬝ R) (List.foldl Term.app (R ⬝ x) rest)) :
    ∀ y ∈ x :: rest, rl y = R :=
  rest_end (x :: rest) R (rl_hd h (rl_start hR hT hp)) (occ_self hR).1

/-- **The pair is never handed to `R` bare**, as its first argument or any later one. -/
theorem never_bare {R Tc p x : Term} (hR : ∀ f y, R ≠ f ⬝ y) (hT : ¬ occ R Tc) (hp : ¬ occ R p)
    {n : Nat} {rest : List Term} (hm : p ∈ x :: rest) : ¬ Hd n (Tc ⬝ p ⬝ R) (List.foldl Term.app (R ⬝ x) rest) :=
  fun h => hp (occ_of_rl (fed_end hR hT hp h p hm))

/-- `τ = S S (S S)`. -/
abbrev τ : Term := S ⬝ S ⬝ (S ⬝ S)

/-- **Reuse, `a ≤ l`**: `S p R'` applied to `y` re-runs the same race, to the same exit and leftover. -/
theorem reround_le (c u Q R' y : Term) (a d : Nat) (r : List Term) :
    ∃ X β, Hd (1 + (8 * (a + 2) + 6))
      (List.foldl Term.app (S ⬝ (S ⬝ τ ⬝ nn c Q (a + 2 + d) ⬝ nn c (S ⬝ u) (a + 2)) ⬝ R' ⬝ y) r)
      (Exit u c (nn c Q d) X β) := by
  have h1 : Hd 1 (S ⬝ (S ⬝ τ ⬝ nn c Q (a + 2 + d) ⬝ nn c (S ⬝ u) (a + 2)) ⬝ R' ⬝ y)
      (S ⬝ τ ⬝ nn c Q (a + 2 + d) ⬝ nn c (S ⬝ u) (a + 2) ⬝ y ⬝ (R' ⬝ y)) := .step rfl rfl (.refl _)
  obtain ⟨X, β, h2⟩ := exit_le c u Q a d (y :: (R' ⬝ y) :: r)
  exact ⟨X, β, (h1.apps r).trans h2⟩

/-- **Reuse, `l < a`**: the same, to the other exit. -/
theorem reround_gt (c P q R' y : Term) (l d : Nat) (r : List Term) :
    ∃ X β, Hd (1 + (8 * (l + 1) + 10))
      (List.foldl Term.app (S ⬝ (S ⬝ τ ⬝ nn c (S ⬝ q) (l + 1) ⬝ nn c P (l + 1 + d + 1)) ⬝ R' ⬝ y) r)
      (Exit q c (nn c P d) X β) := by
  have h1 : Hd 1 (S ⬝ (S ⬝ τ ⬝ nn c (S ⬝ q) (l + 1) ⬝ nn c P (l + 1 + d + 1)) ⬝ R' ⬝ y)
      (S ⬝ τ ⬝ nn c (S ⬝ q) (l + 1) ⬝ nn c P (l + 1 + d + 1) ⬝ y ⬝ (R' ⬝ y)) := .step rfl rfl (.refl _)
  obtain ⟨X, β, h2⟩ := exit_gt c P q l d (y :: (R' ⬝ y) :: r)
  exact ⟨X, β, (h1.apps r).trans h2⟩

end RTail
