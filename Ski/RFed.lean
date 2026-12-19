import Ski.ParityStack
open Term ParityStack

/-!
# RFed: a last atom is only ever fed terms that contain it (Goal R, D3)

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal R, design D3); evidence `notes/checks/p3/goalr/`.

**Proved.**  Let `R` be an atom other than `S` (so `K` or `I`, inert in a head run).  `Ord R t`: every application
node `f ⬝ x` of `t` with `R` in `f` has `R` in `x`.
* `ord_step`: one step of `step?` (any head step: `S`, `K` or `I`) keeps `Ord R`.  `ord_hd`: so does every head run.
* `ord_start`: `Tc ⬝ p ⬝ R` has `Ord R` when `Tc` and `p` do not contain `R`.
* `fed_has`: every term reached by a head run from `Tc ⬝ p ⬝ R` with `R` at the head, `R ⬝ x ⬝ …`, has `R` in `x`.
* `no_tie`: so the D3 tie target `R ⬝ p ⬝ rest` is never reached, for EVERY `Tc` and `p` free of `R`, any `rest`,
  any number of steps.  The original pair cannot be handed back to a continuation `R` that is the last argument:
  `R` only ever receives arguments built after it (`R` occurs in them).

**What this is not.**  It kills the target shape `R ⬝ p ⬝ rest` with `R` the last argument and the data before it,
not the race: in the bounded `#eval` (`notes/checks/p3/goalr/`; the pair uses I markers and R = K, so it is not pure S) the race on a copy runs and the original pair
survives inside an argument (`S p R`).  Targets whose first argument contains `R` (e.g. `R ⬝ (p ⬝ R)`) are not
excluded.  Only head runs (`Hd`); `R` an atom.  `ord_step` covers every `step?` step (S, K, I); `Hd` runs take only S steps.  `Ord` is the two-label case of S19's colour-ORD, proved independently on SKI terms (not a formal use of ColourOrd).  Nothing about universality.
-/

namespace RFed

/-- `R` occurs in `t`. -/
def occ (R : Term) : Term → Prop
  | app f x => occ R f ∨ occ R x
  | t => t = R

/-- Every node `f ⬝ x` with `R` in `f` has `R` in `x`. -/
def Ord (R : Term) : Term → Prop
  | app f x => (occ R f → occ R x) ∧ Ord R f ∧ Ord R x
  | _ => True

theorem ord_free {R : Term} : ∀ {t : Term}, ¬ occ R t → Ord R t
  | app _ _, h => ⟨fun hf => absurd (Or.inl hf) h, ord_free fun hf => h (Or.inl hf), ord_free fun hx => h (Or.inr hx)⟩
  | S, _ => trivial
  | K, _ => trivial
  | I, _ => trivial

theorem occ_S {R : Term} (hRS : R ≠ S) : ¬ occ R S := fun h => hRS (h : S = R).symm

/-- One step keeps `Ord`, and adds no occurrence of `R`. -/
theorem ord_step {R : Term} (hRS : R ≠ S) : ∀ {t t' : Term}, step? t = some t' → Ord R t →
    Ord R t' ∧ (occ R t' → occ R t)
  | S, _, h, _ => by simp [step?] at h
  | K, _, h, _ => by simp [step?] at h
  | I, _, h, _ => by simp [step?] at h
  | app f x, t', h, ⟨hfx, hf, hx⟩ => by
    cases e : step? f with
    | some f' =>
      simp only [step?, e, Option.some.injEq] at h; subst h
      obtain ⟨o', s'⟩ := ord_step hRS e hf
      exact ⟨⟨fun h1 => hfx (s' h1), o', hx⟩, fun h1 => h1.elim (fun h2 => Or.inl (s' h2)) Or.inr⟩
    | none =>
      simp only [step?, e] at h
      split at h
      · cases h; exact ⟨hx, Or.inr⟩
      · cases h; exact ⟨hf.2.2, fun h1 => Or.inl (Or.inr h1)⟩
      · rename_i y z
        cases h
        obtain ⟨hyz, ⟨-, -, hy⟩, hz⟩ := hf
        have yx : occ R y → occ R x := fun h1 => hfx (Or.inr (hyz (Or.inr h1)))
        have zx : occ R z → occ R x := fun h1 => hfx (Or.inr h1)
        refine ⟨⟨fun h1 => Or.inr (h1.elim yx id), ⟨yx, hy, hx⟩, ⟨zx, hz, hx⟩⟩, ?_⟩
        rintro ((h1 | h1) | (h1 | h1))
        · exact Or.inl (Or.inl (Or.inr h1))
        · exact Or.inr h1
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1
      · cases h

/-- Every head run keeps `Ord`. -/
theorem ord_hd {R : Term} (hRS : R ≠ S) : ∀ {n : Nat} {t t' : Term}, Hd n t t' → Ord R t → Ord R t'
  | _, _, _, .refl _, h => h
  | _, _, _, .step e _ h', h => ord_hd hRS h' (ord_step hRS e h).1

theorem occ_self {R : Term} (hR : ∀ f y, R ≠ f ⬝ y) : occ R R ∧ Ord R R := by
  cases R with
  | app f y => exact absurd rfl (hR f y)
  | _ => exact ⟨rfl, trivial⟩

theorem ord_start {R Tc p : Term} (hR : ∀ f y, R ≠ f ⬝ y) (hT : ¬ occ R Tc) (hp : ¬ occ R p) :
    Ord R (Tc ⬝ p ⬝ R) :=
  ⟨fun _ => (occ_self hR).1, ⟨fun h => absurd h hT, ord_free hT, ord_free hp⟩, (occ_self hR).2⟩

theorem ord_on {R : Term} : ∀ (rest : List Term) (t : Term), Ord R (List.foldl Term.app t rest) → Ord R t
  | [], _, h => h
  | a :: rest, t, h => (ord_on rest (t ⬝ a) h).2.1

/-- `Ord` of `R ⬝ x ⬝ rest` forces `R` in `x`. -/
theorem ord_head {R x : Term} (hR : ∀ f y, R ≠ f ⬝ y) (rest : List Term)
    (h : Ord R (List.foldl Term.app (R ⬝ x) rest)) : occ R x := by
  have h1 := (ord_on rest _ h).1
  cases R with
  | app f y => exact absurd rfl (hR f y)
  | _ => exact h1 rfl

/-- **`R` is only fed terms that contain it.** -/
theorem fed_has {R Tc p x : Term} (hR : ∀ f y, R ≠ f ⬝ y) (hRS : R ≠ S) (hT : ¬ occ R Tc) (hp : ¬ occ R p)
    {n : Nat} {rest : List Term} (h : Hd n (Tc ⬝ p ⬝ R) (List.foldl Term.app (R ⬝ x) rest)) : occ R x :=
  ord_head hR rest (ord_hd hRS h (ord_start hR hT hp))

/-- **No tie target**: `R ⬝ p ⬝ rest` is never reached from `Tc ⬝ p ⬝ R`, for `Tc`, `p` free of `R`. -/
theorem no_tie {R Tc p : Term} (hR : ∀ f y, R ≠ f ⬝ y) (hRS : R ≠ S) (hT : ¬ occ R Tc) (hp : ¬ occ R p)
    (n : Nat) (rest : List Term) : ¬ Hd n (Tc ⬝ p ⬝ R) (List.foldl Term.app (R ⬝ p) rest) :=
  fun h => hp (fed_has hR hRS hT hp h)

end RFed
