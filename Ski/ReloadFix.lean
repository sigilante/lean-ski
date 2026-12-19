import Ski.ReloadRun
open Term HnfS

/-!
# Goal Q, stage 3: what a fixed-point base program would have to compute, and a law against it

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal Q).  The endless run needs a base program `Cz` with
`Cz ⬝ n ⬝ R ↠ R ⬝ hl (mus (ba e Cz') m) R ⬝ …` (`Cz'` a base of the same kind), so that `ReloadBase.zero`
can be applied again and again.  The store `mus (ba e Cz') m` holds a copy of a base, so it cannot be written
into `Cz`; it has to be *built* during the run.  This file proves a law about what a head run can build.

**Proved here** (for every term; "a step" is a head step `step?` on an `S`-headed term, as in `Hd`):
* `step_not_short`: a step never ends in `S` or in `S ⬝ α` (an `S` with fewer than two arguments).
* `step_two`: a step that ends in `S ⬝ α ⬝ β` came from `S ⬝ S ⬝ y ⬝ α`, and `β = y ⬝ α`.
* `hd_two`: so a head run of at least one step that ends in `S ⬝ α ⬝ β` has `β = y ⬝ α` for some `y`,
  and passes through `S ⬝ S ⬝ y ⬝ α` one step before.
* Corollaries for the data of the loop, as ends of head runs of at least one step: the letter `mu y`,
  the base `ba e C`, every store `mus (ba e C) m`, and the base program `cb Y` are never reached;
  the holder `hl Y X` is reached only if `X = y ⬝ (T3 ⬝ Y)` for some `y` (`hl_reach`).

**What this says about the fixed point** (the consequences below are hand arguments, not theorems here).
The data of the loop (letters, bases, stores, holders) are `S` with two arguments whose second argument is
not the first argument applied to something; by `hd_two` such terms are never the ENTIRE term after at least one head step;
they can still be supplied as arguments, or reached as the function part of a term with arguments after it (Wizard: `Hd 1 … (mu y ⬝ (z ⬝ J (fm y)))`).  In `Cz ⬝ n ⬝ R`, the reader `R` is the last argument, so `R` is first
used only when `Cz ⬝ n` has become `S ⬝ p ⬝ (y ⬝ p)` (by `hd_two`), and `p` is the last argument at that
moment.  Every candidate traced by hand (`Cz = X X` with `X y0 y1 y2 ↠ S y0 y0 y2 (hl (M (y0 y0)) y2) …`, and
the variants `y0 y2 W (hl … y2)`, `S (S S j) V`, the `T3` route, a lazy store `X X ⬝ V ↠ mus … ⬝ V`) needs at
that moment a `p` or a second argument of a shape that `hd_two` excludes, or a constant wrapper around a
value that also stands in the junk.  **No fixed point `Cz` is built here, no endless run is proved, and no
theorem says that none exists**: the obstruction for all `Cz` is not proved.  Nothing about universality.
-/

namespace ReloadFix
open ParityReader ParityStack
open StackTable (mu fm)
open MuPair (mus)
open FirstReader (hl)
open Launch (T3)
open SteeredLoop (J)
open RaceRound (U)
open SameCopy (ba)

/-- The two kinds of head step on an `S`-headed term. -/
theorem step_cases {t t' : Term} (hh : hdS t = true) (hs : step? t = some t') :
    (∃ y z x, t = S ⬝ y ⬝ z ⬝ x ∧ t' = y ⬝ x ⬝ (z ⬝ x)) ∨
    (∃ f x f', t = f ⬝ x ∧ t' = f' ⬝ x ∧ hdS f = true ∧ step? f = some f') := by
  cases t with
  | S => simp [step?] at hs
  | K => simp [hdS] at hh
  | I => simp [hdS] at hh
  | app f x =>
    cases h1 : step? f with
    | some f' =>
      right
      simp only [step?, h1, Option.some.injEq] at hs
      exact ⟨f, x, f', rfl, hs.symm, hh, h1⟩
    | none =>
      left
      cases f with
      | S => simp [step?] at hs
      | K => simp [hdS] at hh
      | I => simp [hdS] at hh
      | app g z =>
        cases g with
        | S => simp [step?] at hs
        | K => simp [hdS] at hh
        | I => simp [hdS] at hh
        | app g1 y =>
          cases g1 with
          | S =>
            simp only [step?, Option.some.injEq] at hs
            exact ⟨y, z, x, rfl, hs.symm⟩
          | K => simp [hdS] at hh
          | I => simp [hdS] at hh
          | app _ _ => unfold step? at hs; rw [h1] at hs; simp at hs

/-- A step never ends in `S` or in `S` with one argument. -/
theorem step_not_short {t t' : Term} (hh : hdS t = true) (hs : step? t = some t') : t' ≠ S ∧ ∀ α, t' ≠ S ⬝ α := by
  induction t generalizing t' with
  | S => simp [step?] at hs
  | K => simp [hdS] at hh
  | I => simp [hdS] at hh
  | app f x ihf _ =>
    rcases step_cases hh hs with ⟨y, z, x', _, rfl⟩ | ⟨f0, x0, f', ht, rfl, hf, h1⟩
    · exact ⟨fun h => (by cases h), fun α h => (by cases h)⟩
    · cases ht
      obtain ⟨h0, _⟩ := ihf hf h1
      exact ⟨fun h => (by cases h), fun α h => (by cases h; exact h0 rfl)⟩

/-- **The law**: a step ending in `S ⬝ α ⬝ β` came from `S ⬝ S ⬝ y ⬝ α`, with `β = y ⬝ α`. -/
theorem step_two {t α β : Term} (hh : hdS t = true) (hs : step? t = some (S ⬝ α ⬝ β)) :
    ∃ y, t = S ⬝ S ⬝ y ⬝ α ∧ β = y ⬝ α := by
  rcases step_cases hh hs with ⟨y, z, x, rfl, h⟩ | ⟨f, x, f', rfl, h, hf, h1⟩
  · cases h; exact ⟨z, rfl, rfl⟩
  · cases h; exact absurd rfl ((step_not_short hf h1).2 α)
/-- A head run of at least one step never ends in `S` or `S ⬝ α`. -/
theorem hd_not_short : ∀ {n : Nat} {a b : Term}, Hd (n + 1) a b → b ≠ S ∧ ∀ α, b ≠ S ⬝ α
  | 0, _, _, .step h1 h2 (.refl _) => step_not_short h2 h1
  | _ + 1, _, _, .step _ _ h3 => hd_not_short h3

/-- **A head run of at least one step ending in `S ⬝ α ⬝ β`** passes through `S ⬝ S ⬝ y ⬝ α`, `β = y ⬝ α`. -/
theorem hd_two : ∀ {n : Nat} {a α β : Term}, Hd (n + 1) a (S ⬝ α ⬝ β) →
    ∃ y, β = y ⬝ α ∧ Hd n a (S ⬝ S ⬝ y ⬝ α)
  | 0, _, _, _, .step h1 h2 (.refl _) => by
    obtain ⟨y, rfl, rfl⟩ := step_two h2 h1
    exact ⟨y, rfl, .refl _⟩
  | _ + 1, _, _, _, .step h1 h2 h3 => by
    obtain ⟨y, hy, h4⟩ := hd_two h3
    exact ⟨y, hy, .step h1 h2 h4⟩

/-! ## The data of the loop are never computed -/

theorem mu_unreach {n : Nat} {a y : Term} : ¬ Hd (n + 1) a (mu y) := fun h => by
  obtain ⟨z, hz, _⟩ := hd_two (h : Hd (n + 1) a (S ⬝ (S ⬝ Launch.F1) ⬝ J (fm y)))
  simp only [J] at hz; cases hz
theorem ba_unreach {n : Nat} {a e C : Term} : ¬ Hd (n + 1) a (ba e C) := fun h => by
  obtain ⟨z, hz, _⟩ := hd_two (h : Hd (n + 1) a (S ⬝ (S ⬝ (J e ⬝ (S ⬝ S))) ⬝ J C))
  simp only [J] at hz; cases hz
theorem mus_unreach {n : Nat} {a e C : Term} : ∀ m, ¬ Hd (n + 1) a (mus (ba e C) m)
  | 0 => ba_unreach
  | _ + 1 => mu_unreach
theorem cb_unreach {n : Nat} {a Y : Term} : ¬ Hd (n + 1) a (ReloadBase.cb Y) :=
  fun h => (hd_not_short h).2 _ rfl
/-- The holder `hl Y X` is computed only if its second side is something applied to `T3 ⬝ Y`. -/
theorem hl_reach {n : Nat} {a Y X : Term} (h : Hd (n + 1) a (hl Y X)) : ∃ y, X = y ⬝ (T3 ⬝ Y) :=
  (hd_two (h : Hd (n + 1) a (S ⬝ (T3 ⬝ Y) ⬝ X))).elim fun y h => ⟨y, h.1⟩

end ReloadFix
