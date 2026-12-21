import Ski.NoQuine
open Term HnfS

/-!
# LayerShape: no closed argument behind the marked variable (law P), and written layers are right-spine

Notes: `notes/P3-ORBIT-ALGEBRA.md` (2026-12-21, goal "GenuineCoupled certificate", component K1).  The law was found
by the Poet (hand proof) while routing blueprint B1's block; it is mechanized here.

SETTING.  Head runs `Hd` of terms over `S`, `K`, `I`, no rule for `K` or `I`.  The atom `I` marks a slot variable
(the accumulator `x1` of blueprint B1); `K` may stand for the other variables; a term is CLOSED if it contains
neither `K` nor `I` (`Taint.tb t = false`).

PROVED.
* `P t` (law P): `t` has no subterm `F ⬝ C` with `I` anywhere in `F` and `C` closed (only `S` leaves: no `K`, no
  `I`) — no subterm containing the marked variable is applied to a variable-free argument.
* `p_step`, `p_hd`: every head step, hence every head run, keeps `P`.  (New nodes `a c`, `b c`, `(a c)(b c)` and the
  context nodes `((a c)(b c)) r₁ ⋯ r_j` each have a partner `(S a b) c` or `(S a b c r₁ ⋯ r_{j-1}) r_j` in the old
  term with at least the same variables in the function part and the same closed argument.)
* `right_spine`: a one-hole context `D` (`OneHole`: the hole `I`, every other leaf closed) with `P D` is RIGHT-SPINE
  (`RightSpine`: `D = W₁ ⬝ (W₂ ⬝ ⋯ (W_k ⬝ I))` with closed `Wᵢ`).
* `layer_right_spine`: so in a head run from a start with `P`, every one-hole context that occurs is right-spine.
  For blueprint B1 (by hand, not formalized here): instantiate the block's open run with `x1 := I`, `x0, x2 := K`
  (`StallLaw.lift`), under the hypotheses that the template, the contexts, `zn` and `push` contain no literal `I` or
  `K` and that the shared context has no other leaves than `S` and its hole.  Then the block start `G ⬝ D[K] ⬝ I ⬝ K`
  satisfies `P`, so the layer `D[x1]` the block writes is right-spine; left-move layers such as `(V x1) V` with `V`
  closed never occur as subterms of any reachable state.

WHAT THIS IS NOT.  It does not exclude B1: right-spine contexts `W ⬝ [·]` remain (and are peelable when `W = S c d`).
Starts that violate `P` (a closed item to the right of `x1` in the template) are not covered.  Contexts that copy
the hole (several `I`) are not covered by `right_spine`.  Nothing about universality.
-/

namespace LayerShape
open ParityStack (Hd)
open ParityReader (hdS)
open SteeredLoop (on)
open WriteCompare (Occ)
open Taint (tb)

/-- `I` occurs. -/
def hI : Term → Bool
  | .I => true
  | .app f x => hI f || hI x
  | _ => false

theorem hI_app (f x : Term) : hI (f ⬝ x) = (hI f || hI x) := rfl

theorem noI_of_closed : ∀ {t : Term}, tb t = false → hI t = false
  | .S, _ => rfl
  | .K, _ => rfl
  | .I, h => by cases h
  | .app f x, h => by
    obtain ⟨h1, h2⟩ := (NoQuine.tb_or f x).1 h
    simp [hI, noI_of_closed h1, noI_of_closed h2]

/-- **Law P**: no closed argument behind a function part that contains `I`. -/
def P (t : Term) : Prop := ∀ F C, Occ (F ⬝ C) t → hI F = true → tb C = false → False

theorem hI_on_mono : ∀ (l : List Term) (X Y : Term), (hI X = true → hI Y = true) →
    hI (on X l) = true → hI (on Y l) = true
  | [], _, _, h, hx => h hx
  | z :: l, X, Y, h, hx => hI_on_mono l (X ⬝ z) (Y ⬝ z)
      (fun hxz => by
        simp only [hI_app, Bool.or_eq_true] at hxz ⊢
        rcases hxz with h1 | h1
        · exact .inl (h h1)
        · exact .inr h1) hx

/-- **One head step keeps `P`.** -/
theorem p_step {t u : Term} (hs : hdS t = true) (h : step? t = some u) (hp : P t) : P u := by
  intro F C hO hF hC
  obtain ⟨a, b, c, r, ht, hc⟩ := Adjacency.occ_step hs h hO
  have hQ : Occ (S ⬝ a ⬝ b ⬝ c) t := by rw [ht]; exact Adjacency.occ_self_on (S ⬝ a ⬝ b ⬝ c) r
  rcases hc with hold | e | e | ⟨r₁, r₂, er, e⟩
  · exact hp F C hold hF hC
  · injection e with e1 e2; subst e1 e2
    exact hp (S ⬝ a ⬝ F) C hQ (by simp [hI, hF]) hC
  · injection e with e1 e2; subst e1 e2
    exact hp (S ⬝ F ⬝ b) C hQ (by simp [hI, hF]) hC
  · rcases List.eq_nil_or_concat r₁ with rfl | ⟨r₀, z, rfl⟩
    · have e' : F ⬝ C = a ⬝ c ⬝ (b ⬝ c) := e
      injection e' with e1 e2; subst e1 e2
      obtain ⟨hb, hc0⟩ := (NoQuine.tb_or b c).1 hC
      have hcI := noI_of_closed hc0
      have ha : hI a = true := by simp only [hI_app, hcI, Bool.or_false] at hF; exact hF
      exact hp (S ⬝ a ⬝ b) c hQ (by simp [hI, ha]) hc0
    · rw [List.concat_eq_append] at e er
      have e' : F ⬝ C = on (a ⬝ c ⬝ (b ⬝ c)) r₀ ⬝ z := by rw [e]; simp [List.foldl_append]
      injection e' with e1 e2; subst e1 e2
      have hOcc : Occ (on (S ⬝ a ⬝ b ⬝ c) r₀ ⬝ C) t := by
        have h1 := Adjacency.occ_prefix (S ⬝ a ⬝ b ⬝ c) (r₀ ++ [C]) r₂
        rw [ht, er]
        have e3 : on (S ⬝ a ⬝ b ⬝ c) (r₀ ++ [C]) = on (S ⬝ a ⬝ b ⬝ c) r₀ ⬝ C := by simp [List.foldl_append]
        rw [e3] at h1; exact h1
      refine hp _ C hOcc ?_ hC
      exact hI_on_mono r₀ _ _ (fun h1 => by
        simp only [hI_app, Bool.or_eq_true] at h1 ⊢
        rcases h1 with (h1 | h1) | h1 | h1
        · exact .inl (.inl (.inr h1))
        · exact .inr h1
        · exact .inl (.inr h1)
        · exact .inr h1) hF

/-- **Every head run keeps `P`.** -/
theorem p_hd : ∀ {n : Nat} {t v : Term}, Hd n t v → P t → P v := by
  intro n t v h
  induction h with
  | refl => exact id
  | step h1 h2 _ ih => exact fun hp => ih (p_step h2 h1 hp)

/-- A one-hole context: the hole `I`, every other leaf closed. -/
inductive OneHole : Term → Prop
  | hole : OneHole .I
  | left {F C : Term} : OneHole F → tb C = false → OneHole (F ⬝ C)
  | right {F C : Term} : tb F = false → OneHole C → OneHole (F ⬝ C)

/-- A right-spine context `W₁ ⬝ (W₂ ⬝ ⋯ (W_k ⬝ I))`, closed `Wᵢ`. -/
inductive RightSpine : Term → Prop
  | hole : RightSpine .I
  | cons {W E : Term} : tb W = false → RightSpine E → RightSpine (W ⬝ E)

theorem oneHole_hI : ∀ {D : Term}, OneHole D → hI D = true
  | _, .hole => rfl
  | _, .left h _ => by simp [hI, oneHole_hI h]
  | _, .right _ h => by simp [hI, oneHole_hI h]

theorem p_sub {D t : Term} (hO : Occ D t) (hp : P t) : P D :=
  fun F C h1 => hp F C (h1.trans hO)

/-- **A one-hole context satisfying `P` is right-spine.** -/
theorem right_spine : ∀ {D : Term}, OneHole D → P D → RightSpine D
  | _, .hole, _ => .hole
  | _, .left (F := F) (C := C) hF hC, hp => (hp F C .refl (oneHole_hI hF) hC).elim
  | _, .right (F := F) (C := C) hF hC, hp => .cons hF (right_spine hC (p_sub (.right F .refl) hp))

/-- **Written layers are right-spine**: in a head run from a start satisfying `P`, every one-hole context that
occurs is right-spine. -/
theorem layer_right_spine {n : Nat} {t v D : Term} (ht : P t) (h : Hd n t v) (hO : Occ D v) (hD : OneHole D) :
    RightSpine D :=
  right_spine hD (p_sub hO (p_hd h ht))

end LayerShape
