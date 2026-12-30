import Ski.ChurchFloor

/-!
# The Church floor of `{S, B, W, I}` for several numerals

`ChurchFloor.floor_terms` bounds from below what a term over `{S, B, W, I}` returns on one Church
numeral.  The marks of that proof carry their own values, so the same invariant handles any number
of numerals at once:

* `floor_many`: if `F` is over `{S, B, W, I}` and `F c₁ ⋯ c_r f x ↠ f^k x`, where `c_i` is the
  numeral `n_i + 2` (the term `churchSBI (n_i + 1)`), then `(n₁ + 1) + ⋯ + (n_r + 1) + 1 ≤ k`:
  the result is at least one more than the sum of the numerals each lowered by one.
* `floor_two`: the case of two numerals `m + 2` and `n + 2`: `m + n + 3 ≤ k`.
* `no_proj1_terms`, `no_proj2_terms`, `no_max_terms`, `no_min_terms`,
  `no_bounded_binary_test_terms`: so no term over `{S, B, W, I}` returns the first numeral, the
  second, the larger, the smaller, or a bounded value, on all pairs of numerals from `2` on.

`SI4HnfIndex.sbwi_binary_church_lower_bound` is the bound for two iterator atoms with a step
relation of their own; here the numerals are terms and the steps are the ordinary ones.
The numeral `1` is `I` and is not covered.  Nothing is said about whether the bound is attained.
-/

namespace ChurchFloor
open WeakBases SI3Decidability HelperComplete
open M

/-- Left-nested application of a term to a list of terms. -/
def appsB (t : BTerm) : List BTerm → BTerm
  | [] => t
  | a :: L => appsB (t ⋄ a) L

/-- Left-nested application of a marked term to marked numerals. -/
def appsNum (t : M) : List Nat → M
  | [] => t
  | n :: ns => appsNum (.app t (.num n)) ns

theorem er_appsNum : ∀ (ns : List Nat) (t : M),
    er (appsNum t ns) = appsB (er t) (ns.map fun n => churchSBI (n + 1))
  | [], _ => rfl
  | n :: ns, t => by
    show er (appsNum (.app t (.num n)) ns) = appsB (er t ⋄ churchSBI (n + 1)) _
    rw [er_appsNum ns]; rfl

theorem wt_appsNum : ∀ (ns : List Nat) (t : M),
    wt (appsNum t ns) = wt t + (ns.map (· + 1)).sum
  | [], _ => by simp [appsNum]
  | n :: ns, t => by
    show wt (appsNum (.app t (.num n)) ns) = _
    rw [wt_appsNum ns]
    simp only [wt, List.map_cons, List.sum_cons]; omega

theorem P_appsNum : ∀ (ns : List Nat) (t : M), P t → P (appsNum t ns)
  | [], _, h => h
  | n :: ns, t, h =>
    P_appsNum ns (.app t (.num n)) ⟨h, trivial, fun _ => by simp only [wt]; omega⟩

/-- **The floor for several numerals.**  If `F` is over `{S, B, W, I}` and `F` applied to the
numerals `n + 2`, for `n` in `ns`, and then to `f` and `x`, reduces to `f^k x`, then
`(ns.map (· + 1)).sum + 1 ≤ k`. -/
theorem floor_many (F : BTerm) (hF : InBasis basisSBWI F) (ns : List Nat) (k : Nat)
    (h : BSteps basisSBWI (appsB F (ns.map fun n => churchSBI (n + 1)) ⋄ vx ⋄ vy)
      (iterApp k vx vy)) :
    (ns.map (· + 1)).sum + 1 ≤ k := by
  obtain ⟨t', h1, h2⟩ := run h (.app (.app (appsNum (em F) ns) (.var 0)) (.var 1))
    (by simp only [er, er_appsNum, er_em])
    ⟨⟨P_appsNum ns (em F) (em_P F), trivial, fun _ => Nat.le_refl _⟩, trivial,
      fun _ => Nat.le_refl _⟩
  have h3 := wt_final k t' h1
  simp only [wt, wt_appsNum, em_wt, vs_closed hF] at h2
  omega

/-- **The floor for two numerals.**  If `F (m+2) (n+2) f x ↠ f^k x`, then `m + n + 3 ≤ k`. -/
theorem floor_two (F : BTerm) (hF : InBasis basisSBWI F) (m n k : Nat)
    (h : BSteps basisSBWI (F ⋄ churchSBI (m + 1) ⋄ churchSBI (n + 1) ⋄ vx ⋄ vy)
      (iterApp k vx vy)) :
    m + n + 3 ≤ k := by
  have := floor_many F hF [m, n] k h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  omega

/-- No term over `{S, B, W, I}` returns the first of two numerals. -/
theorem no_proj1_terms (F : BTerm) (hF : InBasis basisSBWI F) (m n : Nat) :
    ¬ BSteps basisSBWI (F ⋄ churchSBI (m + 1) ⋄ churchSBI (n + 1) ⋄ vx ⋄ vy)
      (iterApp (m + 2) vx vy) := by
  intro h
  have := floor_two F hF m n (m + 2) h
  omega

/-- No term over `{S, B, W, I}` returns the second of two numerals. -/
theorem no_proj2_terms (F : BTerm) (hF : InBasis basisSBWI F) (m n : Nat) :
    ¬ BSteps basisSBWI (F ⋄ churchSBI (m + 1) ⋄ churchSBI (n + 1) ⋄ vx ⋄ vy)
      (iterApp (n + 2) vx vy) := by
  intro h
  have := floor_two F hF m n (n + 2) h
  omega

/-- No term over `{S, B, W, I}` returns the larger of two numerals, for any pair from `2` on. -/
theorem no_max_terms (F : BTerm) (hF : InBasis basisSBWI F) (m n : Nat) :
    ¬ BSteps basisSBWI (F ⋄ churchSBI (m + 1) ⋄ churchSBI (n + 1) ⋄ vx ⋄ vy)
      (iterApp (max (m + 2) (n + 2)) vx vy) := by
  intro h
  have := floor_two F hF m n _ h
  omega

/-- No term over `{S, B, W, I}` returns the smaller of two numerals, for any pair from `2` on. -/
theorem no_min_terms (F : BTerm) (hF : InBasis basisSBWI F) (m n : Nat) :
    ¬ BSteps basisSBWI (F ⋄ churchSBI (m + 1) ⋄ churchSBI (n + 1) ⋄ vx ⋄ vy)
      (iterApp (min (m + 2) (n + 2)) vx vy) := by
  intro h
  have := floor_two F hF m n _ h
  omega

/-- No term over `{S, B, W, I}` sends every pair of numerals from `2` on to some `f^k x` with
`k ≤ b`. -/
theorem no_bounded_binary_test_terms (F : BTerm) (hF : InBasis basisSBWI F) (b : Nat) :
    ¬ ∀ m n, ∃ k, k ≤ b ∧
      BSteps basisSBWI (F ⋄ churchSBI (m + 1) ⋄ churchSBI (n + 1) ⋄ vx ⋄ vy)
        (iterApp k vx vy) := by
  intro hall
  rcases hall b 0 with ⟨k, hk, hrun⟩
  have := floor_two F hF b 0 k hrun
  omega

end ChurchFloor
