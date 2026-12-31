import Ski.ChurchFloor

/-!
# The floor for any answer

`ChurchFloor.floor_terms` bounds `k` when `F n̄ f x ↠ f^k x`, for `F` built from `S`, `B`, `W`, `I`.
Here the answer may be any term, and so may `F`:
if `F n̄ v₁ … v_j ↠ u` by steps of `S`, `B`, `W`, `I`, for any term `F` and variables `v₁, …, v_j` (possibly none),
then `u` has at least `n - 1` leaves (`floor_any`; in Lean indices, `churchSBI n` is the numeral
`n + 1` and the bound is `n ≤ leaves u`).  So no such `F` sends all numerals into a set of terms
of bounded size (`no_bounded_answers`), in particular into any finite set of terms.

The statements are for reduction; for a normal answer `u` conversion follows by confluence
(`BConfluence`), which is not stated here.  The bound is not claimed sharp (a reviewer has `n`
leaves in place of `n - 1`, not yet without `Classical.choice`).  The appended arguments must be
variables: `I n̄ I v ↠ v` for every `n`.  The lemma was found, with a proof, by a reviewing session
(Wizard) of SI3's subsection "What the results say together", 2026-12-31.
-/

namespace ChurchFloorAny
open WeakBases CubeInterior SI3Decidability ChurchFloor

/-- Number of leaves (combinators and variables). -/
def leaves : BTerm → Nat
  | .comb _ => 1
  | .var _ => 1
  | .app f a => leaves f + leaves a

theorem leaves_church : ∀ m, m + 1 ≤ leaves (churchSBI m)
  | 0 => Nat.le_refl _
  | m + 1 => by have := leaves_church m; simp only [churchSBI, leaves]; omega

/-- The weight of a marked term is at most the number of leaves of the term it stands for. -/
theorem wt_le_leaves : ∀ t : M, wt t ≤ leaves (er t)
  | .comb _ => Nat.zero_le _
  | .var _ => Nat.le_refl _
  | .num m => by have := leaves_church (m + 1); simp only [wt, er]; omega
  | .app p q => by
    have := wt_le_leaves p; have := wt_le_leaves q; simp only [wt, er, leaves]; omega

/-- `t` applied to the variables numbered in `l`. -/
def appsV : BTerm → List Nat → BTerm
  | t, [] => t
  | t, v :: l => appsV (t ⋄ .var v) l

/-- The same for marked terms. -/
def appsM : M → List Nat → M
  | t, [] => t
  | t, v :: l => appsM (.app t (.var v)) l

theorem er_appsM : ∀ (l : List Nat) (t : M), er (appsM t l) = appsV (er t) l
  | [], _ => rfl
  | _ :: l, _ => er_appsM l _

theorem P_appsM : ∀ (l : List Nat) (t : M), P t → P (appsM t l)
  | [], _, h => h
  | _ :: l, _, h => P_appsM l _ ⟨h, trivial, fun _ => Nat.le_refl _⟩

theorem wt_appsM : ∀ (l : List Nat) (t : M), wt t ≤ wt (appsM t l)
  | [], _ => Nat.le_refl _
  | _ :: l, t => Nat.le_trans (by simp only [wt]; omega) (wt_appsM l _)

/-- **The floor for any answer.**  Let `F` be any term (it may contain variables, and `C`, `T`, `J`,
which have no step here).  If `F`, applied to the numeral
`n + 1` and then to any list of variables, reduces to `u` by steps of `S`, `B`, `W`, `I`, then `u`
has at least `n` leaves. -/
theorem floor_any (F : BTerm) (n : Nat) (l : List Nat) (u : BTerm)
    (h : BSteps basisSBWI (appsV (F ⋄ churchSBI n) l) u) : n ≤ leaves u := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ m =>
    obtain ⟨t', h1, h2⟩ := run h (appsM (.app (em F) (.num m)) l)
      (by rw [er_appsM]; simp only [er, er_em])
      (P_appsM l _ ⟨em_P F, trivial, fun h => (em_nm F h).elim⟩)
    have h3 := wt_le_leaves t'
    have h4 := wt_appsM l (.app (em F) (.num m))
    simp only [wt] at h4
    rw [h1] at h3; omega

/-- By steps of `S`, `B`, `W`, `I`, no term sends all numerals, each followed by the same variables, to terms
of bounded size. -/
theorem no_bounded_answers (F : BTerm) (l : List Nat) (b : Nat) :
    ¬ ∀ n, ∃ u, leaves u ≤ b ∧ BSteps basisSBWI (appsV (F ⋄ churchSBI n) l) u := by
  intro hall
  obtain ⟨u, hu, hrun⟩ := hall (b + 1)
  have := floor_any F (b + 1) l u hrun
  omega

/-- By steps of `S`, `B`, `W`, `I`, no term sends all numerals, each followed by the same
variables, into one finite list of answers (the list is fixed before the numeral). -/
theorem no_finite_answers (F : BTerm) (l : List Nat)
    (A : List BTerm) :
    ¬ ∀ n, ∃ u ∈ A, BSteps basisSBWI (appsV (F ⋄ churchSBI n) l) u := by
  intro hall
  have hb : ∀ A : List BTerm, ∃ b, ∀ u ∈ A, leaves u ≤ b := by
    intro A
    induction A with
    | nil => exact ⟨0, fun _ h => absurd h (List.not_mem_nil)⟩
    | cons a A ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨b + leaves a, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · omega
      · have := hb u hu; omega
  obtain ⟨b, hb⟩ := hb A
  exact no_bounded_answers F l b (fun n => by
    obtain ⟨u, huA, hrun⟩ := hall n
    exact ⟨u, hb u huA, hrun⟩)

end ChurchFloorAny
