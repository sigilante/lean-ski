import Ski.ChurchFloor
import Ski.SI4HnfIndex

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
The numeral `1` is `I` and is not covered: `I` applied to the numerals 2 and 1 returns `f x`.

* `floor_many_strict`, `floor_two_sharp`: with two or more numerals the bound of `floor_many` is
  not attained; for two numerals `m + 2`, `n + 2` the floor is `(m + 2) + (n + 2)`.
* `floor_two_attained`: addition, `B S (B B)`, attains it.
* `atoms_floor_two_sharp`: the same bound for the two iterator atoms of `SI4HnfIndex`, obtained by
  replacing the atoms by the numerals.

For three or more numerals the exact floor is not determined here.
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

/-! ## Two or more numerals: the bound of `floor_many` is not attained

If the weight is constant along a marked reduction, every duplicated argument has weight 0 and
every mark fires on an argument of weight 1.  Delete the leaves of weight 0: what is left is a
binary tree on the variables and the marks (`lc` counts its leaves).  Property `G`: the first
leaf is a mark (`fm`), and its sibling subtree is a single mark or has at least two leaves.
`G` holds at the start when there are two or more numerals, is kept by every weight-preserving
step (`G_step`), and fails for `f^k x` (`G_final`).  So the weight rises at least once.
The argument and its first Lean version are due to a reviewing session. -/


def lc : M → Nat | .comb _ => 0 | .var _ => 1 | .num _ => 1 | .app p q => lc p + lc q
def fm : M → Prop
  | .comb _ => False | .var _ => False | .num _ => True
  | .app p q => if lc p = 0 then fm q else fm p
def G : M → Prop
  | .app p q => if lc p = 0 then G q else if lc q = 0 then G p else
      if lc p = 1 then fm p ∧ (2 ≤ lc q ∨ fm q) else G p
  | _ => False

theorem lc_wt : ∀ t, lc t ≤ wt t
  | .comb _ => Nat.le_refl _ | .var _ => Nat.le_refl _ | .num _ => by simp [lc, wt]
  | .app p q => by have := lc_wt p; have := lc_wt q; simp only [lc, wt]; omega
theorem wt_lc : ∀ t, lc t = 0 → wt t = 0
  | .comb _, _ => rfl | .var _, h => by simp [lc] at h | .num _, h => by simp [lc] at h
  | .app p q, h => by
    simp only [lc] at h; have := wt_lc p (by omega); have := wt_lc q (by omega); simp only [wt]; omega

theorem lc_mono {t u} (h : St t u) : P t → lc t ≤ lc u := by
  induction h with
  | l a _ ih => intro h; have := ih h.1; simp only [lc]; omega
  | r a _ ih => intro h; have := ih h.2.1; simp only [lc]; omega
  | c0 g | cs m g =>
    intro h; have h1 := h.2.2 trivial
    have : lc g ≠ 0 := fun h0 => by have := wt_lc g h0; omega
    simp only [lc]; omega
  | _ => intro _; simp only [lc]; omega

theorem lc_zero {t u} (h : St t u) (hP : P t) (hw : wt u = wt t) (h0 : lc t = 0) : lc u = 0 := by
  have := wt_lc t h0; have := lc_wt u; omega

/-- a term with one weighted leaf keeps that leaf along a weight-preserving step -/
theorem one_step {t u} (h : St t u) : P t → wt u = wt t → lc t = 1 → lc u = 1 ∧ (fm t → fm u) := by
  induction h with
  | l a s ih =>
    intro h hw h1
    have hw' := wt_mono s h.1
    simp only [wt] at hw; simp only [lc] at h1
    rename_i f f'
    have ew : wt f' = wt f := by clear ih; omega
    have e := ih h.1 ew
    by_cases hf : lc f = 0
    · have z := lc_zero s h.1 ew hf
      simp only [lc, fm, z, hf, if_true]; exact ⟨by clear ih e; omega, id⟩
    · have := e (by clear ih e; omega); simp only [lc, fm, hf, if_false, this.1]
      exact ⟨by clear ih e this; omega, by simpa using this.2⟩
  | r f s ih =>
    intro h hw h1
    simp only [wt] at hw; simp only [lc] at h1
    rename_i a a'
    by_cases hf : lc f = 0
    · have := ih h.2.1 (by clear ih; omega) (by clear ih; omega)
      simp only [lc, fm, hf, if_true]; exact ⟨by clear ih; omega, this.2⟩
    · have z := lc_zero s h.2.1 (by clear ih; omega) (by clear ih; omega)
      simp only [lc, fm, hf, if_false]; exact ⟨by clear ih; omega, id⟩
  | c0 g | cs m g =>
    intro h _ h1; have h2 := h.2.2 trivial
    simp only [lc] at h1; have := wt_lc g (by omega); exact absurd h2 (by omega)
  | S x y z =>
    intro _ hw h1; simp only [wt] at hw; have := lc_wt z
    simp only [lc] at h1
    have hz : lc z = 0 := by omega
    refine ⟨by simp only [lc]; omega, ?_⟩
    by_cases hx : lc x = 0 <;> simp [fm, lc, hz, hx]
    all_goals (by_cases hy : lc y = 0 <;> simp [hy])
    all_goals omega
  | B x y z =>
    intro _ hw h1
    refine ⟨by simp only [lc] at h1 ⊢; omega, ?_⟩
    by_cases hx : lc x = 0 <;> by_cases hy : lc y = 0 <;> simp [fm, lc, hx, hy]
  | W x y =>
    intro _ hw h1; simp only [wt] at hw; have := lc_wt y
    simp only [lc] at h1
    have hz : lc y = 0 := by omega
    refine ⟨by simp only [lc]; omega, ?_⟩
    by_cases hx : lc x = 0 <;> simp [fm, lc, hz, hx]
  | I x => intro _ _ h1; exact ⟨by simpa [lc] using h1, by simp [fm, lc]⟩

theorem G_two : ∀ {t}, G t → 2 ≤ lc t
  | .app p q, h => by
    simp only [G] at h; simp only [lc]
    split at h
    · have := G_two h; omega
    · split at h
      · have := G_two h; omega
      · omega

theorem G_step {t u} (h : St t u) : P t → wt u = wt t → G t → G u := by
  induction h with
  | l a s ih =>
    rename_i f f'
    intro h hw hG
    have hw' := wt_mono s h.1
    simp only [wt] at hw
    have ew : wt f' = wt f := by clear ih; omega
    have hm := lc_mono s h.1
    simp only [G] at hG ⊢
    by_cases hf : lc f = 0
    · have z := lc_zero s h.1 ew hf; simpa [hf, z] using hG
    · have hf' : lc f' ≠ 0 := by clear ih hG; omega
      by_cases ha : lc a = 0
      · simp only [hf, hf', ha, if_true, if_false] at hG ⊢; exact ih h.1 ew hG
      · by_cases h1 : lc f = 1
        · have o := one_step s h.1 ew h1
          simp only [hf, hf', ha, h1, o.1, if_true, if_false] at hG ⊢
          simp only [Nat.one_ne_zero, if_false] at hG ⊢
          exact ⟨o.2 hG.1, hG.2⟩
        · have : lc f' ≠ 1 := by clear ih hG; omega
          simp only [hf, hf', ha, h1, this, if_false] at hG ⊢; exact ih h.1 ew hG
  | r f s ih =>
    rename_i a a'
    intro h hw hG
    simp only [wt] at hw
    have ew : wt a' = wt a := by clear ih; omega
    have hm := lc_mono s h.2.1
    simp only [G] at hG ⊢
    by_cases hf : lc f = 0
    · simp only [hf, if_true] at hG ⊢; exact ih h.2.1 ew hG
    · by_cases ha : lc a = 0
      · have z := lc_zero s h.2.1 ew ha
        simpa only [hf, ha, z, if_true, if_false] using hG
      · have ha' : lc a' ≠ 0 := by clear ih hG; omega
        by_cases h1 : lc f = 1
        · simp only [ha, ha', h1, Nat.one_ne_zero, if_true, if_false] at hG ⊢
          refine ⟨hG.1, ?_⟩
          rcases hG.2 with h2 | h2
          · exact .inl (by clear ih hG; omega)
          · by_cases hl : lc a = 1
            · exact .inr ((one_step s h.2.1 ew hl).2 h2)
            · exact .inl (by clear ih hG; omega)
        · simpa only [hf, ha, ha', h1, if_false] using hG
  | c0 g =>
    intro h hw hG; have h2 := h.2.2 trivial
    simp only [wt] at hw
    have hg : lc g ≠ 0 := fun h0 => by have := wt_lc g h0; omega
    have := lc_wt g
    have g1 : lc g = 1 := by omega
    simp [G, fm, lc, g1] at hG ⊢; exact hG
  | cs m g =>
    intro h hw hG; have h2 := h.2.2 trivial
    simp only [wt] at hw
    have hg : lc g ≠ 0 := fun h0 => by have := wt_lc g h0; omega
    have := lc_wt g
    have g1 : lc g = 1 := by omega
    simp [G, fm, lc, g1] at hG ⊢; exact hG
  | S x y z =>
    intro _ hw hG; simp only [wt] at hw; have := lc_wt z
    have hz : lc z = 0 := by omega
    by_cases hx : lc x = 0 <;> by_cases hy : lc y = 0 <;>
      simp [G, fm, lc, hz, hx, hy] at hG ⊢ <;> exact hG
  | W x y =>
    intro _ hw hG; simp only [wt] at hw; have := lc_wt y
    have hz : lc y = 0 := by omega
    by_cases hx : lc x = 0 <;> simp [G, fm, lc, hz, hx] at hG ⊢ <;> exact hG
  | B x y z =>
    intro _ _ hG
    by_cases hx : lc x = 0
    · by_cases hy : lc y = 0 <;> simp [G, fm, lc, hx, hy] at hG ⊢ <;> exact hG
    · by_cases hy : lc y = 0
      · by_cases hz : lc z = 0 <;> simp [G, fm, lc, hx, hy, hz] at hG ⊢ <;> exact hG
      · have h2 : lc x + lc y ≠ 1 := by omega
        by_cases hz : lc z = 0
        · simp [G, fm, lc, hx, hy, hz] at hG ⊢; exact hG
        · by_cases h1 : lc x = 1
          · have a1 : ¬ (lc x = 0) := by clear hG; omega
            have a2 : ¬ (0 + lc x + lc y = 0) := by clear hG; omega
            have a3 : ¬ (0 + lc x + lc y = 1) := by clear hG; omega
            have a4 : ¬ (0 + lc x = 0) := by clear hG; omega
            have a5 : 0 + lc x = 1 := by clear hG; omega
            have a6 : ¬ (lc y + lc z = 0) := by clear hG; omega
            simp only [G, fm, lc, if_neg a2, if_neg hz, if_neg a3, if_neg a4, if_neg hy, if_pos a5,
              if_pos (rfl : (0 : Nat) = 0)] at hG
            simp only [G, lc, if_neg a1, if_neg a6, if_pos h1]
            exact ⟨hG.1, .inl (Nat.add_le_add (Nat.pos_of_ne_zero hy) (Nat.pos_of_ne_zero hz))⟩
          · simp [G, fm, lc, hx, hy, hz, h1, h2] at hG ⊢; exact hG
  | I x => intro _ _ hG; simpa [G, lc] using hG

theorem run2 {a b} (h : BSteps basisSBWI a b) : ∀ t, er t = a → P t → G t →
    ∃ t', er t' = b ∧ (wt t < wt t' ∨ G t') := by
  induction h with
  | refl _ => exact fun t h _ g => ⟨t, h, .inr g⟩
  | step s hs ih =>
    intro t ht hP hG; subst ht
    obtain ⟨t', st, he⟩ := lift t s
    have hm := wt_mono st hP
    by_cases e : wt t' = wt t
    · obtain ⟨v, h1, h2⟩ := ih t' he (P_step st hP) (G_step st hP e hG)
      exact ⟨v, h1, by rwa [e] at h2⟩
    · obtain ⟨v, h1, h2⟩ := run hs t' he (P_step st hP)
      exact ⟨v, h1, .inl (by omega)⟩

theorem G_final : ∀ k t, er t = iterApp k vx vy → ¬ G t
  | 0, t, h, g => by cases t <;> simp [er, iterApp, churchSBI] at h; exact g
  | k+1, t, h, g => by
    cases t with
    | app p q =>
      simp only [er, iterApp] at h; injection h with h1 h2
      cases p <;> simp [er, churchSBI] at h1
      have h3 := wt_final k q h2
      have : lc q ≠ 0 := fun h0 => by have := wt_lc q h0; omega
      simp [G, fm, lc, this] at g
    | num m => cases k <;> simp [er, iterApp, churchSBI] at h
    | _ => simp [er, iterApp] at h

theorem lc_em (F : BTerm) (hF : InBasis basisSBWI F) : lc (em F) = 0 := by
  have := lc_wt (em F); rw [em_wt, vs_closed hF] at this; omega

theorem lc_appsNum : ∀ (ns : List Nat) (t : M), lc (appsNum t ns) = lc t + ns.length
  | [], _ => rfl
  | n :: ns, t => by
    show lc (appsNum (.app t (.num n)) ns) = _
    rw [lc_appsNum ns]; simp only [lc, List.length_cons]; omega

theorem G_appsNum : ∀ (ns : List Nat) (t : M), G t → G (appsNum t ns)
  | [], _, h => h
  | n :: ns, t, h => G_appsNum ns _ (by
      have := G_two h
      have a : lc t ≠ 0 := by omega
      have b : lc t ≠ 1 := by omega
      simpa [G, lc, a, b] using h)

/-- Two or more numerals, all at least 2: the floor is one higher. -/
theorem floor_many_strict (F : BTerm) (hF : InBasis basisSBWI F) (m n : Nat) (ns : List Nat) (k : Nat)
    (h : BSteps basisSBWI (appsB F ((m :: n :: ns).map fun n => churchSBI (n + 1)) ⋄ vx ⋄ vy)
      (iterApp k vx vy)) :
    ((m :: n :: ns).map (· + 1)).sum + 2 ≤ k := by
  have z := lc_em F hF
  have g0 : G (appsNum (em F) (m :: n :: ns)) :=
    G_appsNum ns _ (by
      simp only [G, fm, lc, z, Nat.zero_add, if_neg Nat.one_ne_zero, if_pos, if_true, true_and,
        or_true])
  have l0 := lc_appsNum (m :: n :: ns) (em F)
  have g1 := G_appsNum [] _ g0
  have two := G_two g0
  have a : lc (appsNum (em F) (m :: n :: ns)) ≠ 0 := by omega
  have b : lc (appsNum (em F) (m :: n :: ns)) ≠ 1 := by omega
  have c1 : ¬ (lc (appsNum (em F) (m :: n :: ns)) + 1 = 0) := by omega
  have c2 : ¬ (lc (appsNum (em F) (m :: n :: ns)) + 1 = 1) := by omega
  have g2 : G (.app (.app (appsNum (em F) (m :: n :: ns)) (.var 0)) (.var 1)) := by
    simp only [G, lc, if_neg c1, if_neg c2, if_neg a, if_neg b, if_neg Nat.one_ne_zero]
    exact g0
  obtain ⟨t', h1, h2⟩ := run2 h (.app (.app (appsNum (em F) (m :: n :: ns)) (.var 0)) (.var 1))
    (by simp only [er, er_appsNum, er_em])
    ⟨⟨P_appsNum _ (em F) (em_P F), trivial, fun _ => Nat.le_refl _⟩, trivial,
      fun _ => Nat.le_refl _⟩ g2
  have h3 := wt_final k t' h1
  rcases h2 with h2 | h2
  · simp only [wt, wt_appsNum, em_wt, vs_closed hF] at h2; omega
  · exact (G_final k t' h1 h2).elim

/-- two numerals M = m+2, N = n+2:  M + N ≤ k; attained by addition. -/
theorem floor_two_sharp (F : BTerm) (hF : InBasis basisSBWI F) (m n k : Nat)
    (h : BSteps basisSBWI (F ⋄ churchSBI (m + 1) ⋄ churchSBI (n + 1) ⋄ vx ⋄ vy)
      (iterApp k vx vy)) : (m + 2) + (n + 2) ≤ k := by
  have := floor_many_strict F hF m n [] k h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega

theorem sub_SBI_SBWI : Sub basisSBI basisSBWI := by
  intro c h; cases c <;> first | rfl | cases h

/-- Addition attains the bound of `floor_two_sharp`: `B S (B B)` sends the numerals `m + 2` and
`n + 2`, applied to `f` and `x`, to `f^{(m+2)+(n+2)} x`. -/
theorem floor_two_attained (m n : Nat) :
    InBasis basisSBWI CubeInterior.add_sbi ∧
    BSteps basisSBWI (CubeInterior.add_sbi ⋄ churchSBI (m + 1) ⋄ churchSBI (n + 1) ⋄ vx ⋄ vy)
      (iterApp ((m + 2) + (n + 2)) vx vy) := by
  refine ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ?_⟩
  have h := bsteps_mono sub_SBI_SBWI (CubeInterior.add_sbi_spec (m + 1) (n + 1) vx vy)
  have e : m + 1 + (n + 1) + 2 = (m + 2) + (n + 2) := by omega
  rw [e] at h; exact h

/-! ## The atom bound follows from the bound for numerals -/

section Atoms
open SI4HnfIndex

/-- Replace the two iterator atoms of `SI4HnfIndex` by the numerals `m + 2` and `n + 2`. -/
def atomSub (m n : Nat) : BTerm → BTerm
  | .comb .J => churchSBI (m + 1)
  | .comb .T => churchSBI (n + 1)
  | .comb c => .comb c
  | .var v => .var v
  | .app a b => atomSub m n a ⋄ atomSub m n b

theorem atomSub_iterApp (m n : Nat) (g y : BTerm) :
    ∀ k, atomSub m n (iterApp k g y) = iterApp k (atomSub m n g) (atomSub m n y)
  | 0 => rfl
  | k + 1 => by simp only [iterApp, atomSub, atomSub_iterApp m n g y k]

theorem atomSub_of_inBasis (m n : Nat) : ∀ {t}, InBasis basisSBWI t → atomSub m n t = t
  | .comb .S, _ | .comb .B, _ | .comb .W, _ | .comb .I, _ => rfl
  | .comb .C, h | .comb .T, h | .comb .J, h => by cases h
  | .var _, h => h.elim
  | .app _ _, ⟨a, b⟩ => by
    simp only [atomSub, atomSub_of_inBasis m n a, atomSub_of_inBasis m n b]

theorem atomSub_step {m n : Nat} {t u : BTerm} (h : Cn2Step (m + 2) (n + 2) t u) :
    BSteps basisSBWI (atomSub m n t) (atomSub m n u) := by
  induction h with
  | S x y z => exact .single (.S _ _ _ rfl)
  | B x y z => exact .single (.B _ _ _ rfl)
  | W x y => exact .single (.W _ _ rfl)
  | I x => exact .single (.I _ rfl)
  | Cm g y => rw [atomSub_iterApp]; exact bsteps_mono sub_SBI_SBWI (churchSBI_spec (m + 1) _ _)
  | Cn g y => rw [atomSub_iterApp]; exact bsteps_mono sub_SBI_SBWI (churchSBI_spec (n + 1) _ _)
  | appL a _ ih => exact .appL _ ih
  | appR f _ ih => exact .appR _ ih

theorem atomSub_steps {m n : Nat} {t u : BTerm} (h : Cn2Steps (m + 2) (n + 2) t u) :
    BSteps basisSBWI (atomSub m n t) (atomSub m n u) := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact (atomSub_step s).trans ih

/-- The strict bound for two iterator atoms, from the bound for the numerals: a reduction with
the atoms becomes one with the numerals. -/
theorem atoms_floor_two_sharp (F : BTerm) (hF : InBasis basisSBWI F) (m n k : Nat)
    (h : Cn2Steps (m + 2) (n + 2) (F ⋄ cmAtom ⋄ cn2Atom ⋄ vx ⋄ vy) (iterApp k vx vy)) :
    (m + 2) + (n + 2) ≤ k := by
  have h' := atomSub_steps h
  rw [atomSub_iterApp] at h'
  simp only [atomSub, atomSub_of_inBasis m n hF] at h'
  exact floor_two_sharp F hF m n k h'

end Atoms

end ChurchFloor
