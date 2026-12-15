import Ski.UnitLaw
open Term

/-!
# SpecBound: where the head `A` on the argument `B` can come from (Goal E; a PARTIAL bound on `UnitProtocol.Spec`)

Generic form of the routing spec: a start `f ⋆ su ⋆ A ⋆ B` with `A = x 3`, `B = x 4` occurring nowhere else.
The spec asks for a head run to a term with `A` at the head and first argument `B`.

PROVED (pure `S` head steps).  Three shapes of the argument list:
* `P0`: it ends in `L, A, B` with `A`, `B` nowhere else (neither `A` nor `B` has been used);
* `P1`: it ends in `M, B` with `B` nowhere else (`A` has been used, `B` not);
* `P2`: its last item is an application (`B` has been used as a third argument, or `A B` was formed at the end).
`step_inv`: one head step keeps `P0 ∨ P1 ∨ P2`; `run_inv`: so does every run from a `P0` term.
**`needs_copy`**: if a run from a `P0` term reaches a term with `A` at the head and first argument `B`, then
that term's last item is an application: `A B …` is never reached while the original `B` is still the last item.
So in `Spec` the fifth argument must be COPIED (used as a third argument) before it can stand behind the fourth.
(By hand: `Spec` at `r = []`, with `A`, `B` closed; the transfer from `Hd` on `Term` to `trun` on `Tm` is not in Lean.)
* `Q`, `q_step`, `q_run`, `start_Q`: the rightmost leaf of the item before `A, B` never changes (it is `x 2`, the
  input atom, from the start `f ⋆ x 2 ⋆ A ⋆ B`).  **`no_SSLAB`**: after at least one step the argument list is
  never `S, L, A, B`: by `UnitLaw.twin_pair` such an `L` would be `β S`, with rightmost leaf `S`.  So the route
  `S S L A B → S A (L A) B → A B (L A B)` with the ORIGINAL `A` and `B` is closed, for every `f`.
  This needs the input to be an ATOM: a closed pure-S input (as in `Spec`, `su = S (tw P n)`) has rightmost leaf
  `S`, and the argument fails; with `su = S`, `S S S S A B` steps to `S S (S S) A B` and reaches `A B (S S A B)`.
  So `no_SSLAB` does not bound `Spec`.

NOT PROVED.  That `A B …` is not reached after `B` has been copied.  That case is the whole difficulty: the
hand sketch in `notes/P3-E-endless-search.md` (twin pair on `S S q A B`) handles one route there and leaves
the others open.  This module is not a proof that `Spec` has no pure-S solution.
-/

namespace SpecBound
open StallLaw (Tm trun tstep thdS ton thd targs)
open OrbitImage.VarLaw (occ)

local infixl:100 " ⋆ " => Tm.app

def A : Tm := .x 3
def B : Tm := .x 4

theorem occ_targs (j : Nat) : ∀ (t : Tm) (x : Tm), x ∈ targs t → occ j x = true → occ j t = true
  | .app f a, x, hx, h => by
    have hx' : x ∈ targs f ++ [a] := hx
    rcases List.mem_append.1 hx' with h1 | h1
    · show (occ j f || occ j a) = true
      rw [occ_targs j f x h1 h]; rfl
    · have e : x = a := List.mem_singleton.1 h1
      show (occ j f || occ j a) = true
      rw [← e, h, Bool.or_true]
  | .S, _, hx, _ | .K, _, hx, _ | .I, _, hx, _ | .x _, _, hx, _ => by cases hx

theorem free_targs {j : Nat} {t : Tm} (h : occ j t = false) : ∀ x ∈ targs t, occ j x = false := by
  intro x hx
  cases hc : occ j x with
  | false => rfl
  | true => rw [occ_targs j t x hx hc] at h; cases h

def P0 (t : Tm) : Prop :=
  ∃ pre L, targs t = pre ++ [L, A, B] ∧ (∀ p ∈ pre, occ 3 p = false ∧ occ 4 p = false) ∧
    occ 3 L = false ∧ occ 4 L = false ∧ thd t ≠ A

def P1 (t : Tm) : Prop :=
  ∃ pre M, targs t = pre ++ [M, B] ∧ (∀ p ∈ pre, occ 4 p = false) ∧ occ 4 M = false

def P2 (t : Tm) : Prop := ∃ pre f a, targs t = pre ++ [f ⋆ a]

theorem thd_ne_A {a : Tm} (h : occ 3 a = false) : thd a ≠ A := by
  intro e
  rw [OrbitImage.OrbitNestS.occ_of_thd (j := 3) e] at h; cases h

/-- **One head step keeps the three shapes.** -/
theorem step_inv {t t' : Tm} (hs : thdS t = true) (h : tstep t = some t') (hp : P0 t ∨ P1 t ∨ P2 t) :
    P0 t' ∨ P1 t' ∨ P2 t' := by
  obtain ⟨a, b, c, R, ht⟩ := UnitLaw.three_items hs h
  obtain ⟨hd', hst⟩ := TwinLaw.step_items hs ht h
  rcases hp with ⟨pre, L, e, hpre, hL3, hL4, _⟩ | ⟨pre, M, e, hpre, hM⟩ | ⟨pre, f, x, e⟩
  · rw [ht] at e
    match pre, e, hpre with
    | [], e, _ =>
      simp only [List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      refine Or.inr (Or.inr ⟨targs a ++ [B], A, B, ?_⟩)
      rw [hst, List.append_assoc]; rfl
    | [p], e, hpre =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      have hp := hpre a (List.mem_cons_self ..)
      refine Or.inr (Or.inl ⟨targs a ++ [A], b ⋆ A, ?_, ?_, ?_⟩)
      · rw [hst, List.append_assoc]; rfl
      · intro y hy
        rcases List.mem_append.1 hy with h1 | h1
        · exact free_targs hp.2 y h1
        · rw [List.mem_singleton.1 h1]; rfl
      · show (occ 4 b || occ 4 A) = false
        rw [hL4]; rfl
    | [p, q], e, hpre =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      have hp := hpre a (List.mem_cons_self ..)
      have hq := hpre b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      refine Or.inl ⟨targs a ++ [c], b ⋆ c, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hst, List.append_assoc]; rfl
      · intro y hy
        rcases List.mem_append.1 hy with h1 | h1
        · exact ⟨free_targs hp.1 y h1, free_targs hp.2 y h1⟩
        · rw [List.mem_singleton.1 h1]; exact ⟨hL3, hL4⟩
      · show (occ 3 b || occ 3 c) = false
        rw [hq.1, hL3]; rfl
      · show (occ 4 b || occ 4 c) = false
        rw [hq.2, hL4]; rfl
      · rw [hd']; exact thd_ne_A hp.1
    | p :: q :: r :: s, e, hpre =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      have hp := hpre a (List.mem_cons_self ..)
      have hq := hpre b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hr := hpre c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      refine Or.inl ⟨targs a ++ c :: (b ⋆ c) :: s, L, ?_, ?_, hL3, hL4, ?_⟩
      · rw [hst, List.append_assoc]; rfl
      · intro y hy
        rcases List.mem_append.1 hy with h1 | h1
        · exact ⟨free_targs hp.1 y h1, free_targs hp.2 y h1⟩
        · rcases List.mem_cons.1 h1 with h2 | h2
          · rw [h2]; exact hr
          · rcases List.mem_cons.1 h2 with h3 | h3
            · rw [h3]
              exact ⟨by show (occ 3 b || occ 3 c) = false; rw [hq.1, hr.1]; rfl,
                by show (occ 4 b || occ 4 c) = false; rw [hq.2, hr.2]; rfl⟩
            · exact hpre y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3)))
      · rw [hd']; exact thd_ne_A hp.1
  · rw [ht] at e
    match pre, e, hpre with
    | [], e, _ =>
      simp only [List.nil_append, List.cons.injEq] at e
      exact absurd e.2.2 (by simp)
    | [p], e, _ =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      refine Or.inr (Or.inr ⟨targs a ++ [B], b, B, ?_⟩)
      rw [hst, List.append_assoc]; rfl
    | [p, q], e, hpre =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      have hp := hpre a (List.mem_cons_self ..)
      have hq := hpre b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      refine Or.inr (Or.inl ⟨targs a ++ [c], b ⋆ c, ?_, ?_, ?_⟩)
      · rw [hst, List.append_assoc]; rfl
      · intro y hy
        rcases List.mem_append.1 hy with h1 | h1
        · exact free_targs hp y h1
        · rw [List.mem_singleton.1 h1]; exact hM
      · show (occ 4 b || occ 4 c) = false
        rw [hq, hM]; rfl
    | p :: q :: r :: s, e, hpre =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      have hp := hpre a (List.mem_cons_self ..)
      have hq := hpre b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hr := hpre c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      refine Or.inr (Or.inl ⟨targs a ++ c :: (b ⋆ c) :: s, M, ?_, ?_, hM⟩)
      · rw [hst, List.append_assoc]; rfl
      · intro y hy
        rcases List.mem_append.1 hy with h1 | h1
        · exact free_targs hp y h1
        · rcases List.mem_cons.1 h1 with h2 | h2
          · rw [h2]; exact hr
          · rcases List.mem_cons.1 h2 with h3 | h3
            · rw [h3]; show (occ 4 b || occ 4 c) = false; rw [hq, hr]; rfl
            · exact hpre y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3)))
  · rw [ht] at e
    match pre, e with
    | [], e =>
      simp only [List.nil_append, List.cons.injEq] at e
      exact absurd e.2 (by simp)
    | [p], e =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      exact absurd e.2.2 (by simp)
    | [p, q], e =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      refine Or.inr (Or.inr ⟨targs a ++ [f ⋆ x], b, f ⋆ x, ?_⟩)
      rw [hst, List.append_assoc]; rfl
    | p :: q :: r :: s, e =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      refine Or.inr (Or.inr ⟨targs a ++ c :: (b ⋆ c) :: s, f, x, ?_⟩)
      rw [hst, List.append_assoc]; rfl

theorem run_inv : ∀ {n : Nat} {t u : Tm}, trun n t = some u → (P0 t ∨ P1 t ∨ P2 t) → (P0 u ∨ P1 u ∨ P2 u)
  | 0, t, u, h, hp => by simp only [trun, Option.some.injEq] at h; subst h; exact hp
  | n + 1, t, u, h, hp => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        exact run_inv h (step_inv hs h1 hp)

/-- **`A B …` needs a copy of `B`**: a run from a `P0` term that ends with `A` at the head and first argument
`B` ends in a term whose last item is an application. -/
theorem needs_copy {n : Nat} {t u : Tm} {rest : List Tm} (h0 : P0 t) (h : trun n t = some u)
    (hd : thd u = A) (ha : targs u = B :: rest) : P2 u := by
  rcases run_inv h (Or.inl h0) with ⟨_, _, _, _, _, _, hne⟩ | ⟨pre, M, e, hpre, hM⟩ | h2
  · exact absurd hd hne
  · rw [ha] at e
    match pre, e, hpre with
    | [], e, _ =>
      simp only [List.nil_append, List.cons.injEq] at e
      rw [← e.1] at hM; cases hM
    | p :: s, e, hpre =>
      simp only [List.cons_append, List.cons.injEq] at e
      have := (hpre p (List.mem_cons_self ..))
      rw [← e.1] at this; cases this
  · exact h2

/-- The start `f ⋆ su ⋆ A ⋆ B` is a `P0` term when `A`, `B` occur in neither `f` nor `su`. -/
theorem start_P0 (f su : Tm) (hf3 : occ 3 f = false) (hf4 : occ 4 f = false) (hs3 : occ 3 su = false)
    (hs4 : occ 4 su = false) : P0 (f ⋆ su ⋆ A ⋆ B) := by
  refine ⟨targs f, su, ?_, fun p hp => ⟨free_targs hf3 p hp, free_targs hf4 p hp⟩, hs3, hs4, ?_⟩
  · show targs f ++ [su] ++ [A] ++ [B] = targs f ++ [su, A, B]
    simp
  · show thd f ≠ A
    exact thd_ne_A hf3


/-! ## The original `A` never comes to the front (rightmost leaf + twin pair) -/

/-- Whenever the argument list ends in `L, A, B`, the rightmost leaf of `L` is `ℓ`. -/
def Q (ℓ : Tm) (t : Tm) : Prop := ∀ pre L, targs t = pre ++ [L, A, B] → TwinLaw.rl L = ℓ

/-- One head step keeps `Q`: the item before `A, B` is the old one or a wrap `b c` of it. -/
theorem q_step {ℓ t t' : Tm} (hs : thdS t = true) (h : tstep t = some t') (hq : Q ℓ t) : Q ℓ t' := by
  obtain ⟨a, b, c, R, ht⟩ := UnitLaw.three_items hs h
  obtain ⟨_, hst⟩ := TwinLaw.step_items hs ht h
  intro pre L e
  rw [hst] at e
  have er := congrArg List.reverse e
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc,
    List.cons_append] at er
  match hr : R.reverse, er with
  | [], er =>
    simp only [List.nil_append, List.cons.injEq] at er
    exact absurd er.1 (by intro e'; cases e')
  | [y1], er =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at er
    exact absurd er.2.1 (by intro e'; cases e')
  | [y1, y2], er =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at er
    obtain ⟨e1, e2, e3, _⟩ := er
    have hR : R = [A, B] := by
      have := congrArg List.reverse hr
      rw [List.reverse_reverse] at this
      rw [this, e1, e2]; rfl
    have h0 := hq [a, b] c (by rw [ht, hR]; rfl)
    rw [← e3]; exact h0
  | y1 :: y2 :: y3 :: ys, er =>
    simp only [List.cons_append, List.cons.injEq] at er
    obtain ⟨e1, e2, e3, _⟩ := er
    have hR : R = ys.reverse ++ [L, A, B] := by
      have := congrArg List.reverse hr
      rw [List.reverse_reverse] at this
      rw [this, e1, e2, e3]
      simp [List.reverse_cons]
    exact hq (a :: b :: c :: ys.reverse) L (by rw [ht, hR]; rfl)

theorem q_run {ℓ : Tm} : ∀ {n : Nat} {t u : Tm}, trun n t = some u → Q ℓ t → Q ℓ u
  | 0, t, u, h, hq => by simp only [trun, Option.some.injEq] at h; subst h; exact hq
  | n + 1, t, u, h, hq => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        exact q_run h (q_step hs h1 hq)

/-- The start `f ⋆ x 2 ⋆ A ⋆ B` satisfies `Q` for the leaf `x 2`. -/
theorem start_Q (f : Tm) : Q (.x 2) (f ⋆ .x 2 ⋆ A ⋆ B) := by
  intro pre L e
  have e' : targs f ++ [Tm.x 2] ++ [A] ++ [B] = pre ++ [L, A, B] := e
  have er := congrArg List.reverse e'
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc,
    List.cons_append, List.cons.injEq] at er
  rw [← er.2.2.1]; rfl

/-- **The original `A` never comes to the front through `S S L A B`**: after at least one step from
`f ⋆ x 2 ⋆ A ⋆ B`, the argument list is never `S, L, A, B`.  (By `twin_pair` such an `L` would be `β S`, with
rightmost leaf `S`; by `q_run` its rightmost leaf is `x 2`.) -/
theorem no_SSLAB (f : Tm) (n : Nat) {u : Tm} (h : trun (n + 1) (f ⋆ .x 2 ⋆ A ⋆ B) = some u) (L : Tm) :
    targs u ≠ [.S, L, A, B] := by
  intro e
  have hq := q_run h (start_Q f) [.S] L e
  obtain ⟨v, _, hs, hv⟩ := TwinLaw.trun_last n h
  obtain ⟨pre, c, b, R, et⟩ := UnitLaw.twin_pair hs hv
  rw [e] at et
  match pre, et with
  | [], et =>
    simp only [List.nil_append, List.cons.injEq] at et
    rw [et.2.1, ← et.1] at hq
    cases hq
  | [p], et =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at et
    exact absurd et.2.2.1 (by intro e'; cases e')
  | [p, q], et =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at et
    exact absurd et.2.2.2.1 (by intro e'; cases e')
  | p :: q :: r :: s, et =>
    have := congrArg List.length et
    simp at this
    omega
end SpecBound
