import Ski.SpecBound
open Term

/-!
# FifthArg: the last argument is never used (Goal F, target (L), for an input with a rightmost leaf other than `S`)

Start `f ⋆ su ⋆ A ⋆ B` (`A = x 3`, `B = x 4`), pure `S` head steps (`StallLaw.trun`).

A *chain* is one of `S`, `S S`, `S (S S)`, `S (S (S S))`, ….

PROVED.  Let `f` be a term that is not a chain and in which `B` does not occur, and `su` a term in which `B`
does not occur and whose rightmost leaf is not `S` (an atom, for example).  Then in every term reached from
`f ⋆ su ⋆ A ⋆ B` the argument list is `F ++ [N, B]`, with `B` in neither `F` nor `N` (`Inv`, `run_inv`).
So the original `B` is never a third argument of a step: it is never copied and never moved, and
* `first_ne_B`: the first argument of a reached term is never `B`;
* `no_route`: no reached term has `A` at the head and first argument `B`;
* `law_L`: the same for every `f` in which some variable `x j` occurs (such an `f` is not a chain) and
  the input `x 2`.

The invariant behind it.  Write the list as `F ++ [N, B]` and suppose the head is `S`.  A step needs three items,
so `B` is used exactly when `F` has one item.  `F` has one item after a step only if the step's first item was
`S`.  With two items `p, q` in `F`, `p` is never a chain; with three or more, the last item of `F` has a
rightmost leaf other than `S` (a step that shortens `F` to two items puts that last item first, and a chain
has rightmost leaf `S`).

WHAT THE HYPOTHESES EXCLUDE, and that they are needed:
* chains: `RoutingQ.ce_SS` (`f = S S`: `S S su A B` reaches `A B (su A B)`);
* an input with rightmost leaf `S`: `ce_leaf` (`f = S S S`, not a chain, `su = S`: `S S S S A B` reaches
  `A B (S S A B)` in 3 steps).  A closed pure-S input always has rightmost leaf `S`, so this module says
  NOTHING about `UnitProtocol.Spec`, whose input is the closed term `S (tw P n)`.
Not proved here: that the chains other than `S S` do not route (`S` and `S (S S)` stop with `su` at the head).

Control: with the rule of `K` the law fails (`RoutingLaw.routing_fails_K`: the prefix `K (K (S S S)) σ` is
not a chain, holds `σ`, and routes in 4 steps).
-/

namespace FifthArg
open StallLaw (Tm trun tstep thdS ton thd targs)
open OrbitImage.VarLaw (occ)
open TwinLaw (rl)
open SpecBound (A B free_targs)

local infixl:100 " ⋆ " => Tm.app

/-- `S`, `S S`, `S (S S)`, …. -/
def chain : Tm → Bool
  | .S => true
  | .app .S c => chain c
  | _ => false

theorem chain_rl : ∀ {t : Tm}, chain t = true → rl t = .S
  | .S, _ => rfl
  | .app .S c, h => chain_rl (t := c) h
  | .app (.app _ _) _, h | .app .K _, h | .app .I _, h | .app (.x _) _, h => by cases h
  | .K, h | .I, h | .x _, h => by cases h

theorem chain_closed (j : Nat) : ∀ {t : Tm}, chain t = true → occ j t = false
  | .S, _ => rfl
  | .app .S c, h => by
    show (occ j .S || occ j c) = false
    rw [chain_closed j (t := c) h]; rfl
  | .app (.app _ _) _, h | .app .K _, h | .app .I _, h | .app (.x _) _, h => by cases h
  | .K, h | .I, h | .x _, h => by cases h

/-- The condition on the front part `F` of the list when the head is `S`. -/
def Front (F : List Tm) : Prop :=
  (∃ p q, F = [p, q] ∧ chain p = false) ∨ (∃ pre L, F = pre ++ [L] ∧ 2 ≤ pre.length ∧ rl L ≠ .S)

/-- The argument list is `F ++ [N, B]`, `B` occurs in neither `F` nor `N`, the rightmost leaf of `N` is not
`S`, and `F` satisfies `Front` when the head is `S`. -/
def Inv (t : Tm) : Prop :=
  ∃ F N, targs t = F ++ [N, B] ∧ (∀ y ∈ F, occ 4 y = false) ∧ occ 4 N = false ∧ rl N ≠ .S ∧
    (thd t = .S → Front F)

theorem front_of (a : Tm) (ha : thd a = .S) (hc : chain a = false) (N : Tm) (hN : rl N ≠ .S) :
    Front (targs a ++ [N]) := by
  have e := TwinLaw.eq_ton a
  rw [ha] at e
  match hl : targs a with
  | [] => rw [hl] at e; rw [e] at hc; cases hc
  | [u] =>
    rw [hl] at e
    refine Or.inl ⟨u, N, rfl, ?_⟩
    rw [e] at hc; exact hc
  | u :: v :: w => exact Or.inr ⟨u :: v :: w, N, rfl, by simp, hN⟩

theorem not_chain_of_rl {t : Tm} (h : rl t ≠ .S) : chain t = false := by
  cases hc : chain t with
  | false => rfl
  | true => exact absurd (chain_rl hc) h

/-- **One head step keeps the invariant.** -/
theorem step_inv {t t' : Tm} (hs : thdS t = true) (h : tstep t = some t') (hp : Inv t) : Inv t' := by
  obtain ⟨a, b, c, R, ht⟩ := UnitLaw.three_items hs h
  obtain ⟨hd', hst⟩ := TwinLaw.step_items hs ht h
  obtain ⟨F, N, e, hF, hN, hrl, hfr⟩ := hp
  rw [ht] at e
  rcases hfr (FirstArrival.thd_S hs) with ⟨p, q, rfl, hch⟩ | ⟨pre, L, rfl, hlen, hL⟩
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    have hp4 := hF a (List.mem_cons_self ..)
    have hq4 := hF b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    refine ⟨targs a ++ [c], b ⋆ c, ?_, ?_, ?_, hrl, ?_⟩
    · rw [hst, List.append_assoc]; rfl
    · intro y hy
      rcases List.mem_append.1 hy with h1 | h1
      · exact free_targs hp4 y h1
      · rw [List.mem_singleton.1 h1]; exact hN
    · show (occ 4 b || occ 4 c) = false
      rw [hq4, hN]; rfl
    · intro hh
      rw [hd'] at hh
      exact front_of a hh hch c hrl
  · match pre, hlen, e, hF with
    | [p, q], _, e, hF =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      have hp4 := hF a (List.mem_cons_self ..)
      have hq4 := hF b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hc4 := hF c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      refine ⟨targs a ++ [c, b ⋆ c], N, ?_, ?_, hN, hrl, ?_⟩
      · rw [hst, List.append_assoc]; rfl
      · intro y hy
        rcases List.mem_append.1 hy with h1 | h1
        · exact free_targs hp4 y h1
        · rcases List.mem_cons.1 h1 with h2 | h2
          · rw [h2]; exact hc4
          · rw [List.mem_singleton.1 h2]
            show (occ 4 b || occ 4 c) = false
            rw [hq4, hc4]; rfl
      · intro _
        match hl : targs a with
        | [] => exact Or.inl ⟨c, b ⋆ c, rfl, not_chain_of_rl hL⟩
        | u :: w =>
          refine Or.inr ⟨u :: w ++ [c], b ⋆ c, by simp, by simp, hL⟩
    | p :: q :: r :: s, _, e, hF =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      have hp4 := hF a (List.mem_cons_self ..)
      have hq4 := hF b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hc4 := hF c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      refine ⟨targs a ++ c :: (b ⋆ c) :: s ++ [L], N, ?_, ?_, hN, hrl, ?_⟩
      · rw [hst]; simp
      · intro y hy
        simp only [List.append_assoc, List.cons_append, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hy
        rcases hy with h1 | h1 | h1 | h1 | h1
        · exact free_targs hp4 y h1
        · rw [h1]; exact hc4
        · rw [h1]; show (occ 4 b || occ 4 c) = false; rw [hq4, hc4]; rfl
        · exact hF y (by simp [h1])
        · exact hF y (by simp [h1])
      · intro _
        exact Or.inr ⟨targs a ++ c :: (b ⋆ c) :: s, L, by simp, by simp; omega, hL⟩

theorem run_inv : ∀ {n : Nat} {t u : Tm}, trun n t = some u → Inv t → Inv u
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

/-- The start satisfies the invariant. -/
theorem start_inv (f su : Tm) (hf : occ 4 f = false) (hsu : occ 4 su = false) (hc : chain f = false)
    (hl : rl su ≠ .S) : Inv (f ⋆ su ⋆ A ⋆ B) := by
  refine ⟨targs f ++ [su], A, ?_, ?_, ?_, ?_, ?_⟩
  · show targs f ++ [su] ++ [A] ++ [B] = targs f ++ [su] ++ [A, B]
    simp
  · intro y hy
    rcases List.mem_append.1 hy with h1 | h1
    · exact free_targs hf y h1
    · rw [List.mem_singleton.1 h1]; exact hsu
  · rfl
  · intro e; cases e
  · intro hh
    exact front_of f hh hc su hl

/-- **The last argument is never used**: every term reached from `f ⋆ su ⋆ A ⋆ B` has the argument list
`F ++ [N, B]` with `B` in neither `F` nor `N`. -/
theorem last_kept {f su : Tm} (hf : occ 4 f = false) (hsu : occ 4 su = false) (hc : chain f = false)
    (hl : rl su ≠ .S) {n : Nat} {u : Tm} (h : trun n (f ⋆ su ⋆ A ⋆ B) = some u) :
    ∃ F N, targs u = F ++ [N, B] ∧ (∀ y ∈ F, occ 4 y = false) ∧ occ 4 N = false := by
  obtain ⟨F, N, e, hF, hN, _, _⟩ := run_inv h (start_inv f su hf hsu hc hl)
  exact ⟨F, N, e, hF, hN⟩

/-- The first argument of a reached term is never `B`. -/
theorem first_ne_B {f su : Tm} (hf : occ 4 f = false) (hsu : occ 4 su = false) (hc : chain f = false)
    (hl : rl su ≠ .S) {n : Nat} {u : Tm} (h : trun n (f ⋆ su ⋆ A ⋆ B) = some u) (rest : List Tm) :
    targs u ≠ B :: rest := by
  intro e
  obtain ⟨F, N, e', hF, hN⟩ := last_kept hf hsu hc hl h
  rw [e] at e'
  match F, e', hF with
  | [], e', _ =>
    simp only [List.nil_append, List.cons.injEq] at e'
    rw [← e'.1] at hN; cases hN
  | p :: s, e', hF =>
    simp only [List.cons_append, List.cons.injEq] at e'
    have := hF p (List.mem_cons_self ..)
    rw [← e'.1] at this; cases this

/-- **No route**: no reached term has `A` at the head and first argument `B`. -/
theorem no_route {f su : Tm} (hf : occ 4 f = false) (hsu : occ 4 su = false) (hc : chain f = false)
    (hl : rl su ≠ .S) {n : Nat} {u : Tm} (h : trun n (f ⋆ su ⋆ A ⋆ B) = some u) :
    ¬ (thd u = A ∧ ∃ rest, targs u = B :: rest) :=
  fun ⟨_, rest, e⟩ => first_ne_B hf hsu hc hl h rest e

/-- **Target (L) for atoms.**  If some variable `x j` occurs in `f` and `B` does not, then no head run of
`f ⋆ x 2 ⋆ A ⋆ B` reaches a term with `A` at the head and first argument `B`. -/
theorem law_L {f : Tm} (j : Nat) (hj : occ j f = true) (hf : occ 4 f = false) {n : Nat} {u : Tm}
    (h : trun n (f ⋆ .x 2 ⋆ A ⋆ B) = some u) : ¬ (thd u = A ∧ ∃ rest, targs u = B :: rest) := by
  have hc : chain f = false := by
    cases hc : chain f with
    | false => rfl
    | true => rw [chain_closed j hc] at hj; cases hj
  exact no_route hf rfl hc (by intro e; cases e) h

/-- The leaf hypothesis is needed: `f = S S S` is not a chain, the input `S` has rightmost leaf `S`, and the
term routes. -/
theorem ce_leaf : chain (.S ⋆ .S ⋆ .S) = false ∧
    trun 3 (.S ⋆ .S ⋆ .S ⋆ .S ⋆ A ⋆ B) = some (A ⋆ B ⋆ (.S ⋆ .S ⋆ A ⋆ B)) := ⟨rfl, rfl⟩

end FifthArg
