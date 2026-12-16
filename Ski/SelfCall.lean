import Ski.InputBlind
open Term

/-!
# SelfCall: the unit must produce its own call (step 1 of the program; the rebuild residue)

Setting as in `Ski/InputBlind.lean`: a unit body `b = g y` run as `b σ su A B r…` with `A = S T0 a`, `B = su a`,
`a = b σ su` (the first pair in the proof of `UnitProtocol.round_of_spec`), `g`, `y`, `σ` not chains, `su` any
APPLICATION (so every closed input `S (tw P n)`, pure-S or not).

PROVED.
* `self_call`: if a head run takes `b σ su A B r…` to `A B ν l… r…` (any `T0`, `ν`, `l`, `r`), then the run of
  `b σ` ALONE, in the same number of steps, reaches a term with `a = b σ su` among its items.  (By
  `InputBlind.input_unused` the run never touches `su`, `A`, `B`; the target's items `T0, a, B, ν, l` must then
  be items of that run followed by `su, A, B`; the case `l = []` would force `su = a`, impossible by size.)
* `item_origin` (where items come from): every item of a reduct of `t`, and every argument subterm of such an
  item, is an argument subterm of `t` (`ArgSub`) or a wrap `b ⋆ c` of two items of an earlier reduct.
* `self_item`: so if `t ⋆ s` is an item of a reduct of `t`, some earlier reduct of `t` has BOTH `t` and `s`
  among its items; `self_as_item`: and if `t` itself is an item of a reduct, it is a wrap of two earlier items.
* `unit_quine`: the two together.  A unit that meets the first pair of `round_of_spec` with a compound input
  must, running on `b σ` alone, reach a term having `b σ` ITSELF and the input `su` as items: it reproduces
  its own source as data and builds `su` from argument subterms of `b σ` by wraps (`item_origin`).  By
  `self_as_item`, `g y` and `σ` are then items of a strictly earlier reduct as well.

WHAT THIS DOES NOT SAY.  No impossibility: pure `S` has terms that return to themselves at the head (every
certified cycle), and whether one can place a copy of itself as an ARGUMENT of its reduct is open.  Nothing
about the second pair of `round_of_spec`, nor about bodies `S`, `S y`, `S y₁ y₂` with `y₁` a chain, or bodies
whose last argument is a chain.  The reduction runs one way: a NEGATIVE answer to the question
"is there a term `t` over `S` and inert atoms, and an `S`-only head run `trun m t = some u`, with `t` and some
`s` both among the items of `u`?" refutes the first pair for every such body; a positive answer gives no unit.
With a marked input (`K` in the base `P`) and `g`, `y` free of `K`, `InputBlind.no_first_pair` already refutes
the first pair; open: a pure-S base, or `g`, `y` holding `K`.
-/

namespace SelfCall
open StallLaw (Tm cl trun tstep thdS ton thd targs)
open ParityStack (Hd)
open SteeredLoop (on)
open FifthArg (chain lf Start)
open InputBlind (start_app input_unused)

local infixl:100 " ⋆ " => Tm.app

def tsz : Term → Nat
  | .app f a => tsz f + tsz a + 1
  | _ => 1

theorem ne_app_self (f a : Term) : a ≠ f ⬝ a := by
  intro h
  have := congrArg tsz h
  simp only [tsz] at this
  omega

/-- **The body must produce its own call.**  Let `b = g y` with `g`, `y`, `σ` not chains and `su` an application.
If some head run takes `b σ su A B r…` to `A B ν l… r…` with `A = S T0 a`, `B = su a`, `a = b σ su` (the first
pair of `UnitProtocol.round_of_spec`, for ANY `T0`, `ν`, `l`, `r`), then the run of `b σ` ALONE, in the same
number of steps, reaches a term that has `a = b σ su` among its items. -/
theorem self_call {g y σ p q T0 ν : Term} (cg : chain (cl g) = false) (cy : chain (cl y) = false)
    (cσ : chain (cl σ) = false) {c : Nat} {l r : List Term}
    (h : Hd c (on (g ⬝ y ⬝ σ ⬝ (p ⬝ q) ⬝ (S ⬝ T0 ⬝ (g ⬝ y ⬝ σ ⬝ (p ⬝ q))) ⬝ (p ⬝ q ⬝ (g ⬝ y ⬝ σ ⬝ (p ⬝ q)))) r)
      (on (S ⬝ T0 ⬝ (g ⬝ y ⬝ σ ⬝ (p ⬝ q)) ⬝ (p ⬝ q ⬝ (g ⬝ y ⬝ σ ⬝ (p ⬝ q))) ⬝ ν) (l ++ r))) :
    ∃ u₀, trun c (cl (g ⬝ y ⬝ σ)) = some u₀ ∧ cl (g ⬝ y ⬝ σ ⬝ (p ⬝ q)) ∈ targs u₀ := by
  have h1 := FifthArg.trun_cl h
  rw [FifthArg.cl_on, FifthArg.cl_on] at h1
  have hst : Start (cl g) (cl y) (cl σ) (cl (p ⬝ q)) := start_app cg cy cσ
  have h2 : trun c (ton (cl g ⋆ cl y ⋆ cl σ ⋆ cl (p ⬝ q))
      (cl (S ⬝ T0 ⬝ (g ⬝ y ⬝ σ ⬝ (p ⬝ q))) :: cl (p ⬝ q ⬝ (g ⬝ y ⬝ σ ⬝ (p ⬝ q))) :: r.map cl)) =
      some (ton (cl (S ⬝ T0 ⬝ (g ⬝ y ⬝ σ ⬝ (p ⬝ q)) ⬝ (p ⬝ q ⬝ (g ⬝ y ⬝ σ ⬝ (p ⬝ q))) ⬝ ν)) ((l ++ r).map cl)) := h1
  obtain ⟨u₀, h0, e⟩ := input_unused hst _ h2
  refine ⟨u₀, h0, ?_⟩
  have et := congrArg targs e
  rw [StallLaw.targs_ton, StallLaw.targs_ton] at et
  simp only [List.map_append] at et
  have et' : targs (cl (S ⬝ T0 ⬝ (g ⬝ y ⬝ σ ⬝ (p ⬝ q)) ⬝ (p ⬝ q ⬝ (g ⬝ y ⬝ σ ⬝ (p ⬝ q))) ⬝ ν)) =
      [cl T0, cl (g ⬝ y ⬝ σ ⬝ (p ⬝ q)), cl (p ⬝ q ⬝ (g ⬝ y ⬝ σ ⬝ (p ⬝ q))), cl ν] := rfl
  rw [et', ← List.append_assoc] at et
  have er : targs u₀ ++ cl (p ⬝ q) :: cl (S ⬝ T0 ⬝ (g ⬝ y ⬝ σ ⬝ (p ⬝ q))) :: cl (p ⬝ q ⬝ (g ⬝ y ⬝ σ ⬝ (p ⬝ q))) :: r.map cl =
      (targs u₀ ++ [cl (p ⬝ q), cl (S ⬝ T0 ⬝ (g ⬝ y ⬝ σ ⬝ (p ⬝ q))), cl (p ⬝ q ⬝ (g ⬝ y ⬝ σ ⬝ (p ⬝ q)))]) ++ r.map cl := by
    simp
  rw [er] at et
  have et2 := List.append_cancel_right et
  -- et2 : [T0, a, B, ν] ++ l.map cl = targs u₀ ++ [su, A, B]
  generalize hU : targs u₀ = U at et2
  generalize hL : l.map cl = L at et2
  have hsu : cl (p ⬝ q) ≠ cl (g ⬝ y ⬝ σ ⬝ (p ⬝ q)) := by
    intro e'
    have := congrArg (StallLaw.inst (fun _ => S)) e'
    rw [StallLaw.inst_cl, StallLaw.inst_cl] at this
    exact ne_app_self _ _ this
  match U, L, et2 with
  | [], L, et2 =>
    have := congrArg List.length et2; simp at this
  | [u1], [], et2 =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq, List.append_nil] at et2
    exact absurd et2.2.1.symm hsu
  | [u1], _ :: _, et2 =>
    have := congrArg List.length et2; simp at this
  | [u1, u2], L, et2 =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at et2
    rw [et2.2.1]; simp
  | [u1, u2, u3], L, et2 =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at et2
    rw [et2.2.1]; simp
  | u1 :: u2 :: u3 :: u4 :: U', L, et2 =>
    simp only [List.cons_append, List.cons.injEq] at et2
    rw [et2.2.1]; simp


/-- `x` is an ARGUMENT SUBTERM of `t`: the right child of some node of `t`. -/
inductive ArgSub : Tm → Tm → Prop
  | arg (f a : Tm) : ArgSub a (f ⋆ a)
  | left {x f : Tm} (a : Tm) : ArgSub x f → ArgSub x (f ⋆ a)
  | right {x a : Tm} (f : Tm) : ArgSub x a → ArgSub x (f ⋆ a)

def sz : Tm → Nat
  | .app f a => sz f + sz a + 1
  | _ => 1

theorem ArgSub.sz_lt {x t : Tm} (h : ArgSub x t) : sz x < sz t := by
  induction h with
  | arg f a => simp [sz]; omega
  | left a _ ih => simp [sz]; omega
  | right f _ ih => simp [sz]; omega

theorem ArgSub.trans {x y z : Tm} (h1 : ArgSub x y) (h2 : ArgSub y z) : ArgSub x z := by
  induction h2 generalizing x with
  | arg f a => exact .right f h1
  | left a _ ih => exact .left a (ih h1)
  | right f _ ih => exact .right f (ih h1)

theorem argSub_of_targs : ∀ (t x : Tm), x ∈ targs t → ArgSub x t
  | .app f a, x, hx => by
    have hx' : x ∈ targs f ++ [a] := hx
    rcases List.mem_append.1 hx' with h1 | h1
    · exact .left a (argSub_of_targs f x h1)
    · rw [List.mem_singleton.1 h1]; exact .arg f a
  | .S, _, hx | .K, _, hx | .I, _, hx | .x _, _, hx => by cases hx

/-- An item of `u` is either an argument subterm of `t` or a WRAP `b ⋆ c` of two items of an earlier reduct. -/
def Origin (t : Tm) (n : Nat) (x : Tm) : Prop :=
  ArgSub x t ∨ ∃ m, m < n ∧ ∃ u', trun m t = some u' ∧ ∃ b c, x = b ⋆ c ∧ b ∈ targs u' ∧ c ∈ targs u'

theorem origin_mono {t : Tm} {n n' : Nat} (h : n ≤ n') {x : Tm} (ho : Origin t n x) : Origin t n' x := by
  rcases ho with h1 | ⟨m, hm, rest⟩
  · exact Or.inl h1
  · exact Or.inr ⟨m, by omega, rest⟩

/-- `x` is an item of `u` or an argument subterm of an item of `u`. -/
def Desc (x u : Tm) : Prop := x ∈ targs u ∨ ∃ y ∈ targs u, ArgSub x y

theorem desc_argSub {x y u : Tm} (hy : y ∈ targs u) (h : ArgSub x y) : Desc x u := Or.inr ⟨y, hy, h⟩

theorem argSub_app_inv {x b c : Tm} (h : ArgSub x (b ⋆ c)) : x = c ∨ ArgSub x b ∨ ArgSub x c := by
  cases h with
  | arg => exact Or.inl rfl
  | left _ h => exact Or.inr (Or.inl h)
  | right _ h => exact Or.inr (Or.inr h)

/-- **Where items come from.**  Every item of every reduct of `t`, and every argument subterm of such an item,
is an argument subterm of `t` or a wrap `b ⋆ c` of two items of an earlier reduct. -/
theorem item_origin (t : Tm) : ∀ (n : Nat) (u : Tm), trun n t = some u → ∀ x, Desc x u → Origin t n x
  | 0, u, h, x, hx => by
    simp only [trun, Option.some.injEq] at h; subst h
    rcases hx with h1 | ⟨y, hy, h1⟩
    · exact Or.inl (argSub_of_targs _ _ h1)
    · exact Or.inl (h1.trans (argSub_of_targs _ _ hy))
  | n + 1, u, h, x, hx => by
    obtain ⟨u', hu', hs, hst⟩ := TwinLaw.trun_last n h
    obtain ⟨a, b, c, R, ht⟩ := UnitLaw.three_items hs hst
    obtain ⟨_, hitems⟩ := TwinLaw.step_items hs ht hst
    have ih := item_origin t n u' hu'
    have ha : a ∈ targs u' := by rw [ht]; simp
    have hb : b ∈ targs u' := by rw [ht]; simp
    have hc : c ∈ targs u' := by rw [ht]; simp
    have hR : ∀ y ∈ R, y ∈ targs u' := fun y hy => by rw [ht]; simp [hy]
    have lift : ∀ y, Desc y u' → Origin t (n + 1) y := fun y hy => origin_mono (by omega) (ih y hy)
    rcases hx with h1 | ⟨y, hy, h1⟩
    · rw [hitems] at h1
      simp only [List.mem_append, List.mem_cons] at h1
      rcases h1 with h1 | h1 | h1 | h1
      · exact lift x (desc_argSub ha (argSub_of_targs a x h1))
      · rw [h1]; exact lift c (Or.inl hc)
      · rw [h1]; exact Or.inr ⟨n, by omega, u', hu', b, c, rfl, hb, hc⟩
      · exact lift x (Or.inl (hR x h1))
    · rw [hitems] at hy
      simp only [List.mem_append, List.mem_cons] at hy
      rcases hy with h2 | h2 | h2 | h2
      · exact lift x (desc_argSub ha (h1.trans (argSub_of_targs a y h2)))
      · rw [h2] at h1; exact lift x (desc_argSub hc h1)
      · rw [h2] at h1
        rcases argSub_app_inv h1 with h3 | h3 | h3
        · rw [h3]; exact lift c (Or.inl hc)
        · exact lift x (desc_argSub hb h3)
        · exact lift x (desc_argSub hc h3)
      · exact lift x (desc_argSub (hR y h2) h1)

/-- **A wrap is an item of a reduct of `t` only if its parts were items**: if `t ⋆ s` is an item of a reduct of
`t`, then `t` and `s` were both items of one earlier reduct. -/
theorem self_item {t s : Tm} {n : Nat} {u : Tm} (h : trun n t = some u) (hx : t ⋆ s ∈ targs u) :
    ∃ m, m < n ∧ ∃ u', trun m t = some u' ∧ t ∈ targs u' ∧ s ∈ targs u' := by
  rcases item_origin t n u h _ (Or.inl hx) with h1 | ⟨m, hm, u', hu', b, c, e, hb, hc⟩
  · have := h1.sz_lt; simp [sz] at this; omega
  · cases e; exact ⟨m, hm, u', hu', hb, hc⟩

/-- A term is never an item of its own reduct through unfolding alone: if `t` is an item of a reduct, `t` is a
wrap `b ⋆ c` of two items of an earlier reduct. -/
theorem self_as_item {t : Tm} {n : Nat} {u : Tm} (h : trun n t = some u) (hx : t ∈ targs u) :
    ∃ m, m < n ∧ ∃ u', trun m t = some u' ∧ ∃ b c, t = b ⋆ c ∧ b ∈ targs u' ∧ c ∈ targs u' := by
  rcases item_origin t n u h _ (Or.inl hx) with h1 | h1
  · exact absurd h1.sz_lt (Nat.lt_irrefl _)
  · exact h1

/-- **The unit is a quine as data.**  Under the hypotheses of `self_call`, some reduct of `b σ` alone has both
`b σ` and `su` among its items. -/
theorem unit_quine {g y σ p q T0 ν : Term} (cg : chain (cl g) = false) (cy : chain (cl y) = false)
    (cσ : chain (cl σ) = false) {c : Nat} {l r : List Term}
    (h : Hd c (on (g ⬝ y ⬝ σ ⬝ (p ⬝ q) ⬝ (S ⬝ T0 ⬝ (g ⬝ y ⬝ σ ⬝ (p ⬝ q))) ⬝ (p ⬝ q ⬝ (g ⬝ y ⬝ σ ⬝ (p ⬝ q)))) r)
      (on (S ⬝ T0 ⬝ (g ⬝ y ⬝ σ ⬝ (p ⬝ q)) ⬝ (p ⬝ q ⬝ (g ⬝ y ⬝ σ ⬝ (p ⬝ q))) ⬝ ν) (l ++ r))) :
    ∃ m u', trun m (cl (g ⬝ y ⬝ σ)) = some u' ∧ cl (g ⬝ y ⬝ σ) ∈ targs u' ∧ cl (p ⬝ q) ∈ targs u' := by
  obtain ⟨u₀, h0, hx⟩ := self_call cg cy cσ h
  obtain ⟨m, _, u', hu', ht, hs⟩ := self_item h0 hx
  exact ⟨m, u', hu', ht, hs⟩

end SelfCall
