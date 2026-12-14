import Ski.FirstArrival
import Ski.Race
import Ski.ForLoop
open StallLaw FirstArrival

/-!
# Twin law, count lemma, order law, frozen-node theorem

Laws about head runs of pure-`S` open terms (`StallLaw.Tm`, `S` rule only), read as `S` applied to a list of
*items*: a step `S a b c R` turns the items `a b c R` into `targs a ++ c :: b c :: R`.
Variables: `Z = x 0`, letter code `c = x 1`, rest `N = x 2` (the passenger `e = L c N = S (J c N)`, `Race`);
in the σ runs `x 1` is the loop rest and the passenger's code is `x 3`.

* `trk_deep` (count lemma): an unconsumed item at depth ≥ 3 never reaches depth 1 or 2.
* `trk_right`: the item right after an unconsumed item never changes. `trk_left`: the item before it is
  built over (`RB`) the one there at the start.
* `twin` / `twin_nest`: an item `b c` born in a step has its twin `c` before it; while `b c` is unconsumed, the
  item before it is a `Nest` over `c` (same rightmost leaf). Corollary `born_SZ_unwrapped`: a born `S Z`, while
  unconsumed since its birth, is never wrapped into the node `S M (S Z)` with `M ≠ Z` (this excludes the NODE
  route to `DEC Z`, `D'(Z)` from such an `S Z`; an `S Z` that was copied or unfolded from a stored node is not
  covered).
* `frozen_run`: for closed `t`, a head run of `t Z e` reaches `S p (S q₂) e …` at the top level (`q₂` open,
  `q₂ ≠ p`) only in a step that unfolds a stored item whose first two items already are `p, S q₂`.
  Instances `dec_frozen`, `dprime_frozen`, `inc_frozen`. (This, not the nested law, excludes the TOP-LEVEL
  route; the proof uses no tracking lemma.)
* `order_law`: along every head run of `t Z e` (`t` closed), an item containing `Z` and no passenger variable
  (`x i`, i ≥ 1) is never preceded by an item containing a passenger variable. Corollary `call_mixed`: at the passenger's
  call every argument containing `Z` also contains a passenger variable.
* Exact runs (`rfl`): `dprime_run` (`D'(Z) = S (S (S (S S)) Z) (S Z)`: `D'(Z) e` reaches `Z (N A) …` in 10
  steps); `sigma_stroke1`, `sigma_stroke2`, `sigma_call` (the loop body with continuation `S S c X S`:
  the `rfl` facts are the endpoints; that the passenger is not called in between is checked by hand).

NOT claimed: that no closed `t` has `t Z e →Hd Z (N A) …` (frozen-node routes remain open), anything about
the definability of firing sets (the ∃(+,|) question), or anything about universality either way.
-/

namespace TwinLaw

local infixl:100 " ⋆ " => Tm.app

def Z : Tm := .x 0
def cc : Tm := .x 1
def N : Tm := .x 2
/-- `J c N = S (S S c) N`, the letter `e = L c N = S (J c N)`. -/
def Jt (c n : Tm) : Tm := .S ⋆ (.S ⋆ .S ⋆ c) ⋆ n
def Lt (c n : Tm) : Tm := .S ⋆ Jt c n
def e : Tm := Lt cc N
/-- The visitor `A = S Z e`. -/
def A : Tm := .S ⋆ Z ⋆ e

/-! ## Task 1: the Poet's `D'(Z) = S (S (S (S S)) Z) (S Z)` -/

def D' : Tm := .S ⋆ (.S ⋆ (.S ⋆ (.S ⋆ .S)) ⋆ Z) ⋆ (.S ⋆ Z)

/-- `D'(Z) e` reaches `Z (N A) (e (N A)) (c A (N A)) (Z e A) (Z e (e (Z e)) A)` in exactly 10 head steps, with no
trailing argument needed.  `Z`, `c`, `N` are variables, so by `StallLaw.lift` this is a 10-step head run for every
instance. -/
theorem dprime_run : trun 10 (D' ⋆ e) =
    some (ton Z [N ⋆ A, e ⋆ (N ⋆ A), cc ⋆ A ⋆ (N ⋆ A), Z ⋆ e ⋆ A, Z ⋆ e ⋆ (e ⋆ (Z ⋆ e)) ⋆ A]) := rfl

/-- The library's `DEC Z = J (S S) (S Z) = S (S S (S S)) (S Z)`, for comparison (`Race.dec` with `P := Z`). -/
def D1 : Tm := .S ⋆ .S ⋆ (.S ⋆ .S)
def DEC : Tm := .S ⋆ D1 ⋆ (.S ⋆ Z)

/-! ## Stack form of a head step -/

theorem ton_append (h : Tm) (l m : List Tm) : ton h (l ++ m) = ton (ton h l) m := by
  simp [ton, List.foldl_append]

theorem eq_ton (t : Tm) : t = ton (thd t) (targs t) := (ton_thd_targs t).symm

/-- One head step on an `S`-headed term with items `a b c R`: the items become `targs a ++ c :: b c :: R`. -/
theorem step_items {t t₁ a b c : Tm} {R : List Tm} (hs : thdS t = true) (ht : targs t = a :: b :: c :: R)
    (h : tstep t = some t₁) : thd t₁ = thd a ∧ targs t₁ = targs a ++ c :: (b ⋆ c) :: R := by
  have e0 : t = ton .S (a :: b :: c :: R) := by rw [eq_ton t, thd_S hs, ht]
  have h3 : tstep (ton .S (a :: b :: c :: R)) = some (ton a (c :: (b ⋆ c) :: R)) :=
    tstep_ton R (f := .S ⋆ a ⋆ b ⋆ c) rfl
  rw [e0, h3] at h
  cases h
  exact ⟨thd_ton _ _, targs_ton _ _⟩

/-- A step needs three items. -/
theorem step_three {t t₁ : Tm} (hs : thdS t = true) (h : tstep t = some t₁) :
    ∃ a b c R, targs t = a :: b :: c :: R := by
  have e0 : t = ton .S (targs t) := by rw [← thd_S hs]; exact eq_ton t
  generalize targs t = l at e0
  subst e0
  match l, h with
  | a :: b :: c :: R, _ => exact ⟨a, b, c, R, rfl⟩

/-! ## Tracking an unconsumed item -/

/-- `Trk t j u j'`: the item at index `j` of `t` (index 0 = first item, depth 1) is NOT consumed along a head run from
`t` to `u` and stands at index `j'` in `u`.  At each step the item must be at index `≥ 3` (depth `≥ 4`): items at
index `0, 1, 2` are the `a b c` of the redex and are consumed. -/
inductive Trk : Tm → Nat → Tm → Nat → Prop
  | refl (t : Tm) (j : Nat) : Trk t j t j
  | step {t t₁ u a b c : Tm} {R : List Tm} {j j' : Nat} :
      thdS t = true → targs t = a :: b :: c :: R → tstep t = some t₁ → 3 ≤ j →
      Trk t₁ (j - 1 + (targs a).length) u j' → Trk t j u j'

/-- Where an index `j ≥ 3` goes in one step. -/
theorem get_step {a b c : Tm} {R : List Tm} {j : Nat} (hj : 3 ≤ j) :
    (targs a ++ c :: (b ⋆ c) :: R)[j - 1 + (targs a).length]? = (a :: b :: c :: R)[j]? := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
  have : i + 3 - 1 + (targs a).length = (targs a).length + (i + 2) := by omega
  rw [this, List.getElem?_append_right (by omega)]
  simp

theorem get_step_left {a b c : Tm} {R : List Tm} {j : Nat} (hj : 4 ≤ j) :
    (targs a ++ c :: (b ⋆ c) :: R)[j - 1 + (targs a).length - 1]? = (a :: b :: c :: R)[j - 1]? := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 4 := ⟨j - 4, by omega⟩
  have : i + 4 - 1 + (targs a).length - 1 = (targs a).length + (i + 2) := by omega
  rw [this, List.getElem?_append_right (by omega)]
  simp

/-- **Identity.**  A tracked item is the same term at the end. -/
theorem trk_get : ∀ {t j u j'}, Trk t j u j' → (targs u)[j']? = (targs t)[j]?
  | _, _, _, _, .refl _ _ => rfl
  | _, _, _, _, .step hs ht h hj k => by
    rw [trk_get k, (step_items hs ht h).2, get_step hj, ht]

/-- **The count lemma.**  An item tracked from depth `≥ 3` (index `≥ 2`) stays at depth `≥ 3`: it never reaches
depth 1 or 2 without being consumed. -/
theorem trk_deep : ∀ {t j u j'}, Trk t j u j' → 2 ≤ j → 2 ≤ j'
  | _, _, _, _, .refl _ _, h => h
  | _, _, _, _, .step _ _ _ hj k, _ => trk_deep k (by omega)

/-- **Right-neighbour law.**  The item right after a tracked item never changes (or both are last). -/
theorem trk_right : ∀ {t j u j'}, Trk t j u j' → (targs u)[j' + 1]? = (targs t)[j + 1]?
  | _, _, _, _, .refl _ _ => rfl
  | _, _, _, _, .step (j := j) (a := a) hs ht h hj k => by
    rw [trk_right k, (step_items hs ht h).2, ht]
    have : j - 1 + (targs a).length + 1 = (j + 1) - 1 + (targs a).length := by omega
    rw [this, get_step (by omega)]

/-- `RB x y`: `y` is built over `x` on the right, `y = b_n (… (b_1 x))`. -/
inductive RB : Tm → Tm → Prop
  | refl (x : Tm) : RB x x
  | app (b : Tm) {x y : Tm} : RB x y → RB x (b ⋆ y)

theorem RB.trans {x y : Tm} (h1 : RB x y) : ∀ {z : Tm}, RB y z → RB x z
  | _, .refl _ => h1
  | _, .app b h => .app b (RB.trans h1 h)

/-- Rightmost leaf. -/
def rl : Tm → Tm
  | .app _ a => rl a
  | t => t

theorem RB.rl_eq {x y : Tm} (h : RB x y) : rl y = rl x := by
  induction h with
  | refl => rfl
  | app b _ ih => exact ih

/-- **Left-neighbour law.**  The item just before a tracked item is, at the end, built over the one at the start. -/
theorem trk_left {t j u j'} (k : Trk t j u j') : 1 ≤ j → ∀ L, (targs t)[j - 1]? = some L →
    ∃ L', (targs u)[j' - 1]? = some L' ∧ RB L L' := by
  induction k with
  | refl _ _ => intro _ L hL; exact ⟨L, hL, .refl L⟩
  | @step t t₁ u a b c R j j' hs ht h hj _ ih =>
    intro _ L hL
    have hst := (step_items hs ht h).2
    by_cases h4 : 4 ≤ j
    · apply ih (by omega) L
      rw [hst, get_step_left h4, ← ht, hL]
    · have h3 : j = 3 := by omega
      subst h3
      rw [ht] at hL
      simp at hL
      subst hL
      obtain ⟨L', h1, h2⟩ := ih (by omega) (b ⋆ c) (by
        rw [hst]
        have : 3 - 1 + (targs a).length - 1 = (targs a).length + 1 := by omega
        rw [this, List.getElem?_append_right (by omega)]; simp)
      exact ⟨L', h1, (RB.app b (.refl c)).trans h2⟩

/-- **Birth.**  A step puts the copy `c` at index `|targs a|` and the new item `b c` right after it. -/
theorem birth {t t₁ a b c : Tm} {R : List Tm} (hs : thdS t = true) (ht : targs t = a :: b :: c :: R)
    (h : tstep t = some t₁) :
    (targs t₁)[(targs a).length]? = some c ∧ (targs t₁)[(targs a).length + 1]? = some (b ⋆ c) := by
  rw [(step_items hs ht h).2]; constructor <;> simp

/-- **THE TWIN LAW.**  Let a step create the item `b c` (twin `c`).  As long as `b c` is not consumed, the item just
before it is built over `c` (so it has the rightmost leaf of `c`, which is the rightmost leaf of `b c`). -/
theorem twin {t t₁ u a b c : Tm} {R : List Tm} {j' : Nat} (hs : thdS t = true) (ht : targs t = a :: b :: c :: R)
    (h : tstep t = some t₁) (k : Trk t₁ ((targs a).length + 1) u j') :
    (targs u)[j']? = some (b ⋆ c) ∧ ∃ L', (targs u)[j' - 1]? = some L' ∧ RB c L' ∧ rl L' = rl (b ⋆ c) := by
  obtain ⟨h0, h1⟩ := birth hs ht h
  refine ⟨(trk_get k).trans h1, ?_⟩
  obtain ⟨L', h2, h3⟩ := trk_left k (by omega) c (by simpa using h0)
  exact ⟨L', h2, h3, h3.rl_eq⟩


/-! ## The nested twin law -/

/-- `Nest c L`: the left neighbours a born item can have.  The first wrap `b c` is free; every later wrap
`b (b' M)` has `b` built over the level `M` below. -/
inductive Nest (c : Tm) : Tm → Prop
  | base : Nest c c
  | one (b : Tm) : Nest c (b ⋆ c)
  | two {b b' M : Tm} : Nest c (b' ⋆ M) → RB M b → Nest c (b ⋆ (b' ⋆ M))

theorem Nest.rb {c L : Tm} (h : Nest c L) : RB c L := by
  induction h with
  | base => exact .refl c
  | one b => exact .app b (.refl c)
  | two _ _ ih => exact .app _ ih

theorem RB.of_S {x : Tm} (h : RB x .S) : x = .S := by cases h; rfl

/-- `S` applied once: a left neighbour of the form `S M` is the twin itself, or `M` is the twin, or the twin is `S`. -/
theorem Nest.S_app {c M : Tm} (h : Nest c (.S ⋆ M)) : Tm.S ⋆ M = c ∨ M = c ∨ c = .S := by
  generalize hL : Tm.S ⋆ M = L at h
  cases h with
  | base => first | exact Or.inl rfl | exact Or.inl hL
  | one b => injection hL with _ h2; exact Or.inr (Or.inl h2)
  | @two b b' M0 h1 h2 =>
    injection hL with h3 h4
    subst h3
    have := RB.of_S h2; subst this
    have h5 := h1.rb
    generalize hb : b' ⋆ Tm.S = B at h5
    cases h5 with
    | refl => exact Or.inr (Or.inl (h4.trans hb))
    | app _ h6 => injection hb with _ h7; subst h7; exact Or.inr (Or.inr (RB.of_S h6))

/-- The invariant carried along a track: the left neighbour `L` is a `Nest` over the twin and, unless it is the
twin, `L = b M` with the item before `L` built over `M`. -/
def NInv (c : Tm) (u : Tm) (j : Nat) : Prop :=
  ∃ L, (targs u)[j - 1]? = some L ∧ Nest c L ∧
    (L = c ∨ ∃ b M K0, L = b ⋆ M ∧ (targs u)[j - 2]? = some K0 ∧ RB M K0)

theorem get_step2 {a b c : Tm} {R : List Tm} {j : Nat} (hj : 5 ≤ j) :
    (targs a ++ c :: (b ⋆ c) :: R)[j - 1 + (targs a).length - 2]? = (a :: b :: c :: R)[j - 2]? := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 5 := ⟨j - 5, by omega⟩
  have : i + 5 - 1 + (targs a).length - 2 = (targs a).length + (i + 2) := by omega
  rw [this, List.getElem?_append_right (by omega)]
  simp

theorem trk_nest {c : Tm} {t j u j'} (k : Trk t j u j') : 2 ≤ j → NInv c t j → NInv c u j' := by
  induction k with
  | refl _ _ => intro _ h; exact h
  | @step t t₁ u a b c' R j j' hs ht h hj _ ih =>
    intro _ ⟨L, hL, hN, hor⟩
    have hst := (step_items hs ht h).2
    apply ih (by omega)
    by_cases h5 : 5 ≤ j
    · refine ⟨L, by rw [hst, get_step_left (by omega), ← ht, hL], hN, ?_⟩
      rcases hor with h0 | ⟨b0, M, K0, h1, h2, h3⟩
      · exact Or.inl h0
      · exact Or.inr ⟨b0, M, K0, h1, by rw [hst, get_step2 h5, ← ht, h2], h3⟩
    · by_cases h4 : j = 4
      · subst h4
        refine ⟨L, by rw [hst, get_step_left (by omega), ← ht, hL], hN, ?_⟩
        rcases hor with h0 | ⟨b0, M, K0, h1, h2, h3⟩
        · exact Or.inl h0
        · rw [ht] at h2; simp at h2; subst h2
          refine Or.inr ⟨b0, M, b ⋆ c', h1, ?_, .app b h3⟩
          rw [hst]
          have : 4 - 1 + (targs a).length - 2 = (targs a).length + 1 := by omega
          rw [this, List.getElem?_append_right (by omega)]; simp
      · have h3 : j = 3 := by omega
        subst h3
        rw [ht] at hL; simp at hL; subst hL
        have hidx : 3 - 1 + (targs a).length - 1 = (targs a).length + 1 := by omega
        have hidx2 : 3 - 1 + (targs a).length - 2 = (targs a).length := by omega
        refine ⟨b ⋆ c', by rw [hst, hidx, List.getElem?_append_right (by omega)]; simp, ?_, ?_⟩
        · rcases hor with h0 | ⟨b0, M, K0, h1, h2, h3⟩
          · subst h0; exact .one b
          · rw [ht] at h2; simp at h2; subst h2; subst h1; exact .two hN h3
        · exact Or.inr ⟨b, c', c', rfl, by rw [hst, hidx2, List.getElem?_append_right (by omega)]; simp, .refl c'⟩

theorem trk_small {t j u j'} (k : Trk t j u j') (hj : j < 3) : u = t ∧ j' = j := by
  cases k with
  | refl => exact ⟨rfl, rfl⟩
  | step _ _ _ h3 _ => omega

/-- **THE NESTED TWIN LAW.**  If a step creates `b c` and `b c` is tracked to index `j'` of `u`, the item just before
it is a `Nest` over the twin `c`. -/
theorem twin_nest {t t₁ u a b c : Tm} {R : List Tm} {j' : Nat} (hs : thdS t = true) (ht : targs t = a :: b :: c :: R)
    (h : tstep t = some t₁) (k : Trk t₁ ((targs a).length + 1) u j') :
    (targs u)[j']? = some (b ⋆ c) ∧ ∃ L, (targs u)[j' - 1]? = some L ∧ Nest c L := by
  obtain ⟨h0, h1⟩ := birth hs ht h
  refine ⟨(trk_get k).trans h1, ?_⟩
  rcases Nat.lt_or_ge 0 (targs a).length with hk | hk
  · obtain ⟨L, hL, hN, -⟩ := trk_nest k (by omega) ⟨c, by rw [Nat.add_sub_cancel]; exact h0, .base, Or.inl rfl⟩
    exact ⟨L, hL, hN⟩
  · -- `a` has no items: `b c` is at index 1 and is consumed at the next step unless the track is trivial
    obtain ⟨rfl, rfl⟩ := trk_small k (by omega)
    exact ⟨c, by rw [Nat.add_sub_cancel]; exact h0, .base⟩

/-- **Corollary (born `S Z` cannot be wrapped by `S M`, `M ≠ Z`).**  The nodes `DEC Z = S D1 (S Z)` and
`D'(Z) = S P' (S Z)` are never formed from an `S Z` that is still unconsumed since its birth: the item before such an
`S Z` is never `S D1` or `S P'`. -/
theorem no_wrap {M L : Tm} (hN : Nest Z L) (hL : L = .S ⋆ M) (hM : M ≠ Z) : False := by
  subst hL
  rcases hN.S_app with h | h | h
  · cases h
  · exact hM h
  · cases h


/-- The composite: if a step creates `S Z` (from `S` and `Z`) and that `S Z` is still unconsumed at index `j'` of `u`,
the item before it is not `S M` with `M ≠ Z`.  So a node `S M (S Z)` (`DEC Z`, `D'(Z)`) is never made from such an
`S Z`; it needs an `S Z` that was consumed (copied) or unfolded from a stored node. -/
theorem born_SZ_unwrapped {t t₁ u a : Tm} {R : List Tm} {j' : Nat} {M : Tm} (hs : thdS t = true)
    (ht : targs t = a :: .S :: Z :: R) (h : tstep t = some t₁) (k : Trk t₁ ((targs a).length + 1) u j')
    (hu : (targs u)[j' - 1]? = some (.S ⋆ M)) (hM : M ≠ Z) : False := by
  obtain ⟨-, L, hL, hN⟩ := twin_nest hs ht h k
  rw [hu] at hL; injection hL with hL; subst hL
  exact no_wrap hN rfl hM

/-! ## The frozen-node lemma (the consequence, top-level sense) -/

/-- **Frozen node.**  If one head step ends with items `p :: q :: w :: _`, where `q = q₁ q₂` is not twinned by `p`
(`q₂ ≠ p`) and `w` is not of the form `y q`, then the first item `a` of the redex already had `p, q` as its first
two items: the configuration was stored, as a node, and unfolded at the head. -/
theorem frozen {t t₁ a b c p q₁ q₂ w : Tm} {R r : List Tm} (hs : thdS t = true) (ht : targs t = a :: b :: c :: R)
    (h : tstep t = some t₁) (h1 : targs t₁ = p :: (q₁ ⋆ q₂) :: w :: r) (hq : q₂ ≠ p) (hw : ∀ y, w ≠ y ⋆ (q₁ ⋆ q₂)) :
    ∃ rest, targs a = p :: (q₁ ⋆ q₂) :: rest := by
  rw [(step_items hs ht h).2] at h1
  match hA : targs a, h1 with
  | [], h1 =>
    simp at h1; obtain ⟨h0, ⟨-, h2⟩, -⟩ := h1; exact absurd (h2.symm.trans h0) hq
  | [x], h1 =>
    simp at h1; obtain ⟨rfl, rfl, h3, -⟩ := h1; exact absurd h3.symm (hw b)
  | x :: y :: rest, h1 =>
    simp at h1; obtain ⟨rfl, rfl, -⟩ := h1; exact ⟨rest, rfl⟩

/-- The last step of a run of positive length. -/
theorem trun_last : ∀ (m : Nat) {t u : Tm}, trun (m + 1) t = some u →
    ∃ v, trun m t = some v ∧ thdS v = true ∧ tstep v = some u
  | 0, t, u, h => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ => simp [trun, hs, h1] at h; subst h; exact ⟨t, rfl, hs, h1⟩
  | m + 1, t, u, h => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        obtain ⟨v, hv, hvs, hvu⟩ := trun_last m h
        exact ⟨v, by simp only [trun, hs, h1, if_true, Option.bind_some]; exact hv, hvs, hvu⟩

theorem vfree_items : ∀ t : Tm, vfree t = true → ∀ s ∈ targs t, vfree s = true
  | .app f a, h, s, hs => by
    simp only [vfree, Bool.and_eq_true] at h
    simp only [targs, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | hs
    · exact vfree_items f h.1 s hs
    · subst hs; exact h.2
  | .S, _, _, hs => by cases hs
  | .K, _, _, hs => by cases hs
  | .I, _, _, hs => by cases hs
  | .x _, _, _, hs => by cases hs

/-- The start `t Z e` (`t` closed) is not itself of the form `S p (S q₂) e …` with `q₂` open. -/
theorem start_not (t : Tm) (ht : vfree t = true) {p q₂ : Tm} {r : List Tm} (hq : vfree q₂ = false) :
    ton t [Z, e] ≠ ton .S (p :: (.S ⋆ q₂) :: e :: r) := by
  intro h
  have h2 := congrArg targs h
  rw [targs_ton, targs_ton] at h2
  simp only [targs, List.nil_append] at h2
  match hT : targs t, h2 with
  | [], h2 => simp at h2
  | [_], h2 => simp [Z] at h2
  | _ :: y :: _, h2 =>
    simp at h2
    have := vfree_items t ht y (by rw [hT]; simp)
    rw [h2.2.1] at this
    simp [vfree, hq] at this

/-- **Frozen-node theorem, run form.**  For closed `t`: if a head run of `t Z e` reaches `S p (S q₂) e r…` at the top
level, with `q₂` open and `q₂ ≠ p` (the item before `S q₂` is not its twin), then the run has a last step, and the
first item `a` of that step's redex is `S`-headed with first two items `p`, `S q₂`: the node `S p (S q₂)` was stored
inside `a` and unfolded at the head. -/
theorem frozen_run {t : Tm} (ht : vfree t = true) {m : Nat} {p q₂ : Tm} {r : List Tm} (hq : vfree q₂ = false)
    (hp : q₂ ≠ p) (h : trun m (ton t [Z, e]) = some (ton .S (p :: (.S ⋆ q₂) :: e :: r))) :
    ∃ m' v a b c R rest, m = m' + 1 ∧ trun m' (ton t [Z, e]) = some v ∧ thdS v = true ∧
      targs v = a :: b :: c :: R ∧ thd a = .S ∧ targs a = p :: (.S ⋆ q₂) :: rest := by
  cases m with
  | zero =>
    simp only [trun, Option.some.injEq] at h
    exact absurd h (start_not t ht hq)
  | succ m' =>
    obtain ⟨v, hv, hvs, hvu⟩ := trun_last m' h
    obtain ⟨a, b, c, R, hR⟩ := step_three hvs hvu
    have hi := step_items hvs hR hvu
    rw [thd_ton, targs_ton] at hi
    have hw : ∀ y, e ≠ y ⋆ (.S ⋆ q₂) := by
      intro y hy
      simp only [e, Lt, Jt] at hy
      injection hy with _ h2
      injection h2 with h3 _
      cases h3
    obtain ⟨rest, hrest⟩ := frozen hvs hR hvu (by rw [targs_ton]; rfl) hp hw
    exact ⟨m', v, a, b, c, R, rest, rfl, hv, hvs, hR, hi.1.symm, hrest⟩

/-- `DEC Z e …` at the top level: only by unfolding a stored `DEC Z` node. -/
theorem dec_frozen {t : Tm} (ht : vfree t = true) {m : Nat} {r : List Tm}
    (h : trun m (ton t [Z, e]) = some (ton .S (D1 :: (.S ⋆ Z) :: e :: r))) :
    ∃ m' v a b c R rest, m = m' + 1 ∧ trun m' (ton t [Z, e]) = some v ∧ thdS v = true ∧
      targs v = a :: b :: c :: R ∧ thd a = .S ∧ targs a = D1 :: (.S ⋆ Z) :: rest :=
  frozen_run ht rfl (by decide) h

/-- `D'(Z) e …` at the top level: only by unfolding a stored `D'(Z)` node. -/
def P' : Tm := .S ⋆ (.S ⋆ (.S ⋆ .S)) ⋆ Z
theorem dprime_frozen {t : Tm} (ht : vfree t = true) {m : Nat} {r : List Tm}
    (h : trun m (ton t [Z, e]) = some (ton .S (P' :: (.S ⋆ Z) :: e :: r))) :
    ∃ m' v a b c R rest, m = m' + 1 ∧ trun m' (ton t [Z, e]) = some v ∧ thdS v = true ∧
      targs v = a :: b :: c :: R ∧ thd a = .S ∧ targs a = P' :: (.S ⋆ Z) :: rest :=
  frozen_run ht rfl (by decide) h

/-- `INC Z e = W (S (S S Z)) e`, `W = S Xw` (`Successor.W`): only by unfolding a stored `INC Z` node. -/
def Xw : Tm := .S ⋆ (.S ⋆ (.S ⋆ (.S ⋆ .S)) ⋆ .S)
theorem w_shape : cl Successor.W = .S ⋆ Xw := rfl
theorem inc_frozen {t : Tm} (ht : vfree t = true) {m : Nat} {r : List Tm}
    (h : trun m (ton t [Z, e]) = some (ton .S (Xw :: (.S ⋆ (.S ⋆ .S ⋆ Z)) :: e :: r))) :
    ∃ m' v a b c R rest, m = m' + 1 ∧ trun m' (ton t [Z, e]) = some v ∧ thdS v = true ∧
      targs v = a :: b :: c :: R ∧ thd a = .S ∧ targs a = Xw :: (.S ⋆ (.S ⋆ .S ⋆ Z)) :: rest :=
  frozen_run ht rfl (by decide) h

/-! ## The order law -/

/-- Some variable of the class `P` occurs. -/
def occ (P : Nat → Bool) : Tm → Bool
  | .x i => P i
  | .app f a => occ P f || occ P a
  | _ => false

/-- Every node `u v` (anywhere, the head spine included) whose right part `v` has a `Q`-variable and no
`P`-variable has a left part `u` with no `P`-variable. -/
def ordOK (P Q : Nat → Bool) : Tm → Bool
  | .app u v => (!(occ Q v && !occ P v) || !occ P u) && ordOK P Q u && ordOK P Q v
  | _ => true

theorem occ_step (P : Nat → Bool) : ∀ {t t' : Tm}, tstep t = some t' → occ P t' = occ P t
  | .app f a, t', h => by
    cases hf : tstep f with
    | some f' =>
      simp only [tstep, hf, Option.some.injEq] at h; subst h
      simp only [occ, occ_step P hf]
    | none =>
      simp only [tstep, hf] at h
      match f, h with
      | .app (.app .S y) z, h =>
        simp only [Option.some.injEq] at h; subst h
        simp only [occ]; cases occ P y <;> cases occ P z <;> cases occ P a <;> rfl

theorem ord_step (P Q : Nat → Bool) : ∀ {t t' : Tm}, ordOK P Q t = true → tstep t = some t' → ordOK P Q t' = true
  | .app f a, t', hI, h => by
    cases hf : tstep f with
    | some f' =>
      simp only [tstep, hf, Option.some.injEq] at h; subst h
      simp only [ordOK, Bool.and_eq_true] at hI ⊢
      exact ⟨⟨by rw [occ_step P hf]; exact hI.1.1, ord_step P Q hI.1.2 hf⟩, hI.2⟩
    | none =>
      simp only [tstep, hf] at h
      match f, h with
      | .app (.app .S y) z, h =>
        simp only [Option.some.injEq] at h; subst h
        simp only [ordOK, occ] at hI ⊢
        revert hI
        generalize occ P y = py; generalize occ Q y = qy; generalize occ P z = pz; generalize occ Q z = qz
        generalize occ P a = pa; generalize occ Q a = qa
        generalize ordOK P Q y = oy; generalize ordOK P Q z = oz; generalize ordOK P Q a = oa
        revert py qy pz qz pa qa oy oz oa; decide

theorem ord_run (P Q : Nat → Bool) : ∀ (m : Nat) {t u : Tm}, ordOK P Q t = true → trun m t = some u →
    ordOK P Q u = true
  | 0, t, u, hI, h => by simp only [trun, Option.some.injEq] at h; subst h; exact hI
  | m + 1, t, u, hI, h => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        exact ord_run P Q m (ord_step P Q hI h1) h

theorem occ_vfree (P : Nat → Bool) : ∀ {t : Tm}, vfree t = true → occ P t = false
  | .app f a, h => by
    simp only [vfree, Bool.and_eq_true] at h; simp [occ, occ_vfree P h.1, occ_vfree P h.2]
  | .S, _ => rfl | .K, _ => rfl | .I, _ => rfl
  | .x _, h => by cases h

theorem ord_vfree (P Q : Nat → Bool) : ∀ {t : Tm}, vfree t = true → ordOK P Q t = true
  | .app f a, h => by
    simp only [vfree, Bool.and_eq_true] at h
    simp [ordOK, occ_vfree P h.1, ord_vfree P Q h.1, ord_vfree P Q h.2]
  | .S, _ => rfl | .K, _ => rfl | .I, _ => rfl
  | .x _, h => by cases h

/-- The classes: `Z` (`x 0`) and the passenger's variables (`x i`, `i ≥ 1`). -/
def isZ : Nat → Bool := fun i => i == 0
def isP : Nat → Bool := fun i => i != 0

theorem ord_init {t : Tm} (ht : vfree t = true) : ordOK isP isZ (ton t [Z, e]) = true := by
  show ordOK isP isZ (t ⋆ Z ⋆ e) = true
  simp only [ordOK, occ, occ_vfree isP ht, ord_vfree isP isZ ht]
  rfl

theorem occ_ton (P : Nat → Bool) : ∀ (l : List Tm) (h : Tm), occ P (ton h l) = (occ P h || l.any (occ P))
  | [], h => by simp [ton]
  | a :: l, h => by
    show occ P (ton (h ⋆ a) l) = _
    rw [occ_ton P l]; simp [occ, Bool.or_assoc]

theorem ord_ton_left (P Q : Nat → Bool) : ∀ (l : List Tm) (h : Tm), ordOK P Q (ton h l) = true → ordOK P Q h = true
  | [], _, hI => hI
  | a :: l, h, hI => by
    have := ord_ton_left P Q l (h ⋆ a) hI
    simp only [ordOK, Bool.and_eq_true] at this; exact this.1.2

/-- **Order law, items.**  In a term satisfying `ordOK`, an item with a `Q`-variable and no `P`-variable is preceded
only by items (and a head) with no `P`-variable. -/
theorem ord_items (P Q : Nat → Bool) (h : Tm) (l : List Tm) (hI : ordOK P Q (ton h l) = true) (i j : Nat)
    (hij : i < j) (x y : Tm) (hx : l[i]? = some x) (hy : l[j]? = some y) (hpx : occ P x = true)
    (hqy : occ Q y = true) : occ P y = true := by
  have hj : j < l.length := by
    rcases Nat.lt_or_ge j l.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hy; cases hy
  have hsplit : l = l.take j ++ y :: l.drop (j + 1) := by
    have := List.getElem?_eq_some_iff.1 hy
    obtain ⟨_, h2⟩ := this
    rw [← h2, ← List.drop_eq_getElem_cons hj, List.take_append_drop]
  rw [hsplit, ton_append] at hI
  have hI2 := ord_ton_left P Q (l.drop (j + 1)) (ton h (l.take j) ⋆ y) hI
  simp only [ordOK, Bool.and_eq_true] at hI2
  have hc := hI2.1.1
  have hpre : occ P (ton h (l.take j)) = true := by
    rw [occ_ton]
    have : x ∈ l.take j := by
      rw [List.mem_iff_getElem?]; exact ⟨i, by rw [List.getElem?_take]; simp [hij, hx]⟩
    simp only [Bool.or_eq_true, List.any_eq_true]; exact Or.inr ⟨x, this, hpx⟩
  rw [hpre, hqy] at hc
  revert hc; cases occ P y <;> simp

/-- **THE ORDER LAW for `t Z e`.**  Along every head run of `t Z e` (`t` closed), an item that contains `Z` but none
of the passenger's variables is never preceded by an item that contains a passenger variable. -/
theorem order_law {t : Tm} (ht : vfree t = true) {m : Nat} {u : Tm} (hu : trun m (ton t [Z, e]) = some u)
    (i j : Nat) (hij : i < j) (x y : Tm) (hx : (targs u)[i]? = some x) (hy : (targs u)[j]? = some y)
    (hpx : occ isP x = true) (hqy : occ isZ y = true) : occ isP y = true := by
  have hI := ord_run isP isZ m (ord_init ht) hu
  rw [eq_ton u] at hI
  exact ord_items isP isZ _ _ hI i j hij x y hx hy hpx hqy


/-- **Corollary at the passenger's call.**  When `e` is at the head (`S (J c N) B A …`), every argument that contains
`Z` also contains a passenger variable (`c` or `N`): `B`, `A`, … are never pure-`Z`. -/
theorem call_mixed {t : Tm} (ht : vfree t = true) {m : Nat} {l : List Tm}
    (hu : trun m (ton t [Z, e]) = some (ton .S (Jt cc N :: l))) (j : Nat) (y : Tm) (hy : l[j]? = some y)
    (hz : occ isZ y = true) : occ isP y = true :=
  order_law ht hu 0 (j + 1) (by omega) (Jt cc N) y (by rw [targs_ton]; rfl)
    (by rw [targs_ton]; exact hy) rfl hz

/-! ## Task 3: the σ_m loophole, `Z := S S c X S` (`W c X S`, `c` the loop rest), body `X = S (S S)`, `s = S` -/

def Xb : Tm := .S ⋆ (.S ⋆ .S)
def Zs : Tm := .S ⋆ .S ⋆ cc ⋆ Xb ⋆ .S
/-- The passenger: a letter with code `x 3` and rest `N`. -/
def ep : Tm := Lt (.x 3) N
def Z' : Tm := cc ⋆ Xb ⋆ .S
def e' : Tm := Zs ⋆ (.S ⋆ Zs) ⋆ ep

/-- Stroke 1 (`body_wrap`): `Z (Z (S Z) e) (e (Z (S Z) e))`, 4 steps. -/
theorem sigma_stroke1 : trun 4 (ton Xb [.S, Zs, ep]) = some (ton Zs [e', ep ⋆ e']) := rfl

/-- Then `Z = W c X S` unfolds (`u_rule`, 2 steps): the body is re-entered with `Z' = c X S` and passenger
`e' = Z (S Z) e`; stroke 2 (4 steps) hands the loop rest `c` the wrapped `e'` again.  The old letter never fires. -/
theorem sigma_stroke2 : trun 10 (ton Xb [.S, Zs, ep]) =
    some (ton cc [Xb, .S, Z' ⋆ (.S ⋆ Z') ⋆ e', e' ⋆ (Z' ⋆ (.S ⋆ Z') ⋆ e'), ep ⋆ e']) := rfl

/-- Where `S Z` does become an entry: when the wrapped passenger `e'` is CALLED, it re-enters the body with `S Z` as
the PASSENGER (entry 3), `Z' = c X S` as continuation, and the old `e` behind it. -/
theorem sigma_call (y : Tm) : trun 2 (e' ⋆ y) = some (ton Xb [.S, Z', .S ⋆ Zs, ep, y]) := rfl

end TwinLaw

