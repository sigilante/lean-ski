import Ski.TwinLaw
open StallLaw FirstArrival TwinLaw

/-!
# The first-touch law for the passenger (PassengerTouch)

Head runs of pure-`S` open terms read as item lists (`TwinLaw`: `Trk`, `RB`, `step_items`).
Variables: `Z = x 0`; the passenger `e = L c N = S (J c N)` (`TwinLaw.e`).

* `first_touch`: let an item `y` stand at index `j₀ ≥ 3` with a `Z`-HEADED item `X₀` just before it, and track it,
  unconsumed, to index 2 (it is consumed at the next step). If the term is then `S`-headed, either its first item
  is `Z`-headed (so `Z` reaches the head next), or its first two items are `x₁ X` and `X (x₁ X)` with `X`
  `Z`-headed. `first_touch_next`: then the node formed is `X (x₁ X) y` (`Z`-headed) and the copy of `y` lands right
  after `X`. The invariant `Inv` carried along the track turns the `S`-tower regress into an induction (`RB_T`:
  a tower `T n` built over `X₀` forces `X₀` to be `S`-headed).
* `passenger_first_touch`: the ORIGINAL passenger `e` of `t Z e` (index `|targs t| + 1`, tracked by `Trk`, so along
  every head run, frozen-node unfoldings included) obeys the law. Formally for `|targs t| ≥ 2`; for
  `|targs t| = 1` the conclusion's shape fails (e.g. `t = S S`), though the node formed is then `Z e`; for
  `|targs t| = 0` nothing is tracked.
* `lstar_config_unreached`: `S [S, S Z, S, e, …]` is never reached with the original `e` at index 3.
  `sz_config_unreached`: `S [p, S Z, e, …]` with `p` `S`-headed is never reached with the original `e` at index 2;
  instances `dec_unreached` (`DEC Z e …`) and `dprime_unreached` (`D'(Z) e …`). All four carry
  `|targs t| ≥ 2` as a hypothesis.

`t` need not be closed for these statements. NOT claimed: anything about COPIES of `e` (a copy spilled when
`|targs x₁| = 1` is consumed at once and its successor's left neighbour is not controlled by `Inv`), or after `e` is
called; that no closed `t` has `t Z e →Hd Z (N A) …`; anything about the ∃(+,|) question or universality.
-/

namespace PassengerTouch

local infixl:100 " ⋆ " => Tm.app
/-! ## Towers, `Z`-headed items -/

/-- `T 0 = S`, `T (n+1) = S (T n)`. -/
def T : Nat → Tm
  | 0 => .S
  | n + 1 => .S ⋆ T n

/-- `Z`-headed: the head of the spine is `Z`. -/
def Zh (t : Tm) : Prop := thd t = .x 0

theorem Zh_app {b c : Tm} (h : Zh b) : Zh (b ⋆ c) := h

theorem RB_T {x : Tm} : ∀ n, RB x (T n) → thd x = .S
  | 0, h => by cases h; rfl
  | n + 1, h => by
    cases h with
    | refl => rfl
    | app _ h' => exact RB_T n h'

theorem thdS_of {t : Tm} : thd t = .S → thdS t = true := by
  induction t with
  | app f a ihf _ => intro h; exact ihf h
  | S => intro _; rfl
  | _ => intro h; cases h

theorem thd_of_thdS {t : Tm} (h : thdS t = true) : thd t = .S := thd_S h

/-! ## The invariant -/

def Inv (X0 : Tm) (u : Tm) (j : Nat) : Prop :=
  2 ≤ j ∧
  (∃ L, (targs u)[j - 1]? = some L ∧ RB X0 L ∧ (L = X0 ∨ ∃ M, (targs u)[j - 2]? = some M ∧ RB X0 M)) ∧
  (j = 3 → thdS u = true → ∀ i0 i1 i2, (targs u)[0]? = some i0 → (targs u)[1]? = some i1 →
      (targs u)[2]? = some i2 →
      (∀ n, i0 = T n → Zh i1 ∨ Zh i2) ∧ (i0 = .S → Zh i2 ∨ ∃ x1, i2 = x1 ⋆ i1)) ∧
  (j = 2 → thdS u = true → ∀ i0 i1, (targs u)[0]? = some i0 → (targs u)[1]? = some i1 →
      Zh i0 ∨ ∃ X x1, Zh X ∧ i0 = x1 ⋆ X ∧ i1 = X ⋆ i0)

theorem inv_start {X0 t : Tm} {j : Nat} (hX : Zh X0) (hj : 3 ≤ j) (hL : (targs t)[j - 1]? = some X0) :
    Inv X0 t j := by
  refine ⟨by omega, ⟨X0, hL, .refl _, .inl rfl⟩, ?_, fun h => absurd h (by omega)⟩
  intro h3 _ i0 i1 i2 _ _ h2
  subst h3
  have : i2 = X0 := by simp at hL; rw [hL] at h2; injection h2 with h2; exact h2.symm
  subst this
  exact ⟨fun _ _ => .inr hX, fun _ => .inl hX⟩

/-- Index facts for the new item list. -/
theorem gm {a b c : Tm} {R : List Tm} : (targs a ++ c :: (b ⋆ c) :: R)[(targs a).length]? = some c := by simp
theorem gm1 {a b c : Tm} {R : List Tm} :
    (targs a ++ c :: (b ⋆ c) :: R)[(targs a).length + 1]? = some (b ⋆ c) := by simp
theorem gmR {a b c : Tm} {R : List Tm} (i : Nat) :
    (targs a ++ c :: (b ⋆ c) :: R)[(targs a).length + (i + 2)]? = R[i]? := by
  rw [List.getElem?_append_right (by omega)]; simp

theorem inv_step {X0 t t₁ a b c : Tm} {R : List Tm} {j : Nat} (hX : Zh X0) (hs : thdS t = true)
    (ht : targs t = a :: b :: c :: R) (h : tstep t = some t₁) (hj : 3 ≤ j) (hI : Inv X0 t j) :
    Inv X0 t₁ (j - 1 + (targs a).length) := by
  obtain ⟨hth, hta⟩ := step_items hs ht h
  obtain ⟨-, ⟨L, hL, hRB, hor⟩, hc, -⟩ := hI
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
  generalize hm : (targs a).length = m
  have hidx : i + 3 - 1 + m = m + (i + 2) := by omega
  rw [hidx]
  rw [ht] at hL
  refine ⟨by omega, ?_, ?_, ?_⟩
  · -- the neighbour part
    rcases i with _ | _ | i
    · -- i = 0: L = c is consumed; the new left neighbour is `b c`, its left neighbour is `c`
      simp at hL; subst hL
      refine ⟨b ⋆ c, ?_, .app b hRB, .inr ⟨c, ?_, hRB⟩⟩
      · rw [hta, ← hm]; have : (targs a).length + (0 + 2) - 1 = (targs a).length + 1 := by omega
        rw [this]; exact gm1
      · rw [hta, ← hm]; have : (targs a).length + (0 + 2) - 2 = (targs a).length := by omega
        rw [this]; exact gm
    · -- i = 1: L at index 3 survives, its left neighbour `c` becomes `b c`
      simp at hL
      refine ⟨L, ?_, hRB, ?_⟩
      · rw [hta, ← hm]; have : (targs a).length + (0 + 1 + 2) - 1 = (targs a).length + (0 + 2) := by omega
        rw [this, gmR]; simp [hL]
      · rcases hor with h0 | ⟨M, hM, hMR⟩
        · exact .inl h0
        · rw [ht] at hM; simp at hM; subst hM
          refine .inr ⟨b ⋆ c, ?_, .app b hMR⟩
          rw [hta, ← hm]; have : (targs a).length + (0 + 1 + 2) - 2 = (targs a).length + 1 := by omega
          rw [this]; exact gm1
    · -- i ≥ 2: both survive
      refine ⟨L, ?_, hRB, ?_⟩
      · rw [hta, ← hm]; have : (targs a).length + (i + 1 + 1 + 2) - 1 = (targs a).length + ((i + 1) + 2) := by omega
        rw [this, gmR]; simpa using hL
      · rcases hor with h0 | ⟨M, hM, hMR⟩
        · exact .inl h0
        · refine .inr ⟨M, ?_, hMR⟩
          rw [ht] at hM
          rw [hta, ← hm]; have : (targs a).length + (i + 1 + 1 + 2) - 2 = (targs a).length + (i + 2) := by omega
          rw [this, gmR]; simpa using hM
  · -- index 3 afterwards
    intro h3 hs1 i0 i1 i2 h0 h1 h2
    rw [hta] at h0 h1 h2
    rcases i with _ | _ | i
    · -- stay: m = 1
      have hm1 : m = 1 := by omega
      subst hm1
      match hA : targs a, hm with
      | [a1], _ =>
        rw [hA] at h0 h1 h2; simp at h0 h1 h2; subst h0; subst h1; subst h2
        simp at hL; subst hL
        have hta1 : thd a = .S := by rw [← hth]; exact thd_S hs1
        have haa : a = .S ⋆ a1 := by rw [eq_ton a, hta1, hA]; rfl
        refine ⟨fun n hn => ?_, fun _ => .inr ⟨b, rfl⟩⟩
        subst hn
        have := (hc rfl hs a b c (by rw [ht]; rfl) (by rw [ht]; rfl) (by rw [ht]; rfl)).1 (n + 1)
          (by rw [haa]; rfl)
        rcases this with h | h
        · exact .inr (Zh_app h)
        · exact .inl h
    · -- drift: m = 0
      have hm0 : m = 0 := by omega
      subst hm0
      rw [List.length_eq_zero_iff] at hm
      rw [hm] at h0 h1 h2; simp at h0 h1 h2; subst h0; subst h1
      simp at hL; rw [hL] at h2; injection h2 with h2; subst h2
      rcases hor with h0 | ⟨M, hM, hMR⟩
      · subst h0; exact ⟨fun _ _ => .inr hX, fun _ => .inl hX⟩
      · rw [ht] at hM; simp at hM; subst hM
        refine ⟨fun n hn => ?_, fun hn => ?_⟩
        · subst hn; have := RB_T n hMR; rw [hX] at this; cases this
        · subst hn; have := RB_T 0 hMR; rw [hX] at this; cases this
    · exact absurd h3 (by omega)
  · -- index 2 afterwards: only from index 3 with m = 0
    intro h2 hs1 i0 i1 h0 h1
    have hi : i = 0 := by omega
    have hm0 : m = 0 := by omega
    subst hi; subst hm0
    rw [List.length_eq_zero_iff] at hm
    rw [hta, hm] at h0 h1; simp at h0 h1; subst h0; subst h1
    simp at hL; subst hL
    have hta1 : thd a = .S := by rw [← hth]; exact thd_S hs1
    have haS : a = .S := by rw [eq_ton a, hta1, hm]; rfl
    have hh := hc rfl hs a b c (by rw [ht]; rfl) (by rw [ht]; rfl) (by rw [ht]; rfl)
    have h1 := hh.1 0 haS
    rcases hh.2 haS with h | ⟨x1, hx⟩
    · exact .inl h
    · rcases h1 with h1 | h1
      · exact .inr ⟨b, x1, h1, hx, rfl⟩
      · exact .inl h1

theorem inv_trk {X0 : Tm} (hX : Zh X0) {t j u j'} (k : Trk t j u j') : Inv X0 t j → Inv X0 u j' := by
  induction k with
  | refl => exact id
  | step hs ht h hj _ ih => exact fun hI => ih (inv_step hX hs ht h hj hI)

/-- **THE FIRST-TOUCH LAW.**  An item that stands at index `j₀ ≥ 3` with a `Z`-headed item `X₀` just before it, tracked
unconsumed to index 2 of an `S`-headed term `u`: either the first item of `u` is `Z`-headed, or the first two items of
`u` are `x₁ X` and `X (x₁ X)` with `X` `Z`-headed. -/
theorem first_touch {X0 t u : Tm} {j0 : Nat} (hX : Zh X0) (hj : 3 ≤ j0) (hL : (targs t)[j0 - 1]? = some X0)
    (k : Trk t j0 u 2) (hs : thdS u = true) {i0 i1 : Tm} (h0 : (targs u)[0]? = some i0)
    (h1 : (targs u)[1]? = some i1) : Zh i0 ∨ ∃ X x1, Zh X ∧ i0 = x1 ⋆ X ∧ i1 = X ⋆ i0 :=
  (inv_trk hX k (inv_start hX hj hL)).2.2.2 rfl hs i0 i1 h0 h1

/-- The next step: the node formed is `X (x₁ X) y` (`Z`-headed) and the copy of `y` lands right after `X`. -/
theorem first_touch_next {u u₁ x1 X y : Tm} {R : List Tm} (hs : thdS u = true)
    (hu : targs u = (x1 ⋆ X) :: (X ⋆ (x1 ⋆ X)) :: y :: R) (h : tstep u = some u₁) :
    targs u₁ = targs x1 ++ X :: y :: (X ⋆ (x1 ⋆ X) ⋆ y) :: R := by
  rw [(step_items hs hu h).2]; simp [targs]

/-- **For the passenger.**  `t` with at least two items: `t Z e` has `e` at index `|targs t| + 1 ≥ 3` right after
`Z`.  When the ORIGINAL passenger (tracked, unconsumed) first reaches index 2 of an `S`-headed term, the first item
is `Z`-headed, or the first two items are `x₁ X`, `X (x₁ X)` with `X` `Z`-headed. -/
theorem passenger_first_touch {t u : Tm} (h2 : 2 ≤ (targs t).length)
    (k : Trk (ton t [Z, e]) ((targs t).length + 1) u 2) (hs : thdS u = true) {i0 i1 : Tm}
    (h0 : (targs u)[0]? = some i0) (h1 : (targs u)[1]? = some i1) :
    Zh i0 ∨ ∃ X x1, Zh X ∧ i0 = x1 ⋆ X ∧ i1 = X ⋆ i0 :=
  first_touch (X0 := Z) rfl (by omega) (by rw [targs_ton]; simp) k hs h0 h1

/-- **The L* test configuration of P2-D2 §5 is not reachable with the original passenger.**  No tracked run of
`t Z e` puts the passenger at index 3 of `S [S, S Z, S, e, …]`. -/
theorem lstar_config_unreached {t u : Tm} {j' : Nat} {r : List Tm} (h2 : 2 ≤ (targs t).length)
    (k : Trk (ton t [Z, e]) ((targs t).length + 1) u j') (hj : j' = 3) (hs : thdS u = true)
    (hu : targs u = .S :: (.S ⋆ Z) :: .S :: e :: r) : False := by
  subst hj
  have hI := inv_trk (X0 := Z) rfl k (inv_start rfl (by omega) (by rw [targs_ton]; simp))
  have := (hI.2.2.1 rfl hs .S (.S ⋆ Z) .S (by rw [hu]; rfl) (by rw [hu]; rfl) (by rw [hu]; rfl)).1 0 rfl
  rcases this with h | h <;> cases h

/-- The top-level `D'(Z) e` and `DEC Z e` configurations are not reached with the original passenger at index 2
(compare `TwinLaw.frozen_run`, which covers every occurrence of `e`). -/
theorem sz_config_unreached {t u p : Tm} {r : List Tm} (h2 : 2 ≤ (targs t).length)
    (k : Trk (ton t [Z, e]) ((targs t).length + 1) u 2) (hs : thdS u = true) (hp : thd p = .S)
    (hu : targs u = p :: (.S ⋆ Z) :: e :: r) : False := by
  rcases passenger_first_touch h2 k hs (by rw [hu]; rfl) (by rw [hu]; rfl) with h | ⟨X, x1, hX, -, h1⟩
  · unfold Zh at h; rw [hp] at h; cases h
  · injection h1 with h3 _; subst h3; cases hX


/-- `DEC Z e …` with the original passenger (`TwinLaw.D1 = S S (S S)` is `S`-headed). -/
theorem dec_unreached {t u : Tm} {r : List Tm} (h2 : 2 ≤ (targs t).length)
    (k : Trk (ton t [Z, e]) ((targs t).length + 1) u 2) (hs : thdS u = true)
    (hu : targs u = D1 :: (.S ⋆ Z) :: e :: r) : False :=
  sz_config_unreached h2 k hs rfl hu

/-- `D'(Z) e …` with the original passenger (`TwinLaw.P' = S (S (S S)) Z` is `S`-headed). -/
theorem dprime_unreached {t u : Tm} {r : List Tm} (h2 : 2 ≤ (targs t).length)
    (k : Trk (ton t [Z, e]) ((targs t).length + 1) u 2) (hs : thdS u = true)
    (hu : targs u = P' :: (.S ⋆ Z) :: e :: r) : False :=
  sz_config_unreached h2 k hs rfl hu

end PassengerTouch
