import Ski.RestTidy
import Ski.LeakReach
open Term

/-!
# LeakDescent: no run reaches a LEAK when the free items are variables (Goal J residue, open sentence (a))

SETTING (as `BadWindow`, `LeakReach`).  The open head run (`S` rule only) from `S y (x d) A1 A2 R…`; FREE items
`F = A2 :: R`; a LEAK is a window `S p q c` with `p` signed (carrying `x d`) and `q`, `c ∈ F` literally.

RESULT (proved; class: every free item is a VARIABLE `x v` with `v ≠ d` and `x v` absent from `y` and `A1`).
`no_leak`: no time of the run is a leak.  `law2_and_lawAt`: hence (with `y`, `A1` free of `x d`) `SecondArg.Law2`
and `NonDriverHead.LawAt` at every rest position, under the `x v` hypotheses of
`RestTidy.law2_and_lawAt_of_noLeak`.  Nothing is assumed on `y`, `A1` beyond freeness; the free variables need NOT
be distinct.

THE DESCENT, AS AN INVARIANT (`Inv`, `Front`; induction on time, `inv_run`).  The regress of the `LeakReach` hand
analysis ("each route needs an earlier, larger configuration of the same kind") closes once three facts about
the FRONT `G ++ [b]` of `UntouchedSuffix.Split` are carried together (`rl` = rightmost leaf; free-ended = `rl ∈ F`):
* (P) PAIR CONDITION, in the front and in every `S`-headed spine inside a front item (`Good`, `Adj`, `C`): an
  argument whose rightmost leaf is free is followed by an APPLICATION with the same rightmost leaf.  A leak
  (`q`, `c` bare, adjacent in the front by `leak_in_front`) violates it.  A step creates only the junctions
  `(last arg of a0, a2)` and `(last arg of a1, a2)`; the second is the old pair `(a1, a2)`, the first follows from the
  old pairs `(a0, a1)`, `(a1, a2)` (`pair_step`).  The only other new junction is at a TOUCH, `(last arg of a, c)`.
* (T) the item before the last has the LAST item's rightmost leaf (true at time 1, `rl N = rl A1`, and kept).
* (i)–(iii) THE TOUCH CLAUSES: once the last item is free-ended (after the first touch), a front `[a, b]` has
  `thd a ≠ S` (iii), so the touch `S a b c → a c (b c)` ends the run; a front `[z, Q]` with `z` unsigned and
  not free-ended has `thd Q ≠ S`, `thd b ≠ S` (ii), which feeds (iii) through the two-item birth
  `S S Q a → S a (Q a)`; (i) feeds (ii) through the touch.  The deep step that could break (ii) needs, by (T),
  a non-free-ended last item.
Before the first touch no front item mentions a free variable (base case `inv_one`); so the touch junction is (prose; formally only at time 1, `inv_one`)
clean exactly when the touch is productive.  Corollary of the clauses (prose): after the first touch every
later touch ends the run.

NOT CLAIMED.  KCERT REACH (Wizard's analysis, not a theorem here): every rest item must read to a variable, so for a NonDeg target slot rdAt = 0 is forced and the yield is wrAt = 0 — a slot read with 0 layers is written with 0 layers; slots read with ≥ 1 layer (application read forms) are not covered.  Free items that are applications, or variables occurring in `y` or `A1` (literal coincidences
are not handled); anything about the `x v` hypotheses of `RestTidy` beyond what is stated there; census classes,
non-driver-headed templates (open item (iii) of `RestTidy`), or universality.  No search was run.
-/

namespace LeakDescent
open StallLaw (Tm trun tstep thdS ton targs thd thd_ton targs_ton)
open OrbitImage.VarLaw (occ occ_app)
open OrbitImage.OrbitCouple (thdS_ton trun_add)
open TwinLaw (step_items step_three eq_ton)
open FirstArrival (thd_S)
open SecondArg (startT)
open UntouchedSuffix (Split trun_one free_targs drop_succ_eq)
open BadWindow (Leak LeakAt)

local infixl:100 " ⋆ " => Tm.app

/-! ## Rightmost leaves and the pair condition -/

/-- The RIGHTMOST LEAF of a term. -/
def rl : Tm → Tm
  | .app _ a => rl a
  | t => t

/-- The term is an application. -/
def isApp : Tm → Bool
  | .app _ _ => true
  | _ => false

/-- The PAIR CONDITION on consecutive arguments `x y`: if the rightmost leaf of `x` is a free item, then `y` is an
application with the same rightmost leaf (in particular `y` is not a bare free item). -/
def C (F : List Tm) (x y : Tm) : Prop := rl x ∈ F → isApp y = true ∧ rl y = rl x

/-- Every two consecutive items of the list satisfy the pair condition. -/
def Adj (F : List Tm) : List Tm → Prop
  | x :: y :: l => C F x y ∧ Adj F (y :: l)
  | _ => True

/-- `Good F x`: every `S`-headed spine inside `x` (including `x`'s own) has its arguments in pair condition. -/
def Good (F : List Tm) : Tm → Prop
  | .app f a => (thdS f = true → Adj F (targs f ++ [a])) ∧ Good F f ∧ Good F a
  | _ => True

/-- An unsigned item whose rightmost leaf is not free. -/
def Z (d : Nat) (F : List Tm) (z : Tm) : Prop := occ d z = false ∧ rl z ∉ F

theorem C_congr {F : List Tm} {x x' y : Tm} (e : rl x = rl x') (h : C F x y) : C F x' y := by
  intro hx
  rw [← e] at hx ⊢
  exact h hx

theorem adj_cons_congr {F : List Tm} {x x' : Tm} {l : List Tm} (e : rl x = rl x') (h : Adj F (x :: l)) :
    Adj F (x' :: l) := by
  cases l with
  | nil => trivial
  | cons y l => exact ⟨C_congr e h.1, h.2⟩

theorem adj_tail {F : List Tm} {x : Tm} : ∀ {l : List Tm}, Adj F (x :: l) → Adj F l
  | [], _ => trivial
  | _ :: _, h => h.2

theorem adj_append {F : List Tm} : ∀ (l : List Tm) {m : List Tm}, Adj F l → Adj F m →
    (∀ x y, l.getLast? = some x → m.head? = some y → C F x y) → Adj F (l ++ m)
  | [], _, _, hm, _ => hm
  | [x], m, _, hm, hj => by
    cases m with
    | nil => trivial
    | cons y m => exact ⟨hj x y rfl rfl, hm⟩
  | x :: x' :: l, m, hl, hm, hj => by
    refine ⟨hl.1, ?_⟩
    have := adj_append (x' :: l) hl.2 hm (fun a b ha hb => hj a b (by
      rw [List.getLast?_cons_cons]; exact ha) hb)
    simpa using this

theorem adj_of_nonFR {F : List Tm} : ∀ {l : List Tm}, (∀ z ∈ l, rl z ∉ F) → Adj F l
  | [], _ => trivial
  | [_], _ => trivial
  | x :: y :: l, h => ⟨fun hx => absurd hx (h x (by simp)),
      adj_of_nonFR (fun z hz => h z (List.mem_cons_of_mem _ hz))⟩

/-- The last argument of a spine has the spine's rightmost leaf. -/
theorem rl_last_targs : ∀ {x z : Tm}, (targs x).getLast? = some z → rl z = rl x
  | .app f a, z, h => by
    simp only [targs, List.getLast?_append, List.getLast?_singleton, Option.some_or] at h
    cases h; rfl
  | .S, _, h => by cases h
  | .K, _, h => by cases h
  | .I, _, h => by cases h
  | .x _, _, h => by cases h

theorem good_targs {F : List Tm} : ∀ {x : Tm}, Good F x → ∀ z ∈ targs x, Good F z
  | .app f a, h, z, hz => by
    simp only [targs, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact good_targs h.2.1 z hz
    · exact h.2.2
  | .S, _, _, hz => by cases hz
  | .K, _, _, hz => by cases hz
  | .I, _, _, hz => by cases hz
  | .x _, _, _, hz => by cases hz

theorem adj_targs {F : List Tm} : ∀ {x : Tm}, Good F x → thdS x = true → Adj F (targs x)
  | .app _ _, h, hs => h.1 hs
  | .S, _, _ => trivial
  | .K, _, hs => by cases hs
  | .I, _, hs => by cases hs
  | .x _, _, hs => by cases hs

/-- **Wrapping keeps `Good`**: `x1 ⋆ x2` is good when both are and `x1, x2` satisfy the pair condition. -/
theorem good_wrap {F : List Tm} {x1 x2 : Tm} (h1 : Good F x1) (h2 : Good F x2) (hc : C F x1 x2) :
    Good F (x1 ⋆ x2) := by
  refine ⟨fun hs => adj_append _ (adj_targs h1 hs) trivial ?_, h1, h2⟩
  intro x y hx hy
  cases hy
  exact C_congr (rl_last_targs hx).symm hc

theorem thd_ne_S_of_var {v : Nat} : thd (.x v) ≠ .S := by intro e; cases e

theorem thdS_of_thd : ∀ {x : Tm}, thd x = .S → thdS x = true
  | .app f _, h => thdS_of_thd (x := f) h
  | .S, _ => rfl
  | .K, h => by cases h
  | .I, h => by cases h
  | .x _, h => by cases h

/-- A spine with head `S` and exactly one argument `z` is `S ⋆ z`. -/
theorem eq_S_app {x z : Tm} (hh : thd x = .S) (ha : targs x = [z]) : x = .S ⋆ z := by
  have e := eq_ton x
  rw [hh, ha] at e
  exact e

theorem snoc_eq_one {l : List Tm} {x a : Tm} (h : l ++ [x] = [a]) : l = [] ∧ x = a := by
  rcases l with _ | ⟨u, _ | ⟨w, l⟩⟩ <;> simp_all

theorem snoc_eq_two {l : List Tm} {x z Q : Tm} (h : l ++ [x] = [z, Q]) : l = [z] ∧ x = Q := by
  rcases l with _ | ⟨u, _ | ⟨w, _ | ⟨w', l⟩⟩⟩ <;> simp_all

/-! ## The front invariant -/

/-- `Front d F G b`: conditions on the front `G ++ [b]` of a split term.
(P) every front item is `Good` and the front is in pair condition;
(T) the item before the last has the last item's rightmost leaf;
(i) a one-item `G = [a]` with `a` unsigned and not free-ended has `thd b ≠ S`;
(ii) when `b` is free-ended, a two-item `G = [z, Q]` with `z` as in (i) has `thd Q ≠ S` and `thd b ≠ S`;
(iii) when `b` is free-ended, a one-item `G = [a]` has `thd a ≠ S` (so the next touch ends the run). -/
def Front (d : Nat) (F : List Tm) (G : List Tm) (b : Tm) : Prop :=
  (∀ x ∈ G ++ [b], Good F x) ∧ Adj F (G ++ [b]) ∧
  (∀ g, G.getLast? = some g → rl g = rl b) ∧
  (∀ a, G = [a] → Z d F a → thd b ≠ .S) ∧
  (rl b ∈ F → ∀ z Q, G = [z, Q] → Z d F z → thd Q ≠ .S ∧ thd b ≠ .S) ∧
  (rl b ∈ F → ∀ a, G = [a] → thd a ≠ .S)

/-- The invariant on a term of the run: some `Split` of it has a `Front`. -/
def Inv (d : Nat) (A2 : Tm) (R : List Tm) (t : Tm) : Prop :=
  ∃ n G b, Split d A2 R n G b t ∧ Front d (A2 :: R) G b

/-- **One non-touch step keeps (P)**: the front `x0 :: x1 :: x2 :: M` becomes `targs x0 ++ x2 :: (x1 ⋆ x2) :: M`. -/
theorem pair_step {F : List Tm} {x0 x1 x2 : Tm} {M : List Tm} (hg : ∀ x ∈ x0 :: x1 :: x2 :: M, Good F x)
    (ha : Adj F (x0 :: x1 :: x2 :: M)) (hs : thdS x0 = true) :
    (∀ x ∈ targs x0 ++ x2 :: (x1 ⋆ x2) :: M, Good F x) ∧ Adj F (targs x0 ++ x2 :: (x1 ⋆ x2) :: M) := by
  have g0 := hg x0 (by simp)
  have g1 := hg x1 (by simp)
  have g2 := hg x2 (by simp)
  obtain ⟨c01, c12, a2M⟩ := ha
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | rfl | hx
    · exact good_targs g0 x hx
    · exact g2
    · exact good_wrap g1 g2 c12
    · exact hg x (by simp [hx])
  · refine adj_append _ (adj_targs g0 hs) ⟨fun _ => ⟨rfl, rfl⟩, adj_cons_congr (x := x2) rfl a2M⟩ ?_
    intro x y hx hy
    cases hy
    intro hxF
    have e := rl_last_targs hx
    rw [e] at hxF
    obtain ⟨_, e1⟩ := c01 hxF
    obtain ⟨h2, e2⟩ := c12 (by rw [e1]; exact hxF)
    exact ⟨h2, e2.trans (e1.trans e.symm)⟩

/-! ## One step keeps the front invariant (three cases: touch, wrap of the last item, deep) -/

theorem S_notin {F : List Tm} (hV : ∀ f ∈ F, ∃ v, f = .x v) : Tm.S ∉ F := by
  intro h
  obtain ⟨v, e⟩ := hV _ h
  cases e

/-- **The touch** `S a0 b c → a0 c (b c)` (front `[a0, b]`, `c` the first untouched item), when the new head is
`S`: by (iii) and (T) neither `b` nor `a0` is free-ended, so the bare copy `c` lands after a clean item. -/
theorem front_touch {d : Nat} {F : List Tm} (hV : ∀ f ∈ F, ∃ v, f = .x v) {a0 b c : Tm} (hc : c ∈ F)
    (hS0 : thd a0 = .S) (hFr : Front d F [a0] b) : Front d F (targs a0 ++ [c]) (b ⋆ c) := by
  obtain ⟨hg, ha, hT, h1, h2, h3⟩ := hFr
  obtain ⟨v, rfl⟩ := hV c hc
  have FRb : rl b ∉ F := fun hf => h3 hf a0 rfl hS0
  have FRa : rl a0 ∉ F := by rw [hT a0 rfl]; exact FRb
  have g0 := hg a0 (by simp)
  have gb := hg b (by simp)
  have hs0 := thdS_of_thd hS0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | rfl
    · exact good_targs g0 x hx
    · trivial
    · exact good_wrap gb trivial (fun hf => absurd hf FRb)
  · simp only [List.append_assoc, List.singleton_append]
    refine adj_append _ (adj_targs g0 hs0) ⟨fun _ => ⟨rfl, rfl⟩, trivial⟩ ?_
    intro x y hx hy
    cases hy
    intro hf
    rw [rl_last_targs hx] at hf
    exact absurd hf FRa
  · intro g hg'
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at hg'
    cases hg'; rfl
  · intro a ha hZ
    obtain ⟨_, rfl⟩ := snoc_eq_one ha
    exact (hZ.2 hc).elim
  · intro _ z Q hzQ hZ
    obtain ⟨hz, rfl⟩ := snoc_eq_two hzQ
    refine ⟨thd_ne_S_of_var, ?_⟩
    have e := eq_S_app hS0 hz
    show thd b ≠ .S
    exact h1 a0 rfl (by rw [e]; exact ⟨by simp [occ, hZ.1], hZ.2⟩)
  · intro _ a ha
    obtain ⟨_, rfl⟩ := snoc_eq_one ha
    exact thd_ne_S_of_var

/-- **The wrap of the last item** `S a0 a1 b → a0 b (a1 b)` (front `[a0, a1, b]`): the new last item is `a1 b`. -/
theorem front_wrap_last {d : Nat} {F : List Tm} (hV : ∀ f ∈ F, ∃ v, f = .x v) {a0 a1 b : Tm}
    (hb : occ d b = true) (hS0 : thd a0 = .S) (hFr : Front d F [a0, a1] b) :
    Front d F (targs a0 ++ [b]) (a1 ⋆ b) := by
  obtain ⟨hg, ha, hT, h1, h2, h3⟩ := hFr
  have hs0 := thdS_of_thd hS0
  obtain ⟨pg, pa⟩ := pair_step (M := []) (fun x hx => hg x (by simpa using hx)) ha hs0
  refine ⟨fun x hx => pg x (by simpa using hx), by simpa using pa, ?_, ?_, ?_, ?_⟩
  · intro g hg'
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at hg'
    cases hg'; rfl
  · intro a ha hZ
    obtain ⟨_, rfl⟩ := snoc_eq_one ha
    rw [hZ.1] at hb; cases hb
  · intro hf z Q hzQ hZ
    obtain ⟨hz, rfl⟩ := snoc_eq_two hzQ
    have e := eq_S_app hS0 hz
    obtain ⟨hq, hb'⟩ := h2 hf (.S ⋆ z) a1 (by rw [e]) ⟨by simp [occ, hZ.1], hZ.2⟩
    exact ⟨hb', hq⟩
  · intro hf a ha
    obtain ⟨hnil, rfl⟩ := snoc_eq_one ha
    have e : a0 = .S := (LeakReach.eq_of_targs_nil hnil).trans hS0
    exact (h2 hf .S a1 (by rw [e]) ⟨rfl, S_notin hV⟩).2

theorem getLast?_append_cons : ∀ (l : List Tm) (x : Tm) (m : List Tm),
    (l ++ x :: m).getLast? = (x :: m).getLast?
  | [], _, _ => rfl
  | [u], x, m => by simp only [List.cons_append, List.nil_append, List.getLast?_cons_cons]
  | u :: w :: l, x, m => by
    simp only [List.cons_append, List.getLast?_cons_cons]
    exact getLast?_append_cons (w :: l) x m

/-- **A deep step** `S a0 a1 a2 … b → a0 a2 (a1 a2) … b` (front `a0 :: a1 :: a2 :: G'' ++ [b]`): `b` stays last. -/
theorem front_deep {d : Nat} {F : List Tm} {a0 a1 a2 b : Tm} {G'' : List Tm} (hS0 : thd a0 = .S)
    (hFr : Front d F (a0 :: a1 :: a2 :: G'') b) : Front d F (targs a0 ++ a2 :: (a1 ⋆ a2) :: G'') b := by
  obtain ⟨hg, ha, hT, _, _, _⟩ := hFr
  have hs0 := thdS_of_thd hS0
  obtain ⟨pg, pa⟩ := pair_step (M := G'' ++ [b]) hg ha hs0
  refine ⟨fun x hx => pg x (by simpa using hx), by simpa using pa, ?_, ?_, ?_, ?_⟩
  · intro g hg'
    cases G'' with
    | nil =>
      simp only [List.getLast?_append, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.some_or] at hg'
      cases hg'
      exact hT a2 rfl
    | cons y l =>
      rw [getLast?_append_cons, List.getLast?_cons_cons,
        List.getLast?_cons_cons] at hg'
      exact hT g (by rw [List.getLast?_cons_cons, List.getLast?_cons_cons, List.getLast?_cons_cons]; exact hg')
  · intro a ha
    have := congrArg List.length ha
    simp at this
    omega
  · intro hf z Q hzQ hZ
    exfalso
    rcases h0 : targs a0 with _ | ⟨u, l⟩
    · rw [h0] at hzQ
      cases G'' with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hzQ
        obtain ⟨rfl, _⟩ := hzQ
        exact hZ.2 (by rw [hT a2 rfl]; exact hf)
      | cons y l => simp at hzQ
    · rw [h0] at hzQ
      have := congrArg List.length hzQ
      simp at this
      omega
  · intro _ a ha
    have := congrArg List.length ha
    simp at this
    omega

/-- **The invariant is kept by every step that lands on an `S`-headed term** (free items variables). -/
theorem inv_step {d : Nat} {A2 : Tm} {R : List Tm} (hV : ∀ f ∈ A2 :: R, ∃ v, f = .x v) {t t' : Tm}
    (hs : thdS t = true) (h : tstep t = some t') (hs' : thdS t' = true) (hI : Inv d A2 R t) :
    Inv d A2 R t' := by
  obtain ⟨n, G, b, ⟨ht, hG, hb⟩, hFr⟩ := hI
  obtain ⟨a0, a1, a2, rest, hu⟩ := step_three hs h
  obtain ⟨e1, e2⟩ := step_items hs hu h
  have hS0 : thd a0 = .S := by rw [← e1]; exact thd_S hs'
  rw [hu] at ht
  rcases G with _ | ⟨g0, _ | ⟨g1, _ | ⟨g2, G''⟩⟩⟩
  · exact absurd rfl hG
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
    obtain ⟨rfl, rfl, hd⟩ := ht
    have hc : a2 ∈ A2 :: R := List.mem_of_mem_drop (by rw [← hd]; exact List.mem_cons_self ..)
    refine ⟨n + 1, targs a0 ++ [a2], a1 ⋆ a2, ⟨?_, by simp, occ_app.2 (Or.inl hb)⟩,
      front_touch hV hc hS0 hFr⟩
    rw [e2, drop_succ_eq _ _ hd.symm]; simp
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
    obtain ⟨rfl, rfl, rfl, hd⟩ := ht
    refine ⟨n, targs a0 ++ [a2], a1 ⋆ a2, ⟨by rw [e2, hd]; simp, by simp, occ_app.2 (Or.inr hb)⟩,
      front_wrap_last hV hb hS0 hFr⟩
  · simp only [List.cons_append, List.cons.injEq] at ht
    obtain ⟨rfl, rfl, rfl, hd⟩ := ht
    exact ⟨n, targs a0 ++ a2 :: (a1 ⋆ a2) :: G'', b, ⟨by rw [e2, hd]; simp, by simp, hb⟩,
      front_deep hS0 hFr⟩

/-! ## The base case (time 1), the run, and no leak -/

theorem occ_rl {v : Nat} : ∀ {x : Tm}, occ v (rl x) = true → occ v x = true
  | .app _ a, h => occ_app.2 (Or.inr (occ_rl (x := a) h))
  | .S, h => h
  | .K, h => h
  | .I, h => h
  | .x _, h => h

/-- A term free of every free variable is not free-ended. -/
theorem nonFR_of_free {F : List Tm} (hV : ∀ f ∈ F, ∃ v, f = .x v) {x : Tm}
    (hx : ∀ v, Tm.x v ∈ F → occ v x = false) : rl x ∉ F := by
  intro h
  obtain ⟨v, e⟩ := hV _ h
  have h' := occ_rl (v := v) (x := x) (by rw [e]; simp [occ])
  rw [hx v (e ▸ h)] at h'
  cases h'

/-- A term free of every free variable is `Good`. -/
theorem good_of_free {F : List Tm} (hV : ∀ f ∈ F, ∃ v, f = .x v) :
    ∀ {x : Tm}, (∀ v, Tm.x v ∈ F → occ v x = false) → Good F x
  | .app f a, hx => by
    have hf : ∀ v, Tm.x v ∈ F → occ v f = false := fun v hv => by
      have := hx v hv; simp only [occ, Bool.or_eq_false_iff] at this; exact this.1
    have ha : ∀ v, Tm.x v ∈ F → occ v a = false := fun v hv => by
      have := hx v hv; simp only [occ, Bool.or_eq_false_iff] at this; exact this.2
    refine ⟨fun _ => adj_of_nonFR fun z hz => nonFR_of_free hV fun v hv => ?_, good_of_free hV hf,
      good_of_free hV ha⟩
    exact free_targs (a := f ⋆ a) (hx v hv) z hz
  | .S, _ => trivial
  | .K, _ => trivial
  | .I, _ => trivial
  | .x _, _ => trivial

/-- **Base case**: after the first step, `y A1 N A2 R…` (`N = x d A1`) has the invariant, with front
`targs y ++ [A1, N]`, when the free items are variables `x v`, `v ≠ d`, absent from `y` and `A1`. -/
theorem inv_one {d : Nat} {y A1 A2 : Tm} {R : List Tm}
    (hFv : ∀ f ∈ A2 :: R, ∃ v, f = .x v ∧ v ≠ d ∧ occ v y = false ∧ occ v A1 = false) :
    Inv d A2 R (ton (y ⋆ A1 ⋆ (.x d ⋆ A1)) (A2 :: R)) := by
  have hV : ∀ f ∈ A2 :: R, ∃ v, f = .x v := fun f hf => (hFv f hf).imp fun _ h => h.1
  have hvar : ∀ v, Tm.x v ∈ A2 :: R → v ≠ d ∧ occ v y = false ∧ occ v A1 = false := fun v hv => by
    obtain ⟨w, e, h⟩ := hFv _ hv
    cases e; exact h
  have hA : rl A1 ∉ A2 :: R := nonFR_of_free hV fun v hv => (hvar v hv).2.2
  refine ⟨0, targs y ++ [A1], .x d ⋆ A1, ⟨by rw [targs_ton]; simp [targs], by simp, by simp [occ]⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 3
  · intro _ _ _ e; cases e
  · intro h; exact absurd h hA
  · intro h; exact absurd h hA
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    refine good_of_free hV fun v hv => ?_
    obtain ⟨hd, hy, h1⟩ := hvar v hv
    rcases hx with (hx | rfl) | rfl
    · exact free_targs hy x hx
    · exact h1
    · simp only [occ, h1, Bool.or_false, decide_eq_false_iff_not]; exact fun e => hd e.symm
  · refine adj_of_nonFR fun z hz => nonFR_of_free hV fun v hv => ?_
    obtain ⟨hd, hy, h1⟩ := hvar v hv
    simp only [List.mem_append, List.mem_singleton] at hz
    rcases hz with (hz | rfl) | rfl
    · exact free_targs hy z hz
    · exact h1
    · simp only [occ, h1, Bool.or_false, decide_eq_false_iff_not]; exact fun e => hd e.symm
  · intro g hg
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at hg
    cases hg; rfl

/-- **Along the run every `S`-headed term has the invariant** (induction on time). -/
theorem inv_run {d : Nat} {A2 : Tm} {R : List Tm} (hV : ∀ f ∈ A2 :: R, ∃ v, f = .x v) {t0 : Tm}
    (h0 : Inv d A2 R t0) : ∀ {L : Nat} {t : Tm}, trun L t0 = some t → thdS t = true → Inv d A2 R t
  | 0, t, h, _ => by
    simp only [trun, Option.some.injEq] at h
    subst h; exact h0
  | L + 1, t, h, hs' => by
    rw [trun_add 1 L t0] at h
    cases hL : trun L t0 with
    | none => rw [hL] at h; cases h
    | some u =>
      rw [hL, Option.bind_some, trun_one] at h
      cases hs : thdS u with
      | false => rw [hs, if_neg Bool.false_ne_true] at h; cases h
      | true =>
        rw [hs, if_pos rfl] at h
        exact inv_step hV hs h hs' (inv_run hV h0 hL hs)

/-- **No leak, ever** (free items variables `x v`, `v ≠ d`, absent from `y` and `A1`; nothing else on `y`,
`A1`, and the free items need not be distinct).  At time 0 the window is `S y (x d) A1` and `x d` is not
free; at every later `S`-headed time the invariant holds, a leak's `q`, `c` are adjacent front items
(`LeakReach.leak_in_front`), and the pair condition forbids a bare free item after a bare free item. -/
theorem no_leak {d : Nat} {y A1 A2 : Tm} {R : List Tm}
    (hFv : ∀ f ∈ A2 :: R, ∃ v, f = .x v ∧ v ≠ d ∧ occ v y = false ∧ occ v A1 = false) :
    ∀ s, ¬ LeakAt d (A2 :: R) (startT d y A1 A2 R) s := by
  have hV : ∀ f ∈ A2 :: R, ∃ v, f = .x v := fun f hf => (hFv f hf).imp fun _ h => h.1
  have hF : ∀ f ∈ A2 :: R, occ d f = false := fun f hf => by
    obtain ⟨v, rfl, hv, _⟩ := hFv f hf
    simp only [occ, decide_eq_false_iff_not]; exact hv
  intro s ⟨p, q, c, R', hst, hp, hq, hc⟩
  cases s with
  | zero =>
    simp only [trun, Option.some.injEq] at hst
    have e := congrArg targs hst
    unfold startT at e
    simp only [targs_ton, targs, List.nil_append, List.cons_append, List.cons.injEq] at e
    obtain ⟨v, e', hv, _⟩ := hFv q hq
    rw [← e.2.1] at e'
    cases e'; exact hv rfl
  | succ L =>
    rw [LawTwo.trun_succ_start] at hst
    obtain ⟨n, G, b, hS, hFr⟩ := inv_run hV (inv_one hFv) hst (by rw [thdS_ton]; rfl)
    have ht : targs (ton .S (p :: q :: c :: R')) = p :: q :: c :: R' := by rw [targs_ton]; rfl
    obtain ⟨G', rfl⟩ := LeakReach.leak_in_front hF hS ht ⟨hp, hq, hc⟩
    obtain ⟨v, rfl⟩ := hV q hq
    obtain ⟨w, rfl⟩ := hV c hc
    have := (hFr.2.1.2.1 hq).1
    cases this

/-- **`Law2` and `LawAt` at every rest position** (open sentences (a) and (b) for this class): free items
variables `x v`, `v ≠ d`, absent from `y` and `A1`; `y`, `A1` free of `x d`.  (The hypotheses on `x v` of
`RestTidy.law2_and_lawAt_of_noLeak` remain as stated there.) -/
theorem law2_and_lawAt {d : Nat} {y A1 A2 : Tm} {R : List Tm} (hy : occ d y = false) (h1 : occ d A1 = false)
    (hFv : ∀ f ∈ A2 :: R, ∃ v, f = .x v ∧ v ≠ d ∧ occ v y = false ∧ occ v A1 = false) :
    (∀ v, (∀ r ∈ R, occ v r = false) → SecondArg.Law2 d v y A1 A2 R) ∧
    (∀ v m, (∀ r ∈ A2 :: R, r = (A2 :: R).getD m .S ∨ occ v r = false) →
      NonDriverHead.LawAt d v m y A1 A2 R) := by
  have hF : ∀ f ∈ A2 :: R, occ d f = false := fun f hf => by
    obtain ⟨v, rfl, hv, _⟩ := hFv f hf
    simp only [occ, decide_eq_false_iff_not]; exact hv
  exact RestTidy.law2_and_lawAt_of_noLeak hy h1 (hF A2 (List.mem_cons_self ..))
    (fun r hr => hF r (List.mem_cons_of_mem _ hr)) (no_leak hFv)

end LeakDescent
