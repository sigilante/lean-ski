import Ski.SecondArg
import Ski.Arrival
open Term

/-!
# UntouchedSuffix: the front of a class-W run, its signed last item, and the first touch of a rest item

SETTING (class W, `Arrival`).  The open head run (`StallLaw.trun`, `S` rule only) from `S y (x d) A1 A2 R…`
with `y` and `A1` free of the slot variable `v` (freedom from `x d` is NOT needed).  After one step the term is `y A1 N A2 R…` with
`N = x d A1` the driver node.  Call the template items `A2 :: R` the REST.  At any later time the arguments of
the term split as a FRONT `G ++ [b]` followed by the UNTOUCHED suffix `(A2 :: R).drop n`: the rest items from
the `n`-th on are still there, unchanged, in order (`Front`).

THE LAW (the Wizard's speculation of 2026-12-17, PROVED (invariant `Split`, a def): `split_step`, `first_touch`, `front_trun`,
`front_start_run`).  Along the run (i) the front has at least two items (`G ≠ []`), so the step never consumes
two untouched items at once: a rest item is first touched only as the THIRD argument of the step (no "carry");
(ii) the LAST front item `b` carries `x d` (the third component of `Split`, kept by `split_step`); (iii) the
first touch of the rest item `c = A_{n+2}` is the FUSION `S a b c → a c (b c)` with `[a, b]` the whole front: a
BARE copy of `c` at position `|targs a|` and the WRAP `b ⋆ c`, whose wrapper is the previous last front item and
carries `x d` (`first_touch`; the history clause of `front_trun` records this for EVERY touched rest item
`A_{m+2}`, `m < n`, with the items after it still untouched at that moment); (iv) while nothing is touched
(`n = 0`) the front is free of `v` (the second clause of `front_trun`).

CONSEQUENCES.  `arrival_cases`: at every arrival `x d A1' B2 R'…` of the run from `S y (x d) A1 A2 R…`, either
`B2` is free of `v` (and the untouched rest `A2 :: R` is a suffix of the arguments: the arrival came BEFORE any
touch), or `A2` was touched at an earlier step `s` by a fusion whose wrapper carries `x d`.  So `SecondArg.Law2`
can fail only after the touch, through an `x d`-free item at position 2 (prose reduction, not mechanized).  `rest_touched_block`: in a phase
of a `KCert` that passes its block test, with template `x drv a1 a2 rest…`, driver context `u ↦ S y u`, a
non-degenerate slot `j ≠ drv` occurring in `a2` and in neither `y` nor `a1`, the read item `A2 = subst sr a2` IS
touched before the block end (the written item at position 2 carries `x j`, so the end is not before the touch),
by a fusion `S a b A2 → a A2 (b A2)` with `b` carrying `x drv`.

WHAT THE LAW DOES NOT GIVE (the obstacle, exhibited).  "Signed or bare" for EVERY item is FALSE: an `x d`-free
wrap `q ⋆ A2` of a bare copy by a piece `q` of the head item arises as soon as the head item has two arguments
(`y = S`, `A1 = S (S S) S`, `A2 = x 2`: after three steps the item `S x2` carries `x 2`, is not `x 2`, and is free
of `x 0`; `unsigned_item`; this run then stalls at `x 2`, `unsigned_stalls`).  `Law2` for `A2` (and the law for
`A_i`, `i ≥ 3`) therefore reduces to: no such `x d`-free compound stands at position 2 when a bare `N` stands at
position 0, nor at position 2 when a bare `N` stands at position 1 and the wrap `N ⋆ _` is later torn.  Not
settled here, by hand or otherwise: no counterexample to `Law2` was built (none is claimed impossible).

INSTANCES (kernel).  The `SecondArg` counterexample `y = S (S S)`, `A1 = S` (front `[S N, N (S N)]` at the
fusion, wrapper `N (S N)` signed, `B2 = N (S N) x2` IS the wrap); the Z-absorber hit `y = S S` (the fusion is
the arrival, `B2 = A2` frozen); `y = S (S S) (S S)` (two arguments; arrival at step 6 before any touch, `B2 =
S (S S S) N` signed and free of `x 2`); `c15`'s block (`y = S`: fusion at step 1 (`TouchAt … 1`) by `b = N`); `c21`'s phase 0
(`y = S (S S S)`: arrival at step 4 with `Z` untouched).

NOT CLAIMED.  Nothing about `Law2` in general, about conservation of any rest slot, about census classes or
universality.  Everything is for `S`-only runs with the driver at the head (class W; `y` and `A1` need only be
free of `v`, with `d ≠ v`: `y` closed is not needed, nor freedom from `x d`).
-/

namespace UntouchedSuffix
open StallLaw (Tm trun tstep thdS ton targs thd thd_ton targs_ton ton_x_inj)
open MultiCounter
open RoundCert (subst fill)
open MultiCert (itrT)
open OrbitImage (NonDeg)
open OrbitImage.VarLaw (occ occ_app occ_subst occ_subst_of occ_itrT occ_itrT_inv)
open OrbitImage.OrbitCouple (sr sw thdS_ton tstep_ton trun_add ton_append subst_eq_occ)
open TwinLaw (step_items step_three eq_ton)
open FirstArrival (thd_S)
open Arrival (occ_of_mem_targs)
open SecondArg (startT)

local infixl:100 " ⋆ " => Tm.app

/-! ## Lists free of a variable -/

/-- Every item of the list is free of `x v`. -/
def Free (v : Nat) (L : List Tm) : Prop := ∀ f ∈ L, occ v f = false

theorem free_nil (v : Nat) : Free v [] := fun _ h => by cases h
theorem free_cons {v : Nat} {a : Tm} {L : List Tm} (ha : occ v a = false) (hL : Free v L) : Free v (a :: L) :=
  fun f hf => by
    rcases List.mem_cons.1 hf with e | h
    · subst e; exact ha
    · exact hL f h
theorem free_append {v : Nat} {L M : List Tm} (hL : Free v L) (hM : Free v M) : Free v (L ++ M) :=
  fun f hf => by
    rcases List.mem_append.1 hf with h | h
    · exact hL f h
    · exact hM f h
theorem free_cons_head {v : Nat} {a : Tm} {L : List Tm} (h : Free v (a :: L)) : occ v a = false :=
  h a (List.mem_cons_self ..)
theorem free_cons_tail {v : Nat} {a : Tm} {L : List Tm} (h : Free v (a :: L)) : Free v L :=
  fun f hf => h f (List.mem_cons_of_mem a hf)
theorem free_append_left {v : Nat} {L M : List Tm} (h : Free v (L ++ M)) : Free v L :=
  fun f hf => h f (List.mem_append.2 (Or.inl hf))
theorem free_append_right {v : Nat} {L M : List Tm} (h : Free v (L ++ M)) : Free v M :=
  fun f hf => h f (List.mem_append.2 (Or.inr hf))
/-- The arguments of a term free of `x v` are free of `x v`. -/
theorem free_targs {v : Nat} {a : Tm} (ha : occ v a = false) : Free v (targs a) := fun f hf => by
  cases h : occ v f with
  | false => rfl
  | true => rw [occ_of_mem_targs v a f hf h] at ha; cases ha
theorem occ_app_false {v : Nat} {f a : Tm} (hf : occ v f = false) (ha : occ v a = false) :
    occ v (f ⋆ a) = false := by
  show (occ v f || occ v a) = false
  rw [hf, ha]; rfl

/-- Dropping one more item. -/
theorem drop_succ_eq : ∀ (U : List Tm) (n : Nat) {c : Tm} {R : List Tm}, U.drop n = c :: R → U.drop (n + 1) = R
  | [], n, _, _, h => by rw [List.drop_nil] at h; cases h
  | _ :: U, 0, _, _, h => by
    simp only [List.drop_zero] at h
    cases h; rfl
  | _ :: U, n + 1, _, _, h => drop_succ_eq U n h

/-- A list ending in a cons is not empty. -/
theorem append_cons_ne_nil (l : List Tm) (a : Tm) (m : List Tm) : l ++ a :: m ≠ [] := by
  cases l <;> intro e <;> cases e

/-! ## The front and the untouched suffix -/

/-- `Split d A2 R n G b t`: the arguments of `t` are `G ++ b :: (A2 :: R).drop n`: a FRONT `G ++ [b]` of at
least two items whose last item `b` carries `x d`, then the UNTOUCHED rest items from the `n`-th on. -/
def Split (d : Nat) (A2 : Tm) (R : List Tm) (n : Nat) (G : List Tm) (b t : Tm) : Prop :=
  targs t = G ++ b :: (A2 :: R).drop n ∧ G ≠ [] ∧ occ d b = true

/-- `TouchAt d t0 s a b c R'`: at time `s` of the run from `t0` the term is `S a b c R'…` (front exactly `[a, b]`,
`b` carrying `x d`) and the next term is the fusion `a c (b c) R'…`: a bare copy of `c` handed to `a`, and the
wrap `b ⋆ c`. -/
def TouchAt (d : Nat) (t0 : Tm) (s : Nat) (a b c : Tm) (R' : List Tm) : Prop :=
  trun s t0 = some (ton .S (a :: b :: c :: R')) ∧ occ d b = true ∧
    trun (s + 1) t0 = some (ton a (c :: (b ⋆ c) :: R'))

theorem trun_one (u : Tm) : trun 1 u = if thdS u then tstep u else none := by
  show (if thdS u then (tstep u).bind (trun 0) else none) = _
  cases tstep u <;> rfl

/-- **One step on a split term.**  Either the step stays inside the front (same `n`; every item of the new
front is a piece of an old front item, so freeness of a variable is inherited), or the front is exactly `[a, b]`,
the third argument is the first untouched item `c`, and the step is the FUSION `S a b c → a c (b c)`: the new
front is `targs a ++ [c, b ⋆ c]`, whose last item `b ⋆ c` carries `x d` because `b` does (`first_touch`). -/
theorem split_step {d : Nat} {A2 : Tm} {R : List Tm} {n : Nat} {G : List Tm} {b t t' : Tm}
    (hs : thdS t = true) (h : tstep t = some t') (hS : Split d A2 R n G b t) :
    (∃ G' b', Split d A2 R n G' b' t' ∧ ∀ v, Free v (G ++ [b]) → Free v (G' ++ [b'])) ∨
    (∃ a c R', G = [a] ∧ (A2 :: R).drop n = c :: R' ∧ t = ton .S (a :: b :: c :: R') ∧
      t' = ton a (c :: (b ⋆ c) :: R') ∧ Split d A2 R (n + 1) (targs a ++ [c]) (b ⋆ c) t') := by
  obtain ⟨ht, hG, hb⟩ := hS
  rcases G with _ | ⟨a, _ | ⟨b', G''⟩⟩
  · exact absurd rfl hG
  · right
    obtain ⟨a', b'', c, R', ht'⟩ := step_three hs h
    rw [ht] at ht'
    have hd : (A2 :: R).drop n = c :: R' := (List.cons.inj (List.cons.inj ht').2).2
    rw [hd] at ht
    obtain ⟨h1, h2⟩ := step_items hs ht h
    have et : t = ton .S (a :: b :: c :: R') := by rw [eq_ton t, thd_S hs, ht]; rfl
    have et' : t' = ton a (c :: (b ⋆ c) :: R') := by rw [eq_ton t', h1, h2, ← ton_append, ← eq_ton a]
    refine ⟨a, c, R', rfl, hd, et, et', ?_, ?_, occ_app.2 (Or.inl hb)⟩
    · rw [h2, drop_succ_eq _ n hd, List.append_assoc]; rfl
    · exact append_cons_ne_nil _ _ _
  · left
    rcases G'' with _ | ⟨c, G'''⟩
    · have ht1 : targs t = a :: b' :: b :: (A2 :: R).drop n := ht
      obtain ⟨_, h2⟩ := step_items hs ht1 h
      refine ⟨targs a ++ [b], b' ⋆ b, ⟨?_, ?_, occ_app.2 (Or.inr hb)⟩, ?_⟩
      · rw [h2, List.append_assoc]; rfl
      · exact append_cons_ne_nil _ _ _
      · intro v hv
        have ha := free_cons_head hv
        have hb' := free_cons_head (free_cons_tail hv)
        have hbv := free_cons_head (free_cons_tail (free_cons_tail hv))
        exact free_append (free_append (free_targs ha) (free_cons hbv (free_nil v)))
          (free_cons (occ_app_false hb' hbv) (free_nil v))
    · have ht1 : targs t = a :: b' :: c :: (G''' ++ b :: (A2 :: R).drop n) := ht
      obtain ⟨_, h2⟩ := step_items hs ht1 h
      refine ⟨targs a ++ c :: (b' ⋆ c) :: G''', b, ⟨?_, ?_, hb⟩, ?_⟩
      · rw [h2, List.append_assoc]; rfl
      · exact append_cons_ne_nil _ _ _
      · intro v hv
        have ha := free_cons_head hv
        have hb' := free_cons_head (free_cons_tail hv)
        have hrest : Free v (c :: (G''' ++ [b])) := free_cons_tail (free_cons_tail hv)
        have hc := free_cons_head hrest
        have hG := free_cons_tail hrest
        exact free_append
          (free_append (free_targs ha) (free_cons hc (free_cons (occ_app_false hb' hc) (free_append_left hG))))
          (free_append_right hG)

/-- **First touch.**  The fusion case in the words of the speculation: when the front is exactly `[a, b]`, the
step `S a b c → a c (b c)` touches the first untouched item `c`; the bare copy `c` stands at position
`|targs a|`, the wrap `b ⋆ c` right after it, and the wrapper `b` (the previous last front item) carries `x d`,
so the wrap is SIGNED. -/
theorem first_touch {d : Nat} {A2 : Tm} {R : List Tm} {n : Nat} {a b c t t' : Tm} {R' : List Tm}
    (hs : thdS t = true) (h : tstep t = some t') (hS : Split d A2 R n [a] b t)
    (hd : (A2 :: R).drop n = c :: R') :
    t = ton .S (a :: b :: c :: R') ∧ t' = ton a (c :: (b ⋆ c) :: R') ∧ occ d b = true ∧
      occ d (b ⋆ c) = true ∧ (targs t')[(targs a).length]? = some c ∧
      (targs t')[(targs a).length + 1]? = some (b ⋆ c) := by
  obtain ⟨ht, _, hb⟩ := hS
  rw [hd] at ht
  have ht1 : targs t = a :: b :: c :: R' := ht
  obtain ⟨h1, h2⟩ := step_items hs ht1 h
  have et : t = ton .S (a :: b :: c :: R') := by rw [eq_ton t, thd_S hs, ht1]
  have et' : t' = ton a (c :: (b ⋆ c) :: R') := by rw [eq_ton t', h1, h2, ← ton_append, ← eq_ton a]
  refine ⟨et, et', hb, occ_app.2 (Or.inl hb), ?_, ?_⟩
  · rw [h2, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  · rw [h2, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; rfl

/-! ## The law along a run -/

/-- The item at the head of a dropped suffix. -/
theorem getD_of_drop : ∀ (l : List Tm) (n : Nat) {c : Tm} {R' : List Tm}, l.drop n = c :: R' → l.getD n .S = c
  | [], n, _, _, h => by rw [List.drop_nil] at h; cases h
  | _ :: l, 0, _, _, h => by
    simp only [List.drop_zero] at h
    cases h; rfl
  | _ :: l, n + 1, _, _, h => getD_of_drop l n h

/-- **The untouched-suffix law along a run.**  From a split term with nothing touched (`n = 0`) and a front
free of `v`: at every time `L` the term is split (front of at least two items, last item carrying `x d`); while
`n = 0` the front is free of `v`; and every touched rest item `A_{m+2}` (`m < n`) was touched at a time `s < L`
by a fusion `S a b' A_{m+2} → a A_{m+2} (b' A_{m+2})` with `b'` carrying `x d` and the later items untouched. -/
theorem front_trun {d v : Nat} {A2 : Tm} {R : List Tm} {t0 : Tm} {G0 : List Tm} {b0 : Tm}
    (h0 : Split d A2 R 0 G0 b0 t0) (hf0 : Free v (G0 ++ [b0])) :
    ∀ {L : Nat} {t : Tm}, trun L t0 = some t →
      ∃ n G b, Split d A2 R n G b t ∧ (n = 0 → Free v (G ++ [b])) ∧
        (∀ m, m < n → ∃ s a b', s < L ∧
          TouchAt d t0 s a b' ((A2 :: R).getD m .S) ((A2 :: R).drop (m + 1)))
  | 0, t, h => by
    simp only [trun, Option.some.injEq] at h
    subst h
    exact ⟨0, G0, b0, h0, fun _ => hf0, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | L + 1, t, h => by
    rw [trun_add 1 L t0] at h
    cases hL : trun L t0 with
    | none => rw [hL] at h; cases h
    | some u =>
      rw [hL, Option.bind_some, trun_one] at h
      obtain ⟨n, G, b, hS, hv, hist⟩ := front_trun h0 hf0 hL
      cases hs : thdS u with
      | false => rw [hs, if_neg Bool.false_ne_true] at h; cases h
      | true =>
        rw [hs, if_pos rfl] at h
        rcases split_step hs h hS with ⟨G', b', hS', hfree⟩ | ⟨a, c, R', _, hd, eu, et, hS'⟩
        · refine ⟨n, G', b', hS', fun e => hfree v (hv e), fun m hm => ?_⟩
          obtain ⟨s, a, b'', hs', hT⟩ := hist m hm
          exact ⟨s, a, b'', Nat.lt_succ_of_lt hs', hT⟩
        · refine ⟨n + 1, _, _, hS', fun e => absurd e (Nat.succ_ne_zero n), fun m hm => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | hm
          · obtain ⟨s, a', b'', hs', hT⟩ := hist m hm
            exact ⟨s, a', b'', Nat.lt_succ_of_lt hs', hT⟩
          · subst hm
            rw [getD_of_drop _ _ hd, drop_succ_eq _ _ hd]
            refine ⟨L, a, b, Nat.lt_succ_self L, ?_, hS.2.2, ?_⟩
            · rw [hL, eu]
            · rw [trun_add 1 L t0, hL, Option.bind_some, trun_one, hs, if_pos rfl, h, et]

/-! ## The run from `S y (x d) A1 A2 R…` -/

/-- After one step the term is `y A1 N A2 R…`, split with `n = 0`: front `targs y ++ [A1, N]`, last item
`N = x d A1`. -/
theorem split_start (d : Nat) (y A1 A2 : Tm) (R : List Tm) :
    Split d A2 R 0 (targs y ++ [A1]) (.x d ⋆ A1) (ton (y ⋆ A1 ⋆ (.x d ⋆ A1)) (A2 :: R)) := by
  refine ⟨?_, ?_, occ_app.2 (Or.inl (by show decide (d = d) = true; exact decide_eq_true rfl))⟩
  · rw [targs_ton]
    show (targs y ++ [A1]) ++ [.x d ⋆ A1] ++ (A2 :: R) = _
    rw [List.append_assoc]; rfl
  · exact append_cons_ne_nil _ _ _

/-- The start front is free of `v` when `y` and `A1` are and `v ≠ d`. -/
theorem free_start {d v : Nat} {y A1 : Tm} (hy : occ v y = false) (h1 : occ v A1 = false) (hdv : d ≠ v) :
    Free v ((targs y ++ [A1]) ++ [.x d ⋆ A1]) :=
  free_append (free_append (free_targs hy) (free_cons h1 (free_nil v)))
    (free_cons (occ_app_false (by show decide (d = v) = false; exact decide_eq_false hdv) h1) (free_nil v))

theorem start_step (d : Nat) (y A1 A2 : Tm) (R : List Tm) :
    trun 1 (startT d y A1 A2 R) = some (ton (y ⋆ A1 ⋆ (.x d ⋆ A1)) (A2 :: R)) := by
  rw [trun_one]
  have hs : thdS (startT d y A1 A2 R) = true := by unfold startT; rw [thdS_ton]; rfl
  rw [hs, if_pos rfl]
  exact tstep_ton rfl _

/-- A touch at time `s` of the run from the successor of `t0` is a touch at time `s + 1` from `t0`. -/
theorem touchAt_shift {d : Nat} {t0 t1 : Tm} (h01 : trun 1 t0 = some t1) {s : Nat} {a b c : Tm} {R' : List Tm}
    (hT : TouchAt d t1 s a b c R') : TouchAt d t0 (s + 1) a b c R' := by
  obtain ⟨h1, hb, h2⟩ := hT
  refine ⟨?_, hb, ?_⟩
  · rw [Nat.add_comm, trun_add s 1 t0, h01, Option.bind_some]; exact h1
  · rw [Nat.add_comm, trun_add (s + 1) 1 t0, h01, Option.bind_some]; exact h2

/-- **The law for the run from `S y (x d) A1 A2 R…`** (times counted from the start).  With `y`, `A1` free of
`v` and `v ≠ d`: at every time `L + 1` the term is split, the front is free of `v` while `n = 0`, and if
touched rest item `A_{m+2}` (`m < n`) was touched at a time `s ≤ L` by a fusion whose wrapper carries `x d`. -/
theorem front_start_run {d v : Nat} {y A1 A2 : Tm} {R : List Tm} (hy : occ v y = false) (h1 : occ v A1 = false)
    (hdv : d ≠ v) {L : Nat} {t : Tm} (h : trun (L + 1) (startT d y A1 A2 R) = some t) :
    ∃ n G b, Split d A2 R n G b t ∧ (n = 0 → Free v (G ++ [b])) ∧
      (∀ m, m < n → ∃ s a b', s < L + 1 ∧
        TouchAt d (startT d y A1 A2 R) s a b' ((A2 :: R).getD m .S) ((A2 :: R).drop (m + 1))) := by
  rw [Nat.add_comm, trun_add L 1, start_step, Option.bind_some] at h
  obtain ⟨n, G, b, hS, hv, hist⟩ := front_trun (split_start d y A1 A2 R) (free_start hy h1 hdv) h
  refine ⟨n, G, b, hS, hv, fun m hm => ?_⟩
  obtain ⟨s, a, b', hs, hT⟩ := hist m hm
  exact ⟨s + 1, a, b', Nat.succ_lt_succ hs, touchAt_shift (start_step d y A1 A2 R) hT⟩

/-- **At an arrival, the second argument is free of `v` or `A2` has been touched.**  Every arrival
`x d A1' B2 R'…` of the run from `S y (x d) A1 A2 R…` (`y`, `A1` free of `v`, `v ≠ d`) has `B2` free of `v`, with
the untouched rest `A2 :: R` a suffix of the arguments (the arrival came before any touch), or `A2` was touched
at an earlier time by a fusion whose wrapper carries `x d`.  So `SecondArg.Law2` can fail only after the touch. -/
theorem arrival_cases {d v : Nat} {y A1 A2 : Tm} {R : List Tm} (hy : occ v y = false) (h1 : occ v A1 = false)
    (hdv : d ≠ v) {L : Nat} {A1' B2 : Tm} {R' : List Tm}
    (h : trun L (startT d y A1 A2 R) = some (ton (.x d ⋆ A1' ⋆ B2) R')) :
    (occ v B2 = false ∧ ∃ G, A1' :: B2 :: R' = G ++ A2 :: R) ∨
    ∃ s a b, s < L ∧ TouchAt d (startT d y A1 A2 R) s a b A2 R := by
  cases L with
  | zero =>
    simp only [trun, Option.some.injEq] at h
    have e : thd (startT d y A1 A2 R) = .S := by unfold startT; rw [thd_ton]; rfl
    have e' : thd (ton (.x d ⋆ A1' ⋆ B2) R') = .x d := by rw [thd_ton]; rfl
    rw [h, e'] at e; cases e
  | succ L =>
    obtain ⟨n, G, b, ⟨ht, hG, hb⟩, hv, hist⟩ := front_start_run hy h1 hdv h
    cases n with
    | zero =>
      left
      rw [targs_ton] at ht
      have ht' : A1' :: B2 :: R' = G ++ b :: A2 :: R := ht
      have hf := hv rfl
      rcases G with _ | ⟨g, G'⟩
      · exact absurd rfl hG
      · have e2 : B2 :: R' = G' ++ b :: A2 :: R := (List.cons.inj ht').2
        have hf' : Free v (G' ++ [b]) := free_cons_tail hf
        refine ⟨?_, g :: G' ++ [b], ?_⟩
        · cases G' with
          | nil =>
            have eb : B2 = b := (List.cons.inj e2).1
            rw [eb]; exact free_cons_head hf'
          | cons g' G'' =>
            have eb : B2 = g' := (List.cons.inj e2).1
            rw [eb]; exact free_cons_head hf'
        · rw [ht', List.cons_append, List.append_assoc]; rfl
    | succ m =>
      right
      exact hist 0 (Nat.succ_pos m)

/-! ## The `KCert` consequence: a slot in the second item is touched before the block end -/

/-- The read substitution introduces no variable `x j` (`j < k`) into a term free of it. -/
theorem sr_free (c : KCert) (p : Phase) {j : Nat} (hj : j < c.k) {t : Tm} (ht : occ j t = false) :
    occ j (subst (sr c p) t) = false := by
  cases h : occ j (subst (sr c p) t) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨l, hl1, hl2⟩ := occ_subst j _ t h
    simp only [sr, subK] at hl2
    by_cases hlk : l < c.k
    · rw [if_pos hlk] at hl2
      have h3 := occ_itrT_inv j _ _ _ hl2
      simp only [occ, decide_eq_true_eq] at h3
      subst h3; rw [ht] at hl1; cases hl1
    · rw [if_neg hlk] at hl2
      by_cases hlk' : l = c.k
      · rw [if_pos hlk'] at hl2; simp only [occ, decide_eq_true_eq] at hl2; omega
      · rw [if_neg hlk'] at hl2; simp only [occ, decide_eq_true_eq] at hl2; omega

/-- **A visible slot in the second item is touched before the block end.**  Template `x drv a1 a2 rest…`, driver
context acting as `u ↦ S y u`, a passing block test; a slot `j ≠ drv` with non-degenerate context occurring in
`a2` and in neither `y` nor `a1`.  Then the read item `A2 = subst sr a2` is touched strictly before the block end,
by a fusion `S a b A2 → a A2 (b A2)` whose wrapper `b` carries `x drv`.  (The written item at position 2 carries
`x j`, so the block end is not an arrival before the touch.) -/
theorem rest_touched_block (c : KCert) (p : Phase) {y a1 a2 : Tm} {rest : List Tm}
    (htop : p.top = ton (.x p.drv ⋆ a1 ⋆ a2) rest)
    (hd : p.drv < c.k) (hcx : ∀ u, fill (c.cx p.drv) u = .S ⋆ y ⋆ u)
    (hr1 : p.rdAt p.drv = 1) (hw0 : p.wrAt p.drv = 0)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p))
    (j : Nat) (hj : j < c.k) (hjd : j ≠ p.drv) (hn : NonDeg (c.cx j)) (ho2 : occ j a2 = true)
    (hy : occ j y = false) (h1 : occ j a1 = false) :
    ∃ s a b, s < p.blockLen ∧
      TouchAt p.drv (c.blockStart p) s a b (subst (sr c p) a2) (rest.map (subst (sr c p))) := by
  have d1 : sr c p p.drv = .S ⋆ y ⋆ .x p.drv := by
    simp only [sr, subK, if_pos hd, hr1]; exact hcx _
  have d2 : sw c p p.drv = .x p.drv := by
    simp only [sw, subK, if_pos hd, hw0]; rfl
  have e1 : c.blockStart p =
      startT p.drv y (subst (sr c p) a1) (subst (sr c p) a2) (rest.map (subst (sr c p))) := by
    show subst (sr c p) p.top = _
    rw [htop, MultiCounter.subst_ton]
    show ton (sr c p p.drv ⋆ subst (sr c p) a1 ⋆ subst (sr c p) a2) _ = _
    rw [d1]; rfl
  have e2 : c.blockEnd p = ton (.x p.drv ⋆ subst (sw c p) a1 ⋆ subst (sw c p) a2)
      (rest.map (subst (sw c p)) ++ p.push) := by
    show ton (subst (sw c p) p.top) p.push = _
    rw [htop, MultiCounter.subst_ton, ton_append]
    show ton (sw c p p.drv ⋆ subst (sw c p) a1 ⋆ subst (sw c p) a2) _ = _
    rw [d2]
  rw [e1, e2] at hb
  rcases arrival_cases (v := j) hy (sr_free c p hj h1) (Ne.symm hjd) hb with ⟨hB2, _⟩ | ⟨s, a, b, hs, hT⟩
  · exfalso
    have hx : occ j (subst (sw c p) a2) = true := by
      apply occ_subst_of j _ a2 j ho2
      simp only [sw, subK, if_pos hj]
      exact occ_itrT j _ _ hn.1 (by show decide (j = j) = true; exact decide_eq_true rfl) _
    rw [hx] at hB2; cases hB2
  · exact ⟨s, a, b, hs, by rw [e1]; exact hT⟩

/-! ## Instances (kernel) -/

/-- `N = x0 S` (the `SecondArg` counterexample's node). -/
abbrev Nc : Tm := SecondArg.Nc

/-- The `SecondArg` counterexample `y = S (S S)`, `A1 = S`: the front at the fusion is `[S N, N (S N)]`
(`x 2` the first untouched item), the wrapper `N (S N)` carries `x 0`. -/
theorem cex_touch : TouchAt 0 (startT 0 SecondArg.yc .S (.x 2) [.x 3]) 3 (.S ⋆ Nc) (Nc ⋆ (.S ⋆ Nc)) (.x 2) [.x 3] := by
  unfold TouchAt; decide +kernel
/-- Its `B2` at the arrival (step 5) is exactly the wrap `(N (S N)) ⋆ x2` of the touch. -/
theorem cex_B2_is_wrap : SecondArg.B2c = (Nc ⋆ (.S ⋆ Nc)) ⋆ .x 2 := rfl

/-- The Z-absorber hit `y = S S`, `A1 = x 1`: the fusion IS the arrival (`S N (x1 N) x2 x3 → N x2 (x1 N x2) x3`),
so `B2 = A2` is frozen. -/
theorem hit_touch : TouchAt 0 (startT 0 (.S ⋆ .S) (.x 1) (.x 2) [.x 3]) 2 (.x 0 ⋆ .x 1) (.x 1 ⋆ (.x 0 ⋆ .x 1))
    (.x 2) [.x 3] := by
  unfold TouchAt; decide +kernel

/-- `y = S (S S) (S S)` (two arguments), `A1 = S`: the arrival at step 6 comes BEFORE any touch: the rest
`[x2, x3]` is a suffix of the arguments, `B2 = S (S S S) N` carries `x 0` and not `x 2`; the run then stops. -/
def yy : Tm := .S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ .S)
def yyB2 : Tm := .S ⋆ (.S ⋆ .S ⋆ .S) ⋆ Nc
theorem yy_run : trun 6 (startT 0 yy .S (.x 2) [.x 3]) =
    some (ton (.x 0 ⋆ .S ⋆ yyB2) [.S ⋆ Nc ⋆ yyB2, .x 2, .x 3]) := by decide +kernel
theorem yy_B2 : occ 2 yyB2 = false ∧ occ 0 yyB2 = true := by decide +kernel
theorem yy_stop : trun 7 (startT 0 yy .S (.x 2) [.x 3]) = none := by decide +kernel

/-- `c15`'s block (`y = S`, read twin `S S x1`, `W` the closed item): the fusion at step 1 is by `b = N` itself:
`S (S S x1) N W → S S x1 W (N W)`. -/
theorem c15_touch : TouchAt 0 (Ex15.c15.blockStart (Ex15.c15.ph 0)) 1 (.S ⋆ .S ⋆ .x 1) (.x 0 ⋆ (.S ⋆ .S ⋆ .x 1))
    (StallLaw.cl Ex15.W) [] := by
  unfold TouchAt; decide +kernel

/-- `c21`'s phase 0 (`y = S (S S S)`, bare twin, `Z = x2`): the arrival at step 4 comes before any touch; the
front at step 3 is `[N, S N, x1 N]`, last item `x1 N` carrying `x 0`. -/
theorem c21_front : trun 3 ((ofMulti Ex21.c21).blockStart ((ofMulti Ex21.c21).ph 0)) =
    some (ton .S [.x 0 ⋆ .x 1, .S ⋆ (.x 0 ⋆ .x 1), .x 1 ⋆ (.x 0 ⋆ .x 1), .x 2]) := by decide +kernel
theorem c21_arrival : trun 4 ((ofMulti Ex21.c21).blockStart ((ofMulti Ex21.c21).ph 0)) =
    some (ton (.x 0 ⋆ .x 1 ⋆ (.x 1 ⋆ (.x 0 ⋆ .x 1))) [.S ⋆ (.x 0 ⋆ .x 1) ⋆ (.x 1 ⋆ (.x 0 ⋆ .x 1)), .x 2]) := by
  decide +kernel

/-- **"Signed or bare" for every item is false.**  `y = S`, `A1 = S (S S) S`, `A2 = x 2`: after three steps
the term is `S S x2 (S x2) (N' x2) x3` with `N' = x0 A1`; the item `S x2` carries `x 2`, is not `x 2`, and is
free of `x 0`: an unsigned, non-bare copy, the wrap of the bare copy by a piece of the head item.  This run then
stalls at `x 2` (step 6 has head `x 2`), so it is no counterexample to `Law2`. -/
def A1u : Tm := .S ⋆ (.S ⋆ .S) ⋆ .S
theorem unsigned_run : trun 3 (startT 0 .S A1u (.x 2) [.x 3]) =
    some (ton .S [.S, .x 2, .S ⋆ .x 2, .x 0 ⋆ A1u ⋆ .x 2, .x 3]) := by decide +kernel
theorem unsigned_item : occ 2 (.S ⋆ .x 2) = true ∧ occ 0 (.S ⋆ .x 2) = false ∧ (.S ⋆ .x 2 : Tm) ≠ .x 2 := by
  decide +kernel
theorem unsigned_stalls : trun 7 (startT 0 .S A1u (.x 2) [.x 3]) = none ∧
    (trun 6 (startT 0 .S A1u (.x 2) [.x 3])).map thd = some (.x 2) := by decide +kernel

end UntouchedSuffix
