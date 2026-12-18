import Ski.BadWindow
open Term

/-!
# LeakReach: where a LEAK window can come from (Goal J residue, open sentence (a))

SETTING (as `BadWindow`).  The open head run (`S` rule only) from `S y (x d) A1 A2 R…`, `y`, `A1`, `A2`, `R`
free of `x d`; FREE items `F = A2 :: R`; a LEAK is a window `S p q c` with `p` signed (carrying `x d`) and `q`,
`c ∈ F` literally.  By `BadWindow.law2_of_noLeak`, leak-freedom would give `Law2` (with `R` free of `x v`).

OUTCOME.  NEITHER ROUTE CLOSED.  Leak-freedom is NOT proved (for any new class), and NO leak was designed.  What is
proved locates a leak and its predecessor:
* `leak_in_front`: in a split term (`UntouchedSuffix.Split`), a leak's `q`, `c` are FRONT items, never untouched
  ones: the front `G ++ [b]` has `G = p :: q :: c :: G'`.  (Untouched `c` forces `q = b`, signed; `c = b` is
  signed.)  So a leak needs two bare free copies adjacent in the front, behind a signed `p`.
* `leakA2_after_touch`: with `y`, `A1` free of `x v`, `d ≠ v`, `A2` carrying `x v`: a leak through `A2`
  (`q = A2` or `c = A2`) is preceded by the touch of `A2` with rest `R` (the first consumption of the untouched suffix) (before it the front is free of `x v`).
* `leak_pred` (free items not applications, e.g. variables): the term before a leak is `S (S p q) Q c …` (a
  HOOK `S p q`, `q` free, first, with the free `c` third) or has a first item whose spine is `S p q c …`.
* `two_front_birth` (the touch shape): a two-item front `[a, b1]` reached by a step comes from `S S Q a U…`,
  giving `S a (Q a) U…`.  (Prose corollary, not mechanized: every touch after the first step would then be `S a (Q a) c → a c (Q a c)`; this needs the Split at the touch time to have front `[a]`, which is not shown unique.)
* `split_trun`: `Split` along any run from a split term (no variable `v` needed).

HAND ANALYSIS (prose, NOT mechanized; free items taken to be distinct variables absent from `y`, `A1`).  The
backward chain from a leak, using the lemmas above: a leak needs a hook `H = S s f` (`s` signed, `f` free) at
position 0 with a free item at position 2, or a nested spine `S s f g …` (born as a wrap `H ⋆ g`, i.e. a hook
at position 1 before a free item).  A hook is a wrap `(S s) ⋆ f`, made when `f` is the third item.  (i) A hook
at position 0 with an UNTOUCHED item at position 2 is impossible: by the touch shape the hook is the previous
last front item, hence the latest touch wrap `W = (S s) ⋆ R_j`, born by `S s (S s) R_j` (so the item before
`W` is the bare copy `R_j`); while `W` stays last, the item just before it is `R_j` or a wrap with rightmost
leaf `R_j` (it changes only as the third item, into `Q ⋆` itself), while the touch shape needs `S S Q2 W R_{j+1}…`
with `Q2 = Q ⋆ S` (rightmost leaf `S`), or `s = S S` (unsigned) if no step intervenes.  (ii) The one-wrap route
(the next touch unpacks `Q' W`, putting `W` next to `R_{j+1}`, then `S S Q3 W R_{j+1}` with `Q' = S S Q3`) is
killed the same way (it forces `Q3 = S S`, rightmost leaf `S`).  (iii) What is NOT excluded: a
hook brought to position 0 with a BARE free copy (not an untouched item) at position 2, and nested hooks deeper
than one wrap.  Each case asks for an earlier, larger configuration of the same kind (an item at position 0 or
1 whose rightmost leaf is free, next to a free item at position 2); no closing invariant was found.  Candidates
tried and refuted BY HAND (a step pattern was exhibited; its reachability from `startT` was not checked, nothing was run): "no two adjacent free arguments in any nested spine" alone (needs
control of position 0/1 items ending in a free item); "each free argument is followed by a wrap of it" plus "each
wrap ending in `f` is preceded by `f`" (broken by the hand-designed window `S P f (u f)`, a free item at position 1; not shown reachable).

NOT CLAIMED.  Leak-freedom for any class beyond what `BadWindow` already gives; a leak; `Law2` beyond
`BadWindow`; anything for free items that are applications (literal-equality coincidences with pieces of `y`,
`A1` are not excluded by the run lemmas except where stated).  No search was run (none authorized).
-/

namespace LeakReach
open StallLaw (Tm trun tstep thdS ton targs thd thd_ton targs_ton)
open OrbitImage.VarLaw (occ occ_app)
open OrbitImage.OrbitCouple (thdS_ton tstep_ton trun_add ton_append)
open TwinLaw (step_items step_three eq_ton)
open FirstArrival (thd_S)
open SecondArg (startT)
open UntouchedSuffix (Split split_step trun_one front_start_run TouchAt Free)
open BadWindow (Leak LeakAt)

local infixl:100 " ⋆ " => Tm.app

/-- A term is never an application with itself as the argument. -/
theorem ne_app_right : ∀ (c b : Tm), c ≠ b ⋆ c
  | .app _ a, _, e => by
    injection e with _ e2
    exact ne_app_right a _ e2
  | .S, _, e => by cases e
  | .K, _, e => by cases e
  | .I, _, e => by cases e
  | .x _, _, e => by cases e

/-- A spine with no arguments is its head. -/
theorem eq_of_targs_nil {P : Tm} (h : targs P = []) : P = thd P := by
  have e := eq_ton P
  rw [h] at e
  exact e

/-- **`Split` along the run** (the `Split` clause of `UntouchedSuffix.front_trun`, without the variable `v`). -/
theorem split_trun {d : Nat} {A2 : Tm} {R : List Tm} {t0 : Tm} {n0 : Nat} {G0 : List Tm} {b0 : Tm}
    (h0 : Split d A2 R n0 G0 b0 t0) : ∀ {L : Nat} {t : Tm}, trun L t0 = some t →
      ∃ n G b, Split d A2 R n G b t
  | 0, t, h => by
    simp only [trun, Option.some.injEq] at h
    subst h; exact ⟨n0, G0, b0, h0⟩
  | L + 1, t, h => by
    rw [trun_add 1 L t0] at h
    cases hL : trun L t0 with
    | none => rw [hL] at h; cases h
    | some u =>
      rw [hL, Option.bind_some, trun_one] at h
      obtain ⟨n, G, b, hS⟩ := split_trun h0 hL
      cases hs : thdS u with
      | false => rw [hs, if_neg Bool.false_ne_true] at h; cases h
      | true =>
        rw [hs, if_pos rfl] at h
        rcases split_step hs h hS with ⟨G', b', hS', _⟩ | ⟨_, _, _, _, _, _, _, hS'⟩
        · exact ⟨n, G', b', hS'⟩
        · exact ⟨n + 1, _, _, hS'⟩

/-! ## A leak lies inside the front -/

/-- **A leak window lies inside the front.**  If `t` is split (front `G ++ [b]`, `b` carrying `x d`, then the
untouched rest) and its window `S p q c` is a leak for the free items `A2 :: R` (all free of `x d`), then the
front has at least four items and `p`, `q`, `c` are its first three: `q` and `c` are FRONT items literally equal
to free items, never untouched items (the item before the untouched rest is `b`, which is signed). -/
theorem leak_in_front {d : Nat} {A2 : Tm} {R : List Tm} {n : Nat} {G : List Tm} {b t p q c : Tm}
    {R' : List Tm} (hF : ∀ f ∈ A2 :: R, occ d f = false) (hS : Split d A2 R n G b t)
    (ht : targs t = p :: q :: c :: R') (hl : Leak d (A2 :: R) p q c) :
    ∃ G', G = p :: q :: c :: G' := by
  obtain ⟨hst, hG, hb⟩ := hS
  obtain ⟨_, hq, hc⟩ := hl
  rw [ht] at hst
  rcases G with _ | ⟨g0, _ | ⟨g1, _ | ⟨g2, G'⟩⟩⟩
  · exact absurd rfl hG
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hst
    rw [← hst.2.1, hF q hq] at hb; cases hb
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hst
    rw [← hst.2.2.1, hF c hc] at hb; cases hb
  · simp only [List.cons_append, List.cons.injEq] at hst
    obtain ⟨e0, e1, e2, _⟩ := hst
    subst e0 e1 e2
    exact ⟨G', rfl⟩

/-- **A leak through `A2` comes after the first touch of `A2`.**  With `y`, `A1` free of `x v`, `d ≠ v`, `A2`
carrying `x v`, and the free items free of `x d`: a leak window `S p q c` at time `L + 1` of the run from
`S y (x d) A1 A2 R…` with `q = A2` or `c = A2` is preceded by the first touch of `A2` (a fusion
`S a b' A2 → a A2 (b' A2)`, `b'` carrying `x d`, at a time `s < L + 1`).  Before that touch the front is free of
`x v`, and a leak's `q`, `c` are front items (`leak_in_front`). -/
theorem leakA2_after_touch {d v : Nat} {y A1 A2 : Tm} {R : List Tm} (hy : occ v y = false)
    (h1 : occ v A1 = false) (hdv : d ≠ v) (hA : occ v A2 = true) (hF : ∀ f ∈ A2 :: R, occ d f = false)
    {L : Nat} {p q c : Tm} {R' : List Tm}
    (h : trun (L + 1) (startT d y A1 A2 R) = some (ton .S (p :: q :: c :: R')))
    (hl : Leak d (A2 :: R) p q c) (hqc : q = A2 ∨ c = A2) :
    ∃ s a b', s < L + 1 ∧ TouchAt d (startT d y A1 A2 R) s a b' A2 R := by
  obtain ⟨n, G, b, hS, hv, hist⟩ := front_start_run hy h1 hdv h
  have ht : targs (ton .S (p :: q :: c :: R')) = p :: q :: c :: R' := by rw [targs_ton]; rfl
  obtain ⟨G', eG⟩ := leak_in_front hF hS ht hl
  cases n with
  | zero =>
    exfalso
    have hfr := hv rfl
    rw [eG] at hfr
    rcases hqc with e | e
    · have := hfr q (by simp); rw [e, hA] at this; cases this
    · have := hfr c (by simp); rw [e, hA] at this; cases this
  | succ n =>
    obtain ⟨s, a, b', hs, hT⟩ := hist 0 (Nat.succ_pos n)
    exact ⟨s, a, b', hs, hT⟩


/-! ## The step before a leak, and the birth of a two-item front -/

/-- **The step before a leak** (free items not applications, e.g. variables).  If a step `u → t` lands on an
`S`-headed term whose window `S p q c` has `q`, `c` free, then the first item of `u` was the HOOK `S p q` with
`c` the third item of `u` (`u = S (S p q) Q c …`), or the first item of `u` is itself a spine `S p q c …`. -/
theorem leak_pred {F : List Tm} (hFa : ∀ f ∈ F, ∀ X Y : Tm, f ≠ X ⋆ Y) {u t p q c : Tm} {R' : List Tm}
    (hs : thdS u = true) (h : tstep u = some t) (hthd : thdS t = true)
    (ht : targs t = p :: q :: c :: R') (hq : q ∈ F) (hc : c ∈ F) :
    (∃ Q U, targs u = (.S ⋆ p ⋆ q) :: Q :: c :: U) ∨
    (∃ P Q C U W, targs u = P :: Q :: C :: U ∧ thd P = .S ∧ targs P = p :: q :: c :: W) := by
  obtain ⟨P, Q, C, U, hu⟩ := step_three hs h
  obtain ⟨e1, e2⟩ := step_items hs hu h
  have eS : thd P = .S := by rw [← e1]; exact thd_S hthd
  rw [e2] at ht
  generalize hP : targs P = l at ht
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, W⟩⟩⟩
  · simp only [List.nil_append, List.cons.injEq] at ht
    exact absurd ht.2.1.symm (hFa q hq Q C)
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
    exact absurd ht.2.2.1.symm (hFa c hc Q C)
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
    obtain ⟨e0, e1', e2', _⟩ := ht
    subst e0 e1' e2'
    refine Or.inl ⟨Q, U, ?_⟩
    have eP : P = ton (thd P) (targs P) := eq_ton P
    rw [hP, eS] at eP
    rw [hu, eP]; rfl
  · simp only [List.cons_append, List.cons.injEq] at ht
    obtain ⟨e0, e1', e2', _⟩ := ht
    subst e0 e1' e2'
    exact Or.inr ⟨P, Q, C, U, W, hu, eS, hP⟩

/-- **Birth of a two-item front (the touch shape).**  If a step `u → t` of split terms (`n ≤ m`) gives `t` a front
of exactly two items `[a, b1]` and `t` is `S`-headed, then `u = S S Q a U…` and `t = S a (Q a) U…`: the first
item of the new front is the old third item `a`, and the last is its wrap `Q a`.  (Prose corollary, not mechanized: every touch
`S a b1 c → a c (b1 c)` that is not the first step of the run would have `b1 = Q ⋆ a`, given a Split with front `[a]` at the touch time.) -/
theorem two_front_birth {d : Nat} {A2 : Tm} {R : List Tm} {n m : Nat} {G : List Tm} {b u t a b1 : Tm}
    (hs : thdS u = true) (h : tstep u = some t) (hthd : thdS t = true)
    (hS : Split d A2 R n G b u) (hT : Split d A2 R m [a] b1 t) (hm : n ≤ m) :
    ∃ Q U, targs u = .S :: Q :: a :: U ∧ targs t = a :: (Q ⋆ a) :: U ∧ b1 = Q ⋆ a := by
  obtain ⟨P, Q, C, U, hu⟩ := step_three hs h
  obtain ⟨e1, e2⟩ := step_items hs hu h
  obtain ⟨hSu, hG, _⟩ := hS
  obtain ⟨hTt, _, _⟩ := hT
  generalize hP : targs P = l at e2
  rcases l with _ | ⟨x, xs⟩
  · have eP : P = .S := by rw [eq_of_targs_nil hP, ← e1]; exact thd_S hthd
    rw [e2] at hTt
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at hTt
    obtain ⟨ea, eb, _⟩ := hTt
    subst ea
    exact ⟨Q, U, by rw [hu, eP], by rw [e2]; rfl, eb.symm⟩
  · exfalso
    rw [e2] at hTt
    simp only [List.cons_append, List.cons.injEq] at hTt
    obtain ⟨_, hT2⟩ := hTt
    rw [hu] at hSu
    have l1 := congrArg List.length hT2
    have l2 := congrArg List.length hSu
    simp only [List.length_append, List.length_cons, List.length_drop, List.length_nil] at l1 l2
    have hGl : 1 ≤ G.length := List.length_pos_iff.2 hG
    have hxs : xs.length = 0 := by omega
    have hmn : m = n := by omega
    subst hmn
    rw [List.length_eq_zero_iff] at hxs
    subst hxs
    rcases G with _ | ⟨g0, _ | ⟨g1, G'⟩⟩
    · exact hG rfl
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSu hT2
      rw [← hSu.2.2] at hT2
      simp only [List.cons.injEq] at hT2
      exact ne_app_right C Q hT2.2.1.symm
    · simp only [List.length_cons] at hGl l2
      omega

end LeakReach
