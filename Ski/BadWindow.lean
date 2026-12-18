import Ski.NonDriverHead
import Ski.LawTwo
open Term

/-!
# BadWindow: no bad window without a LEAK (Goal J residue, open sentence (a))

SETTING (as `LawTwo`).  The open head run (`StallLaw.trun`, `S` rule only) from `S y (x d) A1 A2 R…` with `y`,
`A1`, `A2` and every item of `R` free of `x d`; `N = x d A1`.  A BAD WINDOW (`LawTwo.BadWin`) is a step
`S a b c` with `a = N` or `b = N` and `c ≠ A2`, `c` carrying `x v`, `c` free of `x d`.

TASK AND OUTCOME.  The task was to design a `y`, `A1` whose run reaches a bad window at position 0, or to prove
that none is reached for `y = S (S S)`.  NO BAD WINDOW WAS FOUND, and the impossibility is NOT proved in full.
What is proved narrows the failure mode to one window shape, the LEAK.

THE ORDER INVARIANT (proved, for EVERY `y`; nothing about `v` is used).  `Tidy d F t`: in every spine of `t`,
every argument standing after an `x d`-carrier carries `x d` itself or is a member of `F` (the argument `A1` of
the bare node is exempt).  With `F = A2 :: R` (the FREE items) the term `y A1 N A2 R…` after the first step is
tidy (`tidy_one`), and one step `S p q c → p c (q c)` keeps `Tidy` unless the window is a LEAK: `p` carries
`x d` and `q`, `c` are BOTH free items (`Leak`; `tidy_window`, `tidy_step`, `tidy_trun`).  The only new
argument that can stand after a signed item is `q c`, and it is unsigned only if `q` and `c` both are.  Hence:
* `arrival_or_leak`: every arrival `x d A1' B2 R'…` has `B2` signed or `B2 ∈ A2 :: R` (literally), or a leak
  window came earlier.
* `law2_of_noLeak`: with the items of `R` free of `x v`, `SecondArg.Law2` holds unless the run passes a leak.
* `bad_needs_leak`: every bad window (at position 0 or 1; R free of `x v`) is preceded by a leak window. A leak is SUFFICIENT, not necessary, for losing `Tidy` (`q ⋆ c` may itself be free).
This replaces the obstacle of the `LawTwo` header: a signed item holding a bare `N`, torn at the head, puts its
pieces next to the item standing third, and `Tidy` says that item is signed or free, never a new compound.
`leak_sharp` (a hand-made term, not a run): a leak window `S (S N) A2 A2` (the `Leak` fact is in the statement; tidiness was checked in review scratch) IS followed by a bad window.

THE CLASS `y = S (S S)` (proved).  `ySS_touch`: for every `A1`, four steps give `A1 N A2 W R…` with
`W = N (A1 N) A2`; the only bare `N` not inside a signed item is the last argument of the head item `A1 N`.  `law2_ySS_S`,
`law2_ySS_Sf`: `Law2` for `A1 = S` and for `A1 = S f` (any `f` free of `x d`; every `v`).  For `A1` with two or
more arguments the run from `A1 N A2 W R…` is as general as the original problem (the head item `A1` is free),
and only the leak law applies.

DESIGNS TRIED (kernel, `d = 0`, `A2 = x 2`, `R = [x 3]`; each hand-designed, eight in all): `y = S (S S)` with
`A1 = S (S S) S` (D1: arrival, `B2` signed), `S (S S) (S S)` (D2: stall at `x 2`), `S (S (S S)) S` (D3:
signed), `S (S S) (S (S S))` (D4: `B2 = A2` frozen), `S (S S S) S` (D5: signed); `A1 = S (S S) S` with
`y = S (S S) (S S)` (D6), `S (S (S S))` (D7), `S (S S) S` (D8, step 18): all signed.  What defeats them is
`Tidy`: none of the eight runs passes a leak window (`designs_no_leak`, checked to the last term; D1, D2 stop by `d*_fate`, D3–D8 stop because their head is `x 0`), so (for `v ≠ 3`, since `R = [x 3]`) by
`bad_needs_leak` none reaches a bad window (prose, not a theorem).

WHAT REMAINS (precisely: proving that no run reaches a leak SUFFICES for `Law2` by `law2_of_noLeak`; reaching a leak does not by itself refute `Law2`).  Whether a run from `startT` can reach a LEAK window `S p q c` with `p` signed and
`q`, `c ∈ A2 :: R`.  Hand analysis (prose, not mechanized): before `A2` is touched a leak needs a front item
literally equal to `A2` or to an item of `R` (an `R` item stands third only after `A2` is touched); after the first touch the item before each untouched `R`
item is signed (the touch wrap `W` and its wraps), so a leak through an `R` item needs an item whose spine ends
in `[signed, A2]` (e.g. `W = S L A2`) to reach position 0 with that `R` item at position 2; and a leak `S p A2 A2`
needs an item ending in `A2` at position 0 with a copy of `A2` at position 2, which recurses on a larger such
item.  No base case was found, and no invariant closing the recursion was proved.  No search was run (none was
authorized).

NOT CLAIMED.  `Law2` for `y = S (S S)` with `A1` having two or more arguments, or for any other `y ≠ S` beyond the
leak reduction; leak-freedom; anything about rest positions `≥ 3`, census classes, or universality.
-/

namespace BadWindow
open StallLaw (Tm trun tstep thdS ton targs thd thd_ton targs_ton)
open OrbitImage.VarLaw (occ occ_app)
open OrbitImage.OrbitCouple (thdS_ton tstep_ton trun_add ton_append)
open TwinLaw (step_items step_three eq_ton)
open FirstArrival (thd_S)
open SecondArg (startT Law2)
open UntouchedSuffix (trun_one)
open LawTwo (trun_succ_start not_arrival_zero)

local infixl:100 " ⋆ " => Tm.app

/-! ## The order invariant `Tidy` -/

/-- `Tidy d F t`: in every spine of `t`, every argument standing after an `x d`-carrier carries `x d` itself or is a
member of the list `F` (the FREE items; in the run, `F = A2 :: R`).  The argument of the bare node `x d ⋆ A1`
itself is exempt (the head `x d` is not an argument). -/
def Tidy (d : Nat) (F : List Tm) : Tm → Prop
  | .app f a => (occ d f = true → f ≠ .x d → occ d a = true ∨ a ∈ F) ∧ Tidy d F f ∧ Tidy d F a
  | _ => True

theorem tidy_free {d : Nat} {F : List Tm} : ∀ {t : Tm}, occ d t = false → Tidy d F t
  | .app f a, h => by
    simp only [occ, Bool.or_eq_false_iff] at h
    exact ⟨fun e _ => (by rw [h.1] at e; cases e), tidy_free h.1, tidy_free h.2⟩
  | .S, _ => trivial
  | .K, _ => trivial
  | .I, _ => trivial
  | .x _, _ => trivial

theorem tidy_of_ton {d : Nat} {F : List Tm} : ∀ (R : List Tm) {f : Tm}, Tidy d F (ton f R) → Tidy d F f
  | [], _, h => h
  | _ :: R, _, h => (tidy_of_ton R h).2.1

/-- Appending free items keeps the invariant. -/
theorem tidy_ton_mem {d : Nat} {F : List Tm} : ∀ (R : List Tm) {f : Tm}, Tidy d F f →
    (∀ r ∈ R, r ∈ F ∧ occ d r = false) → Tidy d F (ton f R)
  | [], _, h, _ => h
  | r :: R, _, h, hR =>
    tidy_ton_mem R ⟨fun _ _ => Or.inr (hR r (List.mem_cons_self ..)).1, h,
      tidy_free (hR r (List.mem_cons_self ..)).2⟩ (fun x hx => hR x (List.mem_cons_of_mem _ hx))

/-- Replacing the head part `f` of a spine by `g` with the same `x d`-occurrence keeps the invariant. -/
theorem tidy_ton_transfer {d : Nat} {F : List Tm} : ∀ (R : List Tm) {f g : Tm},
    occ d f = occ d g → f ≠ .x d → g ≠ .x d → (Tidy d F f → Tidy d F g) →
    Tidy d F (ton f R) → Tidy d F (ton g R)
  | [], _, _, _, _, _, hfg, h => hfg h
  | r :: R, f, g, he, hf, _, hfg, h => by
    refine tidy_ton_transfer R (f := f ⋆ r) (g := g ⋆ r) (by simp only [occ, he])
      (by intro e; cases e) (by intro e; cases e) ?_ h
    rintro ⟨c, tf, tr⟩
    exact ⟨fun hog _ => c (he ▸ hog) hf, hfg tf, tr⟩

/-! ## One step: the invariant survives every window but a LEAK -/

/-- A LEAK window `S p q c`: `p` carries `x d` and `q`, `c` are both free items. -/
def Leak (d : Nat) (F : List Tm) (p q c : Tm) : Prop := occ d p = true ∧ q ∈ F ∧ c ∈ F

instance (d : Nat) (F : List Tm) (p q c : Tm) : Decidable (Leak d F p q c) := by
  unfold Leak; infer_instance

theorem tidy_window {d : Nat} {F : List Tm} {p q c : Tm} (h : Tidy d F (.S ⋆ p ⋆ q ⋆ c))
    (hn : ¬ Leak d F p q c) : Tidy d F (p ⋆ c ⋆ (q ⋆ c)) := by
  obtain ⟨hc, ⟨hq, ⟨_, _, tp⟩, tq⟩, tc⟩ := h
  have hpc : occ d p = true → occ d c = true ∨ c ∈ F :=
    fun e => hc (by simp [occ, e]) (by intro h; cases h)
  have hqc : occ d q = true → occ d c = true ∨ c ∈ F :=
    fun e => hc (by simp [occ, e]) (by intro h; cases h)
  have hpq : occ d p = true → occ d q = true ∨ q ∈ F :=
    fun e => hq (by simp [occ, e]) (by intro h; cases h)
  have top : occ d (p ⋆ c) = true → p ⋆ c ≠ .x d → occ d (q ⋆ c) = true ∨ q ⋆ c ∈ F := by
    intro e _
    rcases occ_app.1 e with ep | ec
    · rcases hpq ep with eq | mq
      · exact Or.inl (occ_app.2 (Or.inl eq))
      · rcases hpc ep with ec | mc
        · exact Or.inl (occ_app.2 (Or.inr ec))
        · exact absurd ⟨ep, mq, mc⟩ hn
    · exact Or.inl (occ_app.2 (Or.inr ec))
  exact ⟨top, ⟨fun e _ => hpc e, tp, tc⟩, ⟨fun e _ => hqc e, tq, tc⟩⟩

theorem tidy_step {d : Nat} {F : List Tm} {t t' p q c : Tm} {R : List Tm} (hs : thdS t = true)
    (ht : targs t = p :: q :: c :: R) (h : tstep t = some t') (hg : Tidy d F t) (hn : ¬ Leak d F p q c) :
    Tidy d F t' := by
  obtain ⟨h1, h2⟩ := step_items hs ht h
  have et : t = ton (.S ⋆ p ⋆ q ⋆ c) R := by rw [eq_ton t, thd_S hs, ht]; rfl
  have et' : t' = ton (p ⋆ c ⋆ (q ⋆ c)) R := by
    rw [eq_ton t', h1, h2, ← ton_append, ← eq_ton p]; rfl
  rw [et] at hg; rw [et']
  have hS : Tidy d F (.S ⋆ p ⋆ q ⋆ c) := tidy_of_ton R hg
  have hocc : occ d (.S ⋆ p ⋆ q ⋆ c) = occ d (p ⋆ c ⋆ (q ⋆ c)) := by
    simp only [occ]; cases occ d p <;> cases occ d q <;> cases occ d c <;> rfl
  exact tidy_ton_transfer R hocc (by intro e; cases e) (by intro e; cases e)
    (fun _ => tidy_window hS hn) hg

/-- A leak window at time `s` of the run from `t0`. -/
def LeakAt (d : Nat) (F : List Tm) (t0 : Tm) (s : Nat) : Prop :=
  ∃ p q c R, trun s t0 = some (ton .S (p :: q :: c :: R)) ∧ Leak d F p q c

/-- **Along the run `Tidy` holds, or a leak window came first.** -/
theorem tidy_trun {d : Nat} {F : List Tm} {t0 : Tm} (h0 : Tidy d F t0) :
    ∀ {L : Nat} {t : Tm}, trun L t0 = some t → Tidy d F t ∨ ∃ s, s < L ∧ LeakAt d F t0 s
  | 0, t, h => by
    simp only [trun, Option.some.injEq] at h
    subst h; exact Or.inl h0
  | L + 1, t, h => by
    rw [trun_add 1 L t0] at h
    cases hL : trun L t0 with
    | none => rw [hL] at h; cases h
    | some u =>
      rw [hL, Option.bind_some, trun_one] at h
      cases hs : thdS u with
      | false => rw [hs, if_neg Bool.false_ne_true] at h; cases h
      | true =>
        rw [hs, if_pos rfl] at h
        rcases tidy_trun h0 hL with gu | ⟨s, hsL, hb⟩
        · obtain ⟨a, b, c, R, ht⟩ := step_three hs h
          have eu : u = ton .S (a :: b :: c :: R) := by rw [eq_ton u, thd_S hs, ht]
          by_cases hl : Leak d F a b c
          · exact Or.inr ⟨L, Nat.lt_succ_self L, a, b, c, R, by rw [hL, eu], hl⟩
          · exact Or.inl (tidy_step hs ht h gu hl)
        · exact Or.inr ⟨s, Nat.lt_succ_of_lt hsL, hb⟩

/-! ## The run from `S y (x d) A1 A2 R…`: arrivals are signed or free, unless a leak came first -/

/-- After one step, `y A1 N A2 R…` is tidy for the free items `A2 :: R` when `y`, `A1`, `A2`, `R` are free of
`x d`. -/
theorem tidy_one {d : Nat} {y A1 A2 : Tm} {R : List Tm} (hy : occ d y = false) (h1 : occ d A1 = false)
    (h2 : occ d A2 = false) (hR : ∀ r ∈ R, occ d r = false) :
    Tidy d (A2 :: R) (ton (y ⋆ A1 ⋆ (.x d ⋆ A1)) (A2 :: R)) := by
  have hyA : occ d (y ⋆ A1) = false := by simp only [occ, hy, h1, Bool.or_false]
  have hN : Tidy d (A2 :: R) (.x d ⋆ A1) := ⟨fun _ hne => absurd rfl hne, trivial, tidy_free h1⟩
  refine tidy_ton_mem (A2 :: R) ⟨fun e _ => (by rw [hyA] at e; cases e), tidy_free hyA, hN⟩ ?_
  intro r hr
  refine ⟨hr, ?_⟩
  rcases List.mem_cons.1 hr with e | e
  · exact e ▸ h2
  · exact hR r e

/-- At an arrival `x d A1' B2 R'…` of a tidy term, `B2` carries `x d` or is a free item. -/
theorem tidy_arrival {d : Nat} {F : List Tm} {A1' B2 : Tm} {R' : List Tm}
    (h : Tidy d F (ton (.x d ⋆ A1' ⋆ B2) R')) : occ d B2 = true ∨ B2 ∈ F :=
  (tidy_of_ton R' h).1 (by simp [occ]) (by intro e; cases e)

/-- **The leak law.**  With `y`, `A1`, `A2`, `R` free of `x d` (nothing about `v`): every arrival
`x d A1' B2 R'…` of the run from `S y (x d) A1 A2 R…` has `B2` signed (carrying `x d`), or `B2` IS `A2` or an
item of `R` (literally), OR at an earlier time the term was `S p q c R''…` with `p` carrying `x d` and `q`, `c`
both in `A2 :: R` (a LEAK window). -/
theorem arrival_or_leak {d : Nat} {y A1 A2 : Tm} {R : List Tm} (hy : occ d y = false) (h1 : occ d A1 = false)
    (h2 : occ d A2 = false) (hR : ∀ r ∈ R, occ d r = false)
    {L : Nat} {A1' B2 : Tm} {R' : List Tm} (h : trun L (startT d y A1 A2 R) = some (ton (.x d ⋆ A1' ⋆ B2) R')) :
    (occ d B2 = true ∨ B2 ∈ A2 :: R) ∨ ∃ s, s < L ∧ LeakAt d (A2 :: R) (startT d y A1 A2 R) s := by
  cases L with
  | zero => exact (not_arrival_zero h).elim
  | succ L =>
    rw [trun_succ_start] at h
    rcases tidy_trun (tidy_one hy h1 h2 hR) h with g | ⟨s, hs, p, q, c, R'', hst, hl⟩
    · exact Or.inl (tidy_arrival g)
    · exact Or.inr ⟨s + 1, Nat.succ_lt_succ hs, p, q, c, R'', by rw [trun_succ_start]; exact hst, hl⟩

/-- **`Law2` unless a leak**: with moreover every item of `R` free of `x v`, `Law2` holds when the run passes no
leak window. -/
theorem law2_of_noLeak {d v : Nat} {y A1 A2 : Tm} {R : List Tm} (hy : occ d y = false) (h1 : occ d A1 = false)
    (h2 : occ d A2 = false) (hR : ∀ r ∈ R, occ d r = false) (hRv : ∀ r ∈ R, occ v r = false)
    (hn : ∀ s, ¬ LeakAt d (A2 :: R) (startT d y A1 A2 R) s) : Law2 d v y A1 A2 R := by
  intro L A1' B2 R' h
  rcases arrival_or_leak hy h1 h2 hR h with (hd | hm) | ⟨s, _, hl⟩
  · exact Or.inr (Or.inr hd)
  · rcases List.mem_cons.1 hm with e | hr
    · exact Or.inl e
    · exact Or.inr (Or.inl (hRv _ hr))
  · exact (hn s hl).elim

/-- A tidy window `S a b c` with `a` or `b` the bare node gives `c` signed or free. -/
theorem tidy_window_node {d : Nat} {F : List Tm} {A1 a b c : Tm} {R : List Tm}
    (h : Tidy d F (ton .S (a :: b :: c :: R))) (hab : a = .x d ⋆ A1 ∨ b = .x d ⋆ A1) :
    occ d c = true ∨ c ∈ F := by
  have h3 : Tidy d F (.S ⋆ a ⋆ b ⋆ c) := tidy_of_ton R h
  refine h3.1 ?_ (by intro e; cases e)
  rcases hab with e | e <;> subst e <;> simp [occ]

/-- **Every bad window is preceded by a leak** (`R` free of `x v`): if the run reaches a `LawTwo.BadWin` at time
`s`, some leak window came at a time `s' < s`. -/
theorem bad_needs_leak {d v : Nat} {y A1 A2 : Tm} {R : List Tm} (hy : occ d y = false) (h1 : occ d A1 = false)
    (h2 : occ d A2 = false) (hR : ∀ r ∈ R, occ d r = false) (hRv : ∀ r ∈ R, occ v r = false)
    {s : Nat} {a b c : Tm} {R'' : List Tm}
    (hs : trun s (startT d y A1 A2 R) = some (ton .S (a :: b :: c :: R'')))
    (hw : LawTwo.BadWin d v A1 A2 a b c) : ∃ s', s' < s ∧ LeakAt d (A2 :: R) (startT d y A1 A2 R) s' := by
  obtain ⟨hab, hne, hv, hd⟩ := hw
  cases s with
  | zero =>
    simp only [trun, Option.some.injEq] at hs
    have e := congrArg targs hs
    unfold startT at e
    simp only [targs_ton, targs, List.nil_append, List.cons_append, List.cons.injEq] at e
    rcases hab with ea | eb
    · rw [e.1, ea] at hy; simp [occ] at hy
    · rw [← e.2.1] at eb; cases eb
  | succ s =>
    rw [trun_succ_start] at hs
    rcases tidy_trun (tidy_one hy h1 h2 hR) hs with g | ⟨s', hs', p, q, c', R', hst, hl⟩
    · exfalso
      rcases tidy_window_node g hab with hc | hc
      · rw [hd] at hc; cases hc
      · rcases List.mem_cons.1 hc with e | e
        · exact hne e
        · rw [hRv c e] at hv; cases hv
    · exact ⟨s' + 1, Nat.succ_lt_succ hs', p, q, c', R', by rw [trun_succ_start]; exact hst, hl⟩

/-! ## The class `y = S (S S)`: the touch at step 4, and `Law2` when `A1` has at most one argument -/

/-- `y = S (S S)`, the simplest `y ≠ S`. -/
def ySS : Tm := .S ⋆ (.S ⋆ .S)

theorem trun_cons_step {f f' : Tm} (hs : thdS f = true) (h : tstep f = some f') (R : List Tm) (n : Nat) :
    trun (n + 1) (ton f R) = trun n (ton f' R) := by
  rw [Nat.add_comm, trun_add n 1, trun_one, thdS_ton, hs, if_pos rfl, tstep_ton h R, Option.bind_some]

/-- **The touch for `y = S (S S)`**, for every `A1`: four steps give `A1 N A2 W R…` with `N = x d A1` and
`W = N (A1 N) A2`; the only bare `N` not inside a signed item is the last argument of the head item `A1 N`. -/
theorem ySS_touch (d : Nat) (A1 A2 : Tm) (R : List Tm) :
    trun 4 (startT d ySS A1 A2 R) =
      some (ton (A1 ⋆ (.x d ⋆ A1)) (A2 :: (.x d ⋆ A1 ⋆ (A1 ⋆ (.x d ⋆ A1)) ⋆ A2) :: R)) := by
  unfold startT ySS
  rw [show (4 : Nat) = 3 + 1 from rfl, trun_cons_step rfl rfl, trun_cons_step rfl rfl,
    trun_cons_step rfl rfl]
  rw [show ton (.S ⋆ (A1 ⋆ (.x d ⋆ A1)) ⋆ (.x d ⋆ A1 ⋆ (A1 ⋆ (.x d ⋆ A1)))) (A2 :: R) =
      ton (.S ⋆ (A1 ⋆ (.x d ⋆ A1)) ⋆ (.x d ⋆ A1 ⋆ (A1 ⋆ (.x d ⋆ A1))) ⋆ A2) R from rfl,
    trun_cons_step rfl rfl]
  rfl

theorem trun_cons_step2 {f a f' : Tm} (hs : thdS (f ⋆ a) = true) (h : tstep (f ⋆ a) = some f')
    (R : List Tm) (n : Nat) : trun (n + 1) (ton f (a :: R)) = trun n (ton f' R) :=
  trun_cons_step hs h R n

open LawTwo (Ok2 OK ok2_ton law2_of_frozen_at)
theorem trun_cons_step3 {f a b f' : Tm} (hs : thdS (f ⋆ a ⋆ b) = true) (h : tstep (f ⋆ a ⋆ b) = some f')
    (R : List Tm) (n : Nat) : trun (n + 1) (ton f (a :: b :: R)) = trun n (ton f' R) :=
  trun_cons_step hs h R n


/-- **`Law2` for `y = S (S S)`, `A1 = S f`** (any `f` free of `x d`; every `v`): the fifth step
`S f N A2 W … → f A2 (N A2) W …` applies the last bare copy to `A2`. -/
theorem law2_ySS_Sf {d v : Nat} {f A2 : Tm} {R : List Tm} (hf : occ d f = false) (h2 : occ d A2 = false)
    (hR : ∀ r ∈ R, occ d r = false) : Law2 d v ySS (.S ⋆ f) A2 R := by
  have hs : trun 5 (startT d ySS (.S ⋆ f) A2 R) = some (ton (f ⋆ A2 ⋆ (.x d ⋆ (.S ⋆ f) ⋆ A2))
      ((.x d ⋆ (.S ⋆ f) ⋆ (.S ⋆ f ⋆ (.x d ⋆ (.S ⋆ f))) ⋆ A2) :: R)) := by
    rw [show (5 : Nat) = 1 + 4 from rfl, trun_add 1 4, ySS_touch, Option.bind_some,
      show (1 : Nat) = 0 + 1 from rfl, trun_cons_step2 rfl rfl]
    rfl
  refine law2_of_frozen_at hs ?_
  have hfA : occ d (f ⋆ A2) = false := by simp only [occ, hf, h2, Bool.or_false]
  have hne : f ⋆ A2 ≠ .x d ⋆ (.S ⋆ f) := by
    intro e; injection e with e1; rw [e1] at hf; simp [occ] at hf
  have hW : Ok2 d (.S ⋆ f) (OK d v A2) false
      (.x d ⋆ (.S ⋆ f) ⋆ (.S ⋆ f ⋆ (.x d ⋆ (.S ⋆ f))) ⋆ A2) :=
    .app (by intro e; injection e with e1; cases e1) (.node (Or.inr (Or.inr (by simp [occ]))))
      (.free h2)
  refine ok2_ton _ (.app hne (.free hfA) (.node (Or.inl rfl))) (by simp [targs]) ?_
  intro r hr
  rcases List.mem_cons.1 hr with e | e
  · exact e ▸ hW
  · exact .free (hR r e)

/-- **`Law2` for `y = S (S S)`, `A1 = S`**: the fifth step is the arrival `N W (A2 W) R…`, `B2 = W` signed; the
only bare copy is gone. -/
theorem law2_ySS_S {d v : Nat} {A2 : Tm} {R : List Tm} (h2 : occ d A2 = false)
    (hR : ∀ r ∈ R, occ d r = false) : Law2 d v ySS .S A2 R := by
  have hs : trun 5 (startT d ySS .S A2 R) = some (ton (.x d ⋆ .S ⋆ (.x d ⋆ .S ⋆ (.S ⋆ (.x d ⋆ .S)) ⋆ A2)
      ⋆ (A2 ⋆ (.x d ⋆ .S ⋆ (.S ⋆ (.x d ⋆ .S)) ⋆ A2))) R) := by
    rw [show (5 : Nat) = 1 + 4 from rfl, trun_add 1 4, ySS_touch, Option.bind_some,
      show (1 : Nat) = 0 + 1 from rfl, trun_cons_step3 rfl rfl]
    rfl
  refine law2_of_frozen_at hs ?_
  have hW : Ok2 d .S (OK d v A2) false (.x d ⋆ .S ⋆ (.S ⋆ (.x d ⋆ .S)) ⋆ A2) :=
    .app (by intro e; injection e with e1; cases e1) (.node (Or.inr (Or.inr (by simp [occ]))))
      (.free h2)
  have hA : A2 ≠ .x d ⋆ .S := by intro e; rw [e] at h2; simp [occ] at h2
  refine ok2_ton R (.app (by intro e; injection e with e1; cases e1)
    (.node (Or.inr (Or.inr (by simp [occ])))) (.app hA (.free h2) hW)) (by simp [targs]) ?_
  exact fun r hr => .free (hR r hr)

/-! ## Designs tried (kernel): `d = 0`, `A2 = x 2`, `R = [x 3]` -/

/-- The second argument of an arrival-shaped term, if any. -/
def B2of (t : Tm) : Option Tm :=
  match targs t with
  | _ :: b :: _ => some b
  | _ => none

/-- The run of design `(y, A1)`. -/
def run0 (y A1 : Tm) : Tm := startT 0 y A1 (.x 2) [.x 3]

def SSt : Tm := .S ⋆ .S
/-- `A1 = S (S S) S` (two arguments; the `UntouchedSuffix.unsigned_item` head item). -/
def A1a : Tm := .S ⋆ SSt ⋆ .S
def A1b : Tm := .S ⋆ SSt ⋆ SSt
def A1c : Tm := .S ⋆ ySS ⋆ .S
def A1d : Tm := .S ⋆ SSt ⋆ ySS
def A1e : Tm := .S ⋆ (.S ⋆ .S ⋆ .S) ⋆ .S

/-- D1 (`y = S (S S)`, `A1 = S (S S) S`): arrival at step 8 with `B2` signed; the run stops. -/
theorem d1_fate : (trun 8 (run0 ySS A1a)).map thd = some (.x 0) ∧
    ((trun 8 (run0 ySS A1a)).bind B2of).map (occ 0) = some true ∧ trun 9 (run0 ySS A1a) = none := by
  decide +kernel
/-- D2 (`A1 = S (S S) (S S)`): stalls at step 9 with head `x 2`, no arrival. -/
theorem d2_fate : (trun 9 (run0 ySS A1b)).map thd = some (.x 2) ∧ trun 10 (run0 ySS A1b) = none := by
  decide +kernel
/-- D3 (`A1 = S (S (S S)) S`): arrival at step 8, `B2` signed. -/
theorem d3_fate : (trun 8 (run0 ySS A1c)).map thd = some (.x 0) ∧
    ((trun 8 (run0 ySS A1c)).bind B2of).map (occ 0) = some true := by
  decide +kernel
/-- D4 (`A1 = S (S S) (S (S S))`): arrival at step 10, `B2 = x 2` frozen. -/
theorem d4_fate : (trun 10 (run0 ySS A1d)).map thd = some (.x 0) ∧
    (trun 10 (run0 ySS A1d)).bind B2of = some (.x 2) := by
  decide +kernel
/-- D5 (`A1 = S (S S S) S`): arrival at step 7, `B2` signed. -/
theorem d5_fate : (trun 7 (run0 ySS A1e)).map thd = some (.x 0) ∧
    ((trun 7 (run0 ySS A1e)).bind B2of).map (occ 0) = some true := by
  decide +kernel
/-- D6 (`y = S (S S) (S S)`, `A1 = S (S S) S`): arrival at step 6, before the touch, `B2` signed. -/
theorem d6_fate : (trun 6 (run0 (.S ⋆ SSt ⋆ SSt) A1a)).map thd = some (.x 0) ∧
    ((trun 6 (run0 (.S ⋆ SSt ⋆ SSt) A1a)).bind B2of).map (occ 0) = some true := by
  decide +kernel
/-- D7 (`y = S (S (S S))`, `A1 = S (S S) S`): arrival at step 5, `B2` signed. -/
theorem d7_fate : (trun 5 (run0 (.S ⋆ ySS) A1a)).map thd = some (.x 0) ∧
    ((trun 5 (run0 (.S ⋆ ySS) A1a)).bind B2of).map (occ 0) = some true := by
  decide +kernel
/-- D8 (`y = S (S S) S`, `A1 = S (S S) S`): arrival at step 18, `B2` signed. -/
theorem d8_fate : (trun 18 (run0 (.S ⋆ SSt ⋆ .S) A1a)).map thd = some (.x 0) ∧
    ((trun 18 (run0 (.S ⋆ SSt ⋆ .S) A1a)).bind B2of).map (occ 0) = some true := by
  decide +kernel

/-- The window of `u` is a leak for `d = 0`, `F = [x 2, x 3]` (a Boolean test). -/
def leakB (u : Tm) : Bool :=
  match targs u with
  | p :: q :: c :: _ => thdS u && occ 0 p && [Tm.x 2, .x 3].contains q && [Tm.x 2, .x 3].contains c
  | _ => false

/-- No leak window in the first `n + 1` terms of the run from `t`. -/
def noLeak (n : Nat) (t : Tm) : Bool :=
  (List.range (n + 1)).all fun k => match trun k t with
    | some u => !leakB u
    | none => true

/-- **None of the eight design runs passes a leak window** (each checked to its last term). -/
theorem designs_no_leak : noLeak 8 (run0 ySS A1a) && noLeak 9 (run0 ySS A1b) && noLeak 8 (run0 ySS A1c) &&
    noLeak 10 (run0 ySS A1d) && noLeak 7 (run0 ySS A1e) && noLeak 6 (run0 (.S ⋆ SSt ⋆ SSt) A1a) &&
    noLeak 5 (run0 (.S ⋆ ySS) A1a) && noLeak 18 (run0 (.S ⋆ SSt ⋆ .S) A1a) = true := by
  decide +kernel

/-- **The leak is sharp** (a hand-made term, not a run from `startT`): `S (S N) A2 A2` (`N = x 0 S`, `A2 = x 2`)
is itself a leak window for `F = [x 2, x 3]` (`p = S N` signed, `q = c = A2`; the `Leak` conjunct below), and it is tidy (checked in the review scratch, not stated here); one step later the window
`S N A2 (A2 A2)` is BAD: `c = A2 A2` is free of `x 0`, carries `x 2`, and is not `A2`. -/
theorem leak_sharp : trun 1 (.S ⋆ (.S ⋆ (.x 0 ⋆ .S)) ⋆ .x 2 ⋆ .x 2) =
    some (ton .S [.x 0 ⋆ .S, .x 2, .x 2 ⋆ .x 2]) ∧
    LawTwo.BadWin 0 2 .S (.x 2) (.x 0 ⋆ .S) (.x 2) (.x 2 ⋆ .x 2) ∧
    Leak 0 [.x 2, .x 3] (.S ⋆ (.x 0 ⋆ .S)) (.x 2) (.x 2) := by
  refine ⟨by decide +kernel, ⟨Or.inl rfl, by decide, by decide, by decide⟩, by decide⟩

end BadWindow
