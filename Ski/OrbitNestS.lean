import Ski.OrbitCouple
open Term

/-!
# OrbitNestS: nesting in pure S, the peel-order obstruction (Goal D, outcome (iii))

Target of Goal D: a checked `OrbitNest.NCert` on a pure-S term with `GenuineNested`, the inner loop driven by a
consumed outer counter.  NOT reached: no such certificate is built here.  This module carries the construction
as far as it goes and proves where it fails.

WHAT WORKS (kernel-checked open runs; template `h P K`, inner context `M [·]`, `M = S(SS)`).
* `try_block`: the inner block `M h' P K →³ h' P K (P (h' P) K)`, with `K = g Y` (`cTry`, the `NCert` contract
  `ibStart → ibEnd`); `try_block'` for the template `h K P`.
* `noPeel_frame`: `S M M P K →⁴ P (M P) K (M P (P (M P)) K)`: the inner counter restarts at `P` and `P` gains
  one layer, but `K` (the outer counter) is not opened.
* `restart_block`, `restart_frame` (exhibit `cRestart`, template `E' h (g w (E' P))`, `Y` absent): the block
  checks, and a 10-step run from the `NCert` frame start opens one outer layer and restarts the inner counter at
  `P`, but leaves `P` unchanged (`top[h := P]`, not `top[h := P, P := ictx[P]]`).  So the peel and the restart
  can be had together and the increment and the restart can be had together; all three were not obtained.

THE FAILING STEP.  The inner frame `ifStart → ifEnd` of `NCert` must open the outer counter (`g := octx[g']`)
and end at `top[h := P, P := ictx[P]]`, with `P` at the head when `h` heads the template.  The outer layer can
only fire at the head; what it leaves there blocks `P`.

PROVED LAWS (each: `trun c.ifr c.ifStart ≠ some c.ifEnd`, for EVERY `ifr`, `ifpush`, bases and the other data;
hence `check c t = false` for every `t`, `not_checked_of_no_frame`, `not_genuine_of_no_frame`).
* `unit_law` (general form).  If every occurrence of `g` in the template lies in a copy of a unit `U`
  (`Good 0 U top`), `g` occurs, `h` heads the template, the fired unit `N = U[g := octx[g'], h := ibase]` has no
  `g'` in function position while `U[h := P, P := ictx[P]]` has one, and `NoReturn N` (from `N l…` no open head
  run reaches a term with head `P`), then the inner frame fails.  `ga_law`: the same for units `U = g a`.
* `baton_law` (`h` heads the template: `thd c.top = x 2`).  Outer context `S y [·]`, EVERY closed `y`, unit
  `g a` with `a` variable-headed and free of `g`, `h`, `P` (e.g. `a = Y`): after the layer fires, `S y g' a l… →
  y a (g' a) l…`, two variable-headed items stand in front of every `P` (`OrbitCouple.two_items`), so `P` never
  reaches the head (`noReturn_baton`).  Plan step 2 for every closed `y`, templates `h P (g Y)` and `h (g Y) P`:
  `try_no_frame`, `try_no_frame'` (no search needed).
* `reentryM_law` (`h` heads the template: `thd c.top = x 2`).  Outer context `M [·]`, unit `g a`, any `a` free
  of `g`, `P`: `M g' a r →³ g' a r (a (g' a) r)`, the unit re-enters the driver, `g'` is at the head
  (`noReturn_M`).  Plan step 3 ("same alphabet", `K = g w`, `w` closed) for the templates `h P (g w)` and
  `h (g w) P`, every closed `w`: `step3_no_frame`.  These two templates have no `Y` (so they fail `GenuineNested` on `occ 1` anyway); `reentryM_law` itself also covers the `Y`-bearing variants such as `h P (g w Y)`, which are not packaged.
* Plan step 1 ("two clocks from c21", zero holes; templates `h P (g Y)` and `h (g Y) P`, so `h` heads the
  template: `thd c.top = x 2`).  The context `S (S(SSS)) [·]` of `MultiCounter.Ex21.c21` (base `E E`) is of the
  form `S y [·]` and falls under `baton_law`: `ex21_ctx`, `step1_no_frame`.  The other certificate of that
  name, `MultiCert.c21`, has the context `E [·]` with `E = M (M (S S M))` (`mc21_ctx`); for it `reentryE_law`
  (`h` heads the template; unit `g a`): `E g' a →⁸ g' a (M g' a) …`, the layer rebuilds c21's own block and
  re-enters the driver (`noReturn_E`); packaged as `step1E_no_frame`.
* `bare_law` (NO head condition).  Outer context `S y [·]`, unit `g w` with `y`, `w` closed: along the
  whole frame run the peeled unit `g' w` is an argument only of CLOSED functions (`Inv`, `inv_trun`,
  `bad_of_inv`); so a template in which `g w` is an argument of a variable-carrying function (`bad w`), such as
  `h P (g w)` or `h (g w) P`, has no inner frame.  `bare_law_top` states the hypothesis on `c.top`.
* `bareg_law` (NO head condition, no condition on how `g` occurs).  Outer context `S y [·]`, `y` closed: the
  frame start has every `g'` inside `S y g'`, and no head step makes `g'` the argument of another function
  (`arg0`, `arg0_tstep`); so a template with a bare `g` (an argument of a function other than `S y`) has no
  inner frame.  Instances `bareg_no_frame` (`h P g Y`), `bareg_no_frame'` (`h g P Y`).
* Only `bare_law` and `bareg_law` need no head.  `unit_law`, `ga_law`, `baton_law`, `reentryM_law`,
  `reentryE_law` and the step instances assume `thd c.top = x 2`.  `head_of_block`, `genuine_head`: for a
  genuinely nested certificate the head of the template is `h` or `S` (under any other head the block is stuck);
  so that hypothesis excludes closed (`S`-headed) templates only.
* The near miss has no frame: `restart_no_frame : ∀ ifr, trun ifr cRestart.ifStart ≠ some cRestart.ifEnd` (by
  computation on this one exhibit, whose `ifpush` is `[]`).  Its outer context `S S [·]` is in the family `S y [·]` of `baton_law`, but
  its template has a closed head and the unit `g w (E' P)`: NO general law here covers that shape.
* Idea 6: `lastOcc_tstep`, `lastOcc_trun`: the list of variables in order of last occurrence is invariant along
  open head runs (a necessary filter; it does not by itself exclude the templates above).

SCOPE.  Each law shows that `check` fails, so no class here has a checked member: this is outcome (iii) for the
plan's named templates, not outcome (i).

NOT PROVED / OPEN.  Units in which `g w` is wrapped by a closed function (`c (g w)`) or extended (`g w a`, `a`
closed or not), `S`-headed (closed-head) templates other than through `bare_law` / `bareg_law`, outer contexts
other than `S y [·]`, `M [·]` and c21's, bare-`g` templates under an outer context not of the form `S y [·]`,
and templates mixing unit shapes, are not covered.  The hand analysis in `notes/P3-B-image.md` (Goal D) argues
that the same order conflict persists there ([H], not mechanized).  No claim that no pure-S term has a
`GenuineNested` certificate; nothing about universality.
-/

namespace OrbitImage.OrbitNestS
open StallLaw (Tm cl trun tstep thdS ton thd thd_ton)
open RoundCert (subst fill)
open OrbitImage.VarLaw (occ occ_app occ_trun occ_tstep occ_cl occ_subst)
open OrbitImage.OrbitCouple (Good good_app_inv good_var tvh two_items thdS_ton tstep_ton trun_ton ton_append
  thdS_of_tvh occ_of_closed closed_tstep)
open OrbitNest (NCert check sub4)

/-! ## Heads and function positions -/

theorem thd_of_thdS : ∀ {t : Tm}, thdS t = true → thd t = .S
  | .S, _ => rfl
  | .app f _, h => thd_of_thdS (t := f) h
  | .K, h | .I, h | .x _, h => by cases h

theorem occ_of_thd {j : Nat} : ∀ {t : Tm}, thd t = .x j → occ j t = true
  | .x i, h => by
    have h' : Tm.x i = Tm.x j := h
    injection h' with e
    subst e
    show decide (i = i) = true
    exact decide_eq_true rfl
  | .app f a, h => by
    show (occ j f || occ j a) = true
    rw [occ_of_thd (t := f) h]; rfl
  | .S, h | .K, h | .I, h => by cases h

theorem thd_subst (s : Nat → Tm) {i : Nat} : ∀ {t : Tm}, thd t = .x i → thd (subst s t) = thd (s i)
  | .x j, h => by
    have h' : Tm.x j = Tm.x i := h
    injection h' with e
    subst e; rfl
  | .app f _, h => thd_subst s (t := f) h
  | .S, h | .K, h | .I, h => by cases h

/-- `x 0` occurs in function position (applied to an argument). -/
def fn0 : Tm → Bool
  | .app f a => decide (f = .x 0) || fn0 f || fn0 a
  | _ => false

theorem fn0_app (f a : Tm) : fn0 (.app f a) = (decide (f = .x 0) || fn0 f || fn0 a) := rfl

theorem occ_of_fn0 : ∀ {t : Tm}, fn0 t = true → occ 0 t = true
  | .app f a, h => by
    rw [fn0_app] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    show (occ 0 f || occ 0 a) = true
    rcases h with (e | h1) | h2
    · rw [e]; rfl
    · rw [occ_of_fn0 h1]; rfl
    · rw [occ_of_fn0 h2, Bool.or_true]
  | .S, h | .K, h | .I, h | .x _, h => by cases h

theorem fn0_false_of_occ {t : Tm} (h : occ 0 t = false) : fn0 t = false := by
  cases hf : fn0 t with
  | false => rfl
  | true => rw [occ_of_fn0 hf] at h; cases h

theorem fn0_app_false {f a : Tm} (hf : f ≠ .x 0) (h1 : fn0 f = false) (h2 : fn0 a = false) :
    fn0 (.app f a) = false := by
  rw [fn0_app, decide_eq_false hf, h1, h2]; rfl

theorem fn0_app_left {f : Tm} (a : Tm) (h : fn0 f = true) : fn0 (.app f a) = true := by
  rw [fn0_app, h, Bool.or_true, Bool.true_or]

theorem fn0_app_right (f : Tm) {a : Tm} (h : fn0 a = true) : fn0 (.app f a) = true := by
  rw [fn0_app, h, Bool.or_true]

theorem fn0_ton : ∀ (l : List Tm) {t : Tm}, fn0 t = true → fn0 (ton t l) = true
  | [], _, h => h
  | a :: l, t, h => fn0_ton l (t := .app t a) (fn0_app_left a h)

/-- A term all of whose `x 0` lie inside copies of `N` has no `x 0` in function position, if `N` has none. -/
theorem fn0_of_good {N : Tm} (hNx : N ≠ .x 0) (hN0 : fn0 N = false) {t : Tm} (h : Good 0 N t) :
    fn0 t = false := by
  induction h with
  | @free t h0 => exact fn0_false_of_occ h0
  | node => exact hN0
  | @app f a gf _ ihf iha =>
    exact fn0_app_false (fun e => hNx (good_var (e ▸ gf))) ihf iha

theorem occ0_subst (s : Nat → Tm) (hs : ∀ i, i ≠ 0 → occ 0 (s i) = false) {t : Tm} (h0 : occ 0 t = false) :
    occ 0 (subst s t) = false := by
  cases ho : occ 0 (subst s t) with
  | false => rfl
  | true =>
    obtain ⟨l, hl, hsl⟩ := occ_subst 0 s t ho
    cases l with
    | zero => rw [h0] at hl; cases hl
    | succ k => rw [hs (k + 1) (Nat.succ_ne_zero k)] at hsl; cases hsl

theorem good_subst {U : Tm} (s : Nat → Tm) (hs : ∀ i, i ≠ 0 → occ 0 (s i) = false) {t : Tm}
    (h : Good 0 U t) : Good 0 (subst s U) (subst s t) := by
  induction h with
  | @free t h0 => exact Good.free (occ0_subst s hs h0)
  | node => exact Good.node
  | @app f a _ _ ihf iha => exact Good.app ihf iha

theorem fn0_subst_of_good {U : Tm} (s : Nat → Tm) (hU : fn0 (subst s U) = true) {t : Tm}
    (h : Good 0 U t) : occ 0 t = true → fn0 (subst s t) = true := by
  induction h with
  | @free t h0 => intro ho; rw [h0] at ho; cases ho
  | node => intro _; exact hU
  | @app f a _ _ ihf iha =>
    intro ho
    rcases occ_app.1 ho with h1 | h1
    · exact fn0_app_left _ (ihf h1)
    · exact fn0_app_right _ (iha h1)

/-! ## A run keeps `Good` until the unit fires -/

/-- One head step keeps `Good d N`, unless the term is `N l…` (the unit is at the head). -/
theorem good_or_fire {d : Nat} {N : Tm} :
    ∀ {t t' : Tm}, tstep t = some t' → Good d N t → Good d N t' ∨ ∃ l, t = ton N l
  | .app f a, t', h, hg => by
    rcases good_app_inv hg f a rfl with e | ⟨gf, ga⟩
    · exact Or.inr ⟨[], e⟩
    · rw [MultiCounter.tstep_app] at h
      cases hf : tstep f with
      | some f' =>
        rw [hf] at h; simp only [Option.some.injEq] at h; subst h
        rcases good_or_fire hf gf with g' | ⟨l, e⟩
        · exact Or.inl (.app g' ga)
        · refine Or.inr ⟨l ++ [a], ?_⟩
          rw [e, ← ton_append]; rfl
      | none =>
        rw [hf] at h
        match f, h, gf with
        | .app (.app .S y) z, h, gf =>
          simp only [Option.some.injEq] at h; subst h
          rcases good_app_inv gf _ _ rfl with e | ⟨g1, gz⟩
          · refine Or.inr ⟨[a], ?_⟩
            rw [← e]; rfl
          · rcases good_app_inv g1 _ _ rfl with e | ⟨_, gy⟩
            · refine Or.inr ⟨[z, a], ?_⟩
              rw [← e]; rfl
            · exact Or.inl (.app (.app gy ga) (.app gz ga))
        | .S, h, _ | .K, h, _ | .I, h, _ | .x _, h, _ => simp at h
        | .app .S _, h, _ | .app .K _, h, _ | .app .I _, h, _ | .app (.x _) _, h, _ => simp at h
        | .app (.app .K _) _, h, _ | .app (.app .I _) _, h, _ | .app (.app (.x _) _) _, h, _ => simp at h
        | .app (.app (.app _ _) _) _, h, _ => simp at h
  | .S, _, h, _ | .K, _, h, _ | .I, _, h, _ | .x _, _, h, _ => by simp [tstep] at h

/-- An open head run keeps `Good d N`, or passes through `N l…` (and the end is reached from there). -/
theorem run_good_or_fire {d : Nat} {N : Tm} :
    ∀ {n : Nat} {t v : Tm}, trun n t = some v → Good d N t → Good d N v ∨ ∃ m l, trun m (ton N l) = some v
  | 0, t, v, h, hg => by
    simp only [trun, Option.some.injEq] at h; subst h; exact Or.inl hg
  | n + 1, t, v, h, hg => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        rcases good_or_fire h1 hg with g1 | ⟨l, e⟩
        · simp only [trun, hs, h1, if_true, Option.bind_some] at h
          exact run_good_or_fire h g1
        · rw [e] at h
          exact Or.inr ⟨n + 1, l, h⟩

/-! ## The unit law -/

/-- From `N l…` no open head run reaches a term with head `P = x 3`. -/
def NoReturn (N : Tm) : Prop := ∀ (m : Nat) (l : List Tm) (v : Tm), trun m (ton N l) = some v → thd v ≠ .x 3

/-- The substitution of the inner frame start: `g := octx[g]`, `h := ibase`. -/
def frameSub (c : NCert) : Nat → Tm := sub4 (fill c.octx (.x 0)) (.x 1) (cl c.ibase) (.x 3)

/-- The substitution of the inner frame end: `h := P`, `P := ictx[P]`. -/
def endSub (c : NCert) : Nat → Tm := sub4 (.x 0) (.x 1) (.x 3) (fill c.ictx (.x 3))

theorem frameSub_free (c : NCert) : ∀ i, i ≠ 0 → occ 0 (frameSub c i) = false
  | 0, h => absurd rfl h
  | 1, _ => rfl
  | 2, _ => occ_cl 0 c.ibase
  | 3, _ => rfl
  | i + 4, _ => by
    show decide (i + 4 = 0) = false
    exact decide_eq_false (Nat.succ_ne_zero _)

/-- **Unit law.**  Every `g` of the template inside a copy of `U`; `g` occurs; `h` heads the template; the fired
unit `N` has no `g'` in function position, the end unit has one; from `N l…` the head never becomes `P`.  Then
the inner frame of the `NCert` contract fails, whatever `ifr`, `ifpush` and the other data. -/
theorem unit_law (c : NCert) (U : Tm) (hG : Good 0 U c.top) (ho : occ 0 c.top = true) (hh : thd c.top = .x 2)
    (hNx : subst (frameSub c) U ≠ .x 0) (hN0 : fn0 (subst (frameSub c) U) = false)
    (hU : fn0 (subst (endSub c) U) = true) (hR : NoReturn (subst (frameSub c) U)) :
    trun c.ifr c.ifStart ≠ some c.ifEnd := by
  intro h
  have g0 : Good 0 (subst (frameSub c) U) c.ifStart := good_subst (frameSub c) (frameSub_free c) hG
  rcases run_good_or_fire h g0 with g1 | ⟨m, l, hm⟩
  · have f1 := fn0_of_good hNx hN0 g1
    have f2 : fn0 c.ifEnd = true := fn0_ton c.ifpush (fn0_subst_of_good (endSub c) hU hG ho)
    rw [f2] at f1; cases f1
  · apply hR m l _ hm
    show thd (ton (subst (endSub c) c.top) c.ifpush) = .x 3
    rw [thd_ton, thd_subst (endSub c) hh]; rfl

/-- **Unit law for units `g a`** (`a` free of `g`). -/
theorem ga_law (c : NCert) (a : Tm) (ha0 : occ 0 a = false) (hG : Good 0 (.app (.x 0) a) c.top)
    (ho : occ 0 c.top = true) (hh : thd c.top = .x 2)
    (hne : fill c.octx (.x 0) ≠ .x 0) (hfn : fn0 (fill c.octx (.x 0)) = false)
    (hR : NoReturn (.app (fill c.octx (.x 0)) (subst (frameSub c) a))) :
    trun c.ifr c.ifStart ≠ some c.ifEnd := by
  refine unit_law c (.app (.x 0) a) hG ho hh ?_ ?_ ?_ hR
  · intro e
    have e' : Tm.app (fill c.octx (.x 0)) (subst (frameSub c) a) = Tm.x 0 := e
    cases e'
  · exact fn0_app_false hne hfn (fn0_false_of_occ (occ0_subst _ (frameSub_free c) ha0))
  · show fn0 (Tm.app (.x 0) (subst (endSub c) a)) = true
    rw [fn0_app, decide_eq_true rfl]; rfl

theorem not_checked_of_no_frame {c : NCert} (h : trun c.ifr c.ifStart ≠ some c.ifEnd) (t : Term) :
    check c t = false := by
  cases hc : check c t with
  | false => rfl
  | true =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact absurd hc.1.1.1.2 h

theorem not_genuine_of_no_frame {c : NCert} (h : trun c.ifr c.ifStart ≠ some c.ifEnd) (t : Term) :
    ¬ Nested c t ∧ ¬ Genuine.GenuineNested c t := by
  have hc := not_checked_of_no_frame h t
  refine ⟨fun hn => ?_, fun hg => ?_⟩
  · rw [hn.1] at hc; cases hc
  · rw [hg.1.1] at hc; cases hc

/-! ## `NoReturn`, case 1: the baton (context `S y [·]`, unit `g a`, `a` variable-headed) -/

/-- After `S y g' a l… → y a (g' a) l…` two variable-headed items stand in front of `l`: the head never
becomes `P`. -/
theorem noReturn_baton {y a : Tm} (hy : hasVar y = false) (ha : tvh a = true) (ha3 : occ 3 a = false) :
    NoReturn (.app (.app (.app .S y) (.x 0)) a) := by
  intro m l v h hd
  cases m with
  | zero =>
    simp only [trun, Option.some.injEq] at h
    rw [← h, thd_ton] at hd
    have hd' : Tm.S = Tm.x 3 := hd
    cases hd'
  | succ n =>
    have hs : thdS (ton (.app (.app (.app .S y) (.x 0)) a) l) = true := by rw [thdS_ton]; rfl
    have st : tstep (ton (.app (.app (.app .S y) (.x 0)) a) l) =
        some (ton (.app (.app y a) (.app (.x 0) a)) l) := tstep_ton rfl l
    simp only [trun, hs, st, if_true, Option.bind_some] at h
    have o3 : occ 3 v = true := occ_of_thd hd
    have oi : occ 3 (Tm.app (.x 0) a) = false := by
      show (occ 3 (.x 0) || occ 3 a) = false
      rw [ha3]; rfl
    cases l with
    | nil =>
      have h0 : occ 3 (Tm.app (.app y a) (.app (.x 0) a)) = true := occ_trun 3 h o3
      have h1 : occ 3 (Tm.app (.app y a) (.app (.x 0) a)) = false := by
        show ((occ 3 y || occ 3 a) || occ 3 (Tm.app (.x 0) a)) = false
        rw [occ_of_closed 3 hy, ha3, oi]; rfl
      rw [h1] at h0; cases h0
    | cons H l' =>
      obtain ⟨pre, l'', e, hp⟩ := two_items 3 H l' n y a (.app (.x 0) a) v hy ha rfl ha3 oi h
      rw [e, thd_ton] at hd
      rw [occ_of_thd hd] at hp; cases hp

theorem tvh_subst_frame (c : NCert) : ∀ {a : Tm}, tvh a = true → occ 0 a = false → occ 2 a = false →
    tvh (subst (frameSub c) a) = true
  | .x 0, _, h0, _ => Bool.noConfusion (show true = false from h0)
  | .x 1, _, _, _ => rfl
  | .x 2, _, _, h2 => Bool.noConfusion (show true = false from h2)
  | .x 3, _, _, _ => rfl
  | .x (_ + 4), _, _, _ => rfl
  | .app f b, h, h0, h2 => by
    simp only [occ, Bool.or_eq_false_iff] at h0 h2
    exact tvh_subst_frame c (a := f) h h0.1 h2.1
  | .S, h, _, _ | .K, h, _, _ | .I, h, _, _ => by cases h

theorem occ3_subst_frame (c : NCert) {a : Tm} (ha0 : occ 0 a = false) (ha3 : occ 3 a = false) :
    occ 3 (subst (frameSub c) a) = false := by
  cases ho : occ 3 (subst (frameSub c) a) with
  | false => rfl
  | true =>
    obtain ⟨l, hl, hsl⟩ := occ_subst 3 (frameSub c) a ho
    match l, hl, hsl with
    | 0, hl, _ => rw [ha0] at hl; cases hl
    | 1, _, hsl => exact Bool.noConfusion (show false = true from hsl)
    | 2, _, hsl =>
      have : occ 3 (frameSub c 2) = false := occ_cl 3 c.ibase
      rw [this] at hsl; cases hsl
    | 3, hl, _ => rw [ha3] at hl; cases hl
    | k + 4, _, hsl =>
      have : occ 3 (frameSub c (k + 4)) = false := by
        show decide (k + 4 = 3) = false
        exact decide_eq_false (by omega)
      rw [this] at hsl; cases hsl

/-- **Baton law** (plan step 2, every closed `y`).  Outer context `S y [·]`; every `g` of the template in a unit
`g a` with `a` variable-headed and free of `g`, `h`, `P`; `h` heads the template: no inner frame. -/
theorem baton_law (c : NCert) (y a : Tm) (hy : hasVar y = false)
    (hctx : fill c.octx (.x 0) = .app (.app .S y) (.x 0))
    (ha : tvh a = true) (ha0 : occ 0 a = false) (ha2 : occ 2 a = false) (ha3 : occ 3 a = false)
    (hG : Good 0 (.app (.x 0) a) c.top) (ho : occ 0 c.top = true) (hh : thd c.top = .x 2) :
    trun c.ifr c.ifStart ≠ some c.ifEnd := by
  refine ga_law c a ha0 hG ho hh ?_ ?_ ?_
  · rw [hctx]; intro e; cases e
  · rw [hctx]
    exact fn0_app_false (fun e => by cases e)
      (fn0_app_false (fun e => by cases e) rfl (fn0_false_of_occ (occ_of_closed 0 hy))) rfl
  · rw [hctx]
    exact noReturn_baton hy (tvh_subst_frame c ha ha0 ha2) (occ3_subst_frame c ha0 ha3)

/-! ## `NoReturn`, case 2: re-entry (the fired unit runs to a term with a variable head other than `P`) -/

/-- If `u` runs to a term `v0` whose head is not `S`, every run from `u l…` either ends with head `S` or ends
at `v0 l…`. -/
theorem stuck_prefix (l : List Tm) {v0 : Tm} (hs0 : thdS v0 = false) :
    ∀ (m : Nat) {u : Tm}, trun m u = some v0 → ∀ (n : Nat) {v : Tm}, trun n (ton u l) = some v →
      thdS v = true ∨ v = ton v0 l
  | 0, u, hm, n, v, hn => by
    simp only [trun, Option.some.injEq] at hm
    cases n with
    | zero =>
      simp only [trun, Option.some.injEq] at hn
      rw [hm] at hn; exact Or.inr hn.symm
    | succ k =>
      have hs : thdS (ton u l) = false := by rw [thdS_ton, hm]; exact hs0
      simp [trun, hs] at hn
  | m + 1, u, hm, n, v, hn => by
    cases hs : thdS u with
    | false => simp [trun, hs] at hm
    | true =>
      cases h1 : tstep u with
      | none => simp [trun, hs, h1] at hm
      | some u1 =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at hm
        cases n with
        | zero =>
          simp only [trun, Option.some.injEq] at hn
          left; rw [← hn, thdS_ton]; exact hs
        | succ k =>
          have hs2 : thdS (ton u l) = true := by rw [thdS_ton]; exact hs
          simp only [trun, hs2, tstep_ton h1 l, if_true, Option.bind_some] at hn
          exact stuck_prefix l hs0 m hm k hn

/-- **Re-entry.**  If `N` is free of `P` and, for every further argument `r`, `N r` runs to a term whose head
is neither `S` nor `P`, then `NoReturn N`. -/
theorem noReturn_reentry {N : Tm} (h3 : occ 3 N = false)
    (hr : ∀ r, ∃ m v0, trun m (.app N r) = some v0 ∧ thdS v0 = false ∧ thd v0 ≠ .x 3) : NoReturn N := by
  intro n l v h hd
  cases l with
  | nil =>
    have h0 : occ 3 N = true := occ_trun 3 h (occ_of_thd hd)
    rw [h3] at h0; cases h0
  | cons r l' =>
    obtain ⟨m, v0, hm, hs0, hd0⟩ := hr r
    rcases stuck_prefix l' hs0 m hm n h with hs | e
    · rw [thd_of_thdS hs] at hd; cases hd
    · rw [e, thd_ton] at hd; exact hd0 hd

/-- `M = S(SS)`. -/
def Mt : Tm := .app .S (.app .S .S)

/-- `E' = M (S S M)`, the head of c21's second template. -/
def Et : Tm := .app Mt (.app (.app .S .S) Mt)

theorem x0_ne_x3 : Tm.x 0 ≠ Tm.x 3 := fun h => absurd (Tm.x.inj h) (by decide)

/-- `M g' a r →³ g' a r (a (g' a) r)`: with outer context `M [·]` the unit `g a` re-enters the driver. -/
theorem noReturn_M (a : Tm) (ha : occ 3 a = false) : NoReturn (.app (.app Mt (.x 0)) a) := by
  apply noReturn_reentry
  · show ((occ 3 Mt || occ 3 (.x 0)) || occ 3 a) = false
    rw [ha]; rfl
  · intro r
    exact ⟨3, .app (.app (.app (.x 0) a) r) (.app (.app a (.app (.x 0) a)) r), rfl, rfl, x0_ne_x3⟩

/-- `E g' a →⁸ g' a (M g' a) (g' (S S M g') a) (g' (E' g') a)` with `E = M E'`: c21's layer rebuilds c21's
block and re-enters the driver. -/
theorem runE (a : Tm) : trun 8 (.app (.app (.app Mt Et) (.x 0)) a) =
    some (.app (.app (.app (.app (.x 0) a) (.app (.app Mt (.x 0)) a))
      (.app (.app (.x 0) (.app (.app (.app .S .S) Mt) (.x 0))) a))
      (.app (.app (.x 0) (.app Et (.x 0))) a)) := rfl

theorem noReturn_E (a : Tm) (ha : occ 3 a = false) : NoReturn (.app (.app (.app Mt Et) (.x 0)) a) := by
  apply noReturn_reentry
  · show ((occ 3 (.app Mt Et) || occ 3 (.x 0)) || occ 3 a) = false
    rw [ha]; rfl
  · intro r
    exact ⟨8, _, trun_ton [r] (runE a), rfl, x0_ne_x3⟩

/-- **Re-entry law, context `M [·]`** (plan step 3, "same alphabet"): unit `g a`, `a` free of `g` and `P`,
`h` at the head: no inner frame. -/
theorem reentryM_law (c : NCert) (a : Tm) (hctx : fill c.octx (.x 0) = .app Mt (.x 0))
    (ha0 : occ 0 a = false) (ha3 : occ 3 a = false)
    (hG : Good 0 (.app (.x 0) a) c.top) (ho : occ 0 c.top = true) (hh : thd c.top = .x 2) :
    trun c.ifr c.ifStart ≠ some c.ifEnd := by
  refine ga_law c a ha0 hG ho hh ?_ ?_ ?_
  · rw [hctx]; intro e; cases e
  · rw [hctx]; rfl
  · rw [hctx]; exact noReturn_M _ (occ3_subst_frame c ha0 ha3)

/-- **Re-entry law, c21's context** (plan step 1, "two clocks from c21"): unit `g a`, `a` free of `g` and `P`,
`h` at the head: no inner frame. -/
theorem reentryE_law (c : NCert) (a : Tm) (hctx : fill c.octx (.x 0) = .app (.app Mt Et) (.x 0))
    (ha0 : occ 0 a = false) (ha3 : occ 3 a = false)
    (hG : Good 0 (.app (.x 0) a) c.top) (ho : occ 0 c.top = true) (hh : thd c.top = .x 2) :
    trun c.ifr c.ifStart ≠ some c.ifEnd := by
  refine ga_law c a ha0 hG ho hh ?_ ?_ ?_
  · rw [hctx]; intro e; cases e
  · rw [hctx]; rfl
  · rw [hctx]; exact noReturn_E _ (occ3_subst_frame c ha0 ha3)

/-- The context of `reentryE_law` is the counter context of `MultiCert.c21`. -/
theorem mc21_ctx : fill MultiCert.c21.ctx (.x 0) = .app (.app Mt Et) (.x 0) := by decide

/-! ## The bare-unit law (context `S y [·]`, unit `g w`, `y` and `w` closed) -/

/-- The invariant of the frame run: every `x 0` lies in an unfired unit `S y g' w`, or in a peeled unit `g' w`
that is applied to an argument or is the argument of a CLOSED function. -/
inductive Inv (y w : Tm) : Tm → Prop
  | free {t : Tm} : occ 0 t = false → Inv y w t
  | old : Inv y w (.app (.app (.app .S y) (.x 0)) w)
  | fnK {a : Tm} : Inv y w a → Inv y w (.app (.app (.x 0) w) a)
  | argK {f : Tm} : hasVar f = false → Inv y w (.app f (.app (.x 0) w))
  | app {f a : Tm} : Inv y w f → Inv y w a → Inv y w (.app f a)

theorem inv_app_inv {y w f a : Tm} (h : Inv y w (.app f a)) :
    (f = .app (.app .S y) (.x 0) ∧ a = w) ∨ (f = .app (.x 0) w ∧ Inv y w a) ∨
      (hasVar f = false ∧ a = .app (.x 0) w) ∨ (Inv y w f ∧ Inv y w a) := by
  cases h with
  | free h0 =>
    simp only [occ, Bool.or_eq_false_iff] at h0
    exact Or.inr (Or.inr (Or.inr ⟨.free h0.1, .free h0.2⟩))
  | old => exact Or.inl ⟨rfl, rfl⟩
  | fnK ha => exact Or.inr (Or.inl ⟨rfl, ha⟩)
  | argK hf => exact Or.inr (Or.inr (Or.inl ⟨hf, rfl⟩))
  | app hf ha => exact Or.inr (Or.inr (Or.inr ⟨hf, ha⟩))

theorem closed_app_inv {f a : Tm} (h : hasVar (.app f a) = false) : hasVar f = false ∧ hasVar a = false := by
  have h' : (hasVar f || hasVar a) = false := h
  revert h'; cases hasVar f <;> cases hasVar a <;> decide

/-- **One head step keeps the invariant** (the firing of a unit included). -/
theorem inv_tstep {y w : Tm} (hy : hasVar y = false) (hw : hasVar w = false) :
    ∀ {t t' : Tm}, tstep t = some t' → Inv y w t → Inv y w t'
  | .app f a, t', h, hi => by
    rw [MultiCounter.tstep_app] at h
    cases hf : tstep f with
    | some f' =>
      rw [hf] at h; simp only [Option.some.injEq] at h; subst h
      rcases inv_app_inv hi with ⟨e, _⟩ | ⟨e, _⟩ | ⟨hc, e⟩ | ⟨i1, i2⟩
      · rw [e] at hf
        have hf' : (none : Option Tm) = some f' := hf
        cases hf'
      · rw [e] at hf
        have hf' : (none : Option Tm) = some f' := hf
        cases hf'
      · rw [e]; exact .argK (closed_tstep hf hc)
      · exact .app (inv_tstep hy hw hf i1) i2
    | none =>
      rw [hf] at h
      match f, h, hi with
      | .app (.app .S A) B, h, hi =>
        simp only [Option.some.injEq] at h; subst h
        rcases inv_app_inv hi with ⟨e, e2⟩ | ⟨e, _⟩ | ⟨hc, e⟩ | ⟨i1, i2⟩
        · injection e with e1 e3
          injection e1 with _ e4
          rw [e2, e3, e4]
          refine .argK ?_
          show (hasVar y || hasVar w) = false
          rw [hy, hw]; rfl
        · injection e with e1 _
          cases e1
        · rw [e]
          have c1 := closed_app_inv hc
          have c2 := closed_app_inv c1.1
          exact .app (.argK c2.2) (.argK c1.2)
        · rcases inv_app_inv i1 with ⟨e, _⟩ | ⟨e, _⟩ | ⟨hc, e⟩ | ⟨j1, j2⟩
          · injection e with e1 _
            cases e1
          · injection e with e1 _
            cases e1
          · rw [e]
            have c1 := closed_app_inv hc
            exact .app (.app (.free (occ_of_closed 0 c1.2)) i2) (.fnK i2)
          · rcases inv_app_inv j1 with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, e⟩ | ⟨_, k2⟩
            · cases e
            · cases e
            · rw [e]; exact .app (.fnK i2) (.app j2 i2)
            · exact .app (.app k2 i2) (.app j2 i2)
      | .S, h, _ | .K, h, _ | .I, h, _ | .x _, h, _ => simp at h
      | .app .S _, h, _ | .app .K _, h, _ | .app .I _, h, _ | .app (.x _) _, h, _ => simp at h
      | .app (.app .K _) _, h, _ | .app (.app .I _) _, h, _ | .app (.app (.x _) _) _, h, _ => simp at h
      | .app (.app (.app _ _) _) _, h, _ => simp at h
  | .S, _, h, _ | .K, _, h, _ | .I, _, h, _ | .x _, _, h, _ => by simp [tstep] at h

theorem inv_trun {y w : Tm} (hy : hasVar y = false) (hw : hasVar w = false) :
    ∀ {n : Nat} {t v : Tm}, trun n t = some v → Inv y w t → Inv y w v
  | 0, t, v, h, hi => by simp only [trun, Option.some.injEq] at h; subst h; exact hi
  | n + 1, t, v, h, hi => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        exact inv_trun hy hw h (inv_tstep hy hw h1 hi)

theorem inv_of_good {y w t : Tm} (h : Good 0 (.app (.app (.app .S y) (.x 0)) w) t) : Inv y w t := by
  induction h with
  | @free t h0 => exact .free h0
  | node => exact .old
  | @app f a _ _ i1 i2 => exact .app i1 i2

theorem not_inv_K {y w : Tm} : ¬ Inv y w (.app (.x 0) w) := by
  intro h
  rcases inv_app_inv h with ⟨e, _⟩ | ⟨e, _⟩ | ⟨hc, _⟩ | ⟨i1, _⟩
  · cases e
  · cases e
  · cases hc
  · cases i1 with
    | free h0 => exact Bool.noConfusion (show true = false from h0)

/-- The peeled unit `g' w` occurs as the argument of a variable-carrying function. -/
def bad (w : Tm) : Tm → Bool
  | .app f a => (decide (a = .app (.x 0) w) && hasVar f) || bad w f || bad w a
  | _ => false

theorem bad_app (w f a : Tm) :
    bad w (.app f a) = ((decide (a = .app (.x 0) w) && hasVar f) || bad w f || bad w a) := rfl

theorem occ_of_bad (w : Tm) : ∀ {t : Tm}, bad w t = true → occ 0 t = true
  | .app f a, h => by
    rw [bad_app] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    show (occ 0 f || occ 0 a) = true
    rcases h with (⟨e, _⟩ | h1) | h2
    · have : occ 0 a = true := by rw [e]; rfl
      rw [this, Bool.or_true]
    · rw [occ_of_bad w h1]; rfl
    · rw [occ_of_bad w h2, Bool.or_true]
  | .S, h | .K, h | .I, h | .x _, h => by cases h

theorem bad_closed (w : Tm) {t : Tm} (h : hasVar t = false) : bad w t = false := by
  cases hb : bad w t with
  | false => rfl
  | true =>
    have := occ_of_bad w hb
    rw [occ_of_closed 0 h] at this; cases this

theorem ne_K_of_closed (w : Tm) {t : Tm} (h : hasVar t = false) : t ≠ .app (.x 0) w := by
  intro e
  have e2 := congrArg hasVar e
  rw [h] at e2
  exact Bool.noConfusion (show false = true from e2)

theorem bad_K {w : Tm} (hw : hasVar w = false) : bad w (.app (.x 0) w) = false := by
  rw [bad_app, decide_eq_false (ne_K_of_closed w hw), bad_closed w hw]; rfl

theorem bad_of_inv {y w : Tm} (hy : hasVar y = false) (hw : hasVar w = false) {t : Tm} (h : Inv y w t) :
    bad w t = false := by
  induction h with
  | @free t h0 =>
    cases hb : bad w t with
    | false => rfl
    | true => rw [occ_of_bad w hb] at h0; cases h0
  | old =>
    rw [bad_app, bad_app, bad_app, decide_eq_false (ne_K_of_closed w hw),
      decide_eq_false (ne_K_of_closed w hy), bad_closed w hy, bad_closed w hw]
    rfl
  | @fnK a ha ih =>
    rw [bad_app, decide_eq_false (fun e => not_inv_K (e ▸ ha)), bad_K hw, ih]; rfl
  | @argK f hf =>
    rw [bad_app, hf, bad_closed w hf, bad_K hw, Bool.and_false]; rfl
  | @app f a _ ha ihf iha =>
    rw [bad_app, decide_eq_false (fun e => not_inv_K (e ▸ ha)), ihf, iha]; rfl

theorem bad_app_left {w f : Tm} (a : Tm) (h : bad w f = true) : bad w (.app f a) = true := by
  rw [bad_app, h, Bool.or_true, Bool.true_or]

theorem bad_app_right {w : Tm} (f : Tm) {a : Tm} (h : bad w a = true) : bad w (.app f a) = true := by
  rw [bad_app, h, Bool.or_true]

theorem bad_ton {w : Tm} : ∀ (l : List Tm) {t : Tm}, bad w t = true → bad w (ton t l) = true
  | [], _, h => h
  | a :: l, t, h => bad_ton l (t := .app t a) (bad_app_left a h)

theorem subst_closed (s : Nat → Tm) : ∀ {t : Tm}, hasVar t = false → subst s t = t
  | .app f a, h => by
    have c := closed_app_inv h
    show Tm.app (subst s f) (subst s a) = _
    rw [subst_closed s c.1, subst_closed s c.2]
  | .S, _ | .K, _ | .I, _ => rfl
  | .x _, h => by cases h

/-- **Bare-unit law.**  Outer context `S y [·]`, every `g` of the template in a unit `g w`, `y` and `w`
closed.  If in the frame end's template the unit is an argument of a variable-carrying function, the inner frame
fails (any head, any `ifr`, `ifpush`, bases, inner context). -/
theorem bare_law (c : NCert) (y w : Tm) (hy : hasVar y = false) (hw : hasVar w = false)
    (hctx : fill c.octx (.x 0) = .app (.app .S y) (.x 0)) (hG : Good 0 (.app (.x 0) w) c.top)
    (hb : bad w (subst (endSub c) c.top) = true) :
    trun c.ifr c.ifStart ≠ some c.ifEnd := by
  intro h
  have g0 : Good 0 (subst (frameSub c) (.app (.x 0) w)) c.ifStart :=
    good_subst (frameSub c) (frameSub_free c) hG
  have e : subst (frameSub c) (.app (.x 0) w) = .app (.app (.app .S y) (.x 0)) w := by
    show Tm.app (fill c.octx (.x 0)) (subst (frameSub c) w) = _
    rw [hctx, subst_closed _ hw]
  rw [e] at g0
  have b1 := bad_of_inv hy hw (inv_trun hy hw h (inv_of_good g0))
  have b2 : bad w c.ifEnd = true := bad_ton c.ifpush hb
  rw [b2] at b1; cases b1

theorem hasVar_endSub (c : NCert) (hi : hasVar (fill c.ictx (.x 3)) = true) :
    ∀ {t : Tm}, hasVar t = true → hasVar (subst (endSub c) t) = true
  | .x 0, _ => rfl
  | .x 1, _ => rfl
  | .x 2, _ => rfl
  | .x 3, _ => hi
  | .x (_ + 4), _ => rfl
  | .app f a, h => by
    have h' : (hasVar f || hasVar a) = true := h
    show (hasVar (subst (endSub c) f) || hasVar (subst (endSub c) a)) = true
    cases hf : hasVar f with
    | true => rw [hasVar_endSub c hi hf]; rfl
    | false =>
      rw [hf] at h'
      rw [hasVar_endSub c hi (t := a) h', Bool.or_true]
  | .S, h | .K, h | .I, h => by cases h

theorem bad_endSub (c : NCert) {w : Tm} (hw : hasVar w = false) (hi : hasVar (fill c.ictx (.x 3)) = true) :
    ∀ {t : Tm}, bad w t = true → bad w (subst (endSub c) t) = true
  | .app f a, h => by
    rw [bad_app] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    show bad w (Tm.app (subst (endSub c) f) (subst (endSub c) a)) = true
    rcases h with (⟨e, hf⟩ | h1) | h2
    · have ea : subst (endSub c) a = .app (.x 0) w := by
        rw [e]
        show Tm.app (.x 0) (subst (endSub c) w) = _
        rw [subst_closed _ hw]
      rw [bad_app, ea, decide_eq_true rfl, hasVar_endSub c hi hf]; rfl
    · exact bad_app_left _ (bad_endSub c hw hi h1)
    · exact bad_app_right _ (bad_endSub c hw hi h2)
  | .S, h | .K, h | .I, h | .x _, h => by cases h

/-- **Bare-unit law, stated on the template**: `g w` is an argument of a variable-carrying function in `c.top`
(for instance a spine argument of `h`), and the inner context keeps its hole. -/
theorem bare_law_top (c : NCert) (y w : Tm) (hy : hasVar y = false) (hw : hasVar w = false)
    (hctx : fill c.octx (.x 0) = .app (.app .S y) (.x 0)) (hG : Good 0 (.app (.x 0) w) c.top)
    (hi : hasVar (fill c.ictx (.x 3)) = true) (hb : bad w c.top = true) :
    trun c.ifr c.ifStart ≠ some c.ifEnd :=
  bare_law c y w hy hw hctx hG (bad_endSub c hw hi hb)

/-! ## Idea 6: the order of last occurrences is invariant -/

/-- The variables of a term, left to right. -/
def leaves : Tm → List Nat
  | .x i => [i]
  | .app f a => leaves f ++ leaves a
  | _ => []

/-- Keep the last occurrence of each entry. -/
def keepLast : List Nat → List Nat
  | [] => []
  | a :: l => if a ∈ l then keepLast l else a :: keepLast l

/-- The variables of a term in the order of their last occurrences. -/
def lastOcc (t : Tm) : List Nat := keepLast (leaves t)

theorem keepLast_drop (B W : List Nat) : ∀ C : List Nat, (∀ c ∈ C, c ∈ W) →
    keepLast (C ++ (B ++ W)) = keepLast (B ++ W)
  | [], _ => rfl
  | c :: C, h => by
    have hc : c ∈ C ++ (B ++ W) :=
      List.mem_append_right _ (List.mem_append_right _ (h c (List.mem_cons_self ..)))
    show (if c ∈ C ++ (B ++ W) then keepLast (C ++ (B ++ W)) else c :: keepLast (C ++ (B ++ W))) = _
    rw [if_pos hc]
    exact keepLast_drop B W C (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem keepLast_congr : ∀ (A : List Nat) {L R : List Nat}, (∀ a, a ∈ L ↔ a ∈ R) → keepLast L = keepLast R →
    keepLast (A ++ L) = keepLast (A ++ R)
  | [], _, _, _, h => h
  | a :: A, L, R, hm, h => by
    have ih := keepLast_congr A hm h
    have hmem : a ∈ A ++ L ↔ a ∈ A ++ R := by
      constructor
      · intro h1
        rcases List.mem_append.1 h1 with h2 | h2
        · exact List.mem_append_left _ h2
        · exact List.mem_append_right _ ((hm a).1 h2)
      · intro h1
        rcases List.mem_append.1 h1 with h2 | h2
        · exact List.mem_append_left _ h2
        · exact List.mem_append_right _ ((hm a).2 h2)
    show (if a ∈ A ++ L then keepLast (A ++ L) else a :: keepLast (A ++ L)) =
      (if a ∈ A ++ R then keepLast (A ++ R) else a :: keepLast (A ++ R))
    by_cases h1 : a ∈ A ++ L
    · rw [if_pos h1, if_pos (hmem.1 h1), ih]
    · rw [if_neg h1, if_neg (fun h2 => h1 (hmem.2 h2)), ih]

/-- One head step `S y z a → y a (z a)` maps the leaves `L(y) L(z) L(a)` to `L(y) L(a) L(z) L(a)`: the last
occurrences keep their order, under any continuation `Y`. -/
theorem keepLast_tstep : ∀ {t t' : Tm}, tstep t = some t' → ∀ Y : List Nat,
    keepLast (leaves t' ++ Y) = keepLast (leaves t ++ Y)
  | .app f a, t', h, Y => by
    rw [MultiCounter.tstep_app] at h
    cases hf : tstep f with
    | some f' =>
      rw [hf] at h; simp only [Option.some.injEq] at h; subst h
      show keepLast ((leaves f' ++ leaves a) ++ Y) = keepLast ((leaves f ++ leaves a) ++ Y)
      rw [List.append_assoc, List.append_assoc]
      exact keepLast_tstep hf (leaves a ++ Y)
    | none =>
      rw [hf] at h
      match f, h with
      | .app (.app .S y) z, h =>
        simp only [Option.some.injEq] at h; subst h
        show keepLast (((leaves y ++ leaves a) ++ (leaves z ++ leaves a)) ++ Y) =
          keepLast (((([] ++ leaves y) ++ leaves z) ++ leaves a) ++ Y)
        simp only [List.append_assoc, List.nil_append]
        apply keepLast_congr (leaves y)
        · intro b
          simp only [List.mem_append]
          constructor
          · rintro (h | h | h | h)
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          · rintro (h | h | h)
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr h))
        · exact keepLast_drop (leaves z) (leaves a ++ Y) (leaves a) (fun c hc => List.mem_append_left _ hc)
      | .S, h | .K, h | .I, h | .x _, h => simp at h
      | .app .S _, h | .app .K _, h | .app .I _, h | .app (.x _) _, h => simp at h
      | .app (.app .K _) _, h | .app (.app .I _) _, h | .app (.app (.x _) _) _, h => simp at h
      | .app (.app (.app _ _) _) _, h => simp at h
  | .S, _, h, _ | .K, _, h, _ | .I, _, h, _ | .x _, _, h, _ => by simp [tstep] at h

/-- **A head step keeps the order of last occurrences.** -/
theorem lastOcc_tstep {t t' : Tm} (h : tstep t = some t') : lastOcc t' = lastOcc t := by
  have := keepLast_tstep h []
  rw [List.append_nil, List.append_nil] at this
  exact this

/-- **An open head run keeps the order of last occurrences.** -/
theorem lastOcc_trun : ∀ {n : Nat} {t v : Tm}, trun n t = some v → lastOcc v = lastOcc t
  | 0, t, v, h => by simp only [trun, Option.some.injEq] at h; rw [h]
  | n + 1, t, v, h => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        rw [lastOcc_trun h, lastOcc_tstep h1]

/-- A necessary condition on checked nested certificates: each of the three open runs keeps the order of last
occurrences. -/
theorem lastOcc_check {c : NCert} {t : Term} (h : check c t = true) :
    lastOcc c.ibEnd = lastOcc c.ibStart ∧ lastOcc c.ifEnd = lastOcc c.ifStart ∧
      lastOcc c.ofEnd = lastOcc c.ofStart := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨lastOcc_trun h.1.1.1.1, lastOcc_trun h.1.1.1.2, lastOcc_trun h.1.1.2⟩

/-! ## The construction as far as it goes -/

/-- The attempted certificate of plan step 2 (`y = S`): template `h P (g Y)`, inner context `M [·]`, inner base
`S M M`.  Only the inner block data is meaningful; the frame data cannot be completed (`try_no_frame`). -/
def cTry : NCert where
  octx := .app (.app .S .S) (.x 0)
  obase := S
  ictx := .app Mt (.x 0)
  ibase := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))
  top := .app (.app (.x 2) (.x 3)) (.app (.x 0) (.x 1))
  ib := 3
  ipush := [.app (.app (.x 3) (.app (.x 2) (.x 3))) (.app (.x 0) (.x 1))]
  ifr := 0
  ifpush := []
  ofr := 0
  ofpush := []
  trLen := 0
  m0 := 0
  p0 := 0

/-- The same with the template `h (g Y) P`. -/
def cTry' : NCert :=
  { cTry with
    top := .app (.app (.x 2) (.app (.x 0) (.x 1))) (.x 3)
    ipush := [.app (.app (.app (.x 0) (.x 1)) (.app (.x 2) (.app (.x 0) (.x 1)))) (.x 3)] }

/-- The inner block checks: `M h' P K →³ h' P K (P (h' P) K)`. -/
theorem try_block : trun cTry.ib cTry.ibStart = some cTry.ibEnd := by decide

theorem try_block' : trun cTry'.ib cTry'.ibStart = some cTry'.ibEnd := by decide

/-- The frame without the peel: `S M M P K →⁴ P (M P) K (M P (P (M P)) K)`, `K = g Y` unopened. -/
theorem noPeel_frame :
    trun 4 (subst (sub4 (.x 0) (.x 1) (cl cTry.ibase) (.x 3)) cTry.top) =
      some (ton (subst (sub4 (.x 0) (.x 1) (.x 3) (fill cTry.ictx (.x 3))) cTry.top)
        [.app (.app (.app Mt (.x 3)) (.app (.x 3) (.app Mt (.x 3)))) (.app (.x 0) (.x 1))]) := by decide

/-- **Step 2 fails for every closed `y`**: with the template `h P (g Y)` and outer context `S y [·]`, no inner
frame exists, whatever the inner context, the bases, `ifr` and `ifpush`. -/
theorem try_no_frame (c : NCert) (y : Tm) (hy : hasVar y = false)
    (hctx : fill c.octx (.x 0) = .app (.app .S y) (.x 0)) (htop : c.top = cTry.top) :
    trun c.ifr c.ifStart ≠ some c.ifEnd := by
  refine baton_law c y (.x 1) hy hctx rfl rfl rfl rfl ?_ ?_ ?_
  · rw [htop]; exact .app (.free rfl) .node
  · rw [htop]; rfl
  · rw [htop]; rfl

theorem try_no_frame' (c : NCert) (y : Tm) (hy : hasVar y = false)
    (hctx : fill c.octx (.x 0) = .app (.app .S y) (.x 0)) (htop : c.top = cTry'.top) :
    trun c.ifr c.ifStart ≠ some c.ifEnd := by
  refine baton_law c y (.x 1) hy hctx rfl rfl rfl rfl ?_ ?_ ?_
  · rw [htop]; exact .app (.app (.free rfl) .node) (.free rfl)
  · rw [htop]; rfl
  · rw [htop]; rfl

/-- The counter context of `MultiCounter.Ex21.c21` (`E [·]`, `E = S(S(SSS))`, base `E E`) is `S y [·]` with
`y = S(SSS)`. -/
theorem ex21_ctx : fill MultiCounter.Ex21.c21.ctx (.x 0) =
    .app (.app .S (.app .S (.app (.app .S .S) .S))) (.x 0) := by decide

/-- **Plan step 1 fails** ("two clocks from c21", zero holes): outer context that of `MultiCounter.Ex21.c21`,
template `h P (g Y)` or `h (g Y) P`; no inner frame, whatever the inner context and the other data. -/
theorem step1_no_frame (c : NCert) (hctx : fill c.octx (.x 0) = fill MultiCounter.Ex21.c21.ctx (.x 0))
    (htop : c.top = cTry.top ∨ c.top = cTry'.top) : trun c.ifr c.ifStart ≠ some c.ifEnd := by
  rw [ex21_ctx] at hctx
  rcases htop with h | h
  · exact try_no_frame c _ rfl hctx h
  · exact try_no_frame' c _ rfl hctx h

/-! ## A near miss: peel and restart together, without the increment

Template `E' h (g w (E' P))` (closed head `E'`, c21's block for the inner counter, inner context `M E' [·]`;
outer context `S S [·]`, `w = S S S`, inner base `S`).  The block checks, and a 10-step frame opens one outer
layer and restarts the inner counter at `P`; but it ends at `top[h := P]` with `P` UNCHANGED, where `NCert`
asks for `top[h := P, P := ictx[P]]`: the peeled `g' w` takes the stale `E' P` that was attached to it.  (`Y`
does not occur in this template; it is an exhibit of the failing step, not a certificate.) -/

/-- `S S M`. -/
def W1t : Tm := .app (.app .S .S) Mt

/-- The exhibit: only `ictx`, `octx`, `ibase`, `top`, `ib`, `ipush` are meaningful. -/
def cRestart : NCert :=
  { cTry with
    ictx := .app (.app Mt Et) (.x 0)
    ibase := S
    top := .app (.app Et (.x 2)) (.app (.app (.x 0) (.app (.app .S .S) .S)) (.app Et (.x 3)))
    ib := 8
    ipush :=
      [.app (.app (.x 2) (.app Et (.x 2))) (.app (.app (.x 0) (.app (.app .S .S) .S)) (.app Et (.x 3))),
       .app (.app Mt (.app (.app Mt Et) (.x 2))) (.app (.app (.x 0) (.app (.app .S .S) .S)) (.app Et (.x 3))),
       .app (.app (.app (.app Mt Et) (.x 2)) (.app W1t (.app (.app Mt Et) (.x 2))))
         (.app (.app (.x 0) (.app (.app .S .S) .S)) (.app Et (.x 3)))] }

/-- The inner block of the exhibit checks (c21's block, 8 steps). -/
theorem restart_block : trun cRestart.ib cRestart.ibStart = some cRestart.ibEnd := by decide

/-- **Peel and restart, no increment**: 10 steps from the `NCert` frame start reach `top[h := P]` (one outer
layer opened, `P` unchanged) applied to three pushed terms. -/
theorem restart_frame :
    trun 10 cRestart.ifStart =
      some (ton (subst (sub4 (.x 0) (.x 1) (.x 3) (.x 3)) cRestart.top)
        [.app (.app .S (.app Et (.x 3))) (.app (.app (.x 0) (.app (.app .S .S) .S)) (.app Et (.x 3))),
         .app (.app .S (.app W1t .S))
           (.app (.app (.app (.app .S .S) (.x 0)) (.app (.app .S .S) .S)) (.app Et (.x 3))),
         .app (.app (.app Mt .S)
             (.app (.app (.app (.app .S .S) (.x 0)) (.app (.app .S .S) .S)) (.app Et (.x 3))))
           (.app (.app .S (.app W1t .S))
             (.app (.app (.app (.app .S .S) (.x 0)) (.app (.app .S .S) .S)) (.app Et (.x 3))))]) := by
  decide

/-! ## Packaged instances for the plan's templates (Wizard fix 2) -/

/-- **Plan step 1 with `MultiCert.c21`'s context**: templates `h P (g Y)` and `h (g Y) P`; no inner frame. -/
theorem step1E_no_frame (c : NCert) (hctx : fill c.octx (.x 0) = fill MultiCert.c21.ctx (.x 0))
    (htop : c.top = cTry.top ∨ c.top = cTry'.top) : trun c.ifr c.ifStart ≠ some c.ifEnd := by
  rw [mc21_ctx] at hctx
  rcases htop with h | h
  · refine reentryE_law c (.x 1) hctx rfl rfl ?_ ?_ ?_
    · rw [h]; exact .app (.free rfl) .node
    · rw [h]; rfl
    · rw [h]; rfl
  · refine reentryE_law c (.x 1) hctx rfl rfl ?_ ?_ ?_
    · rw [h]; exact .app (.app (.free rfl) .node) (.free rfl)
    · rw [h]; rfl
    · rw [h]; rfl

/-- **Plan step 3** ("same alphabet": outer context `M [·]`, `K = g w`, `w` closed): templates `h P (g w)` and
`h (g w) P`, every closed `w`; no inner frame, whatever the inner context and the other data. -/
theorem step3_no_frame (c : NCert) (w : Tm) (hw : hasVar w = false)
    (hctx : fill c.octx (.x 0) = .app Mt (.x 0))
    (htop : c.top = .app (.app (.x 2) (.x 3)) (.app (.x 0) w) ∨
      c.top = .app (.app (.x 2) (.app (.x 0) w)) (.x 3)) :
    trun c.ifr c.ifStart ≠ some c.ifEnd := by
  rcases htop with h | h
  · refine reentryM_law c w hctx (occ_of_closed 0 hw) (occ_of_closed 3 hw) ?_ ?_ ?_
    · rw [h]; exact .app (.free rfl) .node
    · rw [h]; rfl
    · rw [h]; rfl
  · refine reentryM_law c w hctx (occ_of_closed 0 hw) (occ_of_closed 3 hw) ?_ ?_ ?_
    · rw [h]; exact .app (.app (.free rfl) .node) (.free rfl)
    · rw [h]; rfl
    · rw [h]; rfl

/-! ## Head classification (Wizard fix 3): a checked block forces head `h` or head `S` -/

theorem ibSub_var (c : NCert) : ∀ i, i ≠ 2 → sub4 (.x 0) (.x 1) (fill c.ictx (.x 2)) (.x 3) i = .x i
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, h => absurd rfl h
  | 3, _ => rfl
  | _ + 4, _ => rfl

theorem thdS_subst_false (s : Nat → Tm) : ∀ {t : Tm}, thdS t = false →
    (∀ i, thd t = .x i → thdS (s i) = false) → thdS (subst s t) = false
  | .x i, _, h => h i rfl
  | .app f _, h0, h => thdS_subst_false s (t := f) h0 h
  | .K, _, _ | .I, _, _ => rfl
  | .S, h0, _ => by cases h0

theorem nargs_subst (s : Nat → Tm) : ∀ {t : Tm}, (∀ i, thd t = .x i → OrbitCouple.nargs (s i) = 0) →
    OrbitCouple.nargs (subst s t) = OrbitCouple.nargs t
  | .x i, h => h i rfl
  | .app f _, h => by
    show OrbitCouple.nargs (subst s f) + 1 = OrbitCouple.nargs f + 1
    rw [nargs_subst s (t := f) h]
  | .S, _ | .K, _ | .I, _ => rfl

theorem nargs_ton : ∀ (l : List Tm) (t : Tm), OrbitCouple.nargs (ton t l) = OrbitCouple.nargs t + l.length
  | [], _ => rfl
  | a :: l, t => by
    show OrbitCouple.nargs (ton (.app t a) l) = OrbitCouple.nargs t + (l.length + 1)
    rw [nargs_ton l (.app t a)]
    show OrbitCouple.nargs t + 1 + l.length = _
    omega

theorem sz_subst_ge (s : Nat → Tm) : ∀ t : Tm, OrbitCouple.sz t ≤ OrbitCouple.sz (subst s t)
  | .x i => OrbitCouple.sz_pos (s i)
  | .app f a => by
    show OrbitCouple.sz f + OrbitCouple.sz a ≤ OrbitCouple.sz (subst s f) + OrbitCouple.sz (subst s a)
    have := sz_subst_ge s f; have := sz_subst_ge s a; omega
  | .S | .K | .I => Nat.le_refl 1

theorem sz_subst_gt (s : Nat → Tm) {j : Nat} (hj : 1 < OrbitCouple.sz (s j)) :
    ∀ t : Tm, occ j t = true → OrbitCouple.sz t < OrbitCouple.sz (subst s t)
  | .x i, h => by
    have e : i = j := of_decide_eq_true h
    show 1 < OrbitCouple.sz (s i)
    rw [e]; exact hj
  | .app f a, h => by
    show OrbitCouple.sz f + OrbitCouple.sz a < OrbitCouple.sz (subst s f) + OrbitCouple.sz (subst s a)
    have := sz_subst_ge s f; have := sz_subst_ge s a
    rcases occ_app.1 h with h1 | h1
    · have := sz_subst_gt s hj f h1; omega
    · have := sz_subst_gt s hj a h1; omega
  | .S, h | .K, h | .I, h => by cases h

/-- **Head classification.**  If the inner block of an `NCert` checks, the inner context is non-degenerate and
`h` occurs in the template, then the template's head is `h` or `S`: under any other head (`g`, `Y`, `P`, a
further variable, `K`, `I`) the block start is stuck, so `ib = 0`, `ipush = []` and `top[h := ictx[h]] = top`,
which the size forbids. -/
theorem head_of_block (c : NCert) (hb : trun c.ib c.ibStart = some c.ibEnd) (hn : NonDeg c.ictx)
    (h2 : occ 2 c.top = true) : thd c.top = .x 2 ∨ thdS c.top = true := by
  cases hs : thdS c.top with
  | true => exact Or.inr rfl
  | false =>
    by_cases hh : thd c.top = .x 2
    · exact Or.inl hh
    · exfalso
      have hv : ∀ i, thd c.top = .x i → sub4 (.x 0) (.x 1) (fill c.ictx (.x 2)) (.x 3) i = .x i :=
        fun i hi => ibSub_var c i (fun e => hh (e ▸ hi))
      have hs' : thdS c.ibStart = false :=
        thdS_subst_false _ hs (fun i hi => by rw [hv i hi]; rfl)
      have e : c.ibStart = c.ibEnd := by
        cases hib : c.ib with
        | zero =>
          rw [hib] at hb
          simp only [trun, Option.some.injEq] at hb
          exact hb
        | succ k =>
          rw [hib] at hb
          simp [trun, hs'] at hb
      have h1 : OrbitCouple.nargs c.ibStart = OrbitCouple.nargs c.top :=
        nargs_subst _ (fun i hi => by rw [hv i hi]; rfl)
      have h3 : OrbitCouple.nargs c.ibEnd = OrbitCouple.nargs c.top + c.ipush.length := nargs_ton _ _
      rw [e] at h1
      have h4 : c.ipush.length = 0 := by omega
      have hl : ∀ l : List Tm, l.length = 0 → l = [] := fun l h => by
        cases l with
        | nil => rfl
        | cons a l => exact absurd h (Nat.succ_ne_zero _)
      have e2 : c.ibEnd = c.top := by
        show ton c.top c.ipush = c.top
        rw [hl _ h4]; rfl
      have h5 : OrbitCouple.sz c.top < OrbitCouple.sz c.ibStart :=
        sz_subst_gt (sub4 (.x 0) (.x 1) (fill c.ictx (.x 2)) (.x 3)) (j := 2)
          (OrbitCouple.sz_fill_gt (.x 2) c.ictx hn) c.top h2
      rw [e, e2] at h5
      exact Nat.lt_irrefl _ h5

/-- For a genuinely nested certificate the template's head is `h` or `S`: the hypothesis `thd c.top = x 2` of
`unit_law` and its instances excludes closed (`S`-headed) templates only. -/
theorem genuine_head (c : NCert) (t : Term) (h : Genuine.GenuineNested c t) :
    thd c.top = .x 2 ∨ thdS c.top = true := by
  obtain ⟨⟨hc, hi, _⟩, _, h2, _⟩ := h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact head_of_block c hc.1.1.1.1 hi h2

/-! ## The bare-counter law (Wizard fix 5): `g` as an argument, context `S y [·]` -/

/-- `x 0` occurs as the argument of a function other than `S y` (that is, outside an unfired unit `S y g'`). -/
def arg0 (y : Tm) : Tm → Bool
  | .app f a => (decide (a = .x 0) && !decide (f = .app .S y)) || arg0 y f || arg0 y a
  | _ => false

theorem arg0_app (y f a : Tm) :
    arg0 y (.app f a) = ((decide (a = .x 0) && !decide (f = .app .S y)) || arg0 y f || arg0 y a) := rfl

theorem arg0_inv {y f a : Tm} (h : arg0 y (.app f a) = false) :
    (a = .x 0 → f = .app .S y) ∧ arg0 y f = false ∧ arg0 y a = false := by
  refine ⟨fun ea => ?_, ?_, ?_⟩
  · by_cases ef : f = .app .S y
    · exact ef
    · exfalso
      rw [arg0_app, decide_eq_true ea, decide_eq_false ef] at h
      exact Bool.noConfusion (show true = false from h)
  · cases h1 : arg0 y f with
    | false => rfl
    | true => rw [arg0_app, h1, Bool.or_true, Bool.true_or] at h; cases h
  · cases h2 : arg0 y a with
    | false => rfl
    | true => rw [arg0_app, h2, Bool.or_true] at h; cases h

theorem arg0_mk {y f a : Tm} (h0 : a = .x 0 → f = .app .S y) (h1 : arg0 y f = false)
    (h2 : arg0 y a = false) : arg0 y (.app f a) = false := by
  rw [arg0_app, h1, h2]
  by_cases ea : a = .x 0
  · rw [decide_eq_true ea, decide_eq_true (h0 ea)]; rfl
  · rw [decide_eq_false ea]; rfl

theorem occ_of_arg0 (y : Tm) : ∀ {t : Tm}, arg0 y t = true → occ 0 t = true
  | .app f a, h => by
    rw [arg0_app] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    show (occ 0 f || occ 0 a) = true
    rcases h with (⟨e, _⟩ | h1) | h2
    · have : occ 0 a = true := by rw [e]; rfl
      rw [this, Bool.or_true]
    · rw [occ_of_arg0 y h1]; rfl
    · rw [occ_of_arg0 y h2, Bool.or_true]
  | .S, h | .K, h | .I, h | .x _, h => by cases h

theorem arg0_false_of_occ (y : Tm) {t : Tm} (h : occ 0 t = false) : arg0 y t = false := by
  cases hb : arg0 y t with
  | false => rfl
  | true => rw [occ_of_arg0 y hb] at h; cases h

/-- **One head step keeps `arg0 = false`**: a step `S A B Z → A Z (B Z)` makes no `x 0` an argument, and an
unfired unit `S y g'` that fires puts `g'` in function position. -/
theorem arg0_tstep {y : Tm} : ∀ {t t' : Tm}, tstep t = some t' → arg0 y t = false → arg0 y t' = false
  | .app f a, t', h, hi => by
    rw [MultiCounter.tstep_app] at h
    obtain ⟨h0, h1, h2⟩ := arg0_inv hi
    cases hf : tstep f with
    | some f' =>
      rw [hf] at h; simp only [Option.some.injEq] at h; subst h
      refine arg0_mk (fun ea => ?_) (arg0_tstep hf h1) h2
      exfalso
      rw [h0 ea] at hf
      have hf' : (none : Option Tm) = some f' := hf
      cases hf'
    | none =>
      rw [hf] at h
      match f, h, h0, h1 with
      | .app (.app .S A) B, h, h0, h1 =>
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨_, k1, k2⟩ := arg0_inv h1
        obtain ⟨_, _, k3⟩ := arg0_inv k1
        have hz : a ≠ .x 0 := fun ea => by
          have e := h0 ea
          injection e with e1 _
          cases e1
        exact arg0_mk (fun e => by cases e) (arg0_mk (fun ea => absurd ea hz) k3 h2)
          (arg0_mk (fun ea => absurd ea hz) k2 h2)
      | .S, h, _, _ | .K, h, _, _ | .I, h, _, _ | .x _, h, _, _ => simp at h
      | .app .S _, h, _, _ | .app .K _, h, _, _ | .app .I _, h, _, _ | .app (.x _) _, h, _, _ => simp at h
      | .app (.app .K _) _, h, _, _ | .app (.app .I _) _, h, _, _ | .app (.app (.x _) _) _, h, _, _ =>
        simp at h
      | .app (.app (.app _ _) _) _, h, _, _ => simp at h
  | .S, _, h, _ | .K, _, h, _ | .I, _, h, _ | .x _, _, h, _ => by simp [tstep] at h

theorem arg0_trun {y : Tm} : ∀ {n : Nat} {t v : Tm}, trun n t = some v → arg0 y t = false → arg0 y v = false
  | 0, t, v, h, hi => by simp only [trun, Option.some.injEq] at h; subst h; exact hi
  | n + 1, t, v, h, hi => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        exact arg0_trun h (arg0_tstep h1 hi)

theorem subst_ne_x0 (s : Nat → Tm) (hne : ∀ i, s i ≠ .x 0) : ∀ t : Tm, subst s t ≠ .x 0
  | .x i => hne i
  | .app _ _ => fun e => by cases e
  | .S | .K | .I => fun e => by cases e

theorem arg0_subst {y : Tm} (s : Nat → Tm) (hne : ∀ i, s i ≠ .x 0) (hs : ∀ i, arg0 y (s i) = false) :
    ∀ t : Tm, arg0 y (subst s t) = false
  | .x i => hs i
  | .app f a => arg0_mk (fun e => absurd e (subst_ne_x0 s hne a)) (arg0_subst s hne hs f) (arg0_subst s hne hs a)
  | .S | .K | .I => rfl

theorem arg0_app_left {y f : Tm} (a : Tm) (h : arg0 y f = true) : arg0 y (.app f a) = true := by
  rw [arg0_app, h, Bool.or_true, Bool.true_or]

theorem arg0_ton {y : Tm} : ∀ (l : List Tm) {t : Tm}, arg0 y t = true → arg0 y (ton t l) = true
  | [], _, h => h
  | a :: l, t, h => arg0_ton l (t := .app t a) (arg0_app_left a h)

/-- **Bare-counter law.**  Outer context `S y [·]`, `y` closed; NO condition on how `g` occurs in the
template, on its head, or on the inner context.  If in the frame end's template some `g` is the argument of a
function other than `S y` (a bare `g`, e.g. in `h P g Y`), the inner frame fails: the frame start has every
`g'` inside `S y g'`, and no head step makes `g'` an argument elsewhere. -/
theorem bareg_law (c : NCert) (y : Tm) (hy : hasVar y = false)
    (hctx : fill c.octx (.x 0) = .app (.app .S y) (.x 0))
    (hb : arg0 y (subst (endSub c) c.top) = true) :
    trun c.ifr c.ifStart ≠ some c.ifEnd := by
  intro h
  have hne : ∀ i, frameSub c i ≠ .x 0 := by
    intro i
    cases i with
    | zero =>
      show fill c.octx (.x 0) ≠ .x 0
      rw [hctx]; intro e; cases e
    | succ k =>
      intro e
      have := frameSub_free c (k + 1) (Nat.succ_ne_zero k)
      rw [e] at this
      exact Bool.noConfusion (show true = false from this)
  have hs : ∀ i, arg0 y (frameSub c i) = false := by
    intro i
    cases i with
    | zero =>
      show arg0 y (fill c.octx (.x 0)) = false
      rw [hctx]
      refine arg0_mk (fun _ => rfl) (arg0_mk (fun e => ?_) rfl (arg0_false_of_occ y (occ_of_closed 0 hy))) rfl
      rw [e] at hy; exact Bool.noConfusion (show true = false from hy)
    | succ k => exact arg0_false_of_occ y (frameSub_free c (k + 1) (Nat.succ_ne_zero k))
  have b1 : arg0 y c.ifEnd = false := arg0_trun h (arg0_subst (frameSub c) hne hs c.top)
  have b2 : arg0 y c.ifEnd = true := arg0_ton c.ifpush hb
  rw [b2] at b1; cases b1

/-- Instance: the template `h P g Y` (bare outer counter), every closed `y`, every inner context. -/
theorem bareg_no_frame (c : NCert) (y : Tm) (hy : hasVar y = false)
    (hctx : fill c.octx (.x 0) = .app (.app .S y) (.x 0))
    (htop : c.top = .app (.app (.app (.x 2) (.x 3)) (.x 0)) (.x 1)) :
    trun c.ifr c.ifStart ≠ some c.ifEnd := by
  refine bareg_law c y hy hctx ?_
  rw [htop]
  refine arg0_app_left _ ?_
  show arg0 y (Tm.app (.app (.x 3) (fill c.ictx (.x 3))) (.x 0)) = true
  rw [arg0_app, decide_eq_true rfl, decide_eq_false (fun e => by injection e with e1 _; cases e1)]
  rfl

/-- Instance: the template `h g P Y`. -/
theorem bareg_no_frame' (c : NCert) (y : Tm) (hy : hasVar y = false)
    (hctx : fill c.octx (.x 0) = .app (.app .S y) (.x 0))
    (htop : c.top = .app (.app (.app (.x 2) (.x 0)) (.x 3)) (.x 1)) :
    trun c.ifr c.ifStart ≠ some c.ifEnd := by
  refine bareg_law c y hy hctx ?_
  rw [htop]
  refine arg0_app_left _ (arg0_app_left _ ?_)
  show arg0 y (Tm.app (.x 3) (.x 0)) = true
  rw [arg0_app, decide_eq_true rfl, decide_eq_false (fun e => by cases e)]
  rfl

/-! ## The near miss has no inner frame (Wizard fix 6) -/

/-- The exhibit `cRestart` has no inner frame of any length: the run from its frame start is stuck after 15
steps (10 to `top[h := P] …`, 5 more to a term with head `P`), and none of the 16 states is `ifEnd`.  Stated for `cRestart`'s own `ifpush = []` only. -/
theorem restart_no_frame : ∀ ifr, trun ifr cRestart.ifStart ≠ some cRestart.ifEnd := by
  intro n
  by_cases hn : n < 16
  · exact (by decide : ∀ n, n < 16 → trun n cRestart.ifStart ≠ some cRestart.ifEnd) n hn
  · obtain ⟨k, rfl⟩ : ∃ k, n = 15 + (k + 1) := ⟨n - 16, by omega⟩
    rw [OrbitCouple.trun_add]
    have h15 : (trun 15 cRestart.ifStart).map thdS = some false := by decide
    cases h : trun 15 cRestart.ifStart with
    | none => intro e; cases e
    | some v0 =>
      have hs : thdS v0 = false := by rw [h] at h15; exact Option.some.inj h15
      show trun (k + 1) v0 ≠ some _
      intro e
      simp [trun, hs] at e

end OrbitImage.OrbitNestS
