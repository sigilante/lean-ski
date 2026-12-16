import Ski.OrbitNestS
import Ski.LinearCerts
open Term

/-!
# OrbitClosed: closed-head templates (Goal E)

Target of Goal E: a checked certificate on a pure-S term whose template has a closed head (`thdS top = true`)
and that is (a) a `KCert` with `GenuineCoupled`, or (b) an `NCert` with `GenuineNested`.  NOT reached: no such
certificate is built here.

OUTCOME (i), route (a).  THE LAW HOLDS FOR ANY HEAD (class `UnitSy`); the CLOSED-HEAD class is `Prog`.
* `frozen_unit` (unit purity, general form; NO condition on the head): if every occurrence of `x d` in `top`
  lies in a unit `(S y)^J (x d) a` (`hasVar y = false`, `x d` not in `a`) and `x d` occurs, then a head run from
  `top[σ]` to `top[τ]` applied to further arguments has `a[τ] = a[σ]`, where `σ d = S y (x d)` (exactly ONE
  layer `S y [·]`), `σ` creates no `x d` in a term free of it (`hσ`), and `τ d = x d`.  Invariant `GoodT`
  (every `x d` in a unit `(S y)^j (x d) A` with the same `A`), `goodT_tstep`: a unit that fires,
  `S y X A → y A (X A)`, hands its argument down.
* In every law of this module the driver (or outer) CONTEXT is exactly one layer `S y [·]`; the towers
  `(S y)^J` are allowed only in the TEMPLATE (a template may keep `J` layers of the driver armed).
* `unitSyAt c i` (ANY head): every driver occurrence of phase `i`'s template in a unit `(S y)^J g a1`, driver
  context `S y [·]`, every other slot the template mentions occurs in `a1`.  `unitSyAt_wr_eq_rd` (`wr = rd` for
  every mentioned non-driver slot with a non-degenerate context), `not_genuineAt_of_unitSyAt` (per phase),
  `unitSy_not_genuine : UnitSy c → ¬ GenuineCoupled c t`.  `UnitSy` is NOT a class of closed-head templates:
  it contains the driver-headed certificate `cHd` (`open_head_Hd`).
* `progAt c i` (CLOSED head): `thdS top = true`, every driver occurrence in a BARE unit `g a1` (`J = 0`), the
  same context and slot conditions.  `prog_unit : progAt c i → unitSyAt c i`, `not_genuineAt_of_progAt`,
  `Prog c := ∀ i, progAt c i`, `prog_not_genuine : Prog c → ¬ GenuineCoupled c t`.
* Checked member of `Prog`: `KProg = ofMulti cProg` (census sample 9 re-templated by the Wizard; templates
  `y A (g A)`, `y Z (g Y)`, `y B (g B)` with `y = S(SSS)`, frame lengths 3, 7, 12, transient 6): `checkProg`,
  `KProg_checked`, `prog_all`, `live_KProg` (driver live at EVERY phase); bundle `prog_closed_head`.
* `K09 = ofMulti LinearCerts.c09` (templates `S y g (Y (S y Y))`, `y Z (g Y)`, `S y g (S S S y Y)`) is in
  `UnitSy` with head `S` in every phase (`unitSy_K09`, `closed_head_K09`, `live_K09` at every phase), but only
  its phase 1 has the `Prog` shape (`prog1`): in phases 0 and 2 the head `S` is the first symbol of the driver's
  own layer `S y g`.
* DISCLOSURE.  The closed head is NOT intrinsic to sample 9: the SAME node (`t09`, path `[(5, 1)]`) has the
  driver-headed certificate `cHd` (templates `g A`, `g Y`, `g B`; `checkHd`), which lies in the class
  `OrbitCouple.HeadSy` of Goal C (`headSy_Hd`).  So the exhibited run was already covered; the new content is
  the law for any head, not a new kind of machine.  Sample 9 does not leave the earlier core.
* The class is not all closed-head templates: `coupled_block` / `cb_block` is a closed-head block with
  `wr > rd`; its driver context is not of the form `S y [·]`.

ROUTE (b), nesting: laws for `NCert`.  `purity` gives an EQUATION only; every other law below refutes the
block or the frame test, so none has a checked member (this part is outcome (iii)).
* `purity` (any head): outer context exactly `S y [·]`, every `g` in a unit `(S y)^J g a`: a checked inner
  frame forces `a[h := P, P := ictx[P]] = a[g := octx[g], h := ibase]`.  `purity_P` (`a` mentions `P`, not `h`,
  non-degenerate inner context: no inner frame), `purity_h` (`a` mentions `h`, not `P`: no inner frame).  The
  case where `a` mentions both is covered by `purity` only as the displayed equation.
* `stall_no_block`: a template whose own head run reaches a variable head other than `h` has no inner block
  (non-degenerate inner context, `h` occurs).  `poet_no_block`: the Poet's template `S (S g) P (h P) Y`.
* `sentinel_law` (bare-`S` entry; invariant `sent`): no head step makes `g'` or `S g'` the argument of a
  function other than the bare `S`.  `poetH_no_frame`: template `H (S g) P (h P) Y`, `H` closed, `H ≠ S`,
  outer context `S [·]`.  `step2_empty`: PLAN STEP 2 IS EMPTY FOR EVERY CLOSED `H` (no bound, no search;
  non-degenerate inner context).
* `arg_law` (`bareg_law` for any outer context), `delayed_no_frame`: plan step 3 with the template
  `H (S g) P (h P) Y`, any `H`, delayed unit `octx[g'] = S y (S z g')`, every closed `y`, `z`.
  `armed_no_block` (closed head, non-degenerate inner context, `h` occurs), `armed_head_no_block`: plan step 3
  with the armed unit at the head, template `S z g w P (h P) Y`, every closed `z`, `w`, every NON-DEGENERATE
  inner context.

THE CONSTRUCTION AS FAR AS IT GOES (kernel-checked open runs; nothing here is a certificate on a term).
* `poet_frame`: the Poet's one-step inner frame (template `S (S g) P (h P) Y`, outer context `S [·]`, inner
  context `S S [·]`, inner base `S S`), under `NCert`'s contract `ifStart → ifEnd`.
* `cPeel` (template `S S (g P) (h (g P)) (S P (g P))`, `Y` ABSENT; outer context `S (S (S (S S S) [·])) M`,
  inner context `M [·]`, inner base `S`): `peel_block` (3 steps) and `peel_frame` (9 steps: one outer layer
  opened, the inner counter restarted at `P`, `P` grown by one layer).  `no_outer_frame`,
  `peel_no_outer_frame`: a template that mentions `g` and not `Y` has no outer frame, for any outer data.
  This says nothing about templates obtained from `cPeel`'s by ADDING `Y`.
* `coupled_block`: template `S S P (g P) Z`, driver context `S (S (M [·])) M`, fed context `M [·]`: 5 steps
  from `top[g := ctx g]` to `top[P := M P, Z := P (M P)]` applied to two pushed terms; `cb_block` states it
  under `KCert`'s block contract (`rd = [1, 0]`, `wr = [0, 1]`).  It is a block only.  `coupled_no_cert`: no
  checked TWO-slot certificate has this template with these two contexts (the live driver has no twin,
  `OrbitLaw.twin`).
* Both use the mixed layer `S (S (S y g')) z`, which evades unit purity:
  `S (S (S y g')) z u →³ y (z u) (g' (z u)) (u (z u))`, so the unit `g P` gets the FRESH argument `z P`.

NOT PROVED / OPEN.  No law here covers driver or outer contexts other than one layer `S y [·]`, `S [·]` and the
delayed unit.  Whether `cPeel`'s template can be extended by a `Y`, or `coupled_block`'s by a third slot of the
driver's context, is open: the hand analysis in `notes/P3-B-image.md` (Goal E, [H]) argues that every template
item is rebuilt from the three outputs of the peel and that an item behind them is never read; it is not
mechanized.  No claim that no closed-head pure-S template has a `GenuineCoupled` or `GenuineNested`
certificate; nothing about universality.
-/

namespace OrbitImage.OrbitClosed
open StallLaw (Tm cl trun tstep thdS ton thd)
open RoundCert (subst fill)
open OrbitNest (NCert sub4)
open OrbitImage.OrbitNestS (Mt frameSub endSub frameSub_free occ0_subst subst_closed arg0 arg0_app arg0_inv arg0_mk
  arg0_false_of_occ arg0_tstep arg0_trun arg0_ton arg0_subst ibSub_var thdS_subst_false
  nargs_subst nargs_ton sz_subst_gt thd_of_thdS not_genuine_of_no_frame)
open OrbitImage.VarLaw (occ occ_app occ_subst occ_subst_of occ_cl)
open OrbitImage.OrbitCouple (Good good_app_inv thdS_ton trun_ton trun_add occ_of_closed sr sw
  subst_eq_occ itrT_inj occ_subK_free occ_xk no_gain)
open OrbitImage.Genuine (GenuineCoupledAt GenuineCoupled genuineCoupledAt_iff GenuineNested)
open OrbitImage.OrbitLaw (Live)
open MultiCounter (KCert Phase)

/-- Application of open terms. -/
local infixl:70 " ◦ " => Tm.app

/-! ## Plan step 1: the Poet's one-step inner frame -/

/-- The Poet's data: template `S (S g) P (h P) Y`.  Only the inner frame data is meaningful. -/
def cPoet : NCert where
  octx := .S ◦ .x 0
  obase := S
  ictx := .S ◦ .S ◦ .x 0
  ibase := S ⬝ S
  top := .S ◦ (.S ◦ .x 0) ◦ .x 3 ◦ (.x 2 ◦ .x 3) ◦ .x 1
  ib := 0
  ipush := []
  ifr := 1
  ifpush := []
  ofr := 0
  ofpush := []
  trLen := 0
  m0 := 0
  p0 := 0

/-- **The one-step inner frame**: `S (S (S g')) P (S S P) Y → S (S g') (S S P) (P (S S P)) Y`, which is
`top[h := P, P := ictx[P]]` with no push. -/
theorem poet_frame : trun cPoet.ifr cPoet.ifStart = some cPoet.ifEnd := by decide

/-! ## A closed-head template whose inner block and inner frame both check (no `Y`) -/

/-- The outer layer `S (S (S (S S S) g)) M`. -/
def Gt (g : Tm) : Tm := .S ◦ (.S ◦ (.S ◦ (.S ◦ .S ◦ .S) ◦ g)) ◦ Mt

/-- Template `S S b (h b) (S P b)` with `b = g P`.  Outer frame data are dummies; `Y` does not occur. -/
def cPeel : NCert where
  octx := Gt (.x 0)
  obase := S
  ictx := Mt ◦ .x 0
  ibase := S
  top := .S ◦ .S ◦ (.x 0 ◦ .x 3) ◦ (.x 2 ◦ (.x 0 ◦ .x 3)) ◦ (.S ◦ .x 3 ◦ (.x 0 ◦ .x 3))
  ib := 3
  ipush := [(.x 0 ◦ .x 3) ◦ (Mt ◦ .x 2 ◦ (.x 0 ◦ .x 3)) ◦ (.S ◦ .x 3 ◦ (.x 0 ◦ .x 3))]
  ifr := 9
  ifpush := [.x 3 ◦ (Mt ◦ .x 3),
    (Gt (.x 0) ◦ .x 3) ◦ (.S ◦ (Gt (.x 0) ◦ .x 3)) ◦ (.S ◦ .x 3 ◦ (Gt (.x 0) ◦ .x 3)),
    (.S ◦ .x 3 ◦ (Gt (.x 0) ◦ .x 3)) ◦
      ((Gt (.x 0) ◦ .x 3) ◦ (.S ◦ (Gt (.x 0) ◦ .x 3)) ◦ (.S ◦ .x 3 ◦ (Gt (.x 0) ◦ .x 3)))]
  ofr := 0
  ofpush := []
  trLen := 0
  m0 := 0
  p0 := 0

/-- The inner block of `cPeel` checks (3 steps). -/
theorem peel_block : trun cPeel.ib cPeel.ibStart = some cPeel.ibEnd := by decide

/-- **The inner frame of `cPeel` checks** (9 steps): peel, restart and increment together. -/
theorem peel_frame : trun cPeel.ifr cPeel.ifStart = some cPeel.ifEnd := by decide

/-! ## A coupled block with a closed head -/

/-- The driver layer `S (S (M g)) M`. -/
def Ot (g : Tm) : Tm := .S ◦ (.S ◦ (Mt ◦ g)) ◦ Mt

/-- **Coupled block**, template `S S P (g P) Z` (`x 0 = g`, `x 1 = P`, `x 2 = Z`): one driver layer is
consumed and `P` gains one layer `M`. -/
theorem coupled_block :
    trun 5 (.S ◦ .S ◦ .x 1 ◦ (Ot (.x 0) ◦ .x 1) ◦ .x 2) =
      some (ton (.S ◦ .S ◦ (Mt ◦ .x 1) ◦ (.x 0 ◦ (Mt ◦ .x 1)) ◦ (.x 1 ◦ (Mt ◦ .x 1)))
        [.x 2, .x 1 ◦ (Ot (.x 0) ◦ .x 1) ◦ .x 2]) := by decide


/-! ## Towers `(S y)^j g` and the frozen unit (unit purity) -/

/-- `tw d y j = (S y)^j (x d)`: the variable under `j` layers `S y [·]`. -/
def tw (d : Nat) (y : Tm) : Nat → Tm
  | 0 => .x d
  | j + 1 => .S ◦ y ◦ tw d y j

/-- Every occurrence of `x d` lies in a copy of a unit `(S y)^j (x d) A`, for some `j`, with the SAME `A`. -/
inductive GoodT (d : Nat) (y A : Tm) : Tm → Prop
  | free {t : Tm} : occ d t = false → GoodT d y A t
  | node (j : Nat) : GoodT d y A (tw d y j ◦ A)
  | app {f a : Tm} : GoodT d y A f → GoodT d y A a → GoodT d y A (f ◦ a)

theorem goodT_app_inv {d : Nat} {y A f a : Tm} (h : GoodT d y A (f ◦ a)) :
    (∃ j, f = tw d y j ∧ a = A) ∨ (GoodT d y A f ∧ GoodT d y A a) := by
  generalize ht : f ◦ a = t at h
  cases h with
  | free h0 =>
    subst ht
    simp only [occ, Bool.or_eq_false_iff] at h0
    exact Or.inr ⟨.free h0.1, .free h0.2⟩
  | node j =>
    injection ht with e1 e2
    exact Or.inl ⟨j, e1, e2⟩
  | app hf ha =>
    injection ht with e1 e2
    subst e1; subst e2
    exact Or.inr ⟨hf, ha⟩

theorem tw_ne_S (d : Nat) (y : Tm) : ∀ j, tw d y j ≠ .S
  | 0 => fun e => by cases e
  | _ + 1 => fun e => by cases e

theorem tw_ne_Sy (d : Nat) (y y' : Tm) : ∀ j, tw d y j ≠ .S ◦ y'
  | 0 => fun e => by cases e
  | j + 1 => fun e => by
    have e' : Tm.app (Tm.app .S y) (tw d y j) = Tm.app .S y' := e
    injection e' with e1 _
    cases e1

theorem occ_tw (d : Nat) (y : Tm) : ∀ j, occ d (tw d y j) = true
  | 0 => decide_eq_true rfl
  | j + 1 => by
    show (occ d (.S ◦ y) || occ d (tw d y j)) = true
    rw [occ_tw d y j, Bool.or_true]

theorem tw_inj (d : Nat) (y : Tm) : ∀ i j, tw d y i = tw d y j → i = j
  | 0, 0, _ => rfl
  | 0, _ + 1, e => by cases e
  | _ + 1, 0, e => by cases e
  | i + 1, j + 1, e => by
    have e' : Tm.app (Tm.app .S y) (tw d y i) = Tm.app (Tm.app .S y) (tw d y j) := e
    injection e' with _ e2
    rw [tw_inj d y i j e2]

/-- **One head step keeps `GoodT`**: a unit that fires, `S y X A → y A (X A)`, hands its argument down. -/
theorem goodT_tstep {d : Nat} {y A : Tm} (hy : occ d y = false) (hA : occ d A = false) :
    ∀ {t t' : Tm}, tstep t = some t' → GoodT d y A t → GoodT d y A t'
  | .app f a, t', h, hg => by
    rcases goodT_app_inv hg with ⟨j, ef, ea⟩ | ⟨gf, ga⟩
    · subst ef; subst ea
      cases j with
      | zero => simp [tw, tstep] at h
      | succ j =>
        have s1 : tstep (tw d y (j + 1) ◦ a) = some (y ◦ a ◦ (tw d y j ◦ a)) := rfl
        rw [s1] at h
        simp only [Option.some.injEq] at h; subst h
        exact .app (.app (.free hy) (.free hA)) (.node j)
    · rw [MultiCounter.tstep_app] at h
      cases hf : tstep f with
      | some f' =>
        rw [hf] at h; simp only [Option.some.injEq] at h; subst h
        exact .app (goodT_tstep hy hA hf gf) ga
      | none =>
        rw [hf] at h
        match f, h, gf with
        | .app (.app .S y') z', h, gf =>
          simp only [Option.some.injEq] at h; subst h
          rcases goodT_app_inv gf with ⟨j, e1, _⟩ | ⟨g1, gz⟩
          · exact absurd e1.symm (tw_ne_Sy d y y' j)
          · rcases goodT_app_inv g1 with ⟨j, e1, _⟩ | ⟨_, gy⟩
            · exact absurd e1.symm (tw_ne_S d y j)
            · exact .app (.app gy ga) (.app gz ga)
        | .S, h, _ | .K, h, _ | .I, h, _ | .x _, h, _ => simp at h
        | .app .S _, h, _ | .app .K _, h, _ | .app .I _, h, _ | .app (.x _) _, h, _ => simp at h
        | .app (.app .K _) _, h, _ | .app (.app .I _) _, h, _ | .app (.app (.x _) _) _, h, _ => simp at h
        | .app (.app (.app _ _) _) _, h, _ => simp at h
  | .S, _, h, _ | .K, _, h, _ | .I, _, h, _ | .x _, _, h, _ => by simp [tstep] at h

theorem goodT_trun {d : Nat} {y A : Tm} (hy : occ d y = false) (hA : occ d A = false) :
    ∀ {n : Nat} {t v : Tm}, trun n t = some v → GoodT d y A t → GoodT d y A v
  | 0, t, v, h, hg => by simp only [trun, Option.some.injEq] at h; subst h; exact hg
  | n + 1, t, v, h, hg => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        exact goodT_trun hy hA h (goodT_tstep hy hA h1 hg)

theorem not_goodT_tw {d : Nat} {y A : Tm} : ∀ j, ¬ GoodT d y A (tw d y j)
  | 0 => fun h => by
    have h1 : GoodT d y A (Tm.x d) := h
    generalize ht : Tm.x d = t at h1
    cases h1 with
    | free h0 => subst ht; simp [occ] at h0
    | node j => cases ht
    | app _ _ => cases ht
  | j + 1 => fun h => by
    have h' : GoodT d y A ((.S ◦ y) ◦ tw d y j) := h
    rcases goodT_app_inv h' with ⟨i, e1, _⟩ | ⟨_, g2⟩
    · exact absurd e1.symm (tw_ne_Sy d y y i)
    · exact not_goodT_tw j g2

/-- Every node `U B` of the term has `B = A`. -/
def frz (U A : Tm) : Tm → Prop
  | .app f a => (f = U → a = A) ∧ frz U A f ∧ frz U A a
  | _ => True

theorem frz_free {d : Nat} {U A : Tm} (hU : occ d U = true) : ∀ {t : Tm}, occ d t = false → frz U A t
  | .app f a, h => by
    simp only [occ, Bool.or_eq_false_iff] at h
    refine ⟨fun e => ?_, frz_free hU h.1, frz_free hU h.2⟩
    rw [e, hU] at h; cases h.1
  | .S, _ | .K, _ | .I, _ | .x _, _ => trivial

theorem frz_tw {d : Nat} {y A : Tm} (hy : occ d y = false) (i : Nat) : ∀ j, frz (tw d y i) A (tw d y j)
  | 0 => trivial
  | j + 1 => by
    show frz (tw d y i) A ((.S ◦ y) ◦ tw d y j)
    refine ⟨fun e => absurd e.symm (tw_ne_Sy d y y i), ⟨fun e => absurd e.symm (tw_ne_S d y i), trivial, ?_⟩,
      frz_tw hy i j⟩
    exact frz_free (occ_tw d y i) hy

/-- In a `GoodT` term every node `(S y)^i (x d) B` has `B = A`. -/
theorem goodT_frz {d : Nat} {y A : Tm} (hy : occ d y = false) (hA : occ d A = false) (i : Nat) {t : Tm}
    (h : GoodT d y A t) : frz (tw d y i) A t := by
  induction h with
  | free h0 => exact frz_free (occ_tw d y i) h0
  | node j => exact ⟨fun _ => rfl, frz_tw hy i j, frz_free (occ_tw d y i) hA⟩
  | @app f a hf _ ihf iha => exact ⟨fun e => absurd (e ▸ hf) (not_goodT_tw i), ihf, iha⟩

theorem frz_ton {U A : Tm} : ∀ (l : List Tm) {t : Tm}, frz U A (ton t l) → frz U A t
  | [], _, h => h
  | a :: l, t, h => (frz_ton l (t := t ◦ a) h).2.1

/-- A unit `U0` of the template, read off in a frozen term. -/
theorem frz_extract {d : Nat} {U0 U' A a' : Tm} (s : Nat → Tm) (hU : subst s U0 = U' ◦ a') {t : Tm}
    (hG : Good d U0 t) : occ d t = true → frz U' A (subst s t) → a' = A := by
  induction hG with
  | free h0 => intro ho; rw [h0] at ho; cases ho
  | node =>
    intro _ hf
    rw [hU] at hf
    exact hf.1 rfl
  | @app f a _ _ ihf iha =>
    intro ho hf
    have hf' : frz U' A (subst s f ◦ subst s a) := hf
    rcases occ_app.1 ho with h1 | h1
    · exact ihf h1 hf'.2.1
    · exact iha h1 hf'.2.2

theorem subst_tw_fire {d : Nat} {y : Tm} (s : Nat → Tm) (hs0 : s d = .S ◦ y ◦ .x d) (hsy : subst s y = y) :
    ∀ j, subst s (tw d y j) = tw d y (j + 1)
  | 0 => hs0
  | j + 1 => by
    show Tm.app (Tm.app .S (subst s y)) (subst s (tw d y j)) = _
    rw [hsy, subst_tw_fire s hs0 hsy j]; rfl

theorem subst_tw_keep {d : Nat} {y : Tm} (s : Nat → Tm) (hs0 : s d = .x d) (hsy : subst s y = y) :
    ∀ j, subst s (tw d y j) = tw d y j
  | 0 => hs0
  | j + 1 => by
    show Tm.app (Tm.app .S (subst s y)) (subst s (tw d y j)) = _
    rw [hsy, subst_tw_keep s hs0 hsy j]; rfl

/-- The start of a block or frame: every unit `(S y)^J g a` of the template becomes `(S y)^(J+1) g' A`. -/
theorem goodT_subst {d : Nat} {y a : Tm} {J : Nat} (s : Nat → Tm) (hs0 : s d = .S ◦ y ◦ .x d)
    (hsy : subst s y = y) (hs : ∀ u, occ d u = false → occ d (subst s u) = false) {t : Tm}
    (h : Good d (tw d y J ◦ a) t) : GoodT d y (subst s a) (subst s t) := by
  induction h with
  | free h0 => exact .free (hs _ h0)
  | node =>
    show GoodT d y (subst s a) (subst s (tw d y J) ◦ subst s a)
    rw [subst_tw_fire s hs0 hsy J]
    exact .node (J + 1)
  | app _ _ ihf iha => exact .app ihf iha

/-- **Frozen unit (unit purity), general form.**  Let every `x d` of `top` lie in a unit `(S y)^J (x d) a`
with `y` CLOSED (`hasVar y = false`) and `x d` not in `a`, and let `x d` occur.  Let `σ d = S y (x d)` (exactly
one more layer `S y [·]` on `x d`), let `σ` create no `x d` in a term free of it (`hσ`), and let `τ d = x d`.
If a head run leads from `top[σ]` to `top[τ]` applied to further arguments, then `a[τ] = a[σ]`: the unit's
argument is handed down unchanged, whatever stands at the head. -/
theorem frozen_unit {d : Nat} {y a top : Tm} {J n : Nat} (σ τ : Nat → Tm) (push : List Tm)
    (hy : hasVar y = false) (hG : Good d (tw d y J ◦ a) top) (ho : occ d top = true) (ha : occ d a = false)
    (hσ0 : σ d = .S ◦ y ◦ .x d) (hσ : ∀ u, occ d u = false → occ d (subst σ u) = false) (hτ0 : τ d = .x d)
    (hr : trun n (subst σ top) = some (ton (subst τ top) push)) : subst τ a = subst σ a := by
  have hyd : occ d y = false := occ_of_closed d hy
  have hAd : occ d (subst σ a) = false := hσ a ha
  have g0 : GoodT d y (subst σ a) (subst σ top) := goodT_subst σ hσ0 (subst_closed σ hy) hσ hG
  have g1 := goodT_trun hyd hAd hr g0
  have f1 := frz_ton push (goodT_frz hyd hAd J g1)
  refine frz_extract (U0 := tw d y J ◦ a) (U' := tw d y J) τ ?_ hG ho f1
  show Tm.app (subst τ (tw d y J)) (subst τ a) = _
  rw [subst_tw_keep τ hτ0 (subst_closed τ hy) J]

/-! ## Unit purity for nested certificates (any head) -/

/-- **Unit purity.**  Outer context `S y [·]` (`y` closed), every `g` of the template in a unit
`(S y)^J g a` (`g` not in `a`), `g` occurs; NO condition on the head.  If the inner frame checks, then
`a[h := P, P := ictx[P]] = a[g := octx[g], h := ibase]`. -/
theorem purity (c : NCert) (y a : Tm) (J : Nat) (hy : hasVar y = false)
    (hctx : fill c.octx (.x 0) = .S ◦ y ◦ .x 0) (hG : Good 0 (tw 0 y J ◦ a) c.top) (ho : occ 0 c.top = true)
    (ha : occ 0 a = false) (hf : trun c.ifr c.ifStart = some c.ifEnd) :
    subst (endSub c) a = subst (frameSub c) a :=
  frozen_unit (frameSub c) (endSub c) c.ifpush hy hG ho ha hctx
    (fun _ hu => occ0_subst (frameSub c) (frameSub_free c) hu) rfl hf

theorem subst_id (s : Nat → Tm) : ∀ t : Tm, (∀ i, occ i t = true → s i = .x i) → subst s t = t
  | .x i, h => h i (decide_eq_true rfl)
  | .app f a, h => by
    show Tm.app (subst s f) (subst s a) = _
    rw [subst_id s f (fun i hi => h i (occ_app.2 (Or.inl hi))),
      subst_id s a (fun i hi => h i (occ_app.2 (Or.inr hi)))]
  | .S, _ | .K, _ | .I, _ => rfl

/-- **Purity law, `P` in the unit's argument**: under the hypotheses of `purity`, if the argument `a` mentions
`P` and not `h`, and the inner context is non-degenerate, there is no inner frame. -/
theorem purity_P (c : NCert) (y a : Tm) (J : Nat) (hy : hasVar y = false)
    (hctx : fill c.octx (.x 0) = .S ◦ y ◦ .x 0) (hG : Good 0 (tw 0 y J ◦ a) c.top) (ho : occ 0 c.top = true)
    (ha : occ 0 a = false) (hn : NonDeg c.ictx) (h2 : occ 2 a = false) (h3 : occ 3 a = true) :
    trun c.ifr c.ifStart ≠ some c.ifEnd := by
  intro hf
  have e := purity c y a J hy hctx hG ho ha hf
  have e2 : subst (frameSub c) a = a := by
    apply subst_id
    intro i hi
    match i, hi with
    | 0, hi => rw [ha] at hi; cases hi
    | 1, _ => rfl
    | 2, hi => rw [h2] at hi; cases hi
    | 3, _ => rfl
    | _ + 4, _ => rfl
  have h5 : OrbitCouple.sz a < OrbitCouple.sz (subst (endSub c) a) :=
    sz_subst_gt (endSub c) (j := 3) (OrbitCouple.sz_fill_gt (.x 3) c.ictx hn) a h3
  rw [e, e2] at h5
  exact Nat.lt_irrefl _ h5

/-- **Purity law, `h` in the unit's argument**: if `a` mentions `h` and not `P`, there is no inner frame. -/
theorem purity_h (c : NCert) (y a : Tm) (J : Nat) (hy : hasVar y = false)
    (hctx : fill c.octx (.x 0) = .S ◦ y ◦ .x 0) (hG : Good 0 (tw 0 y J ◦ a) c.top) (ho : occ 0 c.top = true)
    (ha : occ 0 a = false) (h2 : occ 2 a = true) (h3 : occ 3 a = false) :
    trun c.ifr c.ifStart ≠ some c.ifEnd := by
  intro hf
  have e := purity c y a J hy hctx hG ho ha hf
  have h5 : occ 3 (subst (endSub c) a) = true := occ_subst_of 3 (endSub c) a 2 h2 rfl
  rw [e] at h5
  obtain ⟨l, hl, hsl⟩ := occ_subst 3 (frameSub c) a h5
  match l, hl, hsl with
  | 0, hl, _ => rw [ha] at hl; cases hl
  | 1, _, hsl => cases hsl
  | 2, _, hsl => rw [show frameSub c 2 = cl c.ibase from rfl, occ_cl 3 c.ibase] at hsl; cases hsl
  | 3, hl, _ => rw [h3] at hl; cases hl
  | _ + 4, _, hsl =>
    have hsl' := of_decide_eq_true hsl
    omega

/-! ## Stalled templates have no inner block -/

theorem thdS_false_of_thd {j : Nat} : ∀ {t : Tm}, thd t = .x j → thdS t = false
  | .x _, _ => rfl
  | .app f _, h => thdS_false_of_thd (t := f) h
  | .S, h | .K, h | .I, h => by cases h

theorem len_zero {α : Type} : ∀ l : List α, l.length = 0 → l = []
  | [], _ => rfl
  | _ :: _, h => absurd h (Nat.succ_ne_zero _)

/-- The inner block substitution `h := ictx[h]`. -/
def blockSub (c : NCert) : Nat → Tm := sub4 (.x 0) (.x 1) (fill c.ictx (.x 2)) (.x 3)

/-- `ib = 0` is impossible when `h` occurs under a non-degenerate inner context (the head is kept). -/
theorem ib0_absurd (c : NCert) (hv : ∀ i, thd c.top = .x i → i ≠ 2) (hn : NonDeg c.ictx)
    (h2 : occ 2 c.top = true) (e : c.ibStart = c.ibEnd) : False := by
  have h1 : OrbitCouple.nargs c.ibStart = OrbitCouple.nargs c.top :=
    nargs_subst _ (fun i hi => by rw [ibSub_var c i (hv i hi)]; rfl)
  have h3 : OrbitCouple.nargs c.ibEnd = OrbitCouple.nargs c.top + c.ipush.length := nargs_ton _ _
  rw [e] at h1
  have h4 : c.ipush.length = 0 := by omega
  have e2 : c.ibEnd = c.top := by
    show ton c.top c.ipush = c.top
    rw [len_zero _ h4]; rfl
  have h5 : OrbitCouple.sz c.top < OrbitCouple.sz c.ibStart :=
    sz_subst_gt (blockSub c) (j := 2) (OrbitCouple.sz_fill_gt (.x 2) c.ictx hn) c.top h2
  rw [e, e2] at h5
  exact Nat.lt_irrefl _ h5

/-- **Stall law.**  If the template's own head run reaches a term with a variable head other than `h`, the
inner block fails (non-degenerate inner context, `h` occurs): the block start and the block end stall at the
same step, so `ib = 0`. -/
theorem stall_no_block (c : NCert) {k j : Nat} {w : Tm} (hT : trun k c.top = some w) (hw : thd w = .x j)
    (hj : j ≠ 2) (hn : NonDeg c.ictx) (h2 : occ 2 c.top = true) : trun c.ib c.ibStart ≠ some c.ibEnd := by
  intro hb
  have a1 : trun k c.ibStart = some (subst (blockSub c) w) := MultiCounter.trun_subst (blockSub c) hT
  have a2 : trun k c.ibEnd = some (ton w c.ipush) := trun_ton c.ipush hT
  have a3 : trun (c.ib + k) c.ibStart = some (ton w c.ipush) := by
    rw [trun_add, hb]; exact a2
  have hws : thdS w = false := thdS_false_of_thd hw
  have s1 : thdS (subst (blockSub c) w) = false :=
    thdS_subst_false _ hws (fun i hi => by
      have ei : i = j := by rw [hw] at hi; injection hi with e; exact e.symm
      rw [show blockSub c i = .x i from ibSub_var c i (ei ▸ hj)]; rfl)
  have s2 : thdS (ton w c.ipush) = false := by rw [thdS_ton]; exact hws
  obtain ⟨ek, _⟩ := StallLaw.stop_unique a1 s1 a3 s2
  have e0 : c.ib = 0 := by omega
  rw [e0] at hb
  simp only [trun, Option.some.injEq] at hb
  refine ib0_absurd c (fun i hi e => ?_) hn h2 hb
  -- `thd top = x i`: then `top` is stuck, `k = 0`, `w = top`, so `i = j ≠ 2`.
  have hst : thdS c.top = false := thdS_false_of_thd hi
  cases k with
  | zero =>
    simp only [trun, Option.some.injEq] at hT
    rw [← hT, hi] at hw
    injection hw with e'
    exact hj (e' ▸ e)
  | succ k => simp [trun, hst] at hT

theorem not_checked_of_no_block {c : NCert} (h : trun c.ib c.ibStart ≠ some c.ibEnd) (t : Term) :
    OrbitNest.check c t = false := by
  cases hc : OrbitNest.check c t with
  | false => rfl
  | true =>
    simp only [OrbitNest.check, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact absurd hc.1.1.1.1 h

/-- The Poet's template `S (S g) P (h P) Y` has no inner block, for EVERY inner context that is non-degenerate
(and every outer context, base, `ib`, `ipush`): it runs to a `g`-headed term in two steps. -/
theorem poet_no_block (c : NCert) (hn : NonDeg c.ictx)
    (htop : c.top = .S ◦ (.S ◦ .x 0) ◦ .x 3 ◦ (.x 2 ◦ .x 3) ◦ .x 1) :
    trun c.ib c.ibStart ≠ some c.ibEnd := by
  refine stall_no_block c (k := 2) (j := 0)
    (w := .x 0 ◦ (.x 3 ◦ (.x 2 ◦ .x 3)) ◦ (.x 2 ◦ .x 3 ◦ (.x 3 ◦ (.x 2 ◦ .x 3))) ◦ .x 1) ?_ rfl (by decide) hn ?_
  · rw [htop]; rfl
  · rw [htop]; rfl

/-! ## The sentinel law: outer context `S [·]` -/

/-- Some `x 0`, or some `S (x 0)`, is the argument of a function other than the bare `S`. -/
def sent : Tm → Bool
  | .app f a => ((decide (a = .x 0) || decide (a = .S ◦ .x 0)) && !decide (f = .S)) || sent f || sent a
  | _ => false

theorem sent_app (f a : Tm) :
    sent (f ◦ a) = (((decide (a = .x 0) || decide (a = .S ◦ .x 0)) && !decide (f = .S)) || sent f || sent a) := rfl

theorem sent_inv {f a : Tm} (h : sent (f ◦ a) = false) :
    (a = .x 0 ∨ a = .S ◦ .x 0 → f = .S) ∧ sent f = false ∧ sent a = false := by
  rw [sent_app] at h
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not,
    decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  refine ⟨fun ea => ?_, h1, h2⟩
  rcases h0 with ⟨n1, n2⟩ | e
  · rcases ea with ea | ea
    · exact absurd ea n1
    · exact absurd ea n2
  · exact e

theorem sent_mk {f a : Tm} (h0 : a = .x 0 ∨ a = .S ◦ .x 0 → f = .S) (h1 : sent f = false)
    (h2 : sent a = false) : sent (f ◦ a) = false := by
  rw [sent_app, h1, h2]
  by_cases ea : a = .x 0 ∨ a = .S ◦ .x 0
  · rw [decide_eq_true (h0 ea)]
    simp only [Bool.not_true, Bool.and_false, Bool.or_false]
  · have n1 : a ≠ .x 0 := fun e => ea (Or.inl e)
    have n2 : a ≠ .S ◦ .x 0 := fun e => ea (Or.inr e)
    rw [decide_eq_false n1, decide_eq_false n2]
    rfl

theorem sent_tstep : ∀ {t t' : Tm}, tstep t = some t' → sent t = false → sent t' = false
  | .app f a, t', h, hi => by
    rw [MultiCounter.tstep_app] at h
    obtain ⟨h0, h1, h2⟩ := sent_inv hi
    cases hf : tstep f with
    | some f' =>
      rw [hf] at h; simp only [Option.some.injEq] at h; subst h
      refine sent_mk (fun ea => ?_) (sent_tstep hf h1) h2
      exfalso
      rw [h0 ea] at hf
      have hf' : (none : Option Tm) = some f' := hf
      cases hf'
    | none =>
      rw [hf] at h
      match f, h, h0, h1 with
      | .app (.app .S A) B, h, h0, h1 =>
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨_, k1, k2⟩ := sent_inv h1
        obtain ⟨_, _, k3⟩ := sent_inv k1
        have hz : ¬ (a = .x 0 ∨ a = .S ◦ .x 0) := fun ea => by
          have e := h0 ea
          cases e
        refine sent_mk (fun e => ?_) (sent_mk (fun ea => absurd ea hz) k3 h2)
          (sent_mk (fun ea => absurd ea hz) k2 h2)
        exfalso
        rcases e with e | e
        · cases e
        · injection e with _ e2
          exact hz (Or.inl e2)
      | .S, h, _, _ | .K, h, _, _ | .I, h, _, _ | .x _, h, _, _ => simp at h
      | .app .S _, h, _, _ | .app .K _, h, _, _ | .app .I _, h, _, _ | .app (.x _) _, h, _, _ => simp at h
      | .app (.app .K _) _, h, _, _ | .app (.app .I _) _, h, _, _ | .app (.app (.x _) _) _, h, _, _ =>
        simp at h
      | .app (.app (.app _ _) _) _, h, _, _ => simp at h
  | .S, _, h, _ | .K, _, h, _ | .I, _, h, _ | .x _, _, h, _ => by simp [tstep] at h

theorem sent_trun : ∀ {n : Nat} {t v : Tm}, trun n t = some v → sent t = false → sent v = false
  | 0, t, v, h, hi => by simp only [trun, Option.some.injEq] at h; subst h; exact hi
  | n + 1, t, v, h, hi => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        exact sent_trun h (sent_tstep h1 hi)

theorem sent_ton : ∀ (l : List Tm) {t : Tm}, sent t = true → sent (ton t l) = true
  | [], _, h => h
  | a :: l, t, h => sent_ton l (t := t ◦ a) (by rw [sent_app, h, Bool.or_true, Bool.true_or])

theorem occ_of_sent : ∀ {t : Tm}, sent t = true → occ 0 t = true
  | .app f a, h => by
    rw [sent_app] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    show (occ 0 f || occ 0 a) = true
    rcases h with (⟨e, _⟩ | h1) | h2
    · have : occ 0 a = true := by
        rcases e with e | e
        · rw [e]; rfl
        · rw [e]; rfl
      rw [this, Bool.or_true]
    · rw [occ_of_sent h1]; rfl
    · rw [occ_of_sent h2, Bool.or_true]
  | .S, h | .K, h | .I, h | .x _, h => by cases h

theorem sent_false_of_occ {t : Tm} (h : occ 0 t = false) : sent t = false := by
  cases hb : sent t with
  | false => rfl
  | true => rw [occ_of_sent hb] at h; cases h

/-- **Sentinel law** (bare-`S` entry).  If at the frame start no `g'` and no `S g'` is the argument of a
function other than the bare `S`, the same holds along the whole run; so a template whose frame end has such
an argument has no inner frame.  (With the outer context `S [·]` the frame start of a template that has `g` only
inside `S g` is of this kind.) -/
theorem sentinel_law (c : NCert) (h0 : sent (subst (frameSub c) c.top) = false)
    (h1 : sent (subst (endSub c) c.top) = true) : trun c.ifr c.ifStart ≠ some c.ifEnd := by
  intro h
  have b1 : sent c.ifEnd = false := sent_trun h h0
  have b2 : sent c.ifEnd = true := sent_ton c.ifpush h1
  rw [b2] at b1; cases b1

/-- Plan step 2, frame side: template `H (S g) P (h P) Y`, `H` closed and `H ≠ S`, outer context `S [·]`. -/
theorem poetH_no_frame (c : NCert) (H : Tm) (hH : hasVar H = false) (hne : H ≠ .S)
    (hctx : fill c.octx (.x 0) = .S ◦ .x 0)
    (htop : c.top = H ◦ (.S ◦ .x 0) ◦ .x 3 ◦ (.x 2 ◦ .x 3) ◦ .x 1) :
    trun c.ifr c.ifStart ≠ some c.ifEnd := by
  have sH : sent H = false := sent_false_of_occ (occ_of_closed 0 hH)
  have sI : sent (cl c.ibase) = false := sent_false_of_occ (occ_cl 0 c.ibase)
  have e1 : subst (frameSub c) c.top = H ◦ (.S ◦ (.S ◦ .x 0)) ◦ .x 3 ◦ (cl c.ibase ◦ .x 3) ◦ .x 1 := by
    rw [htop]
    show Tm.app (Tm.app (Tm.app (Tm.app (subst (frameSub c) H) (Tm.app .S (fill c.octx (.x 0)))) (.x 3))
      (Tm.app (cl c.ibase) (.x 3))) (.x 1) = _
    rw [subst_closed _ hH, hctx]
  have e2 : subst (endSub c) c.top =
      H ◦ (.S ◦ .x 0) ◦ fill c.ictx (.x 3) ◦ (.x 3 ◦ fill c.ictx (.x 3)) ◦ .x 1 := by
    rw [htop]
    show Tm.app (Tm.app (Tm.app (Tm.app (subst (endSub c) H) (Tm.app .S (.x 0))) (fill c.ictx (.x 3)))
      (Tm.app (.x 3) (fill c.ictx (.x 3)))) (.x 1) = _
    rw [subst_closed _ hH]
  refine sentinel_law c ?_ ?_
  · rw [e1]
    refine sent_mk (fun e => by rcases e with e | e <;> cases e)
      (sent_mk (fun e => by
          rcases e with e | e
          · cases e
          · injection e with _ e2; cases e2)
        (sent_mk (fun e => by rcases e with e | e <;> cases e)
          (sent_mk (fun e => by rcases e with e | e <;> cases e) sH
            (sent_mk (fun _ => rfl) rfl (sent_mk (fun _ => rfl) rfl rfl))) rfl)
        (sent_mk (fun e => by rcases e with e | e <;> cases e) sI rfl)) rfl
  · rw [e2]
    have k : sent (H ◦ (.S ◦ .x 0)) = true := by
      rw [sent_app, decide_eq_true (rfl : (Tm.S ◦ Tm.x 0) = Tm.S ◦ Tm.x 0), decide_eq_false hne]
      simp only [Bool.or_true, Bool.not_false, Bool.and_true, Bool.true_or]
    have k2 : ∀ (t a : Tm), sent t = true → sent (t ◦ a) = true := fun t a h => by
      rw [sent_app, h, Bool.or_true, Bool.true_or]
    exact k2 _ _ (k2 _ _ (k2 _ _ k))

/-- **Plan step 2 is empty for every closed `H`** (no bound, no search): with the outer context `S [·]` and a
non-degenerate inner context, the template `H (S g) P (h P) Y` never has both an inner block and an inner
frame.  For `H = S` the block fails (`poet_no_block`, although the frame is one step: `poet_frame`); for
`H ≠ S` the frame fails (`poetH_no_frame`). -/
theorem step2_empty (c : NCert) (H : Tm) (hH : hasVar H = false) (hctx : fill c.octx (.x 0) = .S ◦ .x 0)
    (hn : NonDeg c.ictx) (htop : c.top = H ◦ (.S ◦ .x 0) ◦ .x 3 ◦ (.x 2 ◦ .x 3) ◦ .x 1) :
    ¬ (trun c.ib c.ibStart = some c.ibEnd ∧ trun c.ifr c.ifStart = some c.ifEnd) := by
  intro ⟨hb, hf⟩
  by_cases e : H = .S
  · subst e; exact poet_no_block c hn htop hb
  · exact poetH_no_frame c H hH e hctx htop hf

/-! ## Plan step 3: the delayed unit `octx[g'] = S y (S z g')` -/

/-- **Argument law** (`bareg_law` for any outer context): if in `octx[g']` every `g'` that is an argument is
the argument of `S z`, the same holds along the frame run; so a frame end with a `g'` that is the argument of
another function is not reached. -/
theorem arg_law (c : NCert) (z : Tm) (hne : fill c.octx (.x 0) ≠ .x 0)
    (hs : arg0 z (fill c.octx (.x 0)) = false) (hb : arg0 z (subst (endSub c) c.top) = true) :
    trun c.ifr c.ifStart ≠ some c.ifEnd := by
  intro h
  have hne' : ∀ i, frameSub c i ≠ .x 0 := by
    intro i
    cases i with
    | zero => exact hne
    | succ k =>
      intro e
      have := frameSub_free c (k + 1) (Nat.succ_ne_zero k)
      rw [e] at this
      exact Bool.noConfusion (show true = false from this)
  have hs' : ∀ i, arg0 z (frameSub c i) = false := by
    intro i
    cases i with
    | zero => exact hs
    | succ k => exact arg0_false_of_occ z (frameSub_free c (k + 1) (Nat.succ_ne_zero k))
  have b1 : arg0 z c.ifEnd = false := arg0_trun h (arg0_subst (frameSub c) hne' hs' c.top)
  have b2 : arg0 z c.ifEnd = true := arg0_ton c.ifpush hb
  rw [b2] at b1; cases b1

theorem ne_x_of_closed {t : Tm} (h : hasVar t = false) (i : Nat) : t ≠ .x i := fun e => by
  rw [e] at h; cases h

/-- Plan step 3, first reading (template `H (S g) P (h P) Y`, any `H`, delayed unit `S y (S z g')`, `y`, `z`
closed): no inner frame.  The frame end has `g'` as the argument of the bare `S`; the frame start has it only
as the argument of `S z`. -/
theorem delayed_no_frame (c : NCert) (y z H : Tm) (hy : hasVar y = false) (hz : hasVar z = false)
    (hctx : fill c.octx (.x 0) = .S ◦ y ◦ (.S ◦ z ◦ .x 0))
    (htop : c.top = H ◦ (.S ◦ .x 0) ◦ .x 3 ◦ (.x 2 ◦ .x 3) ◦ .x 1) :
    trun c.ifr c.ifStart ≠ some c.ifEnd := by
  have ay : arg0 z y = false := arg0_false_of_occ z (occ_of_closed 0 hy)
  have az : arg0 z z = false := arg0_false_of_occ z (occ_of_closed 0 hz)
  refine arg_law c z (by rw [hctx]; intro e; cases e) ?_ ?_
  · rw [hctx]
    exact arg0_mk (fun e => by cases e)
      (arg0_mk (fun e => absurd e (ne_x_of_closed hy 0)) rfl ay)
      (arg0_mk (fun _ => rfl) (arg0_mk (fun e => absurd e (ne_x_of_closed hz 0)) rfl az) rfl)
  · rw [htop]
    have k : arg0 z (subst (endSub c) H ◦ (.S ◦ .x 0)) = true := by
      have k0 : arg0 z (.S ◦ .x 0) = true := by
        rw [arg0_app, decide_eq_true (rfl : Tm.x 0 = Tm.x 0),
          decide_eq_false (fun e : Tm.S = Tm.S ◦ z => by cases e)]
        rfl
      rw [arg0_app, k0, Bool.or_true]
    have k2 : ∀ (t a : Tm), arg0 z t = true → arg0 z (t ◦ a) = true := fun t a h => by
      rw [arg0_app, h, Bool.or_true, Bool.true_or]
    exact k2 _ _ (k2 _ _ (k2 _ _ k))

theorem arg0_subst_keep {y : Tm} (s : Nat → Tm) (hs0 : s 0 = .x 0) (hs : ∀ i, i ≠ 0 → occ 0 (s i) = false)
    (hsy : subst s y = y) : ∀ t : Tm, arg0 y t = false → arg0 y (subst s t) = false
  | .x i, _ => by
    cases i with
    | zero => show arg0 y (s 0) = false; rw [hs0]; rfl
    | succ k => exact arg0_false_of_occ y (hs (k + 1) (Nat.succ_ne_zero k))
  | .app f a, h => by
    obtain ⟨h0, h1, h2⟩ := arg0_inv h
    refine arg0_mk (fun e => ?_) (arg0_subst_keep s hs0 hs hsy f h1) (arg0_subst_keep s hs0 hs hsy a h2)
    have ea : a = .x 0 := by
      match a, e with
      | .x i, e =>
        cases i with
        | zero => rfl
        | succ k =>
          have := hs (k + 1) (Nat.succ_ne_zero k)
          have e' : s (k + 1) = .x 0 := e
          rw [e'] at this
          exact Bool.noConfusion (show true = false from this)
      | .app _ _, e => cases e
      | .S, e | .K, e | .I, e => cases e
    rw [h0 ea]
    show Tm.app .S (subst s y) = _
    rw [hsy]
  | .S, _ | .K, _ | .I, _ => rfl

theorem occ0_fill2 : ∀ ctx : Tm, occ 0 (fill ctx (.x 2)) = false
  | .x _ => rfl
  | .app f a => by
    show (occ 0 (fill f (.x 2)) || occ 0 (fill a (.x 2))) = false
    rw [occ0_fill2 f, occ0_fill2 a]; rfl
  | .S | .K | .I => rfl

/-- **Armed-head law.**  Template with a CLOSED head (`thdS c.top = true`), non-degenerate inner context, `h`
occurs in the template, `y` closed.  If the template's first head step leaves no `g` that is an argument of a
function other than `S y`, while the template has one, the inner block fails: the block never rebuilds it. -/
theorem armed_no_block (c : NCert) (y : Tm) (hy : hasVar y = false) {t1 : Tm} (hS : thdS c.top = true)
    (h1 : tstep c.top = some t1) (ha1 : arg0 y t1 = false) (ha : arg0 y c.top = true) (hn : NonDeg c.ictx)
    (h2 : occ 2 c.top = true) : trun c.ib c.ibStart ≠ some c.ibEnd := by
  intro hb
  have hs0 : thdS c.ibStart = true := MultiCounter.thdS_subst (blockSub c) hS
  have st : tstep c.ibStart = some (subst (blockSub c) t1) := by
    show tstep (subst (blockSub c) c.top) = _
    rw [MultiCounter.tstep_subst (blockSub c) hS, h1]; rfl
  have hbs : ∀ i, i ≠ 0 → occ 0 (blockSub c i) = false := by
    intro i hi
    match i, hi with
    | 0, hi => exact absurd rfl hi
    | 1, _ => rfl
    | 2, _ => exact occ0_fill2 c.ictx
    | 3, _ => rfl
    | k + 4, _ => exact decide_eq_false (Nat.succ_ne_zero _)
  have a1 : arg0 y (subst (blockSub c) t1) = false :=
    arg0_subst_keep (blockSub c) rfl hbs (subst_closed _ hy) t1 ha1
  cases hib : c.ib with
  | zero =>
    rw [hib] at hb
    simp only [trun, Option.some.injEq] at hb
    exact ib0_absurd c (fun i hi _ => by rw [thd_of_thdS hS] at hi; cases hi) hn h2 hb
  | succ n =>
    rw [hib] at hb
    simp only [trun, hs0, st, if_true, Option.bind_some] at hb
    have b1 : arg0 y c.ibEnd = false := arg0_trun hb a1
    have b2 : arg0 y c.ibEnd = true := arg0_ton c.ipush ha
    rw [b2] at b1; cases b1

theorem ne_app_self (z : Tm) : z ≠ z ◦ z := fun e => by
  have h : OrbitCouple.sz z = OrbitCouple.sz z + OrbitCouple.sz z := congrArg OrbitCouple.sz e
  have := OrbitCouple.sz_pos z
  omega

/-- Plan step 3, second reading (armed unit at the head: template `S z g w P (h P) Y`, `z`, `w` closed): no
inner block, for every inner context that is non-degenerate.  The first step `S z g w → z w (g w)` puts every
`g` in function position; the block end needs `g` as the argument of `S z`. -/
theorem armed_head_no_block (c : NCert) (z w : Tm) (hz : hasVar z = false) (hw : hasVar w = false)
    (hn : NonDeg c.ictx) (htop : c.top = .S ◦ z ◦ .x 0 ◦ w ◦ .x 3 ◦ (.x 2 ◦ .x 3) ◦ .x 1) :
    trun c.ib c.ibStart ≠ some c.ibEnd := by
  have hyy : hasVar (z ◦ z) = false := by show (hasVar z || hasVar z) = false; rw [hz]; rfl
  have az : arg0 (z ◦ z) z = false := arg0_false_of_occ _ (occ_of_closed 0 hz)
  have aw : arg0 (z ◦ z) w = false := arg0_false_of_occ _ (occ_of_closed 0 hw)
  have w0 : w ≠ .x 0 := ne_x_of_closed hw 0
  refine armed_no_block c (z ◦ z) hyy (t1 := z ◦ w ◦ (.x 0 ◦ w) ◦ .x 3 ◦ (.x 2 ◦ .x 3) ◦ .x 1) ?_ ?_ ?_ ?_ hn ?_
  · rw [htop]; rfl
  · rw [htop]; rfl
  · exact arg0_mk (fun e => by cases e)
      (arg0_mk (fun e => by cases e)
        (arg0_mk (fun e => by cases e)
          (arg0_mk (fun e => by cases e) (arg0_mk (fun e => absurd e w0) az aw)
            (arg0_mk (fun e => absurd e w0) rfl aw)) rfl)
        (arg0_mk (fun e => by cases e) rfl rfl)) rfl
  · rw [htop]
    have k0 : arg0 (z ◦ z) (.S ◦ z ◦ .x 0) = true := by
      rw [arg0_app, decide_eq_true (rfl : Tm.x 0 = Tm.x 0),
        decide_eq_false (fun e : Tm.S ◦ z = Tm.S ◦ (z ◦ z) => by
          injection e with _ e2; exact ne_app_self z e2)]
      rfl
    have k2 : ∀ (t a : Tm), arg0 (z ◦ z) t = true → arg0 (z ◦ z) (t ◦ a) = true := fun t a h => by
      rw [arg0_app, h, Bool.or_true, Bool.true_or]
    exact k2 _ _ (k2 _ _ (k2 _ _ (k2 _ _ k0)))
  · rw [htop]
    show (occ 2 (.S ◦ z ◦ .x 0 ◦ w ◦ .x 3 ◦ (.x 2 ◦ .x 3)) || occ 2 (.x 1)) = true
    have : occ 2 (.S ◦ z ◦ .x 0 ◦ w ◦ .x 3 ◦ (.x 2 ◦ .x 3)) = true := occ_app.2 (Or.inr rfl)
    rw [this]; rfl

/-! ## Route (a): the class `UnitSy` (driver in a unit, ANY head; the closed-head class is `Prog` below) -/

/-- **Frozen unit, for a block.**  Every driver occurrence of the template in a unit `(S y)^J g a1`, the driver
context `S y [·]` (`y` closed), the driver occurs and is not in `a1`: a passing block test forces the read and
the write substitution to agree on `a1`.  No condition on the head of the template. -/
theorem frozen_unit_block (c : KCert) (p : Phase) {y a1 : Tm} {J : Nat}
    (hG : Good p.drv (tw p.drv y J ◦ a1) p.top) (ho : occ p.drv p.top = true)
    (hd : p.drv < c.k) (hcx : ∀ u, fill (c.cx p.drv) u = .S ◦ y ◦ u) (hy : hasVar y = false)
    (hr1 : p.rdAt p.drv = 1) (hw0 : p.wrAt p.drv = 0) (ho1 : occ p.drv a1 = false)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) :
    subst (sw c p) a1 = subst (sr c p) a1 := by
  have d1 : sr c p p.drv = .S ◦ y ◦ .x p.drv := by
    simp only [sr, MultiCounter.subK, if_pos hd, hr1]; exact hcx _
  have d2 : sw c p p.drv = .x p.drv := by
    simp only [sw, MultiCounter.subK, if_pos hd, hw0]; rfl
  have fr : ∀ a, occ p.drv a = false → occ p.drv (subst (sr c p) a) = false := fun a ha =>
    occ_subK_free c.k _ _ _ p.drv hd a ha (Or.inl (occ_xk c.k p.drv hd))
  exact frozen_unit (sr c p) (sw c p) p.push hy hG ho ho1 d1 fr d2 hb

/-- Phase `i` has the `UnitSy` shape: every occurrence of the driver in the template lies in a unit
`(S y)^J g a1` (`y` closed, driver not in `a1`), the driver's context acts as `u ↦ S y u`, and every other slot
the template mentions occurs in `a1`.  The head of the template is not constrained (it may be closed). -/
def unitSyAt (c : KCert) (i : Nat) : Prop :=
  ∃ (y a1 : Tm) (J : Nat), Good (c.ph i).drv (tw (c.ph i).drv y J ◦ a1) (c.ph i).top ∧
    (∀ u, fill (c.cx (c.ph i).drv) u = .S ◦ y ◦ u) ∧ hasVar y = false ∧ occ (c.ph i).drv a1 = false ∧
    ∀ j, j < c.k → j ≠ (c.ph i).drv → occ j (c.ph i).top = true → occ j a1 = true

/-- In a phase of `UnitSy` shape that passes its tests and mentions its driver, every non-driver slot the
template mentions, with a non-degenerate context, is written back exactly as read. -/
theorem unitSyAt_wr_eq_rd (c : KCert) (i : Nat) (hP : c.PhaseOk i) (hH : unitSyAt c i)
    (hod : occ (c.ph i).drv (c.ph i).top = true) (j : Nat) (hj : j < c.k)
    (hjd : j ≠ (c.ph i).drv) (ho : occ j (c.ph i).top = true) (hn : NonDeg (c.cx j)) :
    (c.ph i).wrAt j = (c.ph i).rdAt j := by
  obtain ⟨y, a1, J, hG, hcx, hy, ho1, hsl⟩ := hH
  obtain ⟨hd, hb, hr1, hw0, _⟩ := hP
  have f1 := frozen_unit_block c (c.ph i) hG hod hd hcx hy hr1 hw0 ho1 hb
  have key : sw c (c.ph i) j = sr c (c.ph i) j := subst_eq_occ a1 f1 (hsl j hj hjd ho)
  simp only [sw, sr, MultiCounter.subK, if_pos hj] at key
  exact itrT_inj hn _ _ _ key

/-- **Per phase**: if phase `i + 1` of a checked certificate has the `UnitSy` shape, no slot is genuinely
coupled at phase `i`. -/
theorem not_genuineAt_of_unitSyAt (c : KCert) {t : Term} (hc : MultiCounter.check c t = true) (i j : Nat)
    (hj : j < c.k) (hH : unitSyAt c (i + 1)) : ¬ GenuineCoupledAt c i j := by
  intro hg
  obtain ⟨hjd, hw, ho, hn, hod, _⟩ := (genuineCoupledAt_iff c hc i j hj).1 hg
  exact no_gain (unitSyAt_wr_eq_rd c (i + 1) (c.phaseOk_all hc (i + 1)) hH hod j hj hjd ho hn) hw

/-- The class `UnitSy`: every phase has the `UnitSy` shape. -/
def UnitSy (c : KCert) : Prop := ∀ i, unitSyAt c i

/-- **The law for any head, class `UnitSy`**: no `UnitSy` certificate, on any term, is genuinely coupled. -/
theorem unitSy_not_genuine (c : KCert) (t : Term) (hH : UnitSy c) : ¬ GenuineCoupled c t := by
  intro ⟨hc, i, j, hj, hg⟩
  exact not_genuineAt_of_unitSyAt c hc i j hj (hH (i + 1)) hg

/-! ## A closed-head member of `UnitSy`: census sample 9 -/

/-- Sample 9's three-phase certificate (`LinearCerts.c09`) as a two-slot `KCert`. -/
def K09 : KCert := MultiCounter.ofMulti LinearCerts.c09

/-- `S (S S S)`: the `y` of sample 9's context `S y [·]`, and the head of its second template. -/
def yT : Tm := .S ◦ (.S ◦ .S ◦ .S)

theorem ph_three (c : KCert) (h : c.len = 3) (i : Nat) :
    c.ph i = c.ph 0 ∨ c.ph i = c.ph 1 ∨ c.ph i = c.ph 2 := by
  have hlt : i % 3 < 3 := Nat.mod_lt i (by decide)
  have key : ∀ r, r < 3 → i % 3 = r → c.ph i = c.ph r := fun r hr e => by
    show c.phases.getD (i % c.len) default = c.phases.getD (r % c.len) default
    rw [h, e, Nat.mod_eq_of_lt hr]
  match hr : i % 3, hlt with
  | 0, _ => exact Or.inl (key 0 (by decide) hr)
  | 1, _ => exact Or.inr (Or.inl (key 1 (by decide) hr))
  | 2, _ => exact Or.inr (Or.inr (key 2 (by decide) hr))
  | n + 3, hl => exact absurd hl (by omega)

theorem slot09 (top a1 : Tm) (h1 : occ 1 a1 = true) :
    ∀ j, j < K09.k → j ≠ 0 → occ j top = true → occ j a1 = true := by
  intro j hj hjd _
  have hj2 : j < 2 := hj
  have e : j = 1 := by omega
  rw [e]; exact h1

/-- Sample 9's certificate is in `UnitSy`: context `S y [·]` with `y = S(SSS)`; templates `S y g (Y (S y Y))`
(`J = 1`), `y Z (g Y)` (`J = 0`, the unit is the second argument of the closed head `y`) and
`S y g (S S S y Y)` (`J = 1`). -/
theorem unitSy_K09 : UnitSy K09 := by
  intro i
  unfold unitSyAt
  rcases ph_three K09 rfl i with e | e | e
  · rw [e]
    exact ⟨yT, .x 1 ◦ (.S ◦ yT ◦ .x 1), 1, .node, fun _ => rfl, rfl, rfl, slot09 _ _ rfl⟩
  · rw [e]
    exact ⟨yT, .x 1, 0, .app (.app (.free rfl) (.free rfl)) .node, fun _ => rfl, rfl, rfl, slot09 _ _ rfl⟩
  · rw [e]
    exact ⟨yT, (.S ◦ .S ◦ .S ◦ yT) ◦ .x 1, 1, .node, fun _ => rfl, rfl, rfl, slot09 _ _ rfl⟩

/-- Every template of sample 9's certificate has a closed head (`S`). -/
theorem closed_head_K09 (i : Nat) : thdS (K09.ph i).top = true := by
  rcases ph_three K09 rfl i with e | e | e <;> rw [e] <;> rfl

/-- Sample 9's certificate is checked at the end node of the path `[(5, 1)]` from `t09`. -/
theorem K09_checked :
    ∃ v, SpineLift.follow [(5, 1)] LinearCerts.t09 = some v ∧ MultiCounter.check K09 v = true := by
  have h := LinearCerts.check09
  unfold SpineLift.checkPath at h
  cases hv : SpineLift.follow [(5, 1)] LinearCerts.t09 with
  | none => rw [hv] at h; cases h
  | some v => rw [hv] at h; exact ⟨v, rfl, MultiCounter.check_ofMulti h⟩

/-- The driver of sample 9's certificate is live at EVERY phase (in particular at phase 1, template
`y Z (g Y)`, the one phase of `K09` whose head is a closed program rather than the driver's own layer). -/
theorem live_K09 (i : Nat) : Live K09 i (K09.ph i).drv := by
  rcases ph_three K09 rfl i with e | e | e <;> unfold Live <;> rw [e] <;> exact ⟨by decide, rfl, rfl⟩

/-- `UnitSy` contains sample 9's certificate, whose templates all have head `S`.  `UnitSy` is the law for ANY
head: it is not a class of closed-head templates (see `open_head_Hd`); the closed-head class is `Prog`. -/
theorem unitSy_closed_head :
    (∃ v, SpineLift.follow [(5, 1)] LinearCerts.t09 = some v ∧ MultiCounter.check K09 v = true) ∧
    UnitSy K09 ∧ (∀ i, thdS (K09.ph i).top = true) ∧ (∀ i, Live K09 i (K09.ph i).drv) ∧
    ∀ (c : KCert) (t : Term), UnitSy c → ¬ GenuineCoupled c t :=
  ⟨K09_checked, unitSy_K09, closed_head_K09, live_K09, unitSy_not_genuine⟩

/-! ## The closed-head class `Prog` (Wizard fix 1) -/

/-- Phase `i` has the `Prog` shape: the template has a CLOSED head (`thdS`), every occurrence of the driver
lies in a bare unit `g a1` (`J = 0`: the driver is in function position, under no layer of its own), the
driver's context acts as `u ↦ S y u` with `y` closed, the driver is not in `a1`, and every other slot the
template mentions occurs in `a1`. -/
def progAt (c : KCert) (i : Nat) : Prop :=
  thdS (c.ph i).top = true ∧ ∃ y a1 : Tm, Good (c.ph i).drv (.x (c.ph i).drv ◦ a1) (c.ph i).top ∧
    (∀ u, fill (c.cx (c.ph i).drv) u = .S ◦ y ◦ u) ∧ hasVar y = false ∧ occ (c.ph i).drv a1 = false ∧
    ∀ j, j < c.k → j ≠ (c.ph i).drv → occ j (c.ph i).top = true → occ j a1 = true

theorem prog_unit (c : KCert) (i : Nat) (h : progAt c i) : unitSyAt c i := by
  obtain ⟨_, y, a1, r⟩ := h
  exact ⟨y, a1, 0, r⟩

/-- **Per phase**: if phase `i + 1` of a checked certificate has the `Prog` shape (closed head, driver in a
bare unit), no slot is genuinely coupled at phase `i`. -/
theorem not_genuineAt_of_progAt (c : KCert) {t : Term} (hc : MultiCounter.check c t = true) (i j : Nat)
    (hj : j < c.k) (hH : progAt c (i + 1)) : ¬ GenuineCoupledAt c i j :=
  not_genuineAt_of_unitSyAt c hc i j hj (prog_unit c (i + 1) hH)

/-- The class `Prog`: every phase has a closed head and the driver in a bare unit. -/
def Prog (c : KCert) : Prop := ∀ i, progAt c i

/-- **Outcome (i), class `Prog`** (closed-head templates): no `Prog` certificate is genuinely coupled. -/
theorem prog_not_genuine (c : KCert) (t : Term) (hH : Prog c) : ¬ GenuineCoupled c t :=
  unitSy_not_genuine c t (fun i => prog_unit c i (hH i))

/-- Phase 1 of `K09` (template `y Z (g Y)`) has the `Prog` shape; phases 0 and 2 do not (`J = 1` there). -/
theorem prog1 : progAt K09 1 :=
  ⟨rfl, yT, .x 1, .app (.app (.free rfl) (.free rfl)) .node, fun _ => rfl, rfl, rfl, slot09 _ _ rfl⟩

/-- `Y (S y Y)`: the driver's argument in the first template of `cProg`. -/
def A0 : Tm := .x 1 ◦ (.S ◦ yT ◦ .x 1)
/-- `S S S y Y`: the driver's argument in the third template of `cProg`. -/
def B0 : Tm := .S ◦ .S ◦ .S ◦ yT ◦ .x 1

/-- Sample 9 re-templated one head step later in phases 0 and 2 (due to the Wizard): templates `y A (g A)`,
`y Z (g Y)`, `y B (g B)`, a closed program `y = S(SSS)` at the head in every phase. -/
def cProg : MultiCert.MCert := { LinearCerts.c09 with
  phases := [{ LinearCerts.c09.ph 0 with top := yT ◦ A0 ◦ (.x 0 ◦ A0), frameLen := 3 },
             { LinearCerts.c09.ph 1 with frameLen := 7 },
             { LinearCerts.c09.ph 2 with top := yT ◦ B0 ◦ (.x 0 ◦ B0), frameLen := 12 }]
  trLen := 6 }

theorem checkProg : SpineLift.checkPath (fun v => MultiCert.check cProg v) [(5, 1)] LinearCerts.t09 = true := by
  decide +kernel

/-- `cProg` as a two-slot `KCert`. -/
def KProg : KCert := MultiCounter.ofMulti cProg

theorem prog_all : Prog KProg := by
  intro i
  unfold progAt
  rcases ph_three KProg rfl i with e | e | e <;> rw [e]
  · exact ⟨rfl, yT, A0, .app (.app (.free rfl) (.free rfl)) .node, fun _ => rfl, rfl, rfl, slot09 _ _ rfl⟩
  · exact ⟨rfl, yT, .x 1, .app (.app (.free rfl) (.free rfl)) .node, fun _ => rfl, rfl, rfl, slot09 _ _ rfl⟩
  · exact ⟨rfl, yT, B0, .app (.app (.free rfl) (.free rfl)) .node, fun _ => rfl, rfl, rfl, slot09 _ _ rfl⟩

theorem KProg_checked :
    ∃ v, SpineLift.follow [(5, 1)] LinearCerts.t09 = some v ∧ MultiCounter.check KProg v = true := by
  have h := checkProg
  unfold SpineLift.checkPath at h
  cases hv : SpineLift.follow [(5, 1)] LinearCerts.t09 with
  | none => rw [hv] at h; cases h
  | some v => rw [hv] at h; exact ⟨v, rfl, MultiCounter.check_ofMulti h⟩

theorem live_KProg (i : Nat) : Live KProg i (KProg.ph i).drv := by
  rcases ph_three KProg rfl i with e | e | e <;> unfold Live <;> rw [e] <;> exact ⟨by decide, rfl, rfl⟩

/-- **Outcome (i) for closed-head templates, route (a).**  `KProg` is checked (at the end node of the path
`[(5, 1)]` from `t09`), lies in `Prog` (closed program at the head and driver in a bare unit, in every
phase), and its driver is live at every phase; and no `Prog` certificate, on any term, is genuinely coupled.
The same node has a driver-headed certificate in `OrbitCouple.HeadSy` (`headSy_Hd`): the closed head is a
choice of template, not a property of the run. -/
theorem prog_closed_head :
    (∃ v, SpineLift.follow [(5, 1)] LinearCerts.t09 = some v ∧ MultiCounter.check KProg v = true) ∧
    Prog KProg ∧ (∀ i, Live KProg i (KProg.ph i).drv) ∧
    ∀ (c : KCert) (t : Term), Prog c → ¬ GenuineCoupled c t :=
  ⟨KProg_checked, prog_all, live_KProg, prog_not_genuine⟩

/-! ## Disclosure (Wizard fix 3): the same node has a driver-headed certificate in `HeadSy` -/

/-- `S S S y`. -/
def Cc : Tm := .S ◦ .S ◦ .S ◦ yT
/-- The two terms a block pushes. -/
def push2 (X Z : Tm) : List Tm := [Z ◦ X, .S ◦ X ◦ (Z ◦ X)]
/-- `g (S y g)`. -/
def Ax : Tm := .x 0 ◦ (.S ◦ yT ◦ .x 0)

/-- Sample 9 once more (due to the Wizard), with DRIVER-HEADED templates `g A`, `g Y`, `g B`. -/
def cHd : MultiCert.MCert := { LinearCerts.c09 with
  phases := [{ top := .x 0 ◦ A0, blockLen := 4, zn := .x 2, push := push2 (.x 0 ◦ A0) A0,
               frameLen := 3, cY := 0, ga := 0, yb := 1, fz := .x 2, fpush := push2 Ax Cc },
             { top := .x 0 ◦ .x 1, blockLen := 4, zn := .x 2, push := push2 (.x 0 ◦ .x 1) (.x 1),
               frameLen := 3, cY := 0, ga := 0, yb := 0, fz := .x 2, fpush := [.S ◦ .x 0 ◦ (Cc ◦ .x 0)] },
             { top := .x 0 ◦ B0, blockLen := 4, zn := .x 2, push := push2 (.x 0 ◦ B0) B0,
               frameLen := 8, cY := 0, ga := 1, yb := 0, fz := .x 2,
               fpush := [.S ◦ (.S ◦ yT ◦ .x 0) ◦ Ax] ++ push2 (Cc ◦ .x 0) Cc }]
  trLen := 9 }

theorem checkHd : SpineLift.checkPath (fun v => MultiCert.check cHd v) [(5, 1)] LinearCerts.t09 = true := by
  decide +kernel

/-- The driver-headed certificate of the same node lies in the class `OrbitCouple.HeadSy` of Goal C. -/
theorem headSy_Hd : OrbitCouple.HeadSy (MultiCounter.ofMulti cHd) := by
  intro i
  unfold OrbitCouple.headSyAt
  rcases ph_three (MultiCounter.ofMulti cHd) rfl i with e | e | e <;> rw [e]
  · exact ⟨yT, A0, [], rfl, fun _ => rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨yT, .x 1, [], rfl, fun _ => rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨yT, B0, [], rfl, fun _ => rfl, rfl, rfl, fun _ h => by cases h⟩

/-- `UnitSy` is not a class of closed-head templates: it contains `cHd`, all of whose templates are
driver-headed. -/
theorem open_head_Hd : UnitSy (MultiCounter.ofMulti cHd) ∧
    ∀ i, thdS ((MultiCounter.ofMulti cHd).ph i).top = false := by
  constructor
  · intro i
    unfold unitSyAt
    rcases ph_three (MultiCounter.ofMulti cHd) rfl i with e | e | e <;> rw [e]
    · exact ⟨yT, A0, 0, .node, fun _ => rfl, rfl, rfl, slot09 _ _ rfl⟩
    · exact ⟨yT, .x 1, 0, .node, fun _ => rfl, rfl, rfl, slot09 _ _ rfl⟩
    · exact ⟨yT, B0, 0, .node, fun _ => rfl, rfl, rfl, slot09 _ _ rfl⟩
  · intro i
    rcases ph_three (MultiCounter.ofMulti cHd) rfl i with e | e | e <;> rw [e] <;> rfl

/-! ## What `cPeel` and `coupled_block` lack (Wizard fixes 4 and 5) -/

/-- **No outer frame without `Y`.**  If the template mentions `g` and not `Y`, the outer frame test fails for
every `ofr`, `ofpush`, bases and contexts: its end mentions `x 0` (at `g`), its start does not. -/
theorem no_outer_frame (c : NCert) (h0 : occ 0 c.top = true) (h1 : occ 1 c.top = false) :
    trun c.ofr c.ofStart ≠ some c.ofEnd := by
  intro h
  have b : occ 0 c.ofEnd = true :=
    OrbitImage.VarLaw.occ_ton 0 c.ofpush _ (occ_subst_of 0 _ c.top 0 h0 rfl)
  have a := OrbitImage.VarLaw.occ_trun 0 h b
  obtain ⟨l, hl, hs⟩ := occ_subst 0 _ c.top a
  match l, hl, hs with
  | 0, _, hs =>
    rw [show sub4 (cl c.obase) (.x 0) (cl c.ibase) (.x 3) 0 = cl c.obase from rfl, occ_cl] at hs; cases hs
  | 1, hl, _ => rw [h1] at hl; cases hl
  | 2, _, hs =>
    rw [show sub4 (cl c.obase) (.x 0) (cl c.ibase) (.x 3) 2 = cl c.ibase from rfl, occ_cl] at hs; cases hs
  | 3, _, hs => cases hs
  | k + 4, _, hs => exact absurd (of_decide_eq_true hs) (Nat.succ_ne_zero _)

/-- `cPeel`'s template has no outer frame, whatever the outer frame data, bases and contexts: `Y` is absent.
This is a statement about THIS template; it does not show that `Y` cannot be added by changing the template. -/
theorem peel_no_outer_frame (c : NCert) (htop : c.top = cPeel.top) : trun c.ofr c.ofStart ≠ some c.ofEnd :=
  no_outer_frame c (by rw [htop]; rfl) (by rw [htop]; rfl)

/-- The block of `coupled_block` as a `KCert` phase: slots `g` (context `Ot [·]`) and `P` (context `M [·]`),
`rd = [1, 0]`, `wr = [0, 1]`.  Bases, frame and transient data are dummies. -/
def cCb : KCert where
  ctxs := [Ot (.x 0), Mt ◦ .x 0]
  bases := [S, S]
  phases := [{ top := .S ◦ .S ◦ .x 1 ◦ (.x 0 ◦ .x 1) ◦ .x 2, drv := 0, blockLen := 5, rd := [1, 0], wr := [0, 1],
               zn := .x 1 ◦ (Mt ◦ .x 1), push := [.x 2, .x 1 ◦ (Ot (.x 0) ◦ .x 1) ◦ .x 2],
               frameLen := 0, cr := [], src := [], ex := [], fz := .S, fpush := [] }]
  trLen := 0
  n0 := []
  z0 := S

/-- **The coupled block under `KCert`'s block contract** (`blockStart → blockEnd`, `wr 1 = 1 > rd 1 = 0`). -/
theorem cb_block : trun (cCb.ph 0).blockLen (cCb.blockStart (cCb.ph 0)) = some (cCb.blockEnd (cCb.ph 0)) := by
  decide

/-- **`coupled_block`'s template is in no checked two-slot certificate** with driver context `Ot [·]` and fed
context `M [·]`: the live driver would need a twin slot with its own context (`OrbitLaw.twin`), and the only
other slot has a different one.  (More slots, or other contexts, are not covered.) -/
theorem coupled_no_cert (c : KCert) (t : Term) (hc : MultiCounter.check c t = true) (i : Nat)
    (hd : (c.ph i).drv = 0) (htop : (c.ph i).top = .S ◦ .S ◦ .x 1 ◦ (.x 0 ◦ .x 1) ◦ .x 2) (hk : c.k = 2)
    (h0 : c.cx 0 = Ot (.x 0)) (h1 : c.cx 1 = Mt ◦ .x 0) : False := by
  have hl : Live c i 0 := ⟨by rw [hk]; decide, by rw [htop]; rfl, by rw [h0]; rfl⟩
  obtain ⟨j, hl', hj, e, _⟩ := OrbitImage.OrbitLaw.twin c hc i 0 hl
  rw [hd] at hj
  have hj2 := hl'.1
  rw [hk] at hj2
  have : j = 1 := by omega
  rw [this, h0, h1] at e
  exact absurd e (by intro h; cases h)

end OrbitImage.OrbitClosed
