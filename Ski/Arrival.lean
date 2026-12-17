import Ski.DriverSig
import Ski.BlockShape
import Ski.CoupledDesign
open Term

/-!
# Arrival: the arrival split of a driver-headed block, and its easy regions (Goal J)

Notes: `notes/P3-ORBIT-ALGEBRA.md`, Goal J, the Wizard's feasibility entry of 2026-12-17 ("hole-position
decomposition").  Goal J's first open sentence is layer CONSERVATION (`Conserve.ConserveAt`: every non-driver
slot is written back with as many layers as it was read) for every checked `Visible` `KCert`.  This module
treats the blocks whose template is HEADED BY THE DRIVER (`p.top = ton (x d) items`, `d = drv`, `rd d = 1`,
`wr d = 0`) and passes its block test (`trun blockLen (blockStart p) = some (blockEnd p)`), and splits them by
the ARITY of the driver node at the arrival.  Nothing here is about templates with another head.

THE SPLIT (`arrival_split`).  Either `blockLen = 0` (class F), or the last step is
`S (x d A₁ … A_m) b c R → x d A₁ … A_m c (b c) R` (`TwinLaw.trun_last`, `UnitLaw.three_items`,
`TwinLaw.step_items`): the stepping term is `ton S (a :: b :: c :: R)` with `thd a = x d`, and the block end is
`ton (x d) (targs a ++ c :: (b ⋆ c) :: R)`.  `arity a = |targs a|` is `m`; `arityAt c p` reads it off the run
(`arityAt_eq`), so the class of a designed certificate is decided by `decide`.

CLASS F IS DEAD.  `shift_trace`: if the written items followed by anything are a NONEMPTY list of terms free of
`x j` followed by the read items, `x j` (a slot whose context keeps its hole) occurs in no item (the generalisation
of `Dilemma.cblock_trace` from a shift by one to a shift by any positive length).  `F_no_slot`: with `blockLen =
0` the block start equals the block end, `fill (cx d) (x d)` applied to the read items equals `x d` applied to the
written items and the push; a `NonDeg` driver context has at least one spine argument, every one holding only
`x d`, so no non-driver slot with a hole-keeping context occurs in the template.  `blockLen_pos_of_check`: in a
checked `Visible` certificate every driver-headed phase has `0 < blockLen`, because the driver is live and
`OrbitLaw.twin` gives another slot the template mentions.  `F_of_head_hole`: a driver context with its hole at
the head (`thd (fill C (x d)) = x d`, as `CoupledDesign.CY = [·] c0`) makes every passing driver-headed block
class F (`stop_unique` at zero steps); `head_hole_dead`: such a driver drives no DRIVER-HEADED phase of a checked `Visible`
certificate.

CLASS H: THE BLOCK IS FIXED BY THE DRIVER CONTEXT.  Hypothesis: the generic run `BlockShape.gen (cx d) |items|`
arrives at `x 0` with end items `u` (then `BlockShape.blockLen_eq` fixes `blockLen` and the end; `arityAt` is
not needed).  `end_items_eq`, `position_eq` (**the position map**): the written form of template item `i` is the
reading `subst (readSub c p d items) u_i` of the generic end item.  (a) `identity_conserves`: if `u_i = y_{i+1}`,
every slot of `NonDeg` context occurring in item `i` has `wr = rd` (`subst_eq_occ`, `itrT_inj`).  (b)
`survivor`: a non-driver slot `x j` occurs in the written form of item `i` only if it occurs in some item `l`
with `y_{l+1}` occurring in `u_i` (`occ_gen_le`: the generic run holds only `x 0 … x r`).  (c)
`bare_position_layers`: if item `i` is the bare slot `x j`, `rd j ≤ wr j`, then the reading of `u_i` is
`itrT (cx j) (readSub (i+1)) (wr j − rd j)`: a gain at a bare position is a LAYERED reading of its own fresh
variable.  Nothing says which `u_i` can arise; `cb`'s `u_0 = S y₁` does (`cb_layered`, `cb_gains`).

CLASS W: THE FROZEN PREFIX (arity `m ≥ 1`).  `good_subst`: `OrbitCouple.Good` is carried through a substitution
that sends every variable other than `x 0` to a term free of `x d` (no hypothesis on `σ 0`; head-ness enters only in `prefix_frozen`).
`good_prefix_eq`: a `Good` term headed by `x d` is the node applied to further arguments; `good_head_prefix` is
`good_head2` for any arity.  `good_end`: a run that is `Good` for `N` at some step and ends headed by `x d` ends
at `N` applied to further arguments (`le_of_trun_some`: the `Good` step precedes the stop).  `prefix_frozen`: if
the generic run is, after `s` steps, `Good` for `x 0 y₁ … y_m` (`goodAt`, decidable on the driver context) and
the driver variable occurs in no template item, then the first `m` written items are the first `m` read items;
`prefix_conserves` / `prefix_conserves_of_goodAt`: every slot of `NonDeg` context occurring in one of the first
`m` template items has `wr = rd`, WHATEVER THE LATER ITEMS HOLD (this drops the "rest slot-free" condition of
`headSyAt_wr_eq_rd` for the slots in the prefix).  `conserveAt_of_prefix`: `ConserveAt` when every non-driver slot
lies in the prefix.

INSTANCES (by `decide`, `decide +kernel`, `rfl`).  `c15` and `c39`: class W, arity 2, `SS[·]` is `Good` for
`x 0 y₁ y₂` after two generic steps; `c15_prefix_conserves` re-derives the counter's conservation from the law.
`ofMulti c21`, both phases: class W, arity 1.  `cb`: class H, arity 0, `u_0 = S y₁` layered.  `SSS[·]`
(`cSSS`, the Wizard's instance) and `S [·] S` (`cSxS`, `DriverSig`'s hand-built block): class H, arity 0,
identity at position 0, slot 1 conserves by `identity_conserves` — BLOCK demonstrations (their block passes), NOT checked certificates (`PhaseOk 0` fails for both).  `CY`, `CYd`: hole at the head, class F.

NOT PROVED (the hard core, untouched).  In class W nothing is said about slots behind the frozen prefix
(positions `≥ m`): `c15`'s `Y` conserves because it stands IN the prefix, and a slot occurring only behind it is
GainTwin's sink problem again.  Templates not headed by the driver.  In class H, the shapes `u_i` that can arise
are not classified: a driver context with a layered self-loop `u_i = L[y_{i+1}]` at one position and an identity
`u_l = y_{l+1}` at another (Gap B of the feasibility note) is not ruled out, and would be a gaining block with a
conserved twin; `Dilemma.cblock_no_cycle_general` covers only `S (S [·]) S`.  No conservation law for every
checked `Visible` certificate follows from this module.

NOT CLAIMED.  Nothing about universality, census classes, or any certificate outside the named instances;
`arityAt` and `goodAt` are definitions evaluated on instances, not laws about which classes occur.
-/

namespace Arrival
open StallLaw (Tm cl trun tstep thdS ton thd targs xs thd_ton targs_ton stop_unique ton_x_inj)
open MultiCounter (KCert Phase subK subst_ton subst_fill trun_subst check)
open MultiCert (itrT)
open RoundCert (subst fill)
open OrbitImage (hasVar NonDeg)
open OrbitImage.VarLaw (occ occ_app occ_subst occ_subst_of occ_itrT occ_itrT_inv occ_trun occ_ton)
open OrbitImage.OrbitCouple (sr sw thdS_ton trun_ton ton_append trun_add Good good_trun good_app_inv good_var
  good_ton subst_eq_occ itrT_inj occ_subK_free occ_xk occ_ton_inv targs_free)
open BlockShape (gen ys itemSub readSub readSub_item blockStart_eq blockLen_eq thd_blockEnd thdS_blockEnd sr_drv
  sw_drv gen_subst getD_map thdS_thd)
open Dilemma (occ_of_sr occ_sw_of)
open CoupledDesign (trun_none_of_le)
local infixl:100 " ⋆ " => Tm.app

/-! ## List helpers (direct proofs, no library names) -/

theorem getD_append_left : ∀ (l1 l2 : List Tm) (i : Nat) (d : Tm), i < l1.length →
    (l1 ++ l2).getD i d = l1.getD i d
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _, _ => rfl
  | _ :: l1, l2, i + 1, d, h => getD_append_left l1 l2 i d (Nat.lt_of_succ_lt_succ h)

theorem getD_mem : ∀ (l : List Tm) (i : Nat) (d : Tm), i < l.length → l.getD i d ∈ l
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => List.mem_cons.2 (Or.inl rfl)
  | _ :: l, i + 1, d, h => List.mem_cons.2 (Or.inr (getD_mem l i d (Nat.lt_of_succ_lt_succ h)))

theorem xs_getD : ∀ (k n i : Nat) (d : Tm), i < k → (xs n k).getD i d = .x (n + i)
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _, _ => rfl
  | k + 1, n, i + 1, d, h => by
    show (xs (n + 1) k).getD i d = _
    rw [xs_getD k (n + 1) i d (Nat.lt_of_succ_lt_succ h), Nat.add_assoc, Nat.add_comm 1 i]

theorem mem_xs : ∀ (k n : Nat) (a : Tm), a ∈ xs n k → ∃ i, a = .x i ∧ n ≤ i ∧ i < n + k
  | 0, _, _, h => by cases h
  | k + 1, n, a, h => by
    rcases List.mem_cons.1 h with e | h'
    · exact ⟨n, e, Nat.le_refl n, Nat.lt_add_of_pos_right (Nat.succ_pos k)⟩
    · obtain ⟨i, e, h1, h2⟩ := mem_xs k (n + 1) a h'
      exact ⟨i, e, Nat.le_of_succ_le h1, by rw [Nat.add_succ]; rw [Nat.succ_add] at h2; exact h2⟩

/-- `l1.map f ++ l2 = u.map g` determines `f (l1[i]) = g (u[i])` on the positions of `l1`. -/
theorem map_append_eq_map : ∀ (l1 : List Tm) (l2 u : List Tm) (f g : Tm → Tm),
    l1.map f ++ l2 = u.map g → ∀ i, i < l1.length → f (l1.getD i .S) = g (u.getD i .S)
  | [], _, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: l1, l2, u, f, g, e, i, hi => by
    cases u with
    | nil => cases e
    | cons b u =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at e
      cases i with
      | zero => exact e.1
      | succ i => exact map_append_eq_map l1 l2 u f g e.2 i (Nat.lt_of_succ_lt_succ hi)

/-! ## Variables of spines and of the generic start -/

theorem occ_of_mem_targs (j : Nat) : ∀ (t a : Tm), a ∈ targs t → occ j a = true → occ j t = true
  | .app f b, a, h, ha => by
    rcases List.mem_append.1 h with h1 | h1
    · exact occ_app.2 (Or.inl (occ_of_mem_targs j f a h1 ha))
    · rcases List.mem_cons.1 h1 with e | h2
      · subst e; exact occ_app.2 (Or.inr ha)
      · cases h2
  | .S, _, h, _ | .K, _, h, _ | .I, _, h, _ | .x _, _, h, _ => by cases h

theorem occ_ton_of_mem (j : Nat) : ∀ (l : List Tm) (t a : Tm), a ∈ l → occ j a = true → occ j (ton t l) = true
  | [], _, _, h, _ => by cases h
  | b :: l, t, a, h, ha => by
    rcases List.mem_cons.1 h with e | h'
    · subst e; exact occ_ton j l _ (occ_app.2 (Or.inr ha))
    · exact occ_ton_of_mem j l (.app t b) a h' ha

/-- Every variable of `fill C (x d)` is `x d`. -/
theorem occ_fill_x {j d : Nat} (C : Tm) (h : occ j (fill C (.x d)) = true) : j = d := by
  obtain ⟨_, _, h2⟩ := occ_subst j _ C h
  simp only [occ, decide_eq_true_eq] at h2
  exact h2.symm

/-- The generic start `gen C r` holds only the variables `x 0, …, x r`. -/
theorem occ_gen_le {v : Nat} (C : Tm) (r : Nat) (h : occ v (gen C r) = true) : v ≤ r := by
  rcases occ_ton_inv v _ _ h with h1 | ⟨a, ha, h2⟩
  · rw [occ_fill_x C h1]; exact Nat.zero_le r
  · obtain ⟨i, e, _, hi⟩ := mem_xs r 1 a ha
    subst e
    simp only [occ, decide_eq_true_eq] at h2
    subst h2
    rw [Nat.add_comm] at hi
    exact Nat.lt_succ_iff.1 hi

/-! ## The block end as a spine -/

/-- The block end of a driver-headed phase: the driver variable applied to the written items and the push. -/
theorem blockEnd_eq (c : KCert) (p : Phase) {d : Nat} {items : List Tm} (htop : p.top = ton (.x d) items)
    (hd : d < c.k) (hw : p.wrAt d = 0) :
    c.blockEnd p = ton (.x d) (items.map (subst (sw c p)) ++ p.push) := by
  show ton (subst (sw c p) p.top) p.push = _
  rw [htop, subst_ton, ← ton_append]
  show ton (ton (sw c p d) _) _ = _
  rw [sw_drv c p hd hw]

/-- The block start of a driver-headed phase: the driver's context around the driver variable, on the read items. -/
theorem blockStart_eq' (c : KCert) (p : Phase) {d : Nat} {items : List Tm} (htop : p.top = ton (.x d) items)
    (hd : d < c.k) (hr : p.rdAt d = 1) :
    c.blockStart p = ton (fill (c.cx d) (.x d)) (items.map (subst (sr c p))) := by
  show subst (sr c p) p.top = _
  rw [htop, subst_ton]
  show ton (sr c p d) _ = _
  rw [sr_drv c p hd hr]

/-! ## 1. The arrival split -/

/-- The arity of the driver node at the arrival: the number of arguments the driver variable already carries in
the `a`-position of the last step. -/
def arity (a : Tm) : Nat := (targs a).length

/-- The arity of the driver node at the arrival, read off the run: `none` when the block has no step. -/
def arityAt (c : KCert) (p : Phase) : Option Nat :=
  match p.blockLen with
  | 0 => none
  | n + 1 => (trun n (c.blockStart p)).bind fun v => ((targs v).head?).map arity

/-- **The arrival split.**  A driver-headed block that passes its test either has no step (class F) or its last
step is `S (x d A₁ … A_m) b c R → x d A₁ … A_m c (b c) R`. -/
theorem arrival_split (c : KCert) (p : Phase) {d : Nat} {items : List Tm} (htop : p.top = ton (.x d) items)
    (hd : d < c.k) (hw : p.wrAt d = 0)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) :
    p.blockLen = 0 ∨
    ∃ n a b cc R, p.blockLen = n + 1 ∧ trun n (c.blockStart p) = some (ton .S (a :: b :: cc :: R)) ∧
      thd a = .x d ∧ tstep (ton .S (a :: b :: cc :: R)) = some (c.blockEnd p) ∧
      c.blockEnd p = ton (.x d) (targs a ++ cc :: (b ⋆ cc) :: R) := by
  cases hL : p.blockLen with
  | zero => exact Or.inl rfl
  | succ n =>
    right
    rw [hL] at hb
    obtain ⟨v, hv, hs, hst⟩ := TwinLaw.trun_last n hb
    obtain ⟨a, b, cc, R, ht⟩ := UnitLaw.three_items hs hst
    obtain ⟨h1, h2⟩ := TwinLaw.step_items hs ht hst
    have hv' : v = ton .S (a :: b :: cc :: R) := by
      have e := TwinLaw.eq_ton v
      rw [FirstArrival.thd_S hs, ht] at e
      exact e
    have hthd := thd_blockEnd c p htop hd hw
    rw [hthd] at h1
    refine ⟨n, a, b, cc, R, rfl, by rw [← hv']; exact hv, h1.symm, by rw [← hv']; exact hst, ?_⟩
    have e := TwinLaw.eq_ton (c.blockEnd p)
    rw [hthd, h2] at e
    exact e

/-- In the stepping case the recorded arity is the arity of the arriving driver node. -/
theorem arityAt_eq (c : KCert) (p : Phase) {n : Nat} {a b cc : Tm} {R : List Tm} (hL : p.blockLen = n + 1)
    (hv : trun n (c.blockStart p) = some (ton .S (a :: b :: cc :: R))) : arityAt c p = some (arity a) := by
  unfold arityAt
  rw [hL]
  show (trun n (c.blockStart p)).bind (fun v => ((targs v).head?).map arity) = _
  rw [hv, Option.bind_some, targs_ton]
  rfl

/-! ## 2. Class F is dead -/

/-- **Tracing along a shift by a nonempty prefix.**  If the written items followed by anything are a nonempty
list `F` of terms free of `x j` followed by the read items, then `x j` (a slot whose context keeps its hole)
occurs in no item. -/
theorem shift_trace (c : KCert) (p : Phase) {j : Nat} (hj : j < c.k) (hv : hasVar (c.cx j) = true) :
    ∀ (items F push : List Tm), F ≠ [] → (∀ f ∈ F, occ j f = false) →
      items.map (subst (sw c p)) ++ push = F ++ items.map (subst (sr c p)) → ∀ u ∈ items, occ j u = false
  | [], _, _, _, _, _, _, hu => by cases hu
  | u :: items, F, push, hF, hFj, e, v, hv' => by
    cases F with
    | nil => exact absurd rfl hF
    | cons f F =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at e
      have hu : occ j u = false := by
        cases h : occ j u with
        | false => rfl
        | true =>
          have := occ_sw_of c p hj hv u h
          rw [e.1, hFj f (List.mem_cons.2 (Or.inl rfl))] at this
          cases this
      have hsr : occ j (subst (sr c p) u) = false := by
        cases h : occ j (subst (sr c p) u) with
        | false => rfl
        | true => have := occ_of_sr c p hj u h; rw [hu] at this; cases this
      rcases List.mem_cons.1 hv' with rfl | hvL
      · exact hu
      · have e2 : items.map (subst (sw c p)) ++ push = (F ++ [subst (sr c p) u]) ++ items.map (subst (sr c p)) := by
          rw [List.append_assoc, List.singleton_append]; exact e.2
        refine shift_trace c p hj hv items (F ++ [subst (sr c p) u]) push ?_ ?_ e2 v hvL
        · intro h; cases F <;> cases h
        · intro g hg
          rcases List.mem_append.1 hg with hg | hg
          · exact hFj g (List.mem_cons.2 (Or.inr hg))
          · rcases List.mem_cons.1 hg with rfl | hg
            · exact hsr
            · cases hg

/-- A non-degenerate context around the driver variable has at least one spine argument. -/
theorem targs_fill_ne_nil {C : Tm} (hnd : NonDeg C) (d : Nat) : targs (fill C (.x d)) ≠ [] := by
  obtain ⟨_, f, a, rfl⟩ := hnd
  show targs (fill f (.x d)) ++ [fill a (.x d)] ≠ []
  intro h
  have := congrArg List.length h
  simp only [List.length_append, List.length_singleton, List.length_nil] at this
  exact Nat.succ_ne_zero _ this

/-- **Class F has no visible slot.**  A driver-headed block with no step, passing its test, with a non-degenerate
driver context, mentions no non-driver slot whose context keeps its hole. -/
theorem F_no_slot (c : KCert) (p : Phase) {d : Nat} {items : List Tm} (htop : p.top = ton (.x d) items)
    (hd : d < c.k) (hr : p.rdAt d = 1) (hw : p.wrAt d = 0) (hnd : NonDeg (c.cx d))
    (hL : p.blockLen = 0) (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p))
    (j : Nat) (hj : j < c.k) (hjd : j ≠ d) (hv : hasVar (c.cx j) = true) : occ j p.top = false := by
  rw [hL] at hb
  simp only [trun, Option.some.injEq] at hb
  rw [blockStart_eq' c p htop hd hr, blockEnd_eq c p htop hd hw] at hb
  have e := congrArg targs hb
  rw [targs_ton, targs_ton] at e
  simp only [targs, List.nil_append] at e
  have hF : ∀ f ∈ targs (fill (c.cx d) (.x d)), occ j f = false := by
    intro f hf
    cases h : occ j f with
    | false => rfl
    | true => exact absurd (occ_fill_x (c.cx d) (occ_of_mem_targs j _ f hf h)) hjd
  have hitems := shift_trace c p hj hv items _ p.push (targs_fill_ne_nil hnd d) hF e.symm
  rw [htop]
  cases h : occ j (ton (.x d) items) with
  | false => rfl
  | true =>
    exfalso
    rcases occ_ton_inv j _ _ h with h1 | ⟨a, ha, h2⟩
    · simp only [occ, decide_eq_true_eq] at h1; exact hjd h1.symm
    · rw [hitems a ha] at h2; cases h2

/-- **Class F is dead.**  In a checked `Visible` certificate, every driver-headed phase has at least one block
step: with no step the template would mention no slot but the driver, and the driver's twin
(`OrbitLaw.twin`) is such a slot. -/
theorem blockLen_pos_of_check (c : KCert) {t : Term} (hc : check c t = true) (hv : c.Visible) (i : Nat)
    {items : List Tm} (htop : (c.ph i).top = ton (.x (c.ph i).drv) items) : 0 < (c.ph i).blockLen := by
  obtain ⟨hd, hb, hr, hw, -⟩ := c.phaseOk_all hc i
  cases hL : (c.ph i).blockLen with
  | succ n => exact Nat.succ_pos n
  | zero =>
    exfalso
    have hnd : NonDeg (c.cx (c.ph i).drv) := (hv i _ hd).2
    have hlive : OrbitImage.OrbitLaw.Live c i (c.ph i).drv :=
      ⟨hd, by rw [htop]; exact occ_ton _ _ _ (by simp [occ]), hnd.1⟩
    obtain ⟨j', ⟨hj'k, hj'o, hj'v⟩, hne, -, -⟩ := OrbitImage.OrbitLaw.twin c hc i _ hlive
    have := F_no_slot c (c.ph i) htop hd hr hw hnd hL hb j' hj'k hne hj'v
    rw [hj'o] at this; cases this

/-- **Head-position holes are class F.**  If the driver's context puts its hole at the head (`thd (fill C (x d)) =
x d`, as `[·] c0`), every driver-headed block with that context that passes its test has no step. -/
theorem F_of_head_hole (c : KCert) (p : Phase) {d : Nat} {items : List Tm} (htop : p.top = ton (.x d) items)
    (hd : d < c.k) (hr : p.rdAt d = 1) (hw : p.wrAt d = 0) (hh : thd (fill (c.cx d) (.x d)) = .x d)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) : p.blockLen = 0 := by
  have h0 : trun 0 (c.blockStart p) = some (c.blockStart p) := rfl
  have hs0 : thdS (c.blockStart p) = false := by
    rw [blockStart_eq' c p htop hd hr, thdS_ton, thdS_thd, hh]; rfl
  exact (stop_unique hb (thdS_blockEnd c p htop hd hw) h0 hs0).1

/-- A driver whose context puts its hole at the head drives no driver-headed phase (`top = ton (x drv) items`) of a checked `Visible` certificate. -/
theorem head_hole_dead (c : KCert) {t : Term} (hc : check c t = true) (hv : c.Visible) (i : Nat)
    {items : List Tm} (htop : (c.ph i).top = ton (.x (c.ph i).drv) items)
    (hh : thd (fill (c.cx (c.ph i).drv) (.x (c.ph i).drv)) = .x (c.ph i).drv) : False := by
  obtain ⟨hd, hb, hr, hw, -⟩ := c.phaseOk_all hc i
  have h0 := F_of_head_hole c (c.ph i) htop hd hr hw hh hb
  have h1 := blockLen_pos_of_check c hc hv i htop
  rw [h0] at h1
  exact Nat.lt_irrefl 0 h1

/-! ## 3. Class H: the position map of a D-fixed block -/

theorem xs_length : ∀ (k n : Nat), (xs n k).length = k
  | 0, _ => rfl
  | k + 1, n => congrArg Nat.succ (xs_length k (n + 1))

theorem itrT_add (C t : Tm) (m : Nat) : ∀ e, itrT C t (m + e) = itrT C (itrT C t m) e
  | 0 => rfl
  | e + 1 => by
    show fill C (itrT C t (m + e)) = fill C (itrT C (itrT C t m) e)
    rw [itrT_add C t m e]

/-- **The end items of a D-fixed block.**  If the generic run of the driver context arrives at the driver variable
with end items `u`, the written items followed by the push are the readings of `u`. -/
theorem end_items_eq (c : KCert) (p : Phase) {d : Nat} {items : List Tm} (htop : p.top = ton (.x d) items)
    (hd : d < c.k) (hr : p.rdAt d = 1) (hw : p.wrAt d = 0) {n : Nat} {u : List Tm}
    (hg : trun n (gen (c.cx d) items.length) = some (ton (.x 0) u))
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) :
    items.map (subst (sw c p)) ++ p.push = u.map (subst (readSub c p d items)) := by
  obtain ⟨-, he⟩ := blockLen_eq c p htop hd hr hw hg hb
  rw [blockEnd_eq c p htop hd hw] at he
  have e := congrArg targs he
  rw [targs_ton, targs_ton] at e
  simp only [targs, List.nil_append] at e
  exact e

theorem items_le_u (c : KCert) (p : Phase) {d : Nat} {items : List Tm} (htop : p.top = ton (.x d) items)
    (hd : d < c.k) (hr : p.rdAt d = 1) (hw : p.wrAt d = 0) {n : Nat} {u : List Tm}
    (hg : trun n (gen (c.cx d) items.length) = some (ton (.x 0) u))
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) : items.length ≤ u.length := by
  have e := congrArg List.length (end_items_eq c p htop hd hr hw hg hb)
  rw [List.length_append, List.length_map, List.length_map] at e
  rw [← e]; exact Nat.le_add_right _ _

/-- **The position map.**  The written form of template item `i` is the reading of the generic end item `u_i`. -/
theorem position_eq (c : KCert) (p : Phase) {d : Nat} {items : List Tm} (htop : p.top = ton (.x d) items)
    (hd : d < c.k) (hr : p.rdAt d = 1) (hw : p.wrAt d = 0) {n : Nat} {u : List Tm}
    (hg : trun n (gen (c.cx d) items.length) = some (ton (.x 0) u))
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) (i : Nat) (hi : i < items.length) :
    subst (sw c p) (items.getD i .S) = subst (readSub c p d items) (u.getD i .S) :=
  map_append_eq_map items p.push u _ _ (end_items_eq c p htop hd hr hw hg hb) i hi

/-- **(a) Identity positions conserve.**  If the generic end puts the bare fresh variable `y_{i+1}` at position
`i`, every slot of non-degenerate context occurring in template item `i` is written back as read. -/
theorem identity_conserves (c : KCert) (p : Phase) {d : Nat} {items : List Tm} (htop : p.top = ton (.x d) items)
    (hd : d < c.k) (hr : p.rdAt d = 1) (hw : p.wrAt d = 0) {n : Nat} {u : List Tm}
    (hg : trun n (gen (c.cx d) items.length) = some (ton (.x 0) u))
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) {i : Nat} (hi : i < items.length)
    (hu : u.getD i .S = .x (i + 1)) (j : Nat) (hj : j < c.k) (hn : NonDeg (c.cx j))
    (ho : occ j (items.getD i .S) = true) : p.wrAt j = p.rdAt j := by
  have e := position_eq c p htop hd hr hw hg hb i hi
  rw [hu] at e
  have e2 : subst (readSub c p d items) (.x (i + 1)) = subst (sr c p) (items.getD i .S) :=
    readSub_item c p d items hi
  rw [e2] at e
  have key := subst_eq_occ _ e ho
  simp only [sw, sr, subK, if_pos hj] at key
  exact itrT_inj hn _ _ _ key

/-- **(b) Survivors.**  A non-driver slot `x j` occurs in the written form of template item `i` only if it occurs
in some template item `l` whose fresh variable `y_{l+1}` occurs in the generic end item `u_i`. -/
theorem survivor (c : KCert) (p : Phase) {d : Nat} {items : List Tm} (htop : p.top = ton (.x d) items)
    (hd : d < c.k) (hr : p.rdAt d = 1) (hw : p.wrAt d = 0) {n : Nat} {u : List Tm}
    (hg : trun n (gen (c.cx d) items.length) = some (ton (.x 0) u))
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) {i : Nat} (hi : i < items.length)
    (j : Nat) (hj : j < c.k) (hjd : j ≠ d) (ho : occ j (subst (sw c p) (items.getD i .S)) = true) :
    ∃ l, l < items.length ∧ occ (l + 1) (u.getD i .S) = true ∧ occ j (items.getD l .S) = true := by
  rw [position_eq c p htop hd hr hw hg hb i hi] at ho
  obtain ⟨l', hl', h2⟩ := occ_subst j _ _ ho
  cases l' with
  | zero =>
    exfalso
    have h3 : occ j (Tm.x d) = true := h2
    simp only [occ, decide_eq_true_eq] at h3
    exact hjd h3.symm
  | succ l =>
    have hiu : i < u.length := Nat.lt_of_lt_of_le hi (items_le_u c p htop hd hr hw hg hb)
    have hgen : occ (l + 1) (gen (c.cx d) items.length) = true :=
      occ_trun _ hg (occ_ton_of_mem _ u _ _ (getD_mem u i .S hiu) hl')
    have hl : l < items.length := occ_gen_le _ _ hgen
    rw [readSub_item c p d items hl] at h2
    exact ⟨l, hl, hl', occ_of_sr c p hj _ h2⟩

/-- **(c) A bare slot's position reads as layers.**  If template item `i` is the bare slot `x j`, the reading of
the generic end item `u_i` is `wr j − rd j` layers of `j`'s context over the reading of `y_{i+1}`. -/
theorem bare_position_layers (c : KCert) (p : Phase) {d : Nat} {items : List Tm}
    (htop : p.top = ton (.x d) items) (hd : d < c.k) (hr : p.rdAt d = 1) (hw : p.wrAt d = 0) {n : Nat}
    {u : List Tm} (hg : trun n (gen (c.cx d) items.length) = some (ton (.x 0) u))
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) {i : Nat} (hi : i < items.length)
    {j : Nat} (hitem : items.getD i .S = .x j) (hj : j < c.k) (hle : p.rdAt j ≤ p.wrAt j) :
    subst (readSub c p d items) (u.getD i .S) =
      itrT (c.cx j) (readSub c p d items (i + 1)) (p.wrAt j - p.rdAt j) := by
  rw [← position_eq c p htop hd hr hw hg hb i hi, readSub_item c p d items hi, hitem]
  show sw c p j = itrT (c.cx j) (sr c p j) _
  simp only [sw, sr, subK, if_pos hj]
  rw [← itrT_add, Nat.add_sub_of_le hle]

/-! ## 4. Class W: the frozen prefix -/

/-- `Good` is carried through a substitution that sends `x 0` to a term headed by `x d` and the other variables of
the term to terms free of `x d`. -/
theorem good_subst {d : Nat} {N : Tm} (σ : Nat → Tm) : ∀ {t : Tm}, Good 0 N t →
    (∀ l, occ l t = true → l ≠ 0 → occ d (σ l) = false) → Good d (subst σ N) (subst σ t)
  | t, .free h0, hσ => by
    apply Good.free
    cases h : occ d (subst σ t) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨l, hl, h2⟩ := occ_subst d σ t h
      cases l with
      | zero => rw [h0] at hl; cases hl
      | succ l => rw [hσ (l + 1) hl (Nat.succ_ne_zero l)] at h2; cases h2
  | _, .node, _ => Good.node
  | _, .app hf ha, hσ =>
    Good.app (good_subst σ hf fun l hl hne => hσ l (occ_app.2 (Or.inl hl)) hne)
      (good_subst σ ha fun l hl hne => hσ l (occ_app.2 (Or.inr hl)) hne)

/-- **The prefix law.**  A `Good` term headed by `x d` is the node `N` applied to further arguments. -/
theorem good_prefix_eq {d : Nat} {N : Tm} : ∀ {t : Tm}, Good d N t → thd t = .x d → ∃ l, t = ton N l
  | .x i, hg, ht => by
    have e : i = d := by injection ht
    subst e
    exact ⟨[], (good_var hg).symm⟩
  | .app f a, hg, ht => by
    rcases good_app_inv hg f a rfl with e | ⟨gf, _⟩
    · exact ⟨[], e⟩
    · obtain ⟨l, hl⟩ := good_prefix_eq gf (ht : thd f = .x d)
      exact ⟨l ++ [a], by rw [← ton_append, hl]; rfl⟩
  | .S, _, ht | .K, _, ht | .I, _, ht => by cases ht

/-- `good_head2` for any arity: the end's arguments extend the node's. -/
theorem good_head_prefix {d : Nat} {As As' : List Tm} (g : Good d (ton (.x d) As) (ton (.x d) As')) :
    ∃ l, As' = As ++ l := by
  obtain ⟨l, hl⟩ := good_prefix_eq g (thd_ton _ _)
  rw [ton_append] at hl
  exact ⟨l, (ton_x_inj hl).2⟩

/-- A run that reaches a stopped term at `L` steps has no `some` value beyond `L`. -/
theorem le_of_trun_some {s L : Nat} {S0 g E : Tm} (hs : trun s S0 = some g) (hE : trun L S0 = some E)
    (hEs : thdS E = false) : s ≤ L := by
  by_cases h : s ≤ L
  · exact h
  · exfalso
    have h1 : trun (L + 1) S0 = none := by
      rw [trun_add 1 L S0, hE, Option.bind_some]
      simp only [trun, hEs, Bool.false_eq_true, if_false]
    have := trun_none_of_le h1 s (Nat.succ_le_of_lt (Nat.lt_of_not_le h))
    rw [hs] at this; cases this

/-- **The frozen prefix of a run.**  If the run is `Good` with respect to `N` (not `S`-headed) at some step and
ends at a term headed by `x d`, the end is `N` applied to further arguments. -/
theorem good_end {d : Nat} {N : Tm} (hN : thdS N = false) {s L : Nat} {S0 g E : Tm}
    (hs : trun s S0 = some g) (hg : Good d N g) (hE : trun L S0 = some E) (hEd : thd E = .x d) :
    ∃ l, E = ton N l := by
  have hEs : thdS E = false := by rw [thdS_thd, hEd]; rfl
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (le_of_trun_some hs hE hEs)
  rw [trun_add e s S0, hs, Option.bind_some] at hE
  exact good_prefix_eq (good_trun hN hE hg) hEd

/-- **The frozen prefix of a block.**  If the generic run of the driver context is, after `s` steps, `Good` with
respect to `x 0 y₁ … y_m`, and the driver variable occurs in no template item, then the block end's first `m`
written items are the read forms of the first `m` template items. -/
theorem prefix_frozen (c : KCert) (p : Phase) {d : Nat} {items : List Tm} (htop : p.top = ton (.x d) items)
    (hd : d < c.k) (hr : p.rdAt d = 1) (hw : p.wrAt d = 0) (hdi : ∀ a ∈ items, occ d a = false)
    {m s : Nat} {g : Tm} (hm : m ≤ items.length)
    (hs : trun s (gen (c.cx d) items.length) = some g) (hg : Good 0 (ton (.x 0) (ys m)) g)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) :
    ∀ i, i < m → subst (sw c p) (items.getD i .S) = subst (sr c p) (items.getD i .S) := by
  have hs' : trun s (c.blockStart p) = some (subst (readSub c p d items) g) := by
    rw [blockStart_eq c p htop hd hr]; exact trun_subst _ hs
  have hfree : ∀ l, occ l g = true → l ≠ 0 → occ d (readSub c p d items l) = false := by
    intro l hl hne
    have hle := occ_gen_le _ _ (occ_trun l hs hl)
    cases l with
    | zero => exact absurd rfl hne
    | succ l =>
      have hl' : l < items.length := hle
      rw [readSub_item c p d items hl']
      exact occ_subK_free c.k _ _ _ d hd _ (hdi _ (getD_mem items l .S hl')) (Or.inl (occ_xk c.k d hd))
  have hG := good_subst (d := d) (readSub c p d items) hg hfree
  have e0 : subst (readSub c p d items) (.x 0) = .x d := rfl
  have hNs : thdS (subst (readSub c p d items) (ton (.x 0) (ys m))) = false := by
    rw [subst_ton, thdS_ton, e0]; rfl
  obtain ⟨l, hl⟩ := good_end hNs hs' hG hb (thd_blockEnd c p htop hd hw)
  rw [subst_ton, e0, ton_append, blockEnd_eq c p htop hd hw] at hl
  have e := (ton_x_inj hl).2
  intro i hi
  have hi' : i < items.length := Nat.lt_of_lt_of_le hi hm
  have e1 := congrArg (fun l => l.getD i .S) e
  rw [getD_append_left _ _ i .S (by rw [List.length_map]; exact hi'), getD_map _ items i hi' .S .S,
    getD_append_left _ _ i .S (by rw [List.length_map, ys, xs_length]; exact hi),
    getD_map _ (ys m) i (by rw [ys, xs_length]; exact hi) .S .S, ys, xs_getD m 1 i .S hi,
    Nat.add_comm 1 i] at e1
  exact e1.trans (readSub_item c p d items hi')

/-- **Slots in the frozen prefix conserve.**  Under the hypotheses of `prefix_frozen`, every slot of
non-degenerate context that occurs in one of the first `m` template items is written back as read, whatever
the later items hold. -/
theorem prefix_conserves (c : KCert) (p : Phase) {d : Nat} {items : List Tm} (htop : p.top = ton (.x d) items)
    (hd : d < c.k) (hr : p.rdAt d = 1) (hw : p.wrAt d = 0) (hdi : ∀ a ∈ items, occ d a = false)
    {m s : Nat} {g : Tm} (hm : m ≤ items.length)
    (hs : trun s (gen (c.cx d) items.length) = some g) (hg : Good 0 (ton (.x 0) (ys m)) g)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p))
    (j : Nat) (hj : j < c.k) (hn : NonDeg (c.cx j)) (ho : ∃ i, i < m ∧ occ j (items.getD i .S) = true) :
    p.wrAt j = p.rdAt j := by
  obtain ⟨i, hi, ho⟩ := ho
  have key := subst_eq_occ _ (prefix_frozen c p htop hd hr hw hdi hm hs hg hb i hi) ho
  simp only [sw, sr, subK, if_pos hj] at key
  exact itrT_inj hn _ _ _ key

/-! ### Deciding `Good` on the generic run -/

/-- The Boolean form of `Good`. -/
def goodB (d : Nat) (N : Tm) : Tm → Bool
  | .app f a => (!occ d (.app f a)) || decide (Tm.app f a = N) || (goodB d N f && goodB d N a)
  | t => (!occ d t) || decide (t = N)

theorem good_of_goodB {d : Nat} {N : Tm} : ∀ {t : Tm}, goodB d N t = true → Good d N t
  | .app f a, h => by
    simp only [goodB, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_true_eq] at h
    rcases h with (h | h) | ⟨h1, h2⟩
    · exact .free h
    · rw [h]; exact .node
    · exact .app (good_of_goodB h1) (good_of_goodB h2)
  | .S, h | .K, h | .I, h | .x _, h => by
    simp only [goodB, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact .free h
    · rw [h]; exact .node

/-- The generic run of `C` on `r` items is, after `s` steps, `Good` with respect to `x 0 y₁ … y_m`: a decidable
property of the driver context alone. -/
def goodAt (C : Tm) (r m s : Nat) : Bool :=
  match trun s (gen C r) with
  | some g => goodB 0 (ton (.x 0) (ys m)) g
  | none => false

/-- `prefix_conserves` with the `Good` step decided on the driver context. -/
theorem prefix_conserves_of_goodAt (c : KCert) (p : Phase) {d : Nat} {items : List Tm}
    (htop : p.top = ton (.x d) items) (hd : d < c.k) (hr : p.rdAt d = 1) (hw : p.wrAt d = 0)
    (hdi : ∀ a ∈ items, occ d a = false) {m s : Nat} (hm : m ≤ items.length)
    (hG : goodAt (c.cx d) items.length m s = true)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p))
    (j : Nat) (hj : j < c.k) (hn : NonDeg (c.cx j)) (ho : ∃ i, i < m ∧ occ j (items.getD i .S) = true) :
    p.wrAt j = p.rdAt j := by
  unfold goodAt at hG
  split at hG
  · exact prefix_conserves c p htop hd hr hw hdi hm ‹_› (good_of_goodB hG) hb j hj hn ho
  · cases hG

/-- **Class W conserves when every non-driver slot lies in the frozen prefix.** -/
theorem conserveAt_of_prefix (c : KCert) (i : Nat) (hP : c.PhaseOk i) {items : List Tm}
    (htop : (c.ph i).top = ton (.x (c.ph i).drv) items) (hdi : ∀ a ∈ items, occ (c.ph i).drv a = false)
    {m s : Nat} (hm : m ≤ items.length) (hG : goodAt (c.cx (c.ph i).drv) items.length m s = true)
    (hall : ∀ j, j < c.k → j ≠ (c.ph i).drv → NonDeg (c.cx j) ∧ ∃ l, l < m ∧ occ j (items.getD l .S) = true) :
    Conserve.ConserveAt c i := by
  intro j hj hjd
  obtain ⟨hd, hb, hr, hw, -⟩ := hP
  exact prefix_conserves_of_goodAt c (c.ph i) htop hd hr hw hdi hm hG hb j hj (hall j hj hjd).1 (hall j hj hjd).2

/-! ## 5. Instances (designed certificates; every fact by `decide` or `rfl`) -/

section Inst
open MultiCounter

/-- `c15` is class W with arity 2: its driver context `SS[·]` is `Good` for `x 0 y₁ y₂` after two generic steps. -/
theorem c15_arity : arityAt Ex15.c15 (Ex15.c15.ph 0) = some 2 := by decide +kernel
theorem c15_goodAt : goodAt Ex15.D 2 2 2 = true := by decide
/-- `c15`'s counter slot conserves by the prefix law (compare `Conserve.conserve15`, by computation). -/
theorem c15_prefix_conserves : (Ex15.c15.ph 0).wrAt 1 = (Ex15.c15.ph 0).rdAt 1 :=
  prefix_conserves_of_goodAt Ex15.c15 (Ex15.c15.ph 0) (items := [.x 1, cl Ex15.W]) rfl (by decide) rfl rfl
    (by decide) (m := 2) (s := 2) (by decide) c15_goodAt
    (Ex15.c15.phaseOk_all OrbitImage.OrbitCouple.c15_checked 0).2.1 1 (by decide) (by decide)
    ⟨0, by decide, rfl⟩

/-- `c39` is class W with arity 2 (same driver context as `c15`). -/
theorem c39_arity : arityAt Ex39.c39 (Ex39.c39.ph 0) = some 2 := by decide +kernel

/-- Both phases of `ofMulti c21` are class W with arity 1: `E[·] = S (S (S S S)) [·]` is `Good` for `x 0 y₁`
after one generic step. -/
theorem c21A_arity : arityAt (ofMulti Ex21.c21) ((ofMulti Ex21.c21).ph 0) = some 1 := by decide +kernel
theorem c21B_arity : arityAt (ofMulti Ex21.c21) ((ofMulti Ex21.c21).ph 1) = some 1 := by decide +kernel
theorem c21_goodAt : goodAt ((ofMulti Ex21.c21).cx 0) 2 1 1 = true := by decide

/-- `cb` (driver `S (S [·]) S`) is class H, arity 0, and its generic end item at position 0 is the LAYERED
`S y₁`, not the identity: `identity_conserves` does not apply, and the block gains (`wr 1 = 1`, `rd 1 = 0`). -/
theorem cb_arity : arityAt OrbitImage.CBlock.cb OrbitImage.CBlock.phA = some 0 := by decide
theorem cb_layered : [Tm.S ⋆ .x 1, .x 1 ⋆ (.S ⋆ .x 1), .x 2].getD 0 .S = .S ⋆ .x 1 := rfl
theorem cb_gains : OrbitImage.CBlock.phA.wrAt 1 = 1 ∧ OrbitImage.CBlock.phA.rdAt 1 = 0 := by decide

/-- The driver context `S S S [·]` (`gen` arrives at `x 0` after two steps with `u = [y₁, S x0 y₁]`). -/
def SSS : Tm := .S ⋆ .S ⋆ .S ⋆ .x 0
def phSSS : Phase :=
  { top := .x 0 ⋆ .x 1 ⋆ .x 2, drv := 0, blockLen := 2, rd := [1, 0], wr := [0, 0], zn := .S ⋆ .x 0 ⋆ .x 1,
    push := [.x 2], frameLen := 1, cr := [0, 0], src := [1, 1], ex := [0, 0], fz := .S, fpush := [] }
def cSSS : KCert :=
  { ctxs := [SSS, SSS], bases := [Term.S, Term.S], phases := [phSSS], trLen := 0, n0 := [0, 0], z0 := Term.S }

theorem shape_SSS : trun 2 (gen SSS 2) = some (ton (.x 0) [.x 1, .S ⋆ .x 0 ⋆ .x 1, .x 2]) := rfl
theorem block_SSS : trun phSSS.blockLen (cSSS.blockStart phSSS) = some (cSSS.blockEnd phSSS) := by decide +kernel
theorem sss_arity : arityAt cSSS phSSS = some 0 := by decide
/-- `SSS[·]` is class H with the identity at position 0: slot 1 conserves by `identity_conserves`. -/
theorem sss_identity_conserves : phSSS.wrAt 1 = phSSS.rdAt 1 :=
  identity_conserves cSSS phSSS (items := [.x 1, .x 2]) rfl (by decide) rfl rfl shape_SSS block_SSS
    (i := 0) (by decide) rfl 1 (by decide) (by decide) rfl

/-- The driver context `S [·] S` (`DriverSig`'s hand-built conserving block): one generic step to
`x 0 y₁ (S y₁) y₂`, class H, identity at position 0. -/
def SxS : Tm := .S ⋆ .x 0 ⋆ .S
def phSxS : Phase :=
  { top := .x 0 ⋆ .x 1 ⋆ .x 2, drv := 0, blockLen := 1, rd := [1, 0], wr := [0, 0], zn := .S ⋆ .x 1,
    push := [.x 2], frameLen := 1, cr := [0, 0], src := [0, 1], ex := [0, 0], fz := .S, fpush := [] }
def cSxS : KCert :=
  { ctxs := [SxS, Ex15.D], bases := [Term.S, Term.S], phases := [phSxS], trLen := 0, n0 := [0, 0], z0 := Term.S }

theorem shape_SxS : trun 1 (gen SxS 2) = some (ton (.x 0) [.x 1, .S ⋆ .x 1, .x 2]) := rfl
theorem block_SxS : trun phSxS.blockLen (cSxS.blockStart phSxS) = some (cSxS.blockEnd phSxS) := by decide +kernel
theorem sxs_arity : arityAt cSxS phSxS = some 0 := by decide
theorem sxs_identity_conserves : phSxS.wrAt 1 = phSxS.rdAt 1 :=
  identity_conserves cSxS phSxS (items := [.x 1, .x 2]) rfl (by decide) rfl rfl shape_SxS block_SxS
    (i := 0) (by decide) rfl 1 (by decide) (by decide) rfl

/-- `cSxS` conserves `Y` but is NOT signed (`DriverSig.SignedAll`): `zn = S Y` carries `x 1` without the driver
`x 0`.  So `Conserve` does not imply `SignedAll` at block level, on record (the `DriverSig` header's NOT CLAIMED). -/
theorem unsigned_cSxS : ¬ DriverSig.SignedAll cSxS 0 := by decide

/-- The gaining-slot contexts of `CoupledDesign` (`[·] c0`, `[·] (c0 [·])`) put the hole at the head: as DRIVER
contexts they are class F, and drive no driver-headed phase of a checked `Visible` certificate (`head_hole_dead`). -/
theorem cy_head : thd (fill CoupledDesign.CY (.x 0)) = .x 0 := rfl
theorem cyd_head : thd (fill CoupledDesign.CYd (.x 0)) = .x 0 := rfl

end Inst

end Arrival
