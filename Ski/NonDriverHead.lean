import Ski.UntouchedSuffix
import Ski.LinearCerts
open Term

/-!
# NonDriverHead: templates not headed by the driver (Goal J residue (b))

Notes: `notes/P3-ORBIT-ALGEBRA.md`, Goal J, the Wizard's feasibility report of 2026-12-17/18 ("Gap A": templates
not headed by the driver).  `MultiCounter.PhaseOk` does NOT require the driver at the head of the template; every
law of `Arrival`, `SecondArg`, `UntouchedSuffix` assumes `top = ton (x drv) items`.  This module treats the rest.

(b1)(i) DEAD CLASSES (proved, no hypothesis beyond `check` and `Visible`; the head slot's `rd ≤ wr` comes from `PhaseOk`).  A passing block of length `0` whose
template is not headed by the driver is a NO-OP (`NoOp`: `subst sr top = subst sw top`, empty push): for a
non-variable head (`noop_of_nonvar`, by `ton_subst_cancel`), for a head slot whose read form has a variable head
(`noop_of_var_head`, which also forces length `0`: a variable-headed block start runs no step; the written head
is the read head applied to further arguments, `sw_ext`, `itrT_var_head`, and a length count kills them), and for
a PUMPED head slot (`noop_of_pumped_head`: same spine length, so the head slot is written as read).  Summary
`len0_noop`.  A no-op conserves every slot it mentions (`noop_conserves`) and does not mention its driver
(`noop_no_driver`).  Hence `blockLen_pos`: in a checked `Visible` certificate EVERY phase has `0 < blockLen`
(driver heads by `Arrival.blockLen_pos_of_check`); `blockStart_S`: every block starts `S`-headed; `head_classes`:
the template head is `S`, the driver variable, or a slot `x l ≠ x drv` whose read form is `S`-headed.  Templates
headed by `K` or `I`, by `Z` or another variable, or by a slot read with a variable head, do not occur
((b1)(iii) is thus dead, not merely out of scope).

(b1)(ii) S-HEADED TEMPLATES.  `position_map`: for ANY abstraction `T`, `σ` of the block start (`subst σ T =
blockStart`) and a template with a non-variable head, if the open run of `T` lasts `blockLen` steps and ends at
`ton (subst π top) P`, then `subst σ (π j) = sw j` for every variable of the template and `P.map σ = push` (the
engine is `trun_subst`; alignment by `ton_subst_cancel`).  Corollaries: `identity_conserves_top` (`T = top`: a
slot with `π j = x j` has `wr = rd`, the ANALOGUE for non-variable heads of `Arrival.identity_conserves`; neither implies the other) and
`identity_conserves_unrolled` (`T = unrolled`: the driver context unrolled, `σ = srU`).  THE OBSTACLE: the
hypothesis that the open run of the abstraction lasts the whole block and ends at a template instance is a
decidable check on given data, not derived.  With `T = top` it fails as soon as a variable reaches the head:
`c00_top_stops` (LINEAR sample 0, `S (S S) g Y Z`: the driver is at the head after 3 of 6 steps); unrolling the
driver repairs that instance (`c00_unrolled_run`, `c00_identity`).  Not covered: an abstraction whose run reaches a
NON-driver variable at the head (a pumped head slot, or a slot exposed mid-block): the actual run then enters that
slot's read form, and nothing here says where it ends.

(b2) REST POSITIONS IN CLASS W (rest item `m ≥ 0`, i.e. template argument `m + 2`; the new content is `m ≥ 1`, argument 3 and beyond).  `front_trun_m`, `front_start_run_m`: `UntouchedSuffix.front_trun` with the
front free of `v` while at most `m` rest items are touched, given the first `m` rest items free of `v`.
`rest_touched_block_i`: a slot `j ≠ drv` (non-degenerate) in rest item `m` and in none of `y`, `a1`, rest items
`< m`: the read item `m` is touched before the block end by a signed fusion, OR it is FROZEN (`subst sw = subst
sr` on it; then `frozen_conserves`) — inside the proof of `rest_position_case` the frozen case forces `n = |G|` and `push = []`; that is not exported in the statement.
`LawAt d v m` (frozen, absent, or signed at argument `m + 1` of every arrival) generalises `SecondArg.Law2`
(`lawAt_zero_of_law2`); `lawAt_of_stop` decides it on a stopped run; `lawAt_block`, `headSy_i_wr_eq_rd`: with
`LawAt` at the block start, the slot conserves.  **`LawAt` is OPEN for `m ≥ 1`, and for `m = 0` when `y ≠ S`** (for `y = S`, `m = 0` follows from `LawTwo.law2_yS` / `OrbitCouple.frozen_args`); the
caveat of `SecondArg` applies (at block level `LawAt` is equivalent to the target for that item).

CENSUS (`decide +kernel`).  `census_driver_headed`: `c15`, `c39`, `ofMulti c21` (both phases), `OrbitCouple.c3`
are driver-headed.  `linear_S_headed`: EVERY template of the 36 `LinearCerts` certificates and of
`MultiCert.c21`, `c32`, `c36` is `S`-headed: every one of the 36 certified LinearCerts (a sample of the LINEAR census class) and the 3 PERIODIC MultiCert certificates lie in class (b1)(ii), not in
`Arrival`'s class.  It needs no conservation law: `conserveAt_ofMulti` (every `ofMulti` certificate conserves
trivially, `rd = wr = 0` on the counter).

INSTANCES.  `c00_*` above; `c3_touch` (`H` touched at step 4 by the signed wrapper `Y' S (g Y' S)`),
`c3_rest_case`, `c3_lawAt`, `c3_slot2` (`rest_touched_block_i`, `LawAt`, `lawAt_block` at `m = 1`).

NOT CLAIMED.  No conservation law for every checked `Visible` certificate; `LawAt`/`Law2` unproved; nothing on
pumped head slots beyond length `0`; nothing on universality or census classes beyond the named certificates.
-/

namespace NonDriverHead
open StallLaw (Tm cl trun tstep thdS ton thd targs thd_ton targs_ton stop_unique ton_x_inj)
open MultiCounter (KCert Phase subK subst_ton subst_fill subst_subst trun_subst check)
open MultiCert (itrT)
open RoundCert (subst fill)
open OrbitImage (hasVar NonDeg)
open OrbitImage.VarLaw (occ occ_app occ_subst occ_subst_of occ_itrT occ_itrT_inv)
open OrbitImage.OrbitCouple (sr sw subst_eq_occ itrT_inj ton_append)
open TwinLaw (eq_ton)
open BlockShape (thdS_thd)
local infixl:100 " ⋆ " => Tm.app

/-! ## 1. Spines under substitution -/

/-- A head that is not a variable. -/
def NonVarHead (t : Tm) : Prop := ∀ i, thd t ≠ .x i

/-- A substitution keeps a non-variable head and acts on the spine arguments one by one. -/
theorem subst_nonvar (σ : Nat → Tm) : ∀ (t : Tm), NonVarHead t →
    thd (subst σ t) = thd t ∧ targs (subst σ t) = (targs t).map (subst σ)
  | .S, _ => ⟨rfl, rfl⟩
  | .K, _ => ⟨rfl, rfl⟩
  | .I, _ => ⟨rfl, rfl⟩
  | .x i, h => absurd rfl (h i)
  | .app f a, h => by
    obtain ⟨h1, h2⟩ := subst_nonvar σ f h
    refine ⟨h1, ?_⟩
    show targs (subst σ f) ++ [subst σ a] = (targs f ++ [a]).map (subst σ)
    rw [h2, List.map_append]; rfl

/-- Two substitution instances of a term with a non-variable head, followed by lists, agree only if the
instances agree and the lists agree. -/
theorem ton_subst_cancel {σ τ : Nat → Tm} {t : Tm} (ht : NonVarHead t) {P Q : List Tm}
    (e : ton (subst σ t) P = ton (subst τ t) Q) : subst σ t = subst τ t ∧ P = Q := by
  obtain ⟨hs1, hs2⟩ := subst_nonvar σ t ht
  obtain ⟨ht1, ht2⟩ := subst_nonvar τ t ht
  have e2 := congrArg targs e
  rw [targs_ton, targs_ton, hs2, ht2] at e2
  obtain ⟨e3, e4⟩ := List.append_inj e2 (by rw [List.length_map, List.length_map])
  refine ⟨?_, e4⟩
  rw [eq_ton (subst σ t), eq_ton (subst τ t), hs1, ht1, hs2, ht2, e3]

/-- `thd` is never an application. -/
theorem thd_not_app : ∀ (t f a : Tm), thd t ≠ .app f a
  | .S, _, _ => by intro h; cases h
  | .K, _, _ => by intro h; cases h
  | .I, _, _ => by intro h; cases h
  | .x _, _, _ => by intro h; cases h
  | .app g _, f, a => thd_not_app g f a

/-- A non-variable head of a term without variables at the head is an atom `S`, `K` or `I`. -/
theorem nonvar_head_cases (t : Tm) : (∃ i, thd t = .x i) ∨ NonVarHead t := by
  cases h : thd t with
  | x i => exact Or.inl ⟨i, rfl⟩
  | S => exact Or.inr (fun i e => by rw [h] at e; cases e)
  | K => exact Or.inr (fun i e => by rw [h] at e; cases e)
  | I => exact Or.inr (fun i e => by rw [h] at e; cases e)
  | app f a => exact absurd h (thd_not_app t f a)

/-! ## 2. Iterated contexts at a variable head -/

/-- A context headed by a variable puts its hole at the head: `fill C u = u` applied to further arguments. -/
theorem fill_var_head {C : Tm} {m : Nat} (hC : thd C = .x m) (u : Tm) :
    fill C u = ton u ((targs C).map (subst (fun _ => u))) := by
  show subst (fun _ => u) C = _
  conv => lhs; rw [eq_ton C, hC]
  rw [subst_ton]; rfl

/-- An iterated context whose head stays the head variable of the seed is the seed applied to further
arguments. -/
theorem itrT_var_head (C u : Tm) {i : Nat} (hu : thd u = .x i) :
    ∀ e, thd (itrT C u e) = .x i → ∃ F, itrT C u e = ton u F
  | 0, _ => ⟨[], rfl⟩
  | e + 1, h => by
    rcases nonvar_head_cases C with ⟨m, hm⟩ | hC
    · have e1 : itrT C u (e + 1) = ton (itrT C u e) ((targs C).map (subst (fun _ => itrT C u e))) :=
        fill_var_head hm _
      have h' : thd (itrT C u e) = .x i := by rw [e1, thd_ton] at h; exact h
      obtain ⟨F, hF⟩ := itrT_var_head C u hu e h'
      exact ⟨F ++ _, by rw [e1, hF, ton_append]⟩
    · exfalso
      have h1 := (subst_nonvar (fun _ => itrT C u e) C hC).1
      have h2 : thd (itrT C u (e + 1)) = thd C := h1
      exact hC i (h2 ▸ h)

/-- Under a variable-headed context the head of every iterate is the head of the seed. -/
theorem thd_itrT_var {C : Tm} {m : Nat} (hC : thd C = .x m) (u : Tm) : ∀ e, thd (itrT C u e) = thd u
  | 0 => rfl
  | e + 1 => by
    show thd (fill C (itrT C u e)) = _
    rw [fill_var_head hC, thd_ton, thd_itrT_var hC u e]

/-- Past the seed, an iterate of a context with a non-variable head has the context's head and as many spine
arguments as the context. -/
theorem itrT_nonvar {C : Tm} (hC : NonVarHead C) (u : Tm) (e : Nat) :
    thd (itrT C u (e + 1)) = thd C ∧ (targs (itrT C u (e + 1))).length = (targs C).length := by
  obtain ⟨h1, h2⟩ := subst_nonvar (fun _ => itrT C u e) C hC
  exact ⟨h1, by
    show (targs (subst (fun _ => itrT C u e) C)).length = _
    rw [h2, List.length_map]⟩

/-! ## 3. (b1)(i): blocks of length zero are no-ops; every block starts `S`-headed -/

theorem blockStart_sr (c : KCert) (p : Phase) : c.blockStart p = subst (sr c p) p.top := rfl
theorem blockEnd_sw (c : KCert) (p : Phase) : c.blockEnd p = ton (subst (sw c p) p.top) p.push := rfl

/-- The block reads and writes the same template and pushes nothing. -/
def NoOp (c : KCert) (p : Phase) : Prop := subst (sr c p) p.top = subst (sw c p) p.top ∧ p.push = []

theorem len0_eq (c : KCert) (p : Phase) (hL : p.blockLen = 0)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) :
    subst (sr c p) p.top = ton (subst (sw c p) p.top) p.push := by
  rw [hL] at hb
  simp only [trun, Option.some.injEq] at hb
  exact hb

/-- A block start with a variable head runs no step. -/
theorem len0_of_var_head (c : KCert) (p : Phase) {m : Nat} (hm : thd (c.blockStart p) = .x m)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) : p.blockLen = 0 := by
  cases hL : p.blockLen with
  | zero => rfl
  | succ n =>
    rw [hL] at hb
    have hs : thdS (c.blockStart p) = false := by rw [thdS_thd, hm]; rfl
    simp [trun, hs] at hb

/-- **Non-variable head, no step: a no-op.** -/
theorem noop_of_nonvar (c : KCert) (p : Phase) (ht : NonVarHead p.top) (hL : p.blockLen = 0)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) : NoOp c p := by
  have e : ton (subst (sr c p) p.top) [] = ton (subst (sw c p) p.top) p.push := len0_eq c p hL hb
  obtain ⟨h1, h2⟩ := ton_subst_cancel ht e
  exact ⟨h1, h2.symm⟩

/-- A slot other than the driver whose read form has a variable head is written as the read form applied to
further arguments, when the written form has the same head. -/
theorem sw_ext (c : KCert) (p : Phase) {l m : Nat} (hrw : l < c.k → p.rdAt l ≤ p.wrAt l)
    (hr : thd (sr c p l) = .x m) (hw : thd (sw c p l) = .x m) : ∃ F, sw c p l = ton (sr c p l) F := by
  by_cases hlk : l < c.k
  · have e1 : sr c p l = itrT (c.cx l) (.x l) (p.rdAt l) := by simp only [sr, subK, if_pos hlk]
    have e2 : sw c p l = itrT (c.cx l) (sr c p l) (p.wrAt l - p.rdAt l) := by
      rw [e1, ← Arrival.itrT_add, Nat.add_sub_cancel' (hrw hlk)]
      simp only [sw, subK, if_pos hlk]
    rw [e2] at hw ⊢
    exact itrT_var_head _ _ hr _ hw
  · by_cases hlk' : l = c.k
    · have e1 : sr c p l = .x c.k := by simp only [sr, subK, if_neg hlk, if_pos hlk']
      have e2 : sw c p l = p.zn := by simp only [sw, subK, if_neg hlk, if_pos hlk']
      rw [e1] at hr ⊢
      rw [e2] at hw ⊢
      have hz : thd p.zn = .x c.k := hw.trans hr.symm
      exact ⟨targs p.zn, (eq_ton p.zn).trans (by rw [hz])⟩
    · have e1 : sr c p l = .x l := by simp only [sr, subK, if_neg hlk, if_neg hlk']
      have e2 : sw c p l = .x l := by simp only [sw, subK, if_neg hlk, if_neg hlk']
      exact ⟨[], by rw [e1, e2]; rfl⟩

theorem blockStart_var (c : KCert) (p : Phase) {l : Nat} {items : List Tm} (htop : p.top = ton (.x l) items) :
    c.blockStart p = ton (sr c p l) (items.map (subst (sr c p))) := by
  rw [blockStart_sr, htop, subst_ton]; rfl

theorem len0_var_eq (c : KCert) (p : Phase) {l : Nat} {items : List Tm} (htop : p.top = ton (.x l) items)
    (hL : p.blockLen = 0) (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) :
    ton (sr c p l) (items.map (subst (sr c p))) = ton (sw c p l) (items.map (subst (sw c p)) ++ p.push) := by
  have e := len0_eq c p hL hb
  rw [htop, subst_ton, subst_ton, ton_append] at e
  exact e

/-- The no-op from the spine equation of a variable-headed template once the head slot is written as read. -/
theorem noop_of_head_eq (c : KCert) (p : Phase) {l : Nat} {items : List Tm} (htop : p.top = ton (.x l) items)
    (hA : items.map (subst (sr c p)) = items.map (subst (sw c p)) ++ p.push) (hl : sr c p l = sw c p l) :
    NoOp c p := by
  have hlen := congrArg List.length hA
  simp only [List.length_append, List.length_map] at hlen
  have hP0 : p.push = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hP0, List.append_nil] at hA
  refine ⟨?_, hP0⟩
  rw [htop, subst_ton, subst_ton]
  show ton (sr c p l) _ = ton (sw c p l) _
  rw [hl, hA]

/-- **A variable-headed block start: no step, a no-op.**  Template `x l items…`, `l` not the driver (`rd l ≤
wr l` when `l` is a slot), and the read form of `x l` has a variable head. -/
theorem noop_of_var_head (c : KCert) (p : Phase) {l : Nat} {items : List Tm} (htop : p.top = ton (.x l) items)
    (hrw : l < c.k → p.rdAt l ≤ p.wrAt l) {m : Nat} (hm : thd (sr c p l) = .x m)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) : p.blockLen = 0 ∧ NoOp c p := by
  have hL : p.blockLen = 0 :=
    len0_of_var_head c p (m := m) (by rw [blockStart_var c p htop, thd_ton]; exact hm) hb
  have e := len0_var_eq c p htop hL hb
  have hw : thd (sw c p l) = .x m := by
    have := congrArg thd e; rw [thd_ton, thd_ton, hm] at this; exact this.symm
  obtain ⟨F, hF⟩ := sw_ext c p hrw hm hw
  rw [hF, ton_append] at e
  have e2 := congrArg targs e
  rw [targs_ton, targs_ton] at e2
  have e3 := List.append_cancel_left e2
  have hlen := congrArg List.length e3
  simp only [List.length_append, List.length_map] at hlen
  have hF0 : F = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hF0, List.nil_append] at e3
  refine ⟨hL, noop_of_head_eq c p htop e3 ?_⟩
  rw [hF, hF0]; rfl

/-- **A pumped head slot with no step: a no-op.**  Template `x l items…`, `l` a slot other than the driver with
`rd l ≤ wr l`, read form with a non-variable head, block length `0`. -/
theorem noop_of_pumped_head (c : KCert) (p : Phase) {l : Nat} {items : List Tm} (htop : p.top = ton (.x l) items)
    (hl : l < c.k) (hrw : p.rdAt l ≤ p.wrAt l) (hh : NonVarHead (sr c p l)) (hL : p.blockLen = 0)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) : NoOp c p := by
  have e := len0_var_eq c p htop hL hb
  have esr : sr c p l = itrT (c.cx l) (.x l) (p.rdAt l) := by simp only [sr, subK, if_pos hl]
  have esw : sw c p l = itrT (c.cx l) (.x l) (p.wrAt l) := by simp only [sw, subK, if_pos hl]
  rcases nonvar_head_cases (c.cx l) with ⟨q, hq⟩ | hC
  · exfalso
    have := thd_itrT_var hq (.x l) (p.rdAt l)
    rw [← esr] at this
    exact hh l this
  · cases hr : p.rdAt l with
    | zero => rw [esr, hr] at hh; exact absurd rfl (hh l)
    | succ r =>
      obtain ⟨w, hw⟩ : ∃ w, p.wrAt l = w + 1 := ⟨p.wrAt l - 1, by omega⟩
      obtain ⟨hr1, hr2⟩ := itrT_nonvar hC (.x l) r
      obtain ⟨hw1, hw2⟩ := itrT_nonvar hC (.x l) w
      rw [← hr, ← esr] at hr1 hr2
      rw [← hw, ← esw] at hw1 hw2
      have e2 := congrArg targs e
      rw [targs_ton, targs_ton] at e2
      obtain ⟨e3, e4⟩ := List.append_inj e2 (by rw [hr2, hw2])
      have hsame : sr c p l = sw c p l := by
        rw [eq_ton (sr c p l), eq_ton (sw c p l), hr1, hw1, e3]
      exact noop_of_head_eq c p htop e4 hsame

/-- **Length zero is a no-op off the driver head.**  A passing block of length `0` whose template is not headed
by the driver variable (and whose head slot, if any, has `rd ≤ wr`) reads and writes the same template and pushes
nothing.  (The conjunct `l ≠ p.drv` of `hP` is redundant: the clause `rd ≤ wr` already excludes the driver.) -/
theorem len0_noop (c : KCert) (p : Phase)
    (hP : ∀ l, thd p.top = .x l → l ≠ p.drv ∧ (l < c.k → p.rdAt l ≤ p.wrAt l)) (hL : p.blockLen = 0)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) : NoOp c p := by
  rcases nonvar_head_cases p.top with ⟨l, hl⟩ | hnv
  · have htop : p.top = ton (.x l) (targs p.top) := by rw [← hl]; exact eq_ton _
    have hrw := (hP l hl).2
    rcases nonvar_head_cases (sr c p l) with ⟨m, hm⟩ | hh
    · exact (noop_of_var_head c p htop hrw hm hb).2
    · by_cases hlk : l < c.k
      · exact noop_of_pumped_head c p htop hlk (hrw hlk) hh hL hb
      · exfalso
        by_cases hlk' : l = c.k
        · exact hh c.k (by simp only [sr, subK, if_neg hlk, if_pos hlk']; rfl)
        · exact hh l (by simp only [sr, subK, if_neg hlk, if_neg hlk']; rfl)
  · exact noop_of_nonvar c p hnv hL hb

/-- In a no-op every variable of the template is read as written. -/
theorem noop_occ {c : KCert} {p : Phase} (h : NoOp c p) {j : Nat} (hj : occ j p.top = true) :
    sr c p j = sw c p j :=
  subst_eq_occ _ h.1 hj

/-- **A no-op conserves** every slot of non-degenerate context that its template mentions. -/
theorem noop_conserves {c : KCert} {p : Phase} (h : NoOp c p) {j : Nat} (hj : j < c.k) (hn : NonDeg (c.cx j))
    (ho : occ j p.top = true) : p.wrAt j = p.rdAt j := by
  have key := noop_occ h ho
  simp only [sw, sr, subK, if_pos hj] at key
  exact itrT_inj hn _ _ _ key.symm

/-- **A no-op does not mention its driver** (`rd = 1`, `wr = 0`, non-degenerate context). -/
theorem noop_no_driver {c : KCert} {p : Phase} (h : NoOp c p) (hd : p.drv < c.k) (hr : p.rdAt p.drv = 1)
    (hw : p.wrAt p.drv = 0) (hn : NonDeg (c.cx p.drv)) : occ p.drv p.top = false := by
  cases ho : occ p.drv p.top with
  | false => rfl
  | true =>
    have key := noop_occ h ho
    simp only [sw, sr, subK, if_pos hd, hr, hw] at key
    exact absurd (itrT_inj hn _ _ _ key) (by decide)

/-- **(b1)(i) DEAD.**  In a checked `Visible` certificate every phase runs at least one block step, whatever the
head of its template: a driver head is `Arrival.blockLen_pos_of_check`; any other head with no step is a no-op,
which does not mention the driver, against `Visible`. -/
theorem blockLen_pos (c : KCert) {t : Term} (hc : check c t = true) (hv : c.Visible) (i : Nat) :
    0 < (c.ph i).blockLen := by
  obtain ⟨hd, hb, hr, hw, hrw, -⟩ := c.phaseOk_all hc i
  cases hL : (c.ph i).blockLen with
  | succ n => exact Nat.succ_pos n
  | zero =>
    exfalso
    by_cases hdh : thd (c.ph i).top = .x (c.ph i).drv
    · have htop : (c.ph i).top = ton (.x (c.ph i).drv) (targs (c.ph i).top) := by rw [← hdh]; exact eq_ton _
      have := Arrival.blockLen_pos_of_check c hc hv i htop
      rw [hL] at this; exact Nat.lt_irrefl 0 this
    · have hP : ∀ l, thd (c.ph i).top = .x l → l ≠ (c.ph i).drv ∧
          (l < c.k → (c.ph i).rdAt l ≤ (c.ph i).wrAt l) := by
        intro l hl
        have hne : l ≠ (c.ph i).drv := fun e => hdh (by rw [hl, e])
        exact ⟨hne, fun hlk => hrw l hlk hne⟩
      have hno := len0_noop c (c.ph i) hP hL hb
      have h1 := noop_no_driver hno hd hr hw (hv i _ hd).2
      rw [(hv i _ hd).1] at h1
      cases h1

/-- Every block of a checked `Visible` certificate starts `S`-headed. -/
theorem blockStart_S (c : KCert) {t : Term} (hc : check c t = true) (hv : c.Visible) (i : Nat) :
    thdS (c.blockStart (c.ph i)) = true := by
  have hpos := blockLen_pos c hc hv i
  have hb := (c.phaseOk_all hc i).2.1
  obtain ⟨n, hn⟩ : ∃ n, (c.ph i).blockLen = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  rw [hn] at hb
  cases hs : thdS (c.blockStart (c.ph i)) with
  | true => rfl
  | false => simp [trun, hs] at hb

/-- **The head classes of a checked `Visible` certificate.**  The template's head is `S`, or the driver variable
(`Arrival`), or a slot `x l ≠ x drv` whose READ FORM is `S`-headed (a pumped head slot).  `K`, `I`, other
variables, and slots read with a variable head do not occur. -/
theorem head_classes (c : KCert) {t : Term} (hc : check c t = true) (hv : c.Visible) (i : Nat) :
    thd (c.ph i).top = .S ∨ thd (c.ph i).top = .x (c.ph i).drv ∨
      ∃ l, thd (c.ph i).top = .x l ∧ l ≠ (c.ph i).drv ∧ l < c.k ∧ thdS (sr c (c.ph i) l) = true := by
  have hs := blockStart_S c hc hv i
  rcases nonvar_head_cases (c.ph i).top with ⟨l, hl⟩ | hnv
  · have htop : (c.ph i).top = ton (.x l) (targs (c.ph i).top) := by rw [← hl]; exact eq_ton _
    rw [blockStart_var c _ htop, OrbitImage.OrbitCouple.thdS_ton] at hs
    by_cases hld : l = (c.ph i).drv
    · exact Or.inr (Or.inl (by rw [hl, hld]))
    · refine Or.inr (Or.inr ⟨l, hl, hld, ?_, hs⟩)
      by_cases hlk : l < c.k
      · exact hlk
      · exfalso
        by_cases hlk' : l = c.k
        · simp only [sr, subK, if_neg hlk, if_pos hlk'] at hs; cases hs
        · simp only [sr, subK, if_neg hlk, if_neg hlk'] at hs; cases hs
  · left
    have h1 := (subst_nonvar (sr c (c.ph i)) _ hnv).1
    rw [blockStart_sr, thdS_thd, h1] at hs
    cases h : thd (c.ph i).top with
    | S => rfl
    | K => rw [h] at hs; cases hs
    | I => rw [h] at hs; cases hs
    | x j => exact absurd h (hnv j)
    | app f a => exact absurd h (thd_not_app _ f a)

/-! ## 4. (b1)(ii): the position map of a template with a non-variable head -/

/-- **The position map, for any abstraction of the block start.**  `T` is any term with `subst σ T` the block
start (the template itself with `σ = sr`; the template with the driver context unrolled, `unrolled`; …).  If the
open run of `T` (its variables opaque) lasts `blockLen` steps and ends at an instance `subst π top` of the
template applied to a list `P`, then for every variable `x j` of the template the reading of `π j` is the written
form of `x j`, and the reading of `P` is the push. -/
theorem position_map (c : KCert) (p : Phase) (hh : NonVarHead p.top) {T : Tm} {σ : Nat → Tm}
    (hσ : subst σ T = c.blockStart p) {π : Nat → Tm} {P : List Tm}
    (hg : trun p.blockLen T = some (ton (subst π p.top) P))
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) :
    (∀ j, occ j p.top = true → subst σ (π j) = sw c p j) ∧ P.map (subst σ) = p.push := by
  have h1 := trun_subst σ hg
  rw [hσ, hb, subst_ton, subst_subst] at h1
  have e : ton (subst (fun i => subst σ (π i)) p.top) (P.map (subst σ)) =
      ton (subst (sw c p) p.top) p.push := (Option.some.inj h1).symm
  obtain ⟨e1, e2⟩ := ton_subst_cancel hh e
  exact ⟨fun j hj => subst_eq_occ _ e1 hj, e2⟩

/-- A slot whose read form equals its written form is conserved. -/
theorem conserve_of_sr_sw (c : KCert) (p : Phase) {j : Nat} (hj : j < c.k) (hn : NonDeg (c.cx j))
    (h : sr c p j = sw c p j) : p.wrAt j = p.rdAt j := by
  simp only [sw, sr, subK, if_pos hj] at h
  exact itrT_inj hn _ _ _ h.symm

/-- **Identity positions conserve, for a template with a non-variable head** (
an analogue of `Arrival.identity_conserves`, not a generalisation; here `T` is the template itself, every variable opaque). -/
theorem identity_conserves_top (c : KCert) (p : Phase) (hh : NonVarHead p.top) {π : Nat → Tm} {P : List Tm}
    (hg : trun p.blockLen p.top = some (ton (subst π p.top) P))
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p))
    {j : Nat} (hj : j < c.k) (hn : NonDeg (c.cx j)) (ho : occ j p.top = true) (hπ : π j = .x j) :
    p.wrAt j = p.rdAt j := by
  have key := (position_map c p hh (T := p.top) (σ := sr c p) rfl hg hb).1 j ho
  rw [hπ] at key
  exact conserve_of_sr_sw c p hj hn key

/-- The driver context unrolled in the template: `x drv := cx drv [x drv]`, every other variable kept. -/
def unroll (c : KCert) (p : Phase) (j : Nat) : Tm := if j = p.drv then fill (c.cx p.drv) (.x p.drv) else .x j
/-- The reading of the unrolled template: the driver variable kept, every other variable read by `sr`. -/
def srU (c : KCert) (p : Phase) (j : Nat) : Tm := if j = p.drv then .x p.drv else sr c p j
/-- The template with the driver context unrolled. -/
def unrolled (c : KCert) (p : Phase) : Tm := subst (unroll c p) p.top

theorem subst_unrolled (c : KCert) (p : Phase) (hd : p.drv < c.k) (hr : p.rdAt p.drv = 1) :
    subst (srU c p) (unrolled c p) = c.blockStart p := by
  rw [blockStart_sr, unrolled, subst_subst]
  congr 1
  funext j
  by_cases h : j = p.drv
  · rw [h]
    simp only [unroll, if_true]
    rw [subst_fill]
    show fill (c.cx p.drv) (srU c p p.drv) = sr c p p.drv
    simp only [srU, sr, subK, if_pos hd, hr]
    rfl
  · simp only [unroll, if_neg h]
    show srU c p j = sr c p j
    simp only [srU, if_neg h]

/-- **Identity positions conserve, the driver unrolled.**  If the open run of the unrolled template lasts
`blockLen` steps and ends at `subst π top` applied to a list, every slot `j ≠ drv` of non-degenerate context with
`π j = x j` is written back as read. -/
theorem identity_conserves_unrolled (c : KCert) (p : Phase) (hh : NonVarHead p.top) (hd : p.drv < c.k)
    (hr : p.rdAt p.drv = 1) {π : Nat → Tm} {P : List Tm}
    (hg : trun p.blockLen (unrolled c p) = some (ton (subst π p.top) P))
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p))
    {j : Nat} (hj : j < c.k) (hjd : j ≠ p.drv) (hn : NonDeg (c.cx j)) (ho : occ j p.top = true)
    (hπ : π j = .x j) : p.wrAt j = p.rdAt j := by
  have key := (position_map c p hh (subst_unrolled c p hd hr) hg hb).1 j ho
  rw [hπ] at key
  have key' : srU c p j = sw c p j := key
  simp only [srU, if_neg hjd] at key'
  exact conserve_of_sr_sw c p hj hn key'

/-! ## 5. (b2): rest positions `≥ 3` in class W -/

open UntouchedSuffix (Free free_nil free_cons free_append free_cons_head free_cons_tail free_targs occ_app_false
  Split TouchAt trun_one split_step getD_of_drop split_start free_start start_step touchAt_shift sr_free)
open OrbitImage.OrbitCouple (trun_add)
open SecondArg (startT)

/-- **The untouched-suffix law with a free prefix.**  As `UntouchedSuffix.front_trun`, but the front stays free
of `v` while at most `m` rest items have been touched, provided the first `m` rest items are free of `v`. -/
theorem front_trun_m {d v m : Nat} {A2 : Tm} {R : List Tm} {t0 : Tm} {G0 : List Tm} {b0 : Tm}
    (h0 : Split d A2 R 0 G0 b0 t0) (hf0 : Free v (G0 ++ [b0]))
    (hR : ∀ l, l < m → occ v ((A2 :: R).getD l .S) = false) :
    ∀ {L : Nat} {t : Tm}, trun L t0 = some t →
      ∃ n G b, Split d A2 R n G b t ∧ (n ≤ m → Free v (G ++ [b])) ∧
        (∀ q, q < n → ∃ s a b', s < L ∧
          TouchAt d t0 s a b' ((A2 :: R).getD q .S) ((A2 :: R).drop (q + 1)))
  | 0, t, h => by
    simp only [trun, Option.some.injEq] at h
    subst h
    exact ⟨0, G0, b0, h0, fun _ => hf0, fun q hq => absurd hq (Nat.not_lt_zero q)⟩
  | L + 1, t, h => by
    rw [trun_add 1 L t0] at h
    cases hL : trun L t0 with
    | none => rw [hL] at h; cases h
    | some u =>
      rw [hL, Option.bind_some, trun_one] at h
      obtain ⟨n, G, b, hS, hv, hist⟩ := front_trun_m h0 hf0 hR hL
      cases hs : thdS u with
      | false => rw [hs, if_neg Bool.false_ne_true] at h; cases h
      | true =>
        rw [hs, if_pos rfl] at h
        rcases split_step hs h hS with ⟨G', b', hS', hfree⟩ | ⟨a, c, R', hG, hd, eu, et, hS'⟩
        · refine ⟨n, G', b', hS', fun e => hfree v (hv e), fun q hq => ?_⟩
          obtain ⟨s, a, b'', hs', hT⟩ := hist q hq
          exact ⟨s, a, b'', Nat.lt_succ_of_lt hs', hT⟩
        · refine ⟨n + 1, _, _, hS', fun e => ?_, fun q hq => ?_⟩
          · have hfr : Free v (a :: [b]) := by have := hv (Nat.le_of_succ_le e); rw [hG] at this; exact this
            have ha : occ v a = false := free_cons_head hfr
            have hb : occ v b = false := free_cons_head (free_cons_tail hfr)
            have hc : occ v c = false := by rw [← getD_of_drop _ _ hd]; exact hR n e
            exact free_append (free_append (free_targs ha) (free_cons hc (free_nil v)))
              (free_cons (occ_app_false hb hc) (free_nil v))
          · rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | hq
            · obtain ⟨s, a', b'', hs', hT⟩ := hist q hq
              exact ⟨s, a', b'', Nat.lt_succ_of_lt hs', hT⟩
            · subst hq
              rw [getD_of_drop _ _ hd, UntouchedSuffix.drop_succ_eq _ _ hd]
              refine ⟨L, a, b, Nat.lt_succ_self L, ?_, hS.2.2, ?_⟩
              · rw [hL, eu]
              · rw [trun_add 1 L t0, hL, Option.bind_some, trun_one, hs, if_pos rfl, h, et]

/-- The law with a free prefix for the run from `S y (x d) A1 A2 R…` (times from the start). -/
theorem front_start_run_m {d v m : Nat} {y A1 A2 : Tm} {R : List Tm} (hy : occ v y = false)
    (h1 : occ v A1 = false) (hdv : d ≠ v) (hR : ∀ l, l < m → occ v ((A2 :: R).getD l .S) = false)
    {L : Nat} {t : Tm} (h : trun (L + 1) (startT d y A1 A2 R) = some t) :
    ∃ n G b, Split d A2 R n G b t ∧ (n ≤ m → Free v (G ++ [b])) ∧
      (∀ q, q < n → ∃ s a b', s < L + 1 ∧
        TouchAt d (startT d y A1 A2 R) s a b' ((A2 :: R).getD q .S) ((A2 :: R).drop (q + 1))) := by
  rw [Nat.add_comm, trun_add L 1, start_step, Option.bind_some] at h
  obtain ⟨n, G, b, hS, hv, hist⟩ := front_trun_m (split_start d y A1 A2 R) (free_start hy h1 hdv) hR h
  refine ⟨n, G, b, hS, hv, fun q hq => ?_⟩
  obtain ⟨s, a, b', hs, hT⟩ := hist q hq
  exact ⟨s + 1, a, b', Nat.succ_lt_succ hs, touchAt_shift (start_step d y A1 A2 R) hT⟩

theorem getElem?_getD : ∀ (l : List Tm) (m : Nat), m < l.length → l[m]? = some (l.getD m .S)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, m + 1, h => by
    simp only [List.getElem?_cons_succ, List.getD_cons_succ]
    exact getElem?_getD l m (Nat.lt_of_succ_lt_succ h)

/-- The block start and end of a class-W phase (template `x drv a1 a2 rest…`, driver context `u ↦ S y u`). -/
theorem classW_forms (c : KCert) (p : Phase) {y a1 a2 : Tm} {rest : List Tm}
    (htop : p.top = ton (.x p.drv ⋆ a1 ⋆ a2) rest)
    (hd : p.drv < c.k) (hcx : ∀ u, fill (c.cx p.drv) u = .S ⋆ y ⋆ u)
    (hr1 : p.rdAt p.drv = 1) (hw0 : p.wrAt p.drv = 0) :
    c.blockStart p = startT p.drv y (subst (sr c p) a1) (subst (sr c p) a2) (rest.map (subst (sr c p))) ∧
    c.blockEnd p = ton (.x p.drv ⋆ subst (sw c p) a1 ⋆ subst (sw c p) a2)
      (rest.map (subst (sw c p)) ++ p.push) := by
  have d1 : sr c p p.drv = .S ⋆ y ⋆ .x p.drv := by
    simp only [sr, subK, if_pos hd, hr1]; exact hcx _
  have d2 : sw c p p.drv = .x p.drv := by
    simp only [sw, subK, if_pos hd, hw0]; rfl
  constructor
  · show subst (sr c p) p.top = _
    rw [htop, MultiCounter.subst_ton]
    show ton (sr c p p.drv ⋆ subst (sr c p) a1 ⋆ subst (sr c p) a2) _ = _
    rw [d1]; rfl
  · show ton (subst (sw c p) p.top) p.push = _
    rw [htop, MultiCounter.subst_ton, ton_append]
    show ton (sw c p p.drv ⋆ subst (sw c p) a1 ⋆ subst (sw c p) a2) _ = _
    rw [d2]

/-- The untouched case of `rest_touched_block_i`: at most `m` rest items touched, the front free of `x j`.  The
written item `m` stands at argument `m + 1` of the end; there it is a front item (free of `x j`, impossible), or
the read item `m − |push|` (free of `x j` if `|push| > 0`, impossible), or the read item `m` itself (frozen). -/
theorem rest_position_case (c : KCert) (p : Phase) {a1 a2 b : Tm} {rest G : List Tm} {m n j : Nat}
    (hm : m < (a2 :: rest).length) (hj : j < c.k)
    (hpre : ∀ l, l < m → occ j ((a2 :: rest).getD l .S) = false)
    (hXj : occ j (subst (sw c p) ((a2 :: rest).getD m .S)) = true)
    (hfr : Free j (G ++ [b])) (hnm : n ≤ m)
    (ht : targs (ton (.x p.drv ⋆ subst (sw c p) a1 ⋆ subst (sw c p) a2) (rest.map (subst (sw c p)) ++ p.push)) =
      G ++ b :: (subst (sr c p) a2 :: rest.map (subst (sr c p))).drop n) :
    subst (sw c p) ((a2 :: rest).getD m .S) = subst (sr c p) ((a2 :: rest).getD m .S) := by
  have hE : subst (sw c p) a1 :: ((a2 :: rest).map (subst (sw c p)) ++ p.push) =
      G ++ b :: ((a2 :: rest).map (subst (sr c p))).drop n := by
    show _ = G ++ b :: (subst (sr c p) a2 :: rest.map (subst (sr c p))).drop n
    rw [← ht, targs_ton]; rfl
  have hlen := congrArg List.length hE
  have hlc : (a2 :: rest).length = rest.length + 1 := rfl
  simp only [List.length_cons, List.length_append, List.length_map, List.length_drop] at hlen
  have hX : (subst (sw c p) a1 :: ((a2 :: rest).map (subst (sw c p)) ++ p.push))[m + 1]? =
      some (subst (sw c p) ((a2 :: rest).getD m .S)) := by
    rw [List.getElem?_cons_succ, List.getElem?_append_left (by rw [List.length_map]; exact hm),
      List.getElem?_map, getElem?_getD _ _ hm]
    rfl
  rw [hE] at hX
  rcases Nat.lt_or_ge (m + 1) G.length with h | h
  · exfalso
    rw [List.getElem?_append_left h] at hX
    have := hfr _ (List.mem_append_left _ (List.mem_of_getElem? hX))
    rw [hXj] at this; cases this
  · rw [List.getElem?_append_right h] at hX
    rcases Nat.eq_or_lt_of_le h with h' | h'
    · exfalso
      rw [← h', Nat.sub_self] at hX
      have eb : b = subst (sw c p) ((a2 :: rest).getD m .S) := Option.some.inj hX
      have := hfr b (List.mem_append_right _ (List.mem_singleton_self b))
      rw [eb, hXj] at this; cases this
    · have e3 : m + 1 - G.length = (m - G.length) + 1 := by omega
      have hq : n + (m - G.length) = m - p.push.length := by omega
      have hql : m - p.push.length < (a2 :: rest).length := by omega
      rw [e3, List.getElem?_cons_succ, List.getElem?_drop, hq, List.getElem?_map,
        getElem?_getD _ _ hql] at hX
      have eX : subst (sr c p) ((a2 :: rest).getD (m - p.push.length) .S) =
          subst (sw c p) ((a2 :: rest).getD m .S) := Option.some.inj hX
      by_cases hp : p.push.length = 0
      · rw [hp, Nat.sub_zero] at eX; exact eX.symm
      · exfalso
        have hfree := sr_free c p hj (hpre (m - p.push.length) (by omega))
        rw [eX, hXj] at hfree; cases hfree

/-- **(b2) A visible slot at rest position `m` (template argument `m + 2`, `m ≥ 0`) is touched before the block
end, or its item is frozen.**  Class W as in `UntouchedSuffix.rest_touched_block` (template `x drv a1 a2 rest…`,
driver context `u ↦ S y u`, a passing block test), a slot `j ≠ drv` of non-degenerate context occurring in the
`m`-th rest item (`(a2 :: rest)[m]`) and in none of `y`, `a1` and the rest items before it.  Then the read item
is touched strictly before the block end by a fusion whose wrapper carries `x drv`, or the item is written back
unchanged (`subst sw = subst sr` on it; then `wr j = rd j`, `frozen_conserves`).  For `m = 0` the frozen case
cannot arise (`UntouchedSuffix.rest_touched_block`); for `m ≥ 1` the proof shows it arises only with an empty push (a remark on the proof, not part of the statement). -/
theorem rest_touched_block_i (c : KCert) (p : Phase) {y a1 a2 : Tm} {rest : List Tm}
    (htop : p.top = ton (.x p.drv ⋆ a1 ⋆ a2) rest)
    (hd : p.drv < c.k) (hcx : ∀ u, fill (c.cx p.drv) u = .S ⋆ y ⋆ u)
    (hr1 : p.rdAt p.drv = 1) (hw0 : p.wrAt p.drv = 0)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p))
    {m : Nat} (hm : m < (a2 :: rest).length)
    {j : Nat} (hj : j < c.k) (hjd : j ≠ p.drv) (hn : NonDeg (c.cx j))
    (hoi : occ j ((a2 :: rest).getD m .S) = true) (hy : occ j y = false) (h1 : occ j a1 = false)
    (hpre : ∀ l, l < m → occ j ((a2 :: rest).getD l .S) = false) :
    (∃ s a b, s < p.blockLen ∧ TouchAt p.drv (c.blockStart p) s a b
        (((a2 :: rest).map (subst (sr c p))).getD m .S) (((a2 :: rest).map (subst (sr c p))).drop (m + 1))) ∨
      subst (sw c p) ((a2 :: rest).getD m .S) = subst (sr c p) ((a2 :: rest).getD m .S) := by
  obtain ⟨e1, e2⟩ := classW_forms c p htop hd hcx hr1 hw0
  rw [e1, e2] at hb
  have hR : ∀ l, l < m → occ j (((a2 :: rest).map (subst (sr c p))).getD l .S) = false := by
    intro l hl
    rw [BlockShape.getD_map _ _ _ (Nat.lt_trans hl hm) .S .S]
    exact sr_free c p hj (hpre l hl)
  have hXj : occ j (subst (sw c p) ((a2 :: rest).getD m .S)) = true := by
    apply occ_subst_of j _ _ j hoi
    simp only [sw, subK, if_pos hj]
    exact occ_itrT j _ _ hn.1 (by show decide (j = j) = true; exact decide_eq_true rfl) _
  cases hL : p.blockLen with
  | zero =>
    exfalso
    rw [hL] at hb
    simp only [trun, Option.some.injEq] at hb
    have := congrArg thd hb
    unfold startT at this
    rw [thd_ton, thd_ton] at this
    cases this
  | succ L =>
    rw [hL] at hb
    obtain ⟨n, G, b, ⟨ht, -, -⟩, hv, hist⟩ :=
      front_start_run_m (v := j) (m := m) hy (sr_free c p hj h1) (Ne.symm hjd) hR hb
    by_cases hnm : m < n
    · left
      obtain ⟨s, a, b', hs, hT⟩ := hist m hnm
      exact ⟨s, a, b', hs, by rw [e1]; exact hT⟩
    · have hfr := hv (Nat.le_of_not_lt hnm)
      exact Or.inr (rest_position_case c p hm hj hpre hXj hfr (Nat.le_of_not_lt hnm) ht)

/-- A frozen item conserves every slot of non-degenerate context it mentions. -/
theorem frozen_conserves (c : KCert) (p : Phase) {u : Tm} (h : subst (sw c p) u = subst (sr c p) u)
    {j : Nat} (hj : j < c.k) (hn : NonDeg (c.cx j)) (ho : occ j u = true) : p.wrAt j = p.rdAt j := by
  have key := subst_eq_occ u h ho
  simp only [sw, sr, subK, if_pos hj] at key
  exact itrT_inj hn _ _ _ key

/-- **The law at rest position `m`** (template argument `m + 2`): every arrival at `x d` has its argument `m + 1`
equal to the read item `m` (frozen), free of `v` (absent), or carrying `x d` (signed).  `LawAt d v 0` follows from
`SecondArg.Law2` (`lawAt_zero_of_law2`).  **`LawAt` is OPEN for `m ≥ 1`, and for `m = 0` when `y ≠ S`** (for `y = S`, `m = 0` follows from `LawTwo.law2_yS` / `OrbitCouple.frozen_args`): here it is a
hypothesis, decidable on a stopped run (`lawAt_of_stop`). -/
def LawAt (d v m : Nat) (y A1 A2 : Tm) (R : List Tm) : Prop :=
  ∀ (L : Nat) (t B : Tm), trun L (startT d y A1 A2 R) = some t → thd t = .x d → (targs t)[m + 1]? = some B →
    B = (A2 :: R).getD m .S ∨ occ v B = false ∨ occ d B = true

theorem lawAt_zero_of_law2 {d v : Nat} {y A1 A2 : Tm} {R : List Tm} (h : SecondArg.Law2 d v y A1 A2 R) :
    LawAt d v 0 y A1 A2 R := by
  intro L t B ht hh hB
  have e : t = ton (.x d) (targs t) := by rw [← hh]; exact eq_ton t
  cases hA : targs t with
  | nil => rw [hA] at hB; cases hB
  | cons A1' rest' =>
    cases rest' with
    | nil => rw [hA] at hB; cases hB
    | cons B' R' =>
      rw [hA] at hB e
      have eB : B' = B := Option.some.inj hB
      subst eB
      rw [e] at ht
      exact h L A1' B' R' ht

/-- The condition of `LawAt` at one term. -/
def okAt (d v m : Nat) (A t : Tm) : Bool :=
  thd t != .x d ||
    match (targs t)[m + 1]? with
    | some B => B == A || !occ v B || occ d B
    | none => true

/-- `LawAt` for a run that stops within `N + 1` steps is the finite check `okAt` at every time `≤ N`. -/
theorem lawAt_of_stop {d v m : Nat} {y A1 A2 : Tm} {R : List Tm} {N : Nat}
    (hN : trun (N + 1) (startT d y A1 A2 R) = none)
    (hok : (List.range (N + 1)).all
      (fun L => ((trun L (startT d y A1 A2 R)).map (okAt d v m ((A2 :: R).getD m .S))).getD true) = true) :
    LawAt d v m y A1 A2 R := by
  intro L t B h hh hB
  by_cases hL : L ≤ N
  · have hm : L ∈ List.range (N + 1) := List.mem_range.2 (Nat.lt_succ_of_le hL)
    have h1 := List.all_eq_true.1 hok L hm
    rw [h, Option.map_some, Option.getD_some] at h1
    simp only [okAt, hh, hB, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
      Bool.not_eq_eq_eq_not, Bool.not_true] at h1
    rcases h1 with (h1 | h1) | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  · rw [CoupledDesign.trun_none_of_le hN L (by omega)] at h
    cases h

/-- **(b2) The `KCert` consequence of `LawAt`** (the analogue of `SecondArg.law2_block` at rest position `m`).
Class W, a slot `j` of non-degenerate context in the rest item `m`, that item free of the driver and of `Z`, and
`LawAt` at the block start: `wr j = rd j`.  Conditional on `LawAt`, which is open. -/
theorem lawAt_block (c : KCert) (p : Phase) {y a1 a2 : Tm} {rest : List Tm}
    (htop : p.top = ton (.x p.drv ⋆ a1 ⋆ a2) rest)
    (hd : p.drv < c.k) (hcx : ∀ u, fill (c.cx p.drv) u = .S ⋆ y ⋆ u)
    (hr1 : p.rdAt p.drv = 1) (hw0 : p.wrAt p.drv = 0)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p))
    {m : Nat} (hm : m < (a2 :: rest).length)
    {j : Nat} (hj : j < c.k) (hn : NonDeg (c.cx j)) (ho : occ j ((a2 :: rest).getD m .S) = true)
    (hdm : occ p.drv ((a2 :: rest).getD m .S) = false) (hzm : occ c.k ((a2 :: rest).getD m .S) = false)
    (hlaw : LawAt p.drv j m y (subst (sr c p) a1) (subst (sr c p) a2) (rest.map (subst (sr c p)))) :
    p.wrAt j = p.rdAt j := by
  obtain ⟨e1, e2⟩ := classW_forms c p htop hd hcx hr1 hw0
  rw [e1, e2] at hb
  have hthd : thd (ton (.x p.drv ⋆ subst (sw c p) a1 ⋆ subst (sw c p) a2)
      (rest.map (subst (sw c p)) ++ p.push)) = .x p.drv := by rw [thd_ton]; rfl
  have hX : (targs (ton (.x p.drv ⋆ subst (sw c p) a1 ⋆ subst (sw c p) a2)
      (rest.map (subst (sw c p)) ++ p.push)))[m + 1]? = some (subst (sw c p) ((a2 :: rest).getD m .S)) := by
    rw [targs_ton]
    show (subst (sw c p) a1 :: ((a2 :: rest).map (subst (sw c p)) ++ p.push))[m + 1]? = _
    rw [List.getElem?_cons_succ, List.getElem?_append_left (by rw [List.length_map]; exact hm),
      List.getElem?_map, getElem?_getD _ _ hm]
    rfl
  rcases hlaw _ _ _ hb hthd hX with h | h | h
  · have h' : subst (sw c p) ((a2 :: rest).getD m .S) = subst (sr c p) ((a2 :: rest).getD m .S) := by
      rw [h]; exact BlockShape.getD_map _ _ _ hm .S .S
    exact frozen_conserves c p h' hj hn ho
  · exfalso
    have hx : occ j (subst (sw c p) ((a2 :: rest).getD m .S)) = true := by
      apply occ_subst_of j _ _ j ho
      simp only [sw, subK, if_pos hj]
      exact occ_itrT j _ _ hn.1 (by simp [occ]) _
    rw [hx] at h; cases h
  · exfalso
    obtain ⟨l, hl1, hl2⟩ := occ_subst p.drv _ _ h
    simp only [sw, subK] at hl2
    by_cases hlk : l < c.k
    · rw [if_pos hlk] at hl2
      have h3 := occ_itrT_inv p.drv _ _ _ hl2
      simp only [occ, decide_eq_true_eq] at h3
      subst h3; rw [hdm] at hl1; cases hl1
    · rw [if_neg hlk] at hl2
      by_cases hlk' : l = c.k
      · subst hlk'; rw [hzm] at hl1; cases hl1
      · rw [if_neg hlk'] at hl2
        simp only [occ, decide_eq_true_eq] at hl2
        omega

/-- **Phase form** (the analogue of `SecondArg.headSy2_wr_eq_rd` at rest position `m`). -/
theorem headSy_i_wr_eq_rd (c : KCert) (i : Nat) (hP : c.PhaseOk i) {y a1 a2 : Tm} {rest : List Tm}
    (htop : (c.ph i).top = ton (.x (c.ph i).drv ⋆ a1 ⋆ a2) rest)
    (hcx : ∀ u, fill (c.cx (c.ph i).drv) u = .S ⋆ y ⋆ u)
    {m : Nat} (hm : m < (a2 :: rest).length)
    {j : Nat} (hj : j < c.k) (hn : NonDeg (c.cx j)) (ho : occ j ((a2 :: rest).getD m .S) = true)
    (hdm : occ (c.ph i).drv ((a2 :: rest).getD m .S) = false) (hzm : occ c.k ((a2 :: rest).getD m .S) = false)
    (hlaw : LawAt (c.ph i).drv j m y (subst (sr c (c.ph i)) a1) (subst (sr c (c.ph i)) a2)
      (rest.map (subst (sr c (c.ph i))))) :
    (c.ph i).wrAt j = (c.ph i).rdAt j := by
  obtain ⟨hd, hb, hr1, hw0, _⟩ := hP
  exact lawAt_block c (c.ph i) htop hd hcx hr1 hw0 hb hm hj hn ho hdm hzm hlaw

/-! ## 6. Census: which named certificates are driver-headed -/

open MultiCounter (ofMulti toPh Ex15.c15 Ex39.c39 Ex21.c21)

/-- Every phase's template is headed by its driver variable. -/
def drvHeaded (c : KCert) : Bool := (List.range c.len).all (fun i => thd (c.ph i).top == .x (c.ph i).drv)
/-- Every phase's template of a one-counter certificate is `S`-headed (`ofMulti` keeps the template). -/
def mHeadS (c : MultiCert.MCert) : Bool := c.phases.all (fun p => thdS p.top)

/-- The multi-slot census certificates are driver-headed: `c15`, `c39`, both phases of `ofMulti c21`
(`MultiCounter.Ex21`), and `OrbitCouple.c3`. -/
theorem census_driver_headed : drvHeaded Ex15.c15 = true ∧ drvHeaded Ex39.c39 = true ∧
    drvHeaded (ofMulti Ex21.c21) = true ∧ drvHeaded OrbitImage.OrbitCouple.c3 = true := by decide +kernel

/-- **Every certificate of `LinearCerts` and the three of `MultiCert` has `S`-headed templates in every phase**:
every one of the 36 certified LinearCerts (a sample of the LINEAR class) and the 3 PERIODIC MultiCert certificates lie in class (b1)(ii), not in `Arrival`'s driver-headed class. -/
theorem linear_S_headed : [LinearCerts.c00, LinearCerts.c01, LinearCerts.c02, LinearCerts.c03,
    LinearCerts.c04, LinearCerts.c05, LinearCerts.c06, LinearCerts.c09, LinearCerts.c10, LinearCerts.c12,
    LinearCerts.c13, LinearCerts.c14, LinearCerts.c16, LinearCerts.c17, LinearCerts.c18, LinearCerts.c20,
    LinearCerts.c24, LinearCerts.c25, LinearCerts.c26, LinearCerts.c27, LinearCerts.c28, LinearCerts.c29,
    LinearCerts.c30, LinearCerts.c31, LinearCerts.c32, LinearCerts.c33, LinearCerts.c34, LinearCerts.c35,
    LinearCerts.c40, LinearCerts.c41, LinearCerts.c43, LinearCerts.c45, LinearCerts.c46, LinearCerts.c47,
    LinearCerts.c49, LinearCerts.c51, MultiCert.c21, MultiCert.c32, MultiCert.c36].all mHeadS = true := by
  decide +kernel

/-- An `ofMulti` phase or the default phase. -/
theorem ofMulti_ph_cases (c : MultiCert.MCert) (i : Nat) :
    (ofMulti c).ph i = default ∨ ∃ q, (ofMulti c).ph i = toPh q := by
  show (c.phases.map toPh).getD _ default = default ∨ ∃ q, (c.phases.map toPh).getD _ default = toPh q
  generalize i % (ofMulti c).len = n
  induction c.phases generalizing n with
  | nil => exact Or.inl rfl
  | cons q l ih =>
    cases n with
    | zero => exact Or.inr ⟨q, rfl⟩
    | succ n => exact ih n

/-- **Every `ofMulti` certificate conserves trivially** (its only non-driver slot, the counter, is read and
written with `0` layers), whatever the head of its templates: these S-headed sample certificates need no
conservation law. -/
theorem conserveAt_ofMulti (c : MultiCert.MCert) (i : Nat) : Conserve.ConserveAt (ofMulti c) i := by
  intro j hj hjd
  have hk : (ofMulti c).k = 2 := rfl
  rw [hk] at hj
  rcases ofMulti_ph_cases c i with h | ⟨q, h⟩
  · rw [h]; rfl
  · rw [h] at hjd ⊢
    have hj1 : j = 1 := by
      have : j ≠ 0 := hjd
      omega
    subst hj1; rfl

/-! ## 7. Instances (kernel) -/

/-- `ofMulti` of LINEAR sample 0: template `S (S S) g Y Z`, block of 6 steps. -/
def c00K : KCert := ofMulti LinearCerts.c00
def ph00 : Phase := c00K.ph 0

/-- The open run of the template ALONE reaches the driver at the head after 3 of the 6 block steps and stops:
`position_map` with `T = top` does not apply (the obstacle of (b1)(ii)). -/
theorem c00_top_stops : trun 3 ph00.top =
    some (.x 0 ⋆ .x 1 ⋆ .x 2 ⋆ (.x 1 ⋆ (.x 0 ⋆ .x 1) ⋆ .x 2)) ∧ trun 4 ph00.top = none := by decide +kernel

/-- The end-instance map of the unrolled run: `Z := g (S (S S) g) Y`, `g`, `Y` kept. -/
def π00 (j : Nat) : Tm := if j = 2 then .x 0 ⋆ (.S ⋆ (.S ⋆ .S) ⋆ .x 0) ⋆ .x 1 else .x j
def P00 : List Tm := [.x 2, .x 1 ⋆ (.S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ (.S ⋆ .S)) ⋆ .x 0 ⋆ .x 1) ⋆ .x 2]

/-- With the driver context unrolled, the open run lasts the whole block and ends at an instance of the template
applied to two items. -/
theorem c00_unrolled_run : trun ph00.blockLen (unrolled c00K ph00) = some (ton (subst π00 ph00.top) P00) := by
  decide +kernel

theorem c00_block : trun ph00.blockLen (c00K.blockStart ph00) = some (c00K.blockEnd ph00) := by decide +kernel

theorem c00_top_S : NonVarHead ph00.top := by
  intro i h
  have e : thd ph00.top = .S := by decide +kernel
  rw [e] at h; cases h

/-- `identity_conserves_unrolled` on `c00`: the counter `Y` stands at an identity position (`π00 1 = x 1`), so it
is written back as read. -/
theorem c00_identity : ph00.wrAt 1 = ph00.rdAt 1 :=
  identity_conserves_unrolled c00K ph00 c00_top_S (by decide) (by decide) c00_unrolled_run c00_block
    (j := 1) (by decide) (by decide) ⟨rfl, _, _, rfl⟩ (by decide +kernel) rfl

/-- `OrbitCouple.c3`: template `g Y S H`; its slot `H = x 2` stands at rest position `m = 1` (template argument 3). -/
abbrev c3 : KCert := OrbitImage.OrbitCouple.c3
abbrev ph3 : Phase := c3.ph 0

theorem c3_top : ph3.top = ton (.x ph3.drv ⋆ .x 1 ⋆ .S) [.x 2] := rfl
theorem c3_cx : ∀ u, fill (c3.cx ph3.drv) u = .S ⋆ .S ⋆ u := fun _ => rfl
theorem c3_block : trun ph3.blockLen (c3.blockStart ph3) = some (c3.blockEnd ph3) := by decide +kernel

/-- The touch of `H` in `c3`'s block: at step 4 the term is `S (g Y' S) (Y' S (g Y' S)) H` (`Y' = S S Y`), the
fusion with the signed wrapper `Y' S (g Y' S)`. -/
theorem c3_touch : TouchAt 0 (c3.blockStart ph3) 4 (.x 0 ⋆ (.S ⋆ .S ⋆ .x 1) ⋆ .S)
    (.x 1 ⋆ .S ⋆ (.x 0 ⋆ (.S ⋆ .S ⋆ .x 1) ⋆ .S)) (.x 2) [] := by
  unfold TouchAt; decide +kernel

/-- `rest_touched_block_i` applies to `c3` at `m = 1`, `j = 2`. -/
theorem c3_rest_case :
    (∃ s a b, s < ph3.blockLen ∧ TouchAt ph3.drv (c3.blockStart ph3) s a b
        ((([.S, .x 2] : List Tm).map (subst (sr c3 ph3))).getD 1 .S)
        ((([.S, .x 2] : List Tm).map (subst (sr c3 ph3))).drop 2)) ∨
      subst (sw c3 ph3) (([.S, .x 2] : List Tm).getD 1 .S) = subst (sr c3 ph3) (([.S, .x 2] : List Tm).getD 1 .S) :=
  rest_touched_block_i c3 ph3 c3_top (by decide) c3_cx (by decide) (by decide) c3_block (m := 1) (by decide)
    (j := 2) (by decide) (by decide) ⟨rfl, _, _, rfl⟩ (by decide) (by decide) (by decide)
    (fun l hl => by
      have : l = 0 := by omega
      subst this; decide)

/-- `LawAt` at `m = 1` for `c3`'s block start (the run stops at step 6). -/
theorem c3_lawAt : LawAt 0 2 1 .S (.S ⋆ .S ⋆ .x 1) .S [.x 2] :=
  lawAt_of_stop (N := 5) (by decide +kernel) (by decide +kernel)

/-- `lawAt_block` on `c3`: slot `H` is written back as read. -/
theorem c3_slot2 : ph3.wrAt 2 = ph3.rdAt 2 :=
  lawAt_block c3 ph3 c3_top (by decide) c3_cx (by decide) (by decide) c3_block (m := 1) (by decide)
    (j := 2) (by decide) ⟨rfl, _, _, rfl⟩ (by decide) (by decide) (by decide) c3_lawAt

end NonDriverHead
