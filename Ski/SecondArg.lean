import Ski.DriverSig
import Ski.CoupledDesign
open Term

/-!
# SecondArg: the second argument of a driver-headed arrival (counterexample to the naive law; the corrected
law as a hypothesis; the `KCert` consequence)

SETTING.  The open head run (`StallLaw.trun`, S rule only) from `S y (x d) A1 A2 R…` with `y` CLOSED (no
variables) and `x d` the driver variable.  After one step the term is `y A1 (x d A1) A2 R…`, and from then on
`x d` occurs only inside copies of the node `N = x d A1` (`OrbitCouple.Good`, `good_trun`).  If the run reaches a
term with head `x d`, `x d B1 B2 R'…`, then `B1 = A1` (`OrbitCouple.frozen_arg1`).  This module is about `B2`.

THE NAIVE LAW IS FALSE.  The Z-absorber search (`notes/P3-ORBIT-ALGEBRA.md`, 2026-12-17; 5924 head-`x 0` stalls
with a wrong item 1 (5936 head-`x 0` stalls in all), templates `g H Y Z` and `g Y H Z`, `H` a slot variable) suggested "frozen or absent": `B2 = A2`, or `B2` is free
of the variables of `A2`.  With a CLOSED first argument this fails: `y = S (S S)`, `A1 = S`, `A2 = x 2`,
`R = [x 3]`:
  `S (S (S S)) x0 S x2 x3 → S (S S) S (x0 S) x2 x3 → S S (x0 S) (S (x0 S)) x2 x3`
  `→ S (S (x0 S)) (x0 S (S (x0 S))) x2 x3 → S (x0 S) x2 (x0 S (S (x0 S)) x2) x3`
  `→ x0 S (x0 S (S (x0 S)) x2) (x2 (x0 S (S (x0 S)) x2)) x3`,
head `x 0` at step 5 with `B1 = S` and `B2 = x0 S (S (x0 S)) x2`, which carries `x 2` and is not `x 2`
(`cex_run`, `cex_B2_occ`, `cex_B2_ne`, kernel).  `B2` carries the DRIVER (`cex_B2_signed`).  With the twin
`A1 = x 1` in place of `S`, the same `y` stalls at `x 1` after four steps (`cex_twin_stall`): the search's first
argument was the open twin `H` (bare or `S y x1`), never a closed term, so it could not show this failure.

THE CORRECTED LAW (a hypothesis here, NOT proved in general).  `Law2 d v y A1 A2 R`: every arrival
`trun L (S y (x d) A1 A2 R…) = some (x d A1' B2 R'…)` has `B2 = A2`, or `B2` free of `v`, or `B2` carrying `x d`
("frozen, absent, or signed").  `law2_of_stop`: for a run that stops within `N + 1` steps the law is a finite
check (`ok2` at every time `≤ N`); so it is decidable on any given block.  Instances: the counterexample satisfies
`Law2` (through the signed disjunct: `cex_law2`); the Z-absorber conserving hit `y = S S` (`hitSS_law2`, frozen).

THE `KCert` CONSEQUENCE (`headSy2_wr_eq_rd`, proved).  For a phase that passes its tests, with template
`x drv a1 a2 rest…`, driver context acting as `u ↦ S y u` (`y` closed, forced by the `fill` hypothesis), a slot `j ≠ drv` with a
non-degenerate context that occurs in `a2`, `a2` free of the driver variable and of `Z = x k`: if `Law2` holds at
the block start (for `v = j`, the substituted items), then `wrAt j = rdAt j`.  The absent disjunct is excluded
because the written form `itrT (cx j) (x j) (wr j)` carries `x j` (`occ_itrT`); the signed disjunct because
`subst sw a2` carries the driver only through `a2` or `Z`; the frozen disjunct gives `sw j = sr j` and `itrT_inj`.
CAVEAT (reduction equivalent to the target): at block level the only arrival is `blockEnd`, so under the other hypotheses `Law2` at the block start is EQUIVALENT to `subst sw a2 = subst sr a2`; the theorem carries weight only once `Law2` is proved in general (every closed `y`, every `A1 A2 R`), which it is not.  The module says
exactly what remains to prove.

WHAT REMAINS (the obstacle).  `Law2` in general.  The natural invariant ("no `x d`-free compound carrying `v`
directly after a bare copy of `N`, nor two after a bare `N` at the first position") is what the two arrival shapes
need (`S a N c → a c (N c)` gives `B2 = c`; `S N b c → N c (b c)` gives `B2 = c`), but it is not preserved by
the step as stated: a step `S i1 i2 i3` with `i2` carrying `N` and `i3` a `v`-compound wraps them together and the
exposure of that wrap is an arrival with `B2 = i3`.  Whether a front such as `[S N A1, b]` or
`[S (S (S S) N), b]` can stand at the moment `A2` is first read (for some closed `y`) was not settled by hand;
the search found none for `y ≤ 9` leaves with a variable-headed `A1`.  Not covered: slots at argument 3 and
beyond, drivers not at the head of the template, `a2` mentioning `Z` or the driver (`y` with variables is excluded by the `fill` hypothesis itself).

NOT CLAIMED.  No conservation law is proved unconditionally; `headSy2_wr_eq_rd` is conditional on `Law2` at the
block start.  Nothing about any census class, universality, or Goal J's theorem.
-/

namespace SecondArg
open StallLaw (Tm cl trun tstep thdS ton targs thd thd_ton targs_ton)
open MultiCounter
open RoundCert (subst fill)
open MultiCert (itrT)
open CoupledDesign (trun_none_of_le)
open OrbitImage (NonDeg)
open OrbitImage.VarLaw (occ occ_app occ_subst occ_subst_of occ_itrT occ_itrT_inv)
open OrbitImage.OrbitCouple (sr sw subst_eq_occ itrT_inj ton_append occ_ton_inv)

abbrev ap (f a : Tm) : Tm := .app f a

/-- The start term `S y (x d) A1 A2 R…`. -/
def startT (d : Nat) (y A1 A2 : Tm) (R : List Tm) : Tm := ton (ap (ap (ap .S y) (.x d)) A1) (A2 :: R)

/-- **The second-argument law** ("frozen, absent, or signed") for the variable `v`: every arrival with head `x d`
has second argument `A2`, or free of `v`, or carrying `x d`. -/
def Law2 (d v : Nat) (y A1 A2 : Tm) (R : List Tm) : Prop :=
  ∀ (L : Nat) (A1' B2 : Tm) (R' : List Tm),
    trun L (startT d y A1 A2 R) = some (ton (ap (ap (.x d) A1') B2) R') →
    B2 = A2 ∨ occ v B2 = false ∨ occ d B2 = true

/-! ## The counterexample to the naive law: `y = S (S S)`, closed first argument `S` -/

/-- `y = S (S S)`. -/
def yc : Tm := ap .S (ap .S .S)
/-- `N = x0 S`. -/
def Nc : Tm := ap (.x 0) .S
/-- `B2 = x0 S (S (x0 S)) x2`. -/
def B2c : Tm := ap (ap Nc (ap .S Nc)) (.x 2)

theorem cex_run : trun 5 (startT 0 yc .S (.x 2) [.x 3]) =
    some (ton (ap (ap (.x 0) .S) B2c) [ap (.x 2) B2c, .x 3]) := by decide +kernel
theorem cex_B2_occ : occ 2 B2c = true := by decide +kernel
theorem cex_B2_ne : B2c ≠ .x 2 := by decide +kernel
theorem cex_B2_signed : occ 0 B2c = true := by decide +kernel
/-- The naive law (`B2 = A2 ∨ v ∉ B2`) fails at this arrival. -/
theorem cex_naive_fails : ¬ (B2c = .x 2 ∨ occ 2 B2c = false) := by decide +kernel
/-- With the twin `x 1` as first argument the same `y` stalls at `x 1` after four steps. -/
theorem cex_twin_stall : trun 5 (startT 0 yc (.x 1) (.x 2) [.x 3]) = none ∧
    (trun 4 (startT 0 yc (.x 1) (.x 2) [.x 3])).map thd = some (.x 1) := by decide +kernel

/-! ## The law as a finite check on a stopped run -/

/-- The law's condition at one term: head not `x d`, or fewer than two arguments, or the second argument is
`A2`, free of `v`, or carries `x d`. -/
def ok2 (d v : Nat) (A2 t : Tm) : Bool :=
  thd t != .x d ||
    match targs t with
    | _ :: B2 :: _ => B2 == A2 || !occ v B2 || occ d B2
    | _ => true

theorem ok2_arrival {d v : Nat} {A2 A1' B2 : Tm} {R' : List Tm}
    (h : ok2 d v A2 (ton (ap (ap (.x d) A1') B2) R') = true) : B2 = A2 ∨ occ v B2 = false ∨ occ d B2 = true := by
  have e1 : thd (ton (ap (ap (.x d) A1') B2) R') = .x d := thd_ton R' _
  have e2 : targs (ton (ap (ap (.x d) A1') B2) R') = A1' :: B2 :: R' := targs_ton R' _
  simp only [ok2, e1, e2, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_eq_eq_not, Bool.not_true] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- **A stopped run satisfies the law iff `ok2` holds at every time before the stop** (the "if" direction):
if `trun (N + 1)` is `none` and `ok2` holds at every time `≤ N`, `Law2` holds. -/
theorem law2_of_stop {d v : Nat} {y A1 A2 : Tm} {R : List Tm} {N : Nat}
    (hN : trun (N + 1) (startT d y A1 A2 R) = none)
    (hok : (List.range (N + 1)).all
      (fun L => ((trun L (startT d y A1 A2 R)).map (ok2 d v A2)).getD true) = true) :
    Law2 d v y A1 A2 R := by
  intro L A1' B2 R' h
  by_cases hL : L ≤ N
  · have hm : L ∈ List.range (N + 1) := List.mem_range.2 (Nat.lt_succ_of_le hL)
    have h1 := List.all_eq_true.1 hok L hm
    rw [h, Option.map_some, Option.getD_some] at h1
    exact ok2_arrival h1
  · rw [trun_none_of_le hN L (by omega)] at h
    cases h

/-- The counterexample satisfies `Law2` (through the signed disjunct): the run stops at step 6. -/
theorem cex_law2 : Law2 0 2 yc .S (.x 2) [.x 3] :=
  law2_of_stop (N := 5) (by decide +kernel) (by decide +kernel)

/-- The Z-absorber conserving hit `y = S S` (twin `x 1` bare, `rd 1 = 0`): three steps
`S (S S) x0 x1 x2 x3 → S S x1 (x0 x1) x2 x3 → S (x0 x1) (x1 (x0 x1)) x2 x3 → x0 x1 x2 (x1 (x0 x1) x2) x3`,
the second argument frozen. -/
theorem hitSS_run : trun 3 (startT 0 (ap .S .S) (.x 1) (.x 2) [.x 3]) =
    some (ton (ap (ap (.x 0) (.x 1)) (.x 2)) [ap (ap (.x 1) (ap (.x 0) (.x 1))) (.x 2), .x 3]) := by
  decide +kernel
theorem hitSS_law2 : Law2 0 2 (ap .S .S) (.x 1) (.x 2) [.x 3] :=
  law2_of_stop (N := 3) (by decide +kernel) (by decide +kernel)

/-! ## The `KCert` consequence: a slot in the second argument is conserved when `Law2` holds at the block -/

/-- **Block form.**  Template `x drv a1 a2 rest…`, driver context acting as `u ↦ S y u`, a passing block test,
and `Law2` at the block start (for the slot `j`, over the read forms of the items): a slot `j ≠ drv` with a
non-degenerate context that occurs in `a2`, where `a2` mentions neither the driver nor `Z`, is written back as
read. -/
theorem law2_block (c : KCert) (p : Phase) {y a1 a2 : Tm} {rest : List Tm}
    (htop : p.top = ton (ap (ap (.x p.drv) a1) a2) rest)
    (hd : p.drv < c.k) (hcx : ∀ u, fill (c.cx p.drv) u = ap (ap .S y) u)
    (hr1 : p.rdAt p.drv = 1) (hw0 : p.wrAt p.drv = 0)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p))
    (j : Nat) (hj : j < c.k) (hn : NonDeg (c.cx j)) (ho2 : occ j a2 = true)
    (hd2 : occ p.drv a2 = false) (hz2 : occ c.k a2 = false)
    (hlaw : Law2 p.drv j y (subst (sr c p) a1) (subst (sr c p) a2) (rest.map (subst (sr c p)))) :
    p.wrAt j = p.rdAt j := by
  have d1 : sr c p p.drv = ap (ap .S y) (.x p.drv) := by
    simp only [sr, subK, if_pos hd, hr1]; exact hcx _
  have d2 : sw c p p.drv = .x p.drv := by
    simp only [sw, subK, if_pos hd, hw0]; rfl
  have e1 : c.blockStart p =
      startT p.drv y (subst (sr c p) a1) (subst (sr c p) a2) (rest.map (subst (sr c p))) := by
    show subst (sr c p) p.top = _
    rw [htop, MultiCounter.subst_ton]
    show ton (ap (ap (sr c p p.drv) (subst (sr c p) a1)) (subst (sr c p) a2)) _ = _
    rw [d1]; rfl
  have e2 : c.blockEnd p = ton (ap (ap (.x p.drv) (subst (sw c p) a1)) (subst (sw c p) a2))
      (rest.map (subst (sw c p)) ++ p.push) := by
    show ton (subst (sw c p) p.top) p.push = _
    rw [htop, MultiCounter.subst_ton, ton_append]
    show ton (ap (ap (sw c p p.drv) (subst (sw c p) a1)) (subst (sw c p) a2)) _ = _
    rw [d2]
  rw [e1, e2] at hb
  rcases hlaw _ _ _ _ hb with h | h | h
  · -- frozen: the substitutions agree on `x j`
    have key := subst_eq_occ a2 h ho2
    simp only [sw, sr, subK, if_pos hj] at key
    exact itrT_inj hn _ _ _ key
  · -- absent: impossible, the written form carries `x j`
    exfalso
    have hx : occ j (subst (sw c p) a2) = true := by
      apply occ_subst_of j _ a2 j ho2
      simp only [sw, subK, if_pos hj]
      exact occ_itrT j _ _ hn.1 (by simp [occ]) _
    rw [hx] at h; cases h
  · -- signed: impossible, `a2` mentions neither the driver nor `Z`
    exfalso
    obtain ⟨l, hl1, hl2⟩ := occ_subst p.drv _ a2 h
    simp only [sw, subK] at hl2
    by_cases hlk : l < c.k
    · rw [if_pos hlk] at hl2
      have h3 := occ_itrT_inv p.drv _ _ _ hl2
      simp only [occ, decide_eq_true_eq] at h3
      subst h3; rw [hd2] at hl1; cases hl1
    · rw [if_neg hlk] at hl2
      by_cases hlk' : l = c.k
      · subst hlk'; rw [hz2] at hl1; cases hl1
      · rw [if_neg hlk'] at hl2
        simp only [occ, decide_eq_true_eq] at hl2
        omega

/-- **Phase form.**  In a phase of a certificate that passes its tests, with the shape above and `Law2` at its
block start, the slot in the second argument is conserved: `wrAt j = rdAt j`. -/
theorem headSy2_wr_eq_rd (c : KCert) (i : Nat) (hP : c.PhaseOk i) {y a1 a2 : Tm} {rest : List Tm}
    (htop : (c.ph i).top = ton (ap (ap (.x (c.ph i).drv) a1) a2) rest)
    (hcx : ∀ u, fill (c.cx (c.ph i).drv) u = ap (ap .S y) u)
    (j : Nat) (hj : j < c.k) (hn : NonDeg (c.cx j)) (ho2 : occ j a2 = true)
    (hd2 : occ (c.ph i).drv a2 = false) (hz2 : occ c.k a2 = false)
    (hlaw : Law2 (c.ph i).drv j y (subst (sr c (c.ph i)) a1) (subst (sr c (c.ph i)) a2)
      (rest.map (subst (sr c (c.ph i))))) :
    (c.ph i).wrAt j = (c.ph i).rdAt j := by
  obtain ⟨hd, hb, hr1, hw0, _⟩ := hP
  exact law2_block c (c.ph i) htop hd hcx hr1 hw0 hb j hj hn ho2 hd2 hz2 hlaw

end SecondArg
