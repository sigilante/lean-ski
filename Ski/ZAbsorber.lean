import Ski.DriverSig
import Ski.CoupledDesign
open Term

/-!
# ZAbsorber: the Poet's Z-absorber design, a theorem for the swapped template, a bounded search for the other

THE DESIGN (Goal J, falsifier attempt; `notes/P3-ORBIT-ALGEBRA.md` 2026-12-17).  A would-be gaining checked
block OUTSIDE the `HeadSy` class (`OrbitCouple.headSyAt` forbids slot variables after the first argument):
template `g H Y Z` (`top = x0 x1 x2 x3`, `k = 3`, `Z = x 3`), driver `g` with context `S y [·]` for a CLOSED
S-term `y` (the single named hole), `H` the driver's twin (same context, frozen: `wr 1 = rd 1`), `Y` the
gaining slot with context `S S [·]` (`cy`, as in `OrbitImage.CBlock.cb`), target `wr 2 = rd 2 + 1`; and the
swapped template `g Y H Z` (`top = x0 x2 x1 x3`).  The end form sought: head `x 0`, items `[sw 1, sw 2, zn]`
(swapped: `[sw 2, sw 1, zn]`) followed by any push, for ANY `zn` and ANY push: the frame is never reached, so
the question is block-level only.

SCOPE NOTE.  The user's authorization named the template `g H Y Z` only.  The swapped template `g Y H Z` (4 of
the 8 runs, and the swapped half of `search_negative_le5`) was added by the coordinator's brief beyond that
authorization, with the same `y` set, fuel and contexts; it is now covered by the theorem `no_gain_swapped_all`.

THE THEOREM (swapped template).  In the swapped block `S y g' Y' H' Z` the read form `Y'` is the driver's FIRST
argument, and the first argument is frozen under any driver context `S y [·]` with `y` closed
(`OrbitCouple.frozen_arg1`): `no_gain_swapped_all` says the swapped template never gains, for EVERY closed `y`,
every pair of reads and every run length.  So the bounded search below is new information only for the
unswapped template `g H Y Z` (4 of its 8 runs); its swapped half is a check of the theorem's instances.

THE SEARCH (`enum.lean`, `enum2.lean` and their outputs under `/Users/neal/Code/ski/notes/checks/p3/zabsorber/`;
`#eval` over the finite list, compiled evaluation).  EXACT SCOPE:
* `y` ranges over the closed S-terms with 1..9 leaves: 1+1+2+5+14+42+132+429+1430 = 2056 terms (`allUpTo 9`);
* `Y`'s context is `S S [·]` only; `H`'s context is the driver's;
* reads `rd 1 ∈ {0, 1}`, `rd 2 ∈ {0, 1}`; both templates: 8 runs of 2056 starts;
* fuel 60 head steps; a run stops when the head is not `S`.  FUEL below counts the starts for which `stall`
  returns `none`: those still running at 60 steps AND any `S`-headed stuck term (head `S` with fewer than three
  arguments, `tstep = none`); the two are not separated in the counts.  The 205–1052 such starts per run were
  pushed to 150 steps or size 40000 (`enum2`): 5 resolved (head `x 2`), none gained.
OUTCOME: no `y` reaches the gaining end form within 60 steps (150 for the unfinished starts) in any of the 8 runs
(`GAIN = 0`); 205–1052 starts per run remain undecided (FUEL).  Per run (`rd1 rd2`;
unswapped / swapped), with CONSERVE = head `x 0` and the `Y` item (item 1 unswapped, item 0 swapped) the READ
form (`wr 2 = rd 2`), WRONG1 = head `x 0`, item 0 right, item 1 wrong, VARHEAD = stopped at a slot variable's
head, FUEL as above:
  00: C 1, W1 471, VH(x1) 1379, F 205   /  C 1, W1 471, VH(x2) 1379, F 205
  01: C 1, W1 471, VH(x1) 1379, F 205   /  C 2, W1 1032, VH 457, F 565
  10: C 1, W1 988, VH 15, F 1052        /  C 1, W1 471, VH(x2) 1379, F 205
  11: C 2, W1 988, VH 14, F 1052        /  C 3, W1 1032, VH(x2) 456, F 565
Item 0 is never wrong: this is a THEOREM, not an observation (`OrbitCouple.frozen_arg1`, `y` closed; for the
swapped template it is `no_gain_swapped_all` below), and the counts agree with it (`WRONG0 = 0` in all 8 runs).
CONSERVING hits: `y = S S` (context `S (S S) [·]`) in all 8 runs, 3 steps; `y = S` (the `HeadSS` context) with
`rd 1 = rd 2 = 1`, 6 steps, both templates; `y = S (S S)` with the swapped template and `rd 2 = 1`, 6 steps.
OBSERVED DICHOTOMY (every head-`x 0` WRONG1 stall, all 8 runs: 0 exceptions in the 5924 head-`x 0` wrong-item-1
stalls; 5936 head-`x 0` stalls in all, the other 12 CONSERVING): item 1 does NOT carry the
variable of the slot the template puts there (`x 2` unswapped, `x 1` swapped); it is built from the first
argument, the driver variable and closed pieces of `y` (leading shapes `c (x0 x1)`, `x1 (x0 x1)`,
`x1 (x0 (c x1))`), and the read slot term sits intact further down the spine.  So in every such stall of the
list the second argument is either EXACTLY the read form or ABSENT from item 1; a wrapped read form (`c Y'` with
`c` closed, a gain for any single-hole context) occurred 0 times.  The Poet's adjacency reading (Y directly before
Z) made no difference: the unswapped runs with `rd 2 = 0` and `rd 2 = 1` have identical counts because `Y'` is
never touched before the head reaches `x 0`.
FROZEN-OR-ABSENT CONJECTURE (UNPROVED): for the unswapped template `g H Y Z` with driver context `S y [·]`, `y`
any closed S-term, every head-`x 0` stall has item 1 either equal to the read form of `Y` or free of `x 2`; in
particular the unswapped template never gains.  The 4 unswapped runs on sizes `≤ 9` are consistent with it;
nothing here proves it, and the swapped analogue (`no_gain_swapped_all`) uses the first-argument position, which
the unswapped `Y` does not have.  `SecondArg` refutes the naive law in general with a CLOSED first argument
(`A1 = S`), which is outside this design (`A1` is the twin `H`); the conjecture for this design is therefore not
refuted, and the corrected law is `SecondArg.Law2`.

WHAT IS PROVED HERE (kernel; axioms `propext`, `Quot.sound` at most).
* `no_gain_swapped_all`: for every closed `y`, every `rd 1`, `rd 2`, every `n`, `b`, `zn`, `push`, the run of the
  swapped block never reaches `x 0 (S S Y') b zn ++ push` (`OrbitCouple.frozen_arg1` through `start_sw`,
  `occ_readY`, `occ_twinH`, `gain_ne`).
* `no_end_form`: an open run whose first `N` terms have head `S`, whose `N`-th term is not of the form
  `x 0 a b zn ++ push` (head `x 0` with item 1 `= b`), and which is stopped at `N + 1`, never reaches
  `x 0 a b zn ++ push` for any `a`, `zn`, `push`.
* Conserving instances: `conserve_SS`, `conserve_S`, `conserve_SSS_swapped` (the block test with `wr = rd` off
  the driver and `zn`/`push` read off the run), each with the gaining form unreachable for every `n`, `zn`,
  `push` (`no_gain_SS`, `no_gain_S`, `no_gain_SSS_swapped`).
* Two misses: `y = S (S (S S))`, `rd 1 = 0` (stop at 5 steps, item 1 = `H' (g' H')`, `Y'` intact at item 2) and
  `y = S (S (S (S S)) S)`, `rd 1 = 0` (stop at 6 steps, item 1 = `S (g' H')`, `Y'` intact at item 4):
  `miss1_stop`, `miss1_item1`, `miss1_item1_free`, `miss1_item2`, `no_gain_miss1`, and `miss2_*` likewise.
* `search_negative_le5`: the whole 8-run negative, kernel-checked on the slice of sizes `≤ 5` (23 values of
  `y`); the kernel evaluation of the slices `≥ 6` exceeds the 4 GB budget (unshared duplication in the still-
  running starts), so sizes 6..9 rest on compiled `#eval` only (`enum.lean`, output `enum.out` under
  `/Users/neal/Code/ski/notes/checks/p3/zabsorber/`).

NOT CLAIMED.  The theorem covers the swapped template only.  For the unswapped template a BOUNDED NEGATIVE kills
nothing: `y` of size `≥ 10`, other contexts for `Y`, deeper reads, other templates, `H` of a context other than
the driver's, gains at `wr ≥ rd + 2`, and multi-phase closure are untested.  The counts, the dichotomy and the
frozen-or-absent conjecture are compiled evaluation on the named finite list, not theorems; only
`no_gain_swapped_all`, the named instances and the size-`≤ 5` slice are kernel facts.  Nothing about any checked certificate, any term's
divergence, universality, or any census class.  The conserving hits are consistent with the frozen-argument laws
(`OrbitCouple.frozen_block` for `y = S`) and add nothing to them.
-/

namespace ZAbsorber
open StallLaw (Tm cl trun ton thd targs thdS tstep thd_ton targs_ton)
open MultiCounter
open RoundCert (subst fill)
open CoupledDesign (item trun_none_of_le)
open OrbitImage.VarLaw (occ occ_cl)

abbrev ap (f a : Tm) : Tm := .app f a

/-- The driver's (and the twin's) context `S y [·]`. -/
def cxD (y : Term) : Tm := ap (ap .S (cl y)) (.x 0)
/-- The gaining slot's context `S S [·]`. -/
def cy : Tm := ap (ap .S .S) (.x 0)
/-- Template `g H Y Z`. -/
def topHY : Tm := ap (ap (ap (.x 0) (.x 1)) (.x 2)) (.x 3)
/-- Template `g Y H Z`. -/
def topYH : Tm := ap (ap (ap (.x 0) (.x 2)) (.x 1)) (.x 3)

/-- The phase with the given reads and writes; the frame fields are placeholders (no frame is reached). -/
def mkPhase (sw : Bool) (rd1 rd2 wr2 : Nat) (zn : Tm) (push : List Tm) (blockLen : Nat) : Phase :=
  { top := if sw then topYH else topHY, drv := 0, blockLen := blockLen, rd := [1, rd1, rd2],
    wr := [0, rd1, wr2], zn := zn, push := push, frameLen := 1, cr := [0, 0, 0], src := [1, 1, 2],
    ex := [0, 0, 0], fz := .S, fpush := [] }

/-- Slots `g`, `H` (context `S y [·]`), `Y` (context `S S [·]`), all over the base `S`. -/
def mkCert (y : Term) (p : Phase) : KCert :=
  { ctxs := [cxD y, cxD y, cy], bases := [.S, .S, .S], phases := [p], trLen := 0, n0 := [0, 0, 0], z0 := .S }

/-- The block start (it depends only on the template and the reads). -/
def start (sw : Bool) (rd1 rd2 : Nat) (y : Term) : Tm :=
  let c := mkCert y (mkPhase sw rd1 rd2 0 .S [] 0)
  c.blockStart (c.ph 0)

/-- The written form of `Y` after a gain of one layer. -/
def gainY (rd2 : Nat) : Tm := MultiCert.itrT cy (.x 2) (rd2 + 1)
/-- The read form of `Y`. -/
def readY (rd2 : Nat) : Tm := MultiCert.itrT cy (.x 2) rd2
/-- The written (= read) form of the frozen twin `H`. -/
def twinH (y : Term) (rd1 : Nat) : Tm := MultiCert.itrT (cxD y) (.x 1) rd1

/-! ## A stopped run never reaches a form it has not met -/

/-- **A stopped open run never reaches an end of the form `x 0 a b zn ++ push`** if its first `N` terms have head
`S` and its `N`-th term is not of that form (head `x 0` and item 1 equal to `b`). -/
theorem no_end_form {s b : Tm} {N : Nat}
    (hS : ∀ n, n < N → (trun n s).map thdS = some true)
    (hN0 : (trun N s).map (fun t => decide (thd t = .x 0 ∧ item 1 t = some b)) = some false)
    (hN : trun (N + 1) s = none) :
    ∀ n a zn push, trun n s ≠ some (ton (ap (ap (ap (.x 0) a) b) zn) push) := by
  intro n a zn push h
  rcases Nat.lt_trichotomy n N with hlt | rfl | hgt
  · have h1 := hS n hlt
    rw [h, Option.map_some, OrbitImage.OrbitCouple.thdS_ton] at h1
    cases h1
  · rw [h, Option.map_some, Option.some.injEq, decide_eq_false_iff_not] at hN0
    apply hN0
    refine ⟨thd_ton push _, ?_⟩
    show (targs (ton (ap (ap (ap (.x 0) a) b) zn) push))[1]? = some b
    rw [targs_ton]
    rfl
  · rw [trun_none_of_le hN n (Nat.succ_le_of_lt hgt)] at h
    cases h

/-- The same, with item 0 constrained: the run never reaches `x 0 a b zn ++ push` if its `N`-th term does not
have head `x 0` with item 0 equal to `a`. -/
theorem no_end_form0 {s a : Tm} {N : Nat}
    (hS : ∀ n, n < N → (trun n s).map thdS = some true)
    (hN0 : (trun N s).map (fun t => decide (thd t = .x 0 ∧ item 0 t = some a)) = some false)
    (hN : trun (N + 1) s = none) :
    ∀ n b zn push, trun n s ≠ some (ton (ap (ap (ap (.x 0) a) b) zn) push) := by
  intro n b zn push h
  rcases Nat.lt_trichotomy n N with hlt | rfl | hgt
  · have h1 := hS n hlt
    rw [h, Option.map_some, OrbitImage.OrbitCouple.thdS_ton] at h1
    cases h1
  · rw [h, Option.map_some, Option.some.injEq, decide_eq_false_iff_not] at hN0
    apply hN0
    refine ⟨thd_ton push _, ?_⟩
    show (targs (ton (ap (ap (ap (.x 0) a) b) zn) push))[0]? = some a
    rw [targs_ton]
    rfl
  · rw [trun_none_of_le hN n (Nat.succ_le_of_lt hgt)] at h
    cases h

/-! ## Conserving hits -/

/-- `y = S S`, template `g H Y Z`, `rd = [1, 0, 0]`: three steps
`S (S S) g' H Y Z → S S H (g' H) Y Z → S (g' H) (H (g' H)) Y Z → g' H Y (H (g' H) Y) Z`. -/
def pSS : Phase := mkPhase false 0 0 0 (ap (ap (.x 1) (ap (.x 0) (.x 1))) (.x 2)) [.x 3] 3
def cSS : KCert := mkCert (S ⬝ S) pSS

theorem conserve_SS : trun pSS.blockLen (cSS.blockStart pSS) = some (cSS.blockEnd pSS) := by decide +kernel

/-- `y = S S`, `rd = [1, 0, 0]`: the gaining form (`Y ↦ S S Y`) is unreachable, for every `zn` and push. -/
theorem no_gain_SS : ∀ n a zn push,
    trun n (start false 0 0 (S ⬝ S)) ≠ some (ton (ap (ap (ap (.x 0) a) (gainY 0)) zn) push) :=
  no_end_form (N := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `y = S` (the `HeadSS` context `S S [·]`), template `g H Y Z`, `rd = [1, 1, 1]`: six steps, conserving. -/
def pS : Phase := mkPhase false 1 1 1
  (ap (ap (.x 1) (ap (ap .S .S) (.x 2))) (ap (ap (.x 0) (ap (ap .S .S) (.x 1))) (ap (ap .S .S) (.x 2))))
  [ap (ap (.x 2) (ap (ap (.x 0) (ap (ap .S .S) (.x 1))) (ap (ap .S .S) (.x 2))))
     (ap (ap (.x 1) (ap (ap .S .S) (.x 2))) (ap (ap (.x 0) (ap (ap .S .S) (.x 1))) (ap (ap .S .S) (.x 2)))),
   .x 3] 6
def cS : KCert := mkCert S pS

theorem conserve_S : trun pS.blockLen (cS.blockStart pS) = some (cS.blockEnd pS) := by decide +kernel

theorem no_gain_S : ∀ n a zn push,
    trun n (start false 1 1 S) ≠ some (ton (ap (ap (ap (.x 0) a) (gainY 1)) zn) push) :=
  no_end_form (N := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `y = S (S S)`, swapped template `g Y H Z`, `rd = [1, 0, 1]`: six steps, conserving. -/
def pSSSsw : Phase := mkPhase true 0 1 1
  (ap (ap (.x 2) (ap (.x 0) (ap (ap .S .S) (.x 2)))) (.x 1))
  [ap (ap (ap (.x 0) (ap (ap .S .S) (.x 2))) (ap (ap (ap .S .S) (.x 2)) (ap (.x 0) (ap (ap .S .S) (.x 2))))) (.x 1),
   .x 3] 6
def cSSSsw : KCert := mkCert (S ⬝ (S ⬝ S)) pSSSsw

theorem conserve_SSS_swapped : trun pSSSsw.blockLen (cSSSsw.blockStart pSSSsw) = some (cSSSsw.blockEnd pSSSsw) := by
  decide +kernel

/-- Swapped template: the gaining form has `S S Y'` at item 0 (the twin at item 1 is left free). -/
theorem no_gain_SSS_swapped : ∀ n b zn push,
    trun n (start true 0 1 (S ⬝ (S ⬝ S))) ≠
      some (ton (ap (ap (ap (.x 0) (gainY 1)) b) zn) push) :=
  no_end_form0 (N := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## The swapped template never gains: a theorem for every closed `y` -/

/-- The driver variable `x 0` does not occur in any form of `Y`. -/
theorem occ_readY (r : Nat) : occ 0 (readY r) = false := by
  induction r with
  | zero => rfl
  | succ r ih =>
    show occ 0 (.app (.app .S .S) (readY r)) = false
    simp only [occ, ih, Bool.or_false]

/-- The driver variable `x 0` does not occur in any form of the twin `H` (`y` is closed). -/
theorem occ_twinH (y : Term) (r : Nat) : occ 0 (twinH y r) = false := by
  induction r with
  | zero => rfl
  | succ r ih =>
    show occ 0 (RoundCert.fill (cxD y) (twinH y r)) = false
    simp only [RoundCert.fill, cxD, ap, RoundCert.subst, MultiCounter.subst_cl, occ, occ_cl, ih, Bool.or_false]

/-- The swapped block start is `S y g' Y' H' Z`: the driver context around `x 0`, then the read form of `Y` as the
FIRST argument. -/
theorem start_sw (y : Term) (rd1 rd2 : Nat) :
    start true rd1 rd2 y = ton (.app (.app (.app .S (cl y)) (.x 0)) (readY rd2)) [twinH y rd1, .x 3] := by
  show ton (.app (.app (.app .S (RoundCert.subst _ (cl y))) (.x 0)) (readY rd2)) [twinH y rd1, .x 3] = _
  rw [MultiCounter.subst_cl]

/-- No term is its own `S S`-wrap. -/
theorem ss_ne : ∀ u : Tm, Tm.app (.app .S .S) u ≠ u
  | .app f a, h => by
    injection h with h1 h2
    subst h1; exact ss_ne a h2
  | .S, h | .K, h | .I, h | .x _, h => by cases h

/-- The gaining form of `Y` differs from the read form. -/
theorem gain_ne (r : Nat) : gainY r ≠ readY r := ss_ne (readY r)

/-- **The swapped template `g Y H Z` never gains, for EVERY closed `y`, every pair of reads and every run length.**
In the swapped block the read form `Y'` is the driver's FIRST argument, and the first argument is frozen under any
driver context `S y [·]` with `y` closed (`OrbitCouple.frozen_arg1`): a run that reaches head `x 0` has `Y'`
intact at item 0, and the gaining form `S S Y'` is not `Y'`.  No bound on `y`, the reads or the fuel. -/
theorem no_gain_swapped_all (y : Term) (rd1 rd2 : Nat) : ∀ n b zn push,
    trun n (start true rd1 rd2 y) ≠ some (ton (ap (ap (ap (.x 0) (gainY rd2)) b) zn) push) := by
  intro n b zn push h
  rw [start_sw] at h
  have e : ton (ap (ap (ap (.x 0) (gainY rd2)) b) zn) push = ton (.app (.x 0) (gainY rd2)) ([b, zn] ++ push) := by
    rw [← OrbitImage.OrbitCouple.ton_append]; rfl
  rw [e] at h
  have := OrbitImage.OrbitCouple.frozen_arg1 (occ_cl 0 y) (occ_readY rd2)
    (by intro a ha; simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl
        · exact occ_twinH y rd1
        · rfl) h
  exact gain_ne rd2 this

/-! ## Two misses: the second argument displaced, not wrapped -/

/-- `y = S (S (S S))`, `rd 1 = 0`. -/
def y1 : Term := S ⬝ (S ⬝ (S ⬝ S))
/-- `y = S (S (S (S S)) S)`, `rd 1 = 0`. -/
def y2 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S)

theorem miss1_stop : trun 6 (start false 0 0 y1) = none := by decide +kernel
/-- At the stop, item 1 is `H' (g' H')` (the inserted item), not a form of `Y`. -/
theorem miss1_item1 : (trun 5 (start false 0 0 y1)).bind (item 1) = some (ap (.x 1) (ap (.x 0) (.x 1))) := by
  decide +kernel
theorem miss1_item1_free : ((trun 5 (start false 0 0 y1)).bind (item 1)).map (occ 2) = some false := by
  decide +kernel
/-- `Y'` sits intact at item 2. -/
theorem miss1_item2 : (trun 5 (start false 0 0 y1)).bind (item 2) = some (readY 0) := by decide +kernel
theorem no_gain_miss1 : ∀ n a zn push,
    trun n (start false 0 0 y1) ≠ some (ton (ap (ap (ap (.x 0) a) (gainY 0)) zn) push) :=
  no_end_form (N := 5) (by decide +kernel) (by decide +kernel) miss1_stop

theorem miss2_stop : trun 7 (start false 0 0 y2) = none := by decide +kernel
/-- At the stop, item 1 is `S (g' H')`. -/
theorem miss2_item1 : (trun 6 (start false 0 0 y2)).bind (item 1) = some (ap .S (ap (.x 0) (.x 1))) := by
  decide +kernel
theorem miss2_item1_free : ((trun 6 (start false 0 0 y2)).bind (item 1)).map (occ 2) = some false := by
  decide +kernel
/-- `Y'` sits intact at item 4. -/
theorem miss2_item4 : (trun 6 (start false 0 0 y2)).bind (item 4) = some (readY 0) := by decide +kernel
theorem no_gain_miss2 : ∀ n a zn push,
    trun n (start false 0 0 y2) ≠ some (ton (ap (ap (ap (.x 0) a) (gainY 0)) zn) push) :=
  no_end_form (N := 6) (by decide +kernel) (by decide +kernel) miss2_stop

/-! ## The search as a Bool, kernel-checked on the sizes-`≤ 5` slice -/

/-- `sizes n`: index `m` holds the closed S-terms with `m` leaves (`m ≤ n`). -/
def sizes : Nat → Array (List Term)
  | 0 => #[[]]
  | n + 1 =>
    let a := sizes n
    if n = 0 then a.push [.S] else
    a.push ((List.range n).flatMap fun i =>
      (a[i + 1]!).flatMap fun l => (a[n - i]!).map fun r => l ⬝ r)

/-- The closed S-terms with 1..n leaves. -/
def allUpTo (n : Nat) : List Term := ((sizes n).toList.drop 1).flatMap id

/-- The stall term and its step count, if the run stops within the fuel. -/
def stall : Nat → Nat → Tm → Option (Nat × Tm)
  | 0, _, _ => none
  | f + 1, n, t =>
    if thdS t then
      match tstep t with
      | some t' => stall f (n + 1) t'
      | none => none
    else some (n, t)

/-- The gaining end form is met at the stall: head `x 0`, items 0 and 1 the written forms, a third item. -/
def gainAt (sw : Bool) (rd1 rd2 fuel : Nat) (y : Term) : Bool :=
  match stall fuel 0 (start sw rd1 rd2 y) with
  | some (_, t) =>
    match targs t with
    | a :: b :: _ :: _ =>
      thd t = .x 0 && (if sw then a = gainY rd2 && b = twinH y rd1 else a = twinH y rd1 && b = gainY rd2)
    | _ => false
  | none => false

/-- The 8-run negative on a list of `y` values, fuel 60. -/
def negative (ys : List Term) : Bool :=
  ys.all fun y => [false, true].all fun sw => [0, 1].all fun rd1 => [0, 1].all fun rd2 => !gainAt sw rd1 rd2 60 y

theorem count_le5 : (allUpTo 5).length = 23 := by decide +kernel

/-- **The bounded negative, kernel-checked on sizes `≤ 5`.**  Sizes 6..9 (2028 more values of `y`) were checked
by compiled `#eval` only (the kernel run exceeds the memory budget). -/
theorem search_negative_le5 : negative (allUpTo 5) = true := by decide +kernel

end ZAbsorber
