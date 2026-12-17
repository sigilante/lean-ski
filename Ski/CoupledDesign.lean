import Ski.OrbitJordan
import Ski.Conserve
open Term

/-!
# CoupledDesign: Goal J's failure mode, attempted by construction (negative, with reasons)

GOAL J (failure mode).  A `KCert` that is `check`ed, `Visible` (every slot mentioned by every template, every
context `NonDeg`) and `Coupled`.  Under `Visible`, `OrbitImage.VarLaw.coupledAt_iff` (through `src_ne_drv`) makes
`CoupledAt i j` exactly `j ≠ drv' ∧ wr' j > rd' j`: ONE checked block must write a non-driver slot back with MORE
layers than it read.  This module records the designs tried, each as a `KCert` with the kernel fact `check d = false`,
the exact point where the block test fails, and the mechanism behind every failure.  Nothing here is a construction.

THE MECHANISM (the tape reading of the open head run `trun`; see `Dilemma.wrap_origin`, `Dilemma.birth`,
`SelfCall.item_origin`).  A state is `S` applied to a list of ITEMS.  One step `S a b c r… → a c (b c) r…` consumes
`a` as the new head and creates exactly one new node, the WRAP `b ⋆ c`, born at index 1 immediately behind its
right part `c`, which stays at index 0 as the RESIDUE.  (The prose indices here count the items with the consumed
head removed; the Lean `item` indexes `targs` of the S-headed term, so under `item` the residue `c` is at index 1
and the wrap `W` at index 2: `d1_write`.)  A slot `j` with `wr j = rd j + 1` must receive its new layer as such a
wrap `W = b ⋆ c`:
* hole in ARGUMENT position (`cx j = L ⋆ [·]`, e.g. `S S [·]`): `c = cx^{rd}[x j]` and a second `x j`-carrying item,
  the residue, stands in front of `W`.  This is the mechanism behind three proved lemmas of `OrbitCouple`, each for
  one class: `cblock_third_slot` (driver context `u ↦ S (S u) S`, template `g Y H …`), `breed_third_slot` (slots 0
  and 1, shared context `S S [·]`, template `g Y W H …`, conclusion `wr 2 = rd 2`), and `headSy_not_genuine` (the
  `HeadSy` class).  The general form, for every argument-position context, is the CONJECTURE below, not a theorem;
* hole in FUNCTION position (`cx j = [·] ⋆ c0`, `c0` closed — the coordinator's suggestion): `b = x j`'s item and
  `c = c0`; the residue is the CLOSED item `c0`.  None of the three lemmas covers these contexts, so they were the
  designs' target.

WHAT THE DESIGNS SHOW.  In `d1`–`d3`: with the hole in function position the residue `c0` stands at index 0 in
front of the new slot term `W = Y ⋆ c0`.  The head is the driver's layer, a closed program holding the driver
variable `g'`, so no JUMP (head exactly `S`) is available until `g'` has been deposited into an item, and a deposit
`S a g'` wraps `g'` around the item at index 0, which is `c0`.  So the residue leaves the front only by a MERGE,
which wraps it around `W`: the item immediately behind the written slot at the block end is `c0 ⋆ W`.  But that
position of the template supplied the bare `c0` for the wrap at the start.  The template item after the gaining
slot would have to be `c0` at the start and `c0 ⋆ W` at the end: no template item does both.  Each of `d1`–`d3`
ends at exactly that mismatch (`d1_item2`, `d2_item2`, `d3_item2`); the self case (`d4`) ends at the frozen first
argument.  Whether the same mechanism governs every function-position context is the CONJECTURE below.

DESIGNS (all three-slot: `g` the driver, `Y` the gaining slot, `H` the driver's twin as `OrbitLaw.twin` demands;
`c0 = S S`).  In `d1`–`d3` the frame data are placeholders, so the frame test of `check` fails as well as the
block test; the fact that matters is `d*_no_block`, which holds for every block length and depends on the block
data alone, and `check_d* = false` is only its consequence.  In `d4` the frame data are `c15`'s and pass, so there
the block is the failing conjunct:
* `d1`: template `g Y c0 H Z`, `cx Y = [·] c0`, driver context `S (S (S (S S) [·]))` (merge, merge-deposit,
  `S S`).  Trace: `S (S (S (S S) g')) Y c0 H Z →¹ (S (S (S S) g')) c0 (Y c0) H Z` (the write) `→⁴ g' (Y c0) (c0 (Y c0))
  ((Y c0) (g' (Y c0)) (c0 (Y c0))) H Z`, then a variable head.  Item 2 is `c0 (Y c0)`, the template needs `c0`
  (`d1_write`, `d1_stop`, `d1_item2`, `d1_end_item2`; `d1_no_block`: no block length passes with these data;
  `check_d1` is the consequence).
* `d2`: the S-headed template `S g Y c0 H Z` (the head `S` jumps to the driver's layer and wraps `Y` around `c0` in
  the first step: `S G₀ Y c0 H Z → G₀ c0 (Y c0) H Z`), driver context `S (S (S S) (S [·]))`.  After five steps the
  term is `S g' (Y c0) (c0 (Y c0)) … H Z`: item 2 is again `c0 (Y c0)` (`d2_item2`; `d2_no_block` is the reason,
  `check_d2` the consequence).
* `d3`: the doubling context `[·] (c0 [·])` (several holes are allowed: `RoundCert.fill` substitutes every hole),
  template `g Y (c0 Y) H Z`: the merge of the first two template items IS the new layer `Y (c0 Y)`, and the
  residue is the OLD second item `c0 Y`; the block ends with item 2 `= (c0 Y) ⋆ (Y (c0 Y))`, the template needs
  `c0 ⋆ (Y (c0 Y))`: the residue is at the read depth (`d3_item2`; `d3_no_block` is the reason, `check_d3` the
  consequence).
* `d4`: the self case `h = j` (the gaining slot is the driver's own twin, shared context `S S [·]`): `Ex15.c15` with
  `wr = [0, 2]`.  The frame data are `c15`'s and pass; the block of twelve steps ends with `S S Y` as the first
  argument of `g'`, not `S S (S S Y)`: the first argument of a head driver with context `S y [·]` is frozen
  (`OrbitCouple.frozen_block`; `d4_no_block` is the failing conjunct, `check_d4` the consequence).

THE BRIEF'S THREE ROUTES.  (1) The S31 addition loop (`Combinators/s31-two-counters`) is not a `KCert`: its unit
is written on the whole pair that holds both counters (the pair with `i` units has the old pair inside), so the
gain sits in the rotating state, not in a slot of a fixed template; removing the reset means refilling the first
counter from a twin kept inside the pair, which is the twin obstruction of Goal B/C in another dress.  Not
encoded.  (2) The three-slot chain `g → Y` with twin `H` is attempted by `d1`–`d3` (hole in function position,
one context each) and is excluded in the classes covered by `cblock_third_slot`, `breed_third_slot` and
`headSy_not_genuine` (hole in argument position; see THE MECHANISM for what each covers).  (3) `wgt = 2` with `src j = drv` is
excluded for every `Visible` checked certificate by `OrbitImage.VarLaw.src_ne_drv` (a mentioned slot with a
hole-keeping context is never copied from the consumed driver), so under `Visible` the only coupling is
`wr' j > rd' j` (`coupledAt_iff`).

CONJECTURE (residue law, not proved).  In a checked phase whose block writes a slot `j` with `wr j = rd j + 1`
and whose template mentions `x j` as a bare item at position `p`: the template item at position `p + 1` is, at
the block end, the residue of the new layer wrapped around the new slot term (`c0 ⋆ W` for `cx j = [·] c0`;
`cx^{rd}[x j] ⋆ W` for a hole in argument position), unless the residue is consumed as a head (a jump: possible
only for a closed residue and only after the driver variable has been deposited into an item, which wraps it
around the residue itself).  Hence, within the covered scope (single phase, `c0 = S S`, one application deep), no checked `KCert` has a phase that writes a bare slot item with a context of
the form `[·] c0` at `wr = rd + 1`.  Evidence: three hand-designed single-phase instances (plus `d4`, the self
case); the three ways a residue can leave the front (merge, jump, absorption by the driver's item), each traced
by hand.  Not covered by the conjecture: slots mentioned only inside compound items; contexts with the hole in
both positions; drivers not at the head and not in the first jumped item; gains of two or more layers
(`wr ≥ rd + 2`, where the new layers are not a single wrap); an open residue `c0` that mentions other slots; a
closed `c0` other than `S S`; holes deeper than one application (e.g. `S ([·] c0)`) and multi-phase certificates,
where a later phase could consume the residue; and templates whose head is neither a variable nor `S` as in `d2`.

NOT CLAIMED.  No construction; nothing about certificates outside the four designs beyond the conjecture;
nothing about universality or any census class.  `trun_none_succ` is a general fact about `trun`.
-/

namespace CoupledDesign
open StallLaw (Tm cl trun tstep thdS targs)
open MultiCounter

/-! ## A general fact: a stopped open run stays stopped -/

theorem trun_none_succ : ∀ (n : Nat) (t : Tm), trun n t = none → trun (n + 1) t = none
  | 0, _, h => by simp [trun] at h
  | n + 1, t, h => by
    simp only [trun] at h ⊢
    by_cases hs : thdS t = true
    · rw [if_pos hs] at h ⊢
      cases ht : tstep t with
      | none => rfl
      | some t' =>
        rw [ht] at h
        exact trun_none_succ n t' h
    · rw [if_neg hs]

theorem trun_none_of_le {n : Nat} {t : Tm} (h : trun n t = none) : ∀ m, n ≤ m → trun m t = none := by
  intro m hm
  induction m with
  | zero => cases Nat.le_zero.1 hm; exact h
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hm with e | l
    · rw [← e]; exact h
    · exact trun_none_succ m t (ih (Nat.lt_succ_iff.1 l))

/-- No block length passes once the run has stopped before `N` steps without meeting the end. -/
theorem no_block_of_stop {s e : Tm} {N : Nat} (hlt : ∀ n, n < N → trun n s ≠ some e) (hN : trun N s = none) :
    ∀ n, trun n s ≠ some e := by
  intro n
  by_cases h : n < N
  · exact hlt n h
  · rw [trun_none_of_le hN n (Nat.le_of_not_lt h)]; exact nofun

/-- The `i`-th spine argument of a term. -/
def item (i : Nat) (t : Tm) : Option Tm := (targs t)[i]?

/-! ## The designs -/

abbrev ap (f a : Tm) : Tm := .app f a
/-- The closed constant of the hole-left context. -/
def c0 : Tm := ap .S .S
/-- The gaining slot's context with the hole in FUNCTION position: `[·] c0`. -/
def CY : Tm := ap (.x 0) c0
/-- The doubling context `[·] (c0 [·])`. -/
def CYd : Tm := ap (.x 0) (ap c0 (.x 0))
/-- Driver context for `d1`, `d3`: `S (S (S (S S) [·]))` — merge, merge-deposit of `g'`, then `S S`. -/
def Cg : Tm := ap .S (ap .S (ap (ap .S (ap .S .S)) (.x 0)))
/-- Driver context for `d2`: `S (S (S S) (S [·]))`. -/
def Cg2 : Tm := ap .S (ap (ap .S (ap .S .S)) (ap .S (.x 0)))
def g : Tm := .x 0
def Y : Tm := .x 1
def H : Tm := .x 2
def Z : Tm := .x 3

/-- `d1`: template `g Y c0 H Z`; slots `g` (driver), `Y` (gains, context `[·] c0`), `H` (twin of `g`). -/
def d1 : KCert where
  ctxs := [Cg, CY, Cg]
  bases := [S, S, S]
  phases := [{ top := ap (ap (ap (ap g Y) c0) H) Z, drv := 0, blockLen := 5, rd := [1, 0, 0], wr := [0, 1, 0],
               zn := Z, push := [], frameLen := 1, cr := [0, 0, 0], src := [2, 1, 2], ex := [1, 0, 0],
               fz := Z, fpush := [] }]
  trLen := 0
  n0 := [1, 0, 1]
  z0 := S

/-- `d2`: the S-headed template `S g Y c0 H Z`. -/
def d2 : KCert where
  ctxs := [Cg2, CY, Cg2]
  bases := [S, S, S]
  phases := [{ top := ap (ap (ap (ap (ap .S g) Y) c0) H) Z, drv := 0, blockLen := 5, rd := [1, 0, 0], wr := [0, 1, 0],
               zn := Z, push := [], frameLen := 1, cr := [0, 0, 0], src := [2, 1, 2], ex := [1, 0, 0],
               fz := Z, fpush := [] }]
  trLen := 0
  n0 := [1, 0, 1]
  z0 := S

/-- `d3`: the doubling context, template `g Y (c0 Y) H Z`. -/
def d3 : KCert where
  ctxs := [Cg, CYd, Cg]
  bases := [S, S, S]
  phases := [{ top := ap (ap (ap (ap g Y) (ap c0 Y)) H) Z, drv := 0, blockLen := 5, rd := [1, 0, 0], wr := [0, 1, 0],
               zn := Z, push := [], frameLen := 1, cr := [0, 0, 0], src := [2, 1, 2], ex := [1, 0, 0],
               fz := Z, fpush := [] }]
  trLen := 0
  n0 := [1, 0, 1]
  z0 := S

/-- `d4`: the self case — `Ex15.c15` asked to write `Y` back with one more layer (`wr = [0, 2]`). -/
def d4 : KCert := { Ex15.c15 with phases := [{ (Ex15.c15.ph 0) with wr := [0, 2] }] }

def p1 : Phase := d1.ph 0
def p2 : Phase := d2.ph 0
def p3 : Phase := d3.ph 0
def p4 : Phase := d4.ph 0

/-- The new slot term of `d1`, `d2`: `Y c0`. -/
def Yp : Tm := ap Y c0
/-- The new slot term of `d3`: `Y (c0 Y)`. -/
def Ypd : Tm := ap Y (ap c0 Y)

/-! ## The kernel facts -/

/-- `check d1 = false`.  This is only the consequence: in `d1` the frame data are placeholders and the frame test
fails too; the reason that matters is `d1_no_block` (no block length passes). -/
theorem check_d1 : check d1 S = false := by decide +kernel
/-- Consequence of `d2_no_block` (the placeholder frame data fail as well). -/
theorem check_d2 : check d2 S = false := by decide +kernel
/-- Consequence of `d3_no_block` (the placeholder frame data fail as well). -/
theorem check_d3 : check d3 S = false := by decide +kernel
/-- Consequence of `d4_no_block`: `d4`'s frame data are `c15`'s and pass, so the block is the failing conjunct. -/
theorem check_d4 : check d4 Ex15.t15 = false := by decide +kernel

/-- `d1`: the write happens at step 1 (`Y` wraps `c0`, residue `c0` in front). -/
theorem d1_write : (trun 1 (d1.blockStart p1)).bind (item 2) = some Yp := by decide +kernel
/-- `d1`: after five steps the head is `g'` and the run stops. -/
theorem d1_stop : trun 6 (d1.blockStart p1) = none := by decide +kernel
/-- `d1`: at the stop (`g'` at the head, so spine indices are template positions minus one), item 0 is the new slot term and item 1 is the residue wrapped around it. -/
theorem d1_item1 : (trun 5 (d1.blockStart p1)).bind (item 0) = some Yp := by decide +kernel
theorem d1_item2 : (trun 5 (d1.blockStart p1)).bind (item 1) = some (ap c0 Yp) := by decide +kernel
/-- `d1`: the template demands the bare `c0` there. -/
theorem d1_end_item2 : item 1 (d1.blockEnd p1) = some c0 := by decide +kernel
/-- `d1`: no block length passes the block test with these data. -/
theorem d1_no_block : ∀ n, trun n (d1.blockStart p1) ≠ some (d1.blockEnd p1) :=
  no_block_of_stop (N := 6) (by decide +kernel) d1_stop

theorem d2_write : (trun 1 (d2.blockStart p2)).bind (item 2) = some Yp := by decide +kernel
theorem d2_stop : trun 7 (d2.blockStart p2) = none := by decide +kernel
/-- `d2`: after five steps the term is `S g' (Y c0) (c0 (Y c0)) …`: S-headed like the template, item 2 wrong. -/
theorem d2_item0 : (trun 5 (d2.blockStart p2)).bind (item 0) = some g := by decide +kernel
theorem d2_item1 : (trun 5 (d2.blockStart p2)).bind (item 1) = some Yp := by decide +kernel
theorem d2_item2 : (trun 5 (d2.blockStart p2)).bind (item 2) = some (ap c0 Yp) := by decide +kernel
theorem d2_end_item2 : item 2 (d2.blockEnd p2) = some c0 := by decide +kernel
theorem d2_no_block : ∀ n, trun n (d2.blockStart p2) ≠ some (d2.blockEnd p2) :=
  no_block_of_stop (N := 7) (by decide +kernel) d2_stop

theorem d3_write : (trun 1 (d3.blockStart p3)).bind (item 2) = some Ypd := by decide +kernel
theorem d3_stop : trun 6 (d3.blockStart p3) = none := by decide +kernel
theorem d3_item1 : (trun 5 (d3.blockStart p3)).bind (item 0) = some Ypd := by decide +kernel
/-- `d3`: item 1 (template position 2) is the OLD second item `c0 Y` wrapped around the new slot term. -/
theorem d3_item2 : (trun 5 (d3.blockStart p3)).bind (item 1) = some (ap (ap c0 Y) Ypd) := by decide +kernel
theorem d3_end_item2 : item 1 (d3.blockEnd p3) = some (ap c0 Ypd) := by decide +kernel
theorem d3_no_block : ∀ n, trun n (d3.blockStart p3) ≠ some (d3.blockEnd p3) :=
  no_block_of_stop (N := 6) (by decide +kernel) d3_stop

/-- `d4`: `c15`'s block ends with the first argument of `g'` at the read depth `S S Y` (frozen), the end asks
`S S (S S Y)`. -/
theorem d4_item1 : (trun 12 (d4.blockStart p4)).bind (item 0) = some (ap (ap .S .S) Y) := by decide +kernel
theorem d4_end_item1 : item 0 (d4.blockEnd p4) = some (ap (ap .S .S) (ap (ap .S .S) Y)) := by decide +kernel
theorem d4_stop : trun 13 (d4.blockStart p4) = none := by decide +kernel
theorem d4_no_block : ∀ n, trun n (d4.blockStart p4) ≠ some (d4.blockEnd p4) :=
  no_block_of_stop (N := 13) (by decide +kernel) d4_stop

/-- `d1`, phase 0 only: every slot occurs in the template and every context has a variable (the `hasVar` half
of `NonDeg`; the full statement is `d1_visible'`). -/
theorem d1_visible : ∀ j, j < d1.k →
    OrbitImage.VarLaw.occ j p1.top = true ∧ OrbitImage.hasVar (d1.cx j) = true := by decide +kernel

/-- The designs are `Visible` (`MultiCounter.KCert.Visible`: every slot occurs in every template and every
context is `NonDeg`), decided on the one phase by `Conserve.visible_of_lt`.  `d4` inherits `c15`'s template and
contexts, so its visibility is `Conserve.visible15`'s. -/
theorem d1_visible' : d1.Visible := Conserve.visible_of_lt d1 (by decide) (by decide)
theorem d2_visible' : d2.Visible := Conserve.visible_of_lt d2 (by decide) (by decide)
theorem d3_visible' : d3.Visible := Conserve.visible_of_lt d3 (by decide) (by decide)
theorem d4_visible' : d4.Visible := Conserve.visible_of_lt d4 (by decide) (by decide)

end CoupledDesign
