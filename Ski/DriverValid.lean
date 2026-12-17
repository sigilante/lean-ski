import Ski.DriverPiece
open Term

/-!
# DriverValid: three side questions that scope the degree theorem (Goal I, side module f)

Three questions from `notes/P3-ORBIT-ALGEBRA.md` (Goal I; the Poet's A4 and the control question).  Everything
under a theorem name is a theorem of Lean; the readings marked [H] are hand arguments.

## 1. Driver validity (A4): a bare `S` in front of the hole

OBSERVED (Step 1 of Goal I, `#eval`): `C1 = S S (S [·]) S` and `C4 = S S (S S (S [·]) S)` on bare template items
end with `x 1` at the head, not `x 0`; with the compound first item `t0 = S S`, `C1` reaches `x 0` after 6 steps.

PROVED.  `bare_front_jumps`: for EVERY hole item `a`, every `n`, every two bare items `x i`, `x j` and every tail,
`S S a S^n (x i) (x j) …` runs exactly `n + 2` steps to `x i (x j) (a S^n (x i) (x j)) …`: the hole item `a` is
never consumed, only wrapped (`n` times by the leading atoms, then by `x i` and `x j`), and the first template
item takes the head.  `C1` (`a = S x0`, `n = 1`, 3 steps) and `C4` (`a = S S (S x0) S`, `n = 0`, 2 steps) are
instances (`c1_bare`, `c4_bare`).

NOT A LAW OF "S FIRST".  The brief's general form ("`S` as the first argument, the hole not in it, hence a
template variable first") is FALSE: `front_S_hole_third` (`S S S [·]`: `x 0` at the head after 2 steps) and
`front_S_compound_third` (`S S (S [·]) (S S S) S`: `x 0` at the head after 6 steps, before any template item).
What the law needs is that the hole item is the SECOND argument and that everything between it and the template
is an atom `S`: [H] an item at index 1 is wrapped at every step and lands at index `|targs y| + 1` of the next
term; under atom steps it stays at index 1 and is never consumed, under a non-atom first item (`S S S` in the
counterexample, `|targs| = 2`) it moves back and later atom steps bring it to the head.

## 1b. Compound rescue

`leading_prefix`: `S S (S x0) S t0 t1 … → S t0 (S x0 S t0) t1 …` in 2 steps for EVERY `t0`; the wrapped hole
item `W = S x0 S t0` sits at index 1 and what happens next is `t0`'s own business.  `arrival_transfer`: if the
generic run of `t0` on `[t1, Z, t2, …]` (`Z` a parameter standing for the wrapped hole) arrives after `m` steps at
the head `H Z` with items `R Z`, for EVERY `Z`, then the block run arrives after `m + 3` steps at `H W'` with
items `R W'`, `W' = W t1`.  `rescue_of_arrival`: when the arrival is at `Z` itself the next step brings `x 0` to
the head (`m + 4` steps) with `t0`, `S t0`, `t1` as the first items and `R W'` behind.  Instances, all generic in
the later template items: `rescue_SS` (`t0 = S S`, 6 steps, head `x 0`, items `S S ; S (S S) ; t1 ; t2 ;
t1 (S x0 S (S S) t1) t2 ; …`), `fail_Sx1` (`t0 = S (S x1)`, 5 steps, head `x 1`), `fail_bare` (`t0 = x i`, 3
steps, head `x i`), `fail_atom` (`t0 = S`, 4 steps, head `t1`), `rescue_B` (`t0 = S (S S) (S S)`, 9 steps,
head `x 0`).  [H] CHARACTERIZATION, on bare (variable) later items `t1, t2, …`: `t0` rescues the leading-`S`
driver iff its generic first arrival (`StallLaw`'s sense: bottom `t0`, first entry `t1`, second entry `Z`) is
entry 2, the wrapped hole.  The restriction matters: `t0 = S` with a compound `t1 = S S` DOES reach `x 0` at the
head at step 7, and not before (checked by `decide` on bare `t2, t3`; not recorded as a theorem here).  A bare
`t0` arrives at the bottom (itself);
an atom `S` hands the head to `t1`; `S (S x1)` arrives at its
own variable; `S S` and `S (S S) (S S)` arrive at `Z`.  The hypothesis "for every `Z`" is the parametric form of a
generic run with a fresh variable (`MultiCounter.trun_subst` turns the variable form into it; that bridge, with
the freshness side conditions, is not written here).  Note that even the rescued block does not reproduce its
template: with `t0 = S S` the items shift (`S (S S)` enters at position 1, `t1` moves to position 2) and the junk
item `t1 (S x0 S (S S) t1) t2` holds the driver's variable and two template items.

## 2. Junk with two slot variables

`twoSlotVars k t`: `t` holds two different slot variables `x i`, `x j`, `i, j < k` (`twoSlotVars_iff`).  The
block end is `ton (subst sw top) push` (`blockEnd_targs`): `push` is NOT substituted and `zn` is what `x k`
becomes, so both may hold anything.  INSTANCES (kernel): `c15`: every one of the 4 push items holds `x 0` and
`x 1` (`Q = x0 (SS x1) W`), `zn = S` holds none.  `c39`: likewise, all 4 push items, `zn = S`.  `ofMulti c21`:
BOTH phases have `zn` with two slot variables (`x1 (x0 x1)`, `Yb (x0 Yb)`) and a push item with two (`S (x0 x1)
(x1 (x0 x1))`, …); the second push item is `x 2 = x k`, no slot variable.  `CBlock.cb`, `CBlockLaw2.cb2`: none.
LAW (trivial, from `occ_itrT_inv`): `bare_slot_single_var`: a bare slot `x l`, `l < k`, is written as
`itrT (cx l) (x l) (wr l)`, which holds no slot variable but `x l`; `bare_slot_no_cross`: so `twoSlotVars` is
false of it.  So a cross item at the block end never stands in a bare-slot position (`bare_slot_no_cross`);
on the instances above it stands in `zn`'s position or in `push` (compound template items are not covered by
the law).  (Agent gI-c states the single-variable law for the whole item list; here only the one-variable
reading of `subst sw (x l)` and the instance facts.)

## 3. Control: the shape lemma under `K` and `I`, and drivers that contain `K`

`kstep_eq_tstep_of_thdS`: on an `S`-headed term the `K` and `I` rules cannot fire, so `kstep = tstep`.
`krun_eq_trun_of_var_end`: a run that `trun` ends at a variable-headed term is the same run under `krun`, for
EVERY step count (`K`-steps cannot occur before the stop, nothing steps after it).  `cblock_two_steps`: the two
steps of the `S (S [·]) S` block isolated (`S (S x0) S T0 L → S x0 T0 (S T0) L → x0 (S T0) (T0 (S T0)) L`).
`cblock_block_K`: `Horn.cblock_block` with `krun` in place of `trun`, the same conclusion; so the shape lemma
is not an artefact of forbidding `K` and `I` in the run.

DRIVERS WITH `K` (kernel, generic in the template items; `trun` stalls at the `K` head, proved for `CK1` only,
`ck1_trun`; `CK2`, `CK4` have no stall fact here):
`CK1 = S (K [·]) S`: `x0 (S t0) t1 t2 …` in 2 `krun` steps: ONE write, NO residue, the template keeps its
length (`ck1_block`).  `CK2 = K (S [·])`: `x0 t2 (t1 t2) t3 …`: `t0` deleted, position 0 a copy of `t2`,
position 1 the cross `t1 t2` (`ck2_block`).  `CK4 = S (S (K [·]) S) S`: `x0 (S t0) (S t0) t1 …` in 3 steps:
TWO positions written, both with `S t0` (`ck4_block`); its `S`-twin `C3 = S (S (S [·]) S) S` gives
`x0 (S t0) (t0 (S t0)) (S t0) t1 …` (`c3_block`): the same two writes of `S t0` plus the RESIDUE `t0 (S t0)`
between them.  [H] READING: the count of written POSITIONS (not written slots: `BlockShape` counts `c3` as one written slot) does not separate `S` from `K` (`C3` writes two
positions under `S` as well); what `K` buys is DELETION.  Under `S` every step wraps the item at index 1 around
the item at index 2 (`b c`), so a block that writes `S t0` also leaves the residue `t0 (S t0)` (or deletes nothing
and shifts the template); under `K` the residue is removed (`CK1`: the clean increment with no junk; `CK4`: the
second copy replaces the residue).  Written items in both worlds hold the variables of the consumed items;
`CK2` shows the cross `t1 t2` in a slot position under `K`, as `C5 = S (S S) (S [·])` does under `S` in the GENERIC run (where the block test then fails: `CrossItem.c5_bare_fails`, `no_cross_at_slot`; Goal I
notes).  So the one-write law as "one written position" is not `S`-specific; its `S`-specific content is
"one write AND its residue, nothing deleted", the residue being what non-deletion forces.  Nothing about
universality.
-/

namespace DriverValid
open StallLaw (Tm cl trun tstep thdS ton thd targs thd_ton targs_ton)
open MultiCounter
open OrbitImage.VarLaw (occ occ_app occ_itrT_inv)
open OrbitImage.OrbitCouple (sr sw tvh thdS_ton thdS_of_tvh trun_add)
open OrbitImage.KControl (kstep krun kstep_app kstep_ton krun_of_trun kstep_none_of_tvh tvh_ton)
open RoundCert (subst fill)
local infixl:100 " ⋆ " => Tm.app

/-! ## 1. Bare front jumps -/

/-- `n` atoms `S`, the leading atoms of a driver's spine. -/
def ess (n : Nat) : List Tm := List.replicate n .S

/-- One leading atom is absorbed by the hole item: `S S a S … → S S (a S) …`, one step, for every `a`. -/
theorem absorb_S (a : Tm) (L : List Tm) :
    tstep (ton (.S ⋆ .S ⋆ a) (.S :: L)) = some (ton (.S ⋆ .S ⋆ (a ⋆ .S)) L) :=
  FirstArrival.tstep_ton L rfl

/-- Two atom steps hand the head to the first template item:
`S S a (x i) (x j) → S (x i) (a (x i)) (x j) → x i (x j) (a (x i) (x j))`, for every `a`. -/
theorem jump_two (a : Tm) (i j : Nat) (L : List Tm) :
    trun 2 (ton (.S ⋆ .S ⋆ a) (.x i :: .x j :: L)) = some (ton (.x i ⋆ .x j ⋆ (a ⋆ .x i ⋆ .x j)) L) := by
  have s1 : tstep (ton (.S ⋆ .S ⋆ a) (.x i :: .x j :: L)) =
      some (ton (.S ⋆ .x i ⋆ (a ⋆ .x i)) (.x j :: L)) := FirstArrival.tstep_ton (.x j :: L) rfl
  have s2 : tstep (ton (.S ⋆ .x i ⋆ (a ⋆ .x i)) (.x j :: L)) =
      some (ton (.x i ⋆ .x j ⋆ (a ⋆ .x i ⋆ .x j)) L) := FirstArrival.tstep_ton L rfl
  have h1 : thdS (ton (.S ⋆ .S ⋆ a) (.x i :: .x j :: L)) = true := by rw [thdS_ton]; rfl
  have h2 : thdS (ton (.S ⋆ .x i ⋆ (a ⋆ .x i)) (.x j :: L)) = true := by rw [thdS_ton]; rfl
  simp only [trun, h1, s1, h2, s2, if_true, Option.bind_some]

/-- **Bare front jumps.**  The spine `S S a S^n` (atom `S` first, the hole item `a` second, `n` further atoms)
on bare template items `x i, x j, …` runs exactly `n + 2` steps to the head `x i`, with `a` wrapped and never
consumed: `x i (x j) (a S^n (x i) (x j)) …`.  Whatever `a` holds (in particular the hole `x 0`), the first
template item takes the head. -/
theorem bare_front_jumps (a : Tm) (i j : Nat) (L : List Tm) : ∀ n : Nat,
    trun (n + 2) (ton (.S ⋆ .S ⋆ a) (ess n ++ .x i :: .x j :: L)) =
      some (ton (.x i ⋆ .x j ⋆ (ton a (ess n) ⋆ .x i ⋆ .x j)) L)
  | 0 => jump_two a i j L
  | n + 1 => by
    have h1 : thdS (ton (.S ⋆ .S ⋆ a) (.S :: (ess n ++ .x i :: .x j :: L))) = true := by rw [thdS_ton]; rfl
    show (if thdS (ton (.S ⋆ .S ⋆ a) (.S :: (ess n ++ .x i :: .x j :: L))) then
        (tstep (ton (.S ⋆ .S ⋆ a) (.S :: (ess n ++ .x i :: .x j :: L)))).bind (trun (n + 2)) else none) = _
    rw [if_pos h1, absorb_S, Option.bind_some, bare_front_jumps (a ⋆ .S) i j L n]
    rfl

/-- `C1 = S S (S [·]) S` on bare items: 3 steps, head `x 1` (`a = S x0`, `n = 1`). -/
theorem c1_bare : trun 3 (ton (.S ⋆ .S ⋆ (.S ⋆ .x 0) ⋆ .S) [.x 1, .x 2, .x 3, .x 4]) =
    some (.x 1 ⋆ .x 2 ⋆ (.S ⋆ .x 0 ⋆ .S ⋆ .x 1 ⋆ .x 2) ⋆ .x 3 ⋆ .x 4) :=
  bare_front_jumps (.S ⋆ .x 0) 1 2 [.x 3, .x 4] 1

/-- `C4 = S S (S S (S [·]) S)` on bare items: 2 steps, head `x 1` (`a = S S (S x0) S`, `n = 0`). -/
theorem c4_bare : trun 2 (ton (.S ⋆ .S ⋆ (.S ⋆ .S ⋆ (.S ⋆ .x 0) ⋆ .S)) [.x 1, .x 2, .x 3, .x 4]) =
    some (.x 1 ⋆ .x 2 ⋆ (.S ⋆ .S ⋆ (.S ⋆ .x 0) ⋆ .S ⋆ .x 1 ⋆ .x 2) ⋆ .x 3 ⋆ .x 4) :=
  bare_front_jumps (.S ⋆ .S ⋆ (.S ⋆ .x 0) ⋆ .S) 1 2 [.x 3, .x 4] 0

/-- NOT a law of "`S` first": with the hole item THIRD, `S S S [·]` brings `x 0` to the head in 2 steps. -/
theorem front_S_hole_third : trun 2 (ton (.S ⋆ .S ⋆ .S ⋆ .x 0) [.x 1, .x 2, .x 3, .x 4]) =
    some (.x 0 ⋆ .x 1 ⋆ (.S ⋆ .x 0 ⋆ .x 1) ⋆ .x 2 ⋆ .x 3 ⋆ .x 4) := by decide

/-- NOT a law of "`S` first, hole second" either: a compound closed item after the hole item,
`S S (S [·]) (S S S) S`, brings `x 0` to the head in 6 steps, before any template item. -/
theorem front_S_compound_third :
    (trun 6 (ton (.S ⋆ .S ⋆ (.S ⋆ .x 0) ⋆ (.S ⋆ .S ⋆ .S) ⋆ .S) [.x 1, .x 2, .x 3, .x 4])).map thd =
      some (.x 0) := by decide

/-! ## 1b. Compound rescue -/

/-- The leading-`S` driver `C1 = S S (S [·]) S`. -/
def C1 : Tm := .S ⋆ .S ⋆ (.S ⋆ .x 0) ⋆ .S

/-- The wrapped hole item after the two leading steps. -/
def W (t0 : Tm) : Tm := .S ⋆ .x 0 ⋆ .S ⋆ t0

/-- `C1` absorbs its two leading atoms in two steps for EVERY first template item:
`S S (S x0) S t0 t1 … → S S (S x0 S) t0 t1 … → S t0 (S x0 S t0) t1 …`. -/
theorem leading_prefix (t0 : Tm) (L : List Tm) :
    trun 2 (ton C1 (t0 :: L)) = some (ton (.S ⋆ t0 ⋆ W t0) L) := by
  have s1 : tstep (ton C1 (t0 :: L)) = some (ton (.S ⋆ .S ⋆ (.S ⋆ .x 0 ⋆ .S)) (t0 :: L)) :=
    FirstArrival.tstep_ton (t0 :: L) rfl
  have s2 : tstep (ton (.S ⋆ .S ⋆ (.S ⋆ .x 0 ⋆ .S)) (t0 :: L)) = some (ton (.S ⋆ t0 ⋆ W t0) L) :=
    FirstArrival.tstep_ton L rfl
  have h1 : thdS (ton C1 (t0 :: L)) = true := by rw [thdS_ton]; rfl
  have h2 : thdS (ton (.S ⋆ .S ⋆ (.S ⋆ .x 0 ⋆ .S)) (t0 :: L)) = true := by rw [thdS_ton]; rfl
  simp only [trun, h1, s1, h2, s2, if_true, Option.bind_some]

/-- The third step consumes `t0`: `S t0 W t1 L → t0 t1 (W t1) L`. -/
theorem consume_t0 (t0 t1 : Tm) (L : List Tm) :
    trun 1 (ton (.S ⋆ t0 ⋆ W t0) (t1 :: L)) = some (ton t0 (t1 :: (W t0 ⋆ t1) :: L)) := by
  have s : tstep (ton (.S ⋆ t0 ⋆ W t0) (t1 :: L)) = some (ton t0 (t1 :: (W t0 ⋆ t1) :: L)) :=
    FirstArrival.tstep_ton L rfl
  have h : thdS (ton (.S ⋆ t0 ⋆ W t0) (t1 :: L)) = true := by rw [thdS_ton]; rfl
  simp only [trun, h, s, if_true, Option.bind_some]

/-- **Arrival transfer.**  If `t0` on `[t1, Z, …]` arrives after `m` steps at the head `H Z` with items `R Z`
for every `Z` (the parametric form of a generic run, `Z` standing for the wrapped hole item), then the block
of `C1` on `t0 :: t1 :: L` arrives after `m + 3` steps at `H (W t0 t1)` with items `R (W t0 t1)`. -/
theorem arrival_transfer {t0 t1 : Tm} {L : List Tm} {m : Nat} {H : Tm → Tm} {R : Tm → List Tm}
    (hgen : ∀ Z, trun m (ton t0 (t1 :: Z :: L)) = some (ton (H Z) (R Z))) :
    trun (m + 3) (ton C1 (t0 :: t1 :: L)) = some (ton (H (W t0 ⋆ t1)) (R (W t0 ⋆ t1))) := by
  rw [show m + 3 = 2 + 1 + m by omega, trun_add, trun_add, leading_prefix, Option.bind_some, consume_t0,
    Option.bind_some, hgen]

/-- **Rescue.**  If the generic arrival of `t0` is at `Z` itself, the wrapped hole is consumed next and `x 0`
takes the head after `m + 4` steps, with `t0`, `S t0`, `t1` as the first items. -/
theorem rescue_of_arrival {t0 t1 : Tm} {L : List Tm} {m : Nat} {R : Tm → List Tm}
    (hgen : ∀ Z, trun m (ton t0 (t1 :: Z :: L)) = some (ton Z (R Z))) :
    trun (m + 4) (ton C1 (t0 :: t1 :: L)) = some (ton (.x 0 ⋆ t0 ⋆ (.S ⋆ t0) ⋆ t1) (R (W t0 ⋆ t1))) := by
  have h := arrival_transfer (H := fun Z => Z) hgen
  rw [show m + 4 = m + 3 + 1 by omega, trun_add, h, Option.bind_some]
  have s : tstep (ton (W t0 ⋆ t1) (R (W t0 ⋆ t1))) = some (ton (.x 0 ⋆ t0 ⋆ (.S ⋆ t0) ⋆ t1) (R (W t0 ⋆ t1))) :=
    FirstArrival.tstep_ton _ rfl
  have hs : thdS (ton (W t0 ⋆ t1) (R (W t0 ⋆ t1))) = true := by rw [thdS_ton]; rfl
  simp only [trun, hs, s, if_true, Option.bind_some]

/-- The generic arrival of `t0 = S S`: `S S t1 Z t2 → S Z (t1 Z) t2 → Z t2 (t1 Z t2)`, at `Z` in 2 steps. -/
theorem arrival_SS (t1 t2 : Tm) (L : List Tm) (Z : Tm) :
    trun 2 (ton (.S ⋆ .S) (t1 :: Z :: t2 :: L)) = some (ton Z (t2 :: (t1 ⋆ Z ⋆ t2) :: L)) := by
  have s1 : tstep (ton (.S ⋆ .S) (t1 :: Z :: t2 :: L)) = some (ton (.S ⋆ Z ⋆ (t1 ⋆ Z)) (t2 :: L)) :=
    FirstArrival.tstep_ton (t2 :: L) rfl
  have s2 : tstep (ton (.S ⋆ Z ⋆ (t1 ⋆ Z)) (t2 :: L)) = some (ton Z (t2 :: (t1 ⋆ Z ⋆ t2) :: L)) :=
    FirstArrival.tstep_ton L rfl
  have h1 : thdS (ton (.S ⋆ .S) (t1 :: Z :: t2 :: L)) = true := by rw [thdS_ton]; rfl
  have h2 : thdS (ton (.S ⋆ Z ⋆ (t1 ⋆ Z)) (t2 :: L)) = true := by rw [thdS_ton]; rfl
  simp only [trun, h1, s1, h2, s2, if_true, Option.bind_some]

/-- **`S S` rescues the leading-`S` driver**: `C1` on `S S :: t1 :: t2 :: L` reaches `x 0` at the head after 6
steps, with items `S S ; S (S S) ; t1 ; t2 ; t1 (S x0 S (S S) t1) t2 ; L…`, for all `t1`, `t2`, `L`. -/
theorem rescue_SS (t1 t2 : Tm) (L : List Tm) :
    trun 6 (ton C1 ((.S ⋆ .S) :: t1 :: t2 :: L)) =
      some (ton (.x 0 ⋆ (.S ⋆ .S) ⋆ (.S ⋆ (.S ⋆ .S)) ⋆ t1) (t2 :: (t1 ⋆ (W (.S ⋆ .S) ⋆ t1) ⋆ t2) :: L)) :=
  rescue_of_arrival (R := fun Z => t2 :: (t1 ⋆ Z ⋆ t2) :: L) (arrival_SS t1 t2 L)

/-- The generic arrival of `t0 = S (S x1)`: at its own variable `x 1` in 2 steps. -/
theorem arrival_Sx1 (t1 t2 : Tm) (L : List Tm) (Z : Tm) :
    trun 2 (ton (.S ⋆ (.S ⋆ .x 1)) (t1 :: Z :: t2 :: L)) =
      some (ton (.x 1) ((t1 ⋆ Z) :: (Z ⋆ (t1 ⋆ Z)) :: t2 :: L)) := by
  have s1 : tstep (ton (.S ⋆ (.S ⋆ .x 1)) (t1 :: Z :: t2 :: L)) =
      some (ton (.S ⋆ .x 1 ⋆ Z ⋆ (t1 ⋆ Z)) (t2 :: L)) := FirstArrival.tstep_ton (t2 :: L) rfl
  have s2 : tstep (ton (.S ⋆ .x 1 ⋆ Z ⋆ (t1 ⋆ Z)) (t2 :: L)) =
      some (ton (.x 1) ((t1 ⋆ Z) :: (Z ⋆ (t1 ⋆ Z)) :: t2 :: L)) := FirstArrival.tstep_ton (t2 :: L) rfl
  have h1 : thdS (ton (.S ⋆ (.S ⋆ .x 1)) (t1 :: Z :: t2 :: L)) = true := by rw [thdS_ton]; rfl
  have h2 : thdS (ton (.S ⋆ .x 1 ⋆ Z ⋆ (t1 ⋆ Z)) (t2 :: L)) = true := by rw [thdS_ton]; rfl
  simp only [trun, h1, s1, h2, s2, if_true, Option.bind_some]

/-- **`S (S x1)` does not rescue**: 5 steps to the head `x 1`, `t0`'s own variable. -/
theorem fail_Sx1 (t1 t2 : Tm) (L : List Tm) :
    trun 5 (ton C1 ((.S ⋆ (.S ⋆ .x 1)) :: t1 :: t2 :: L)) =
      some (ton (.x 1) ((t1 ⋆ (W (.S ⋆ (.S ⋆ .x 1)) ⋆ t1)) ::
        ((W (.S ⋆ (.S ⋆ .x 1)) ⋆ t1) ⋆ (t1 ⋆ (W (.S ⋆ (.S ⋆ .x 1)) ⋆ t1))) :: t2 :: L)) :=
  arrival_transfer (H := fun _ => .x 1) (R := fun Z => (t1 ⋆ Z) :: (Z ⋆ (t1 ⋆ Z)) :: t2 :: L)
    (arrival_Sx1 t1 t2 L)

/-- **A bare `t0 = x i` does not rescue**: it arrives at itself (`m = 0`), 3 steps to the head `x i`. -/
theorem fail_bare (i : Nat) (t1 : Tm) (L : List Tm) :
    trun 3 (ton C1 (.x i :: t1 :: L)) = some (ton (.x i) (t1 :: (W (.x i) ⋆ t1) :: L)) :=
  arrival_transfer (m := 0) (H := fun _ => .x i) (R := fun Z => t1 :: Z :: L) (fun _ => rfl)

/-- **The atom `t0 = S` does not rescue when `t1` is variable-headed**: `S t1 Z t2 → t1 t2 (Z t2)`, 4 steps to the
head `t1` (a compound `t1`, e.g. `S S`, may still bring `x 0` to the head later). -/
theorem fail_atom (t1 t2 : Tm) (L : List Tm) :
    trun 4 (ton C1 (.S :: t1 :: t2 :: L)) = some (ton t1 (t2 :: (W .S ⋆ t1 ⋆ t2) :: L)) :=
  arrival_transfer (m := 1) (H := fun _ => t1) (R := fun Z => t2 :: (Z ⋆ t2) :: L) (fun Z => by
    have s : tstep (ton .S (t1 :: Z :: t2 :: L)) = some (ton t1 (t2 :: (Z ⋆ t2) :: L)) :=
      FirstArrival.tstep_ton L rfl
    have h : thdS (ton .S (t1 :: Z :: t2 :: L)) = true := by rw [thdS_ton]; rfl
    simp only [trun, h, s, if_true, Option.bind_some])

/-- The generic arrival of `t0 = B = S (S S) (S S)` (`Ex15.B`): at `Z` in 5 steps. -/
theorem arrival_B (t1 t2 : Tm) (L : List Tm) (Z : Tm) :
    trun 5 (ton (.S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ .S)) (t1 :: Z :: t2 :: L)) =
      some (ton Z ((t1 ⋆ (.S ⋆ .S ⋆ t1) ⋆ Z) :: (t1 ⋆ Z ⋆ (t1 ⋆ (.S ⋆ .S ⋆ t1) ⋆ Z)) :: t2 :: L)) := by
  have s1 : tstep (ton (.S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ .S)) (t1 :: Z :: t2 :: L)) =
      some (ton (.S ⋆ .S ⋆ t1 ⋆ (.S ⋆ .S ⋆ t1)) (Z :: t2 :: L)) := FirstArrival.tstep_ton (Z :: t2 :: L) rfl
  have s2 : tstep (ton (.S ⋆ .S ⋆ t1 ⋆ (.S ⋆ .S ⋆ t1)) (Z :: t2 :: L)) =
      some (ton (.S ⋆ (.S ⋆ .S ⋆ t1) ⋆ (t1 ⋆ (.S ⋆ .S ⋆ t1))) (Z :: t2 :: L)) :=
    FirstArrival.tstep_ton (Z :: t2 :: L) rfl
  have s3 : tstep (ton (.S ⋆ (.S ⋆ .S ⋆ t1) ⋆ (t1 ⋆ (.S ⋆ .S ⋆ t1))) (Z :: t2 :: L)) =
      some (ton (.S ⋆ .S ⋆ t1 ⋆ Z ⋆ (t1 ⋆ (.S ⋆ .S ⋆ t1) ⋆ Z)) (t2 :: L)) := FirstArrival.tstep_ton (t2 :: L) rfl
  have s4 : tstep (ton (.S ⋆ .S ⋆ t1 ⋆ Z ⋆ (t1 ⋆ (.S ⋆ .S ⋆ t1) ⋆ Z)) (t2 :: L)) =
      some (ton (.S ⋆ Z ⋆ (t1 ⋆ Z) ⋆ (t1 ⋆ (.S ⋆ .S ⋆ t1) ⋆ Z)) (t2 :: L)) := FirstArrival.tstep_ton (t2 :: L) rfl
  have s5 : tstep (ton (.S ⋆ Z ⋆ (t1 ⋆ Z) ⋆ (t1 ⋆ (.S ⋆ .S ⋆ t1) ⋆ Z)) (t2 :: L)) =
      some (ton Z ((t1 ⋆ (.S ⋆ .S ⋆ t1) ⋆ Z) :: (t1 ⋆ Z ⋆ (t1 ⋆ (.S ⋆ .S ⋆ t1) ⋆ Z)) :: t2 :: L)) :=
    FirstArrival.tstep_ton (t2 :: L) rfl
  have h1 : thdS (ton (.S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ .S)) (t1 :: Z :: t2 :: L)) = true := by rw [thdS_ton]; rfl
  have h2 : thdS (ton (.S ⋆ .S ⋆ t1 ⋆ (.S ⋆ .S ⋆ t1)) (Z :: t2 :: L)) = true := by rw [thdS_ton]; rfl
  have h3 : thdS (ton (.S ⋆ (.S ⋆ .S ⋆ t1) ⋆ (t1 ⋆ (.S ⋆ .S ⋆ t1))) (Z :: t2 :: L)) = true := by
    rw [thdS_ton]; rfl
  have h4 : thdS (ton (.S ⋆ .S ⋆ t1 ⋆ Z ⋆ (t1 ⋆ (.S ⋆ .S ⋆ t1) ⋆ Z)) (t2 :: L)) = true := by rw [thdS_ton]; rfl
  have h5 : thdS (ton (.S ⋆ Z ⋆ (t1 ⋆ Z) ⋆ (t1 ⋆ (.S ⋆ .S ⋆ t1) ⋆ Z)) (t2 :: L)) = true := by rw [thdS_ton]; rfl
  simp only [trun, h1, s1, h2, s2, h3, s3, h4, s4, h5, s5, if_true, Option.bind_some]

/-- **`B = S (S S) (S S)` rescues**: 9 steps to the head `x 0`. -/
theorem rescue_B (t1 t2 : Tm) (L : List Tm) :
    (trun 9 (ton C1 ((.S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ .S)) :: t1 :: t2 :: L))).map thd = some (.x 0) := by
  rw [rescue_of_arrival (R := fun Z => (t1 ⋆ (.S ⋆ .S ⋆ t1) ⋆ Z) :: (t1 ⋆ Z ⋆ (t1 ⋆ (.S ⋆ .S ⋆ t1) ⋆ Z)) :: t2 :: L)
    (arrival_B t1 t2 L)]
  simp only [Option.map_some, thd_ton]; rfl

/-! ## 2. Junk with two slot variables -/

/-- `t` holds two different slot variables `x i`, `x j` with `i, j < k`. -/
def twoSlotVars (k : Nat) (t : Tm) : Bool :=
  (List.range k).any fun i => (List.range k).any fun j => decide (i ≠ j) && occ i t && occ j t

theorem twoSlotVars_iff (k : Nat) (t : Tm) :
    twoSlotVars k t = true ↔ ∃ i j, i < k ∧ j < k ∧ i ≠ j ∧ occ i t = true ∧ occ j t = true := by
  simp only [twoSlotVars, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, j, hj, ⟨hij, hoi⟩, hoj⟩; exact ⟨i, j, hi, hj, hij, hoi, hoj⟩
  · rintro ⟨i, j, hi, hj, hij, hoi, hoj⟩; exact ⟨i, hi, j, hj, ⟨hij, hoi⟩, hoj⟩

/-- The items of a block end: the substituted template's items, then `push` (unsubstituted). -/
theorem blockEnd_targs (c : KCert) (p : Phase) :
    targs (c.blockEnd p) = targs (subst (sw c p) p.top) ++ p.push := targs_ton _ _

/-- A bare slot `x l`, `l < k`, is written as `itrT (cx l) (x l) (wr l)`, which holds no variable but `x l`. -/
theorem bare_slot_single_var (c : KCert) (p : Phase) {l : Nat} (hl : l < c.k) (i : Nat)
    (h : occ i (subst (sw c p) (.x l)) = true) : i = l := by
  have e : subst (sw c p) (.x l) = MultiCert.itrT (c.cx l) (.x l) (p.wrAt l) := by
    show sw c p l = _; simp only [sw, subK, if_pos hl]
  rw [e] at h
  have := occ_itrT_inv _ _ _ _ h
  simp only [occ, decide_eq_true_eq] at this; exact this.symm

/-- A cross item never stands in a bare-slot position of a block end. -/
theorem bare_slot_no_cross (c : KCert) (p : Phase) {l : Nat} (hl : l < c.k) :
    twoSlotVars c.k (subst (sw c p) (.x l)) = false := by
  cases h : twoSlotVars c.k (subst (sw c p) (.x l)) with
  | false => rfl
  | true =>
    obtain ⟨i, j, -, -, hij, hi, hj⟩ := (twoSlotVars_iff _ _).1 h
    exact absurd ((bare_slot_single_var c p hl i hi).trans (bare_slot_single_var c p hl j hj).symm) hij

/-- `c15`: all four push items hold both slot variables (`Q = x0 (SS x1) W`); `zn = S` holds none. -/
theorem c15_cross : (Ex15.c15.ph 0).push.map (twoSlotVars Ex15.c15.k) = [true, true, true, true] ∧
    twoSlotVars Ex15.c15.k (Ex15.c15.ph 0).zn = false := by decide

/-- `c39`: all four push items hold both slot variables; `zn = S` holds none. -/
theorem c39_cross : (Ex39.c39.ph 0).push.map (twoSlotVars Ex39.c39.k) = [true, true, true, true] ∧
    twoSlotVars Ex39.c39.k (Ex39.c39.ph 0).zn = false := by decide

/-- `ofMulti c21`, both phases: `zn` holds both slot variables, the first push item does, the second (`x 2 = x k`)
holds no slot variable. -/
theorem c21_cross :
    twoSlotVars (ofMulti Ex21.c21).k ((ofMulti Ex21.c21).ph 0).zn = true ∧
    ((ofMulti Ex21.c21).ph 0).push.map (twoSlotVars (ofMulti Ex21.c21).k) = [true, false] ∧
    twoSlotVars (ofMulti Ex21.c21).k ((ofMulti Ex21.c21).ph 1).zn = true ∧
    ((ofMulti Ex21.c21).ph 1).push.map (twoSlotVars (ofMulti Ex21.c21).k) = [true, false] := by decide

/-- `CBlock.cb` and `CBlockLaw2.cb2`: no `zn` or push item holds two slot variables. -/
theorem cb_cross : twoSlotVars OrbitImage.CBlock.cb.k OrbitImage.CBlock.phA.zn = false ∧
    OrbitImage.CBlock.phA.push.map (twoSlotVars OrbitImage.CBlock.cb.k) = [false] ∧
    twoSlotVars Dilemma.cb2.k Dilemma.phB.zn = false ∧
    Dilemma.phB.push.map (twoSlotVars Dilemma.cb2.k) = [false] := by decide

/-! ## 3. Control: `K` and `I` -/

/-- On an `S`-headed term the `K` and `I` rules cannot fire: `kstep = tstep`. -/
theorem kstep_eq_tstep_of_thdS : ∀ {t : Tm}, thdS t = true → kstep t = tstep t
  | .S, _ => rfl
  | .K, h | .I, h | .x _, h => by cases h
  | .app f a, h => by
    have h' : thdS f = true := h
    have ih := kstep_eq_tstep_of_thdS h'
    rw [kstep_app, MultiCounter.tstep_app, ih]
    cases tstep f with
    | some f' => rfl
    | none =>
      match f, h' with
      | .S, _ => rfl
      | .app .S _, _ => rfl
      | .app (.app .S _) _, _ => rfl
      | .app (.app (.app _ _) _) _, _ => rfl
      | .app (.app .K _) _, _ => rfl
      | .app (.app .I _) _, _ => rfl
      | .app (.app (.x _) _) _, _ => rfl
      | .app .K _, h | .app .I _, h | .app (.x _) _, h => cases h
      | .K, h | .I, h | .x _, h => cases h

/-- **A run that `trun` ends at a variable is the same run under `krun`, for every step count.**  Before the
stop every term is `S`-headed (no `K`, `I` rule fires); at the stop nothing fires.  So a `K`-run from the same
start can do nothing else. -/
theorem krun_eq_trun_of_var_end : ∀ {m : Nat} {t u : Tm}, trun m t = some u → tvh u = true →
    ∀ n, krun n t = trun n t
  | 0, t, u, h, hu, n => by
    have e : t = u := by simpa [trun] using h
    subst e
    cases n with
    | zero => rfl
    | succ n =>
      show (kstep t).bind (krun n) = (if thdS t then (tstep t).bind (trun n) else none)
      rw [kstep_none_of_tvh hu, thdS_of_tvh hu]; rfl
  | m + 1, t, u, h, hu, n => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        cases n with
        | zero => rfl
        | succ n =>
          show (kstep t).bind (krun n) = (if thdS t then (tstep t).bind (trun n) else none)
          rw [kstep_eq_tstep_of_thdS hs, h1, hs, if_pos rfl, Option.bind_some, Option.bind_some]
          exact krun_eq_trun_of_var_end h hu n

/-- The two steps of the `S (S [·]) S` block, isolated: `S (S x0) S T0 L → S x0 T0 (S T0) L →
x0 (S T0) (T0 (S T0)) L`. -/
theorem cblock_two_steps (T0 : Tm) (L : List Tm) :
    trun 2 (ton (.S ⋆ (.S ⋆ .x 0) ⋆ .S ⋆ T0) L) = some (ton (.x 0 ⋆ (.S ⋆ T0) ⋆ (T0 ⋆ (.S ⋆ T0))) L) := by
  have st1 : tstep (ton (.S ⋆ (.S ⋆ .x 0) ⋆ .S ⋆ T0) L) = some (ton (.S ⋆ .x 0 ⋆ T0 ⋆ (.S ⋆ T0)) L) :=
    FirstArrival.tstep_ton L rfl
  have st2 : tstep (ton (.S ⋆ .x 0 ⋆ T0 ⋆ (.S ⋆ T0)) L) = some (ton (.x 0 ⋆ (.S ⋆ T0) ⋆ (T0 ⋆ (.S ⋆ T0))) L) :=
    FirstArrival.tstep_ton L rfl
  have hs1 : thdS (ton (.S ⋆ (.S ⋆ .x 0) ⋆ .S ⋆ T0) L) = true := by rw [thdS_ton]; rfl
  have hs2 : thdS (ton (.S ⋆ .x 0 ⋆ T0 ⋆ (.S ⋆ T0)) L) = true := by rw [thdS_ton]; rfl
  simp only [trun, hs1, st1, hs2, st2, if_true, Option.bind_some]

/-- **`Horn.cblock_block` under `krun`** (the `K`, `I` rules admitted): the same conclusion.  The `S`-run of
the block stops at `x 0` after two steps, and by `krun_eq_trun_of_var_end` the `K`-run is that run. -/
theorem cblock_block_K (c : KCert) (p : Phase) {t0 t1 : Tm} {post : List Tm}
    (htop : p.top = ton (.x 0 ⋆ t0) (t1 :: post)) (hk : 0 < c.k)
    (hcx : ∀ u, fill (c.cx 0) u = .S ⋆ (.S ⋆ u) ⋆ .S) (hr0 : p.rdAt 0 = 1) (hw0 : p.wrAt 0 = 0)
    (hb : krun p.blockLen (c.blockStart p) = some (c.blockEnd p)) :
    p.blockLen = 2 ∧ subst (sw c p) t0 = .S ⋆ subst (sr c p) t0 ∧
      subst (sw c p) t1 = subst (sr c p) t0 ⋆ (.S ⋆ subst (sr c p) t0) := by
  apply Dilemma.cblock_block c p htop hk hcx hr0 hw0
  have a0 : sr c p 0 = .S ⋆ (.S ⋆ .x 0) ⋆ .S := by
    simp only [sr, subK, if_pos hk, hr0]; exact hcx _
  have es : c.blockStart p =
      ton (.S ⋆ (.S ⋆ .x 0) ⋆ .S ⋆ subst (sr c p) t0) ((t1 :: post).map (subst (sr c p))) := by
    show subst (sr c p) p.top = _
    rw [htop, MultiCounter.subst_ton]
    show ton (Tm.app (sr c p 0) (subst (sr c p) t0)) _ = _
    rw [a0]
  have h2 := cblock_two_steps (subst (sr c p) t0) ((t1 :: post).map (subst (sr c p)))
  rw [← es] at h2
  have hv : tvh (ton (.x 0 ⋆ (.S ⋆ subst (sr c p) t0) ⋆ (subst (sr c p) t0 ⋆ (.S ⋆ subst (sr c p) t0)))
      ((t1 :: post).map (subst (sr c p)))) = true := by rw [tvh_ton]; rfl
  rw [← krun_eq_trun_of_var_end h2 hv]; exact hb

/-! ### Drivers that contain `K` -/

/-- `CK1 = S (K [·]) S`. -/
def CK1 : Tm := .S ⋆ (.K ⋆ .x 0) ⋆ .S
/-- `CK2 = K (S [·])`. -/
def CK2 : Tm := .K ⋆ (.S ⋆ .x 0)
/-- `CK4 = S (S (K [·]) S) S`, the `K`-twin of `C3 = S (S (S [·]) S) S`. -/
def CK4 : Tm := .S ⋆ (.S ⋆ (.K ⋆ .x 0) ⋆ .S) ⋆ .S
/-- `C3 = S (S (S [·]) S) S`. -/
def C3 : Tm := .S ⋆ (.S ⋆ (.S ⋆ .x 0) ⋆ .S) ⋆ .S

/-- `CK1`: `S (K x0) S t0 L → K x0 t0 (S t0) L → x0 (S t0) L`: one write, no residue, the template keeps its
length. -/
theorem ck1_block (t0 : Tm) (L : List Tm) : krun 2 (ton CK1 (t0 :: L)) = some (ton (.x 0 ⋆ (.S ⋆ t0)) L) := by
  have s1 : kstep (ton CK1 (t0 :: L)) = some (ton (.K ⋆ .x 0 ⋆ t0 ⋆ (.S ⋆ t0)) L) := kstep_ton rfl L
  have s2 : kstep (ton (.K ⋆ .x 0 ⋆ t0 ⋆ (.S ⋆ t0)) L) = some (ton (.x 0 ⋆ (.S ⋆ t0)) L) := kstep_ton rfl L
  show (kstep _).bind (krun 1) = _
  rw [s1, Option.bind_some]
  show (kstep _).bind (krun 0) = _
  rw [s2]; rfl

/-- `trun` stalls on `CK1` at the `K` head after one step. -/
theorem ck1_trun : trun 1 (ton CK1 [.x 1, .x 2, .x 3, .x 4]) =
      some (.K ⋆ .x 0 ⋆ .x 1 ⋆ (.S ⋆ .x 1) ⋆ .x 2 ⋆ .x 3 ⋆ .x 4) ∧
    trun 2 (ton CK1 [.x 1, .x 2, .x 3, .x 4]) = none := by decide

/-- `CK2`: `K (S x0) t0 t1 t2 L → S x0 t1 t2 L → x0 t2 (t1 t2) L`: `t0` deleted, position 0 a copy of `t2`,
position 1 the cross `t1 t2`. -/
theorem ck2_block (t0 t1 t2 : Tm) (L : List Tm) :
    krun 2 (ton CK2 (t0 :: t1 :: t2 :: L)) = some (ton (.x 0 ⋆ t2 ⋆ (t1 ⋆ t2)) L) := by
  have s1 : kstep (ton CK2 (t0 :: t1 :: t2 :: L)) = some (ton (.S ⋆ .x 0 ⋆ t1 ⋆ t2) L) := kstep_ton rfl L
  have s2 : kstep (ton (.S ⋆ .x 0 ⋆ t1 ⋆ t2) L) = some (ton (.x 0 ⋆ t2 ⋆ (t1 ⋆ t2)) L) := kstep_ton rfl L
  show (kstep _).bind (krun 1) = _
  rw [s1, Option.bind_some]
  show (kstep _).bind (krun 0) = _
  rw [s2]; rfl

/-- `CK4`: `S (S (K x0) S) S t0 t1 L → S (K x0) S t0 (S t0) t1 L → K x0 t0 (S t0) (S t0) t1 L →
x0 (S t0) (S t0) t1 L`: TWO positions written, both with `S t0`, no residue. -/
theorem ck4_block (t0 t1 : Tm) (L : List Tm) :
    krun 3 (ton CK4 (t0 :: t1 :: L)) = some (ton (.x 0 ⋆ (.S ⋆ t0) ⋆ (.S ⋆ t0)) (t1 :: L)) := by
  have s1 : kstep (ton CK4 (t0 :: t1 :: L)) = some (ton (.S ⋆ (.K ⋆ .x 0) ⋆ .S ⋆ t0 ⋆ (.S ⋆ t0)) (t1 :: L)) :=
    kstep_ton rfl (t1 :: L)
  have s2 : kstep (ton (.S ⋆ (.K ⋆ .x 0) ⋆ .S ⋆ t0 ⋆ (.S ⋆ t0)) (t1 :: L)) =
      some (ton (.K ⋆ .x 0 ⋆ t0 ⋆ (.S ⋆ t0) ⋆ (.S ⋆ t0)) (t1 :: L)) := kstep_ton rfl (t1 :: L)
  have s3 : kstep (ton (.K ⋆ .x 0 ⋆ t0 ⋆ (.S ⋆ t0) ⋆ (.S ⋆ t0)) (t1 :: L)) =
      some (ton (.x 0 ⋆ (.S ⋆ t0) ⋆ (.S ⋆ t0)) (t1 :: L)) := kstep_ton rfl (t1 :: L)
  show (kstep _).bind (krun 2) = _
  rw [s1, Option.bind_some]
  show (kstep _).bind (krun 1) = _
  rw [s2, Option.bind_some]
  show (kstep _).bind (krun 0) = _
  rw [s3]; rfl

/-- `C3`, the `S`-twin of `CK4`: `x0 (S t0) (t0 (S t0)) (S t0) t1 L` in 3 steps: the same two writes of `S t0`
with the residue `t0 (S t0)` between them. -/
theorem c3_block (t0 t1 : Tm) (L : List Tm) :
    trun 3 (ton C3 (t0 :: t1 :: L)) =
      some (ton (.x 0 ⋆ (.S ⋆ t0) ⋆ (t0 ⋆ (.S ⋆ t0)) ⋆ (.S ⋆ t0)) (t1 :: L)) := by
  have s1 : tstep (ton C3 (t0 :: t1 :: L)) = some (ton (.S ⋆ (.S ⋆ .x 0) ⋆ .S ⋆ t0 ⋆ (.S ⋆ t0)) (t1 :: L)) :=
    FirstArrival.tstep_ton (t1 :: L) rfl
  have s2 : tstep (ton (.S ⋆ (.S ⋆ .x 0) ⋆ .S ⋆ t0 ⋆ (.S ⋆ t0)) (t1 :: L)) =
      some (ton (.S ⋆ .x 0 ⋆ t0 ⋆ (.S ⋆ t0) ⋆ (.S ⋆ t0)) (t1 :: L)) := FirstArrival.tstep_ton (t1 :: L) rfl
  have s3 : tstep (ton (.S ⋆ .x 0 ⋆ t0 ⋆ (.S ⋆ t0) ⋆ (.S ⋆ t0)) (t1 :: L)) =
      some (ton (.x 0 ⋆ (.S ⋆ t0) ⋆ (t0 ⋆ (.S ⋆ t0)) ⋆ (.S ⋆ t0)) (t1 :: L)) :=
    FirstArrival.tstep_ton (t1 :: L) rfl
  have h1 : thdS (ton C3 (t0 :: t1 :: L)) = true := by rw [thdS_ton]; rfl
  have h2 : thdS (ton (.S ⋆ (.S ⋆ .x 0) ⋆ .S ⋆ t0 ⋆ (.S ⋆ t0)) (t1 :: L)) = true := by rw [thdS_ton]; rfl
  have h3 : thdS (ton (.S ⋆ .x 0 ⋆ t0 ⋆ (.S ⋆ t0) ⋆ (.S ⋆ t0)) (t1 :: L)) = true := by rw [thdS_ton]; rfl
  simp only [trun, h1, s1, h2, s2, h3, s3, if_true, Option.bind_some]

end DriverValid
