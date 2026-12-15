import Ski.OrbitNestS
open Term

/-!
# OrbitClosed: closed-head templates (Goal E) -- WORK IN PROGRESS

Kernel-checked open runs only, so far.  Nothing here is a certificate on a term.

* `poet_frame`: the Poet's one-step inner frame (template `S (S g) P (h P) Y`, outer context `S [·]`, inner
  context `S S [·]`, inner base `S S`), under `NCert`'s contract `ifStart → ifEnd`.
* `cPeel` (template `S S (g P) (h (g P)) (S P (g P))`, `Y` ABSENT; outer context `S (S (S (S S S) [·])) M`,
  inner context `M [·]`, inner base `S`): `peel_block` (3 steps) and `peel_frame` (9 steps: one outer layer
  opened, the inner counter restarted at `P`, `P` grown by one layer).  No outer frame; `Y` does not occur.
* `coupled_block`: template `S S P (g P) Z`, driver context `S (S (M [·])) M`, fed context `M [·]`: 5 steps
  from `top[g := ctx g]` to `top[P := M P, Z := P (M P)]` applied to two pushed terms.
-/

namespace OrbitImage.OrbitClosed
open StallLaw (Tm cl trun tstep thdS ton thd)
open RoundCert (subst fill)
open OrbitNest (NCert check sub4)
open OrbitImage.OrbitNestS (Mt)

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

end OrbitImage.OrbitClosed
