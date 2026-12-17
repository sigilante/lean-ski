import Ski.Arrival
open Term

/-!
# GapB: the Gap B shape of class H, searched over small one-hole driver contexts (Goal J; bounded negative)

Notes: `notes/P3-ORBIT-ALGEBRA.md`, Goal J, the Wizard's feasibility entry of 2026-12-17 ("hole-position
decomposition", GAP B) and the entry of 2026-12-18 (the authorized Gap B search).  Evidence files:
`notes/checks/p3/gapb/` (`enum.lean`, the compiled enumeration; `enum.out`, its full output).

THE QUESTION.  `Ski/Arrival.lean`, class H: when the generic run `BlockShape.gen D r` of a driver context `D`
on fresh bare items `y₁ … y_r` arrives at the driver variable `x 0` with end items `u₀, u₁, …`, the block of
every driver-headed phase with this context is fixed by `D` alone (`BlockShape.blockLen_eq`), the written form
of template item `i` is the reading of `u_i` (`Arrival.position_eq`), an identity `u_i = y_{i+1}` conserves the
slot there (`Arrival.identity_conserves`), and a gain at a bare position is a LAYERED reading of its own fresh
variable (`Arrival.bare_position_layers`).  Gap B is the shape a counterexample to `Conserve` would need (2026-12-17 decomposition; that it suffices is not proved) for checked `Visible`
certificates: (i) a SELF-LOOP in the general self-only sense (`u_i ≠ y_{i+1}` holding exactly its own variable; this INCLUDES the layered `u_i = L ⋆ y_{i+1}`, `L` closed, so a slot there with context `L ⋆ [·]`
gains one layer; more generally `u_i` holding exactly the variable `y_{i+1}`, in a changed form, is a self-loop
for the context `u_i[y_{i+1} := [·]]`), (ii) an IDENTITY `u_j = y_{j+1}` at another non-`Z` position `j ≠ i`
(the survivor where the driver's twin, context `D`, sits), (iii) the last template position `Z` absorbing
anything (`zn`) and the items beyond the template pushed.

THE EXACT SCOPE (authorized 2026-12-18; nothing wider was run).  `D` ranges over the `S`-only binary trees with
EXACTLY ONE hole and at most 9 leaves counting the hole: `Σ_{n=1}^{9} n·Catalan(n−1) = 17577` contexts
(`allD_count`).  Templates `x 0 y₁ … y_r` for `r ∈ {3, 4}`, the last item the `Z` position, so the non-`Z`
positions are `0, 1` (`r = 3`) and `0, 1, 2` (`r = 4`).  Fuel 40 head steps.  No other templates (no closed
constant items, no repeated slots, no compound items), no larger contexts, no other fuel.  A BOUNDED NEGATIVE
KILLS NOTHING: the shape may exist at 10 leaves, with a compound template item, or after 41 steps.

THE COUNTS (compiled `#eval`, `enum.out`; run-outcome counts identical for `r = 3` and `r = 4` (the identity counts differ, see below) because a shape with 3 items
extends to 4 by appending `y₄`, `BlockShape.shape_extend`; `stuck` was never observed with `r ≥ 3` items; the search covers every arrival arity, class W included, a harmless superset for a negative):
  The authorization fixed the hole-count bound, the head-position class and the Gap B shape; the instantiation
  r ∈ {3, 4}, fuel 40, template `x0 y1..yr` is the agent's, and the criterion was applied to every arrival
  arity (class W too), a superset of the authorized class H.  Only the r = 4 run can see the authorized shape
  (identity at position 2); the r = 3 run tests the related criterion with the identity at position 1.
* arrivals at `x 0`: 10832 (driver arity `m = 0`: 4676; `m = 1`: 3130; `m = 2`: 1770; `m = 3`: 834; `m = 4`:
  317; `m = 5`: 85; `m = 6`: 19; `m = 7`: 1); arrivals at a fresh item `y_i` (arrival at an item, not at `x 0`):
  4666; hole at the head of `D` (class F, 0 steps): 2056; fuel exhausted at 40 steps: 23 (UNDECIDED, listed in
  `enum.out`; every one of them has the hole as its rightmost leaf; all have 9 leaves); size bound never reached.
* (i) ∧ (ii) among the non-`Z` positions: **0** for `r = 3` and **0** for `r = 4`.
  A self-loop item that also carries the driver variable `x 0` is classed `other`.  No-duplicates of `allD` is NOT
  checked (only the count 17577, matching Σ n·Catalan(n−1), is in the kernel).
* self-loop without identity (`Dilemma.cblock_no_cycle_general`'s class; `cb` is one): 609 over ALL arities (class H, `m = 0`: 531; `m = 1`: 75; `m = 2`: 3; `cb` is an H member) (`L ⋆ y`: 384;
  general self-only form: 225); identity without self-loop (all arities; for m ≥ 1 the first items are the driver's frozen arguments, a different sense of identity; H-only: 622): 1175 (`r = 3`), 1183 (`r = 4`: eight more, with
  the identity at position 2 only, `D = S (S (… (S [·])))`); neither: 9048 / 9040.
* no arrival has two self-loop positions; no arrival has a SELF-CASE position `u_i = D[y_{i+1}]` (the gainer
  would be the driver's own twin): 0.  Two arrivals have two identities (`S (S S) [·]`, `S (S S) (S (S S) [·])`,
  both arity 1).

WHAT IS IN THE KERNEL.  (1) The search program itself: size-annotated terms `ST`, the enumeration `allD`, the
stepper `run` (the head step `S a b c R → a c (b c) R` on spines).  `allD_count`: `(allD 9).length = 17577`
(`decide +kernel`).  (2) Kernel-checked slices with the REAL `StallLaw.tstep`/`trun` (not the search stepper):
`no_hit_le7` (and the smaller `no_hit_le5`): for every `D` with at most 7 leaves (1275 contexts; 99 for 5) and
`r ∈ {3, 4}`, the real open head run (`stopTm`, fuel 41) does not arrive at `x 0` with a self-loop and an
identity among the non-`Z` positions (`hitTm = false`), and `agree_le7` / `agree_le5`: on the same slices the
search stepper and the real run return the same stopping term.  Sizes 8–9 rest on the compiled `#eval` of a separate program (`GapBEnum`, equivalent to `run`/`hitST` by inspection),
`enum.lean`.  Separately, the `decide +kernel` slice at ≤ 8 leaves (4707 contexts) passed 4 GB and was killed by the memory
guard, so it was not pursued.  (3) Five instructive contexts, their generic ends by the real `trun` (`rfl`),
and `¬ GapBShape D r` for each (`StallLaw.stop_unique`: an arrival is the one computed; then a finite check):
* `cB = S (S [·]) S` (the control, `OrbitImage.CBlock.cb`'s driver): `u = [S y₁, y₁ (S y₁), y₂, y₃]`,
  self-loop at 0, position 1 holds `y₁ (S y₁)` (no identity);
* `D_oL = S (S [·] S)`: `u = [y₂, S y₂, y₁ y₂, y₃]`, self-loop at 1, position 0 holds the OTHER variable `y₂`;
* `D_Go = S (S (S [·])) S`: `u = [y₁ (S y₁), S y₁ (y₁ (S y₁)), y₂, y₃]`, a self-loop at 0 that is not of the
  form `L ⋆ y₁` (context `y₁ ⋆ (S ⋆ y₁)`, two holes), position 1 not an identity;
* `D_II = S (S S) [·]`: `u = [y₁, y₂, y₁ (x 0 y₁) y₂, y₃]`, two identities and no self-loop (arity 1);
* `D_ooI = S [·]` with `r = 4`: `u = [y₂, y₁ y₂, y₃, y₄]`, identity at position 2 only, a cross item at 1.

NOT CLAIMED.  No theorem about contexts outside the enumerated range, templates outside `x 0 y₁ … y_r` with
`r ∈ {3, 4}`, or runs longer than 40 steps; nothing about the 23 undecided contexts; `GapBShape` is a
definition, and its negation is proved only for the five named contexts.  The search stepper `run` is not
proved equal to `trun` in general — it is checked against it on the slices `≤ 5` and `≤ 7` (`agree_le5`, `agree_le7`), and every
instructive end is computed by `trun`.  No design was built (there was nothing to build within the scope), so
nothing is said about frames.  Nothing about universality.
-/

namespace GapB
open StallLaw (Tm cl trun tstep thdS ton thd targs stop_unique thdS_ton_x)
open BlockShape (gen blockShape)
open OrbitImage.VarLaw (occ)
local infixl:100 " ⋆ " => Tm.app

/-! ## 1. The search program: size-annotated terms and the head step on spines -/

/-- Terms with a cached leaf count (`S`, the variables, applications). -/
inductive ST where
  | S
  | X (i : Nat)
  | A (f a : ST) (sz : Nat)
deriving DecidableEq, Inhabited

def sz : ST → Nat
  | .S => 1 | .X _ => 1 | .A _ _ s => s

def mk (f a : ST) : ST := .A f a (sz f + sz a)

def toTm : ST → Tm
  | .S => .S | .X i => .x i | .A f a _ => .app (toTm f) (toTm a)

def spineAux : ST → List ST → ST × List ST
  | .A f a _, acc => spineAux f (a :: acc)
  | t, acc => (t, acc)

/-- `tbl n = [trees 0, …, trees n]`: the closed `S`-trees by leaf count. -/
def tbl : Nat → List (List ST)
  | 0 => [[]]
  | n + 1 =>
    let t := tbl n
    t ++ [if n = 0 then [.S] else
      (List.range n).flatMap fun i => (t.getD (i + 1) []).flatMap fun f => (t.getD (n - i) []).map fun a => mk f a]

/-- `htbl n = [htrees 0, …, htrees n]`: the trees with exactly one hole `X 0`, by leaf count. -/
def htbl : Nat → List (List ST)
  | 0 => [[]]
  | n + 1 =>
    let h := htbl n
    let c := tbl (n + 1)
    h ++ [if n = 0 then [.X 0] else
      (List.range n).flatMap fun i =>
        ((h.getD (i + 1) []).flatMap fun f => (c.getD (n - i) []).map fun a => mk f a) ++
        ((c.getD (i + 1) []).flatMap fun f => (h.getD (n - i) []).map fun a => mk f a)]

/-- Every one-hole context with at most `n` leaves. -/
def allD (n : Nat) : List ST := (htbl n).flatMap id

theorem allD_count : (allD 9).length = 17577 := by decide +kernel

/-- The result of a generic run. -/
inductive Res where
  | arrive (n m : Nat) (u : List ST)      -- head `x 0` after `n` steps; `m` = driver arity at the last step
  | stall (n i : Nat) (u : List ST)       -- head `y_i`
  | stuck (n : Nat)                       -- head `S`, fewer than three items
  | fuel
  | big
  | headHole                              -- the hole is the head of `D` (class F)
deriving Inhabited, DecidableEq

def sizeBound : Nat := 200000

/-- The head run on spines: `S a b c R → a c (b c) R`, until the head is not `S`. -/
def go : Nat → Nat → List ST → Res
  | 0, _, _ => .fuel
  | fuel + 1, n, args =>
    match args with
    | a :: b :: c :: R =>
      let (ha, aa) := spineAux a []
      let args' := aa ++ c :: mk b c :: R
      match ha with
      | .S => if (args'.foldl (fun s t => s + sz t) 0) > sizeBound then .big else go fuel (n + 1) args'
      | .X 0 => .arrive (n + 1) aa.length args'
      | .X i => .stall (n + 1) i args'
      | _ => .stuck n
    | _ => .stuck n

def ys (r : Nat) : List ST := (List.range r).map fun i => .X (i + 1)

/-- The generic run of `D` on `r` fresh items, fuel 40. -/
def run (D : ST) (r : Nat) : Res :=
  let (h, da) := spineAux D []
  match h with
  | .S => go 40 0 (da ++ ys r)
  | _ => .headHole

def vars : ST → List Nat
  | .S => []
  | .X i => [i]
  | .A f a _ => (vars f ++ vars a).eraseDups

/-- The class of an end item at position `i` (fresh item `y_{i+1}`). -/
inductive Cls where | ident | selfLy | selfGen | other
deriving DecidableEq

def cls (i : Nat) (t : ST) : Cls :=
  if t = .X (i + 1) then .ident
  else if vars t = [i + 1] then
    (match t with
     | .A L (.X j) _ => if j = i + 1 ∧ vars L = [] then .selfLy else .selfGen
     | _ => .selfGen)
  else .other

def isSelf : Cls → Bool | .selfLy => true | .selfGen => true | _ => false

/-- The Gap B test on a search result: arrival at `x 0`, a self-loop and an identity among positions `< r - 1`. -/
def hitST (D : ST) (r : Nat) : Bool :=
  match run D r with
  | .arrive _ _ u =>
    let cs := (List.range (r - 1)).map fun i => cls i (u.getD i .S)
    cs.any isSelf && cs.any (· == .ident)
  | _ => false

end GapB

namespace GapB
open StallLaw (Tm cl trun tstep thdS ton thd targs stop_unique thdS_ton_x ton_x_inj)
open BlockShape (gen blockShape)
open OrbitImage.VarLaw (occ)
local infixl:100 " ⋆ " => Tm.app

/-! ## 2. The criteria on real terms, and the kernel-checked slice with the real `trun` -/

/-- Every variable of `t` is `x j`. -/
def onlyVar (j : Nat) : Tm → Bool
  | .x i => i == j
  | .app f a => onlyVar j f && onlyVar j a
  | _ => true

/-- A SELF-LOOP at position `i`: a changed form holding exactly the fresh variable `y_{i+1}` (the slot there,
with context `u[y_{i+1} := [·]]`, gains one layer: `Arrival.bare_position_layers`). -/
def SelfLoop (i : Nat) (u : Tm) : Prop := u ≠ .x (i + 1) ∧ occ (i + 1) u = true ∧ onlyVar (i + 1) u = true
/-- The IDENTITY at position `i` (`Arrival.identity_conserves`). -/
def Identity (i : Nat) (u : Tm) : Prop := u = .x (i + 1)

instance (i : Nat) (u : Tm) : Decidable (SelfLoop i u) := by unfold SelfLoop; exact inferInstance
instance (i : Nat) (u : Tm) : Decidable (Identity i u) := by unfold Identity; exact inferInstance

/-- Gap B on the end items: a self-loop at a non-`Z` position and an identity at another. -/
def GapBEnd (r : Nat) (u : List Tm) : Prop :=
  ∃ i, i < r - 1 ∧ ∃ j, j < r - 1 ∧ (i ≠ j ∧ SelfLoop i (u.getD i .S) ∧ Identity j (u.getD j .S))

instance (r : Nat) (u : List Tm) : Decidable (GapBEnd r u) := by unfold GapBEnd; exact inferInstance

/-- THE GAP B SHAPE of a driver context `D` with `r` items: its generic run arrives at `x 0` with end items of
Gap B form. -/
def GapBShape (D : Tm) (r : Nat) : Prop := ∃ n u, trun n (gen D r) = some (ton (.x 0) u) ∧ GapBEnd r u

/-- The real open head run (`StallLaw.tstep`) to its stopping term; `stopTm (f + 1)` allows `f` steps. -/
def stopTm : Nat → Tm → Option Tm
  | 0, _ => none
  | f + 1, t => if thdS t then (match tstep t with | some t' => stopTm f t' | none => none) else some t

/-- The Gap B test by the real run: within 40 steps, arrival at `x 0` with end items of Gap B form. -/
def hitTm (D : Tm) (r : Nat) : Bool :=
  match stopTm 41 (gen D r) with
  | some v => decide (thd v = .x 0) && decide (GapBEnd r (targs v))
  | none => false

/-- The search stepper agrees with the real run on `D`, `r` (the stopping term, or that there is none). -/
def agree (D : ST) (r : Nat) : Bool :=
  let real := stopTm 41 (gen (toTm D) r)
  match run D r with
  | .arrive _ _ u => real == some (ton (.x 0) (u.map toTm))
  | .stall _ i u => real == some (ton (.x i) (u.map toTm))
  | .headHole => real == some (gen (toTm D) r)
  | .fuel => real == none
  | _ => false

theorem allD5_count : (allD 5).length = 99 := by decide

/-- **The kernel slice**: no one-hole context with at most 5 leaves has the Gap B shape within 40 steps, for
`r = 3` and `r = 4`, by the real `trun`. -/
theorem no_hit_le5 : (allD 5).all (fun D => !hitTm (toTm D) 3 && !hitTm (toTm D) 4) = true := by decide +kernel

/-- On the same slice the search stepper returns the real stopping term. -/
theorem agree_le5 : (allD 5).all (fun D => agree D 3 && agree D 4) = true := by decide +kernel

theorem allD7_count : (allD 7).length = 1275 := by decide +kernel
/-- The slice extended to 7 leaves (1275 contexts; at 8 leaves the same `decide +kernel` passed 4 GB and was killed). -/
theorem no_hit_le7 : (allD 7).all (fun D => !hitTm (toTm D) 3 && !hitTm (toTm D) 4) = true := by decide +kernel
theorem agree_le7 : (allD 7).all (fun D => agree D 3 && agree D 4) = true := by decide +kernel

/-! ## 3. Five instructive contexts: generic ends by `trun`, and `¬ GapBShape` -/

/-- An arrival of the generic run at `x 0` is the computed one (`stop_unique`). -/
theorem arrival_unique {D : Tm} {r n : Nat} {u : List Tm} (h : blockShape D r n = some (ton (.x 0) u))
    {n' : Nat} {u' : List Tm} (h' : trun n' (gen D r) = some (ton (.x 0) u')) : u' = u :=
  (ton_x_inj (stop_unique h' (thdS_ton_x 0 u') h (thdS_ton_x 0 u)).2).2

theorem not_gapB_of_shape {D : Tm} {r n : Nat} {u : List Tm} (h : blockShape D r n = some (ton (.x 0) u))
    (hu : ¬ GapBEnd r u) : ¬ GapBShape D r := fun ⟨_, _, h', hg⟩ => hu (arrival_unique h h' ▸ hg)

/-- The control `S (S [·]) S` (`OrbitImage.CBlock.cb`'s driver; `Dilemma.cblock_no_cycle_general`). -/
def cB : Tm := .S ⋆ (.S ⋆ .x 0) ⋆ .S
/-- `S (S [·] S)`: self-loop at 1, the other variable at 0. -/
def D_oL : Tm := .S ⋆ (.S ⋆ .x 0 ⋆ .S)
/-- `S (S (S [·])) S`: a general self-loop (two holes) at 0. -/
def D_Go : Tm := .S ⋆ (.S ⋆ (.S ⋆ .x 0)) ⋆ .S
/-- `S (S S) [·]`: two identities, arity 1. -/
def D_II : Tm := .S ⋆ (.S ⋆ .S) ⋆ .x 0
/-- `S [·]`: with four items, the identity at position 2 only. -/
def D_ooI : Tm := .S ⋆ .x 0

theorem shape_cB3 : blockShape cB 3 2 = some (ton (.x 0) [.S ⋆ .x 1, .x 1 ⋆ (.S ⋆ .x 1), .x 2, .x 3]) := rfl
theorem shape_oL : blockShape D_oL 3 2 = some (ton (.x 0) [.x 2, .S ⋆ .x 2, .x 1 ⋆ .x 2, .x 3]) := rfl
theorem shape_Go : blockShape D_Go 3 3 =
    some (ton (.x 0) [.x 1 ⋆ (.S ⋆ .x 1), .S ⋆ .x 1 ⋆ (.x 1 ⋆ (.S ⋆ .x 1)), .x 2, .x 3]) := rfl
theorem shape_II : blockShape D_II 3 3 = some (ton (.x 0) [.x 1, .x 2, .x 1 ⋆ (.x 0 ⋆ .x 1) ⋆ .x 2, .x 3]) := rfl
theorem shape_ooI : blockShape D_ooI 4 1 = some (ton (.x 0) [.x 2, .x 1 ⋆ .x 2, .x 3, .x 4]) := rfl

/-- `cB`: a self-loop at 0 (`S y₁`), no identity at 1. -/
theorem cB_cls : SelfLoop 0 (.S ⋆ .x 1) ∧ ¬ Identity 1 (.x 1 ⋆ (.S ⋆ .x 1)) := by decide
/-- `D_oL`: a self-loop at 1 (`S y₂`), position 0 holds `y₂`, not `y₁`. -/
theorem oL_cls : SelfLoop 1 (.S ⋆ .x 2) ∧ ¬ Identity 0 (.x 2) ∧ ¬ SelfLoop 0 (.x 2) := by decide
theorem Go_not_Ly (L : Tm) : .x 1 ⋆ (.S ⋆ .x 1) ≠ L ⋆ .x 1 := fun h => by cases (Tm.app.inj h).2
/-- `D_Go`: a self-loop at 0 that is not `L ⋆ y₁`; position 1 not an identity. -/
theorem Go_cls : SelfLoop 0 (.x 1 ⋆ (.S ⋆ .x 1)) ∧ (∀ L : Tm, .x 1 ⋆ (.S ⋆ .x 1) ≠ L ⋆ .x 1) ∧
    ¬ Identity 1 (.S ⋆ .x 1 ⋆ (.x 1 ⋆ (.S ⋆ .x 1))) :=
  ⟨by decide, Go_not_Ly, by decide⟩
/-- `D_II`: identities at 0 and 1, no self-loop. -/
theorem II_cls : Identity 0 (.x 1) ∧ Identity 1 (.x 2) := by decide
/-- `D_ooI`: identity at 2; position 1 holds the cross item `y₁ y₂`. -/
theorem ooI_cls : Identity 2 (.x 3) ∧ ¬ SelfLoop 1 (.x 1 ⋆ .x 2) ∧ ¬ Identity 1 (.x 1 ⋆ .x 2) := by decide

theorem cB_not_gapB : ¬ GapBShape cB 3 := not_gapB_of_shape shape_cB3 (by decide)
theorem oL_not_gapB : ¬ GapBShape D_oL 3 := not_gapB_of_shape shape_oL (by decide)
theorem Go_not_gapB : ¬ GapBShape D_Go 3 := not_gapB_of_shape shape_Go (by decide)
theorem II_not_gapB : ¬ GapBShape D_II 3 := not_gapB_of_shape shape_II (by decide)
theorem ooI_not_gapB : ¬ GapBShape D_ooI 4 := not_gapB_of_shape shape_ooI (by decide)

/-- The control, in the search program's own terms: `cB` is a self-loop-without-identity row, not a hit. -/
theorem cB_hitST : hitST (mk (mk .S (mk .S (.X 0))) .S) 3 = false := by decide
theorem cB_hitTm : hitTm cB 3 = false := by decide

end GapB
