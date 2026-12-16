import Ski.Gluing
import Ski.KControl
open Term

/-!
# GluingK: the gluing law under the rules of `K` and `I` (control, Goal H step 5)

`Gluing.glue` is a law of the `S`-only head run `StallLaw.trun`: start from `S` applied to items `L ++ M`, no item
of `L` holding `x h` and no item of `M` holding `x j`; if the run ends with `x h` at the head, every item of the
end that holds `x j` also holds `x h`.  This file restates it for `OrbitImage.KControl.krun`, the head run with the
three rules `S y z a → y a (z a)`, `K y a → y`, `I a → a` (leftmost redex only).

VERDICT: THE GLUING LAW SURVIVES `K` AND `I`.  `glue_K` is `Gluing.glue` with `krun` in place of `trun`, the same
hypotheses, nothing more; `glue_ord_K` is the general form from `ordOK` alone.  The engine is unchanged: the
node-level order law `TwinLaw.ordOK` is kept by every `kstep` (`OrbitImage.KControl.ord_kstep`, already proved
for law 7 of `KControl`: the `K` and `I` rules return a subterm of a node, and `ordOK` is a conjunction over all
nodes; the `S` rule is the computation of `TwinLaw.ord_step`), so `ord_krun` carries it to the end and
`Gluing.ord_head` reads it off at a head `x h`.  By `krun_of_trun` the `S`-only law follows (`glue_of_K`).

CONSEQUENCE FOR THE PROGRAM.  By the program's control criterion (`KControl` header) a law that survives `K` and `I` is a law of
head reduction (of leftmost contraction with arguments never reduced), not of `S` in particular.  So the gluing
law decides nothing `S`-specific by itself: it is a corollary of the order law, and the order law survives.  The
`S`-specific content of Goal H must sit elsewhere, namely in the laws that FAIL under `K`:
* the window / last-argument law (`FifthArg.law_L`, `FifthArg.no_route`: under `S` alone the last argument `B` of
  `f su A B` never becomes the first argument of `A` at the head), refuted with `K` by
  `RoutingLaw.routing_fails_K`: `K (K (S S S)) σ su A B →⁴ A B (S A B)`;
* the order of last occurrences (`OrbitNestS.lastOcc_trun`), refuted by `KControl.lastOcc_fails_K`;
* the decoder obstruction (`NoDec.no_dec`), refuted by `KControl.no_dec_fails_K`.
The exclusion `Dilemma.horn2_excluded` (gluing + no-new-variable + the frame test) holds for every head reduction
too (`Dilemma.horn2_excluded_K`, in `Ski/Horn.lean`): it rules a configuration out but carries no `S`-specific content, and by the program's criterion it
does not decide the Goal B residual.  [H] What `S` adds is the window: the jump's arguments reach the head only through
the first three items (`FifthArg.law_L`, which fails under `K`).

INSTANCES (hand-made, `rfl`/`decide`; the `S`-only run of each is stuck, `trun` gives `none`):
* `exK = S S x0 (K (S x1)) S S` (`L = [S, x0]`, `M = [K (S x1), S, S]`):
  `→ S (K (S x1)) (x0 (K (S x1))) S S → K (S x1) S (x0 (K (S x1)) S) S → S x1 (x0 (K (S x1)) S) S`
  `→ x1 S (x0 (K (S x1)) S S)`.  The third step is a `K` step; the fourth, an `S` step, is the jump to `x1`.  The
  only item with `x0` holds `x1` (`exK_glue`, checked directly in `exK_check`).
* `exI = S I x0 x1 S` (`L = [I, x0]`, `M = [x1, S]`): `→ I x1 (x0 x1) S → x1 (x0 x1) S`, the `I` step is the jump.

NOT CLAIMED.  Nothing about runs ending with a head other than `x h`, about which item holds `x j`, or about
reduction inside arguments (`kstep` is weak head reduction).
-/

namespace GluingK
open StallLaw (Tm trun tstep thdS ton thd targs)
open OrbitImage.VarLaw (occ)
open TwinLaw (ordOK eq_ton)
open OrbitImage.KControl (kstep krun krun_of_trun ord_kstep ord_krun)
open Gluing (isv occ_isv ord_ton_split ord_head)

local infixl:100 " ⋆ " => Tm.app

/-! ## The jump glues, with `K` and `I` -/

/-- **Gluing under `K`, `I`, general form.**  If `t` satisfies the order law for the classes `{h}` (`P`) and `{j}`
(`Q`) and a `krun` of `t` ends with `x h` at the head, every item of the end holding `x j` holds `x h`. -/
theorem glue_ord_K {h j : Nat} {t : Tm} (hI : ordOK (isv h) (isv j) t = true) {n : Nat} {u : Tm}
    (hr : krun n t = some u) (hu : thd u = .x h) : ∀ s ∈ targs u, occ j s = true → occ h s = true := by
  intro s hs hq
  have hu' := ord_krun (isv h) (isv j) hI hr
  rw [eq_ton u, hu] at hu'
  rw [← occ_isv] at hq ⊢
  exact ord_head _ _ _ _ hu' (by simp [TwinLaw.occ, isv]) s hs hq

/-- **THE JUMP GLUES UNDER `K` AND `I`** (SURVIVES).  `Gluing.glue` with `krun` in place of `trun`: start from `S`
applied to the items `L ++ M`, no item of `L` holding `x h` and no item of `M` holding `x j`.  If a head run with
the rules of `S`, `K`, `I` ends with `x h` at the head, every item of the end that holds `x j` also holds `x h`. -/
theorem glue_K {h j : Nat} {L M : List Tm} (hL : ∀ s ∈ L, occ h s = false) (hM : ∀ s ∈ M, occ j s = false)
    {n : Nat} {u : Tm} (hr : krun n (ton .S (L ++ M)) = some u) (hu : thd u = .x h) :
    ∀ s ∈ targs u, occ j s = true → occ h s = true :=
  glue_ord_K (ord_ton_split (isv h) (isv j) L M .S rfl (fun s hs => by rw [occ_isv]; exact hL s hs)
    (fun s hs => by rw [occ_isv]; exact hM s hs)) hr hu

/-- The `S`-only law follows (this is `Gluing.glue` again). -/
theorem glue_of_K {h j : Nat} {L M : List Tm} (hL : ∀ s ∈ L, occ h s = false) (hM : ∀ s ∈ M, occ j s = false)
    {n : Nat} {u : Tm} (hr : trun n (ton .S (L ++ M)) = some u) (hu : thd u = .x h) :
    ∀ s ∈ targs u, occ j s = true → occ h s = true :=
  glue_K hL hM (krun_of_trun hr) hu

/-! ## Instances -/

/-- `S S x0 (K (S x1)) S S`: items `L = [S, x0]` (no `x1`), `M = [K (S x1), S, S]` (no `x0`). -/
def exK : Tm := ton .S [.S, .x 0, .K ⋆ (.S ⋆ .x 1), .S, .S]
/-- `S I x0 x1 S`: items `L = [I, x0]`, `M = [x1, S]`. -/
def exI : Tm := ton .S [.I, .x 0, .x 1, .S]

/-- After two `S` steps `K` is at the head. -/
theorem exK_run2 : krun 2 exK = some (.K ⋆ (.S ⋆ .x 1) ⋆ .S ⋆ (.x 0 ⋆ (.K ⋆ (.S ⋆ .x 1)) ⋆ .S) ⋆ .S) := rfl
/-- The third step is the `K` step. -/
theorem exK_run3 : krun 3 exK = some (.S ⋆ .x 1 ⋆ (.x 0 ⋆ (.K ⋆ (.S ⋆ .x 1)) ⋆ .S) ⋆ .S) := rfl
/-- The fourth step is the jump to `x1`. -/
theorem exK_run : krun 4 exK = some (.x 1 ⋆ .S ⋆ (.x 0 ⋆ (.K ⋆ (.S ⋆ .x 1)) ⋆ .S ⋆ .S)) := rfl
/-- The `S`-only run is stuck at the `K`-headed term. -/
theorem exK_trun : trun 3 exK = none := rfl

theorem exI_run : krun 2 exI = some (.x 1 ⋆ (.x 0 ⋆ .x 1) ⋆ .S) := rfl
theorem exI_trun : trun 2 exI = none := rfl

/-- The hypotheses of `glue_K` hold for `exK` and `exI`. -/
theorem exK_hyp : (∀ s ∈ [Tm.S, .x 0], occ 1 s = false) ∧
    (∀ s ∈ [Tm.K ⋆ (.S ⋆ .x 1), .S, .S], occ 0 s = false) := by decide
theorem exI_hyp : (∀ s ∈ [Tm.I, .x 0], occ 1 s = false) ∧ (∀ s ∈ [Tm.x 1, .S], occ 0 s = false) := by decide

/-- `glue_K` applied: at the end `x1 S (x0 (K (S x1)) S S)` the only item with `x0` holds `x1`. -/
theorem exK_glue : ∀ s ∈ targs (Tm.x 1 ⋆ .S ⋆ (.x 0 ⋆ (.K ⋆ (.S ⋆ .x 1)) ⋆ .S ⋆ .S)),
    occ 0 s = true → occ 1 s = true :=
  glue_K (L := [.S, .x 0]) (M := [.K ⋆ (.S ⋆ .x 1), .S, .S]) exK_hyp.1 exK_hyp.2 exK_run rfl

theorem exI_glue : ∀ s ∈ targs (Tm.x 1 ⋆ (.x 0 ⋆ .x 1) ⋆ .S), occ 0 s = true → occ 1 s = true :=
  glue_K (L := [.I, .x 0]) (M := [.x 1, .S]) exI_hyp.1 exI_hyp.2 exI_run rfl

/-- The same two facts checked directly: the instances are not vacuous. -/
theorem exK_check : (targs (Tm.x 1 ⋆ .S ⋆ (.x 0 ⋆ (.K ⋆ (.S ⋆ .x 1)) ⋆ .S ⋆ .S))).map
    (fun s => (occ 0 s, occ 1 s)) = [(false, false), (true, true)] := by decide
theorem exI_check : (targs (Tm.x 1 ⋆ (.x 0 ⋆ .x 1) ⋆ .S)).map (fun s => (occ 0 s, occ 1 s)) =
    [(true, true), (false, false)] := by decide

end GluingK
