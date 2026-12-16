import Ski.OrbitLaw
import Ski.InputBlind
import Ski.KControl
open Term

/-!
# OneLoop: what the certificate twin law lifts, and the frame rule (Goal G, steps 0 to 3)

Setting: `MultiCounter.KCert` certificates (counter slots with contexts and bases; each phase has a block test and
a frame test, both head runs of open terms under `StallLaw.trun`), `OrbitLaw.Live`, `OrbitLaw.twin`.

STEP 0 (hand trace, `#eval` of the frame runs of `Ex15.c15` and `Ex21.c21`; recorded in
`notes/P3-ORBIT-ALGEBRA.md`).  The items of the frame end, and where they come from:
* `c15` (one-step frame): `end15`, `rb15`.  Item 2 (`SS x1`, slot 1's content) is the born twin `b c`; the
  driver's new content `S S x1` is the head spine, ending in the left twin `x1` at index 1.
* `c21` (an `MCert`; eight-step frame, phase 0 → 1): `end21a`, `born21a`, `rb21`.  Items 0, 1 are `Wt` (the next
  template's `Y (E Y)` at `Y = x0`) and `fz = Wt (x0 Wt)`; `fz` was born at step 6 as `b c`
  with `c = x0 Wt`; `c` was copied at step 7, and at step 8 `fz` itself was the copied third argument (`last21a`:
  items 1, 2 at the end are `fz`, `S (x0 Wt) fz`) while the consumed head item `x0 Wt` released `Wt` into index 0.
  `rb15`, `rb21` only record the shape `RB c (b c)`, which holds for every `b`, `c`; they are not evidence for the
  adjacency law.  `TwinLaw.twin`'s conclusion for the step-6 birth stops applying at step 8, when `fz` is consumed
  (`not_rb21`: `Wt` is not built over `x0 Wt`); that is no violation, the tracking hypothesis has ended.
  (The label "nest case" is descriptive; no `Nest` fact is proved here.)
These are kernel checks on the two instances, not a general theorem.

STEP 1, THE FINDING.  `OrbitLaw.twin` rests on three ingredients, and only one has term-level content:
* THE FRAME RUN CREATES NO VARIABLE (`NoNewVar`, from `occ_trun`), followed around the cycle;
* the side condition `SrcOk` of `KCert.PhaseOk` (`cx (src j) = cx j`, `bs` likewise), imposed by the format;
* the shape of `frameStart` / `frameEnd` (the driver's hole is filled by its closed base, live contexts keep
  their hole: `occ_frameStart_inv`, `occ_itrT`), definitional.
`twin_of`: the twin law from `0 < len`, `NoNewVar` and `SrcOk`; `twin_S`: `OrbitLaw.twin` is this instance
(same statement).  The adjacency law `TwinLaw.twin` is not used, and was not used by `OrbitLaw.twin`'s own
proof either.  Target (T) of Goal G as written ("`OrbitLaw.twin` follows from `TwinLaw.twin`") holds trivially
and says nothing: the certificate law follows from the weaker law "no step creates a variable".  The adjacency
relation is seen on the instances (step 0) only.

STEP 3, CONTROL.  `twin_K`: with the frame test taken under `krun` (rules of `S`, `K`, `I`; `FrameOkK`, which
keeps only the frame test and the source condition, so its hypotheses are weaker than `PhaseOk`'s) the twin law
still holds, by `occ_krun`.  By `twin_of` it holds for ANY relation between frame start and frame end that
creates no variable: the certificate twin law is about non-creation of variables, not about `S`, and not
about head reduction in particular.  `frameOkK_of_check`: every checked certificate passes the `K` test.

STEP 2, THE FRAME RULE.  `passive t m n`: the run of `t ⋆ m` is the run of `t` with `m` behind, for `n` steps;
`readDepthLE t d n`: the items of the spine past the first `d` are passive (each tested against the term with
the later items removed).  Instances, each over its own frame length: `depth15` (frame of 1 step), `depth21a`,
`depth21b` (8 steps), `depth15p` (`c15p` has the same frame start as `c15`): every frame start has four items
and its fourth is passive over the frame; `depth21a_not2`: the third item is read on `c21`.  Limits: `fs15`'s
fourth item `W` is NOT passive beyond the frame (it is read at step 3 of the continued run), and `fs15` is not
a `FifthArg.Start` term (its first two items `S (S S)`, `S S` are chains); `fs21a`, `fs21b` are `Start` terms
(`start21a`, `start21b`), and for them `passive_of_start` (from `InputBlind.run_last` and `run_app`) gives
passivity of the fourth item for EVERY number of steps, not only over the frame.
PROVED for `Start` frames: `passive_of_start` (fourth item passive for every `n`; `passive21a`, `passive21b`
on the instances).  `Start` asks the first three items not to be chains AND the fourth, if an atom, to occur in
none of them.  CONJECTURE (not proved): every checked `KCert`'s frame starts are `Start` terms with four items,
or at least have read depth ≤ 3 for every `n`; and this passivity is what "no exit" means.  For comparison,
the weaker hypothesis "the first three items
are not chains" is not enough with more than four items:
`FifthArg` then gives only the passivity of the LAST item, and a
read depth of three is not implied (`S S S x1 x2 x3 →² x1 x2 (S x1 x2) x3` reads the fourth).  Whether a checked
certificate has such a frame start is not examined.  `c15` is covered only by its frame length of one.

CONSEQUENCE FOR THE ONE-LOOP CONJECTURE (hand, not Lean).  Of the certificate laws, `twin`, `src_live`,
`carried_const` rest on non-creation of variables (true for `S`, `K`, `I`); `mcert_const_increment` is
arithmetic of the certificate data (`MultiCert.cnt_add`).  None is a consequence of the `S` rule in particular.
Step 4 (the one-loop theorem) is NOT stated as proved: its "no exit" clause is the conjecture above (not `passive_of_start`, which is proved), its
"degree one" clause is `OrbitArith.degree_one` for `MCert` only, and its "class two" clause is
that `Φ` is multiplicative into the Heisenberg group (`OrbitHeis.Phi_seq`), for `MCert` only.  Nothing about universality.
-/

namespace OneLoop
open StallLaw (Tm cl trun tstep thdS ton thd targs)
open MultiCounter
open OrbitImage.VarLaw (occ occ_subst occ_itrT_inv occ_cl occ_ton occ_subst_of occ_itrT occ_trun)
open OrbitImage.OrbitLaw (Live occ_frameStart_inv ph_period live_period len_pos)
open OrbitImage.KControl (kstep krun occ_krun krun_of_trun)
open TwinLaw (RB)

local infixl:100 " ⋆ " => Tm.app

/-! ## Step 2: read depth (the frame rule) -/

/-- The last argument `m` of `t ⋆ m` is passive for `n` steps: the run of `t ⋆ m` is the run of `t`, with `m`
behind. -/
def passive (t m : Tm) (n : Nat) : Bool :=
  (List.range (n + 1)).all fun k => trun k (t ⋆ m) == (trun k t).map (· ⋆ m)


/-- The read depth of `t` over `n` steps is at most `d`: the arguments past the first `d` are passive. -/
def readDepthLE : Tm → Nat → Nat → Bool
  | .app f a, d, n => if (targs (.app f a)).length ≤ d then true else passive f a n && readDepthLE f d n
  | _, _, _ => true

def Wt : Tm := .x 0 ⋆ (cl Ex21.E ⋆ .x 0)
def fs15 : Tm := KCert.frameStart Ex15.c15 (Ex15.c15.ph 0)
def fs21a : Tm := MultiCert.MCert.frameStart Ex21.c21 (Ex21.c21.ph 0)
def fs21b : Tm := MultiCert.MCert.frameStart Ex21.c21 (Ex21.c21.ph 1)
def fs15p : Tm := KCert.frameStart OrbitImage.Genuine.c15p (OrbitImage.Genuine.c15p.ph 0)

/-- **Read depth 3 on the instances**: over the whole frame run, each frame start reads only its first three
arguments (the fourth is passive).  On `c21` depth 2 does not suffice. -/
theorem depth15 : readDepthLE fs15 3 1 = true := by decide
theorem depth21a : readDepthLE fs21a 3 8 = true := by decide
theorem depth21b : readDepthLE fs21b 3 8 = true := by decide
theorem depth15p : readDepthLE fs15p 3 1 = true := by decide
theorem depth21a_not2 : readDepthLE fs21a 2 8 = false := by decide

/-- `fs21a`, `fs21b` are `Start` terms (first three items not chains, no `x 2` in them); `fs15` is not. -/
theorem start21a : FifthArg.Start (.S ⋆ cl (S ⬝ (S ⬝ S ⬝ S))) (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0) (.x 2) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem start21b : FifthArg.Start (.S ⋆ cl (S ⬝ (S ⬝ S ⬝ S))) (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) Wt (.x 2) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem fs21a_eq : fs21a = .S ⋆ cl (S ⬝ (S ⬝ S ⬝ S)) ⋆ cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S))) ⋆ .x 0 ⋆ .x 2 := by decide
theorem fs21b_eq : fs21b = .S ⋆ cl (S ⬝ (S ⬝ S ⬝ S)) ⋆ cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S))) ⋆ Wt ⋆ .x 2 := by decide
theorem fs15_not_start : FifthArg.chain (.S ⋆ (.S ⋆ .S)) = true ∧ FifthArg.chain (.S ⋆ .S) = true := ⟨rfl, rfl⟩
theorem fs15_eq_fs15p : fs15 = fs15p := by decide
theorem w_read_later : readDepthLE fs15 3 3 = false := by decide

/-- Under `FifthArg.Start` the last argument is passive for every number of steps (`InputBlind.run_last`,
`run_app`).  It applies to `fs21a`, `fs21b`, not to `fs15`.  The last argument of a `Start` term is passive
for every number of steps. -/
theorem passive_of_start {f su a m : Tm} (hst : FifthArg.Start f su a m) (n : Nat) :
    trun n (f ⋆ su ⋆ a ⋆ m) = (trun n (f ⋆ su ⋆ a)).map (· ⋆ m) := by
  cases h : trun n (f ⋆ su ⋆ a) with
  | some u => exact InputBlind.run_app m h
  | none =>
    cases h' : trun n (f ⋆ su ⋆ a ⋆ m) with
    | none => rfl
    | some v =>
      obtain ⟨u₀, h0, _⟩ := InputBlind.run_last (FifthArg.start_inv hst) h'
      rw [h0] at h; cases h

/-! ## Step 1 (restated): the adjacency half, on the instances -/


/-- `c15`: the frame's one step leaves `x1, SS x1` at indices 1, 2: slot 1 is the born twin `b c`,
slot 0 = `S S x1` is the head spine ending in its left twin `c = x1`, and `RB x1 (SS x1)`. -/
theorem end15 : (trun 1 fs15).map targs = some [.S, .x 1, .S ⋆ .S ⋆ .x 1, cl Ex15.W] := by decide
theorem rb15 : RB (.x 1) (.S ⋆ .S ⋆ .x 1) := .app _ (.refl _)

/-- `c21`, phase 0 → 1: the frame ends with items `Wt, Wt (x0 Wt), …`: the next template's `Y (E Y)` and `fz`;
`RB Wt fz`.  `fz` was born at step 6 as `b c` (`b = Wt`, `c = x0 Wt`); `c` was copied at step 7 and a copy consumed at
step 8, releasing
`Wt` into index 0; `fz` itself is the copied third argument of step 8. -/
theorem end21a : (trun 8 fs21a).map (fun t => (targs t).take 2) = some [Wt, Wt ⋆ (.x 0 ⋆ Wt)] := by decide
theorem born21a : (trun 6 fs21a).map (fun t => ((targs t).drop 2).take 2) =
    some [.x 0 ⋆ Wt, Wt ⋆ (.x 0 ⋆ Wt)] := by decide
theorem rb21 : RB Wt (Wt ⋆ (.x 0 ⋆ Wt)) := .app _ (.app _ (.refl _))

/-- `fs15` spelled out, and it is not a `Start` term: its first item `S (S S)` is a chain. -/
theorem fs15_eq : fs15 = .S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ .S) ⋆ .x 1 ⋆ cl Ex15.W := by decide
theorem not_start15 : ¬ FifthArg.Start (.S ⋆ (.S ⋆ .S)) (.S ⋆ .S) (.x 1) (cl Ex15.W) := fun h => by cases h.cf

/-- On the `c21` frames the fourth item is passive for EVERY number of steps. -/
theorem passive21a (n : Nat) : trun n fs21a =
    (trun n (.S ⋆ cl (S ⬝ (S ⬝ S ⬝ S)) ⋆ cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S))) ⋆ .x 0)).map (· ⋆ .x 2) := by
  rw [fs21a_eq]; exact passive_of_start start21a n
theorem passive21b (n : Nat) : trun n fs21b =
    (trun n (.S ⋆ cl (S ⬝ (S ⬝ S ⬝ S)) ⋆ cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S))) ⋆ Wt)).map (· ⋆ .x 2) := by
  rw [fs21b_eq]; exact passive_of_start start21b n

/-- At the end of `c21`'s frame, items 1, 2 are the twin pair of the LAST step: `fz` was its copied third
argument. -/
theorem last21a : (trun 8 fs21a).map (fun t => ((targs t).drop 1).take 2) =
    some [Wt ⋆ (.x 0 ⋆ Wt), .S ⋆ (.x 0 ⋆ Wt) ⋆ (Wt ⋆ (.x 0 ⋆ Wt))] := by decide

/-- `Wt` is not built over `x0 Wt`: the conclusion of `TwinLaw.twin` for the step-6 birth does not describe the
frame end (its tracking hypothesis ended at step 8). -/
theorem not_rb21 : ¬ RB (.x 0 ⋆ Wt) Wt := by
  intro h
  generalize hw : Wt = w at h
  cases h with
  | app b h' =>
    cases hw
    cases h' with
    | app b' h'' => cases h''

/-! ## Step 1 (general): what the certificate twin law uses -/

/-- The term-level content of a frame test: the frame run creates no slot variable. -/
def NoNewVar (c : KCert) : Prop :=
  ∀ i l, occ l (c.frameEnd (c.ph i) (c.ph (i + 1))) = true → occ l (c.frameStart (c.ph i)) = true

/-- The side conditions of `PhaseOk` on the sources. -/
def SrcOk (c : KCert) : Prop :=
  ∀ i j, j < c.k → (c.ph i).srcAt j < c.k ∧ c.cx ((c.ph i).srcAt j) = c.cx j ∧ c.bs ((c.ph i).srcAt j) = c.bs j

/-- `OrbitLaw.src_live` from the two ingredients alone. -/
theorem src_live_of (c : KCert) (hv : NoNewVar c) (hs : SrcOk c) (i j : Nat) (hl : Live c (i + 1) j) :
    Live c i ((c.ph i).srcAt j) ∧ (c.ph i).srcAt j ≠ (c.ph i).drv ∧
      c.cx ((c.ph i).srcAt j) = c.cx j ∧ c.bs ((c.ph i).srcAt j) = c.bs j := by
  obtain ⟨hj, ho, hvar⟩ := hl
  have hs' := hs i j hj
  have h1 : occ ((c.ph i).srcAt j) (c.frameEnd (c.ph i) (c.ph (i + 1))) = true := by
    apply occ_ton
    apply occ_subst_of _ _ _ j ho
    simp only [subK, if_pos hj]
    exact occ_itrT _ _ _ hvar (by simp [occ]) _
  have h2 := hv i _ h1
  obtain ⟨t1, t2⟩ := occ_frameStart_inv c _ _ h2 hs'.1
  exact ⟨⟨hs'.1, t1, by rw [hs'.2.1]; exact hvar⟩, t2, hs'.2.1, hs'.2.2⟩

theorem live_back_of (c : KCert) (hv : NoNewVar c) (hs : SrcOk c) (i : Nat) : ∀ (n j : Nat),
    Live c (i + n + 1) j → ∃ j', Live c i j' ∧ j' ≠ (c.ph i).drv ∧ c.cx j' = c.cx j ∧ c.bs j' = c.bs j
  | 0, j, hl => by
    have s := src_live_of c hv hs i j hl
    exact ⟨_, s.1, s.2.1, s.2.2.1, s.2.2.2⟩
  | n + 1, j, hl => by
    have s := src_live_of c hv hs (i + n + 1) j hl
    obtain ⟨j', a, b, e1, e2⟩ := live_back_of c hv hs i n _ s.1
    exact ⟨j', a, b, e1.trans s.2.2.1, e2.trans s.2.2.2⟩

/-- **The certificate twin law from no-new-variable alone.**  With `0 < len`, `NoNewVar` and `SrcOk`, every live
slot has a live twin other than the driver with the same context and base.  No adjacency law is used. -/
theorem twin_of (c : KCert) (hlen : 0 < c.len) (hv : NoNewVar c) (hs : SrcOk c) (i j : Nat)
    (hl : Live c i j) : ∃ j', Live c i j' ∧ j' ≠ (c.ph i).drv ∧ c.cx j' = c.cx j ∧ c.bs j' = c.bs j := by
  have e : i + (c.len - 1) + 1 = i + c.len * 1 := by rw [Nat.mul_one]; omega
  have hl' : Live c (i + (c.len - 1) + 1) j := by rw [e]; exact (live_period c i 1 j).2 hl
  exact live_back_of c hv hs i (c.len - 1) j hl'

/-- A checked certificate has both ingredients (so `OrbitLaw.twin` is `twin_of`). -/
theorem noNewVar_of_check (c : KCert) {t : Term} (hc : check c t = true) : NoNewVar c := by
  intro i l h
  exact occ_trun _ (c.phaseOk_all hc i).2.2.2.2.2.1 h

theorem srcOk_of_check (c : KCert) {t : Term} (hc : check c t = true) : SrcOk c :=
  fun i j hj => (c.phaseOk_all hc i).2.2.2.2.2.2.2.1 j hj

theorem twin_S (c : KCert) {t : Term} (hc : check c t = true) (i j : Nat) (hl : Live c i j) :
    ∃ j', Live c i j' ∧ j' ≠ (c.ph i).drv ∧ c.cx j' = c.cx j ∧ c.bs j' = c.bs j :=
  twin_of c (len_pos hc) (noNewVar_of_check c hc) (srcOk_of_check c hc) i j hl

/-! ## Step 3: control.  The frame test with the rules of `K` and `I`. -/

/-- The frame test of phase `i` under `krun`, with the source side conditions. -/
def FrameOkK (c : KCert) (i : Nat) : Prop :=
  krun (c.ph i).frameLen (c.frameStart (c.ph i)) = some (c.frameEnd (c.ph i) (c.ph (i + 1))) ∧
  ∀ j, j < c.k → (c.ph i).srcAt j < c.k ∧ c.cx ((c.ph i).srcAt j) = c.cx j ∧ c.bs ((c.ph i).srcAt j) = c.bs j

/-- **The twin law survives `K` and `I`**: a `K` or `I` step creates no variable either (`occ_krun`). -/
theorem twin_K (c : KCert) (hlen : 0 < c.len) (h : ∀ i, FrameOkK c i) (i j : Nat) (hl : Live c i j) :
    ∃ j', Live c i j' ∧ j' ≠ (c.ph i).drv ∧ c.cx j' = c.cx j ∧ c.bs j' = c.bs j :=
  twin_of c hlen (fun i _ ho => occ_krun _ (h i).1 ho) (fun i j hj => (h i).2 j hj) i j hl

/-- The `S`-only frame test implies the `K` one (`krun_of_trun`), so `twin_K` covers every checked certificate. -/
theorem frameOkK_of_check (c : KCert) {t : Term} (hc : check c t = true) (i : Nat) : FrameOkK c i :=
  ⟨krun_of_trun (c.phaseOk_all hc i).2.2.2.2.2.1, (c.phaseOk_all hc i).2.2.2.2.2.2.2.1⟩

end OneLoop
