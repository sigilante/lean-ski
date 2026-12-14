import Ski.RoundCert
import Ski.SpineLift
open Term

/-!
# MultiCert: round certificates with a cyclic list of phases

`RoundCert` certifies a head run with ONE live template: a counter of `ctx`-layers over a base is pumped down
by a fixed open block, and a fixed open frame between passes builds the next counter.  Here the passes cycle
through a list of PHASES, each with its own live template, block and frame; frame `i` maps phase `i`'s template
(counter consumed) to phase `i + 1`'s template (indices mod the number of phases).

DATA (`MCert`).  One counter context `ctx` (every variable is the hole) and base `A`: `X 0 = A`,
`X (m + 1) = ctx[X m]`.  Each `Phase` carries, in the variables `x 0 = g`, `x 1 = Y`, `x 2 = Z` of `RoundCert`:
* `top`, `blockLen`, `zn`, `push`: the block, exactly as in `RoundCert` (checked by the same open run);
* `frameLen`, `cY`, `ga`, `yb`, `fz`, `fpush`: the frame.  Checked: the open run of `frameLen` steps from
  `top` with `g := A`, `Y := ctx^cY[x 0]` ends at the NEXT phase's `top` with `g := ctx^ga[x 0]`,
  `Y := ctx^yb[x 0]`, `Z := fz`, applied to `fpush`; also `frameLen ≥ 1` and `cY (next) ≤ yb`.
The ROUND STATE of phase `i` with parameter `n` is `R i n Z rs`: phase `i`'s template at `g = A`,
`Y = X (n + cY i)`, applied to `rs`.  The transient: the closed head run of `trLen` steps from `t` ends at
`R 0 n0 z0 rs0` for some `rs0` (found by `RoundCert.peel`).  `check c t` is a finite conjunction of
decidable tests.

PROVED (generic, once):
* `phase`: from `R i n Z rs`, the frame of phase `i`, then `n + ga i` blocks of phase `i + 1`, reach
  `R (i + 1) (nxt i n) …` in `phaseLen i n = frameLen i + blockLen (i + 1) * (n + ga i)` head steps, with
  `nxt i n = n + yb i - cY (i + 1)`; the old rest `rs` is never read.
* `multi`: `k` consecutive phases; `cycle`: one full cycle (`k = len`) returns to phase 0 with the parameter
  grown by `drift` (independent of `n`), in `lenK 0 len n` steps, for every `n`, `Z`, `rs`.
* `run`: `check c t = true → ∀ r, Hd (steps r) t (R r (nAt r) …)`; `endless`: `check c t = true → Race.Endless t`.
* `check_ofRound`: a checked `RoundCert` certificate gives a checked one-phase `MCert` (`cY = ga = 0`,
  `yb = 1`) with the same steps (`steps_ofRound`).
INSTANCES.  Spines 21, 32, 36 of the listed PERIODIC findings (`t21`, `t32`, `t36`; indices of
`notes/scratch-2026-12-13/tropical/tests/cat_extract.json`), for which no one-phase
certificate was derived (`notes/P1-certs-report.md`): each has a two-phase certificate at its
census node (path `[]`), checked through `SpineLift.checkPath` by `decide +kernel`;
`sound` gives `¬ Ncfp.Normalizing t ∧ RoundLaw c [] t`.  In all three the parameter grows by one per cycle
(`drift_21_32_36`), and one cycle from parameter `n` takes `37 + 16 n`, `10 + 4 n`, `12 + 4 n` head steps
(`cycleLen_21_32_36`).

NOT CLAIMED.  Nothing about any term other than those certified below, and nothing about a census class as a
whole.  `check` is sufficient, not necessary.  The theorems are about the head run `Hd` of the end node.
-/

namespace MultiCert
open ParityStack (Hd runH)
open SteeredLoop (on)
open StallLaw (Tm cl inst trun ton lift inst_ton inst_cl)
open RoundCert (subst fill env3 sub3 inst_subst inst_fill inst_x env_sub3 env3_hi peel peel_sound)

/-- `itrT ctx t k`: the context `ctx` applied `k` times to the open term `t`. -/
def itrT (ctx t : Tm) : Nat → Tm
  | 0 => t
  | k + 1 => fill ctx (itrT ctx t k)

/-- One phase: live template, block, and the frame into the next phase's template. -/
structure Phase where
  top : Tm
  blockLen : Nat
  zn : Tm
  push : List Tm
  frameLen : Nat
  /-- `Y` at the frame start is `ctx^cY[x 0]`. -/
  cY : Nat
  /-- `g` at the frame end (the next phase's counter) is `ctx^ga[x 0]`. -/
  ga : Nat
  /-- `Y` at the frame end is `ctx^yb[x 0]`. -/
  yb : Nat
  fz : Tm
  fpush : List Tm

instance : Inhabited Phase := ⟨⟨.S, 0, .S, [], 0, 0, 0, 0, .S, []⟩⟩

/-- The instance of a phase's live template. -/
def Phase.topI (p : Phase) (g Y Z : Term) : Term := inst (env3 g Y Z) p.top

/-- A multi-phase certificate. -/
structure MCert where
  ctx : Tm
  base : Term
  phases : List Phase
  trLen : Nat
  n0 : Nat
  z0 : Term

namespace MCert
variable (c : MCert)

def len : Nat := c.phases.length

/-- Phase `i`, indices taken mod `len`. -/
def ph (i : Nat) : Phase := c.phases.getD (i % c.len) default

/-- The `RoundCert` view of a phase's block (frame and transient fields unused). -/
def rc (p : Phase) : RoundCert.Cert :=
  { ctx := c.ctx, base := c.base, top := p.top, blockLen := p.blockLen, zn := p.zn, push := p.push,
    frameLen := 0, fz := .S, fpush := [], trLen := 0, m0 := 0, z0 := .S }

def itr (b : Term) : Nat → Term
  | 0 => b
  | j + 1 => inst (fun _ => itr b j) c.ctx

/-- The counter `X m`. -/
def X (m : Nat) : Term := c.itr c.base m

/-- The round state of phase `i` with parameter `n`. -/
def R (i n : Nat) (Z : Term) (rs : List Term) : Term :=
  on ((c.ph i).topI c.base (c.X (n + (c.ph i).cY)) Z) rs

def frameStart (p : Phase) : Tm := subst (sub3 (cl c.base) (itrT c.ctx (.x 0) p.cY) (.x 2)) p.top

def frameEnd (p q : Phase) : Tm :=
  ton (subst (sub3 (itrT c.ctx (.x 0) p.ga) (itrT c.ctx (.x 0) p.yb) p.fz) q.top) p.fpush

/-- The tests for phase `i`: its block, its frame into phase `i + 1`, `frameLen ≥ 1`, `cY (i + 1) ≤ yb i`. -/
def phaseOk (i : Nat) : Bool :=
  decide (trun (c.ph i).blockLen (c.rc (c.ph i)).blockStart = some (c.rc (c.ph i)).blockEnd) &&
  decide (trun (c.ph i).frameLen (c.frameStart (c.ph i)) = some (c.frameEnd (c.ph i) (c.ph (i + 1)))) &&
  decide (0 < (c.ph i).frameLen) &&
  decide ((c.ph (i + 1)).cY ≤ (c.ph i).yb)

end MCert

/-- The checker: a nonempty phase list, every phase's tests, and the transient. -/
def check (c : MCert) (t : Term) : Bool :=
  decide (0 < c.len) &&
  (List.range c.len).all c.phaseOk &&
  ((runH c.trLen t).bind (peel (c.R 0 c.n0 c.z0 []))).isSome

namespace MCert
variable (c : MCert)

theorem ph_mod (i : Nat) : c.ph (i % c.len) = c.ph i := by
  simp only [ph, Nat.mod_mod]

theorem ph_succ_mod (i : Nat) : c.ph (i % c.len + 1) = c.ph (i + 1) := by
  simp only [ph]; congr 1; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem ph_add_len (i : Nat) : c.ph (i + c.len) = c.ph i := by
  simp only [ph, Nat.add_mod_right]

theorem phaseOk_mod (i : Nat) : c.phaseOk (i % c.len) = c.phaseOk i := by
  simp only [phaseOk, ph_mod, ph_succ_mod]

/-- Every phase passes its tests, for every index (indices mod `len`). -/
theorem phaseOk_all {t : Term} (h : check c t = true) (i : Nat) : c.phaseOk i = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  rw [← phaseOk_mod]
  exact h.1.2 _ (Nat.mod_lt _ h.1.1)

theorem inst_itrT (e : Nat → Term) : ∀ k, inst e (itrT c.ctx (.x 0) k) = c.itr (e 0) k
  | 0 => rfl
  | k + 1 => by
    show inst e (fill c.ctx (itrT c.ctx (.x 0) k)) = _
    rw [inst_fill, inst_itrT e k]; rfl

theorem itr_add (b : Term) (n : Nat) : ∀ k, c.itr (c.itr b n) k = c.itr b (n + k)
  | 0 => rfl
  | k + 1 => by
    show inst (fun _ => c.itr (c.itr b n) k) c.ctx = inst (fun _ => c.itr b (n + k)) c.ctx
    rw [itr_add b n k]

theorem rc_itr (p : Phase) (b : Term) : ∀ j, (c.rc p).itr b j = c.itr b j
  | 0 => rfl
  | j + 1 => by
    show inst (fun _ => (c.rc p).itr b j) c.ctx = inst (fun _ => c.itr b j) c.ctx
    rw [rc_itr p b j]

theorem on_append (t : Term) (l r : List Term) : on t (l ++ r) = on (on t l) r := List.foldl_append ..

/-- **Frame**, closed form, under any `X`, `Z` and further arguments. -/
theorem frame (p q : Phase) (hf : trun p.frameLen (c.frameStart p) = some (c.frameEnd p q)) (Xt Z : Term)
    (rs : List Term) :
    Hd p.frameLen (on (p.topI c.base (c.itr Xt p.cY) Z) rs)
      (on (q.topI (c.itr Xt p.ga) (c.itr Xt p.yb) (inst (env3 Xt .S Z) p.fz))
        (p.fpush.map (inst (env3 Xt .S Z)) ++ rs)) := by
  have h := (lift (env3 Xt .S Z) hf).apps rs
  have e1 : inst (env3 Xt .S Z) (c.frameStart p) = p.topI c.base (c.itr Xt p.cY) Z := by
    simp only [frameStart, Phase.topI, inst_subst, env_sub3 _ _ _ _ (env3_hi Xt .S Z), inst_cl, inst_itrT, inst_x]
    rfl
  have e2 : inst (env3 Xt .S Z) (c.frameEnd p q) =
      on (q.topI (c.itr Xt p.ga) (c.itr Xt p.yb) (inst (env3 Xt .S Z) p.fz)) (p.fpush.map (inst (env3 Xt .S Z))) := by
    simp only [frameEnd, inst_ton, Phase.topI, inst_subst, env_sub3 _ _ _ _ (env3_hi Xt .S Z), inst_itrT]
    rfl
  rw [e1, e2] at h
  rw [on_append]; exact h

/-- The parameter after phase `i`. -/
def nxt (i n : Nat) : Nat := n + (c.ph i).yb - (c.ph (i + 1)).cY

/-- The head steps of phase `i` from parameter `n`: its frame, then `n + ga i` blocks of phase `i + 1`. -/
def phaseLen (i n : Nat) : Nat := (c.ph i).frameLen + (c.ph (i + 1)).blockLen * (n + (c.ph i).ga)

/-- The rotating entry and the rest after phase `i` (the old rest at the bottom). -/
def phaseOut (i n : Nat) (Z : Term) (rs : List Term) : Term × List Term :=
  let Zf := inst (env3 (c.X n) .S Z) (c.ph i).fz
  let p := (c.rc (c.ph (i + 1))).lo c.base (c.X (n + (c.ph i).yb)) (n + (c.ph i).ga) Zf
  (p.1, p.2 ++ (c.ph i).fpush.map (inst (env3 (c.X n) .S Z)) ++ rs)

/-- **Phase law**: from `R i n Z rs`, the frame of phase `i` then `n + ga i` blocks of phase `i + 1`. -/
theorem phase (h : ∀ i, c.phaseOk i = true) (i n : Nat) (Z : Term) (rs : List Term) :
    Hd (c.phaseLen i n) (c.R i n Z rs) (c.R (i + 1) (c.nxt i n) (c.phaseOut i n Z rs).1 (c.phaseOut i n Z rs).2) := by
  have hi := h i
  have hj := h (i + 1)
  simp only [phaseOk, Bool.and_eq_true, decide_eq_true_eq] at hi hj
  obtain ⟨⟨⟨_, hf⟩, _⟩, hc⟩ := hi
  obtain ⟨⟨⟨hb, _⟩, _⟩, _⟩ := hj
  have h1 := c.frame (c.ph i) (c.ph (i + 1)) hf (c.X n) Z rs
  have h2 := (c.rc (c.ph (i + 1))).loop hb c.base (c.X (n + (c.ph i).yb)) (n + (c.ph i).ga)
    (inst (env3 (c.X n) .S Z) (c.ph i).fz) ((c.ph i).fpush.map (inst (env3 (c.X n) .S Z)) ++ rs)
  rw [rc_itr] at h2
  have eX : ∀ k, c.itr (c.X n) k = c.X (n + k) := fun k => c.itr_add c.base n k
  simp only [eX] at h1
  have h3 := h1.trans h2
  have eY : c.nxt i n + (c.ph (i + 1)).cY = n + (c.ph i).yb := by simp only [nxt]; omega
  simp only [R, phaseOut, phaseLen, eY, List.append_assoc]
  exact h3

/-- `k` phases from phase `i`: the parameter, the step count, and the output. -/
def cnt : Nat → Nat → Nat → Nat
  | _, 0, n => n
  | i, k + 1, n => cnt (i + 1) k (c.nxt i n)

def lenK : Nat → Nat → Nat → Nat
  | _, 0, _ => 0
  | i, k + 1, n => c.phaseLen i n + lenK (i + 1) k (c.nxt i n)

def outK : Nat → Nat → Nat → Term → List Term → Term × List Term
  | _, 0, _, Z, rs => (Z, rs)
  | i, k + 1, n, Z, rs => outK (i + 1) k (c.nxt i n) (c.phaseOut i n Z rs).1 (c.phaseOut i n Z rs).2

/-- **`k` phases** in a row. -/
theorem multi (h : ∀ i, c.phaseOk i = true) : ∀ (k i n : Nat) (Z : Term) (rs : List Term),
    Hd (c.lenK i k n) (c.R i n Z rs) (c.R (i + k) (c.cnt i k n) (c.outK i k n Z rs).1 (c.outK i k n Z rs).2)
  | 0, i, n, Z, rs => Hd.refl _
  | k + 1, i, n, Z, rs => by
    have h2 := multi h k (i + 1) (c.nxt i n) (c.phaseOut i n Z rs).1 (c.phaseOut i n Z rs).2
    rw [show i + 1 + k = i + (k + 1) by omega] at h2
    exact (c.phase h i n Z rs).trans h2

theorem R_period (i : Nat) : c.R (i + c.len) = c.R i := by
  funext n Z rs; simp only [R, ph_add_len]

/-- The growth of the parameter over one cycle. -/
def drift : Nat := c.cnt 0 c.len 0

theorem cnt_add (h : ∀ i, c.phaseOk i = true) : ∀ (k i n : Nat), c.cnt i k n = n + c.cnt i k 0
  | 0, _, _ => by simp only [cnt]; omega
  | k + 1, i, n => by
    have hc : (c.ph (i + 1)).cY ≤ (c.ph i).yb := by
      have := h i; simp only [phaseOk, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.2
    simp only [cnt]
    rw [cnt_add h k (i + 1) (c.nxt i n), cnt_add h k (i + 1) (c.nxt i 0)]
    simp only [nxt]; omega

/-- **Cycle law**: one full cycle from phase 0, for every parameter `n`, rotating entry `Z` and rest `rs`,
returns to phase 0 with the parameter grown by `drift`. -/
theorem cycle (h : ∀ i, c.phaseOk i = true) (n : Nat) (Z : Term) (rs : List Term) :
    Hd (c.lenK 0 c.len n) (c.R 0 n Z rs)
      (c.R 0 (n + c.drift) (c.outK 0 c.len n Z rs).1 (c.outK 0 c.len n Z rs).2) := by
  have h1 := c.multi h c.len 0 n Z rs
  rw [c.cnt_add h, show 0 + c.len = 0 + c.len from rfl, c.R_period 0] at h1
  exact h1

/-- The rest at the end of the transient (empty if the check fails). -/
def rs0 (t : Term) : List Term := ((runH c.trLen t).bind (peel (c.R 0 c.n0 c.z0 []))).getD []

/-- The parameter at the start of phase `r` of the run. -/
def nAt : Nat → Nat
  | 0 => c.n0
  | r + 1 => c.nxt r (nAt r)

/-- The rotating entry and rest at the start of phase `r`. -/
def stateAt (t : Term) : Nat → Term × List Term
  | 0 => (c.z0, c.rs0 t)
  | r + 1 => c.phaseOut r (c.nAt r) (stateAt t r).1 (stateAt t r).2

/-- The step count at the start of phase `r`. -/
def steps : Nat → Nat
  | 0 => c.trLen
  | r + 1 => steps r + c.phaseLen r (c.nAt r)

theorem transient {t : Term} (h : ((runH c.trLen t).bind (peel (c.R 0 c.n0 c.z0 []))).isSome = true) :
    Hd c.trLen t (c.R 0 c.n0 c.z0 (c.rs0 t)) := by
  cases hr : runH c.trLen t with
  | none => simp [hr] at h
  | some u =>
    cases hp : peel (c.R 0 c.n0 c.z0 []) u with
    | none => simp [hr, hp] at h
    | some l =>
      have e : c.R 0 c.n0 c.z0 (c.rs0 t) = u := by
        have := peel_sound _ hp
        simp only [rs0, hr, hp, Option.bind_some, Option.getD_some]
        rw [← this]; simp only [R, on, List.foldl_nil]
      rw [e]; exact Hd.of_runH hr

end MCert

open MCert

/-- **Soundness**: a checked certificate gives the whole run, phase by phase. -/
theorem run {c : MCert} {t : Term} (h : check c t = true) :
    ∀ r, Hd (c.steps r) t (c.R r (c.nAt r) (c.stateAt t r).1 (c.stateAt t r).2) := by
  have hall := c.phaseOk_all h
  simp only [check, Bool.and_eq_true] at h
  intro r
  induction r with
  | zero => exact c.transient h.2
  | succ r ih => exact ih.trans (c.phase hall r _ _ _)

theorem steps_ge {c : MCert} (h : ∀ i, c.phaseOk i = true) : ∀ r, r ≤ c.steps r
  | 0 => Nat.zero_le _
  | r + 1 => by
    have := steps_ge h r
    have hf : 0 < (c.ph r).frameLen := by
      have := h r; simp only [phaseOk, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.2
    simp only [steps, phaseLen]; omega

/-- **Soundness, divergence**: a checked certificate gives an endless head run. -/
theorem endless {c : MCert} {t : Term} (h : check c t = true) : Race.Endless t := by
  intro j
  have hr := (run h (j + 1)).iter
  exact hr.2 j (by have := steps_ge (c.phaseOk_all h) (j + 1); omega)

/-! ## The one-phase case is `RoundCert` -/

/-- A `RoundCert` certificate as a one-phase `MCert` (`cY = ga = 0`, `yb = 1`). -/
def ofRound (c : RoundCert.Cert) : MCert :=
  { ctx := c.ctx, base := c.base,
    phases := [{ top := c.top, blockLen := c.blockLen, zn := c.zn, push := c.push, frameLen := c.frameLen,
                 cY := 0, ga := 0, yb := 1, fz := c.fz, fpush := c.fpush }],
    trLen := c.trLen, n0 := c.m0, z0 := c.z0 }

theorem ofRound_ph (c : RoundCert.Cert) (i : Nat) : (ofRound c).ph i =
    { top := c.top, blockLen := c.blockLen, zn := c.zn, push := c.push, frameLen := c.frameLen,
      cY := 0, ga := 0, yb := 1, fz := c.fz, fpush := c.fpush } := by
  simp only [ph, len, ofRound, List.length_singleton, Nat.mod_one]; rfl

theorem ofRound_itr (c : RoundCert.Cert) (b : Term) : ∀ j, (ofRound c).itr b j = c.itr b j
  | 0 => rfl
  | j + 1 => by
    show inst (fun _ => (ofRound c).itr b j) c.ctx = inst (fun _ => c.itr b j) c.ctx
    rw [ofRound_itr c b j]

/-- **Consistency**: a checked `RoundCert` certificate gives a checked one-phase `MCert`. -/
theorem check_ofRound {c : RoundCert.Cert} {t : Term} (h : RoundCert.check c t = true) :
    check (ofRound c) t = true := by
  have hR : (ofRound c).R 0 c.m0 c.z0 [] = c.R c.m0 c.z0 [] := by
    simp only [MCert.R, ofRound_ph, MCert.X, ofRound_itr]; rfl
  simp only [RoundCert.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb, hf⟩, h0⟩, ht⟩ := h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, MCert.phaseOk, ofRound_ph]
  refine ⟨⟨by simp [MCert.len, ofRound], fun _ _ => ⟨⟨⟨hb, hf⟩, h0⟩, Nat.zero_le 1⟩⟩, ?_⟩
  show ((runH c.trLen t).bind (peel ((ofRound c).R 0 c.m0 c.z0 []))).isSome = true
  rw [hR]; exact ht

/-- The one-phase run has `RoundCert`'s step counts. -/
theorem steps_ofRound (c : RoundCert.Cert) : ∀ r, (ofRound c).steps r = c.steps r := by
  have hn : ∀ r, (ofRound c).nAt r = c.m0 + r := by
    intro r; induction r with
    | zero => rfl
    | succ r ih => simp only [MCert.nAt, MCert.nxt, ofRound_ph, ih]; omega
  intro r; induction r with
  | zero => rfl
  | succ r ih => simp only [MCert.steps, RoundCert.Cert.steps, MCert.phaseLen, ofRound_ph, hn, ih, Nat.add_zero]

/-! ## Certificates at nodes of listed terms -/

open SpineLift (follow checkPath Below)

/-- What a checked multi-phase certificate `c` at the end of the path `p` gives about `t`: the end node `v`
is reached from `t` (`Below`) and its head run is given phase by phase (`run`); every phase from every
parameter obeys the phase law (`MCert.phase`), and every cycle the cycle law (`MCert.cycle`). -/
def RoundLaw (c : MCert) (p : List (Nat × Nat)) (t : Term) : Prop :=
  (∃ v, follow p t = some v ∧ Below t v ∧
    ∀ r, Hd (c.steps r) v (c.R r (c.nAt r) (c.stateAt v r).1 (c.stateAt v r).2)) ∧
  (∀ i n (Z : Term) (rs : List Term),
    Hd (c.phaseLen i n) (c.R i n Z rs) (c.R (i + 1) (c.nxt i n) (c.phaseOut i n Z rs).1 (c.phaseOut i n Z rs).2)) ∧
  (∀ n (Z : Term) (rs : List Term),
    Hd (c.lenK 0 c.len n) (c.R 0 n Z rs) (c.R 0 (n + c.drift) (c.outK 0 c.len n Z rs).1 (c.outK 0 c.len n Z rs).2))

/-- **Soundness, combined.**  If the path `p` runs in `t` and its end node passes `check c`, then `t` has no
normal form and the round law of `c` holds at that node. -/
theorem sound {c : MCert} {p : List (Nat × Nat)} {t : Term}
    (h : checkPath (fun v => check c v) p t = true) : ¬ Ncfp.Normalizing t ∧ RoundLaw c p t := by
  refine ⟨SpineLift.checkPath_sound (fun _ hv => endless hv) h, ?_⟩
  unfold checkPath at h
  cases hv : follow p t with
  | none => rw [hv] at h; cases h
  | some v =>
    rw [hv] at h
    have hall := c.phaseOk_all h
    exact ⟨⟨v, hv, SpineLift.follow_sound hv, run h⟩, c.phase hall, c.cycle hall⟩

/-! ## Instances: spines 21, 32, 36 of the listed PERIODIC findings

Terms and census paths from `notes/scratch-2026-12-13/tropical/tests/cat_extract.json` (`periodic`, indices 21,
32, 36); the certificate data was proposed by `notes/checks/p1/phase/derive_multi.py` from the trace of each node
and is checked here by `decide +kernel`. -/

open StallLaw (Tm cl)

/-- Open application, for the certificate data. -/
abbrev ap (f a : Tm) : Tm := .app f a

/-- `S(S(S(S(SS)SS)))SSS`, path `[]`. -/
def t21 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S ⬝ S))) ⬝ S ⬝ S ⬝ S

def c21 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))
  phases := [
    { top := ap (ap (ap (cl (S ⬝ S)) (.x 2)) (.x 0)) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1))
      blockLen := 8
      zn := cl (S ⬝ (S ⬝ S))
      push := [ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1)), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1)), ap (ap (.x 2) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1))]
      frameLen := 15
      cY := 0
      ga := 0
      yb := 1
      fz := .x 2
      fpush := [ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)), ap (ap (cl (S ⬝ (S ⬝ S))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))), ap (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))), ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)), ap (ap (.x 2) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))] },
    { top := ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (.x 1)
      blockLen := 8
      zn := .x 2
      push := [ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (.x 1), ap (ap (cl (S ⬝ (S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))) (.x 1), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))) (.x 1)]
      frameLen := 14
      cY := 0
      ga := 0
      yb := 0
      fz := cl (S ⬝ (S ⬝ S))
      fpush := [ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)), ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0), ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0), ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))))) (.x 0)] }]
  trLen := 14
  n0 := 0
  z0 := S ⬝ (S ⬝ S)

theorem check21 : checkPath (fun v => check c21 v) [] t21 = true := by decide +kernel

/-- Spine 21 of the listed PERIODIC findings: `S(S(S(S(SS)SS)))SSS` has no normal form; the node at path `[]` has the multi-phase round law of
`c21` (2 phases; phase 0: block 8, frame 15 (cY 0, ga 0, yb 1); phase 1: block 8, frame 14 (cY 0, ga 0, yb 0); transient 14 steps to parameter 0). -/
theorem spine21 : ¬ Ncfp.Normalizing t21 ∧ RoundLaw c21 [] t21 := sound check21

/-- `S(S(S(SSS)))(SS)(SS)S`, path `[]`. -/
def t32 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S))) ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S

def c32 : MCert where
  ctx := ap (cl (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))
  phases := [
    { top := ap (ap (ap (cl (S ⬝ S)) (.x 2)) (.x 0)) (.x 1)
      blockLen := 2
      zn := cl (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)))
      push := [ap (ap (.x 2) (ap (cl (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (.x 0))) (.x 1)]
      frameLen := 3
      cY := 0
      ga := 0
      yb := 0
      fz := cl (S ⬝ S ⬝ (S ⬝ S))
      fpush := [ap (ap (.x 2) (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))))) (.x 0)] },
    { top := ap (ap (ap (cl (S ⬝ S)) (.x 2)) (.x 0)) (ap (cl (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (.x 1))
      blockLen := 2
      zn := cl (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)))
      push := [ap (ap (.x 2) (ap (cl (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (.x 1))]
      frameLen := 7
      cY := 0
      ga := 0
      yb := 1
      fz := cl (S ⬝ S ⬝ (S ⬝ S))
      fpush := [ap (cl (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (.x 0)), ap (ap (cl (S ⬝ S ⬝ (S ⬝ S))) (ap (cl (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (.x 2) (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (.x 0))] }]
  trLen := 9
  n0 := 1
  z0 := S ⬝ S ⬝ (S ⬝ S)

theorem check32 : checkPath (fun v => check c32 v) [] t32 = true := by decide +kernel

/-- Spine 32 of the listed PERIODIC findings: `S(S(S(SSS)))(SS)(SS)S` has no normal form; the node at path `[]` has the multi-phase round law of
`c32` (2 phases; phase 0: block 2, frame 3 (cY 0, ga 0, yb 0); phase 1: block 2, frame 7 (cY 0, ga 0, yb 1); transient 9 steps to parameter 1). -/
theorem spine32 : ¬ Ncfp.Normalizing t32 ∧ RoundLaw c32 [] t32 := sound check32

/-- `S(S(SS(SS)))(SS)(SS)S`, path `[]`. -/
def t36 : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S

def c36 : MCert where
  ctx := ap (cl (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)))
  phases := [
    { top := ap (ap (ap (cl (S ⬝ S)) (.x 2)) (.x 0)) (.x 1)
      blockLen := 2
      zn := cl (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)))
      push := [ap (ap (.x 2) (ap (cl (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (.x 0))) (.x 1)]
      frameLen := 4
      cY := 0
      ga := 0
      yb := 0
      fz := cl (S ⬝ S ⬝ (S ⬝ S))
      fpush := [ap (ap (.x 2) (cl (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)))))) (.x 0)] },
    { top := ap (ap (ap (cl (S ⬝ S)) (.x 2)) (.x 0)) (ap (cl (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (.x 1))
      blockLen := 2
      zn := cl (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)))
      push := [ap (ap (.x 2) (ap (cl (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (.x 1))]
      frameLen := 8
      cY := 0
      ga := 0
      yb := 1
      fz := cl (S ⬝ S ⬝ (S ⬝ S))
      fpush := [ap (cl (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (.x 0)), ap (ap (cl (S ⬝ S ⬝ (S ⬝ S))) (ap (cl (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (.x 2) (cl (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (.x 0))] }]
  trLen := 6
  n0 := 1
  z0 := S ⬝ S ⬝ (S ⬝ S)

theorem check36 : checkPath (fun v => check c36 v) [] t36 = true := by decide +kernel

/-- Spine 36 of the listed PERIODIC findings: `S(S(SS(SS)))(SS)(SS)S` has no normal form; the node at path `[]` has the multi-phase round law of
`c36` (2 phases; phase 0: block 2, frame 4 (cY 0, ga 0, yb 0); phase 1: block 2, frame 8 (cY 0, ga 0, yb 1); transient 6 steps to parameter 1). -/
theorem spine36 : ¬ Ncfp.Normalizing t36 ∧ RoundLaw c36 [] t36 := sound check36

/-- The parameter grows by one per cycle in each of the three certificates. -/
theorem drift_21_32_36 : c21.drift = 1 ∧ c32.drift = 1 ∧ c36.drift = 1 := by decide

/-- Cycle lengths: from parameter `n`, one cycle (two phases) takes `37 + 16 n`, `10 + 4 n`, `12 + 4 n` head steps. -/
theorem cycleLen_21_32_36 (n : Nat) :
    c21.lenK 0 c21.len n = 37 + 16 * n ∧ c32.lenK 0 c32.len n = 10 + 4 * n ∧ c36.lenK 0 c36.len n = 12 + 4 * n := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [MCert.lenK, MCert.len, MCert.phaseLen, MCert.nxt, MCert.ph, c21, c32, c36, List.length_cons,
    List.length_nil] <;> simp <;> omega

end MultiCert
