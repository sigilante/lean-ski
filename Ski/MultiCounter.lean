import Ski.MultiCert
open Term

/-!
# MultiCounter: round certificates with several counters and affine counter updates

`MultiCert` threads ONE counter `ctx^n[A]` through a cyclic list of phases; its blocks may not open the
read-only counter `Y`.  Here a certificate carries `k` COUNTER SLOTS, each with its own context and base, and a
block may read (open) a fixed number of layers of every slot and write back at least as many.  The per-phase
update of the counter vector is then an affine map `n ↦ A n + b` with natural-number coefficients.  `A` is
never a permutation matrix (the row of the next phase's driver is zero), and `src` need not be injective (for
`c15` and every `ofMulti` certificate, `A = [[0,0],[0,1]]`).  A block that writes back `w > r` layers of slot
`j` adds `(w - r)` times the number of blocks run to slot `j`; when that number is a constant (for instance
when the next driver is copied from the driver just consumed), the addition lands in `b`, and otherwise it
is coupling.  The uncoupled case is `nxt_uncoupled` below: each row of `A` copies at most one slot.

DATA (`KCert`).  Slots `0 … k-1` (`k = ctxs.length`); slot `j` has context `cx j` (every variable is the hole)
and base `bs j`, and its value `m` stands for the term `X j m = cx j ^ m [bs j]`.  Open terms use `x j` for
slot `j` (`j < k`), `x k` for the rotating entry `Z`, and any other variable is read as `S` (`envK`).  Each
`Phase` carries
* a live template `top` and a driver slot `drv`;
* a block: `blockLen`, `rd`, `wr`, `zn`, `push`.  Checked: the open run of `blockLen` steps from `top` with
  slot `j := cx j ^ (rd j) [x j]` ends at `top` with slot `j := cx j ^ (wr j) [x j]`, `Z := zn`, applied to
  `push`; also `rd drv = 1`, `wr drv = 0`, and `rd j ≤ wr j` for the other slots;
* a frame into the next phase's template: `frameLen`, `cr`, `src`, `ex`, `fz`, `fpush`.  Checked: the open run
  of `frameLen ≥ 1` steps from `top` with slot `j := cx j ^ (cr j) [x j]` (the driver slot's hole is the closed
  base) ends at the NEXT template with slot `j := cx j ^ (ex j) [x (src j)]`, `Z := fz`, applied to `fpush`;
  `src j < k` and slots `src j` and `j` have the same context and base; the next phase reads its driver at
  depth `0` (`cr' drv' = 0`) and `cr' j ≤ ex j`, `rd' j ≤ ex j` for its other slots.
The ROUND STATE of phase `i` with counter vector `n : Nat → Nat` is `R i n Z rs`: phase `i`'s template with
slot `j := X j (hat i n j + cr j)` (`hat` zeroes the driver slot), applied to `rs`.  `check c t` is a finite
conjunction of decidable tests (`PhaseOk` for each phase, and the transient by `RoundCert.peel`).

PROVED (generic, once):
* `block`, `loop`: `J` blocks from slot values `a` with `a drv = J` reach `aft` (`drv ↦ 0`, other `j ↦
  a j + J (wr j - rd j)`) in `blockLen * J` steps; `frame`.
* `phase`: from `R i n Z rs`, the frame of phase `i` then `slotIn i n drv'` blocks of phase `i + 1` reach
  `R (i + 1) (nxt i n) …` in `phaseLen i n` head steps; the old rest `rs` is never read.
* `affine`: for `j < k`, `nxt i n j = Σ_{l<k} amat i j l * n l + bvec i j` (all entries natural numbers);
  `nxt_uncoupled`: if phase `i + 1`'s block writes back exactly what it reads (`wr = rd` off the driver), then
  `nxt i n j = hat i n (src j) + (ex j - cr' j)` (a copy plus a constant: at most one `1` per row of `amat`).
* growth in round coordinates: `nAt_le` (`nAt r j ≤ bnd M0 E W r`, `bnd (r+1) = (bnd r + E) (1 + W)`, where `E`
  bounds every `ex` and `W` every `wr - rd`), and `nAt_le_linear`: with `W = 0` (no coupling), `nAt r j ≤ M0 + r E`.
* `run`, `endless` (`Race.Endless`), `sound` (with `SpineLift` paths: `¬ Ncfp.Normalizing t` and `RoundLaw`).
* `check_ofMulti`: a checked `MultiCert` certificate gives a checked two-slot `KCert` (slot 0 the driver `g`,
  slot 1 the counter `Y`; `rd = [1,0]`, `wr = [0,0]`, `cr = [0,cY]`, `src = [1,1]`, `ex = [ga,yb]`): the
  one-counter shape is the uncoupled two-slot case.  Proved via `trun_subst` (the open head run commutes with
  substitution).
INSTANCES.  Three findings of the P1 LINEAR sample (`notes/checks/p1/phase/linear_sample.json`) that
`derive_multi.py` did not certify; each certificate was read by hand from the trace of that one node and is
checked by `decide +kernel` through `SpineLift.checkPath`.
* Sample 15, `S(S(SSS))(S(SS))(SS)`, path `[]` (P1: "no block template"): `c15` (two slots, both `SS[·]` over
  `B = S(SS)(SS)`; template `g Y W`, `W = S B (SS B)`; block 12 steps reading ONE layer of `Y` and writing it
  back; frame 1 step `B Y W → (SS Y)(SS Y) W`; transient 66 steps): `check15`, `spine15`.  Also a one-counter
  `MultiCert` certificate `c15m` with the template `g (SS Y') W` (`ga = 2`, `yb = 1`): `check15m`, `spine15m`.
* Sample 39, `SS(SSS(S(S(SS))))(SS)`, path `[(1,1),(5,1),(1,0),(4,1)]` (P1: "no block template"): `c39`, the same
  shape (block 10 steps reading one layer of `Y`; frame 7 steps): `check39`, `spine39`.
* Sample 21, `S(SSS)S(S(SSS))S`, path `[]` (P1: "no cycle"): `c21`, a two-phase one-counter `MultiCert`
  (context `E[·]`, `E = S(S(SSS))`, base `E E`; phase B's template carries `Y' (E Y')` in the `Y` slot):
  `check21`, `spine21`; and as a two-slot certificate through `check_ofMulti` (`check21K`).
None of the three uses coupling: every block has `wr = rd` off its driver.  The counter grows by one per phase
in samples 15 and 39 (`nxt15`, `nxt39`) and by one per two-phase cycle in sample 21 (`drift21`).

NOT CLAIMED.  Nothing about universality, about any census class (LINEAR or otherwise) as a whole, or about the
decidability of anything (in particular of which phase fires next): `check` is a sufficient test on given
finite data, not a decision procedure for divergence.  Nothing about any term other than `t15`, `t39`, `t21`.
No instance here exercises coupling (`wr > rd`); the coupled case is proved generically only.  A failed or
missing certificate says nothing.  The theorems are about the head run `Hd` of the end node of the path.
-/

namespace MultiCounter
open ParityStack (Hd runH)
open SteeredLoop (on)
open StallLaw (Tm cl inst trun ton lift inst_ton inst_cl tstep thdS)
open RoundCert (subst fill inst_subst inst_fill inst_x peel peel_sound)
open MultiCert (itrT)

/-! ## Substitution and the open head run -/

theorem subst_subst (σ τ : Nat → Tm) : ∀ t : Tm, subst σ (subst τ t) = subst (fun i => subst σ (τ i)) t
  | .S => rfl
  | .K => rfl
  | .I => rfl
  | .x _ => rfl
  | .app f a => by simp only [subst, subst_subst σ τ f, subst_subst σ τ a]

theorem subst_cl (σ : Nat → Tm) : ∀ t : Term, subst σ (cl t) = cl t
  | .S => rfl
  | .K => rfl
  | .I => rfl
  | .app f a => by simp only [cl, subst, subst_cl σ f, subst_cl σ a]

theorem subst_ton (σ : Nat → Tm) : ∀ (l : List Tm) (t : Tm), subst σ (ton t l) = ton (subst σ t) (l.map (subst σ))
  | [], _ => rfl
  | a :: l, t => subst_ton σ l (.app t a)

theorem subst_fill (σ : Nat → Tm) (c t : Tm) : subst σ (fill c t) = fill c (subst σ t) := by
  simp only [fill, subst_subst]

theorem subst_itrT (σ : Nat → Tm) (c t : Tm) : ∀ m, subst σ (itrT c t m) = itrT c (subst σ t) m
  | 0 => rfl
  | m + 1 => by
    show subst σ (fill c (itrT c t m)) = fill c (itrT c (subst σ t) m)
    rw [subst_fill, subst_itrT σ c t m]

theorem thdS_subst (σ : Nat → Tm) : ∀ {t : Tm}, thdS t = true → thdS (subst σ t) = true
  | .S, _ => rfl
  | .app f _, h => thdS_subst σ (t := f) h

theorem tstep_app (f a : Tm) : tstep (.app f a) =
    (match tstep f with
      | some f' => some (.app f' a)
      | none =>
        match f with
        | .app (.app .S y) z => some (.app (.app y a) (.app z a))
        | _ => none) := by
  rfl

theorem tstep_subst (σ : Nat → Tm) : ∀ {t : Tm}, thdS t = true → tstep (subst σ t) = (tstep t).map (subst σ)
  | .S, _ => rfl
  | .app f a, h => by
    have ih := tstep_subst σ (t := f) h
    show tstep (.app (subst σ f) (subst σ a)) = (tstep (.app f a)).map (subst σ)
    rw [tstep_app, tstep_app, ih]
    cases tstep f with
    | some f' => rfl
    | none =>
      match f, h with
      | .S, _ | .K, _ | .I, _ => rfl
      | .x _, h => simp [thdS] at h
      | .app .S _, _ | .app .K _, _ | .app .I _, _ => rfl
      | .app (.x _) _, h => simp [thdS] at h
      | .app (.app .S _) _, _ | .app (.app .K _) _, _ | .app (.app .I _) _, _ => rfl
      | .app (.app (.x _) _) _, h => simp [thdS] at h
      | .app (.app (.app _ _) _) _, _ => rfl

/-- The open head run commutes with any substitution. -/
theorem trun_subst (σ : Nat → Tm) : ∀ {m : Nat} {t v : Tm}, trun m t = some v → trun m (subst σ t) = some (subst σ v)
  | 0, t, v, h => by
    simp only [trun, Option.some.injEq] at h ⊢
    rw [h]
  | m + 1, t, v, h => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        simp only [trun, thdS_subst σ hs, tstep_subst σ hs, h1, if_true, Option.map_some, Option.bind_some]
        exact trun_subst σ h

/-! ## Counters and environments -/

/-- `itr c b m`: the context `c` applied `m` times to `b`. -/
def itr (c : Tm) (b : Term) : Nat → Term
  | 0 => b
  | m + 1 => inst (fun _ => itr c b m) c

theorem itr_add (c : Tm) (b : Term) (n : Nat) : ∀ m, itr c (itr c b n) m = itr c b (n + m)
  | 0 => rfl
  | m + 1 => by
    show inst (fun _ => itr c (itr c b n) m) c = inst (fun _ => itr c b (n + m)) c
    rw [itr_add c b n m]

theorem inst_itrT (e : Nat → Term) (c t : Tm) : ∀ m, inst e (itrT c t m) = itr c (inst e t) m
  | 0 => rfl
  | m + 1 => by
    show inst e (fill c (itrT c t m)) = _
    rw [inst_fill, inst_itrT e c t m]; rfl

/-- The environment: `x j = g j` for `j < k`, `x k = Z`, every other variable `S`. -/
def envK (k : Nat) (g : Nat → Term) (Z : Term) (j : Nat) : Term :=
  if j < k then g j else if j = k then Z else .S

/-- The substitution: `x j := f j` for `j < k`, `x k := zt`, every other variable kept. -/
def subK (k : Nat) (f : Nat → Tm) (zt : Tm) (j : Nat) : Tm :=
  if j < k then f j else if j = k then zt else .x j

theorem envK_congr {k : Nat} {g g' : Nat → Term} (h : ∀ j, j < k → g j = g' j) (Z : Term) :
    envK k g Z = envK k g' Z := by
  funext j
  by_cases hj : j < k
  · simp only [envK, if_pos hj, h j hj]
  · simp only [envK, if_neg hj]

theorem inst_subK (k : Nat) (g : Nat → Term) (Z : Term) (f : Nat → Tm) (zt : Tm) (t : Tm) :
    inst (envK k g Z) (subst (subK k f zt) t) =
      inst (envK k (fun j => inst (envK k g Z) (f j)) (inst (envK k g Z) zt)) t := by
  rw [inst_subst]; congr 1; funext j
  by_cases hj : j < k
  · simp only [subK, envK, if_pos hj]
  · by_cases hk : j = k
    · subst hk; simp only [subK, envK, if_neg hj, if_true]
    · simp only [subK, envK, if_neg hj, if_neg hk, inst_x]

theorem inst_envK_k (k : Nat) (g : Nat → Term) (Z : Term) : inst (envK k g Z) (.x k) = Z := by
  simp only [inst_x, envK, Nat.lt_irrefl, if_false, if_true]

theorem subK_eq_x (k : Nat) (f : Nat → Tm) (j : Nat) (hj : ¬ j < k) :
    subK k f (.x k) j = .x j := by
  by_cases hk : j = k
  · subst hk; simp only [subK, if_neg hj, if_true]
  · simp only [subK, if_neg hj, if_neg hk]

/-! ## Certificates -/

/-- One phase: live template, driver slot, block, and the frame into the next phase's template. -/
structure Phase where
  top : Tm
  /-- The slot consumed by this phase's block. -/
  drv : Nat
  blockLen : Nat
  /-- `rd j`: layers of slot `j` at the block start (`rd drv = 1`). -/
  rd : List Nat
  /-- `wr j`: layers of slot `j` at the block end (`wr drv = 0`, `wr j ≥ rd j`). -/
  wr : List Nat
  zn : Tm
  push : List Tm
  frameLen : Nat
  /-- `cr j`: layers of slot `j` at the frame start. -/
  cr : List Nat
  /-- `src j`: the slot copied into slot `j` of the next template. -/
  src : List Nat
  /-- `ex j`: layers added on top of the copy. -/
  ex : List Nat
  fz : Tm
  fpush : List Tm

instance : Inhabited Phase := ⟨⟨.S, 0, 0, [], [], .S, [], 0, [], [], [], .S, []⟩⟩

namespace Phase
variable (p : Phase)
def rdAt (j : Nat) : Nat := p.rd.getD j 0
def wrAt (j : Nat) : Nat := p.wr.getD j 0
def crAt (j : Nat) : Nat := p.cr.getD j 0
def srcAt (j : Nat) : Nat := p.src.getD j 0
def exAt (j : Nat) : Nat := p.ex.getD j 0
/-- The instance of the live template. -/
def topI (k : Nat) (g : Nat → Term) (Z : Term) : Term := inst (envK k g Z) p.top

theorem topI_congr {k : Nat} {g g' : Nat → Term} (h : ∀ j, j < k → g j = g' j) (Z : Term) :
    p.topI k g Z = p.topI k g' Z := by
  simp only [topI, envK_congr h]
end Phase

/-- A certificate with `k = ctxs.length` counter slots. -/
structure KCert where
  ctxs : List Tm
  bases : List Term
  phases : List Phase
  trLen : Nat
  n0 : List Nat
  z0 : Term

namespace KCert
variable (c : KCert)

def k : Nat := c.ctxs.length
def len : Nat := c.phases.length
/-- Phase `i`, indices taken mod `len`. -/
def ph (i : Nat) : Phase := c.phases.getD (i % c.len) default
def cx (j : Nat) : Tm := c.ctxs.getD j .S
def bs (j : Nat) : Term := c.bases.getD j .S
/-- The counter term of slot `j` with value `m`. -/
def X (j m : Nat) : Term := itr (c.cx j) (c.bs j) m
/-- The counter vector with the driver slot of phase `i` set to `0`. -/
def hat (i : Nat) (n : Nat → Nat) (j : Nat) : Nat := if j = (c.ph i).drv then 0 else n j
def nv0 (j : Nat) : Nat := c.n0.getD j 0

/-- The round state of phase `i` with counter vector `n`. -/
def R (i : Nat) (n : Nat → Nat) (Z : Term) (rs : List Term) : Term :=
  on ((c.ph i).topI c.k (fun j => c.X j (c.hat i n j + (c.ph i).crAt j)) Z) rs

def blockStart (p : Phase) : Tm := subst (subK c.k (fun j => itrT (c.cx j) (.x j) (p.rdAt j)) (.x c.k)) p.top
def blockEnd (p : Phase) : Tm := ton (subst (subK c.k (fun j => itrT (c.cx j) (.x j) (p.wrAt j)) p.zn) p.top) p.push
def frameStart (p : Phase) : Tm :=
  subst (subK c.k (fun j => itrT (c.cx j) (if j = p.drv then cl (c.bs j) else .x j) (p.crAt j)) (.x c.k)) p.top
def frameEnd (p q : Phase) : Tm :=
  ton (subst (subK c.k (fun j => itrT (c.cx j) (.x (p.srcAt j)) (p.exAt j)) p.fz) q.top) p.fpush

/-- The tests for phase `i`: its block, its frame into phase `i + 1`, and the slot conditions. -/
def PhaseOk (i : Nat) : Prop :=
  (c.ph i).drv < c.k ∧
  trun (c.ph i).blockLen (c.blockStart (c.ph i)) = some (c.blockEnd (c.ph i)) ∧
  (c.ph i).rdAt (c.ph i).drv = 1 ∧ (c.ph i).wrAt (c.ph i).drv = 0 ∧
  (∀ j, j < c.k → j ≠ (c.ph i).drv → (c.ph i).rdAt j ≤ (c.ph i).wrAt j) ∧
  trun (c.ph i).frameLen (c.frameStart (c.ph i)) = some (c.frameEnd (c.ph i) (c.ph (i + 1))) ∧
  0 < (c.ph i).frameLen ∧
  (∀ j, j < c.k → (c.ph i).srcAt j < c.k ∧ c.cx ((c.ph i).srcAt j) = c.cx j ∧ c.bs ((c.ph i).srcAt j) = c.bs j) ∧
  (c.ph (i + 1)).crAt (c.ph (i + 1)).drv = 0 ∧
  (∀ j, j < c.k → j ≠ (c.ph (i + 1)).drv →
    (c.ph (i + 1)).crAt j ≤ (c.ph i).exAt j ∧ (c.ph (i + 1)).rdAt j ≤ (c.ph i).exAt j)

instance (i : Nat) : Decidable (c.PhaseOk i) := by unfold PhaseOk; exact inferInstance

end KCert

/-- The checker: a nonempty phase list, every phase's tests, and the transient. -/
def check (c : KCert) (t : Term) : Bool :=
  decide (0 < c.len) &&
  (List.range c.len).all (fun i => decide (c.PhaseOk i)) &&
  ((runH c.trLen t).bind (peel (c.R 0 c.nv0 c.z0 []))).isSome

namespace KCert
variable (c : KCert)

theorem ph_mod (i : Nat) : c.ph (i % c.len) = c.ph i := by
  simp only [ph, Nat.mod_mod]

theorem ph_succ_mod (i : Nat) : c.ph (i % c.len + 1) = c.ph (i + 1) := by
  simp only [ph]; congr 1; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem phaseOk_mod (i : Nat) : c.PhaseOk (i % c.len) ↔ c.PhaseOk i := by
  simp only [PhaseOk, ph_mod, ph_succ_mod]

/-- Every phase passes its tests, for every index (indices mod `len`). -/
theorem phaseOk_all {t : Term} (h : check c t = true) (i : Nat) : c.PhaseOk i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  exact (c.phaseOk_mod i).1 (h.1.2 _ (Nat.mod_lt _ h.1.1))

theorem on_append (t : Term) (l r : List Term) : on t (l ++ r) = on (on t l) r := List.foldl_append ..

/-! ## Block, loop, frame -/

/-- **Block**, closed form, under any slot terms `g`, any `Z` and further arguments. -/
theorem block (p : Phase) (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) (g : Nat → Term)
    (Z : Term) (rs : List Term) :
    Hd p.blockLen (on (p.topI c.k (fun j => itr (c.cx j) (g j) (p.rdAt j)) Z) rs)
      (on (p.topI c.k (fun j => itr (c.cx j) (g j) (p.wrAt j)) (inst (envK c.k g Z) p.zn))
        (p.push.map (inst (envK c.k g Z)) ++ rs)) := by
  have h := (lift (envK c.k g Z) hb).apps rs
  have e1 : inst (envK c.k g Z) (c.blockStart p) = p.topI c.k (fun j => itr (c.cx j) (g j) (p.rdAt j)) Z := by
    rw [blockStart, inst_subK, inst_envK_k, Phase.topI]; congr 1
    apply envK_congr; intro j hj
    rw [inst_itrT, inst_x]; simp only [envK, if_pos hj]
  have e2 : inst (envK c.k g Z) (c.blockEnd p) =
      on (p.topI c.k (fun j => itr (c.cx j) (g j) (p.wrAt j)) (inst (envK c.k g Z) p.zn))
        (p.push.map (inst (envK c.k g Z))) := by
    rw [blockEnd, inst_ton, inst_subK, Phase.topI]; congr 2
    apply envK_congr; intro j hj
    rw [inst_itrT, inst_x]; simp only [envK, if_pos hj]
  rw [e1, e2] at h
  rw [on_append]; exact h

/-- Slot values after `J` blocks from `a` (`a drv = J`). -/
def aft (p : Phase) (J : Nat) (a : Nat → Nat) (j : Nat) : Nat :=
  if j = p.drv then 0 else a j + J * (p.wrAt j - p.rdAt j)

/-- The slot terms of the first block of `J + 1` from `a`. -/
def lg (p : Phase) (J : Nat) (a : Nat → Nat) (j : Nat) : Term :=
  if j = p.drv then c.X j J else c.X j (a j - p.rdAt j)

/-- The slot values after that block. -/
def la (p : Phase) (J : Nat) (a : Nat → Nat) (j : Nat) : Nat :=
  if j = p.drv then J else a j - p.rdAt j + p.wrAt j

/-- What `J` blocks leave: the final rotating entry and the pushed list (the entries of the last block first). -/
def loopOut (p : Phase) : Nat → (Nat → Nat) → Term → Term × List Term
  | 0, _, Z => (Z, [])
  | J + 1, a, Z =>
    let E := envK c.k (c.lg p J a) Z
    let r := loopOut p J (la p J a) (inst E p.zn)
    (r.1, r.2 ++ p.push.map (inst E))

theorem X_succ (j J : Nat) : itr (c.cx j) (c.X j J) 1 = c.X j (J + 1) := itr_add _ _ J 1

/-- **Loop**: `J` blocks consume the driver from `J` to `0`; every other slot `j` gains `J (wr j - rd j)`. -/
theorem loop (p : Phase) (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p))
    (hr1 : p.rdAt p.drv = 1) (hw0 : p.wrAt p.drv = 0)
    (hrw : ∀ j, j < c.k → j ≠ p.drv → p.rdAt j ≤ p.wrAt j) :
    ∀ (J : Nat) (a : Nat → Nat) (Z : Term) (rs : List Term), a p.drv = J →
    (∀ j, j < c.k → j ≠ p.drv → p.rdAt j ≤ a j) →
    Hd (p.blockLen * J) (on (p.topI c.k (fun j => c.X j (a j)) Z) rs)
      (on (p.topI c.k (fun j => c.X j (aft p J a j)) (c.loopOut p J a Z).1) ((c.loopOut p J a Z).2 ++ rs))
  | 0, a, Z, rs, ha, _ => by
    have e : p.topI c.k (fun j => c.X j (aft p 0 a j)) Z = p.topI c.k (fun j => c.X j (a j)) Z := by
      apply p.topI_congr; intro j _
      by_cases hj : j = p.drv
      · subst hj; simp only [aft, if_true, ha]
      · simp only [aft, if_neg hj, Nat.zero_mul, Nat.add_zero]
    simp only [loopOut, List.nil_append, Nat.mul_zero, e]
    exact Hd.refl _
  | J + 1, a, Z, rs, ha, hra => by
    have h1 := c.block p hb (c.lg p J a) Z rs
    have e1 : p.topI c.k (fun j => itr (c.cx j) (c.lg p J a j) (p.rdAt j)) Z = p.topI c.k (fun j => c.X j (a j)) Z := by
      apply p.topI_congr; intro j hj
      by_cases hd : j = p.drv
      · subst hd; simp only [lg, if_true, hr1, ha]; exact c.X_succ _ J
      · simp only [lg, if_neg hd, X, itr_add]; congr 1; have := hra j hj hd; omega
    have e2 : ∀ Zn, p.topI c.k (fun j => itr (c.cx j) (c.lg p J a j) (p.wrAt j)) Zn =
        p.topI c.k (fun j => c.X j (la p J a j)) Zn := by
      intro Zn; apply p.topI_congr; intro j _
      by_cases hd : j = p.drv
      · subst hd; simp only [lg, la, if_true, hw0]; rfl
      · simp only [lg, la, if_neg hd, X, itr_add]
    rw [e1, e2] at h1
    have ih := loop p hb hr1 hw0 hrw J (la p J a) (inst (envK c.k (c.lg p J a) Z) p.zn)
      (p.push.map (inst (envK c.k (c.lg p J a) Z)) ++ rs) (by simp only [la, if_true])
      (fun j hj hd => by simp only [la, if_neg hd]; have := hrw j hj hd; omega)
    have e3 : p.topI c.k (fun j => c.X j (aft p J (la p J a) j)) = p.topI c.k (fun j => c.X j (aft p (J + 1) a j)) := by
      funext Zn; apply p.topI_congr; intro j hj
      by_cases hd : j = p.drv
      · simp only [aft, if_pos hd]
      · simp only [aft, la, if_neg hd]
        congr 1
        have h2 := hra j hj hd; have h3 := hrw j hj hd
        rw [Nat.succ_mul]
        generalize J * (p.wrAt j - p.rdAt j) = M
        omega
    rw [e3] at ih
    have h3 := h1.trans ih
    rw [show p.blockLen * (J + 1) = p.blockLen + p.blockLen * J by rw [Nat.mul_succ, Nat.add_comm]]
    simpa only [loopOut, List.append_assoc] using h3

/-- The frame's environment: slot `j` is `X j (hn j)`. -/
def fenv (hn : Nat → Nat) (Z : Term) : Nat → Term := envK c.k (fun j => c.X j (hn j)) Z

/-- **Frame**, closed form, for any slot values `hn` with `hn drv = 0`, any `Z` and further arguments. -/
theorem frame (p q : Phase) (hf : trun p.frameLen (c.frameStart p) = some (c.frameEnd p q))
    (hs : ∀ j, j < c.k → p.srcAt j < c.k ∧ c.cx (p.srcAt j) = c.cx j ∧ c.bs (p.srcAt j) = c.bs j)
    (hn : Nat → Nat) (hd : hn p.drv = 0) (Z : Term) (rs : List Term) :
    Hd p.frameLen (on (p.topI c.k (fun j => c.X j (hn j + p.crAt j)) Z) rs)
      (on (q.topI c.k (fun j => c.X j (hn (p.srcAt j) + p.exAt j)) (inst (c.fenv hn Z) p.fz))
        (p.fpush.map (inst (c.fenv hn Z)) ++ rs)) := by
  have h := (lift (c.fenv hn Z) hf).apps rs
  have e1 : inst (c.fenv hn Z) (c.frameStart p) = p.topI c.k (fun j => c.X j (hn j + p.crAt j)) Z := by
    rw [frameStart, fenv, inst_subK, inst_envK_k, Phase.topI]; congr 1
    apply envK_congr; intro j hj
    rw [inst_itrT]
    by_cases hdj : j = p.drv
    · subst hdj; simp only [if_true, inst_cl, hd, Nat.zero_add]; rfl
    · simp only [if_neg hdj, inst_x, envK, if_pos hj, X, itr_add]
  have e2 : inst (c.fenv hn Z) (c.frameEnd p q) =
      on (q.topI c.k (fun j => c.X j (hn (p.srcAt j) + p.exAt j)) (inst (c.fenv hn Z) p.fz))
        (p.fpush.map (inst (c.fenv hn Z))) := by
    rw [frameEnd, inst_ton, fenv, inst_subK, Phase.topI]; congr 2
    apply envK_congr; intro j hj
    obtain ⟨hlt, hc, hb⟩ := hs j hj
    rw [inst_itrT, inst_x]; simp only [envK, if_pos hlt, X, hc, hb, itr_add]
  rw [e1, e2] at h
  rw [on_append]; exact h

/-! ## The phase law -/

/-- Slot `j`'s value after the frame of phase `i`, from counter vector `n`. -/
def slotIn (i : Nat) (n : Nat → Nat) (j : Nat) : Nat := c.hat i n ((c.ph i).srcAt j) + (c.ph i).exAt j

/-- The counter vector after phase `i`. -/
def nxt (i : Nat) (n : Nat → Nat) (j : Nat) : Nat :=
  if j = (c.ph (i + 1)).drv then 0 else
    c.slotIn i n j + c.slotIn i n (c.ph (i + 1)).drv * ((c.ph (i + 1)).wrAt j - (c.ph (i + 1)).rdAt j)
      - (c.ph (i + 1)).crAt j

/-- The head steps of phase `i` from `n`: its frame, then `slotIn i n drv'` blocks of phase `i + 1`. -/
def phaseLen (i : Nat) (n : Nat → Nat) : Nat :=
  (c.ph i).frameLen + (c.ph (i + 1)).blockLen * c.slotIn i n (c.ph (i + 1)).drv

/-- The rotating entry and the rest after phase `i` (the old rest at the bottom). -/
def phaseOut (i : Nat) (n : Nat → Nat) (Z : Term) (rs : List Term) : Term × List Term :=
  let E := c.fenv (c.hat i n) Z
  let o := c.loopOut (c.ph (i + 1)) (c.slotIn i n (c.ph (i + 1)).drv) (c.slotIn i n) (inst E (c.ph i).fz)
  (o.1, o.2 ++ (c.ph i).fpush.map (inst E) ++ rs)

theorem slotIn_ge (i : Nat) (n : Nat → Nat) (j : Nat) : (c.ph i).exAt j ≤ c.slotIn i n j := Nat.le_add_left _ _

/-- **Phase law**: from `R i n Z rs`, the frame of phase `i`, then the blocks of phase `i + 1`. -/
theorem phase (h : ∀ i, c.PhaseOk i) (i : Nat) (n : Nat → Nat) (Z : Term) (rs : List Term) :
    Hd (c.phaseLen i n) (c.R i n Z rs) (c.R (i + 1) (c.nxt i n) (c.phaseOut i n Z rs).1 (c.phaseOut i n Z rs).2) := by
  obtain ⟨_, _, _, _, _, hf, _, hs, hc0, hce⟩ := h i
  obtain ⟨_, hb, hr1, hw0, hrw, _⟩ := h (i + 1)
  have h1 := c.frame (c.ph i) (c.ph (i + 1)) hf hs (c.hat i n) (by simp only [hat, if_true]) Z rs
  have h2 := c.loop (c.ph (i + 1)) hb hr1 hw0 hrw (c.slotIn i n (c.ph (i + 1)).drv) (c.slotIn i n)
    (inst (c.fenv (c.hat i n) Z) (c.ph i).fz) ((c.ph i).fpush.map (inst (c.fenv (c.hat i n) Z)) ++ rs) rfl
    (fun j hj hd => Nat.le_trans (hce j hj hd).2 (c.slotIn_ge i n j))
  have h3 := h1.trans h2
  have e : ∀ Zo, (c.ph (i + 1)).topI c.k
      (fun j => c.X j (aft (c.ph (i + 1)) (c.slotIn i n (c.ph (i + 1)).drv) (c.slotIn i n) j)) Zo =
      (c.ph (i + 1)).topI c.k (fun j => c.X j (c.hat (i + 1) (c.nxt i n) j + (c.ph (i + 1)).crAt j)) Zo := by
    intro Zo; apply Phase.topI_congr; intro j hj
    by_cases hd : j = (c.ph (i + 1)).drv
    · subst hd; simp only [aft, hat, nxt, if_true, hc0]
    · have h4 := (hce j hj hd).1
      have h5 := c.slotIn_ge i n j
      simp only [aft, hat, nxt, if_neg hd]
      congr 1
      generalize c.slotIn i n (c.ph (i + 1)).drv * ((c.ph (i + 1)).wrAt j - (c.ph (i + 1)).rdAt j) = M
      omega
  rw [e] at h3
  simpa only [R, phaseOut, phaseLen, List.append_assoc] using h3

/-! ## The run -/

/-- The counter vector at the start of phase `r` of the run. -/
def nAt : Nat → Nat → Nat
  | 0 => c.nv0
  | r + 1 => c.nxt r (nAt r)

/-- The rest at the end of the transient (empty if the check fails). -/
def rs0 (t : Term) : List Term := ((runH c.trLen t).bind (peel (c.R 0 c.nv0 c.z0 []))).getD []

/-- The rotating entry and rest at the start of phase `r`. -/
def stateAt (t : Term) : Nat → Term × List Term
  | 0 => (c.z0, c.rs0 t)
  | r + 1 => c.phaseOut r (c.nAt r) (stateAt t r).1 (stateAt t r).2

/-- The step count at the start of phase `r`. -/
def steps : Nat → Nat
  | 0 => c.trLen
  | r + 1 => steps r + c.phaseLen r (c.nAt r)

theorem transient {t : Term} (h : ((runH c.trLen t).bind (peel (c.R 0 c.nv0 c.z0 []))).isSome = true) :
    Hd c.trLen t (c.R 0 c.nv0 c.z0 (c.rs0 t)) := by
  cases hr : runH c.trLen t with
  | none => simp [hr] at h
  | some u =>
    cases hp : peel (c.R 0 c.nv0 c.z0 []) u with
    | none => simp [hr, hp] at h
    | some l =>
      have e : c.R 0 c.nv0 c.z0 (c.rs0 t) = u := by
        have := peel_sound _ hp
        simp only [rs0, hr, hp, Option.bind_some, Option.getD_some]
        rw [← this]; simp only [R, on, List.foldl_nil]
      rw [e]; exact Hd.of_runH hr

/-! ## Arithmetic of the counter vector -/

/-- `Σ_{l < m} f l`. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sumTo m f + f m

theorem sumTo_single (f : Nat → Nat) (s : Nat) :
    ∀ m, sumTo m (fun l => if l = s then f l else 0) = if s < m then f s else 0
  | 0 => by simp only [sumTo, Nat.not_lt_zero, if_false]
  | m + 1 => by
    simp only [sumTo, sumTo_single f s m]
    by_cases h1 : s < m
    · have h2 : m ≠ s := by omega
      simp only [if_pos h1, if_neg h2, if_pos (Nat.lt_succ_of_lt h1), Nat.add_zero]
    · by_cases h3 : m = s
      · subst h3; simp only [if_neg h1, if_true, Nat.lt_succ_self, Nat.zero_add]
      · have h4 : ¬ s < m + 1 := by omega
        simp only [if_neg h1, if_neg h3, if_neg h4]

theorem sumTo_zero : ∀ m, sumTo m (fun _ => 0) = 0
  | 0 => rfl
  | m + 1 => by simp only [sumTo, sumTo_zero m]

theorem sumTo_add (f g : Nat → Nat) : ∀ m, sumTo m (fun l => f l + g l) = sumTo m f + sumTo m g
  | 0 => rfl
  | m + 1 => by simp only [sumTo, sumTo_add f g m]; omega

theorem sumTo_congr {f g : Nat → Nat} : ∀ m, (∀ l, l < m → f l = g l) → sumTo m f = sumTo m g
  | 0, _ => rfl
  | m + 1, h => by
    simp only [sumTo]
    rw [sumTo_congr m (fun l hl => h l (Nat.lt_succ_of_lt hl)), h m (Nat.lt_succ_self m)]

/-- The matrix of phase `i`'s update (natural-number entries). -/
def amat (i j l : Nat) : Nat :=
  if j = (c.ph (i + 1)).drv then 0 else
    (if l = (c.ph i).srcAt j ∧ l ≠ (c.ph i).drv then 1 else 0) +
    (if l = (c.ph i).srcAt (c.ph (i + 1)).drv ∧ l ≠ (c.ph i).drv then
      (c.ph (i + 1)).wrAt j - (c.ph (i + 1)).rdAt j else 0)

/-- The constant of phase `i`'s update. -/
def bvec (i j : Nat) : Nat :=
  if j = (c.ph (i + 1)).drv then 0 else
    (c.ph i).exAt j + (c.ph i).exAt (c.ph (i + 1)).drv * ((c.ph (i + 1)).wrAt j - (c.ph (i + 1)).rdAt j)
      - (c.ph (i + 1)).crAt j

theorem hat_sum (i : Nat) (n : Nat → Nat) (s : Nat) (W : Nat) (hs : s < c.k) :
    sumTo c.k (fun l => (if l = s ∧ l ≠ (c.ph i).drv then W else 0) * n l) = c.hat i n s * W := by
  have e : ∀ l, l < c.k → (if l = s ∧ l ≠ (c.ph i).drv then W else 0) * n l =
      (if l = s then c.hat i n l * W else 0) := by
    intro l _
    by_cases h1 : l = s
    · subst h1
      by_cases h2 : l = (c.ph i).drv
      · rw [if_neg (fun h => h.2 h2), if_pos rfl, Nat.zero_mul]
        simp only [hat, if_pos h2, Nat.zero_mul]
      · rw [if_pos ⟨rfl, h2⟩, if_pos rfl]
        simp only [hat, if_neg h2, Nat.mul_comm]
    · rw [if_neg (fun h => h1 h.1), if_neg h1, Nat.zero_mul]
  rw [sumTo_congr _ e, sumTo_single (fun l => c.hat i n l * W) s c.k, if_pos hs]

/-- **Affine law**: the counter update of phase `i` is `n ↦ amat i n + bvec i`, on the slots `j < k`. -/
theorem affine (h : ∀ i, c.PhaseOk i) (i : Nat) (n : Nat → Nat) (j : Nat) (hj : j < c.k) :
    c.nxt i n j = sumTo c.k (fun l => c.amat i j l * n l) + c.bvec i j := by
  by_cases hd : j = (c.ph (i + 1)).drv
  · have e : ∀ l, l < c.k → c.amat i j l * n l = 0 := by
      intro l _; simp only [amat, if_pos hd, Nat.zero_mul]
    rw [sumTo_congr _ e, sumTo_zero]
    simp only [nxt, bvec, if_pos hd]
  · obtain ⟨_, _, _, _, _, _, _, hs, _, hce⟩ := h i
    obtain ⟨hd1, _⟩ := h (i + 1)
    have e : ∀ l, l < c.k → c.amat i j l * n l =
        (if l = (c.ph i).srcAt j ∧ l ≠ (c.ph i).drv then 1 else 0) * n l +
        (if l = (c.ph i).srcAt (c.ph (i + 1)).drv ∧ l ≠ (c.ph i).drv then
          (c.ph (i + 1)).wrAt j - (c.ph (i + 1)).rdAt j else 0) * n l := by
      intro l _; simp only [amat, if_neg hd, Nat.add_mul]
    rw [sumTo_congr _ e, sumTo_add, hat_sum c i n _ 1 (hs j hj).1, hat_sum c i n _ _ (hs _ hd1).1]
    have hc := (hce j hj hd).1
    simp only [nxt, bvec, if_neg hd, slotIn, Nat.mul_one, Nat.add_mul]
    generalize c.hat i n ((c.ph i).srcAt (c.ph (i + 1)).drv) * ((c.ph (i + 1)).wrAt j - (c.ph (i + 1)).rdAt j) = P
    generalize (c.ph i).exAt (c.ph (i + 1)).drv * ((c.ph (i + 1)).wrAt j - (c.ph (i + 1)).rdAt j) = Q
    omega

/-- Without coupling in phase `i + 1`'s block (`wr = rd` off its driver), the update copies one slot and adds
a constant: `nxt i n j = hat i n (src j) + (ex j - cr' j)`. -/
theorem nxt_uncoupled (h : ∀ i, c.PhaseOk i) (i : Nat) (n : Nat → Nat) (j : Nat) (hj : j < c.k)
    (hd : j ≠ (c.ph (i + 1)).drv) (hw : (c.ph (i + 1)).wrAt j = (c.ph (i + 1)).rdAt j) :
    c.nxt i n j = c.hat i n ((c.ph i).srcAt j) + ((c.ph i).exAt j - (c.ph (i + 1)).crAt j) := by
  have hc := ((h i).2.2.2.2.2.2.2.2.2 j hj hd).1
  simp only [nxt, if_neg hd, slotIn, hw, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  omega

/-- **One-step growth bound**: if every slot of `n` is at most `M`, every `ex` at most `E` and every
`wr - rd` at most `W`, then every slot after phase `i` is at most `(M + E) (1 + W)`. -/
theorem nxt_le (h : ∀ i, c.PhaseOk i) (i : Nat) {n : Nat → Nat} {M E W : Nat}
    (hn : ∀ l, l < c.k → n l ≤ M) (hE : ∀ j, j < c.k → (c.ph i).exAt j ≤ E)
    (hW : ∀ j, j < c.k → (c.ph (i + 1)).wrAt j - (c.ph (i + 1)).rdAt j ≤ W) (j : Nat) (hj : j < c.k) :
    c.nxt i n j ≤ (M + E) * (1 + W) := by
  obtain ⟨_, _, _, _, _, _, _, hs, _, _⟩ := h i
  obtain ⟨hd1, _⟩ := h (i + 1)
  have hsl : ∀ l, l < c.k → c.slotIn i n l ≤ M + E := by
    intro l hl
    have h1 : c.hat i n ((c.ph i).srcAt l) ≤ M := by
      simp only [hat]; split
      · exact Nat.zero_le _
      · exact hn _ (hs l hl).1
    have h2 := hE l hl
    simp only [slotIn]; omega
  simp only [nxt]
  split
  · exact Nat.zero_le _
  · have hA := hsl j hj
    have hB : c.slotIn i n (c.ph (i + 1)).drv * ((c.ph (i + 1)).wrAt j - (c.ph (i + 1)).rdAt j) ≤ (M + E) * W :=
      Nat.mul_le_mul (hsl _ hd1) (hW j hj)
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- The bound sequence: `bnd 0 = M0`, `bnd (r + 1) = (bnd r + E) (1 + W)`. -/
def bnd (M0 E W : Nat) : Nat → Nat
  | 0 => M0
  | r + 1 => (bnd M0 E W r + E) * (1 + W)

/-- **Growth in round coordinates**: every slot of the counter vector at phase `r` of the run is at most
`bnd M0 E W r`. -/
theorem nAt_le (h : ∀ i, c.PhaseOk i) {M0 E W : Nat} (h0 : ∀ j, j < c.k → c.nv0 j ≤ M0)
    (hE : ∀ i j, j < c.k → (c.ph i).exAt j ≤ E) (hW : ∀ i j, j < c.k → (c.ph i).wrAt j - (c.ph i).rdAt j ≤ W) :
    ∀ r j, j < c.k → c.nAt r j ≤ bnd M0 E W r
  | 0, j, hj => h0 j hj
  | r + 1, j, hj => c.nxt_le h r (fun l hl => nAt_le h h0 hE hW r l hl) (hE r) (hW (r + 1)) j hj

theorem bnd_zero (M0 E : Nat) : ∀ r, bnd M0 E 0 r = M0 + r * E
  | 0 => by simp only [bnd, Nat.zero_mul, Nat.add_zero]
  | r + 1 => by simp only [bnd, bnd_zero M0 E r, Nat.add_zero, Nat.mul_one, Nat.succ_mul]; omega

/-- **Linear growth without coupling**: if no block grows a slot it reads (`wr - rd = 0` everywhere), every
slot at phase `r` is at most `M0 + r E`. -/
theorem nAt_le_linear (h : ∀ i, c.PhaseOk i) {M0 E : Nat} (h0 : ∀ j, j < c.k → c.nv0 j ≤ M0)
    (hE : ∀ i j, j < c.k → (c.ph i).exAt j ≤ E) (hW : ∀ i j, j < c.k → (c.ph i).wrAt j - (c.ph i).rdAt j = 0)
    (r j : Nat) (hj : j < c.k) : c.nAt r j ≤ M0 + r * E := by
  rw [← bnd_zero M0 E r]
  exact c.nAt_le h h0 hE (fun i j hj => Nat.le_of_eq (hW i j hj)) r j hj

end KCert

open KCert

/-! ## Soundness -/

/-- **Soundness**: a checked certificate gives the whole run, phase by phase. -/
theorem run {c : KCert} {t : Term} (h : check c t = true) :
    ∀ r, Hd (c.steps r) t (c.R r (c.nAt r) (c.stateAt t r).1 (c.stateAt t r).2) := by
  have hall := c.phaseOk_all h
  simp only [check, Bool.and_eq_true] at h
  intro r
  induction r with
  | zero => exact c.transient h.2
  | succ r ih => exact ih.trans (c.phase hall r _ _ _)

theorem steps_ge {c : KCert} (h : ∀ i, c.PhaseOk i) : ∀ r, r ≤ c.steps r
  | 0 => Nat.zero_le _
  | r + 1 => by
    have := steps_ge h r
    have hf : 0 < (c.ph r).frameLen := (h r).2.2.2.2.2.2.1
    simp only [steps, phaseLen]; omega

/-- **Soundness, divergence**: a checked certificate gives an endless head run. -/
theorem endless {c : KCert} {t : Term} (h : check c t = true) : Race.Endless t := by
  intro j
  have hr := (run h (j + 1)).iter
  exact hr.2 j (by have := steps_ge (c.phaseOk_all h) (j + 1); omega)

open SpineLift (follow checkPath Below)

/-- What a checked certificate `c` at the end of the path `p` gives about `t`: the end node is reached from `t`
(`Below`) and its head run is given phase by phase; every phase from every counter vector obeys the phase law;
and every phase's counter update is affine with natural-number coefficients. -/
def RoundLaw (c : KCert) (p : List (Nat × Nat)) (t : Term) : Prop :=
  (∃ v, follow p t = some v ∧ Below t v ∧
    ∀ r, Hd (c.steps r) v (c.R r (c.nAt r) (c.stateAt v r).1 (c.stateAt v r).2)) ∧
  (∀ i (n : Nat → Nat) (Z : Term) (rs : List Term),
    Hd (c.phaseLen i n) (c.R i n Z rs) (c.R (i + 1) (c.nxt i n) (c.phaseOut i n Z rs).1 (c.phaseOut i n Z rs).2)) ∧
  (∀ i (n : Nat → Nat) j, j < c.k → c.nxt i n j = sumTo c.k (fun l => c.amat i j l * n l) + c.bvec i j)

/-- **Soundness, combined.**  If the path `p` runs in `t` and its end node passes `check c`, then `t` has no
normal form and the round law of `c` holds at that node. -/
theorem sound {c : KCert} {p : List (Nat × Nat)} {t : Term}
    (h : checkPath (fun v => check c v) p t = true) : ¬ Ncfp.Normalizing t ∧ RoundLaw c p t := by
  refine ⟨SpineLift.checkPath_sound (fun _ hv => endless hv) h, ?_⟩
  unfold checkPath at h
  cases hv : follow p t with
  | none => rw [hv] at h; cases h
  | some v =>
    rw [hv] at h
    have hall := c.phaseOk_all h
    exact ⟨⟨v, hv, SpineLift.follow_sound hv, run h⟩, c.phase hall, c.affine hall⟩

/-! ## The one-counter case is `MultiCert` -/

/-- Swap the variables `x 0` and `x 1`. -/
def swap01 : Nat → Tm
  | 0 => .x 1
  | 1 => .x 0
  | i => .x i

/-- A `MultiCert` phase as a two-slot phase: slot 0 is the driver `g`, slot 1 the counter `Y`.  `MultiCert`'s
frame data uses `x 0` for the counter; here it is slot 1, so `fz`, `fpush` are renamed by `swap01`. -/
def toPh (p : MultiCert.Phase) : Phase :=
  { top := p.top, drv := 0, blockLen := p.blockLen, rd := [1, 0], wr := [0, 0], zn := p.zn, push := p.push,
    frameLen := p.frameLen, cr := [0, p.cY], src := [1, 1], ex := [p.ga, p.yb],
    fz := subst swap01 p.fz, fpush := p.fpush.map (subst swap01) }

/-- A `MultiCert` certificate as a two-slot certificate (both slots carry the one counter context). -/
def ofMulti (c : MultiCert.MCert) : KCert :=
  { ctxs := [c.ctx, c.ctx], bases := [c.base, c.base], phases := c.phases.map toPh,
    trLen := c.trLen, n0 := [0, c.n0], z0 := c.z0 }

theorem getD_map_lt {α β : Type} (f : α → β) : ∀ (l : List α) (n : Nat) (d : α) (d' : β), n < l.length →
    (l.map f).getD n d' = f (l.getD n d)
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _, _ => rfl
  | _ :: l, n + 1, d, d', h => getD_map_lt f l n d d' (Nat.lt_of_succ_lt_succ h)

theorem ofMulti_len (c : MultiCert.MCert) : (ofMulti c).len = c.len := List.length_map ..

theorem ofMulti_ph (c : MultiCert.MCert) (h : 0 < c.len) (i : Nat) : (ofMulti c).ph i = toPh (c.ph i) := by
  show (c.phases.map toPh).getD (i % (ofMulti c).len) default = toPh (c.phases.getD (i % c.len) default)
  rw [ofMulti_len]
  exact getD_map_lt toPh c.phases _ default default (Nat.mod_lt _ h)

theorem itr_ofMulti (c : MultiCert.MCert) (b : Term) : ∀ j, c.itr b j = itr c.ctx b j
  | 0 => rfl
  | j + 1 => by
    show inst (fun _ => c.itr b j) c.ctx = inst (fun _ => itr c.ctx b j) c.ctx
    rw [itr_ofMulti c b j]

theorem subK_hi (k : Nat) (f : Nat → Tm) (zt : Tm) (j : Nat) (h : k < j) : subK k f zt j = .x j := by
  simp only [subK, if_neg (Nat.not_lt.mpr (Nat.le_of_lt h)), if_neg (Nat.ne_of_gt h)]

/-- **Consistency**: a checked `MultiCert` certificate gives a checked two-slot certificate.  The two-slot
certificate has `wr = rd` off the driver (no coupling), so its update copies the counter and adds a constant. -/
theorem check_ofMulti {c : MultiCert.MCert} {t : Term} (h : MultiCert.check c t = true) :
    check (ofMulti c) t = true := by
  have hP := c.phaseOk_all h
  simp only [MultiCert.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h0, _⟩, ht⟩ := h
  have hph := ofMulti_ph c h0
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, ofMulti_len]
  refine ⟨⟨h0, fun i _ => ?_⟩, ?_⟩
  · have hi := hP i
    simp only [MultiCert.MCert.phaseOk, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨⟨⟨hb, hf⟩, hfl⟩, hcy⟩ := hi
    have eb1 : (ofMulti c).blockStart (toPh (c.ph i)) = (c.rc (c.ph i)).blockStart := by
      simp only [KCert.blockStart, RoundCert.Cert.blockStart, MultiCert.MCert.rc, toPh]
      congr 1; funext j
      match j with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | j + 3 => rw [subK_hi (ofMulti c).k _ _ _ (show (ofMulti c).k < j + 3 by show 2 < j + 3; omega)]; rfl
    have eb2 : (ofMulti c).blockEnd (toPh (c.ph i)) = (c.rc (c.ph i)).blockEnd := by
      simp only [KCert.blockEnd, RoundCert.Cert.blockEnd, MultiCert.MCert.rc, toPh]
      congr 2; funext j
      match j with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | j + 3 => rw [subK_hi (ofMulti c).k _ _ _ (show (ofMulti c).k < j + 3 by show 2 < j + 3; omega)]; rfl
    have ef1 : (ofMulti c).frameStart (toPh (c.ph i)) = subst swap01 (c.frameStart (c.ph i)) := by
      simp only [KCert.frameStart, MultiCert.MCert.frameStart, toPh, subst_subst]
      congr 1; funext j
      match j with
      | 0 => exact (subst_cl _ _).symm
      | 1 => show itrT c.ctx (.x 1) (c.ph i).cY = subst swap01 (itrT c.ctx (.x 0) (c.ph i).cY); rw [subst_itrT]; rfl
      | 2 => rfl
      | j + 3 => rw [subK_hi (ofMulti c).k _ _ _ (show (ofMulti c).k < j + 3 by show 2 < j + 3; omega)]; rfl
    have ef2 : (ofMulti c).frameEnd (toPh (c.ph i)) (toPh (c.ph (i + 1))) =
        subst swap01 (c.frameEnd (c.ph i) (c.ph (i + 1))) := by
      simp only [KCert.frameEnd, MultiCert.MCert.frameEnd, toPh, subst_ton, subst_subst]
      congr 2; funext j
      match j with
      | 0 => show itrT c.ctx (.x 1) (c.ph i).ga = subst swap01 (itrT c.ctx (.x 0) (c.ph i).ga); rw [subst_itrT]; rfl
      | 1 => show itrT c.ctx (.x 1) (c.ph i).yb = subst swap01 (itrT c.ctx (.x 0) (c.ph i).yb); rw [subst_itrT]; rfl
      | 2 => rfl
      | j + 3 => rw [subK_hi (ofMulti c).k _ _ _ (show (ofMulti c).k < j + 3 by show 2 < j + 3; omega)]; rfl
    unfold KCert.PhaseOk
    rw [hph i, hph (i + 1)]
    refine ⟨Nat.zero_lt_two, ?_, rfl, rfl, ?_, ?_, hfl, ?_, rfl, ?_⟩
    · rw [eb1, eb2]; exact hb
    · intro j hj hne
      match j, hj, hne with
      | 0, _, hne => exact absurd rfl hne
      | 1, _, _ => exact Nat.le_refl 0
      | j + 2, hj, _ => exact absurd hj (by show ¬ j + 2 < 2; omega)
    · rw [ef1, ef2]; exact trun_subst swap01 hf
    · intro j hj
      match j, hj with
      | 0, _ => exact ⟨Nat.one_lt_two, rfl, rfl⟩
      | 1, _ => exact ⟨Nat.one_lt_two, rfl, rfl⟩
      | j + 2, hj => exact absurd hj (by show ¬ j + 2 < 2; omega)
    · intro j hj hne
      match j, hj, hne with
      | 0, _, hne => exact absurd rfl hne
      | 1, _, _ => exact ⟨hcy, Nat.zero_le _⟩
      | j + 2, hj, _ => exact absurd hj (by show ¬ j + 2 < 2; omega)
  · have hR : (ofMulti c).R 0 (ofMulti c).nv0 c.z0 [] = c.R 0 c.n0 c.z0 [] := by
      simp only [KCert.R, MultiCert.MCert.R, Phase.topI, MultiCert.Phase.topI, KCert.hat, hph 0, toPh]
      congr 2; funext j
      match j with
      | 0 => rfl
      | 1 => exact (itr_ofMulti c _ _).symm
      | 2 => rfl
      | j + 3 =>
        simp only [envK]
        rw [if_neg (show ¬ j + 3 < (ofMulti c).k by show ¬ j + 3 < 2; omega),
          if_neg (show ¬ j + 3 = (ofMulti c).k by show ¬ j + 3 = 2; omega)]
        rfl
    show ((runH c.trLen t).bind (peel ((ofMulti c).R 0 (ofMulti c).nv0 c.z0 []))).isSome = true
    rw [hR]; exact ht

/-! ## Instance: sample 15 of the P1 LINEAR sample

`S(S(SSS))(S(SS))(SS)` (census path `[]`; `notes/checks/p1/phase/linear_sample.json`, index 15), on which
`derive_multi.py` stopped at "no block template".  Read by hand from its trace: the live part is `g Y W` with
`g`, `Y` counters of `SS[·]`-layers over `B = S(SS)(SS)` and `W = S B (SS B)`; one block of 12 steps takes
`(SS g') (SS Y') W` to `g' (SS Y') W` applied to four new entries, opening `Y` by one layer on the way (the
fourth entry is `Y' W (g' (SS Y') W)`); the frame is the single step `B Y W → (SS Y) (SS Y) W`; at step 66 the
state is `B (SS(SS(SS B))) W` applied to a rest. -/
namespace Ex15
open StallLaw (Tm cl)

abbrev ap (f a : Tm) : Tm := .app f a

def B : Term := S ⬝ (S ⬝ S) ⬝ (S ⬝ S)
def W : Term := S ⬝ B ⬝ (S ⬝ S ⬝ B)
/-- The counter context `SS[·]`. -/
def D : Tm := ap (cl (S ⬝ S)) (.x 0)
/-- `S(S(SSS))(S(SS))(SS)`. -/
def t15 : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)

/-- `Q = g (SS Y') W` in the block's end variables (`x 0 = g`, `x 1 = Y'`). -/
def Q : Tm := ap (ap (.x 0) (ap (cl (S ⬝ S)) (.x 1))) (cl W)
def P1 : Tm := ap (ap Q (ap (cl (S ⬝ S)) Q)) (ap (cl (S ⬝ S ⬝ B)) Q)
/-- The four entries pushed by one block. -/
def push15 : List Tm := [P1, ap (ap (cl B) Q) P1, ap (ap Q (ap (cl (S ⬝ S ⬝ B)) Q)) P1, ap (ap (.x 1) (cl W)) Q]

/-- The two-slot certificate: slot 0 the driver `g`, slot 1 the counter `Y`; the block reads one layer of `Y`
(`rd = [1, 1]`) and writes it back (`wr = [0, 1]`). -/
def c15 : KCert where
  ctxs := [D, D]
  bases := [B, B]
  phases := [{ top := ap (ap (.x 0) (.x 1)) (cl W), drv := 0, blockLen := 12, rd := [1, 1], wr := [0, 1],
               zn := .S, push := push15, frameLen := 1, cr := [0, 0], src := [1, 1], ex := [1, 1],
               fz := .S, fpush := [] }]
  trLen := 66
  n0 := [0, 3]
  z0 := .S

theorem check15 : checkPath (fun v => check c15 v) [] t15 = true := by decide +kernel

/-- Sample 15 of the P1 LINEAR sample: `S(S(SSS))(S(SS))(SS)` has no normal form, and its root has the
two-slot round law of `c15`. -/
theorem spine15 : ¬ Ncfp.Normalizing t15 ∧ RoundLaw c15 [] t15 := sound check15

/-- The counter `Y` grows by one per phase, and phase `n` takes `13 + 12 n` head steps. -/
theorem nxt15 (n : Nat → Nat) : c15.nxt 0 n 1 = n 1 + 1 ∧ c15.phaseLen 0 n = 13 + 12 * n 1 := by
  refine ⟨rfl, ?_⟩
  show 1 + 12 * (n 1 + 1) = 13 + 12 * n 1
  omega

/-- The same finding as a one-counter `MultiCert` certificate: the template `g (SS Y') W` shifts the `Y` slot by
one layer, so the block no longer opens it; the frame takes `B (SS Y') W` to `D²[Y'] (SS (D[Y'])) W`
(`ga = 2`, `yb = 1`). -/
def c15m : MultiCert.MCert where
  ctx := D
  base := B
  phases := [{ top := Q, blockLen := 12, zn := .S, push := push15, frameLen := 1, cY := 0, ga := 2, yb := 1,
               fz := .S, fpush := [] }]
  trLen := 66
  n0 := 2
  z0 := .S

theorem check15m : checkPath (fun v => MultiCert.check c15m v) [] t15 = true := by decide +kernel

theorem spine15m : ¬ Ncfp.Normalizing t15 ∧ MultiCert.RoundLaw c15m [] t15 := MultiCert.sound check15m

end Ex15

/-! ## Instance: sample 39 of the P1 LINEAR sample

`SS(SSS(S(S(SS))))(SS)`, census path `[1, 1, 0, 1]` (Lean path `[(1, 1), (5, 1), (1, 0), (4, 1)]`), also stopped at
"no block template" in P1.  Read by hand from the trace of that node: the live part is `g Y T0` with `g`, `Y`
counters of `SS[·]`-layers over `A = S(S(S(SS)))(SS)` and the constant `T0 = (SS(SS A)) (SS A (SS(SS A)))`; one
block of 10 steps takes `(SS g') (SS Y') T0` to `g' (SS Y') T0` applied to four new entries (opening `Y` by one
layer); the frame of 7 steps takes `A Y T0` to `Y (SS Y) T0` applied to two entries; at step 74 the state is
`A (SS)^4[A] T0` applied to a rest. -/
namespace Ex39
open StallLaw (Tm cl)

abbrev ap (f a : Tm) : Tm := .app f a

def A : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)
def T0 : Term := S ⬝ S ⬝ (S ⬝ S ⬝ A) ⬝ (S ⬝ S ⬝ A ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ A)))
/-- `SS(SSS(S(S(SS))))(SS)`. -/
def t39 : Term := S ⬝ S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S)

/-- `Q = g (SS Y') T0` in the block's end variables. -/
def Q : Tm := ap (ap (.x 0) (ap (cl (S ⬝ S)) (.x 1))) (cl T0)
def P1 : Tm := ap (ap (cl A) (cl (S ⬝ S ⬝ (S ⬝ S ⬝ A)))) Q
def push39 : List Tm :=
  [P1, ap (ap (cl (S ⬝ S ⬝ A)) Q) P1, ap (cl (S ⬝ S ⬝ A ⬝ (S ⬝ S ⬝ A ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ A))))) Q,
   ap (ap (.x 1) (cl T0)) Q]
/-- The frame's two entries, in `x 1 = Y`. -/
def fpush39 : List Tm :=
  [ap (ap (.x 1) (ap (.x 1) (ap (cl (S ⬝ S)) (.x 1)))) (cl T0),
   ap (ap (ap (.x 1) (ap (cl (S ⬝ S)) (.x 1))) (ap (ap (cl (S ⬝ S)) (.x 1)) (ap (.x 1) (ap (cl (S ⬝ S)) (.x 1)))))
     (cl T0)]

def c39 : KCert where
  ctxs := [Ex15.D, Ex15.D]
  bases := [A, A]
  phases := [{ top := ap (ap (.x 0) (.x 1)) (cl T0), drv := 0, blockLen := 10, rd := [1, 1], wr := [0, 1],
               zn := .S, push := push39, frameLen := 7, cr := [0, 0], src := [1, 1], ex := [0, 1],
               fz := .S, fpush := fpush39 }]
  trLen := 74
  n0 := [0, 4]
  z0 := .S

theorem check39 : checkPath (fun v => check c39 v) [(1, 1), (5, 1), (1, 0), (4, 1)] t39 = true := by decide +kernel

/-- Sample 39 of the P1 LINEAR sample: `SS(SSS(S(S(SS))))(SS)` has no normal form, and the node at path
`[(1, 1), (5, 1), (1, 0), (4, 1)]` has the two-slot round law of `c39`. -/
theorem spine39 : ¬ Ncfp.Normalizing t39 ∧ RoundLaw c39 [(1, 1), (5, 1), (1, 0), (4, 1)] t39 := sound check39

/-- The counter `Y` grows by one per phase, and phase `n` takes `7 + 10 n` head steps. -/
theorem nxt39 (n : Nat → Nat) : c39.nxt 0 n 1 = n 1 + 1 ∧ c39.phaseLen 0 n = 7 + 10 * n 1 := ⟨rfl, rfl⟩

end Ex39

/-! ## Instance: sample 21 of the P1 LINEAR sample

`S(SSS)S(S(SSS))S` at the root, which stopped at "no cycle" in P1.  Read by hand from its trace: with
`E = S(S(SSS))` and the context `E[·]`, the block `E g Y Z → g Y (Y (g Y))` (4 steps, pushing
`S (g Y) (Y (g Y))` above `Z`) is generic in `g`, `Y`, `Z`.  The run alternates two passes: phase A with
template `g Y Z`, and phase B with template `g (Y' (E Y')) Z`.  Taking the base to be `E E` (one layer above `E`)
folds the last block of each pass into the frame (8 steps each), so a frame never has to read `Z`.  This is a
one-counter `MultiCert` (two phases, `drift = 1`); no second counter is needed. -/
namespace Ex21
open StallLaw (Tm cl)

abbrev ap (f a : Tm) : Tm := .app f a

def E : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ S))
/-- `S(SSS)S(S(SSS))S`. -/
def t21 : Term := S ⬝ (S ⬝ S ⬝ S) ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ S

/-- `W = x0 (E x0)`, `V = W (E W)` (frame variables). -/
def Wt : Tm := ap (.x 0) (ap (cl E) (.x 0))
def Vt : Tm := ap Wt (ap (cl E) Wt)
/-- Phase B's `Y` slot: `Y' (E Y')`. -/
def Yb : Tm := ap (.x 1) (ap (cl E) (.x 1))

def c21 : MultiCert.MCert where
  ctx := ap (cl E) (.x 0)
  base := E ⬝ E
  phases := [
    { top := ap (ap (.x 0) (.x 1)) (.x 2), blockLen := 4, zn := ap (.x 1) (ap (.x 0) (.x 1)),
      push := [ap (ap .S (ap (.x 0) (.x 1))) (ap (.x 1) (ap (.x 0) (.x 1))), .x 2],
      frameLen := 8, cY := 0, ga := 0, yb := 0, fz := ap Wt (ap (.x 0) Wt),
      fpush := [ap (ap .S (ap (.x 0) Wt)) (ap Wt (ap (.x 0) Wt)), ap (ap .S (ap (cl E) (.x 0))) Wt, .x 2] },
    { top := ap (ap (.x 0) Yb) (.x 2), blockLen := 4, zn := ap Yb (ap (.x 0) Yb),
      push := [ap (ap .S (ap (.x 0) Yb)) (ap Yb (ap (.x 0) Yb)), .x 2],
      frameLen := 8, cY := 0, ga := 0, yb := 1, fz := Vt,
      fpush := [ap Vt (ap Wt Vt), ap (ap .S (ap Wt Vt)) (ap Vt (ap Wt Vt)), ap (ap .S (ap (cl E) Wt)) Vt, .x 2] }]
  trLen := 30
  n0 := 2
  z0 := S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S))))) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))))))

theorem check21 : checkPath (fun v => MultiCert.check c21 v) [] t21 = true := by decide +kernel

/-- Sample 21 of the P1 LINEAR sample: `S(SSS)S(S(SSS))S` has no normal form, and its root has the two-phase
one-counter round law of `c21`. -/
theorem spine21 : ¬ Ncfp.Normalizing t21 ∧ MultiCert.RoundLaw c21 [] t21 := MultiCert.sound check21

/-- One counter, growing by one per cycle; the same certificate as an uncoupled two-slot `KCert`. -/
theorem drift21 : c21.drift = 1 := rfl

theorem check21K : checkPath (fun v => check (ofMulti c21) v) [] t21 = true :=
  check_ofMulti (t := t21) check21

end Ex21
end MultiCounter
