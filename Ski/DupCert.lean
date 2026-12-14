import Ski.OrbitArith
open Term

/-!
# DupCert: certified orbits whose counter context duplicates its hole (LINEAR samples 11, 22, 23, 52, 53)

Notes: `notes/P3-D-dup.md` (trace reading, tags [L]/[T]/[H]); plan `notes/P3-ORBIT-ALGEBRA.md` (workstream P3-D).

THE ORBIT [read from the trace of each named term, hash-consed; `notes/checks/p3/dup/words2.py`; a reading, the
theorems below are the proof].  The five P1 failures labelled "duplicating" (indices of
`notes/checks/p1/phase/linear_sample.json`) are three terms and two of their children: `t11 = SSS(S(SS(SS)))S`,
`t23 = SSS(S(SSSS))SS`, `t53 = SSS(S(SS(SS)(SS)))S`, `t22 = S t11`, `t52 = S t23`.  Each of the three runs through
rounds whose live part is `S g (S(S g)) W` with `g` a counter.  The counter values are `X n = ctx^n [Q]`, `Q`
the term's own base (`S(S(SS(SS)))S`, `S(S(SSSS))S`, `S(S(SS(SS)(SS)))S`), with the SAME context
  `ctx[x] = c[S x]`,  `c[y] = S S (S y) (y (S y))`,  so  `ctx[x] = S S (S(S x)) ((S x) (S(S x)))`:
the hole occurs THREE times.  One block (3 head steps) takes `S (ctx[g]) (S(S(ctx[g]))) W` to `S g (S(S g)) W`
and pushes two entries; only one copy of `g` comes back to the head, the other two go into the pushed entries,
which are never read again.  One cycle is four passes over the same counter value, with `W` in turn
`X (n+1)` (phase B), `c[X (n+1)]` (C), `S (X (n+1))` (D), `S (X n) (S(S(X n))) (X (n+1))` (A); the frame from
D to A raises the counter by one.  So the counter is degree one in rounds (drift 1 per cycle of 4 phases) while
the leaf count of the counter is exponential in it (`size11`, `size23`, `size53`).

THE SHAPE.  No new certificate shape is needed: `MultiCert.MCert` already fills EVERY variable of `ctx` with the
counter (`RoundCert.fill`, `MCert.itr`), and its block and frame tests are open runs, transferred to every
instance by `StallLaw.lift` whatever the multiplicity of a variable.  What the duplication changes is the SIZE of
the counter, not the round law.  This module proves the size law once for every `MCert`:
* `leaves_fill`: `leaves (inst (fun _ => u) t) = holes t * leaves u + consts t` (every open term `t`);
* `leaves_X_succ`: `leaves (X (n+1)) = holes ctx * leaves (X n) + consts ctx`;
* `leaves_X_one`: if `holes ctx = 1`, `leaves (X n) = leaves base + n * consts ctx` (linear);
* `pow_le_leaves_X`: `holes ctx ^ n ≤ leaves (X n)` (exponential as soon as `holes ctx ≥ 2`);
* `leaves_X_three`: if `holes ctx = 3`, `2 * leaves (X n) + e = (2 * leaves base + e) * 3 ^ n`, `e = consts ctx`;
* `arith4`: the counter, step and cycle closed forms of a four-phase drift-1 certificate (from `OrbitArith`).
INSTANCES (checked by `decide +kernel` through `SpineLift.checkPath`; all four phases have blocks of 3 steps):
* `spine11 : ¬ Ncfp.Normalizing t11 ∧ MultiCert.RoundLaw c11 [] t11` (frames 8, 10, 9, 6; transient 16);
  `spine23` (`c23`: frames 9, 11, 10, 7; transient 19); `spine53` (`c53`: frames 12, 14, 13, 10; transient 28);
  `spine22`, `spine52`: `c11`, `c23` at path `[(0, 0)]` of `t22`, `t52`;
* `arith11`, `arith23`, `arith53`: drift 1; a cycle from parameter `n` takes `36 + 12 n`, `40 + 12 n`,
  `52 + 12 n` head steps; the counter at round `4 q` is `q`; the step count there is `trLen + b q + 12 tri q`;
* `size11`, `size23`: `2 * leaves (X n) + 7 = 21 * 3 ^ n`; `size53`: `2 * leaves (X n) + 7 = 25 * 3 ^ n`;
  `R11_X` etc.: the round state of phase 0 with parameter `n` is `S Q (S(S Q)) (X (n+1))` applied to the rest;
  `R11_size` etc.: it has at least `3 ^ (n + 1)` leaves.
AXIOMS.  Every declaration is in the `#audit_clean` gate (`propext`, `Quot.sound` only).

NOT CLAIMED.  Nothing about any term other than `t11`, `t22`, `t23`, `t52`, `t53`; nothing about the census class
LINEAR or about duplicating orbits in general.  `check` is sufficient, not necessary.  The theorems are about the
head run `Hd` of the end node.  "Exponential size" is a statement about the leaf count of the counter terms `X n`
and of the round states only (with sharing, `X n` is a DAG of size linear in `n`; that is a reading, not proved
here).  The counter update is `n ↦ n + 1` per cycle: this is NOT a doubling counter and NOT an orbit outside
degree one in round coordinates.
-/

namespace DupCert
open ParityStack (Hd)
open SteeredLoop (on)
open StallLaw (Tm cl inst)
open MultiCert (MCert check RoundLaw sound ap)

/-! ## Size of a counter under a context with several holes -/

/-- The number of leaves of a term. -/
def leaves : Term → Nat
  | .S => 1
  | .K => 1
  | .I => 1
  | .app f a => leaves f + leaves a

/-- The number of variable occurrences (holes) of an open term. -/
def holes : Tm → Nat
  | .x _ => 1
  | .app f a => holes f + holes a
  | _ => 0

/-- The number of constant leaves of an open term. -/
def consts : Tm → Nat
  | .x _ => 0
  | .app f a => consts f + consts a
  | _ => 1

theorem leaves_pos : ∀ t : Term, 0 < leaves t
  | .S => Nat.zero_lt_one
  | .K => Nat.zero_lt_one
  | .I => Nat.zero_lt_one
  | .app f _ => Nat.lt_of_lt_of_le (leaves_pos f) (Nat.le_add_right _ _)

/-- **Filling every hole with `u`.** -/
theorem leaves_fill (u : Term) : ∀ t : Tm, leaves (inst (fun _ => u) t) = holes t * leaves u + consts t
  | .S => by simp only [inst, leaves, holes, consts, Nat.zero_mul, Nat.zero_add]
  | .K => by simp only [inst, leaves, holes, consts, Nat.zero_mul, Nat.zero_add]
  | .I => by simp only [inst, leaves, holes, consts, Nat.zero_mul, Nat.zero_add]
  | .x _ => by simp only [inst, holes, consts, Nat.one_mul, Nat.add_zero]
  | .app f a => by
    simp only [inst, leaves, holes, consts, leaves_fill u f, leaves_fill u a, Nat.add_mul]
    exact Nat.add_add_add_comm _ _ _ _

variable (c : MCert)

/-- **Counter growth**: one more layer multiplies the size by the number of holes of `ctx`. -/
theorem leaves_X_succ (n : Nat) : leaves (c.X (n + 1)) = holes c.ctx * leaves (c.X n) + consts c.ctx :=
  leaves_fill (c.X n) c.ctx

/-- With one hole the counter grows linearly. -/
theorem leaves_X_one (h : holes c.ctx = 1) : ∀ n, leaves (c.X n) = leaves c.base + n * consts c.ctx
  | 0 => by simp only [MCert.X, MCert.itr, Nat.zero_mul, Nat.add_zero]
  | n + 1 => by
    rw [leaves_X_succ, h, Nat.one_mul, leaves_X_one h n, Nat.succ_mul, Nat.add_assoc]

/-- With `k` holes the counter has at least `k ^ n` leaves. -/
theorem pow_le_leaves_X : ∀ n, holes c.ctx ^ n ≤ leaves (c.X n)
  | 0 => leaves_pos c.base
  | n + 1 => by
    rw [leaves_X_succ, Nat.pow_succ, Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (pow_le_leaves_X n)) (Nat.le_add_right _ _)

theorem leaves_on_ge : ∀ (rs : List Term) (t : Term), leaves t ≤ leaves (on t rs)
  | [], _ => Nat.le_refl _
  | a :: rs, t => Nat.le_trans (Nat.le_add_right (leaves t) (leaves a)) (leaves_on_ge rs (t ⬝ a))

/-- **Closed form for three holes**: `2 * leaves (X n) + e = (2 * leaves base + e) * 3 ^ n`, `e = consts ctx`. -/
theorem leaves_X_three (h : holes c.ctx = 3) :
    ∀ n, 2 * leaves (c.X n) + consts c.ctx = (2 * leaves c.base + consts c.ctx) * 3 ^ n
  | 0 => by simp only [MCert.X, MCert.itr, Nat.pow_zero, Nat.mul_one]
  | n + 1 => by
    have ih := leaves_X_three h n
    rw [leaves_X_succ, h, Nat.pow_succ, ← Nat.mul_assoc]
    generalize (2 * leaves c.base + consts c.ctx) * 3 ^ n = P at ih ⊢
    generalize leaves (c.X n) = L at ih ⊢
    generalize consts c.ctx = e at ih ⊢
    omega

open OrbitArith (off base blk tri nAt_closed steps_closed lenK_closed ok_of_checkPath stepsAt)

/-- The four-phase arithmetic shared by the instances below, from the coefficients: with `len = 4`, `drift = 1`,
`n0 = 0`, `base 4 = b`, `blk 4 = 12`, the counter at round `4 q` is `q`, the head steps there are
`trLen + b q + 12 tri q`, and a cycle from parameter `n` takes `b + 12 n` steps. -/
theorem arith4 (h : ∀ i, c.phaseOk i = true) (b : Nat) (hl : c.len = 4) (hd : c.drift = 1) (hn : c.n0 = 0)
    (hb : base c 4 = b) (hk : blk c 4 = 12) (q : Nat) :
    c.nAt (q * 4) = q ∧ c.steps (q * 4) = c.trLen + b * q + 12 * tri q ∧ ∀ n, c.lenK 0 c.len n = b + 12 * n := by
  have n0 := nAt_closed c h q 0
  have s0 := steps_closed c h q 0
  have hc := fun n => lenK_closed c h n c.len
  have ho0 : off c 0 = 0 := rfl
  have hb0 : base c 0 = 0 := rfl
  have hk0 : blk c 0 = 0 := rfl
  simp only [stepsAt, hl, hd, hn, ho0, hb0, hk0, hb, hk, Nat.add_zero, Nat.zero_add, Nat.one_mul, Nat.mul_one,
    Nat.mul_zero, Nat.zero_mul] at n0 s0 hc
  refine ⟨by omega, by rw [s0, Nat.mul_comm q b], fun n => by rw [hl]; exact hc n⟩

/-! ## LINEAR sample 11 -/

/-- `SSS(S(SS(SS)))S`, path `[]` (sample 11). -/
def t11 : Term := S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝ S

/-- The base `S(S(SS(SS)))S`. -/
def Q11 : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝ S

/-- Four phases (B, C, D, A of the header), in `x 0 = g`, `x 1 = Y`; the counter context
`ctx[x] = S S (S(S x)) ((S x)(S(S x)))` (three holes). -/
def c11 : MCert where
  ctx := ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))
  base := Q11
  phases := [
    { top := (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))
      blockLen := 3
      zn := .x 2
      push := [(ap (ap (ap .S (ap .S (.x 0))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))))), (ap (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))]
      frameLen := 8
      cY := 0
      ga := 0
      yb := 0
      fz := .x 2
      fpush := [(ap (ap (ap .S (ap .S (.x 0))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))), (ap (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))), (ap (ap .S (ap .S (ap (ap .S (ap .S (ap (ap .S .S) (ap .S .S)))) .S))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))] },
    { top := (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))))))))
      blockLen := 3
      zn := .x 2
      push := [(ap (ap (ap .S (ap .S (.x 0))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))))), (ap (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))))))))]
      frameLen := 10
      cY := 0
      ga := 0
      yb := 0
      fz := .x 2
      fpush := [(ap (ap (ap .S (ap .S (.x 0))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))), (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))) (ap (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))))), (ap (ap (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))) (ap (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))))), (ap (ap (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))) (ap (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))))), (ap (ap .S (ap .S (ap (ap .S (ap .S (ap (ap .S .S) (ap .S .S)))) .S))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))] },
    { top := (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))))))
      blockLen := 3
      zn := .x 2
      push := [(ap (ap (ap .S (ap .S (.x 0))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))), (ap (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))))))]
      frameLen := 9
      cY := 0
      ga := 0
      yb := 1
      fz := .x 2
      fpush := [(ap (ap (ap .S (ap .S (.x 0))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap (ap (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap (ap .S .S) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))))), (ap (ap (ap (ap .S .S) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))) (ap (ap (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap (ap .S .S) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))))), (ap (ap .S (ap .S (ap (ap .S (ap .S (ap (ap .S .S) (ap .S .S)))) .S))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))] },
    { top := (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))))))
      blockLen := 3
      zn := .x 2
      push := [(ap (ap (ap .S (ap .S (.x 0))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))), (ap (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))))))]
      frameLen := 6
      cY := 0
      ga := 0
      yb := 0
      fz := .x 2
      fpush := [(ap (ap (ap .S .S) (ap .S (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))), (ap (ap (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))), (ap (ap .S (ap .S (ap (ap .S (ap .S (ap (ap .S .S) (ap .S .S)))) .S))) (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))] }]
  trLen := 16
  n0 := 0
  z0 := S

theorem check11 : SpineLift.checkPath (fun v => check c11 v) [] t11 = true := by decide +kernel

/-- **Sample 11** (LINEAR, duplicating): `SSS(S(SS(SS)))S` has no normal form; the node at path `[]` has the
four-phase round law of `c11` (blocks 3; frames 8, 10, 9, 6; transient 16 steps to parameter 0). -/
theorem spine11 : ¬ Ncfp.Normalizing t11 ∧ RoundLaw c11 [] t11 := sound check11

/-- The counter context has three holes and seven constant leaves; the base has 7 leaves. -/
theorem holes11 : holes c11.ctx = 3 ∧ consts c11.ctx = 7 ∧ leaves c11.base = 7 := ⟨rfl, rfl, rfl⟩

/-- **Size of the counter**: `2 * leaves (X n) + 7 = 21 * 3 ^ n`. -/
theorem size11 (n : Nat) : 2 * leaves (c11.X n) + 7 = 21 * 3 ^ n := by
  have h := leaves_X_three c11 holes11.1 n
  rwa [holes11.2.1, holes11.2.2] at h

/-- The round state of phase 0 (phase B) with parameter `n` is `S Q (S(S Q)) (X (n + 1))` on the rest. -/
theorem R11_X (n : Nat) (Z : Term) (rs : List Term) :
    c11.R 0 n Z rs = on (S ⬝ Q11 ⬝ (S ⬝ (S ⬝ Q11)) ⬝ c11.X (n + 1)) rs := rfl

/-- The round states have at least `3 ^ (n + 1)` leaves. -/
theorem R11_size (n : Nat) (Z : Term) (rs : List Term) : 3 ^ (n + 1) ≤ leaves (c11.R 0 n Z rs) := by
  rw [R11_X]
  refine Nat.le_trans ?_ (leaves_on_ge rs _)
  have h := pow_le_leaves_X c11 (n + 1)
  rw [holes11.1] at h
  exact Nat.le_trans h (Nat.le_add_left _ _)

theorem coeff11 : c11.len = 4 ∧ c11.drift = 1 ∧ c11.n0 = 0 ∧ c11.trLen = 16 ∧
    off c11 1 = 0 ∧ off c11 2 = 0 ∧ off c11 3 = 1 ∧
    base c11 1 = 8 ∧ base c11 2 = 18 ∧ base c11 3 = 27 ∧ base c11 4 = 36 ∧
    blk c11 1 = 3 ∧ blk c11 2 = 6 ∧ blk c11 3 = 9 ∧ blk c11 4 = 12 := by decide

/-- **Arithmetic of the orbit** (degree one): the counter at the start of cycle `q` is `q`; the head step count
there is `16 + 36 q + 12 tri q` (`tri q = q (q - 1) / 2`); a cycle from parameter `n` takes `36 + 12 n` head steps. -/
theorem arith11 (q : Nat) :
    c11.nAt (q * 4) = q ∧ c11.steps (q * 4) = 16 + 36 * q + 12 * tri q ∧
    ∀ n, c11.lenK 0 c11.len n = 36 + 12 * n := by
  obtain ⟨hl, hd, hn, ht, -, -, -, -, -, -, hb, -, -, -, hk⟩ := coeff11
  have := arith4 c11 (ok_of_checkPath c11 check11).2 36 hl hd hn hb hk q
  rwa [ht] at this

/-! ## LINEAR sample 23 -/

/-- `SSS(S(SSSS))SS`, path `[]` (sample 23). -/
def t23 : Term := S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S)) ⬝ S ⬝ S

/-- The base `S(S(SSSS))S`. -/
def Q23 : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S)) ⬝ S

/-- Four phases (B, C, D, A of the header), in `x 0 = g`, `x 1 = Y`; the counter context
`ctx[x] = S S (S(S x)) ((S x)(S(S x)))` (three holes). -/
def c23 : MCert where
  ctx := ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))
  base := Q23
  phases := [
    { top := (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))
      blockLen := 3
      zn := .x 2
      push := [(ap (ap (ap .S (ap .S (.x 0))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))))), (ap (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))]
      frameLen := 9
      cY := 0
      ga := 0
      yb := 0
      fz := .x 2
      fpush := [(ap (ap (ap .S (ap .S (.x 0))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))), (ap (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))), (ap (ap .S (ap .S (ap (ap .S (ap .S (ap (ap (ap .S .S) .S) .S))) .S))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))] },
    { top := (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))))))))
      blockLen := 3
      zn := .x 2
      push := [(ap (ap (ap .S (ap .S (.x 0))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))))), (ap (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))))))))]
      frameLen := 11
      cY := 0
      ga := 0
      yb := 0
      fz := .x 2
      fpush := [(ap (ap (ap .S (ap .S (.x 0))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))), (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))) (ap (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))))), (ap (ap (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))) (ap (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))))), (ap (ap (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))) (ap (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))))), (ap (ap .S (ap .S (ap (ap .S (ap .S (ap (ap (ap .S .S) .S) .S))) .S))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))] },
    { top := (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))))))
      blockLen := 3
      zn := .x 2
      push := [(ap (ap (ap .S (ap .S (.x 0))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))), (ap (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))))))]
      frameLen := 10
      cY := 0
      ga := 0
      yb := 1
      fz := .x 2
      fpush := [(ap (ap (ap .S (ap .S (.x 0))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap (ap (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap (ap .S .S) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))))), (ap (ap (ap (ap .S .S) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))) (ap (ap (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap (ap .S .S) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))))), (ap (ap .S (ap .S (ap (ap .S (ap .S (ap (ap (ap .S .S) .S) .S))) .S))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))] },
    { top := (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))))))
      blockLen := 3
      zn := .x 2
      push := [(ap (ap (ap .S (ap .S (.x 0))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))), (ap (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))))))]
      frameLen := 7
      cY := 0
      ga := 0
      yb := 0
      fz := .x 2
      fpush := [(ap (ap (ap .S .S) (ap .S (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))), (ap (ap (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))), (ap (ap .S (ap .S (ap (ap .S (ap .S (ap (ap (ap .S .S) .S) .S))) .S))) (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))] }]
  trLen := 19
  n0 := 0
  z0 := S

theorem check23 : SpineLift.checkPath (fun v => check c23 v) [] t23 = true := by decide +kernel

/-- **Sample 23** (LINEAR, duplicating): `SSS(S(SSSS))SS` has no normal form; the node at path `[]` has the
four-phase round law of `c23` (blocks 3; frames 9, 11, 10, 7; transient 19 steps to parameter 0). -/
theorem spine23 : ¬ Ncfp.Normalizing t23 ∧ RoundLaw c23 [] t23 := sound check23

/-- The counter context has three holes and seven constant leaves; the base has 7 leaves. -/
theorem holes23 : holes c23.ctx = 3 ∧ consts c23.ctx = 7 ∧ leaves c23.base = 7 := ⟨rfl, rfl, rfl⟩

/-- **Size of the counter**: `2 * leaves (X n) + 7 = 21 * 3 ^ n`. -/
theorem size23 (n : Nat) : 2 * leaves (c23.X n) + 7 = 21 * 3 ^ n := by
  have h := leaves_X_three c23 holes23.1 n
  rwa [holes23.2.1, holes23.2.2] at h

/-- The round state of phase 0 (phase B) with parameter `n` is `S Q (S(S Q)) (X (n + 1))` on the rest. -/
theorem R23_X (n : Nat) (Z : Term) (rs : List Term) :
    c23.R 0 n Z rs = on (S ⬝ Q23 ⬝ (S ⬝ (S ⬝ Q23)) ⬝ c23.X (n + 1)) rs := rfl

/-- The round states have at least `3 ^ (n + 1)` leaves. -/
theorem R23_size (n : Nat) (Z : Term) (rs : List Term) : 3 ^ (n + 1) ≤ leaves (c23.R 0 n Z rs) := by
  rw [R23_X]
  refine Nat.le_trans ?_ (leaves_on_ge rs _)
  have h := pow_le_leaves_X c23 (n + 1)
  rw [holes23.1] at h
  exact Nat.le_trans h (Nat.le_add_left _ _)

theorem coeff23 : c23.len = 4 ∧ c23.drift = 1 ∧ c23.n0 = 0 ∧ c23.trLen = 19 ∧
    off c23 1 = 0 ∧ off c23 2 = 0 ∧ off c23 3 = 1 ∧
    base c23 1 = 9 ∧ base c23 2 = 20 ∧ base c23 3 = 30 ∧ base c23 4 = 40 ∧
    blk c23 1 = 3 ∧ blk c23 2 = 6 ∧ blk c23 3 = 9 ∧ blk c23 4 = 12 := by decide

/-- **Arithmetic of the orbit** (degree one): the counter at the start of cycle `q` is `q`; the head step count
there is `19 + 40 q + 12 tri q` (`tri q = q (q - 1) / 2`); a cycle from parameter `n` takes `40 + 12 n` head steps. -/
theorem arith23 (q : Nat) :
    c23.nAt (q * 4) = q ∧ c23.steps (q * 4) = 19 + 40 * q + 12 * tri q ∧
    ∀ n, c23.lenK 0 c23.len n = 40 + 12 * n := by
  obtain ⟨hl, hd, hn, ht, -, -, -, -, -, -, hb, -, -, -, hk⟩ := coeff23
  have := arith4 c23 (ok_of_checkPath c23 check23).2 40 hl hd hn hb hk q
  rwa [ht] at this

/-! ## LINEAR sample 53 -/

/-- `SSS(S(SS(SS)(SS)))S`, path `[]` (sample 53). -/
def t53 : Term := S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) ⬝ S

/-- The base `S(S(SS(SS)(SS)))S`. -/
def Q53 : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) ⬝ S

/-- Four phases (B, C, D, A of the header), in `x 0 = g`, `x 1 = Y`; the counter context
`ctx[x] = S S (S(S x)) ((S x)(S(S x)))` (three holes). -/
def c53 : MCert where
  ctx := ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))
  base := Q53
  phases := [
    { top := (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))
      blockLen := 3
      zn := .x 2
      push := [(ap (ap (ap .S (ap .S (.x 0))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))))), (ap (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))]
      frameLen := 12
      cY := 0
      ga := 0
      yb := 0
      fz := .x 2
      fpush := [(ap (ap (ap .S (ap .S (.x 0))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))), (ap (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))), (ap (ap (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap (ap (ap .S .S) (ap .S .S)) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))), (ap (ap .S (ap .S (ap (ap .S (ap .S (ap (ap (ap .S .S) (ap .S .S)) (ap .S .S)))) .S))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))] },
    { top := (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))))))))
      blockLen := 3
      zn := .x 2
      push := [(ap (ap (ap .S (ap .S (.x 0))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))))), (ap (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))))))))]
      frameLen := 14
      cY := 0
      ga := 0
      yb := 0
      fz := .x 2
      fpush := [(ap (ap (ap .S (ap .S (.x 0))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))), (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))) (ap (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))))), (ap (ap (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))) (ap (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))))), (ap (ap (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))) (ap (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))))), (ap (ap (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))) (ap (ap (ap .S .S) (ap .S .S)) (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))))) (ap (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))))), (ap (ap .S (ap .S (ap (ap .S (ap .S (ap (ap (ap .S .S) (ap .S .S)) (ap .S .S)))) .S))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))] },
    { top := (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))))))
      blockLen := 3
      zn := .x 2
      push := [(ap (ap (ap .S (ap .S (.x 0))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))), (ap (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))))))]
      frameLen := 13
      cY := 0
      ga := 0
      yb := 1
      fz := .x 2
      fpush := [(ap (ap (ap .S (ap .S (.x 0))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap (ap (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap (ap .S .S) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))))), (ap (ap (ap (ap .S .S) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))) (ap (ap (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap (ap .S .S) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))))), (ap (ap (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap .S .S) (ap .S .S)) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))) (ap (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))), (ap (ap .S (ap .S (ap (ap .S (ap .S (ap (ap (ap .S .S) (ap .S .S)) (ap .S .S)))) .S))) (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))] },
    { top := (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))))))
      blockLen := 3
      zn := .x 2
      push := [(ap (ap (ap .S (ap .S (.x 0))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))) (ap (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1))))))), (ap (ap .S (ap .S (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 1)))) (ap (ap .S (.x 1)) (ap .S (ap .S (.x 1)))))))]
      frameLen := 10
      cY := 0
      ga := 0
      yb := 0
      fz := .x 2
      fpush := [(ap (ap (ap .S .S) (ap .S (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))), (ap (ap (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap (ap .S .S) (ap .S (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))) (ap (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))))), (ap (ap (ap .S (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))) (ap (ap (ap .S .S) (ap .S .S)) (ap .S (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))) (ap (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))) (ap .S (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))))))), (ap (ap .S (ap .S (ap (ap .S (ap .S (ap (ap (ap .S .S) (ap .S .S)) (ap .S .S)))) .S))) (ap (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))) (ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0)))))))] }]
  trLen := 28
  n0 := 0
  z0 := S

theorem check53 : SpineLift.checkPath (fun v => check c53 v) [] t53 = true := by decide +kernel

/-- **Sample 53** (LINEAR, duplicating): `SSS(S(SS(SS)(SS)))S` has no normal form; the node at path `[]` has the
four-phase round law of `c53` (blocks 3; frames 12, 14, 13, 10; transient 28 steps to parameter 0). -/
theorem spine53 : ¬ Ncfp.Normalizing t53 ∧ RoundLaw c53 [] t53 := sound check53

/-- The counter context has three holes and seven constant leaves; the base has 9 leaves. -/
theorem holes53 : holes c53.ctx = 3 ∧ consts c53.ctx = 7 ∧ leaves c53.base = 9 := ⟨rfl, rfl, rfl⟩

/-- **Size of the counter**: `2 * leaves (X n) + 7 = 25 * 3 ^ n`. -/
theorem size53 (n : Nat) : 2 * leaves (c53.X n) + 7 = 25 * 3 ^ n := by
  have h := leaves_X_three c53 holes53.1 n
  rwa [holes53.2.1, holes53.2.2] at h

/-- The round state of phase 0 (phase B) with parameter `n` is `S Q (S(S Q)) (X (n + 1))` on the rest. -/
theorem R53_X (n : Nat) (Z : Term) (rs : List Term) :
    c53.R 0 n Z rs = on (S ⬝ Q53 ⬝ (S ⬝ (S ⬝ Q53)) ⬝ c53.X (n + 1)) rs := rfl

/-- The round states have at least `3 ^ (n + 1)` leaves. -/
theorem R53_size (n : Nat) (Z : Term) (rs : List Term) : 3 ^ (n + 1) ≤ leaves (c53.R 0 n Z rs) := by
  rw [R53_X]
  refine Nat.le_trans ?_ (leaves_on_ge rs _)
  have h := pow_le_leaves_X c53 (n + 1)
  rw [holes53.1] at h
  exact Nat.le_trans h (Nat.le_add_left _ _)

theorem coeff53 : c53.len = 4 ∧ c53.drift = 1 ∧ c53.n0 = 0 ∧ c53.trLen = 28 ∧
    off c53 1 = 0 ∧ off c53 2 = 0 ∧ off c53 3 = 1 ∧
    base c53 1 = 12 ∧ base c53 2 = 26 ∧ base c53 3 = 39 ∧ base c53 4 = 52 ∧
    blk c53 1 = 3 ∧ blk c53 2 = 6 ∧ blk c53 3 = 9 ∧ blk c53 4 = 12 := by decide

/-- **Arithmetic of the orbit** (degree one): the counter at the start of cycle `q` is `q`; the head step count
there is `28 + 52 q + 12 tri q` (`tri q = q (q - 1) / 2`); a cycle from parameter `n` takes `52 + 12 n` head steps. -/
theorem arith53 (q : Nat) :
    c53.nAt (q * 4) = q ∧ c53.steps (q * 4) = 28 + 52 * q + 12 * tri q ∧
    ∀ n, c53.lenK 0 c53.len n = 52 + 12 * n := by
  obtain ⟨hl, hd, hn, ht, -, -, -, -, -, -, hb, -, -, -, hk⟩ := coeff53
  have := arith4 c53 (ok_of_checkPath c53 check53).2 52 hl hd hn hb hk q
  rwa [ht] at this

/-! ## Samples 22 and 52: the same nodes one argument down -/

/-- `S(SSS(S(SS(SS)))S)`, path `[(0, 0)]` (sample 22): `S t11`. -/
def t22 : Term := S ⬝ t11

/-- `S(SSS(S(SSSS))SS)`, path `[(0, 0)]` (sample 52): `S t23`. -/
def t52 : Term := S ⬝ t23

theorem check22 : SpineLift.checkPath (fun v => check c11 v) [(0, 0)] t22 = true := by decide +kernel
theorem check52 : SpineLift.checkPath (fun v => check c23 v) [(0, 0)] t52 = true := by decide +kernel

/-- **Sample 22**: `S(SSS(S(SS(SS)))S)` has no normal form; its node at path `[(0, 0)]` (that is `t11`) has the
round law of `c11`. -/
theorem spine22 : ¬ Ncfp.Normalizing t22 ∧ RoundLaw c11 [(0, 0)] t22 := sound check22

/-- **Sample 52**: `S(SSS(S(SSSS))SS)` has no normal form; its node at path `[(0, 0)]` (that is `t23`) has the
round law of `c23`. -/
theorem spine52 : ¬ Ncfp.Normalizing t52 ∧ RoundLaw c23 [(0, 0)] t52 := sound check52

end DupCert
