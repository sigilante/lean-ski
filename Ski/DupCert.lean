import Ski.OrbitArith
open Term

/-!
# DupCert: a certified orbit whose counter context duplicates its hole (LINEAR sample 11)

Notes: `notes/P3-D-dup.md` (trace reading, tags [L]/[T]/[H]); plan `notes/P3-ORBIT-ALGEBRA.md` (workstream P3-D).

THE ORBIT [read from the trace of the named term, hash-consed; `notes/checks/p3/dup/words2.py`].  The term
`t11 = SSS(S(SS(SS)))S` (sample 11 of `notes/checks/p1/phase/linear_sample.json`; P1 failure "duplicating") runs,
after 16 head steps, through rounds whose live part is `S g (S(S g)) W` with `g` a counter.  The counter values are
`X n = ctx^n [Q]`, `Q = S(S(SS(SS)))S`, with
  `ctx[x] = c[S x]`,  `c[y] = S S (S y) (y (S y))`,  so  `ctx[x] = S S (S(S x)) ((S x) (S(S x)))`:
the hole occurs THREE times.  One block (3 head steps) takes `S (ctx[g]) (S(S(ctx[g]))) W` to `S g (S(S g)) W`
and pushes two entries; only one copy of `g` comes back to the head, the other two go into the pushed entries,
which are never read again.  One cycle is four passes over the same counter value, with `W` in turn
`X (n+1)` (phase B), `c[X (n+1)]` (C), `S (X (n+1))` (D), `S (X n) (S(S(X n))) (X (n+1))` (A); the frame from
D to A raises the counter by one.  So the counter is degree one in rounds (drift 1 per cycle of 4 phases) while
the tree size of the counter is exponential: `2 * leaves (X n) + 7 = 7 * 3^(n+1)`.

THE SHAPE.  No new certificate shape is needed: `MultiCert.MCert` already fills EVERY variable of `ctx` with the
counter (`RoundCert.fill`, `MCert.itr`), and its block and frame tests are open runs, transferred to every
instance by `StallLaw.lift` whatever the multiplicity of a variable.  What the duplication changes is the SIZE of
the counter, not the round law.  This module proves that law once for every `MCert`:
* `leaves_fill`: `leaves (inst (fun _ => u) t) = holes t * leaves u + consts t` (every open term `t`);
* `leaves_X_succ`: `leaves (X (n+1)) = holes ctx * leaves (X n) + consts ctx`;
* `leaves_X_one`: if `holes ctx = 1`, `leaves (X n) = leaves base + n * consts ctx` (linear);
* `pow_le_leaves_X`: `holes ctx ^ n ≤ leaves (X n)` (exponential as soon as `holes ctx ≥ 2`).
INSTANCE (checked by `decide +kernel` through `SpineLift.checkPath`):
* `spine11 : ¬ Ncfp.Normalizing t11 ∧ MultiCert.RoundLaw c11 [] t11` (four phases; blocks 3; frames 8, 10, 9, 6;
  transient 16 steps to parameter 0);
* `spine22`: the same certificate at path `[(0, 0)]` of `t22 = S t11` (sample 22, `S(SSS(S(SS(SS)))S)`);
* `arith11`: drift 1, a cycle from parameter `n` takes `36 + 12 n` head steps, and the counter at round `4 q` is `q`;
* `size11`: `holes = 3`, `consts = 7`, `2 * leaves (X n) + 7 = 7 * 3^(n+1)`; `R11_X`, `R11_size`: the round state
  of phase 0 with parameter `n` is `S Q (S(S Q)) (X (n+1))` applied to the rest, so it has at least `3^(n+1)` leaves.
AXIOMS.  Every declaration is in the `#audit_clean` gate (`propext`, `Quot.sound` only).

NOT CLAIMED.  Nothing about any term other than `t11` and `t22`; nothing about the census class LINEAR, about the
other duplicating findings (23, 52, 53), or about duplicating orbits in general.  `check` is sufficient, not
necessary.  The theorems are about the head run `Hd` of the end node.  "Exponential size" is a statement about the
leaf count of the counter terms `X n` and of the round states; nothing is stated about any other measure (the shared
DAG of `X n` has size linear in `n`).  The counter update is `n ↦ n + 1` per cycle: this is NOT a doubling counter
and NOT an orbit outside degree one in round coordinates.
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

/-! ## The instance: LINEAR sample 11 -/

/-- `SSS(S(SS(SS)))S`, path `[]` (sample 11). -/
def t11 : Term := S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝ S

/-- `S(SSS(S(SS(SS)))S)`, path `[(0, 0)]` (sample 22): `S t11`. -/
def t22 : Term := S ⬝ t11

/-- The base `Q = S(S(SS(SS)))S`. -/
def Q : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝ S

/-- Four phases (B, C, D, A of the header), in `x 0 = g`, `x 1 = Y`; the counter context
`ctx[x] = S S (S(S x)) ((S x)(S(S x)))` (three holes). -/
def c11 : MCert where
  ctx := ap (ap (ap .S .S) (ap .S (ap .S (.x 0)))) (ap (ap .S (.x 0)) (ap .S (ap .S (.x 0))))
  base := Q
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
four-phase round law of `c11` (blocks 3; frames 8, 10, 9, 6 (yb 0, 0, 1, 0); transient 16 steps to parameter 0). -/
theorem spine11 : ¬ Ncfp.Normalizing t11 ∧ RoundLaw c11 [] t11 := sound check11

theorem check22 : SpineLift.checkPath (fun v => check c11 v) [(0, 0)] t22 = true := by decide +kernel

/-- **Sample 22** (LINEAR, duplicating): `S(SSS(S(SS(SS)))S)` has no normal form; its node at path `[(0, 0)]`
(that is `t11`) has the round law of `c11`. -/
theorem spine22 : ¬ Ncfp.Normalizing t22 ∧ RoundLaw c11 [(0, 0)] t22 := sound check22

/-- The counter context has three holes and seven constant leaves; the base has seven leaves. -/
theorem holes11 : holes c11.ctx = 3 ∧ consts c11.ctx = 7 ∧ leaves c11.base = 7 := ⟨rfl, rfl, rfl⟩

/-- **Size of the counter**: `2 * leaves (X n) + 7 = 7 * 3 ^ (n + 1)`, so `X n` has `7 (3^(n+1) - 1) / 2` leaves. -/
theorem size11 : ∀ n, 2 * leaves (c11.X n) + 7 = 7 * 3 ^ (n + 1)
  | 0 => rfl
  | n + 1 => by
    have ih := size11 n
    rw [leaves_X_succ, holes11.1, holes11.2.1, Nat.pow_succ]
    generalize 3 ^ (n + 1) = P at ih ⊢
    generalize leaves (c11.X n) = L at ih ⊢
    omega

/-- The round state of phase 0 (phase B) with parameter `n` is `S Q (S(S Q)) (X (n + 1))` on the rest. -/
theorem R11_X (n : Nat) (Z : Term) (rs : List Term) :
    c11.R 0 n Z rs = on (S ⬝ Q ⬝ (S ⬝ (S ⬝ Q)) ⬝ c11.X (n + 1)) rs := rfl

/-- The round states have at least `3 ^ (n + 1)` leaves. -/
theorem R11_size (n : Nat) (Z : Term) (rs : List Term) : 3 ^ (n + 1) ≤ leaves (c11.R 0 n Z rs) := by
  rw [R11_X]
  refine Nat.le_trans ?_ (leaves_on_ge rs _)
  have h := pow_le_leaves_X c11 (n + 1)
  rw [holes11.1] at h
  exact Nat.le_trans h (Nat.le_add_left _ _)

open OrbitArith (off base blk tri nAt_closed steps_closed lenK_closed ok_of_checkPath stepsAt)

theorem coeff11 : c11.len = 4 ∧ c11.drift = 1 ∧
    off c11 1 = 0 ∧ off c11 2 = 0 ∧ off c11 3 = 1 ∧
    base c11 1 = 8 ∧ base c11 2 = 18 ∧ base c11 3 = 27 ∧ base c11 4 = 36 ∧
    blk c11 1 = 3 ∧ blk c11 2 = 6 ∧ blk c11 3 = 9 ∧ blk c11 4 = 12 := by decide

/-- **Arithmetic of the orbit** (degree one): the counter at the start of cycle `q` is `q`; a cycle from
parameter `n` takes `36 + 12 n` head steps; the head step count at the start of cycle `q` is `16 + 36 q + 12 tri q`
(`tri q = q (q - 1) / 2`). -/
theorem arith11 (q : Nat) :
    c11.nAt (q * 4) = q ∧ c11.steps (q * 4) = 16 + 36 * q + 12 * tri q ∧
    ∀ n, c11.lenK 0 c11.len n = 36 + 12 * n := by
  have hall := (ok_of_checkPath c11 check11).2
  obtain ⟨hl, hd, -, -, -, -, -, -, hb4, -, -, -, hk4⟩ := coeff11
  have n0 := nAt_closed c11 hall q 0
  have s0 := steps_closed c11 hall q 0
  have hc := fun n => lenK_closed c11 hall n c11.len
  have hn : c11.n0 = 0 := rfl
  have ht : c11.trLen = 16 := rfl
  have ho0 : off c11 0 = 0 := rfl
  have hb0 : base c11 0 = 0 := rfl
  have hk0 : blk c11 0 = 0 := rfl
  simp only [stepsAt, hl, hd, hn, ht, ho0, hb0, hk0, hb4, hk4, Nat.add_zero] at n0 s0 hc
  refine ⟨by omega, by omega, fun n => by rw [hl]; exact hc n⟩

end DupCert
