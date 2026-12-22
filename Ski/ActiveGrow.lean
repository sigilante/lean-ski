import Ski.Step2Reload
open Term HnfS LoopContract Step2Reload

/-!
# ActiveGrow: Closed Pure-S Active-Register Unwinding Machine

A 305-leaf closed pure-S term (`start_pure`, `start_size`) whose active register `R_k`
accumulates one `tb_direct` layer per pass (`R_0 → R_1 → R_2 → ...`) under the two-channel
unwinding contract `ActiveReg`.

**What is proved.**
- `k_grow_passes` & `unbounded_pass_growth`: for every `k : Nat`, starting from `start`,
  the head run reaches checkpoint `F1 ⬝ hl D0 R_k` (with `ActiveReg (450 * k) (147 * k) R_k`)
  in `totalSteps k` steps, and the `k`-th pass reaches `F1 ⬝ hl D0 R_{k+1}` in **exact**
  `384 + 597 * k` head-reduction steps (`+450` on `zv` and `+147` on `wp_lin` per pass).
- `endless`: `∀ N, ∃ n t, N ≤ n ∧ Hd n start t`.

**What this is not.**
This module does not formally prove trace-level non-periodicity, first-return minimality of
`384 + 597 * k` to `F1 ⬝ hl D0 _`, or strict term-size growth `sz R_k < sz R_{k+1}`
(since `Step2Reload.tb_new_wp` existentially hides the wrapped register `R'`).
-/

namespace ActiveGrow
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy
open PushPop hiding rd
open Launch hiding push_rule read_top decides wd
open TruePop hiding rest_rule
open StackTable (mu fm act)
open FirstReader (Pk pk_vb hl re vk)
open LastingPair (cv cv_picks hl_second)
open ReusedLoop (zv qf rd again)

/-! ## Construction definitions -/

def D0 : Term := ba S C_zero

def tb_direct (A1 : Term) : Term :=
  T3 ⬝ S ⬝ J (S ⬝ (S ⬝ rd) ⬝ (T3 ⬝ A1))

def A_push : Term :=
  U T3 (U (S ⬝ (S ⬝ rd)) (U (S ⬝ S) (U S (U (T3 ⬝ S) (U (S ⬝ (T3 ⬝ D0)) F1)))))

def o0 : Term := tb_new A_push

def start : Term := F1 ⬝ hl D0 o0

/-! ## Purity and size -/

theorem d0_pure : PureS D0 :=
  Step2Reload.d_pure 0

theorem a_push_pure : PureS A_push := by
  have hd : PureS D0 := d0_pure
  simp only [A_push, U, T3, ReusedLoop.rd, FirstReader.lk, FirstReader.fin, qf, F1]
  repeat first | exact hd | constructor

theorem start_pure : PureS start := by
  have hd : PureS D0 := d0_pure
  have ha : PureS A_push := a_push_pure
  simp only [start, o0, tb_new, de_new, act, hl, J, U, T3, g, ReusedLoop.rd, FirstReader.lk,
    FirstReader.fin, qf, F1]
  repeat first | exact hd | exact ha | constructor

theorem start_size : TransferLoop.sz start = 305 := rfl

/-! ## Core single-layer reduction rules -/

set_option maxRecDepth 8000 in
theorem tb_direct_wp (A1 X : Term) :
    Go 61 (tb_direct A1 ⬝ wp_lin X) (A1 ⬝ wp_lin X) :=
  go_of ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _],
    .of_runH rfl⟩

set_option maxRecDepth 32000 in
theorem tb_direct_zv_hl (A1 R : Term) :
    Go 368 (tb_direct A1 ⬝ zv (hl D0 R)) (A1 ⬝ zv (hl D0 R)) := by
  refine go_of ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                 _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                 _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                 _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                 _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                 _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                 _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                 _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩

theorem a_push_rule (R : Term) :
    Go 12 (A_push ⬝ R) (F1 ⬝ hl D0 (tb_direct R)) :=
  go_of ⟨[_, _, _, _, _, _], .of_runH rfl⟩

/-! ## Active-layer contract and unboundedly growing passes -/

/-- `ActiveReg sz sw R` states that active register `R`:
1. On `zv (hl D0 S_top)`, unwinds in `sz` steps to `o0 ⬝ zv (hl D0 S_top)`;
2. On `wp_lin X`, unwinds in `sw` steps to `o0 ⬝ wp_lin X`. -/
structure ActiveReg (sz sw : Nat) (R : Term) : Prop where
  on_zv : ∀ S_top, Go sz (R ⬝ zv (hl D0 S_top)) (o0 ⬝ zv (hl D0 S_top))
  on_wp : ∀ X, Go sw (R ⬝ wp_lin X) (o0 ⬝ wp_lin X)

theorem activeReg_o0 : ActiveReg 0 0 o0 where
  on_zv _ := Go.refl _
  on_wp _ := Go.refl _

/-- One full pass from `F1 ⬝ hl D0 R` (for any `ActiveReg sz sw R`):
executes in **exact** `384 + sz + sw` head-reduction steps and lands in
`F1 ⬝ hl D0 R_next` where `ActiveReg (450 + sz) (147 + sw) R_next`. -/
theorem grow_pass {sz sw : Nat} {R : Term} (hR : ActiveReg sz sw R) :
    ∃ R_next, ActiveReg (450 + sz) (147 + sw) R_next ∧
      Go (384 + sz + sw) (F1 ⬝ hl D0 R) (F1 ⬝ hl D0 R_next) := by
  let q0 := hl D0 R
  have h1 : Go 16 (F1 ⬝ q0) (q0 ⬝ zv q0) := fun r => ReusedLoop.start q0 r
  have h2 : Go 10 (q0 ⬝ zv q0) (R ⬝ zv q0) := fun r => hl_second D0 R (S ⬝ q0) r
  have h3 : Go sz (R ⬝ zv q0) (o0 ⬝ zv q0) := hR.on_zv R
  obtain ⟨o, h4, ho⟩ := tb_new_zv A_push q0
  let V := vk qf o
  let u := J C_zero ⬝ V
  let W := V ⬝ nn u
  have h5 : Go 9 (q0 ⬝ V) (D0 ⬝ V) := (hl_hold D0 R).w.pair.first (pk_vb _ : Pk 4 V)
  have h6 : Go 10 (D0 ⬝ V) (W ⬝ (C_zero ⬝ nn u ⬝ W)) := fun r => SameCopy.base_rule S C_zero V r
  have h7 : Go 12 (W ⬝ (C_zero ⬝ nn u ⬝ W)) (C_zero ⬝ nn u ⬝ W) :=
    fun r => EndOfPass.at_base qf o C_zero u W r
  have h8 : Go 70 (C_zero ⬝ nn u ⬝ W) (W ⬝ wp_lin W) := c_zero_rule u W
  have h9 : Go 68 (W ⬝ wp_lin W) (o ⬝ wp_lin W) := vk_wp o u W
  have h10 : Go 1 (o ⬝ wp_lin W) (q0 ⬝ wp_lin W) := ho (wp_lin W)
  have h11 : Go 8 (q0 ⬝ wp_lin W) (R ⬝ wp_lin W) := hl_wp D0 R W
  have h12 : Go sw (R ⬝ wp_lin W) (o0 ⬝ wp_lin W) := hR.on_wp W
  obtain ⟨R', h13, hRz, hRw⟩ := tb_new_wp A_push W
  have h14 : Go 12 (A_push ⬝ R') (F1 ⬝ hl D0 (tb_direct R')) := a_push_rule R'
  have hNext : ActiveReg (450 + sz) (147 + sw) (tb_direct R') := {
    on_zv := fun S_top => by
      let q := hl D0 S_top
      have g1 : Go 368 (tb_direct R' ⬝ zv q) (R' ⬝ zv q) := tb_direct_zv_hl R' S_top
      have g2 : Go 11 (R' ⬝ zv q) (W ⬝ zv q) := hRz q
      have g3 : Go 60 (W ⬝ zv q) (o ⬝ zv q) := fun r => again o u (S ⬝ q) r
      have g4 : Go 1 (o ⬝ zv q) (q0 ⬝ zv q) := ho (zv q)
      have g5 : Go 10 (q0 ⬝ zv q) (R ⬝ zv q) := fun r => hl_second D0 R (S ⬝ q) r
      have g6 : Go sz (R ⬝ zv q) (o0 ⬝ zv q) := hR.on_zv S_top
      exact (((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).cast (by omega)
    on_wp := fun Y => by
      have g1 : Go 61 (tb_direct R' ⬝ wp_lin Y) (R' ⬝ wp_lin Y) := tb_direct_wp R' Y
      have g2 : Go 9 (R' ⬝ wp_lin Y) (W ⬝ wp_lin Y) := hRw Y
      have g3 : Go 68 (W ⬝ wp_lin Y) (o ⬝ wp_lin Y) := vk_wp o u Y
      have g4 : Go 1 (o ⬝ wp_lin Y) (q0 ⬝ wp_lin Y) := ho (wp_lin Y)
      have g5 : Go 8 (q0 ⬝ wp_lin Y) (R ⬝ wp_lin Y) := hl_wp D0 R Y
      have g6 : Go sw (R ⬝ wp_lin Y) (o0 ⬝ wp_lin Y) := hR.on_wp Y
      exact (((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).cast (by omega)
  }
  exact ⟨tb_direct R', hNext,
    (((((((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans
      h9).trans h10).trans h11).trans h12).trans h13).trans h14).cast (by omega)⟩

/-- Exact duration of pass `k`: `384 + 597 * k` (`384, 981, 1578, 2175, 2772, ...`). -/
def passDur (k : Nat) : Nat := 384 + 597 * k

/-- Total steps after `k` passes from `start`. -/
def totalSteps : Nat → Nat
  | 0 => 0
  | k + 1 => totalSteps k + passDur k

/-- After `k` passes from `start`, the closed pure-S term `start` reaches `F1 ⬝ hl D0 R_k`
with `ActiveReg (450 * k) (147 * k) R_k`. -/
theorem k_grow_passes : ∀ k : Nat,
    ∃ R, ActiveReg (450 * k) (147 * k) R ∧ Go (totalSteps k) start (F1 ⬝ hl D0 R)
  | 0 => ⟨o0, activeReg_o0, Go.refl start⟩
  | k + 1 => by
    obtain ⟨R, hR, hrun⟩ := k_grow_passes k
    obtain ⟨R', hR', hpass⟩ := grow_pass hR
    refine ⟨R', ?_, (hrun.trans hpass).cast ?_⟩
    · simpa [Nat.mul_succ, Nat.add_comm] using hR'
    · simp [totalSteps, passDur]
      omega

/-- **Unbounded growth theorem**: for every `k`, pass `k` from the `k`-th checkpoint
executes in exact `384 + 597 * k` head-reduction steps and advances to checkpoint `k + 1`. -/
theorem unbounded_pass_growth (k : Nat) :
    ∃ R R', Go (totalSteps k) start (F1 ⬝ hl D0 R) ∧
      Go (384 + 597 * k) (F1 ⬝ hl D0 R) (F1 ⬝ hl D0 R') := by
  obtain ⟨R, hR, hrun⟩ := k_grow_passes k
  obtain ⟨R', _, hpass⟩ := grow_pass hR
  exact ⟨R, R', hrun, hpass.cast (by omega)⟩

/-- **Endlessness**: `start` never halts (`∀ N, ∃ n t, N ≤ n ∧ Hd n start t`). -/
theorem endless (N : Nat) : ∃ n t, N ≤ n ∧ Hd n start t := by
  obtain ⟨R, _, hrun⟩ := k_grow_passes N
  obtain ⟨r, h⟩ := hrun []
  have hle : N ≤ totalSteps N := by
    induction N with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      simp only [totalSteps, passDur]
      omega
  exact ⟨totalSteps N, on (F1 ⬝ hl D0 R) r, hle, h⟩

end ActiveGrow
