import Ski.StallLaw
open Term

/-!
# RoundCert: a certificate checker for counter-pumped rounds; the round law of `S(S(S(S(SS)S))S)SS`

A head run whose rounds grow by one fixed block each time (a "bouncer") is certified by finite open runs.
The shape covered is: **a counter of `ctx`-layers over a base `A`, pumped down by a fixed open block, with a fixed
open frame between rounds that builds the next counter.**

DATA (`Cert`).  Open terms are `StallLaw.Tm`.  The live part of a state is one open template `top` in three
variables: `x 0 = g` (the counter being consumed), `x 1 = Y` (the next counter, read only), `x 2 = Z` (a rotating
entry).  `topI g Y Z` is its instance (variables `x 3`, … are read as `S`).
* the counter context `ctx` (every variable of `ctx` is the hole) and the base `A`: the counter is
  `X 0 = A`, `X (m + 1) = ctx[X m]` (`itr`);
* the block: `blockLen`, `zn`, `push`.  Checked: the open run of `blockLen` steps from `top` with `g := ctx[g]`
  ends at `top` with `Z := zn`, applied to `push`;
* the frame: `frameLen`, `fz`, `fpush` (variables `x 0 = X`, `x 2 = Z`).  Checked: the open run of `frameLen`
  steps from `top` with `g := A, Y := X` ends at `top` with `g := X, Y := ctx[X], Z := fz`, applied to `fpush`;
  and `frameLen ≥ 1`;
* the transient: `trLen`, `m0`, `z0`.  Checked: the closed head run (`runH`) of `trLen` steps from the term `t`
  ends at `R m0 z0 rs0` for some list `rs0` (found by `peel`), where the ROUND STATE is
  `R m Z rs = topI A (X m) Z` applied to `rs`.
`check c t` is the conjunction of these four decidable tests on finite data.

PROVED (generic, once, by induction; all terms, all lists):
* `block`: the checked block under any `g`, `Y`, `Z` and any further arguments.  `loop`: `j` blocks take the
  counter `itr c b j` down to `b` in `blockLen * j` steps, pushing the computed list `lo` (generic in `b`, `Y`,
  `Z`, the rest).  `frame`: the checked frame under any `X`, `Z`, rest.
* `round`: `Hd (frameLen + blockLen * m) (R m Z rs) (R (m + 1) Z' (L ++ rs))` with `(Z', L ++ rs) = roundOut m Z rs`:
  the old rest `rs` is never read and stays at the bottom.
* `run`: `check c t = true → ∀ r, Hd (steps r) t (R (m0 + r) …)`, where `steps 0 = trLen` and round `r` adds
  `frameLen + blockLen * (m0 + r)`.  `endless`: `check c t = true → Race.Endless t`.
INSTANCE.  `ex = S(S(S(S(SS)S))S)SS` with `cex` (counter context `D[·]`, `D = S s (S s)`, `s = S S`, base
`A = S s (S S (S s) (S s))`; block 6 steps, frame 8 steps, transient 83 steps to `m0 = 4`): `check_ex` by
`decide +kernel`; `round_ex` (round `r` takes `32 + 6 r` steps), `steps_ex` (`83 + r (3 r + 29)`), `endless_ex`.

NOT CLAIMED.  Nothing about the census class PERIODIC as a whole: the classifier's label is not formalised, and no
statement links `check` to it.  Nothing about any other term until its certificate is given and checked.  `check`
is sufficient, not necessary: bouncers of another shape (several counters, a block that opens `Y` or `Z`, a
frame that rewrites the rest) are not covered.  The theorems are about the head run `Hd` (S-redexes at the head
only).  For the example, `¬ HasHnf ex` follows separately from `HnfS.no_hnf_of_bot`, since `HnfS.fold ex = 36` (not stated as a theorem here).
-/

namespace RoundCert
open ParityStack (Hd runH)
open SteeredLoop (on)
open StallLaw (Tm cl inst trun ton lift inst_ton inst_cl)

/-! ## Substitution on open terms -/

/-- Simultaneous substitution of open terms for the variables. -/
def subst (σ : Nat → Tm) : Tm → Tm
  | .S => .S
  | .K => .K
  | .I => .I
  | .x i => σ i
  | .app f a => .app (subst σ f) (subst σ a)

theorem inst_subst (e : Nat → Term) (σ : Nat → Tm) : ∀ t : Tm, inst e (subst σ t) = inst (fun i => inst e (σ i)) t
  | .S => rfl
  | .K => rfl
  | .I => rfl
  | .x _ => rfl
  | .app f a => by simp only [subst, inst, inst_subst e σ f, inst_subst e σ a]

/-- The context `c` with every variable filled by `t`. -/
def fill (c t : Tm) : Tm := subst (fun _ => t) c

theorem inst_fill (e : Nat → Term) (c t : Tm) : inst e (fill c t) = inst (fun _ => inst e t) c := inst_subst e _ c

theorem inst_x (e : Nat → Term) (i : Nat) : inst e (.x i) = e i := rfl

/-- The environment `x 0 = g`, `x 1 = Y`, `x 2 = Z`, every other variable `S`. -/
def env3 (g Y Z : Term) : Nat → Term
  | 0 => g
  | 1 => Y
  | 2 => Z
  | _ => .S

/-- The substitution `x 0 = a`, `x 1 = b`, `x 2 = d`, every other variable kept. -/
def sub3 (a b d : Tm) : Nat → Tm
  | 0 => a
  | 1 => b
  | 2 => d
  | i => .x i

theorem env_sub3 (e : Nat → Term) (a b d : Tm) (h : ∀ i, 3 ≤ i → e i = .S) :
    (fun i => inst e (sub3 a b d i)) = env3 (inst e a) (inst e b) (inst e d) := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | i + 3 => exact h (i + 3) (by omega)

theorem env3_hi (g Y Z : Term) : ∀ i, 3 ≤ i → env3 g Y Z i = .S
  | 0, h | 1, h | 2, h => absurd h (by omega)
  | _ + 3, _ => rfl

/-! ## Certificates -/

/-- A certificate for a run of the shape "a counter of `ctx`-layers over `base`, pumped by a fixed open block,
with a fixed open frame between rounds".  See the module header for the variables. -/
structure Cert where
  /-- The counter context; every variable is the hole. -/
  ctx : Tm
  /-- The base of the counter. -/
  base : Term
  /-- The live part of a state, in `x 0 = g`, `x 1 = Y`, `x 2 = Z`. -/
  top : Tm
  blockLen : Nat
  /-- The new rotating entry after one block (in `g`, `Y`, `Z`; `g` is the counter after the block). -/
  zn : Tm
  /-- The entries pushed by one block (same variables). -/
  push : List Tm
  frameLen : Nat
  /-- The rotating entry after the frame (in `x 0 = X`, `x 2 = Z`). -/
  fz : Tm
  /-- The entries pushed by the frame (same variables). -/
  fpush : List Tm
  trLen : Nat
  m0 : Nat
  z0 : Term

namespace Cert
variable (c : Cert)

/-- The instance of the live template. -/
def topI (g Y Z : Term) : Term := inst (env3 g Y Z) c.top

/-- `itr b j`: the context applied `j` times to `b`. -/
def itr (b : Term) : Nat → Term
  | 0 => b
  | j + 1 => inst (fun _ => itr b j) c.ctx

/-- The counter `X m`. -/
def X (m : Nat) : Term := c.itr c.base m

/-- The round state: the live template at `g = A`, `Y = X m`, applied to the rest. -/
def R (m : Nat) (Z : Term) (rs : List Term) : Term := on (c.topI c.base (c.X m) Z) rs

/-- The block's open start and end. -/
def blockStart : Tm := subst (sub3 (fill c.ctx (.x 0)) (.x 1) (.x 2)) c.top
def blockEnd : Tm := ton (subst (sub3 (.x 0) (.x 1) c.zn) c.top) c.push

/-- The frame's open start and end. -/
def frameStart : Tm := subst (sub3 (cl c.base) (.x 0) (.x 2)) c.top
def frameEnd : Tm := ton (subst (sub3 (.x 0) (fill c.ctx (.x 0)) c.fz) c.top) c.fpush

end Cert

/-- `peel v u = some rs` when `u` is `v` applied to `rs`. -/
def peel (v : Term) : Term → Option (List Term)
  | .app f a => if Term.app f a = v then some [] else (peel v f).map (· ++ [a])
  | u => if u = v then some [] else none

theorem peel_atom {u v : Term} {rs : List Term} (h : (if u = v then some [] else none) = some rs) : on v rs = u := by
  by_cases hu : u = v
  · rw [if_pos hu] at h; cases h; exact hu.symm
  · rw [if_neg hu] at h; cases h

theorem peel_sound (v : Term) : ∀ {u : Term} {rs : List Term}, peel v u = some rs → on v rs = u
  | .app f a, rs, h => by
    by_cases hu : Term.app f a = v
    · simp only [peel, hu, if_true, Option.some.injEq] at h; subst h; exact hu.symm
    · simp only [peel, hu, if_false] at h
      cases hf : peel v f with
      | none => simp [hf] at h
      | some l =>
        simp only [hf, Option.map_some, Option.some.injEq] at h
        subst h
        have := peel_sound v hf
        show List.foldl Term.app v (l ++ [a]) = _
        rw [List.foldl_append]; show (on v l) ⬝ a = _; rw [this]
  | .S, _, h => peel_atom h
  | .K, _, h => peel_atom h
  | .I, _, h => peel_atom h

/-- The checker: four decidable tests on finite data. -/
def check (c : Cert) (t : Term) : Bool :=
  decide (trun c.blockLen c.blockStart = some c.blockEnd) &&
  decide (trun c.frameLen c.frameStart = some c.frameEnd) &&
  decide (0 < c.frameLen) &&
  ((runH c.trLen t).bind (peel (c.R c.m0 c.z0 []))).isSome

namespace Cert
variable (c : Cert)

theorem on_append (t : Term) (l r : List Term) : on t (l ++ r) = on (on t l) r := List.foldl_append ..

/-- **Block**, closed form: under any `g`, `Y`, `Z` and any further arguments. -/
theorem block (hb : trun c.blockLen c.blockStart = some c.blockEnd) (g Y Z : Term) (rs : List Term) :
    Hd c.blockLen (on (c.topI (inst (fun _ => g) c.ctx) Y Z) rs)
      (on (c.topI g Y (inst (env3 g Y Z) c.zn)) (c.push.map (inst (env3 g Y Z)) ++ rs)) := by
  have h := (lift (env3 g Y Z) hb).apps rs
  have e1 : inst (env3 g Y Z) c.blockStart = c.topI (inst (fun _ => g) c.ctx) Y Z := by
    simp only [blockStart, topI, inst_subst, env_sub3 _ _ _ _ (env3_hi g Y Z), inst_fill, inst_x]
    rfl
  have e2 : inst (env3 g Y Z) c.blockEnd = on (c.topI g Y (inst (env3 g Y Z) c.zn)) (c.push.map (inst (env3 g Y Z))) := by
    simp only [blockEnd, inst_ton, topI, inst_subst, env_sub3 _ _ _ _ (env3_hi g Y Z)]
    rfl
  rw [e1, e2] at h
  rw [on_append]; exact h

/-- What `j` blocks leave: the final rotating entry and the pushed list (the entries of the last block first). -/
def lo (b Y : Term) : Nat → Term → Term × List Term
  | 0, Z => (Z, [])
  | j + 1, Z =>
    let g := c.itr b j
    let r := lo b Y j (inst (env3 g Y Z) c.zn)
    (r.1, r.2 ++ c.push.map (inst (env3 g Y Z)))

/-- **Inner loop**: `j` blocks take the counter `itr b j` down to `b` in `blockLen * j` steps. -/
theorem loop (hb : trun c.blockLen c.blockStart = some c.blockEnd) (b Y : Term) :
    ∀ (j : Nat) (Z : Term) (rs : List Term),
    Hd (c.blockLen * j) (on (c.topI (c.itr b j) Y Z) rs) (on (c.topI b Y (c.lo b Y j Z).1) ((c.lo b Y j Z).2 ++ rs))
  | 0, Z, rs => by simpa [lo, itr] using Hd.refl (on (c.topI b Y Z) rs)
  | j + 1, Z, rs => by
    have h1 := c.block hb (c.itr b j) Y Z rs
    have h2 := loop hb b Y j (inst (env3 (c.itr b j) Y Z) c.zn) (c.push.map (inst (env3 (c.itr b j) Y Z)) ++ rs)
    have h3 := h1.trans h2
    rw [show c.blockLen * (j + 1) = c.blockLen + c.blockLen * j by rw [Nat.mul_succ, Nat.add_comm]]
    simpa only [lo, itr, List.append_assoc] using h3

/-- **Frame**, closed form: under any `X`, `Z` and any further arguments. -/
theorem frame (hf : trun c.frameLen c.frameStart = some c.frameEnd) (Xt Z : Term) (rs : List Term) :
    Hd c.frameLen (on (c.topI c.base Xt Z) rs)
      (on (c.topI Xt (inst (fun _ => Xt) c.ctx) (inst (env3 Xt .S Z) c.fz)) (c.fpush.map (inst (env3 Xt .S Z)) ++ rs)) := by
  have h := (lift (env3 Xt .S Z) hf).apps rs
  have e1 : inst (env3 Xt .S Z) c.frameStart = c.topI c.base Xt Z := by
    simp only [frameStart, topI, inst_subst, env_sub3 _ _ _ _ (env3_hi Xt .S Z), inst_cl, inst_x]
    rfl
  have e2 : inst (env3 Xt .S Z) c.frameEnd =
      on (c.topI Xt (inst (fun _ => Xt) c.ctx) (inst (env3 Xt .S Z) c.fz)) (c.fpush.map (inst (env3 Xt .S Z))) := by
    simp only [frameEnd, inst_ton, topI, inst_subst, env_sub3 _ _ _ _ (env3_hi Xt .S Z), inst_fill, inst_x]
    rfl
  rw [e1, e2] at h
  rw [on_append]; exact h

/-- The state after one round from counter `m`: the new rotating entry and the new rest (old rest at the bottom). -/
def roundOut (m : Nat) (Z : Term) (rs : List Term) : Term × List Term :=
  let Zf := inst (env3 (c.X m) .S Z) c.fz
  let p := c.lo c.base (c.X (m + 1)) m Zf
  (p.1, p.2 ++ c.fpush.map (inst (env3 (c.X m) .S Z)) ++ rs)

/-- **Round law**: the frame, then `m` blocks; the old rest `rs` is never read. -/
theorem round (hb : trun c.blockLen c.blockStart = some c.blockEnd)
    (hf : trun c.frameLen c.frameStart = some c.frameEnd) (m : Nat) (Z : Term) (rs : List Term) :
    Hd (c.frameLen + c.blockLen * m) (c.R m Z rs) (c.R (m + 1) (c.roundOut m Z rs).1 (c.roundOut m Z rs).2) := by
  have h1 := c.frame hf (c.X m) Z rs
  have h2 := c.loop hb c.base (c.X (m + 1)) m (inst (env3 (c.X m) .S Z) c.fz)
    (c.fpush.map (inst (env3 (c.X m) .S Z)) ++ rs)
  have h3 := h1.trans h2
  simpa only [R, roundOut, List.append_assoc] using h3

/-- The rest at the end of the transient (empty if the check fails). -/
def rs0 (t : Term) : List Term := ((runH c.trLen t).bind (peel (c.R c.m0 c.z0 []))).getD []

/-- The state at the start of round `r`: rotating entry and rest. -/
def stateAt (t : Term) : Nat → Term × List Term
  | 0 => (c.z0, c.rs0 t)
  | r + 1 => c.roundOut (c.m0 + r) (stateAt t r).1 (stateAt t r).2

/-- The step count at the start of round `r`. -/
def steps : Nat → Nat
  | 0 => c.trLen
  | r + 1 => steps r + (c.frameLen + c.blockLen * (c.m0 + r))

theorem transient {t : Term} (h : ((runH c.trLen t).bind (peel (c.R c.m0 c.z0 []))).isSome = true) :
    Hd c.trLen t (c.R c.m0 c.z0 (c.rs0 t)) := by
  cases hr : runH c.trLen t with
  | none => simp [hr] at h
  | some u =>
    cases hp : peel (c.R c.m0 c.z0 []) u with
    | none => simp [hr, hp] at h
    | some l =>
      have e : c.R c.m0 c.z0 (c.rs0 t) = u := by
        have := peel_sound _ hp
        simp only [rs0, hr, hp, Option.bind_some, Option.getD_some]
        rw [← this]; simp only [R, on, List.foldl_nil]
      rw [e]; exact Hd.of_runH hr

end Cert

open Cert

/-- **Soundness**: a checked certificate gives the whole run, for every round `r`. -/
theorem run {c : Cert} {t : Term} (h : check c t = true) :
    ∀ r, Hd (c.steps r) t (c.R (c.m0 + r) (c.stateAt t r).1 (c.stateAt t r).2) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb, hf⟩, _⟩, ht⟩ := h
  intro r
  induction r with
  | zero => exact c.transient ht
  | succ r ih => exact ih.trans (c.round hb hf (c.m0 + r) _ _)

theorem steps_ge {c : Cert} (hf : 0 < c.frameLen) : ∀ r, r ≤ c.steps r
  | 0 => Nat.zero_le _
  | r + 1 => by have := steps_ge hf r; simp only [steps]; omega

/-- **Soundness, divergence**: a checked certificate gives an endless head run. -/
theorem endless {c : Cert} {t : Term} (h : check c t = true) : Race.Endless t := by
  intro j
  have hr := (run h (j + 1)).iter
  have hf : 0 < c.frameLen := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2
  exact hr.2 j (by have := steps_ge hf (j + 1); omega)

/-! ## The instance: `S(S(S(S(SS)S))S)SS` -/
namespace Ex

def s : Term := S ⬝ S
def D : Term := S ⬝ s ⬝ (S ⬝ s)
def T1 : Term := S ⬝ S ⬝ (S ⬝ s) ⬝ (S ⬝ s)
def A : Term := S ⬝ s ⬝ T1
/-- The term `S(S(S(S(SS)S))S)SS`. -/
def ex : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S)) ⬝ S) ⬝ S ⬝ S

def ap (f a : Tm) : Tm := .app f a
def vg : Tm := .x 0
def vY : Tm := .x 1
def vZ : Tm := .x 2

/-- The certificate: live part `S (g Y) (Y (g Y)) Z`; counter context `D [·]`, base `A`; block (6 steps)
`Z := g (S s g) Y`, pushing `Z, Y (D g Y) Z`; frame (8 steps) keeping `Z`, pushing `X (T1 X) Z, X (A X) Z`;
transient 83 steps to `m0 = 4`, `z0 = P A (X 4)` with `P g Y = g (S s g) Y`. -/
def cex : Cert where
  ctx := ap (cl D) (.x 0)
  base := A
  top := ton .S [ap vg vY, ap vY (ap vg vY), vZ]
  blockLen := 6
  zn := ap (ap vg (ap (cl (S ⬝ s)) vg)) vY
  push := [vZ, ap (ap vY (ap (ap (cl D) vg) vY)) vZ]
  frameLen := 8
  fz := vZ
  fpush := [ap (ap vg (ap (cl T1) vg)) vZ, ap (ap vg (ap (cl A) vg)) vZ]
  trLen := 83
  m0 := 4
  z0 := A ⬝ (S ⬝ s ⬝ A) ⬝ (D ⬝ (D ⬝ (D ⬝ (D ⬝ A))))

theorem check_ex : check cex ex = true := by decide +kernel

/-- The counter: `X 0 = A`, `X (m + 1) = D (X m)`. -/
theorem X_ex (m : Nat) : cex.X (m + 1) = D ⬝ cex.X m := by
  show inst (fun _ => cex.X m) (ap (cl D) (.x 0)) = _
  simp only [ap, inst, inst_cl]

/-- The round state is `S (A X) (X (A X)) Z rs` with `X = D^m A`. -/
theorem R_ex (m : Nat) (Zt : Term) (rs : List Term) :
    cex.R m Zt rs = on S ([A ⬝ cex.X m, cex.X m ⬝ (A ⬝ cex.X m), Zt] ++ rs) := rfl

/-- **Round law of the example**: round `r` (counter `m = r + 4`) takes `32 + 6 r` head steps; the old rest is untouched. -/
theorem round_ex (r : Nat) (Zt : Term) (rs : List Term) :
    Hd (32 + 6 * r) (cex.R (r + 4) Zt rs)
      (cex.R (r + 5) (cex.roundOut (r + 4) Zt rs).1 (cex.roundOut (r + 4) Zt rs).2) :=
  (cex.round (by decide) (by decide) (r + 4) Zt rs).cast (by show 8 + 6 * (r + 4) = _; omega)

/-- The whole run of the example, from the generic theorem. -/
theorem run_ex (r : Nat) : Hd (cex.steps r) ex (cex.R (4 + r) (cex.stateAt ex r).1 (cex.stateAt ex r).2) :=
  run check_ex r

/-- Round `r` adds `32 + 6 r` steps; in closed form, round `r` starts at step `83 + r (3 r + 29)`. -/
theorem steps_succ_ex (r : Nat) : cex.steps (r + 1) = cex.steps r + (32 + 6 * r) := by
  show cex.steps r + (8 + 6 * (4 + r)) = _; omega

theorem steps_ex : ∀ r, cex.steps r = 83 + r * (3 * r + 29)
  | 0 => rfl
  | r + 1 => by
    rw [steps_succ_ex, steps_ex r]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]; omega

/-- `ex` has an endless head run (from the generic theorem). -/
theorem endless_ex : Race.Endless ex := endless check_ex

end Ex
end RoundCert

