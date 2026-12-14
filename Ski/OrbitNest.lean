import Ski.OrbitAlg
open Term

/-!
# OrbitNest: nested certificates and clock transfer

In `RoundCert` and `MultiCert`, a block is ONE fixed open run, so its length is a constant, and every counter
moves by a constant per phase (`mcert_const_increment`, and `mcert_no_transfer`: `k` cycles move the parameter
by `k * drift`).  This module lets a whole parameter-dependent loop serve as a block.

PROVED (generic).
* Pumps.  `pump_iter`: a stroke law `Hd (A + B * p) (S (j + 1) p a) (S j (p + D) (f j p a))` (for all `j`, `p`,
  `a`) iterates to `k` strokes in `pumpLen A B D k p` steps; `pumpLen_closed`:
  `pumpLen A B D k p = k * A + B * (k * p) + B * D * tri k`, with `two_tri : 2 * tri k + k = k * k`.
* Nested certificates (`NCert`, checked by `check`: three open runs by `trun`, `ofr ≥ 1`, a transient).  Template
  variables: `g` (outer counter, consumed), `Y` (next outer counter), `h` (inner counter, consumed), `P` (next
  inner counter).  Open-template laws, generic under `StallLaw.lift`: `iblock`, and `iloop` (`j` inner blocks
  in `ib * j` steps, for EVERY outer `g`, `Y` and every `P`); `oblock`: one outer block is one inner round (inner
  frame, then `p` inner blocks), `ifr + ib * p` steps, inner counter `p ↦ p + 1`, for every outer `g`, `Y`, `rs`.
  `round`: the outer frame, then `m` outer blocks (`pump_iter` with `D = 1`):
  `Hd (roundLen m p) (R m p rs) (R (m + 1) (p + m) …)`.  `run`, `endless`.
* Growth.  `roundLen_closed`: `roundLen m p = ofr + (m * ifr + ib * (m * p) + ib * 1 * tri m)`;
  `pAt_closed : 2 * pAt r + r = 2 * p0 + 2 * r * m0 + r * r`; `roundLen_cubic`:
  `ib * r³ ≤ 2 * roundLen (mAt r) (pAt r) + ib * r²` (round length at least cubic in the round number when
  `ib ≥ 1`; that the total step count is then at least quartic follows by summation but is NOT formalized).
  Caveat: `check` does not require the counter contexts to be non-degenerate; if `ictx` or `octx` is a variable or
  closed context, the counters are bookkeeping indices of the certificate, not distinct terms of the run.
* Clock transfer.  `pAt_succ`: the inner counter grows each round by the outer counter `mAt r`, which is the
  number of outer blocks of that round; `pAt_eq_blocks : pAt r = p0 + blocks r` (the inner counter counts the
  outer blocks run so far).

NOT CLAIMED.  No pure-S (or any) term is shown to have a checked `NCert`: there is no instance, and none was
searched for.  The inner level is one-phase (RoundCert-shaped, no rotating entry `Z`); a multi-phase inner cycle
as a block is not formalised.  Transfer "per head step" (a counter growing by the other orbit's head-step count)
is not realised: in `NCert` counters grow only at frames, one layer per inner frame.  Nothing about census
classes, universality, or decidability of normalization or firing.
-/

namespace OrbitNest
open ParityStack (Hd runH)
open SteeredLoop (on)
open StallLaw (Tm cl inst trun ton lift inst_ton inst_cl)
open RoundCert (subst fill inst_subst inst_fill inst_x peel peel_sound)

theorem on_append (t : Term) (l r : List Term) : on t (l ++ r) = on (on t l) r := List.foldl_append ..

/-! ## Parametric pumps (abstract) -/

section pump
variable {α : Type}

/-- Steps of `k` pump strokes from parameter `p`: stroke `i` costs `A + B * (p + i * D)`. -/
def pumpLen (A B D : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, p => A + B * p + pumpLen A B D k (p + D)

/-- The data after `k` strokes. -/
def pumpOut (f : Nat → Nat → α → α) (D : Nat) : Nat → Nat → α → α
  | 0, _, a => a
  | k + 1, p, a => pumpOut f D k (p + D) (f k p a)

/-- **Pump law, iterated**: if one stroke from `S (j + 1) p a` takes `A + B * p` head steps to `S j (p + D) (f j p a)`
(for every `j`, `p`, `a`), then `k` strokes take `S k p a` to `S 0 (p + k * D) …` in `pumpLen A B D k p` steps. -/
theorem pump_iter (S : Nat → Nat → α → Term) (A B D : Nat) (f : Nat → Nat → α → α)
    (h : ∀ j p a, Hd (A + B * p) (S (j + 1) p a) (S j (p + D) (f j p a))) :
    ∀ k p a, Hd (pumpLen A B D k p) (S k p a) (S 0 (p + k * D) (pumpOut f D k p a))
  | 0, p, a => by rw [Nat.zero_mul, Nat.add_zero]; exact Hd.refl _
  | k + 1, p, a => by
    have h2 := pump_iter S A B D f h k (p + D) (f k p a)
    rw [show p + D + k * D = p + (k + 1) * D by rw [Nat.succ_mul]; omega] at h2
    exact (h k p a).trans h2

theorem pumpLen_ge (A B D : Nat) : ∀ k p, k * (B * p) ≤ pumpLen A B D k p
  | 0, p => by rw [Nat.zero_mul]; exact Nat.zero_le _
  | k + 1, p => by
    have h1 := pumpLen_ge A B D k (p + D)
    have h2 : k * (B * p) ≤ k * (B * (p + D)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    show (k + 1) * (B * p) ≤ A + B * p + pumpLen A B D k (p + D)
    rw [Nat.succ_mul]; omega

/-- `tri k = 0 + 1 + … + (k - 1)`. -/
def tri : Nat → Nat
  | 0 => 0
  | k + 1 => tri k + k

theorem two_tri : ∀ k, 2 * tri k + k = k * k
  | 0 => rfl
  | k + 1 => by
    have := two_tri k
    show 2 * (tri k + k) + (k + 1) = (k + 1) * (k + 1)
    rw [Nat.mul_add (k + 1) k 1, Nat.add_mul k 1 k, Nat.one_mul, Nat.mul_one]; omega

/-- **Closed form**: `k` strokes take `k * A + B * (k * p) + B * D * tri k` steps. -/
theorem pumpLen_closed (A B D : Nat) : ∀ k p, pumpLen A B D k p = k * A + B * (k * p) + B * D * tri k
  | 0, p => by simp only [pumpLen, tri, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
  | k + 1, p => by
    rw [pumpLen, pumpLen_closed A B D k (p + D), tri, Nat.succ_mul, Nat.succ_mul, Nat.mul_add, Nat.mul_add,
      Nat.mul_add]
    have e : B * (k * D) = B * D * k := by rw [Nat.mul_assoc, Nat.mul_comm k D]
    rw [e, Nat.mul_add (B * D) (tri k) k]; omega

end pump

/-! ## Four-variable templates -/

/-- The environment `x 0 = g`, `x 1 = Y`, `x 2 = h`, `x 3 = P`, every other variable `S`. -/
def env4 (g Y h P : Term) : Nat → Term
  | 0 => g
  | 1 => Y
  | 2 => h
  | 3 => P
  | _ => .S

/-- The substitution `x 0 … x 3 ↦ a, b, c, d`, every other variable kept. -/
def sub4 (a b c d : Tm) : Nat → Tm
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | i => .x i

theorem env_sub4 (e : Nat → Term) (a b c d : Tm) (h : ∀ i, 4 ≤ i → e i = .S) :
    (fun i => inst e (sub4 a b c d i)) = env4 (inst e a) (inst e b) (inst e c) (inst e d) := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | i + 4 => exact h (i + 4) (by omega)

theorem env4_hi (g Y h P : Term) : ∀ i, 4 ≤ i → env4 g Y h P i = .S
  | 0, h | 1, h | 2, h | 3, h => absurd h (by omega)
  | _ + 4, _ => rfl

/-- `itr ctx b j`: the context applied `j` times to `b`. -/
def itr (ctx : Tm) (b : Term) : Nat → Term
  | 0 => b
  | j + 1 => inst (fun _ => itr ctx b j) ctx

/-! ## Nested certificates -/

/-- A NESTED certificate.  The live template `top` has four variables: `x 0 = g` (the outer counter being
consumed), `x 1 = Y` (the next outer counter), `x 2 = h` (the inner counter being consumed), `x 3 = P` (the next
inner counter).  Outer counter `Xo m = octx^m [obase]`, inner counter `Xi p = ictx^p [ibase]`.
* inner block (`ib` steps): `top[h := ictx[h]]` runs to `top` applied to `ipush`;
* inner frame = one OUTER block (`ifr` steps): `top[g := octx[g], h := ibase]` runs to
  `top[h := P, P := ictx[P]]` applied to `ifpush` (one outer layer consumed, the inner counter restarted at `P`,
  `P` grown by one);
* outer frame (`ofr ≥ 1` steps): `top[g := obase, Y := x 0, h := ibase]` runs to
  `top[g := x 0, Y := octx[x 0], h := ibase]` applied to `ofpush`;
* transient: `trLen` closed head steps from `t` reach `R m0 p0 rs0`. -/
structure NCert where
  octx : Tm
  obase : Term
  ictx : Tm
  ibase : Term
  top : Tm
  ib : Nat
  ipush : List Tm
  ifr : Nat
  ifpush : List Tm
  ofr : Nat
  ofpush : List Tm
  trLen : Nat
  m0 : Nat
  p0 : Nat

namespace NCert
variable (c : NCert)

def T (g Y h P : Term) : Term := inst (env4 g Y h P) c.top
def Xo (m : Nat) : Term := itr c.octx c.obase m
def Xi (p : Nat) : Term := itr c.ictx c.ibase p

/-- The round state: outer counter `m` (in `Y`), inner counter `p` (in `P`). -/
def R (m p : Nat) (rs : List Term) : Term := on (c.T c.obase (c.Xo m) c.ibase (c.Xi p)) rs

def ibStart : Tm := subst (sub4 (.x 0) (.x 1) (fill c.ictx (.x 2)) (.x 3)) c.top
def ibEnd : Tm := ton c.top c.ipush
def ifStart : Tm := subst (sub4 (fill c.octx (.x 0)) (.x 1) (cl c.ibase) (.x 3)) c.top
def ifEnd : Tm := ton (subst (sub4 (.x 0) (.x 1) (.x 3) (fill c.ictx (.x 3))) c.top) c.ifpush
def ofStart : Tm := subst (sub4 (cl c.obase) (.x 0) (cl c.ibase) (.x 3)) c.top
def ofEnd : Tm := ton (subst (sub4 (.x 0) (fill c.octx (.x 0)) (cl c.ibase) (.x 3)) c.top) c.ofpush

end NCert

/-- The checker: three open runs, `ofr ≥ 1`, and the transient. -/
def check (c : NCert) (t : Term) : Bool :=
  decide (trun c.ib c.ibStart = some c.ibEnd) &&
  decide (trun c.ifr c.ifStart = some c.ifEnd) &&
  decide (trun c.ofr c.ofStart = some c.ofEnd) &&
  decide (0 < c.ofr) &&
  ((runH c.trLen t).bind (peel (c.R c.m0 c.p0 []))).isSome

namespace NCert
variable (c : NCert)

/-- **Inner block**, generic in the outer counter `g`, `Y` and the inner `P`. -/
theorem iblock (hb : trun c.ib c.ibStart = some c.ibEnd) (g Y h P : Term) (rs : List Term) :
    Hd c.ib (on (c.T g Y (inst (fun _ => h) c.ictx) P) rs)
      (on (c.T g Y h P) (c.ipush.map (inst (env4 g Y h P)) ++ rs)) := by
  have hh := (lift (env4 g Y h P) hb).apps rs
  have e1 : inst (env4 g Y h P) c.ibStart = c.T g Y (inst (fun _ => h) c.ictx) P := by
    simp only [ibStart, T, inst_subst, env_sub4 _ _ _ _ _ (env4_hi g Y h P), inst_fill, inst_x]
    rfl
  have e2 : inst (env4 g Y h P) c.ibEnd = on (c.T g Y h P) (c.ipush.map (inst (env4 g Y h P))) := by
    simp only [ibEnd, inst_ton]; rfl
  rw [e1, e2] at hh
  rw [on_append]; exact hh

/-- What `j` inner blocks push (the last block's entries first). -/
def ilo (g Y h P : Term) : Nat → List Term
  | 0 => []
  | j + 1 => ilo g Y h P j ++ c.ipush.map (inst (env4 g Y (itr c.ictx h j) P))

/-- **Inner loop**, the open-template loop law: `j` inner blocks take the inner counter `ictx^j[h]` down to `h`
in `ib * j` steps, for every outer `g`, `Y` and every `P`. -/
theorem iloop (hb : trun c.ib c.ibStart = some c.ibEnd) (g Y h P : Term) :
    ∀ (j : Nat) (rs : List Term),
    Hd (c.ib * j) (on (c.T g Y (itr c.ictx h j) P) rs) (on (c.T g Y h P) (c.ilo g Y h P j ++ rs))
  | 0, rs => by rw [Nat.mul_zero, ilo, List.nil_append]; exact Hd.refl _
  | j + 1, rs => by
    have h1 := c.iblock hb g Y (itr c.ictx h j) P rs
    have h2 := iloop hb g Y h P j (c.ipush.map (inst (env4 g Y (itr c.ictx h j) P)) ++ rs)
    rw [show c.ib * (j + 1) = c.ib + c.ib * j by rw [Nat.mul_succ, Nat.add_comm], ilo, List.append_assoc]
    exact h1.trans h2

/-- What one outer block pushes. -/
def oPush (g Y : Term) (p : Nat) : List Term :=
  c.ilo g Y c.ibase (c.Xi (p + 1)) p ++ c.ifpush.map (inst (env4 g Y .S (c.Xi p)))

/-- **Outer block = one inner round** (inner frame, then `p` inner blocks): `ifr + ib * p` steps, the inner
counter grown by one, generic in the outer counter `g` and in `Y`.  The length depends on the parameter `p`. -/
theorem oblock (hb : trun c.ib c.ibStart = some c.ibEnd) (hf : trun c.ifr c.ifStart = some c.ifEnd)
    (g Y : Term) (p : Nat) (rs : List Term) :
    Hd (c.ifr + c.ib * p) (on (c.T (inst (fun _ => g) c.octx) Y c.ibase (c.Xi p)) rs)
      (on (c.T g Y c.ibase (c.Xi (p + 1))) (c.oPush g Y p ++ rs)) := by
  have hh := (lift (env4 g Y .S (c.Xi p)) hf).apps rs
  have e1 : inst (env4 g Y .S (c.Xi p)) c.ifStart = c.T (inst (fun _ => g) c.octx) Y c.ibase (c.Xi p) := by
    simp only [ifStart, T, inst_subst, env_sub4 _ _ _ _ _ (env4_hi g Y .S (c.Xi p)), inst_fill, inst_cl, inst_x]
    rfl
  have e2 : inst (env4 g Y .S (c.Xi p)) c.ifEnd =
      on (c.T g Y (c.Xi p) (c.Xi (p + 1))) (c.ifpush.map (inst (env4 g Y .S (c.Xi p)))) := by
    simp only [ifEnd, inst_ton, T, inst_subst, env_sub4 _ _ _ _ _ (env4_hi g Y .S (c.Xi p)), inst_fill, inst_x]
    rfl
  rw [e1, e2] at hh
  have hh2 : Hd c.ifr (on (c.T (inst (fun _ => g) c.octx) Y c.ibase (c.Xi p)) rs)
      (on (c.T g Y (c.Xi p) (c.Xi (p + 1))) (c.ifpush.map (inst (env4 g Y .S (c.Xi p))) ++ rs)) := by
    rw [on_append]; exact hh
  have h2 := c.iloop hb g Y c.ibase (c.Xi (p + 1)) p (c.ifpush.map (inst (env4 g Y .S (c.Xi p))) ++ rs)
  have h3 := hh2.trans h2
  rw [oPush, List.append_assoc]
  exact h3

/-- The data after the outer frame of round `m` from inner counter `p`, then `m` outer blocks. -/
def roundOut (m p : Nat) (rs : List Term) : List Term :=
  pumpOut (fun j q l => c.oPush (c.Xo j) (c.Xo (m + 1)) q ++ l) 1 m p
    (c.ofpush.map (inst (env4 (c.Xo m) .S .S (c.Xi p))) ++ rs)

/-- The head steps of the round from `m`, `p`: the outer frame, then `m` outer blocks. -/
def roundLen (m p : Nat) : Nat := c.ofr + pumpLen c.ifr c.ib 1 m p

/-- **Round law**: from `R m p rs`, `roundLen m p` head steps reach `R (m + 1) (p + m) …`; the old rest is not read. -/
theorem round (hb : trun c.ib c.ibStart = some c.ibEnd) (hf : trun c.ifr c.ifStart = some c.ifEnd)
    (ho : trun c.ofr c.ofStart = some c.ofEnd) (m p : Nat) (rs : List Term) :
    Hd (c.roundLen m p) (c.R m p rs) (c.R (m + 1) (p + m) (c.roundOut m p rs)) := by
  have hh := (lift (env4 (c.Xo m) .S .S (c.Xi p)) ho).apps rs
  have e1 : inst (env4 (c.Xo m) .S .S (c.Xi p)) c.ofStart = c.T c.obase (c.Xo m) c.ibase (c.Xi p) := by
    simp only [ofStart, T, inst_subst, env_sub4 _ _ _ _ _ (env4_hi (c.Xo m) .S .S (c.Xi p)), inst_cl, inst_x]
    rfl
  have e2 : inst (env4 (c.Xo m) .S .S (c.Xi p)) c.ofEnd =
      on (c.T (c.Xo m) (c.Xo (m + 1)) c.ibase (c.Xi p)) (c.ofpush.map (inst (env4 (c.Xo m) .S .S (c.Xi p)))) := by
    simp only [ofEnd, inst_ton, T, inst_subst, env_sub4 _ _ _ _ _ (env4_hi (c.Xo m) .S .S (c.Xi p)), inst_fill,
      inst_cl, inst_x]
    rfl
  rw [e1, e2] at hh
  have hh2 : Hd c.ofr (c.R m p rs) (on (c.T (c.Xo m) (c.Xo (m + 1)) c.ibase (c.Xi p))
      (c.ofpush.map (inst (env4 (c.Xo m) .S .S (c.Xi p))) ++ rs)) := by
    rw [on_append]; exact hh
  have hp := pump_iter (fun j q l => on (c.T (c.Xo j) (c.Xo (m + 1)) c.ibase (c.Xi q)) l) c.ifr c.ib 1
    (fun j q l => c.oPush (c.Xo j) (c.Xo (m + 1)) q ++ l)
    (fun j q l => c.oblock hb hf (c.Xo j) (c.Xo (m + 1)) q l) m p
    (c.ofpush.map (inst (env4 (c.Xo m) .S .S (c.Xi p))) ++ rs)
  rw [Nat.mul_one] at hp
  exact hh2.trans hp

/-- The outer counter at round `r`. -/
def mAt (r : Nat) : Nat := c.m0 + r

/-- The inner counter at round `r`: it grows by the outer counter each round. -/
def pAt : Nat → Nat
  | 0 => c.p0
  | r + 1 => pAt r + c.mAt r

def rs0 (t : Term) : List Term := ((runH c.trLen t).bind (peel (c.R c.m0 c.p0 []))).getD []

def rsAt (t : Term) : Nat → List Term
  | 0 => c.rs0 t
  | r + 1 => c.roundOut (c.mAt r) (c.pAt r) (rsAt t r)

def steps : Nat → Nat
  | 0 => c.trLen
  | r + 1 => steps r + c.roundLen (c.mAt r) (c.pAt r)

theorem transient {t : Term} (h : ((runH c.trLen t).bind (peel (c.R c.m0 c.p0 []))).isSome = true) :
    Hd c.trLen t (c.R c.m0 c.p0 (c.rs0 t)) := by
  cases hr : runH c.trLen t with
  | none => simp [hr] at h
  | some u =>
    cases hp : peel (c.R c.m0 c.p0 []) u with
    | none => simp [hr, hp] at h
    | some l =>
      have e : c.R c.m0 c.p0 (c.rs0 t) = u := by
        have := peel_sound _ hp
        simp only [rs0, hr, hp, Option.bind_some, Option.getD_some]
        rw [← this]; simp only [R, on, List.foldl_nil]
      rw [e]; exact Hd.of_runH hr

end NCert

open NCert

/-- **Soundness**: a checked nested certificate gives the whole run, round by round. -/
theorem run {c : NCert} {t : Term} (h : check c t = true) :
    ∀ r, Hd (c.steps r) t (c.R (c.mAt r) (c.pAt r) (c.rsAt t r)) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hb, hf⟩, ho⟩, _⟩, ht⟩ := h
  intro r
  induction r with
  | zero => exact c.transient ht
  | succ r ih =>
    have h2 := c.round hb hf ho (c.mAt r) (c.pAt r) (c.rsAt t r)
    exact ih.trans h2

theorem steps_ge {c : NCert} (h0 : 0 < c.ofr) : ∀ r, r ≤ c.steps r
  | 0 => Nat.zero_le _
  | r + 1 => by
    have := steps_ge h0 r
    simp only [NCert.steps, NCert.roundLen]; omega

/-- **Soundness, divergence.** -/
theorem endless {c : NCert} {t : Term} (h : check c t = true) : Race.Endless t := by
  intro j
  have hr := (run h (j + 1)).iter
  have h0 : 0 < c.ofr := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2
  exact hr.2 j (by have := steps_ge h0 (j + 1); omega)

/-! ## Growth: cubic round length -/

namespace NCert
variable (c : NCert)

/-- **Step count of a round**, exact: the outer frame, `m` inner frames, `m * p + tri m` inner blocks. -/
theorem roundLen_closed (m p : Nat) :
    c.roundLen m p = c.ofr + (m * c.ifr + c.ib * (m * p) + c.ib * 1 * tri m) := by
  rw [roundLen, pumpLen_closed]

/-- The inner counter, closed form (doubled). -/
theorem pAt_closed : ∀ r, 2 * c.pAt r + r = 2 * c.p0 + 2 * r * c.m0 + r * r
  | 0 => by simp only [pAt, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
  | r + 1 => by
    have ih := pAt_closed r
    simp only [pAt, mAt]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm, Nat.mul_left_comm] at ih ⊢
    omega

/-- **Round length is at least cubic in the round number** (for `ib ≥ 1`): compare `MultiCert`, where one cycle's
length is affine in the parameter. -/
theorem roundLen_cubic (r : Nat) :
    c.ib * (r * (r * r)) ≤ 2 * c.roundLen (c.mAt r) (c.pAt r) + c.ib * (r * r) := by
  have h1 := pumpLen_ge c.ifr c.ib 1 (c.mAt r) (c.pAt r)
  have h2 : r * (c.ib * c.pAt r) ≤ c.mAt r * (c.ib * c.pAt r) :=
    Nat.mul_le_mul_right _ (Nat.le_add_left r c.m0)
  have h3 : r * r ≤ 2 * c.pAt r + r := by
    have := c.pAt_closed r; omega
  have h4 : c.ib * r * (r * r) ≤ c.ib * r * (2 * c.pAt r + r) := Nat.mul_le_mul_left _ h3
  have e1 : c.ib * r * (2 * c.pAt r + r) = 2 * (r * (c.ib * c.pAt r)) + c.ib * (r * r) := by
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have e2 : c.ib * r * (r * r) = c.ib * (r * (r * r)) := Nat.mul_assoc _ _ _
  simp only [roundLen]
  omega

/-! ## Clock transfer -/

/-- **Clock transfer, realised by nesting**: in round `r` the inner counter grows by exactly the number of outer
blocks run in that round (`mAt r`), one per outer block. -/
theorem pAt_succ (r : Nat) : c.pAt (r + 1) = c.pAt r + c.mAt r := rfl

/-- Total outer blocks run before round `r`. -/
def blocks : Nat → Nat
  | 0 => 0
  | r + 1 => blocks r + c.mAt r

/-- The inner counter is the outer block count: `pAt r = p0 + blocks r`. -/
theorem pAt_eq_blocks : ∀ r, c.pAt r = c.p0 + c.blocks r
  | 0 => rfl
  | r + 1 => by rw [pAt, blocks, pAt_eq_blocks r, Nat.add_assoc]

end NCert

/-- **No transfer in `MultiCert`**: each phase moves the parameter by a constant, whatever the parameter. -/
theorem mcert_const_increment {c : MultiCert.MCert} (h : ∀ i, c.phaseOk i = true) (i n : Nat) :
    c.nxt i n = n + c.nxt i 0 :=
  c.cnt_add h 1 i n

/-- Hence a cycle moves it by the constant `drift`, and `k` cycles by `k * drift` (`OrbitAlg.cnt_cycles`). -/
theorem mcert_no_transfer {c : MultiCert.MCert} (h : ∀ i, c.phaseOk i = true) (k n : Nat) :
    c.cnt 0 (k * c.len) n = n + k * c.drift :=
  OrbitAlg.cnt_cycles c h k n

end OrbitNest
