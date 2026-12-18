import Ski.Ledger
import Ski.FifthArg
import Ski.KControl
open Term

/-!
# ReadBranchReturn: the interface of a read-branch-return unit (no pure-`S` implementation)

The missing primitive of a pure-`S` machine of a few hundred atoms, stated as an interface that a part must meet,
with the obstruction laws it must evade.  Target model (the Poet's (6)): a CYCLIC TAG SYSTEM, appendants
`α 0, …, α (p-1)`; a step reads the first letter `a` of the word, appends `α i` if `a = 1`, drops `a`, and
moves the pointer `i ↦ i + 1 mod p` (`ctStep`, `ctRun`).  The tape is the datum; the program is a family indexed
by the pointer.

(A1) `Spec step` (one structure for every head step: `kstep` for `S K I`, `tstep` for pure `S`).  A state is
`u t J…` (program, tape, tail).  Fields: `p, hp, α` (the system); `Rep` / `enc` / `rep_enc` / `rep_inj` (tapes:
a relation, nonempty and functional in the word); `Prog` / `prog` / `prog_ok` (programs, likewise); `step_clause`
(`∃ n u' t' jk, ∀ J`: n steps from `u t J…` reach `u' t' jk… J…` with `u'` a program for `i + 1 mod p` and `t'` a
tape for `w ++ (α i if a = 1)`); `halt_clause` (empty tape: the exit port `x 0` reaches the head).  NEVER READ
means: the step count, the result and the junk `jk` are fixed before the tail `J` is chosen, so the run is the
same for every tail; the junk is pushed in front of the tail.  For `S K I` the junk can be empty; a pure-`S` unit
cannot delete (`GainDup`, `Ledger`), so `jk` is where the consumed cell and the unchosen branch must go.
WHY RELATIONS (a design choice that lazy steps need, not forced).  Head reduction never reduces inside an argument, so a lazy step leaves the tape and the program a step leaves behind
unreduced, not as a canonical code, and `Rep`, `Prog` are behavioural.  A spec with the canonical
`enc (w ++ α i)` in the conclusion would require the step to finish the append inside an argument, which a head
step does not do by itself; a program could normalise the new tape while it is at the head and then hand it over, so relations are not forced (a remark, not a theorem).

(A2) `simulate_run`: every `n`-step cyclic tag run is simulated; the junk accumulates (last step's junk first).
`simulate_halt`: a run that empties the word reaches the exit port.  `ctRun_lt`.

(A3) THE CONTROL INSTANCE `ctl : Spec kstep` (`S`, `K`, `I`, `krun`), `p = 2`, `α 0 = 1`, `α 1 = 0 1`, for EVERY
word (no length bound).  Tapes: Scott selectors, `t N C0 C1 ↠ N` or `C_a t'` (`KRep`, behavioural: for ALL `N C0
C1`); `enc_rep`, `krep_inj` (probe with three variables, determinism).  Append: lazy, by self-application
(`A0 a t s`, `app_rep`, induction on the word).  Programs: `Gc i g t ↠ t (x0) (g π g) (λw. g π g (A0 A0 w α_i))`
with the table `G s ↠ s Gc0 Gc1` passed along (`Tab`, `KProg`, `tab_G`).  Every run is a kernel computation on
placeholders (`nil_run` … `gq_run`) moved to the real terms by `krun_subst`.  `ctl_demo_sim`: five steps from
`1 0` simulated.  So the interface is satisfiable and not vacuous.  Cost: the read traverses one lazy-append
layer per pending appendant (roughly 79 + 24 head steps per layer, plus the steps of `a0z` and the `K` tail; 22 for letter 1), so step time grows with the word's history.

(A4) THE LAW TABLE (which laws the control breaks; those are the ones a pure-`S` unit must evade by its shape):
| law | status under `krun` | on the control instance |
| S40 `NoDec.no_dec` | FAILS (`KControl.dec_run_K`) | hypotheses not met literally (tape is not a race letter `e`, program not closed pure `S`); the read is a decrement by selection: `cons0_run`, `cons1_run` bring `C_a` to the head with the tail as first argument and DELETE the other two continuations (`K`) — by inspection |
| `OrbitCouple.frozen_arg1` | SURVIVES (`KControl.frozen_arg1_K`) | obeyed (it must be); a resource, not an obstacle: arguments behind a variable head are frozen |
| one-way flow (`Dilemma`, `trkA_forward`) | `S`-only statement | broken by inspection: in `gc_run` the tape, the fourth item of `S X Y g t`, reaches the head in 9 steps because `K` steps delete what stands before it |
| `FifthArg.last_kept` | `S`-only statement | hypotheses (`FifthArg.Start`, all six fields) met (`ctl_fifth_start`); the conclusion fails under `krun`, so the S-only law does not survive `K` (`ctl_fifth_shape` (the start is `f su a m`, `f`, `su` not chains), `ctl_fifth_used` (the last argument, the tape, is the head after 9 steps).  The read is the use of the last argument |
| twin pair (`UnitLaw.twin_pair`) | FAILS (`Ledger.twin_pair_fails_I`) | refuted by the instance's own run, which shows only that it takes a non-S step (any non-S step to a twin-free term refutes the law): `ctl_twin_free`, `ctl_breaks_twin` |
| certificate twin law (`OrbitLaw.twin`, `Conserve.driver_twin`) | — | hypotheses do not apply: the instance is no checked `KCert` |
| single-loop quadratic bound (`ClassTwoK`, `OrbitJordan`) | — | hypotheses do not apply (no certificate); the step time is not an affine orbit (above) |
So a pure-`S` unit must: read its LAST argument (FifthArg), bring a tape item forward without deletion (one-way
flow), select without discarding (S40, twin pair: every `S` step leaves `c, b c`), and keep the unchosen branch
as junk in front of the tail (`jk`).

(B) FALSIFIER (a), the arrival census from the EXISTING `notes/checks/p3/gapb/enum.out` (scope: closed pure-`S`
driver contexts `D` with one hole `x0`, ≤ 9 leaves with the hole, 17577 contexts, `r ∈ {3, 4}` fresh items
`y1 … yr`, fuel 40, `S`-only item run).  The 4666 runs that stop at a fresh item (`STALL`, head `y_i`) are COUNTED
but NOT LISTED: the file records neither `i` nor whether later items were untouched.  Not re-run (not
authorized).  What the file does show: the counts for `r = 3` and `r = 4` agree on every outcome (arrive 10832,
stall 4666, stuck 0, fuel 23, head-hole 2056), consistent with the last fresh item never being needed (count
equality, not per-row evidence).  OUTSIDE that scope, by hand (one term, no search): `datum_drives` — the closed
`S (S S) (S S)` on `x1 x2 x3` brings the SECOND item to the head after 5 `S` steps with the third untouched.  So
the Poet's "datum drives" branch exists in pure `S` at five leaves; whether it occurs with a driver hole in GapB's
scope is undecided by the existing data.

(C) FALSIFIER (b), the quine pair `U U (a::w)` vs `U U (b::w)`: no new statement.  `UnitLaw.twin_pair` is a
per-step format law, blind to the data, so it holds on both runs and cannot separate them; the certificate twin
law and the quadratic bound speak of ONE checked certificate, so a quine pair inherits them exactly when each
branch is certified as its own loop — they constrain each branch as a loop and say nothing against the branch.

NOT CLAIMED.  No pure-`S` unit; that `Spec` forces a per-step read-branch-return shape (it forces only a per-step emptiness test, by `halt_clause`); nothing about `Spec tstep` beyond the definition (no instance, no impossibility);
the law statuses "by inspection" are not theorems; the control instance is one cyclic tag system (`p = 2`), and
its time bound is not stated.
-/

namespace ReadBranchReturn
open StallLaw (Tm ton thd targs)
open OrbitImage.KControl (kstep krun krun_ton kstep_app krun_succ_inv krun_zero)
open OrbitImage.VarLaw (occ)
open RoundCert (subst)

/-! ## (A1) The target: a cyclic tag system, and the interface of a unit that simulates it -/

/-- `n` steps of a partial step function on open terms (`iter kstep = krun`, `iter_kstep`). -/
def iter (step : Tm → Option Tm) : Nat → Tm → Option Tm
  | 0, t => some t
  | n + 1, t => (step t).bind (iter step n)

theorem iter_add (step : Tm → Option Tm) : ∀ (m n : Nat) (t : Tm),
    iter step (m + n) t = (iter step m t).bind (iter step n)
  | 0, n, t => by rw [Nat.zero_add]; rfl
  | m + 1, n, t => by
    rw [Nat.add_right_comm m 1 n]
    show (step t).bind (iter step (m + n)) = ((step t).bind (iter step m)).bind (iter step n)
    cases step t with
    | none => rfl
    | some u => exact iter_add step m n u

/-- One step of the cyclic tag system with `p` appendants `α 0, …, α (p - 1)`: read the first letter `a` of
the word, append `α i` if `a = 1` (`true`), drop `a`, advance the pointer `i ↦ i + 1 mod p`.  The empty word
halts (`none`). -/
def ctStep (p : Nat) (α : Nat → List Bool) : Nat × List Bool → Option (Nat × List Bool)
  | (_, []) => none
  | (i, a :: w) => some ((i + 1) % p, w ++ if a then α i else [])

/-- `n` steps of the cyclic tag system. -/
def ctRun (p : Nat) (α : Nat → List Bool) : Nat → Nat × List Bool → Option (Nat × List Bool)
  | 0, s => some s
  | n + 1, s => (ctStep p α s).bind (ctRun p α n)

/-- THE INTERFACE of a read-branch-return unit simulating a cyclic tag system, for a head step `step`
(`krun`'s `kstep` for `S`, `K`, `I`; `StallLaw.tstep` for pure `S`).  A machine state is `u t J…`: a program
term `u`, a tape term `t`, and a tail `J` of trailing arguments.
* `p`, `hp`, `α`: the cyclic tag system (`p ≥ 1` appendants `α i`, letters `Bool`, `true` = 1).
* `Rep w t`: the tape term `t` represents the word `w`.  A RELATION, not a function: head reduction never
  reduces inside arguments, so the tape a step leaves behind is an unreduced term, not a canonical code.
* `enc`, `rep_enc`: every word has a representative (so `Rep` is not empty).
* `rep_inj`: a term represents at most one word (so `Rep` is not everything).
* `Prog i u`: the term `u` is a program with pointer `i` (also a relation, for the same reason);
  `prog`, `prog_ok`: a canonical program for every pointer.
* `step_clause`: from program `i` on a tape for `a :: w`, after `n` steps the state is program `i + 1 mod p` on
  a tape for `w ++ (α i if a = 1)`, followed by `jk ++ J`.  The step count `n`, the new program `u'`, the new tape
  `t'` and the junk `jk` are chosen BEFORE `J` (`∃ … ∀ J`): the tail is never read, the run is the same for
  every tail, and the junk `jk` is pushed in front of it.  For a pure-`S` unit, which cannot delete, `jk` is
  where the consumed letter and the unchosen branch go; with `K` it can be `[]`.
* `halt_clause` (remark, not a theorem: without it a program that never reads could meet `step_clause` by deferring the work into `Rep`; with it, the program must at least test for emptiness each step — the spec does NOT force a per-step read-branch-return shape): on the empty tape every program reaches the exit port, the variable `x 0`, at the head
  (stuck for any step function that does not fire on a variable head), with the tail behind it. -/
structure Spec (step : Tm → Option Tm) where
  p : Nat
  hp : 0 < p
  α : Nat → List Bool
  Rep : List Bool → Tm → Prop
  enc : List Bool → Tm
  rep_enc : ∀ w, Rep w (enc w)
  rep_inj : ∀ {w w' : List Bool} {t : Tm}, Rep w t → Rep w' t → w = w'
  Prog : Nat → Tm → Prop
  prog : Nat → Tm
  prog_ok : ∀ i, i < p → Prog i (prog i)
  step_clause : ∀ {i : Nat} {a : Bool} {w : List Bool} {u t : Tm}, i < p → Prog i u → Rep (a :: w) t →
    ∃ n u' t' jk, Prog ((i + 1) % p) u' ∧ Rep (w ++ if a then α i else []) t' ∧
      ∀ J, iter step n (ton u (t :: J)) = some (ton u' (t' :: (jk ++ J)))
  halt_clause : ∀ {i : Nat} {u t : Tm}, i < p → Prog i u → Rep [] t →
    ∃ n jk, ∀ J, iter step n (ton u (t :: J)) = some (ton (.x 0) (jk ++ J))

/-! ## (A2) Simulation: iterate the step clause; the junk accumulates -/

theorem ctRun_lt {p : Nat} (hp : 0 < p) (α : Nat → List Bool) :
    ∀ (n : Nat) {i i' : Nat} {w w' : List Bool}, ctRun p α n (i, w) = some (i', w') → i < p → i' < p
  | 0, _, _, _, _, h, hi => by cases h; exact hi
  | n + 1, i, i', w, w', h, _ => by
    cases w with
    | nil => cases h
    | cons a w => exact ctRun_lt hp α n (h : ctRun p α n _ = _) (Nat.mod_lt _ hp)

/-- **Simulation.**  An `n`-step run of the cyclic tag system from `(i, w)` is simulated: from any program `i` on
any tape for `w`, the head run reaches a program for the final pointer on a tape for the final word, with the
junk of all the steps (the last step's first) in front of the untouched tail. -/
theorem simulate_run {step : Tm → Option Tm} (M : Spec step) :
    ∀ (n : Nat) {i i' : Nat} {w w' : List Bool} {u t : Tm}, ctRun M.p M.α n (i, w) = some (i', w') →
      i < M.p → M.Prog i u → M.Rep w t →
      ∃ m u' t' jk, M.Prog i' u' ∧ M.Rep w' t' ∧ ∀ J, iter step m (ton u (t :: J)) = some (ton u' (t' :: (jk ++ J)))
  | 0, i, i', w, w', u, t, h, _, hP, hR => by
    cases h; exact ⟨0, u, t, [], hP, hR, fun _ => rfl⟩
  | n + 1, i, i', w, w', u, t, h, hi, hP, hR => by
    cases w with
    | nil => cases h
    | cons a w =>
      have h' : ctRun M.p M.α n ((i + 1) % M.p, w ++ if a then M.α i else []) = some (i', w') := h
      obtain ⟨n1, u1, t1, jk1, hP1, hR1, hr1⟩ := M.step_clause hi hP hR
      obtain ⟨m2, u2, t2, jk2, hP2, hR2, hr2⟩ := simulate_run M n h' (Nat.mod_lt _ M.hp) hP1 hR1
      refine ⟨n1 + m2, u2, t2, jk2 ++ jk1, hP2, hR2, fun J => ?_⟩
      rw [iter_add, hr1 J]
      show iter step m2 (ton u1 (t1 :: (jk1 ++ J))) = _
      rw [hr2 (jk1 ++ J), List.append_assoc]

/-- A cyclic tag run that empties the word is simulated by a head run that reaches the exit port. -/
theorem simulate_halt {step : Tm → Option Tm} (M : Spec step) (n : Nat) {i i' : Nat} {w : List Bool} {u t : Tm}
    (h : ctRun M.p M.α n (i, w) = some (i', [])) (hi : i < M.p) (hP : M.Prog i u) (hR : M.Rep w t) :
    ∃ m jk, ∀ J, iter step m (ton u (t :: J)) = some (ton (.x 0) (jk ++ J)) := by
  obtain ⟨m1, u1, t1, jk1, hP1, hR1, hr1⟩ := simulate_run M n h hi hP hR
  obtain ⟨m2, jk2, hr2⟩ := M.halt_clause (ctRun_lt M.hp M.α n h hi) hP1 hR1
  refine ⟨m1 + m2, jk2 ++ jk1, fun J => ?_⟩
  rw [iter_add, hr1 J]
  show iter step m2 (ton u1 (t1 :: (jk1 ++ J))) = _
  rw [hr2 (jk1 ++ J), List.append_assoc]

/-! ## Tools: `krun` as `iter`, composition, substitution of placeholders -/

theorem iter_kstep : ∀ (n : Nat) (t : Tm), iter kstep n t = krun n t
  | 0, _ => rfl
  | n + 1, t => by
    show (kstep t).bind (iter kstep n) = (kstep t).bind (krun n)
    cases kstep t with
    | none => rfl
    | some u => exact iter_kstep n u

theorem krun_add (m n : Nat) (t : Tm) : krun (m + n) t = (krun m t).bind (krun n) := by
  rw [← iter_kstep, iter_add, iter_kstep]
  cases krun m t with
  | none => rfl
  | some u => exact iter_kstep n u

theorem krun_trans {m n : Nat} {t u v : Tm} (h1 : krun m t = some u) (h2 : krun n u = some v) :
    krun (m + n) t = some v := by
  rw [krun_add, h1]; exact h2

theorem subst_ton (σ : Nat → Tm) (t : Tm) : ∀ l : List Tm, subst σ (ton t l) = ton (subst σ t) (l.map (subst σ))
  | [] => rfl
  | a :: l => subst_ton σ (.app t a) l

theorem subst_congr {σ τ : Nat → Tm} : ∀ {t : Tm}, (∀ i, occ i t = true → σ i = τ i) → subst σ t = subst τ t
  | .S, _ | .K, _ | .I, _ => rfl
  | .x j, h => h j (by simp [occ])
  | .app f a, h => by
    show Tm.app (subst σ f) (subst σ a) = Tm.app (subst τ f) (subst τ a)
    rw [subst_congr (t := f) (fun i hi => h i (by simp [occ, hi])),
      subst_congr (t := a) (fun i hi => h i (by simp [occ, hi]))]

theorem subst_var : ∀ t : Tm, subst Tm.x t = t
  | .S | .K | .I | .x _ => rfl
  | .app f a => by show Tm.app (subst Tm.x f) (subst Tm.x a) = _; rw [subst_var f, subst_var a]

/-- A term whose variables are all fixed by `σ` is fixed by `subst σ`. -/
theorem subst_fix {σ : Nat → Tm} {t : Tm} (h : ∀ i, occ i t = true → σ i = .x i) : subst σ t = t :=
  (subst_congr h).trans (subst_var t)

/-- A head step commutes with substitution (the head is never a variable). -/
theorem kstep_subst (σ : Nat → Tm) : ∀ {t u : Tm}, kstep t = some u → kstep (subst σ t) = some (subst σ u)
  | .app f a, u, h => by
    rcases OrbitImage.KControl.kstep_cases h with ⟨f', hf, e⟩ | ⟨y, z, e, e'⟩ | ⟨y, e, e'⟩ | ⟨e, e'⟩
    · subst e
      show kstep (.app (subst σ f) (subst σ a)) = some (.app (subst σ f') (subst σ a))
      rw [kstep_app, kstep_subst σ hf]
    · subst e; subst e'; rfl
    · subst e; subst e'; rfl
    · subst e; subst e'; rfl
  | .S, _, h | .K, _, h | .I, _, h | .x _, _, h => by cases h

theorem krun_subst (σ : Nat → Tm) : ∀ {n : Nat} {t u : Tm}, krun n t = some u → krun n (subst σ t) = some (subst σ u)
  | 0, _, _, h => by rw [← krun_zero h]; rfl
  | n + 1, t, u, h => by
    obtain ⟨t₁, h1, h2⟩ := krun_succ_inv h
    show (kstep (subst σ t)).bind (krun n) = _
    rw [kstep_subst σ h1]; exact krun_subst σ h2

/-- An environment: variable `i` goes to the `i`-th entry of the list, or stays. -/
def env (l : List Tm) (i : Nat) : Tm := l.getD i (.x i)

/-- A variable, alone or with one argument, is stuck. -/
theorem krun_var {j k : Nat} {v : Tm} (h : krun k (.x j) = some v) : v = .x j := by
  cases k with
  | zero => exact (krun_zero h).symm
  | succ k => cases h

theorem krun_var1 {j k : Nat} {a v : Tm} (h : krun k (.app (.x j) a) = some v) : v = .app (.x j) a := by
  cases k with
  | zero => exact (krun_zero h).symm
  | succ k => cases h

/-- Determinism: of two runs from the same term, the longer continues the shorter. -/
theorem krun_det {m n : Nat} {t u v : Tm} (hu : krun m t = some u) (hv : krun n t = some v) (hmn : m ≤ n) :
    krun (n - m) u = some v := by
  rw [← Nat.add_sub_cancel' hmn, krun_add, hu] at hv
  exact hv

/-- All variables of `t` satisfy `P` (decidable). -/
def allv (P : Nat → Bool) : Tm → Bool
  | .x i => P i
  | .app f a => allv P f && allv P a
  | _ => true

theorem allv_occ {P : Nat → Bool} : ∀ {t : Tm} {i : Nat}, allv P t = true → occ i t = true → P i = true
  | .x j, i, h, ho => by
    have : j = i := by simpa [occ] using ho
    subst this; exact h
  | .app f a, i, h, ho => by
    simp only [allv, Bool.and_eq_true] at h
    rcases OrbitImage.VarLaw.occ_app.1 ho with ho | ho
    · exact allv_occ h.1 ho
    · exact allv_occ h.2 ho
  | .S, _, _, ho | .K, _, _, ho | .I, _, _, ho => by cases ho

/-- A closed term (`allv (fun _ => false)`), or one whose only variable is the exit port `x 0`, is fixed by an
environment that keeps `x 0`. -/
theorem subst_fix0 {l : List Tm} {t : Tm} (h0 : env l 0 = .x 0) (ht : allv (· == 0) t = true) :
    subst (env l) t = t :=
  subst_fix fun i hi => by
    have := allv_occ ht hi
    simp only [beq_iff_eq] at this
    subst this; exact h0

/-- Environments that agree on the variables of `t` substitute alike. -/
theorem subst_env_lt {l r : List Tm} {k : Nat} {t : Tm} (hk : k ≤ l.length) (ht : allv (· < k) t = true) :
    subst (env (l ++ r)) t = subst (env l) t :=
  subst_congr fun i hi => by
    have hi' : i < l.length := Nat.lt_of_lt_of_le (by simpa using allv_occ ht hi) hk
    simp only [env, List.getD_eq_getElem?_getD, List.getElem?_append_left hi']

/-! ## (A3) The control instance with `S`, `K`, `I` (`krun`): Scott tapes, lazy append, a program table -/

/-- Bracket abstraction of `x k` (with the `K` and η rules). -/
def ab (k : Nat) : Tm → Tm
  | .x i => if i = k then .I else .app .K (.x i)
  | .app f a =>
    if occ k (.app f a) = false then .app .K (.app f a)
    else if a = .x k ∧ occ k f = false then f
    else .app (.app .S (ab k f)) (ab k a)
  | t => .app .K t

def lam (ks : List Nat) (b : Tm) : Tm := ks.foldr ab b
def v (i : Nat) : Tm := .x i

/-- The tape protocol: a tape applied to `N C0 C1` selects `N` (empty) or `C_a` applied to the rest.
Placeholders: `x 1 = N`, `x 2 = C0`, `x 3 = C1`. -/
def Nil : Tm := lam [1, 2, 3] (v 1)
def Cons (a : Bool) : Tm := lam [4, 1, 2, 3] (.app (if a then v 3 else v 2) (v 4))
/-- Canonical Scott tapes. -/
def enc : List Bool → Tm
  | [] => Nil
  | a :: w => .app (Cons a) (enc w)

/-- Lazy append by self-application: `A0 a t s` behaves as the tape `t` followed by `s`, where `a` is a copy
of `A0` (placeholders `a = x 6`, `t = x 8`, `s = x 5`, `w = x 9`). -/
def A0 : Tm := lam [6, 8, 5, 1, 2, 3] (ton (v 8) [ton (v 5) [v 1, v 2, v 3],
  lam [9] (.app (v 2) (ton (v 6) [v 6, v 9, v 5])), lam [9] (.app (v 3) (ton (v 6) [v 6, v 9, v 5]))])

/-- Selectors of the program table (`p = 2`). -/
def pi (j : Nat) : Tm := if j = 0 then .K else .app .K .I

/-- The appendants: `α 0 = 1`, `α 1 = 0 1`. -/
def α (i : Nat) : List Bool := if i = 0 then [true] else [false, true]

/-- Program `i` with table `g` on tape `t`: `t (x0) (g π g) (λw. g π g (A0 A0 w (enc (α i))))`, with
`π = pi (i + 1 mod 2)`: empty → exit `x 0`; letter 0 → next program, rest of the tape; letter 1 → next
program, rest of the tape lazily followed by `α i`.  Placeholders `g = x 7`, `t = x 8`, `w = x 9`. -/
def Gc (i : Nat) : Tm := lam [7, 8] (ton (v 8) [v 0, ton (v 7) [pi ((i + 1) % 2), v 7],
  lam [9] (ton (v 7) [pi ((i + 1) % 2), v 7, ton A0 [A0, v 9, enc (α i)]])])

/-- The program table: `G s = s Gc0 Gc1`. -/
def G : Tm := lam [5] (ton (v 5) [Gc 0, Gc 1])

/-- The end of a run, and its `j`-th argument (used to name the computed residues below). -/
def endOf (n : Nat) (t : Tm) : Tm := (krun n t).getD .S
def argOf (n : Nat) (t : Tm) (j : Nat) : Tm := (targs (endOf n t)).getD j .S

def a0c (b : Bool) : Tm := argOf 79 (ton A0 [v 6, v 8, v 5, v 1, v 2, v 3]) (if b then 2 else 1)
def a0N (b : Bool) : Nat := if b then 22 else 24
def a0z (b : Bool) : Tm := argOf (a0N b) (.app (a0c b) (v 9)) 0
def gcc (i : Nat) (b : Bool) : Tm := argOf 9 (ton (Gc i) [v 7, v 8]) (if b then 2 else 1)
def gct (i : Nat) : Tm := argOf 13 (.app (gcc i true) (v 9)) 2
def a0cp (i : Nat) : Tm := argOf 2 (gct i) 2
def gq (j : Nat) : Tm := argOf 3 (.app G (v 5)) j

attribute [irreducible] Nil Cons A0 Gc G a0c a0z gcc gct a0cp gq

/-! ### The open runs (kernel computations on placeholders) -/

theorem nil_run : krun 4 (ton Nil [v 1, v 2, v 3]) = some (v 1) := by decide +kernel
theorem cons0_run : krun 12 (ton (Cons false) [v 4, v 1, v 2, v 3]) = some (.app (v 2) (ton .K [v 4, v 2])) := by
  decide +kernel
theorem cons1_run : krun 10 (ton (Cons true) [v 4, v 1, v 2, v 3]) = some (.app (v 3) (ton .K [v 4, v 3])) := by
  decide +kernel
theorem a0_run : krun 79 (ton A0 [v 6, v 8, v 5, v 1, v 2, v 3]) =
    some (ton (v 8) [ton (v 5) [v 1, v 2, v 3], a0c false, a0c true]) := by decide +kernel
theorem a0c0_run : krun 24 (.app (a0c false) (v 9)) = some (.app (v 2) (a0z false)) := by decide +kernel
theorem a0c1_run : krun 22 (.app (a0c true) (v 9)) = some (.app (v 3) (a0z true)) := by decide +kernel
theorem a0z_run (b : Bool) : krun 17 (a0z b) = some (ton (v 6) [.app .I (v 6), v 9, ton .K [.K, v 6, v 5, v 9]]) := by
  cases b <;> decide +kernel
theorem gc_run (i : Nat) (hi : i < 2) :
    krun 9 (ton (Gc i) [v 7, v 8]) = some (ton (v 8) [ton .K [v 0, v 8], gcc i false, gcc i true]) := by
  match i, hi with
  | 0, _ => decide +kernel
  | 1, _ => decide +kernel
theorem gcc0_run (i : Nat) (hi : i < 2) : krun 6 (.app (gcc i false) (v 9)) =
    some (ton (v 7) [ton .K [pi ((i + 1) % 2), v 7], .app .I (v 7), v 9]) := by
  match i, hi with
  | 0, _ => decide +kernel
  | 1, _ => decide +kernel
theorem gcc1_run (i : Nat) (hi : i < 2) : krun 13 (.app (gcc i true) (v 9)) =
    some (ton (v 7) [ton .K [pi ((i + 1) % 2), v 7], .app .I (v 7), gct i]) := by
  match i, hi with
  | 0, _ => decide +kernel
  | 1, _ => decide +kernel
theorem gct_run (i : Nat) (hi : i < 2) :
    krun 2 (gct i) = some (ton A0 [a0cp i, v 9, ton .K [enc (α i), v 9]]) := by
  match i, hi with
  | 0, _ => decide +kernel
  | 1, _ => decide +kernel
theorem a0cp_run (i : Nat) (hi : i < 2) : krun 0 (a0cp i) = some A0 := by
  match i, hi with
  | 0, _ => decide +kernel
  | 1, _ => decide +kernel
theorem G_run : krun 3 (.app G (v 5)) = some (ton (v 5) [gq 0, gq 1]) := by decide +kernel
theorem gq_run (j : Nat) (hj : j < 2) : krun 1 (gq j) = some (Gc j) := by
  match j, hj with
  | 0, _ => decide +kernel
  | 1, _ => decide +kernel


/-! ### Variable facts -/

theorem Nil_c : allv (· == 0) Nil = true := by decide +kernel
theorem Cons_c (a : Bool) : allv (· == 0) (Cons a) = true := by cases a <;> decide +kernel
theorem A0_c : allv (· == 0) A0 = true := by decide +kernel
theorem G_c : allv (· == 0) G = true := by decide +kernel
theorem Gc_c (i : Nat) (hi : i < 2) : allv (· == 0) (Gc i) = true := by
  match i, hi with
  | 0, _ => decide +kernel
  | 1, _ => decide +kernel
theorem pi_c (j : Nat) : allv (· == 0) (pi j) = true := by unfold pi; split <;> rfl
theorem enc_c : ∀ w : List Bool, allv (· == 0) (enc w) = true
  | [] => Nil_c
  | a :: w => by simp only [enc, allv, Cons_c a, enc_c w, Bool.and_self]
theorem gcc_lt (i : Nat) (hi : i < 2) (b : Bool) : allv (· < 9) (gcc i b) = true := by
  match i, hi with
  | 0, _ => cases b <;> decide +kernel
  | 1, _ => cases b <;> decide +kernel
theorem a0c_lt (b : Bool) : allv (· < 9) (a0c b) = true := by cases b <;> decide +kernel

/-! ### Tapes: `KRep` -/

/-- `KRep w t`: the term `t` behaves as a tape for `w`: applied to ANY `N C0 C1` it head-reduces to `N` (empty
word) or to `C_a t'` with `t'` a tape for the rest. -/
def KRep : List Bool → Tm → Prop
  | [], t => ∀ N C0 C1 : Tm, ∃ m, krun m (ton t [N, C0, C1]) = some N
  | a :: w, t => ∀ N C0 C1 : Tm, ∃ m t', krun m (ton t [N, C0, C1]) = some (.app (if a then C1 else C0) t') ∧ KRep w t'

/-- A term that reduces to a tape, when applied to the three continuations, is a tape. -/
theorem krep_back {w : List Bool} {T t : Tm}
    (h : ∀ N C0 C1 : Tm, ∃ k, krun k (ton T [N, C0, C1]) = some (ton t [N, C0, C1])) (hr : KRep w t) : KRep w T := by
  cases w with
  | nil =>
    intro N C0 C1
    obtain ⟨k, hk⟩ := h N C0 C1
    obtain ⟨m, hm⟩ := hr N C0 C1
    exact ⟨k + m, krun_trans hk hm⟩
  | cons a w =>
    intro N C0 C1
    obtain ⟨k, hk⟩ := h N C0 C1
    obtain ⟨m, t', hm, hr'⟩ := hr N C0 C1
    exact ⟨k + m, t', krun_trans hk hm, hr'⟩

theorem krep_of_krun {w : List Bool} {k : Nat} {T t : Tm} (h : krun k T = some t) (hr : KRep w t) : KRep w T :=
  krep_back (fun _ _ _ => ⟨k, krun_ton _ h⟩) hr

theorem krun_K (a b : Tm) : krun 1 (ton .K [a, b]) = some a := rfl
theorem krun_I (a : Tm) : krun 1 (.app .I a) = some a := rfl

theorem enc_rep : ∀ w : List Bool, KRep w (enc w)
  | [] => fun N C0 C1 => ⟨4, by
      have h := krun_subst (env [v 0, N, C0, C1]) nil_run
      rw [subst_ton, subst_fix0 rfl Nil_c] at h
      exact h⟩
  | false :: w => fun N C0 C1 => ⟨12, ton .K [enc w, C0], by
      have h := krun_subst (env [v 0, N, C0, C1, enc w]) cons0_run
      rw [subst_ton, subst_fix0 rfl (Cons_c false)] at h
      exact h, krep_of_krun (krun_K _ _) (enc_rep w)⟩
  | true :: w => fun N C0 C1 => ⟨10, ton .K [enc w, C1], by
      have h := krun_subst (env [v 0, N, C0, C1, enc w]) cons1_run
      rw [subst_ton, subst_fix0 rfl (Cons_c true)] at h
      exact h, krep_of_krun (krun_K _ _) (enc_rep w)⟩

/-- A tape represents one word: probe with three distinct variables and use determinism. -/
theorem krep_inj : ∀ {w w' : List Bool} {t : Tm}, KRep w t → KRep w' t → w = w'
  | [], [], _, _, _ => rfl
  | [], b :: _, _, h1, h2 => by
    obtain ⟨m, hm⟩ := h1 (v 1) (v 2) (v 3)
    obtain ⟨n, t2, hn, -⟩ := h2 (v 1) (v 2) (v 3)
    rcases Nat.le_total m n with hmn | hnm
    · have := krun_var (krun_det hm hn hmn); cases b <;> cases this
    · cases b <;> cases krun_var1 (krun_det hn hm hnm)
  | a :: _, [], _, h1, h2 => by
    obtain ⟨m, hm⟩ := h2 (v 1) (v 2) (v 3)
    obtain ⟨n, t2, hn, -⟩ := h1 (v 1) (v 2) (v 3)
    rcases Nat.le_total m n with hmn | hnm
    · have := krun_var (krun_det hm hn hmn); cases a <;> cases this
    · cases a <;> cases krun_var1 (krun_det hn hm hnm)
  | a :: _, b :: _, _, h1, h2 => by
    obtain ⟨m, t1, hm, r1⟩ := h1 (v 1) (v 2) (v 3)
    obtain ⟨n, t2, hn, r2⟩ := h2 (v 1) (v 2) (v 3)
    have key : Tm.app (if a then v 3 else v 2) t1 = Tm.app (if b then v 3 else v 2) t2 := by
      rcases Nat.le_total m n with hmn | hnm
      · have := krun_det hm hn hmn
        cases a <;> exact (krun_var1 this).symm
      · have := krun_det hn hm hnm
        cases b <;> exact krun_var1 this
    have hab : a = b := by cases a <;> cases b <;> first | rfl | cases key
    subst hab
    have ht : t1 = t2 := by cases a <;> injection key
    subst ht
    rw [krep_inj r1 r2]


/-! ### Lazy append -/

/-- `a` reduces to the append combinator `A0`. -/
def Ak (a : Tm) : Prop := ∃ k, krun k a = some A0

theorem ak_back {k : Nat} {a a' : Tm} (h : krun k a = some a') : Ak a' → Ak a
  | ⟨m, hm⟩ => ⟨k + m, krun_trans h hm⟩

theorem a0_inst (a2 t s N C0 C1 : Tm) : krun 79 (ton A0 [a2, t, s, N, C0, C1]) =
    some (ton t [ton s [N, C0, C1], subst (env [v 0, N, C0, C1, v 4, s, a2, v 7, t]) (a0c false),
      subst (env [v 0, N, C0, C1, v 4, s, a2, v 7, t]) (a0c true)]) := by
  have h := krun_subst (env [v 0, N, C0, C1, v 4, s, a2, v 7, t]) a0_run
  rw [subst_ton, subst_fix0 rfl A0_c] at h
  exact h

theorem a0z_inst (b : Bool) (N C0 C1 s a2 t t1 : Tm) :
    krun 17 (subst (env ([v 0, N, C0, C1, v 4, s, a2, v 7, t] ++ [t1])) (a0z b)) =
      some (ton a2 [.app .I a2, t1, ton .K [.K, a2, s, t1]]) :=
  krun_subst (env ([v 0, N, C0, C1, v 4, s, a2, v 7, t] ++ [t1])) (a0z_run b)

/-- **Lazy append.**  If `t` is a tape for `w` and `s` a tape for `v`, and `a1`, `a2` reduce to `A0`, then
`a1 a2 t s` is a tape for `w ++ v`. -/
theorem app_rep : ∀ (w : List Bool) {t : Tm}, KRep w t → ∀ {vv : List Bool} {s a1 a2 : Tm}, KRep vv s → Ak a1 → Ak a2 →
    KRep (w ++ vv) (ton a1 [a2, t, s])
  | [], t, ht, vv, s, a1, a2, hs, ⟨k, hk⟩, _ => by
    refine krep_back (t := s) (fun N C0 C1 => ?_) hs
    obtain ⟨m, hm⟩ := ht (ton s [N, C0, C1]) (subst (env [v 0, N, C0, C1, v 4, s, a2, v 7, t]) (a0c false))
      (subst (env [v 0, N, C0, C1, v 4, s, a2, v 7, t]) (a0c true))
    exact ⟨k + 79 + m, krun_trans (krun_trans (krun_ton [a2, t, s, N, C0, C1] hk) (a0_inst a2 t s N C0 C1)) hm⟩
  | b :: w, t, ht, vv, s, a1, a2, hs, ⟨k, hk⟩, h2 => by
    intro N C0 C1
    let l := [v 0, N, C0, C1, v 4, s, a2, v 7, t]
    obtain ⟨m, t1, hm, hr1⟩ := ht (ton s [N, C0, C1]) (subst (env l) (a0c false)) (subst (env l) (a0c true))
    have hz := a0z_inst b N C0 C1 s a2 t t1
    have hIH := app_rep w hr1 (krep_of_krun (k := 2) (T := ton .K [.K, a2, s, t1]) rfl hs) h2 (ak_back (krun_I a2) h2)
    refine ⟨k + 79 + m + a0N b, subst (env (l ++ [t1])) (a0z b), ?_, krep_of_krun hz hIH⟩
    refine krun_trans (krun_trans (krun_trans (krun_ton [a2, t, s, N, C0, C1] hk) (a0_inst a2 t s N C0 C1)) hm) ?_
    cases b with
    | false =>
      have h : krun 24 (.app (subst (env (l ++ [t1])) (a0c false)) t1) =
          some (.app C0 (subst (env (l ++ [t1])) (a0z false))) := krun_subst (env (l ++ [t1])) a0c0_run
      rw [subst_env_lt (l := l) (r := [t1]) (k := 9) (Nat.le_refl 9) (a0c_lt false)] at h
      exact h
    | true =>
      have h : krun 22 (.app (subst (env (l ++ [t1])) (a0c true)) t1) =
          some (.app C1 (subst (env (l ++ [t1])) (a0z true))) := krun_subst (env (l ++ [t1])) a0c1_run
      rw [subst_env_lt (l := l) (r := [t1]) (k := 9) (Nat.le_refl 9) (a0c_lt true)] at h
      exact h

/-! ### The program table and the programs -/

/-- `g` behaves as the program table: given anything that reduces to the selector `pi j`, it returns `Gc j`. -/
def Tab (g : Tm) : Prop := ∀ j, j < 2 → ∀ s, (∃ k, krun k s = some (pi j)) → ∃ m, krun m (.app g s) = some (Gc j)

theorem tab_back {k : Nat} {g g' : Tm} (h : krun k g' = some g) (hg : Tab g) : Tab g' := fun j hj s hs => by
  obtain ⟨m, hm⟩ := hg j hj s hs
  exact ⟨k + m, krun_trans (krun_ton [s] h) hm⟩

theorem pi_sel (j : Nat) (hj : j < 2) (a b : Tm) : ∃ m, krun m (ton (pi j) [a, b]) = some (if j = 0 then a else b) := by
  match j, hj with
  | 0, _ => exact ⟨1, rfl⟩
  | 1, _ => exact ⟨2, rfl⟩

theorem tab_G : Tab G := fun j hj s ⟨k, hk⟩ => by
  have h1 : krun 3 (.app G s) = some (ton s [subst (env [v 0, v 1, v 2, v 3, v 4, s]) (gq 0),
      subst (env [v 0, v 1, v 2, v 3, v 4, s]) (gq 1)]) := by
    have h : krun 3 (.app (subst (env [v 0, v 1, v 2, v 3, v 4, s]) G) s) = some (ton s
        [subst (env [v 0, v 1, v 2, v 3, v 4, s]) (gq 0), subst (env [v 0, v 1, v 2, v 3, v 4, s]) (gq 1)]) :=
      krun_subst (env [v 0, v 1, v 2, v 3, v 4, s]) G_run
    rw [subst_fix0 (l := [v 0, v 1, v 2, v 3, v 4, s]) rfl G_c] at h
    exact h
  obtain ⟨m, hm⟩ := pi_sel j hj (subst (env [v 0, v 1, v 2, v 3, v 4, s]) (gq 0))
    (subst (env [v 0, v 1, v 2, v 3, v 4, s]) (gq 1))
  have h3 : krun 1 (subst (env [v 0, v 1, v 2, v 3, v 4, s]) (gq j)) = some (Gc j) := by
    have h := krun_subst (env [v 0, v 1, v 2, v 3, v 4, s]) (gq_run j hj)
    rwa [subst_fix0 rfl (Gc_c j hj)] at h
  refine ⟨3 + k + m + 1, krun_trans (krun_trans (krun_trans h1 (krun_ton _ hk)) hm) ?_⟩
  match j, hj with
  | 0, _ => exact h3
  | 1, _ => exact h3

/-- `u` is a program with pointer `i`: it reduces to `Gc i` applied to a program table. -/
def KProg (i : Nat) (u : Tm) : Prop := ∃ k g, krun k u = some (.app (Gc i) g) ∧ Tab g

/-- The common first part of a step: the program hands the tape its three continuations. -/
theorem prog_open {i k : Nat} {u g t : Tm} (hi : i < 2) (hu : krun k u = some (.app (Gc i) g)) :
    krun (k + 9) (.app u t) = some (ton t [ton .K [v 0, t], subst (env [v 0, v 1, v 2, v 3, v 4, v 5, v 6, g, t]) (gcc i false),
      subst (env [v 0, v 1, v 2, v 3, v 4, v 5, v 6, g, t]) (gcc i true)]) := by
  have h := krun_subst (env [v 0, v 1, v 2, v 3, v 4, v 5, v 6, g, t]) (gc_run i hi)
  rw [subst_ton, subst_fix0 rfl (Gc_c i hi)] at h
  exact krun_trans (krun_ton [t] hu) h

/-- The program at the end of a step is a program for the next pointer. -/
theorem prog_next {i : Nat} {g : Tm} (hg : Tab g) :
    KProg ((i + 1) % 2) (ton g [ton .K [pi ((i + 1) % 2), g], .app .I g]) := by
  obtain ⟨m, hm⟩ := hg ((i + 1) % 2) (Nat.mod_lt _ (by decide)) _ ⟨1, krun_K _ _⟩
  exact ⟨m, .app .I g, krun_ton [.app .I g] hm, tab_back (krun_I g) hg⟩

theorem kstep_clause {i : Nat} {a : Bool} {w : List Bool} {u t : Tm} (hi : i < 2) (hP : KProg i u)
    (hR : KRep (a :: w) t) : ∃ n u' t' jk, KProg ((i + 1) % 2) u' ∧ KRep (w ++ if a then α i else []) t' ∧
      ∀ J, iter kstep n (ton u (t :: J)) = some (ton u' (t' :: (jk ++ J))) := by
  obtain ⟨k, g, hu, hg⟩ := hP
  let l := [v 0, v 1, v 2, v 3, v 4, v 5, v 6, g, t]
  obtain ⟨m, t1, hm, hr1⟩ := hR (ton .K [v 0, t]) (subst (env l) (gcc i false)) (subst (env l) (gcc i true))
  have h0 := krun_trans (prog_open (t := t) hi hu) hm
  cases a with
  | false =>
    have h : krun 6 (.app (subst (env (l ++ [t1])) (gcc i false)) t1) =
        some (ton g [ton .K [pi ((i + 1) % 2), g], .app .I g, t1]) := by
      have h : krun 6 (.app (subst (env (l ++ [t1])) (gcc i false)) t1) =
          some (ton g [ton .K [subst (env (l ++ [t1])) (pi ((i + 1) % 2)), g], .app .I g, t1]) :=
        krun_subst (env (l ++ [t1])) (gcc0_run i hi)
      rw [subst_fix0 (l := l ++ [t1]) rfl (pi_c _)] at h
      exact h
    rw [subst_env_lt (l := l) (r := [t1]) (k := 9) (Nat.le_refl 9) (gcc_lt i hi false)] at h
    refine ⟨k + 9 + m + 6, _, t1, [], prog_next (i := i) hg, by show KRep (w ++ []) t1; rw [List.append_nil]; exact hr1, fun J => ?_⟩
    rw [iter_kstep]; exact krun_ton J (krun_trans h0 h)
  | true =>
    have h : krun 13 (.app (subst (env (l ++ [t1])) (gcc i true)) t1) =
        some (ton g [ton .K [pi ((i + 1) % 2), g], .app .I g, subst (env (l ++ [t1])) (gct i)]) := by
      have h : krun 13 (.app (subst (env (l ++ [t1])) (gcc i true)) t1) =
          some (ton g [ton .K [subst (env (l ++ [t1])) (pi ((i + 1) % 2)), g], .app .I g,
            subst (env (l ++ [t1])) (gct i)]) :=
        krun_subst (env (l ++ [t1])) (gcc1_run i hi)
      rw [subst_fix0 (l := l ++ [t1]) rfl (pi_c _)] at h
      exact h
    rw [subst_env_lt (l := l) (r := [t1]) (k := 9) (Nat.le_refl 9) (gcc_lt i hi true)] at h
    have hT : krun 2 (subst (env (l ++ [t1])) (gct i)) =
        some (ton A0 [subst (env (l ++ [t1])) (a0cp i), t1, ton .K [enc (α i), t1]]) := by
      have h : krun 2 (subst (env (l ++ [t1])) (gct i)) = some (ton (subst (env (l ++ [t1])) A0)
          [subst (env (l ++ [t1])) (a0cp i), t1, ton .K [subst (env (l ++ [t1])) (enc (α i)), t1]]) :=
        krun_subst (env (l ++ [t1])) (gct_run i hi)
      rw [subst_fix0 (l := l ++ [t1]) rfl A0_c, subst_fix0 (l := l ++ [t1]) rfl (enc_c _)] at h
      exact h
    have hA : Ak (subst (env (l ++ [t1])) (a0cp i)) := by
      have h := krun_subst (env (l ++ [t1])) (a0cp_run i hi)
      rw [subst_fix0 rfl A0_c] at h
      exact ⟨0, h⟩
    refine ⟨k + 9 + m + 13, _, _, [], prog_next (i := i) hg,
      krep_of_krun hT (app_rep w hr1 (krep_of_krun (krun_K _ _) (enc_rep (α i))) ⟨0, rfl⟩ hA), fun J => ?_⟩
    rw [iter_kstep]; exact krun_ton J (krun_trans h0 h)

theorem khalt_clause {i : Nat} {u t : Tm} (hi : i < 2) (hP : KProg i u) (hR : KRep [] t) :
    ∃ n jk, ∀ J, iter kstep n (ton u (t :: J)) = some (ton (.x 0) (jk ++ J)) := by
  obtain ⟨k, g, hu, -⟩ := hP
  obtain ⟨m, hm⟩ := hR (ton .K [v 0, t]) (subst (env [v 0, v 1, v 2, v 3, v 4, v 5, v 6, g, t]) (gcc i false))
    (subst (env [v 0, v 1, v 2, v 3, v 4, v 5, v 6, g, t]) (gcc i true))
  refine ⟨k + 9 + m + 1, [], fun J => ?_⟩
  rw [iter_kstep]
  exact krun_ton J (krun_trans (krun_trans (prog_open (t := t) hi hu) hm) (krun_K _ _))

/-- **The control instance**: the interface is satisfiable with `S`, `K`, `I` under `krun`, for the cyclic tag
system with `p = 2`, `α 0 = 1`, `α 1 = 0 1`, for EVERY word (no bound on the length). -/
def ctl : Spec kstep where
  p := 2
  hp := by decide
  α := α
  Rep := KRep
  enc := enc
  rep_enc := enc_rep
  rep_inj := krep_inj
  Prog := KProg
  prog i := .app (Gc i) G
  prog_ok _ _ := ⟨0, G, rfl, tab_G⟩
  step_clause := kstep_clause
  halt_clause := khalt_clause

/-- A demonstration: from pointer 0 and `1 0`, five cyclic tag steps (`(0, 1 0) → (1, 0 1) → (0, 1) → (1, 1) → (0, 0 1) → (1, 1)`), simulated. -/
theorem ctl_demo : ctRun 2 α 5 (0, [true, false]) = some (1, [true]) := by decide

theorem ctl_demo_sim : ∃ m u' t' jk, KProg 1 u' ∧ KRep [true] t' ∧
    ∀ J, krun m (ton (.app (Gc 0) G) (enc [true, false] :: J)) = some (ton u' (t' :: (jk ++ J))) := by
  obtain ⟨m, u', t', jk, h1, h2, h3⟩ := simulate_run ctl 5 ctl_demo (by decide) (ctl.prog_ok 0 (by decide))
    (enc_rep [true, false])
  exact ⟨m, u', t', jk, h1, h2, fun J => by rw [← iter_kstep]; exact h3 J⟩


/-! ## (A4) The law table on the control instance: kernel witnesses -/

/-- TWIN-PAIR LAW (`UnitLaw.twin_pair`, restated for `kstep` as `Ledger.TwinPairK`): the instance's own run breaks
it.  Reading the empty tape, the third step `K (K x1) x2 x3 → K x1 x3` leaves no twin pair. -/
theorem ctl_twin_free : kstep (endOf 2 (ton Nil [v 1, v 2, v 3])) = some (endOf 3 (ton Nil [v 1, v 2, v 3])) ∧
    Ledger.hasTwin (targs (endOf 3 (ton Nil [v 1, v 2, v 3]))) = false := by decide +kernel

theorem ctl_breaks_twin : ¬ Ledger.TwinPairK := fun h => by
  have := h ctl_twin_free.1
  rw [ctl_twin_free.2] at this
  cases this

/-- FIFTH ARGUMENT (`FifthArg.last_kept`): the program's start `Gc 0 g t` is `f su a m` with `f = S X`,
`su = Y`, `a = g`, `m = t` (the tape), `f` and `su` not chains.  Under `trun` the last argument is never used;
under `krun` the tape is at the head after 9 steps (`gc_run`).  The read IS the use of the last argument. -/
theorem ctl_fifth_shape : thd (Gc 0) = .S ∧ (targs (Gc 0)).length = 2 ∧
    FifthArg.chain (.app .S ((targs (Gc 0)).getD 0 .S)) = false ∧ FifthArg.chain ((targs (Gc 0)).getD 1 .S) = false := by
  decide +kernel

theorem ctl_fifth_used : ∃ u, krun 9 (ton (Gc 0) [v 7, v 8]) = some u ∧ thd u = v 8 :=
  ⟨_, gc_run 0 (by decide), StallLaw.thd_ton _ _⟩

/-- **`FifthArg.Start` holds for the instance's start** (all six fields, kernel): the program `Gc 0` is `S f su`
with `f`, `su` its two arguments, and with `a = v 7`, `m = v 8` the hypotheses of `FifthArg.last_kept` are met.
So the S-only law would keep the tape unused; under `krun` the tape reaches the head (`ctl_fifth_used`). -/
theorem ctl_fifth_start :
    FifthArg.Start (.app .S ((targs (Gc 0)).getD 0 .S)) ((targs (Gc 0)).getD 1 .S) (v 7) (v 8) ∧
      Tm.app (Tm.app .S ((targs (Gc 0)).getD 0 .S)) ((targs (Gc 0)).getD 1 .S) = Gc 0 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩, by decide +kernel⟩

/-! ## (B) Falsifier (a), by hand: the datum drives in pure `S` (one closed term, outside GapB's scope) -/

/-- Under the `S`-only head run, the closed `S (S S) (S S)` applied to three fresh items `x1 x2 x3` sends the
head to the SECOND item after 5 steps, with the third item untouched (still the last argument). -/
theorem datum_drives : ∃ u, StallLaw.trun 5 (ton (.app (.app .S (.app .S .S)) (.app .S .S)) [v 1, v 2, v 3]) = some u ∧
    thd u = v 2 ∧ (targs u).getLast? = some (v 3) := ⟨_, rfl, rfl, rfl⟩

end ReadBranchReturn
