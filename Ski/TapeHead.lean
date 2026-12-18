import Ski.WrapRest
import Ski.FifthArg

/-!
# TapeHead: the last of three arguments never reaches the head first, and the program-first layout cannot branch on it (Goal M: obstruction)

Question (Goal M, step 1).  Is there a closed pure-`S` `P` with `P C0 C1 T ↠ T A1 A2 …` under the `S`-only
head run `StallLaw.trun`, `C0 C1 T` generic (`x 1`, `x 2`, `x 3`)?  `trun` steps only on an `S` head and stops
at the first variable head, so `T` would have to be the FIRST variable at the head.

ANSWER: NO, for every `P` in which `x 3` does not occur (closed or not; `K`, `I`, `x 1`, `x 2` allowed).
* `tape_never_head`: no term on the run from `P (x 1) (x 2) (x 3)` has head `x 3`;
  `no_tape_first`: the run never reaches `x 3 A1 A2 …` (any argument list, signed or not).
* `tape_untouched` (`P` not a chain): every reached term has arguments `F ++ [N, x 3]`, `x 3` in neither
  `F` nor `N`: the tape is never copied or moved (`FifthArg.last_kept`).
* `tape_instance` (any tape `T`, e.g. `T = X R`; continuations generic): every term on the run from
  `P C0 C1 T` is the generic reached term with `T` substituted for `x 3`, with the SAME head (`S`, a leaf of
  `P`, `C0` or `C1`).  So no material of `T` is at the head before `C0` or `C1` is.
* `no_branch` (the decisive corollary): for any two tapes `T`, `T'` (e.g. `X_0 R`, `X_1 R`), if both runs reach
  a term headed by a continuation (`x 1` or `x 2`), it is the SAME continuation: the program-first layout cannot
  branch on the tape.  (`stop_head_indep`: more generally, any two non-`S` stopping heads agree; each instance
  run stops exactly where the generic run stops, `trun_stop_unique`.)  `no_branch_spec`: hence no `P` (x 3-free),
  `X_0`, `X_1` (any terms), `n_0`, `n_1` with, for all `R`, `P C0 C1 (X_0 R)` reaching a `C0`-headed term and
  `P C0 C1 (X_1 R)` reaching a `C1`-headed term: the read-branch-return step clause, which needs the called
  continuation to depend on the letter, cannot hold in this layout.
GOAL M, these two layouts.  With `TapeCell.no_wrapped_first` (the `R`-first layout `X R C0 C1` cannot hand the
rest, bare or under a closed wrapper, to a continuation) this decides Goal M NEGATIVELY FOR THESE TWO LAYOUTS under
the head run, and (program-first, pure-`S` `P`) under any reduct (`no_branch_spec_any`).  Exact scope: `C0`, `C1`
generic variables (as the `Spec`'s `∀ C0 C1` provides; the refutation specialises to them); the `S`-only head run
`trun` with `P` any term without `x 3`, or any-position `S`-reduction `VSteps` with `P`, the tapes, `X0`, `X1` and `R` pure-`S` terms with variables (`VTerm`), `P` without `x 3`.
NOT covered: layouts where the tape stands before the continuations but after other program items
(`P A (X R) C0 C1 …` and the like); runs where a continuation is instantiated by an `S`-headed term and the run
continues past the callback; any-position reduction with `K`, `I` in `P`; any other step relation; and nothing
here bears on pure-`S` universality.
SIGNIFICANCE (Wizard).  Not a new law: for non-chain `P`, `tape_never_head` is `FifthArg.last_kept` (the last
argument is never used) plus the one-line strengthening that the head never contains it; `agree`/`no_branch` are
the standard genericity argument (a run is uniform in a variable until that variable reaches the head).  What is new
is the application closing the program-first route of Goal M.  Relation gap: `TapeCell.no_wrapped_first` is stated
for ANY reduct (`VSteps`), the results above for the head run `trun`.  The any-reduct reading is NOW COVERED for
pure-`S` `P` and tapes (`VTerm`, no `K`, `I`): `tape_never_head_any`, `no_branch_any`, `no_branch_spec_any`
(last section), via standardization for open pure-`S` terms, `vsteps_split` (any reduction = head steps, then
head-preserving internal parallel steps; Takahashi's proof as in `Weak.standardization`, redone on `VTerm`
because `Term` has no variables), whence `any_head_trun`.  With `K`, `I` in `P` the any-reduct reading is not
covered (`trun` stalls on `K`, `I` heads, so it is not their head reduction).  `no_branch_spec` is stated with `∃ n0 n1, ∀ R`;
`no_branch` gives the stronger per-`R` form, and only the head `C_a` is required, so it refutes more than the
step clause asks.
Proof.  `P` not a chain: `FifthArg`'s invariant (`Inv`) plus "the head occurs in the first argument of the
previous term, which lies in `F` or is `N`" (`step_J`).  `P` a chain `S (S (… S))`: `chain_head`, the run
alternates `c (a) (b) z ↦ c' b (a b) z` and ends at `a z (b z)` with head `x 1` or `x 2`.

SCOPE.  Generic continuations only.  If `C0` or `C1` is instantiated by an `S`-headed term, the instance run
can go on after the generic run stops (the callback point, `WrapRest.callback_point`); nothing here is said
about that part.  The "rightmost leaf" idea was not used; the true invariant is `FifthArg.Inv`.
Consequence for Goal M: the layout `P C0 C1 T` cannot read the tape first; the tape must be read after a
continuation is called, or stand earlier than last (cf. `WrapRest.probe_two`, whose `f = S (S S)` is a chain
applied to the non-variable `S (S S C0)`, outside this layout).
-/

namespace TapeHead

open StallLaw (Tm trun tstep thdS ton thd targs)
open FifthArg (chain lf Inv Start start_inv step_inv last_kept)
open RoundCert (subst)

local infixl:100 " ⋆ " => Tm.app

/-! ## Head lemmas -/

theorem lf_thd (m : Tm) : ∀ t : Tm, lf m t = false → lf m (thd t) = false
  | .app f a, h => by
    have h' : (lf m f || lf m a) = false := h
    rw [Bool.or_eq_false_iff] at h'
    exact lf_thd m f h'.1
  | .S, h | .K, h | .I, h | .x _, h => h

theorem trun_stop {t : Tm} (h : thdS t = false) (k : Nat) : trun (k + 1) t = none := by
  simp [trun, h]

theorem trun_S3 (a b z : Tm) (k : Nat) : trun (k + 1) (.S ⋆ a ⋆ b ⋆ z) = trun k (a ⋆ z ⋆ (b ⋆ z)) := rfl

theorem trun_S4 (c a b z : Tm) (k : Nat) :
    trun (k + 1) (.S ⋆ c ⋆ a ⋆ b ⋆ z) = trun k (c ⋆ b ⋆ (a ⋆ b) ⋆ z) := rfl

/-! ## Chains -/

/-- A chain `P` applied to two non-`S`-headed arguments whose heads are not `x 3`: the head is never `x 3`. -/
theorem chain_head : ∀ {c : Tm}, chain c = true → ∀ {a b z : Tm} {n : Nat} {u : Tm},
    thdS a = false → thdS b = false → thd a ≠ .x 3 → thd b ≠ .x 3 →
    trun n (c ⋆ a ⋆ b ⋆ z) = some u → thd u ≠ .x 3
  | .S, _, a, b, z, n, u, sa, _, ha, _, h => by
    match n, h with
    | 0, h => simp only [trun, Option.some.injEq] at h; subst h; intro e; cases e
    | 1, h =>
      change trun 0 (a ⋆ z ⋆ (b ⋆ z)) = some u at h
      simp only [trun, Option.some.injEq] at h; subst h; exact ha
    | k + 1 + 1, h =>
      change trun (k + 1) (a ⋆ z ⋆ (b ⋆ z)) = some u at h
      rw [trun_stop (t := a ⋆ z ⋆ (b ⋆ z)) sa] at h; cases h
  | .app .S c', hc, a, b, z, n, u, sa, sb, ha, hb, h => by
    match n, h with
    | 0, h => simp only [trun, Option.some.injEq] at h; subst h; intro e; cases e
    | k + 1, h =>
      change trun k (c' ⋆ b ⋆ (a ⋆ b) ⋆ z) = some u at h
      exact chain_head (c := c') (a := b) (b := a ⋆ b) hc sb sa hb ha h

/-! ## Non-chains: the invariant `Inv` and a head without `m` -/

/-- `FifthArg.Inv` and `m` not in the head. -/
def J (m t : Tm) : Prop := Inv m t ∧ lf m (thd t) = false

theorem step_J {m t t' : Tm} (hs : thdS t = true) (h : tstep t = some t') (hp : J m t) : J m t' := by
  obtain ⟨a, b, c, R, ht⟩ := UnitLaw.three_items hs h
  obtain ⟨hd', _⟩ := TwinLaw.step_items hs ht h
  refine ⟨step_inv hs h hp.1, ?_⟩
  rw [hd']
  obtain ⟨F, N, e, hF, _, _, _⟩ := hp.1
  rw [ht] at e
  match F, e, hF with
  | [], e, _ => simp at e
  | p :: s, e, hF =>
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact lf_thd m a (hF a (List.mem_cons_self ..))

theorem run_J {m : Tm} : ∀ {n : Nat} {t u : Tm}, trun n t = some u → J m t → J m u
  | 0, t, u, h, hp => by simp only [trun, Option.some.injEq] at h; subst h; exact hp
  | n + 1, t, u, h, hp => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        exact run_J h (step_J hs h1 hp)

/-! ## The obstruction -/

/-- **The tape never reaches the head.**  For every `P` without `x 3`, no term on the head run from
`P (x 1) (x 2) (x 3)` has head `x 3`. -/
theorem tape_never_head {P : Tm} (hP : lf (.x 3) P = false) {n : Nat} {u : Tm}
    (h : trun n (P ⋆ .x 1 ⋆ .x 2 ⋆ .x 3) = some u) : thd u ≠ .x 3 := by
  cases hc : chain P with
  | true => exact chain_head hc rfl rfl (by decide) (by decide) h
  | false =>
    have hst : Start P (.x 1) (.x 2) (.x 3) := ⟨hP, by decide, by decide, hc, rfl, rfl⟩
    have hJ := run_J h ⟨start_inv hst, lf_thd _ P hP⟩
    intro e
    have h2 := hJ.2
    rw [e] at h2
    exact absurd h2 (by decide)

/-- **No tape-first state**: the run never reaches `x 3 A1 A2 …`, whatever the arguments. -/
theorem no_tape_first {P : Tm} (hP : lf (.x 3) P = false) {n : Nat} (args : List Tm) :
    trun n (P ⋆ .x 1 ⋆ .x 2 ⋆ .x 3) ≠ some (ton (.x 3) args) := fun h =>
  tape_never_head hP h (StallLaw.thd_ton args _)

/-- **The tape is never touched** (`P` not a chain): it stays the last argument, absent from the rest. -/
theorem tape_untouched {P : Tm} (hP : lf (.x 3) P = false) (hc : chain P = false) {n : Nat} {u : Tm}
    (h : trun n (P ⋆ .x 1 ⋆ .x 2 ⋆ .x 3) = some u) :
    ∃ F N, targs u = F ++ [N, .x 3] ∧ (∀ y ∈ F, lf (.x 3) y = false) ∧ lf (.x 3) N = false :=
  last_kept ⟨hP, by decide, by decide, hc, rfl, rfl⟩ h

/-! ## Any tape `T` (e.g. `X R`), generic continuations -/

/-- `x 3 ↦ T`, every other variable fixed. -/
def sig (T : Tm) : Nat → Tm := fun j => if j = 3 then T else .x j

theorem subst_fix (T : Tm) : ∀ t : Tm, lf (.x 3) t = false → subst (sig T) t = t
  | .S, _ | .K, _ | .I, _ => rfl
  | .x i, h => by
    have hi : i ≠ 3 := by intro e; subst e; simp [lf] at h
    simp [subst, sig, hi]
  | .app f a, h => by
    have h' : (lf (.x 3) f || lf (.x 3) a) = false := h
    rw [Bool.or_eq_false_iff] at h'
    show Tm.app (subst (sig T) f) (subst (sig T) a) = .app f a
    rw [subst_fix T f h'.1, subst_fix T a h'.2]

theorem thd_subst (T : Tm) : ∀ t : Tm, thd t ≠ .x 3 → thd (subst (sig T) t) = thd t
  | .S, _ | .K, _ | .I, _ => rfl
  | .x i, hd => by
    have hi : i ≠ 3 := fun e => hd (by rw [e]; rfl)
    simp [subst, sig, hi, thd]
  | .app f _, hd => thd_subst T f hd

theorem thdS_back (T : Tm) : ∀ t : Tm, thd t ≠ .x 3 → thdS (subst (sig T) t) = true → thdS t = true
  | .S, _, _ => rfl
  | .K, _, h | .I, _, h => by simp [subst, thdS] at h
  | .x i, hd, h => by
    have hi : i ≠ 3 := fun e => hd (by rw [e]; rfl)
    simp [subst, sig, hi, thdS] at h
  | .app f _, hd, h => thdS_back T f hd h

/-- **Agreement.**  If no term on the run from `t` has head `x 3`, every run from `t[T/x 3]` is the run from
`t` with `T` substituted, step for step (the instance cannot go on where the generic run stops). -/
theorem agree (T : Tm) : ∀ {n : Nat} {t w : Tm}, (∀ k u, trun k t = some u → thd u ≠ .x 3) →
    trun n (subst (sig T) t) = some w → ∃ u, trun n t = some u ∧ w = subst (sig T) u
  | 0, t, w, _, h => by
    simp only [trun, Option.some.injEq] at h
    exact ⟨t, rfl, h.symm⟩
  | n + 1, t, w, hd, h => by
    cases hs' : thdS (subst (sig T) t) with
    | false => simp [trun, hs'] at h
    | true =>
      have hs := thdS_back T t (hd 0 t rfl) hs'
      simp only [trun, hs', if_true, MultiCounter.tstep_subst (sig T) hs] at h
      cases h1 : tstep t with
      | none => simp [h1] at h
      | some t₁ =>
        simp only [h1, Option.map_some, Option.bind_some] at h
        have hd1 : ∀ k u, trun k t₁ = some u → thd u ≠ .x 3 := fun k u hk =>
          hd (k + 1) u (by simp only [trun, hs, h1, if_true, Option.bind_some]; exact hk)
        obtain ⟨u, hu, rfl⟩ := agree T hd1 h
        exact ⟨u, by simp only [trun, hs, h1, if_true, Option.bind_some]; exact hu, rfl⟩

/-- **Any tape.**  For every `P` without `x 3` and every tape `T` (e.g. `T = X R`), each term `w` on the run
from `P C0 C1 T` (`C0 = x 1`, `C1 = x 2`) is a generic reached term `u` with `T` for `x 3`, with the same head,
which is not `x 3`: nothing from `T` is at the head. -/
theorem tape_instance {P T : Tm} (hP : lf (.x 3) P = false) {n : Nat} {w : Tm}
    (h : trun n (P ⋆ .x 1 ⋆ .x 2 ⋆ T) = some w) :
    ∃ u, trun n (P ⋆ .x 1 ⋆ .x 2 ⋆ .x 3) = some u ∧ w = subst (sig T) u ∧ thd u ≠ .x 3 ∧ thd w = thd u := by
  have e : subst (sig T) (P ⋆ .x 1 ⋆ .x 2 ⋆ .x 3) = P ⋆ .x 1 ⋆ .x 2 ⋆ T := by
    show Tm.app (.app (.app (subst (sig T) P) (sig T 1)) (sig T 2)) (sig T 3) = _
    rw [subst_fix T P hP]; rfl
  rw [← e] at h
  obtain ⟨u, hu, rfl⟩ := agree T (fun _ _ hk => tape_never_head hP hk) h
  have hd := tape_never_head hP hu
  exact ⟨u, hu, rfl, hd, thd_subst T u hd⟩

/-! ## No branching on the tape (program-first layout) -/

theorem thdS_thd : ∀ t : Tm, thdS t = thdS (thd t)
  | .app f _ => thdS_thd f
  | .S | .K | .I | .x _ => rfl

/-- **The stopping point is unique.**  Two runs from the same term that both end at a non-`S` head end at the
same term (the run is deterministic and cannot go past a non-`S` head). -/
theorem trun_stop_unique : ∀ {n n' : Nat} {t u u' : Tm}, trun n t = some u → thdS u = false →
    trun n' t = some u' → thdS u' = false → u = u'
  | 0, 0, t, u, u', h, _, h', _ => by
    simp only [trun, Option.some.injEq] at h h'; rw [← h, ← h']
  | 0, k + 1, t, u, u', h, hu, h', _ => by
    simp only [trun, Option.some.injEq] at h; subst h
    rw [trun_stop hu] at h'; cases h'
  | k + 1, 0, t, u, u', h, _, h', hu' => by
    simp only [trun, Option.some.injEq] at h'; subst h'
    rw [trun_stop hu'] at h; cases h
  | k + 1, k' + 1, t, u, u', h, hu, h', hu' => by
    cases hs : thdS t with
    | false => rw [trun_stop hs] at h; cases h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h h'
        exact trun_stop_unique h hu h' hu'

/-- **The stopping head does not depend on the tape.**  For every `P` without `x 3`, any two tapes `T`, `T'`
(e.g. `X_0 R`, `X_1 R`) and any counts `n`, `n'`: if the runs from `P C0 C1 T` and `P C0 C1 T'`
(`C0 = x 1`, `C1 = x 2`) both reach a term with a non-`S` head, the two heads are the same term. -/
theorem stop_head_indep {P T T' : Tm} (hP : lf (.x 3) P = false) {n n' : Nat} {w w' : Tm}
    (h : trun n (P ⋆ .x 1 ⋆ .x 2 ⋆ T) = some w) (hw : thdS w = false)
    (h' : trun n' (P ⋆ .x 1 ⋆ .x 2 ⋆ T') = some w') (hw' : thdS w' = false) : thd w = thd w' := by
  obtain ⟨u, hu, -, -, e⟩ := tape_instance hP h
  obtain ⟨u', hu', -, -, e'⟩ := tape_instance hP h'
  have su : thdS u = false := by rw [thdS_thd, ← e, ← thdS_thd]; exact hw
  have su' : thdS u' = false := by rw [thdS_thd, ← e', ← thdS_thd]; exact hw'
  rw [e, e', trun_stop_unique hu su hu' su']

/-- **No branching (program-first layout).**  For every `P` without `x 3`, any tapes `T`, `T'` and counts `n`,
`n'`: if the run from `P C0 C1 T` reaches a term headed by a continuation (`C0 = x 1` or `C1 = x 2`), and so does
the run from `P C0 C1 T'`, it is the same continuation.  The continuation called first does not depend on the
tape. -/
theorem no_branch {P T T' : Tm} (hP : lf (.x 3) P = false) {n n' : Nat} {w w' : Tm}
    (h : trun n (P ⋆ .x 1 ⋆ .x 2 ⋆ T) = some w) (hw : thd w = .x 1 ∨ thd w = .x 2)
    (h' : trun n' (P ⋆ .x 1 ⋆ .x 2 ⋆ T') = some w') (hw' : thd w' = .x 1 ∨ thd w' = .x 2) :
    thd w = thd w' := by
  have s : thdS w = false := by rw [thdS_thd]; rcases hw with e | e <;> rw [e] <;> rfl
  have s' : thdS w' = false := by rw [thdS_thd]; rcases hw' with e | e <;> rw [e] <;> rfl
  exact stop_head_indep hP h s h' s'

/-- **The read-branch-return step cannot hold in the program-first layout.**  There are no `P` without `x 3`,
tape builders `X_0`, `X_1` (any terms; closedness is not needed) and counts `n_0`, `n_1` such that for every `R`
the run from `P C0 C1 (X_0 R)` reaches a term headed by `C0` and the run from `P C0 C1 (X_1 R)` reaches a term
headed by `C1`, with `C0 = x 1`, `C1 = x 2` generic (as the `Spec`'s `∀ C0 C1` provides).  Only `R := x 0` is
used. -/
theorem no_branch_spec : ¬ ∃ (P X0 X1 : Tm) (n0 n1 : Nat), lf (.x 3) P = false ∧ ∀ R : Tm,
    (∃ w0, trun n0 (P ⋆ .x 1 ⋆ .x 2 ⋆ (X0 ⋆ R)) = some w0 ∧ thd w0 = .x 1) ∧
    (∃ w1, trun n1 (P ⋆ .x 1 ⋆ .x 2 ⋆ (X1 ⋆ R)) = some w1 ∧ thd w1 = .x 2) := by
  rintro ⟨P, X0, X1, n0, n1, hP, hs⟩
  obtain ⟨⟨w0, h0, e0⟩, ⟨w1, h1, e1⟩⟩ := hs (.x 0)
  have := no_branch hP h0 (.inl e0) h1 (.inr e1)
  rw [e0, e1] at this
  cases this


/-! ## Any reduct (`VSteps`): the relation gap closed by standardization

On open pure-`S` terms (`PureSBasics.Open.VTerm`, no `K`, `I`), any-position reduction `VSteps` is
standardized: every reduction is head steps (`Horizon.HSteps`) followed by internal parallel steps (`VParIs`),
which keep the head (`vsteps_split`, Takahashi's proof, as `Weak.standardization` for closed `Term`, redone here
because `Term` has no variables).  So a reduct headed by a variable `x c` is preceded by a head-run term headed by
`x c` (`hv_head`), and through `RoutingLaw.emb` the head run is `trun` (`hsteps_trun`, `any_head_trun`).  Hence
`tape_never_head_any`, `no_branch_any`, `no_branch_spec_any`: the results above hold for any reduct, for pure-`S`
`P` (and tapes) without `x 3`. -/

section AnyReduct
open PureSBasics.Open
open Horizon (HStep HSteps hv)
open RoutingLaw (emb)

local infixl:70 " ∙ " => VTerm.app

theorem hsteps_trans {t u w : VTerm} (h₁ : HSteps t u) (h₂ : HSteps u w) : HSteps t w := by
  induction h₁ with
  | refl => exact h₂
  | step s _ ih => exact .step s (ih h₂)

theorem hsteps_left {f f' : VTerm} (a : VTerm) (h : HSteps f f') : HSteps (f ∙ a) (f' ∙ a) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step (.left a s) ih

/-- Parallel `S`-reduction on open pure-`S` terms (any set of redexes at once). -/
inductive VPar : VTerm → VTerm → Prop
  | S : VPar .S .S
  | var (n : Nat) : VPar (.var n) (.var n)
  | app {f f' a a' : VTerm} : VPar f f' → VPar a a' → VPar (f ∙ a) (f' ∙ a')
  | S3 {f f' g g' a a' : VTerm} : VPar f f' → VPar g g' → VPar a a' →
      VPar (.S ∙ f ∙ g ∙ a) (f' ∙ a' ∙ (g' ∙ a'))

theorem VPar.refl : ∀ t : VTerm, VPar t t
  | .S => .S
  | .var n => .var n
  | .app f a => .app (VPar.refl f) (VPar.refl a)

theorem vstep_vpar {t u : VTerm} (h : VStep t u) : VPar t u := by
  induction h with
  | S f g a => exact .S3 (.refl f) (.refl g) (.refl a)
  | left a _ ih => exact .app ih (.refl a)
  | right f _ ih => exact .app (.refl f) ih

/-- An internal parallel step: nothing on the spine is contracted, only the arguments reduce. -/
inductive VParI : VTerm → VTerm → Prop
  | S : VParI .S .S
  | var (n : Nat) : VParI (.var n) (.var n)
  | app {f f' a a' : VTerm} : VParI f f' → VPar a a' → VParI (f ∙ a) (f' ∙ a')

theorem VParI.vpar {t u : VTerm} (h : VParI t u) : VPar t u := by
  induction h with
  | S => exact .S
  | var n => exact .var n
  | app _ ha ih => exact .app ih ha

/-- An internal step keeps the head. -/
theorem VParI.hv_eq {t u : VTerm} (h : VParI t u) : hv t = hv u := by
  induction h with
  | S => rfl
  | var _ => rfl
  | app _ _ ih => exact ih

/-- A parallel step is head steps followed by an internal parallel step. -/
theorem vpar_split {t u : VTerm} (h : VPar t u) : ∃ t', HSteps t t' ∧ VParI t' u := by
  induction h with
  | S => exact ⟨_, .refl _, .S⟩
  | var n => exact ⟨_, .refl _, .var n⟩
  | @app f f' a a' _ ha ihf _ =>
    obtain ⟨f1, h1, h2⟩ := ihf
    exact ⟨f1 ∙ a, hsteps_left a h1, .app h2 ha⟩
  | @S3 f f' g g' a a' _ hg ha ihf _ _ =>
    obtain ⟨f1, h1, h2⟩ := ihf
    exact ⟨f1 ∙ a ∙ (g ∙ a), .step (.S f g a) (hsteps_left (g ∙ a) (hsteps_left a h1)),
      .app (.app h2 ha) (.app hg ha)⟩

/-- An internal parallel step commutes with a head step. -/
theorem vparI_step {u w : VTerm} (hs : HStep u w) :
    ∀ {t : VTerm}, VParI t u → ∃ w', HStep t w' ∧ VPar w' w := by
  induction hs with
  | S f g a =>
    intro t hi
    cases hi with
    | app h1 ha =>
      cases h1 with
      | app h2 hg =>
        cases h2 with
        | app h3 hf =>
          cases h3
          exact ⟨_, .S _ _ _, .app (.app hf ha) (.app hg ha)⟩
  | left a _ ih =>
    intro t hi
    cases hi with
    | app hf ha =>
      obtain ⟨w0, h0, h0'⟩ := ih hf
      exact ⟨_, .left _ h0, .app h0' ha⟩

theorem vpar_steps {u w : VTerm} (hs : HSteps u w) :
    ∀ {t : VTerm}, VPar t u → ∃ w', HSteps t w' ∧ VPar w' w := by
  induction hs with
  | refl _ => exact fun hp => ⟨_, .refl _, hp⟩
  | step h _ ih =>
    intro t hp
    obtain ⟨t1, h1, h1'⟩ := vpar_split hp
    obtain ⟨w0, h0, h0'⟩ := vparI_step h h1'
    obtain ⟨w', hw, hw'⟩ := ih h0'
    exact ⟨w', hsteps_trans h1 (.step h0 hw), hw'⟩

/-- Zero or more internal parallel steps. -/
inductive VParIs : VTerm → VTerm → Prop
  | refl (t : VTerm) : VParIs t t
  | step {t t' u : VTerm} (h : VParI t t') (hs : VParIs t' u) : VParIs t u

theorem VParIs.hv_eq {t u : VTerm} (h : VParIs t u) : hv t = hv u := by
  induction h with
  | refl => rfl
  | step s _ ih => exact s.hv_eq.trans ih

/-- **Standardization (open pure-`S`).**  Any reduction is head steps followed by internal parallel steps. -/
theorem vsteps_split {t v : VTerm} (h : VSteps t v) : ∃ t', HSteps t t' ∧ VParIs t' v := by
  induction h with
  | refl t => exact ⟨t, .refl t, .refl t⟩
  | step s _ ih =>
    obtain ⟨t1, h1, h1'⟩ := ih
    obtain ⟨w, hw, hw'⟩ := vpar_steps h1 (vstep_vpar s)
    obtain ⟨w0, h0, h0'⟩ := vpar_split hw'
    exact ⟨w0, hsteps_trans hw h0, .step h0' h1'⟩

/-- **The head variable of any reduct is reached by the head run.** -/
theorem hv_head {t u : VTerm} (h : VSteps t u) {c : Nat} (hc : hv u = some c) :
    ∃ t', HSteps t t' ∧ hv t' = some c := by
  obtain ⟨t', h1, h2⟩ := vsteps_split h
  exact ⟨t', h1, h2.hv_eq.trans hc⟩

/-! ### From `HSteps` to `trun` -/

theorem hstep_tstep {t u : VTerm} (h : HStep t u) : thdS (emb t) = true ∧ tstep (emb t) = some (emb u) := by
  induction h with
  | S f g a => exact ⟨rfl, rfl⟩
  | left a _ ih =>
    refine ⟨ih.1, ?_⟩
    show tstep (Tm.app _ _) = _
    rw [MultiCounter.tstep_app, ih.2]
    rfl

theorem hsteps_trun {t u : VTerm} (h : HSteps t u) : ∃ n, trun n (emb t) = some (emb u) := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step s _ ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨h1, h2⟩ := hstep_tstep s
    exact ⟨n + 1, by simp only [trun, h1, h2, if_true, Option.bind_some]; exact hn⟩

theorem thd_emb_of_hv : ∀ {t : VTerm} {c : Nat}, hv t = some c → thd (emb t) = .x c
  | .var n, c, h => by
    have : n = c := Option.some.inj h
    subst this; rfl
  | .app f _, _, h => thd_emb_of_hv (t := f) h
  | .S, _, h => by cases h

/-- **Any reduct to the head run.**  If some any-position reduct of `t` has head variable `x c`, the head run
`trun` from `emb t` reaches a term with head `x c`. -/
theorem any_head_trun {t u : VTerm} (h : VSteps t u) {c : Nat} (hc : hv u = some c) :
    ∃ n w, trun n (emb t) = some w ∧ thd w = .x c := by
  obtain ⟨t', h1, h2⟩ := hv_head h hc
  obtain ⟨n, hn⟩ := hsteps_trun h1
  exact ⟨n, emb t', hn, thd_emb_of_hv h2⟩

/-- **The tape never heads any reduct.**  For pure-`S` `P` without `x 3`, no any-position reduct (`VSteps`) of
`P (x 1) (x 2) (x 3)` has head `x 3` (from `tape_never_head` by `any_head_trun`). -/
theorem tape_never_head_any {P : VTerm} (hP : lf (.x 3) (emb P) = false) {u : VTerm}
    (h : VSteps (P ∙ .var 1 ∙ .var 2 ∙ .var 3) u) : hv u ≠ some 3 := fun e => by
  obtain ⟨n, w, hn, hw⟩ := any_head_trun h e
  exact tape_never_head hP hn hw

/-- **No branching, any reduct.**  For pure-`S` `P` without `x 3` and any pure-`S` tapes `T`, `T'`: if some
any-position reduct of `P C0 C1 T` and some any-position reduct of `P C0 C1 T'` (`C0 = x 1`, `C1 = x 2`) are
both headed by a continuation, it is the same continuation (from `no_branch` by `any_head_trun`). -/
theorem no_branch_any {P T T' : VTerm} (hP : lf (.x 3) (emb P) = false) {w w' : VTerm}
    (h : VSteps (P ∙ .var 1 ∙ .var 2 ∙ T) w) (hw : hv w = some 1 ∨ hv w = some 2)
    (h' : VSteps (P ∙ .var 1 ∙ .var 2 ∙ T') w') (hw' : hv w' = some 1 ∨ hv w' = some 2) :
    hv w = hv w' := by
  obtain ⟨c, hc, hc12⟩ : ∃ c, hv w = some c ∧ (Tm.x c = .x 1 ∨ Tm.x c = .x 2) := by
    rcases hw with e | e
    · exact ⟨1, e, .inl rfl⟩
    · exact ⟨2, e, .inr rfl⟩
  obtain ⟨c', hc', hc12'⟩ : ∃ c, hv w' = some c ∧ (Tm.x c = .x 1 ∨ Tm.x c = .x 2) := by
    rcases hw' with e | e
    · exact ⟨1, e, .inl rfl⟩
    · exact ⟨2, e, .inr rfl⟩
  obtain ⟨n, v, hn, hv⟩ := any_head_trun h hc
  obtain ⟨n', v', hn', hv'⟩ := any_head_trun h' hc'
  have e := no_branch hP hn (by rw [hv]; exact hc12) hn' (by rw [hv']; exact hc12')
  rw [hv, hv'] at e
  injection e with e
  rw [hc, hc', e]

/-- **The read-branch-return step cannot hold in the program-first layout, any reduct.**  `no_branch_spec` with
the head run replaced by any-position reduction: no pure-`S` `P` without `x 3` and tape builders `X_0`, `X_1`
(pure-`S`, open allowed) such that for every `R` some reduct of `P C0 C1 (X_0 R)` is headed by `C0` and some
reduct of `P C0 C1 (X_1 R)` is headed by `C1`.  Only `R := x 0` is used. -/
theorem no_branch_spec_any : ¬ ∃ (P X0 X1 : VTerm), lf (.x 3) (emb P) = false ∧ ∀ R : VTerm,
    (∃ w0, VSteps (P ∙ .var 1 ∙ .var 2 ∙ (X0 ∙ R)) w0 ∧ hv w0 = some 1) ∧
    (∃ w1, VSteps (P ∙ .var 1 ∙ .var 2 ∙ (X1 ∙ R)) w1 ∧ hv w1 = some 2) := by
  rintro ⟨P, X0, X1, hP, hs⟩
  obtain ⟨⟨w0, h0, e0⟩, ⟨w1, h1, e1⟩⟩ := hs (.var 0)
  have := no_branch_any hP h0 (.inl e0) h1 (.inr e1)
  rw [e0, e1] at this
  cases this

end AnyReduct

end TapeHead
