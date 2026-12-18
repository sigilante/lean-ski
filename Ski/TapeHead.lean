import Ski.WrapRest
import Ski.FifthArg

/-!
# TapeHead: the last of three arguments never reaches the head first (Goal M, step 1: obstruction)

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

end TapeHead
