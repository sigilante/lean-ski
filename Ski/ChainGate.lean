import Ski.TapeHead

/-!
# ChainGate: closed continuations are dead; locality; the chain-gate and fold-cell traces

S-only head run `StallLaw.trun` (`K`, `I`, variables inert).  `chain` = `S`, `S S`, `S (S S)`, … (`FifthArg`).

PROVED.
* `closed_cont_dead`: let `P`, `C0`, `C1` be closed pure-`S` terms (`ps`), none a chain (`Cl3`).  For EVERY
  term `T` (variable, `S`, any application) and every `n`, `trun n (P C0 C1 T)` is `some w`, `w` has head `S`,
  and `targs w = F ++ [N, T]` with `F`, `N` closed pure-`S`.  So the run NEVER STOPS (stop shape: there is none),
  `T` never reaches the head, is never copied or moved.  Proof: `FifthArg`'s invariant on the generic run with
  `T = x 3` (`TapeHead.J`), plus "every leaf is `S` or `x 3`" (`sx`), then `T` substituted (`lift`).
* `closed_cont_dead_any`: any-reduct version for pure-`S` `VTerm`s (`T` may hold variables): no any-position
  reduct (`VSteps`) of `P C0 C1 T` has a variable at the head (via `TapeHead.any_head_trun`).  GAP: only the head
  statement transfers; "T is never copied" has no meaning for internal reductions (they may rewrite inside `T`).
* `locality`: what `FifthArg` gives for a NON-last position: write `P = P' p`; if `Start P' p C0 T` (`P'`, `p`,
  `C0` not chains, a leaf `T` absent from them) then for every rest `r` (e.g. `r = [C1]`, any `C1`), every term
  reached from `P' p C0 T r…` has arguments `F ++ [N, T] ++ r`: `T` is dead exactly as a last argument would be
  (`FifthArg.run_rest`).  `locality_closed`: the instance with `P'`, `p`, `C0` closed pure-`S` non-chains, `T ≠ S`,
  `C1` arbitrary.  `FifthArg` says nothing when one of the three items in front of `T` is a chain.
* Traces (kernel, `rfl`/`decide`), recorded below with their exact end terms; no construction is claimed.
  - `gate_trace`: `S (S S c) (S c) S T ↠ c T (S T) (c S (S c S) T)` in 5 steps, for ALL `c`, `T` (this is
    `FifthArg.ce_a`); `gate_stop`: with `c` a variable the run stops there.
  - `gate_after`: for `c`, `T` not chains, the run from `c T (S T) Z`, `Z = c S (S c S) T`, keeps `Z` last and
    unused: the copy of `T` inside `Z` is dead; only `T` (2nd item) and `S T` (3rd) are live.
  - `gate_D`: `c = D = S (S S S)`, `T = S p q R` (variables `x5 x6 x7`): after 10 steps
    `p R (q R) W1 W2 Z` (exact term in the statement); `R` is the first argument of `p`.
  - `fold_var`: `S x0 (S x1 R) C → x0 C (S x1 R C)`, then stops (variable head).  `fold_D`: with
    `x0 = x1 = D`, after 8 steps the head is `R` with first argument `C`: `R C (C (R C)) (S (R C) (C (R C))) …`.
NOT CLAIMED: no cell, no construction, nothing about universality.
-/

namespace ChainGate

open StallLaw (Tm trun tstep thdS ton thd targs)
open FifthArg (chain lf Inv Start start_inv step_inv last_kept run_rest)
open RoundCert (subst)
open TapeHead (sig subst_fix thd_subst J step_J lf_thd)

local infixl:100 " ⋆ " => Tm.app

/-- Closed pure-`S`. -/
def ps : Tm → Bool
  | .S => true
  | .app f a => ps f && ps a
  | _ => false

/-- Every leaf is `S` or `x 3`. -/
def sx : Tm → Bool
  | .S => true
  | .x j => j == 3
  | .app f a => sx f && sx a
  | _ => false

theorem sx_of_ps : ∀ {t : Tm}, ps t = true → sx t = true
  | .S, _ => rfl
  | .app f a, h => by
    simp only [ps, Bool.and_eq_true] at h
    simp only [sx, Bool.and_eq_true]
    exact ⟨sx_of_ps h.1, sx_of_ps h.2⟩
  | .K, h | .I, h | .x _, h => by cases h

theorem ps_of_sx : ∀ {t : Tm}, sx t = true → lf (.x 3) t = false → ps t = true
  | .S, _, _ => rfl
  | .app f a, h, hl => by
    simp only [sx, Bool.and_eq_true] at h
    have hl' : (lf (.x 3) f || lf (.x 3) a) = false := hl
    rw [Bool.or_eq_false_iff] at hl'
    simp only [ps, Bool.and_eq_true]
    exact ⟨ps_of_sx h.1 hl'.1, ps_of_sx h.2 hl'.2⟩
  | .x j, h, hl => by
    have : j = 3 := by simpa [sx] using h
    subst this; simp [lf] at hl
  | .K, h, _ | .I, h, _ => by cases h

theorem lf_ps {m : Tm} (hm : m ≠ .S) : ∀ {t : Tm}, ps t = true → lf m t = false
  | .S, _ => by simp [lf]; exact fun e => hm e.symm
  | .app f a, h => by
    simp only [ps, Bool.and_eq_true] at h
    show (lf m f || lf m a) = false
    rw [lf_ps hm h.1, lf_ps hm h.2]; rfl
  | .K, h | .I, h | .x _, h => by cases h

theorem sx_targs : ∀ {t : Tm}, sx t = true → ∀ y ∈ targs t, sx y = true
  | .app f a, h, y, hy => by
    simp only [sx, Bool.and_eq_true] at h
    rcases List.mem_append.1 hy with h1 | h1
    · exact sx_targs h.1 y h1
    · rw [List.mem_singleton.1 h1]; exact h.2
  | .S, _, _, hy | .K, _, _, hy | .I, _, _, hy | .x _, _, _, hy => by cases hy

/-- With leaves `S`, `x 3` and head not `x 3`, the head is `S`. -/
theorem head_S : ∀ {t : Tm}, sx t = true → lf (.x 3) (thd t) = false → thd t = .S
  | .S, _, _ => rfl
  | .app f _, h, hl => by
    simp only [sx, Bool.and_eq_true] at h
    exact head_S (t := f) h.1 hl
  | .x j, h, hl => by
    have : j = 3 := by simpa [sx] using h
    subst this; simp [lf, thd] at hl
  | .K, h, _ | .I, h, _ => by cases h

theorem sx_tstep : ∀ {t t' : Tm}, tstep t = some t' → sx t = true → sx t' = true
  | .app f a, t', h, hc => by
    simp only [sx, Bool.and_eq_true] at hc
    rw [MultiCounter.tstep_app] at h
    cases hf : tstep f with
    | some f' =>
      rw [hf] at h; simp only [Option.some.injEq] at h; subst h
      simp only [sx, Bool.and_eq_true]
      exact ⟨sx_tstep hf hc.1, hc.2⟩
    | none =>
      rw [hf] at h
      match f, h, hc with
      | .app (.app .S y) z, h, hc =>
        simp only [Option.some.injEq] at h; subst h
        simp_all [sx]
      | .S, h, _ | .K, h, _ | .I, h, _ | .x _, h, _ => simp at h
      | .app .S _, h, _ | .app .K _, h, _ | .app .I _, h, _ | .app (.x _) _, h, _ => simp at h
      | .app (.app .K _) _, h, _ | .app (.app .I _) _, h, _ | .app (.app (.x _) _) _, h, _ => simp at h
      | .app (.app (.app _ _) _) _, h, _ => simp at h
  | .S, _, h, _ | .K, _, h, _ | .I, _, h, _ | .x _, _, h, _ => by simp [tstep] at h

/-! ## Closed continuations: the last argument is dead and the run never stops -/

/-- The generic invariant: `TapeHead.J` for `x 3` and leaves `S`, `x 3` only. -/
def G (t : Tm) : Prop := J (.x 3) t ∧ sx t = true

theorem G_thd {t : Tm} (h : G t) : thd t = .S := head_S h.2 h.1.2

theorem G_thdS {t : Tm} (h : G t) : thdS t = true := by
  rw [TapeHead.thdS_thd, G_thd h]; rfl

theorem G_ne {t : Tm} (h : G t) : thd t ≠ .x 3 := by rw [G_thd h]; intro e; cases e

theorem G_step {t t' : Tm} (h1 : tstep t = some t') (h : G t) : G t' :=
  ⟨step_J (G_thdS h) h1 h.1, sx_tstep h1 h.2⟩

/-- Under `G` every run length succeeds and keeps `G`. -/
theorem G_run : ∀ (n : Nat) {t : Tm}, G t → ∃ u, trun n t = some u ∧ G u
  | 0, t, h => ⟨t, rfl, h⟩
  | n + 1, t, h => by
    obtain ⟨t₁, h1⟩ := FifthArg.inv_step h.1.1 (G_thdS h)
    obtain ⟨u, hu, hg⟩ := G_run n (G_step h1 h)
    exact ⟨u, by simp only [trun, G_thdS h, h1, if_true, Option.bind_some]; exact hu, hg⟩

/-- A `G` run lifts to every instance `x 3 ↦ T`. -/
theorem lift (T : Tm) : ∀ {n : Nat} {t u : Tm}, G t → trun n t = some u →
    trun n (subst (sig T) t) = some (subst (sig T) u)
  | 0, t, u, _, h => by
    simp only [trun, Option.some.injEq] at h ⊢; rw [h]
  | n + 1, t, u, hg, h => by
    have hs := G_thdS hg
    cases h1 : tstep t with
    | none => simp [trun, hs, h1] at h
    | some t₁ =>
      simp only [trun, hs, h1, if_true, Option.bind_some] at h
      have hs' : thdS (subst (sig T) t) = true := by
        rw [TapeHead.thdS_thd, thd_subst T t (G_ne hg), ← TapeHead.thdS_thd]; exact hs
      simp only [trun, hs', if_true, MultiCounter.tstep_subst (sig T) hs, h1, Option.map_some,
        Option.bind_some]
      exact lift T (G_step h1 hg) h

theorem targs_subst (T : Tm) : ∀ t : Tm, thd t ≠ .x 3 →
    targs (subst (sig T) t) = (targs t).map (subst (sig T))
  | .S, _ | .K, _ | .I, _ => rfl
  | .x i, hd => by
    have hi : i ≠ 3 := fun e => hd (by rw [e]; rfl)
    simp [subst, sig, hi, targs]
  | .app f a, hd => by
    show targs (subst (sig T) f) ++ [subst (sig T) a] = (targs f ++ [a]).map _
    rw [targs_subst T f hd, List.map_append]; rfl

/-- `P`, `C0`, `C1` closed pure-`S`, none a chain. -/
structure Cl3 (P C0 C1 : Tm) : Prop where
  pP : ps P = true
  p0 : ps C0 = true
  p1 : ps C1 = true
  cP : chain P = false
  c0 : chain C0 = false
  c1 : chain C1 = false

theorem x3_ne_S : (Tm.x 3) ≠ .S := by intro e; cases e

theorem G_start {P C0 C1 : Tm} (h : Cl3 P C0 C1) : G (P ⋆ C0 ⋆ C1 ⋆ .x 3) := by
  have hst : Start P C0 C1 (.x 3) :=
    ⟨lf_ps x3_ne_S h.pP, lf_ps x3_ne_S h.p0, lf_ps x3_ne_S h.p1, h.cP, h.c0, h.c1⟩
  refine ⟨⟨start_inv hst, lf_thd _ P (lf_ps x3_ne_S h.pP)⟩, ?_⟩
  simp only [sx, Bool.and_eq_true, sx_of_ps h.pP, sx_of_ps h.p0, sx_of_ps h.p1]
  decide

/-- **Closed continuations are dead.**  `P`, `C0`, `C1` closed pure-`S` non-chains, `T` ANY term: every run
length succeeds (the run never stops), the head is always `S`, and the arguments are `F ++ [N, T]` with `F`, `N`
closed pure-`S`: `T` is never at the head, never copied, never moved. -/
theorem closed_cont_dead {P C0 C1 : Tm} (h : Cl3 P C0 C1) (T : Tm) (n : Nat) :
    ∃ w, trun n (P ⋆ C0 ⋆ C1 ⋆ T) = some w ∧ thd w = .S ∧
      ∃ F N, targs w = F ++ [N, T] ∧ (∀ y ∈ F, ps y = true) ∧ ps N = true := by
  have hg0 := G_start h
  obtain ⟨u, hu, hg⟩ := G_run n hg0
  have hl := lift T hg0 hu
  have e0 : subst (sig T) (P ⋆ C0 ⋆ C1 ⋆ .x 3) = P ⋆ C0 ⋆ C1 ⋆ T := by
    show Tm.app (.app (.app (subst (sig T) P) (subst (sig T) C0)) (subst (sig T) C1)) (sig T 3) = _
    rw [subst_fix T P (lf_ps x3_ne_S h.pP), subst_fix T C0 (lf_ps x3_ne_S h.p0),
      subst_fix T C1 (lf_ps x3_ne_S h.p1)]; rfl
  rw [e0] at hl
  refine ⟨_, hl, by rw [thd_subst T u (G_ne hg)]; exact G_thd hg, ?_⟩
  obtain ⟨F, N, e, hF, hN, _, _⟩ := hg.1.1
  have hsx := sx_targs hg.2
  rw [e] at hsx
  have pF : ∀ y ∈ F, ps y = true := fun y hy => ps_of_sx (hsx y (by simp [hy])) (hF y hy)
  have pN : ps N = true := ps_of_sx (hsx N (by simp)) hN
  have fix : ∀ y, ps y = true → subst (sig T) y = y := fun y hy => subst_fix T y (lf_ps x3_ne_S hy)
  refine ⟨F.map (subst (sig T)), subst (sig T) N, ?_, ?_, by rw [fix N pN]; exact pN⟩
  · rw [targs_subst T u (G_ne hg), e, List.map_append]; rfl
  · intro y hy
    obtain ⟨y0, hy0, rfl⟩ := List.mem_map.1 hy
    rw [fix y0 (pF y0 hy0)]; exact pF y0 hy0

/-- The run from `P C0 C1 T` never stops (`trun` never returns `none`). -/
theorem never_stops {P C0 C1 : Tm} (h : Cl3 P C0 C1) (T : Tm) (n : Nat) :
    trun n (P ⋆ C0 ⋆ C1 ⋆ T) ≠ none := by
  obtain ⟨w, hw, _⟩ := closed_cont_dead h T n
  rw [hw]; intro e; cases e

/-! ## Any reduct (pure-`S` with variables) -/

section AnyReduct
open PureSBasics.Open
open Horizon (hv)
open RoutingLaw (emb)

local infixl:70 " ∙ " => VTerm.app

/-- **Closed continuations, any reduct.**  `P`, `C0`, `C1` closed pure-`S` non-chains, `T` any pure-`S` term
with variables: no any-position reduct of `P C0 C1 T` has a variable at the head. -/
theorem closed_cont_dead_any {P C0 C1 : VTerm} (h : Cl3 (emb P) (emb C0) (emb C1)) (T : VTerm) {u : VTerm}
    (hr : VSteps (P ∙ C0 ∙ C1 ∙ T) u) : hv u = none := by
  cases hc : hv u with
  | none => rfl
  | some c =>
    obtain ⟨n, w, hn, hw⟩ := TapeHead.any_head_trun hr hc
    obtain ⟨w', hw', hS, _⟩ := closed_cont_dead h (emb T) n
    have e : emb (P ∙ C0 ∙ C1 ∙ T) = emb P ⋆ emb C0 ⋆ emb C1 ⋆ emb T := rfl
    rw [e, hw'] at hn
    obtain rfl := Option.some.inj hn
    rw [hS] at hw; cases hw

end AnyReduct

/-! ## Locality: a non-last argument -/

/-- **Locality** (`FifthArg.run_rest` + `last_kept`): if `P'`, `p`, `C0` are not chains and the leaf `T` occurs in
none of them, then `T` is dead in `P' p C0 T r…` for every rest `r`: arguments `F ++ [N, T] ++ r`. -/
theorem locality {P' p C0 T : Tm} (hst : Start P' p C0 T) (r : List Tm) {n : Nat} {w : Tm}
    (h : trun n (ton (P' ⋆ p ⋆ C0 ⋆ T) r) = some w) :
    ∃ F N, targs w = F ++ [N, T] ++ r ∧ (∀ y ∈ F, lf T y = false) ∧ lf T N = false := by
  obtain ⟨u₀, h0, rfl⟩ := run_rest r (start_inv hst) h
  obtain ⟨F, N, e, hF, hN⟩ := last_kept hst h0
  exact ⟨F, N, by rw [StallLaw.targs_ton, e], hF, hN⟩

/-- **Locality, closed.**  `P = P' p` and `C0` closed pure-`S`, `P'`, `p`, `C0` not chains, `T ≠ S` any term,
`C1` ANY term: in `P C0 T C1` the third argument `T` is dead (arguments `F ++ [N, T, C1]`). -/
theorem locality_closed {P' p C0 : Tm} (pP : ps P' = true) (pp : ps p = true) (p0 : ps C0 = true)
    (cP : chain P' = false) (cp : chain p = false) (c0 : chain C0 = false) {T : Tm} (hT : T ≠ .S)
    (C1 : Tm) {n : Nat} {w : Tm} (h : trun n (P' ⋆ p ⋆ C0 ⋆ T ⋆ C1) = some w) :
    ∃ F N, targs w = F ++ [N, T, C1] ∧ (∀ y ∈ F, lf T y = false) ∧ lf T N = false := by
  obtain ⟨F, N, e, hF, hN⟩ := locality ⟨lf_ps hT pP, lf_ps hT pp, lf_ps hT p0, cP, cp, c0⟩ [C1] h
  exact ⟨F, N, by rw [e]; simp, hF, hN⟩

/-! ## The chain gate (traces) -/

/-- `D = S (S S S)`: `D a b ↠ b (a b) (S b (a b))` in 3 steps. -/
def D : Tm := .S ⋆ (.S ⋆ .S ⋆ .S)

/-- The gate `S (S S c) (S c) S T`. -/
def gate (c T : Tm) : Tm := .S ⋆ (.S ⋆ .S ⋆ c) ⋆ (.S ⋆ c) ⋆ .S ⋆ T

/-- **The gate trace**, for ALL `c`, `T` (`FifthArg.ce_a`): 5 steps. -/
theorem gate_trace (c T : Tm) :
    trun 5 (gate c T) = some (c ⋆ T ⋆ (.S ⋆ T) ⋆ (c ⋆ .S ⋆ (.S ⋆ c ⋆ .S) ⋆ T)) := rfl

/-- With `c` a variable the run stops there. -/
theorem gate_stop (T : Tm) : trun 6 (gate (.x 1) T) = none := rfl

theorem lf_app (f a : Tm) : ∀ t : Tm, lf (f ⋆ a) t = false
  | .app g b => by
    show (lf _ g || lf _ b) = false
    rw [lf_app f a g, lf_app f a b]; rfl
  | .S | .K | .I | .x _ => by simp [lf]

/-- **After the gate** (`c`, `T` not chains): the remainder `Z = c S (S c S) T` stays last and is never used, so
the copy of `T` inside `Z` is dead. -/
theorem gate_after {c T : Tm} (hc : chain c = false) (hT : chain T = false) {n : Nat} {w : Tm}
    (h : trun n (c ⋆ T ⋆ (.S ⋆ T) ⋆ (c ⋆ .S ⋆ (.S ⋆ c ⋆ .S) ⋆ T)) = some w) :
    ∃ F N, targs w = F ++ [N, c ⋆ .S ⋆ (.S ⋆ c ⋆ .S) ⋆ T] := by
  obtain ⟨F, N, e, _, _⟩ := last_kept (f := c) (su := T) (a := .S ⋆ T)
    ⟨lf_app _ _ c, lf_app _ _ T, lf_app _ _ _, hc, hT, hT⟩ h
  exact ⟨F, N, e⟩

/-- The tape `T = S p q R` (`p = x 5`, `q = x 6`, `R = x 7`). -/
def Tp : Tm := .S ⋆ .x 5 ⋆ .x 6 ⋆ .x 7

/-- **Closed gate `c = D`, tape `S p q R`**: after 10 steps the head is `p` with `R` its first argument:
`p R (q R) W1 W2 Z`, `W1 = S (S T) (T (S T))`, `W2 = T (S T) W1`, `Z = D S (S D S) T`; then the run stops. -/
theorem gate_D : trun 10 (gate D Tp) = some (.x 5 ⋆ .x 7 ⋆ (.x 6 ⋆ .x 7)
      ⋆ (.S ⋆ (.S ⋆ Tp) ⋆ (Tp ⋆ (.S ⋆ Tp)))
      ⋆ (Tp ⋆ (.S ⋆ Tp) ⋆ (.S ⋆ (.S ⋆ Tp) ⋆ (Tp ⋆ (.S ⋆ Tp))))
      ⋆ (D ⋆ .S ⋆ (.S ⋆ D ⋆ .S) ⋆ Tp)) ∧
    trun 11 (gate D Tp) = none := ⟨rfl, rfl⟩

/-! ## The fold cell `X_a R = S x_a R` (traces) -/

/-- With `x0` a variable: one step, then the run stops at `x0`. -/
theorem fold_var : trun 1 (.S ⋆ .x 0 ⋆ (.S ⋆ .x 1 ⋆ .x 7) ⋆ .x 2) =
      some (.x 0 ⋆ .x 2 ⋆ (.S ⋆ .x 1 ⋆ .x 7 ⋆ .x 2)) ∧
    trun 2 (.S ⋆ .x 0 ⋆ (.S ⋆ .x 1 ⋆ .x 7) ⋆ .x 2) = none := ⟨rfl, rfl⟩

/-- **`x0 = x1 = D`**, for ALL `R`, `C`: after 8 steps the head is `R` with first argument `C`:
`R C (C (R C)) (S (R C) (C (R C))) (C Y) (S Y (C Y))`, `Y = S D R C`. -/
theorem fold_D (R C : Tm) : trun 8 (.S ⋆ D ⋆ (.S ⋆ D ⋆ R) ⋆ C) =
    some (R ⋆ C ⋆ (C ⋆ (R ⋆ C)) ⋆ (.S ⋆ (R ⋆ C) ⋆ (C ⋆ (R ⋆ C)))
      ⋆ (C ⋆ (.S ⋆ D ⋆ R ⋆ C)) ⋆ (.S ⋆ (.S ⋆ D ⋆ R ⋆ C) ⋆ (C ⋆ (.S ⋆ D ⋆ R ⋆ C)))) := rfl

end ChainGate
