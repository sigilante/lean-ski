import Ski.OrbitNestS
import Ski.NoDec
open Term

/-!
# KControl: the obstruction laws restated for head reduction with the rules of K and I ("Step 0, control")

The obstruction laws of `OrbitCouple`, `OrbitNestS`, `TwinLaw`, `NoDec` are about the open head run
`StallLaw.trun`, which contracts with the rule of `S` only (`K`, `I` are inert constants there).  Here each law is
restated for `krun`, the head run with the rules `S a b c → a c (b c)`, `K a b → a`, `I a → a` (leftmost redex
only; stuck on a variable head and on an under-applied combinator; arguments are never reduced).  For each law
the module records SURVIVES (a theorem about `krun`; by `krun_of_trun` it implies the `S`-only law) or FAILS (a
kernel-checked witness that satisfies every hypothesis of the original law).  No search: every witness is one
hand-made term, checked by `rfl` or `decide`.

EMBEDDING.  `kstep_of_tstep`, `krun_of_trun`: an `S`-only head run is a `krun` of the same length.
`trun_ne_of_krun_ne`: "no `krun`" gives "no `trun`".

THE EIGHT LAWS.
1. `OrbitCouple.frozen_arg1`: SURVIVES.  `frozen_arg1_K` (same hypotheses; `y` may contain `K`, `I`, variables).
   `Good` is kept by all three rules when the node is variable-headed (`good_kstep`, `good_krun`).
2. `NoDec.no_dec` (S40): FAILS.  `no_dec_fails_K`, exact run `dec_run_K`: for the closed
   `tDec = S (K (S (S I (K S)))) K`, `krun 10 (tDec Z e) = Z (N (K Z e)) (c (K Z e) (N (K Z e))) (K S e (K Z e))`:
   `Z` at the head with an `N`-headed first argument, after 10 steps.
3. `OrbitNestS.baton_law`: THE PREDICTED WITNESS DOES NOT EXIST; the law as stated fails; the one witness
   found uses the degenerate (identity) inner context and `ibase = I`; whether it fails with a non-degenerate
   inner context is open (see SCOPE).
   * SURVIVES for the named templates.  `try_no_frame_K` (`h P (g Y)`), `try_no_frame'_K` (`h (g Y) P`): outer
     context `S y [·]`, every closed `y` (with `K`, `I`), every inner context, bases, `ifr`, `ifpush`: no `krun`
     frame.  They are instances of `flip_law_K`: unit `g a` with `a` free of `g`, `h`, `P`; if in the frame end's
     template some unit `g a` is the argument of a function that contains `P`, there is no frame.  Reason
     (`W`, `w_kstep`): a head step never moves an argument across what stands before it, so the peeled unit `g' a`
     is only ever an argument of `P`-free functions.  In particular no closed `y`, `ibase` give
     `ibase P (S y g' Y) ↠ P (M P) (g' Y)`.
   * FAILS as stated (hypotheses of `baton_law` verbatim): `baton_law_fails_K`, certificate `cBatonK`: template
     `h (g Y P)`, `y = K (S I)`, `ibase = I`, inner context the IDENTITY context `[·]` (`ictx = x 0`, not
     non-degenerate), `ifpush = []`, 5 steps: `I (S y g' Y P) →⁵ P (g' Y P)`.  With this inner context the frame end
     does not grow `P`; the witness refutes the letter of the law, not the nesting obstruction.
   * The sub-lemma `noReturn_baton` FAILS: `noReturn_baton_fails_K`, `y = K (K I)`: `S y g' Y P →⁴ P`.
4. `OrbitNestS.bare_law`: SURVIVES (prediction was FAILS).  `bare_law_K`, `bare_law_top_K`, same hypotheses: the
   same invariant `W`, with "closed" in place of "`P`-free".
5. `OrbitNestS.bareg_law`: SURVIVES.  `arg0_kstep`, `arg0_krun`, `bareg_law_K`.
6. `OrbitNestS.reentryM_law`: SURVIVES.  `good_or_fire_K`, `run_good_or_fire_K`, `NoReturnK`, `unit_law_K`,
   `ga_law_K`, `stuck_prefix_K`, `noReturn_reentry_K`, `noReturn_M_K`, `reentryM_law_K`; also `noReturn_E_K`,
   `reentryE_law_K`.
7. `TwinLaw.order_law`: SURVIVES.  `ord_kstep`, `ord_krun`, `order_law_K` (a `K` step only removes occurrences).
8. `OrbitNestS.lastOcc_trun`: FAILS.  `lastOcc_fails_K`: `K (x0 x1) x0 → x0 x1` in one step, the order of last
   occurrences goes from `[1, 0]` to `[0, 1]` (both variables survive); `lastOcc_drop_K`: `K x0 x1 → x0`, from
   `[0, 1]` to `[0]`.  The `I` rule keeps the order (`lastOcc_I`).

SCOPE / NOT CLAIMED.
* A FAILS item says only that the stated law is false for SKI head reduction, by the one witness given.  It says
  nothing about pure `S`, where the original law stands, and it does not construct a counter, a nested
  certificate or a decrement.
* A SURVIVES item is the law with `krun` in place of `trun`, same hypotheses, nothing more.  Such a law does not
  use that the only rule is that of `S`; it uses that reduction is at the head.
* Item 3: whether `baton_law` restated for `krun` holds when the inner context is non-degenerate
  (`OrbitImage.NonDeg`) is NOT decided here: `flip_law_K` covers the templates in which a unit is the argument of
  a `P`-carrying function of the frame end (packaged for `h P (g Y)` and `h (g Y) P` only; a template with head
  `h` and a unit among its spine arguments has that shape, not packaged); for templates such as `h (g Y P)`, where the unit is itself applied, there is only the degenerate
  witness, and no law.
* Only the laws listed are controlled.  `two_items`, `frozen_args`, the count law, `no_wrap_reach` and the other
  lemmas of the four modules are not restated.  `kstep` is weak head reduction; nothing is said about reduction
  inside arguments, about normal forms, or about universality in either direction.
-/

namespace OrbitImage.KControl
open StallLaw (Tm cl trun tstep thdS ton thd thd_ton targs targs_ton)
open RoundCert (subst fill)
open OrbitImage.VarLaw (occ occ_app occ_cl occ_subst)
open OrbitImage.OrbitCouple (Good good_app_inv good_var good_ton good_strip tvh thdS_ton occ_of_closed
  ton_append trun_ton)
open OrbitNest (NCert check sub4)
open OrbitImage.OrbitNestS (frameSub endSub frameSub_free good_subst fn0 fn0_of_good fn0_ton fn0_subst_of_good
  fn0_app fn0_app_false fn0_false_of_occ occ0_subst occ_of_thd thd_subst occ3_subst_frame Mt Et runE x0_ne_x3
  bad bad_app bad_ton bad_endSub subst_closed arg0 arg0_inv arg0_mk arg0_subst arg0_ton arg0_false_of_occ
  leaves keepLast lastOcc cTry cTry')

/-! ## The head step with the rules of `S`, `K`, `I` -/

/-- Head contraction with the rules of `S`, `K` and `I`. -/
def kstep : Tm → Option Tm
  | .app f a =>
    match kstep f with
    | some f' => some (.app f' a)
    | none =>
      match f with
      | .app (.app .S y) z => some (.app (.app y a) (.app z a))
      | .app .K y => some y
      | .I => some a
      | _ => none
  | _ => none

/-- The head run with `n` steps (`S`, `K`, `I` rules). -/
def krun : Nat → Tm → Option Tm
  | 0, t => some t
  | n + 1, t => (kstep t).bind (krun n)

theorem kstep_app (f a : Tm) : kstep (.app f a) =
    (match kstep f with
      | some f' => some (.app f' a)
      | none =>
        match f with
        | .app (.app .S y) z => some (.app (.app y a) (.app z a))
        | .app .K y => some y
        | .I => some a
        | _ => none) := by
  rfl

/-- The four ways a head step of an application arises. -/
theorem kstep_cases {f a t' : Tm} (h : kstep (.app f a) = some t') :
    (∃ f', kstep f = some f' ∧ t' = .app f' a) ∨
    (∃ y z, f = .app (.app .S y) z ∧ t' = .app (.app y a) (.app z a)) ∨
    (∃ y, f = .app .K y ∧ t' = y) ∨ (f = .I ∧ t' = a) := by
  rw [kstep_app] at h
  cases hf : kstep f with
  | some f' =>
    rw [hf] at h; simp only [Option.some.injEq] at h
    exact Or.inl ⟨f', rfl, h.symm⟩
  | none =>
    rw [hf] at h
    match f, h with
    | .app (.app .S y) z, h =>
      simp only [Option.some.injEq] at h
      exact Or.inr (Or.inl ⟨y, z, rfl, h.symm⟩)
    | .app .K y, h =>
      simp only [Option.some.injEq] at h
      exact Or.inr (Or.inr (Or.inl ⟨y, rfl, h.symm⟩))
    | .I, h =>
      simp only [Option.some.injEq] at h
      exact Or.inr (Or.inr (Or.inr ⟨rfl, h.symm⟩))
    | .S, h | .K, h | .x _, h => simp at h
    | .app .S _, h | .app .I _, h | .app (.x _) _, h => simp at h
    | .app (.app .K _) _, h | .app (.app .I _) _, h | .app (.app (.x _) _) _, h => simp at h
    | .app (.app (.app _ _) _) _, h => simp at h

theorem kstep_Sy (y : Tm) : kstep (.app .S y) = none := rfl

/-- A term that steps does not have a variable at the head. -/
theorem tvh_kstep : ∀ {t t' : Tm}, kstep t = some t' → tvh t = false
  | .app f a, t', h => by
    rcases kstep_cases h with ⟨f', hf, _⟩ | ⟨y, z, e, _⟩ | ⟨y, e, _⟩ | ⟨e, _⟩
    · exact tvh_kstep (t := f) hf
    · rw [e]; rfl
    · rw [e]; rfl
    · rw [e]; rfl
  | .S, _, _ | .K, _, _ | .I, _, _ => rfl
  | .x _, _, h => by simp [kstep] at h

/-- A variable-headed term is stuck. -/
theorem kstep_none_of_tvh {t : Tm} (h : tvh t = true) : kstep t = none := by
  cases hk : kstep t with
  | none => rfl
  | some t' => rw [tvh_kstep hk] at h; cases h

theorem tvh_ton : ∀ (l : List Tm) (t : Tm), tvh (ton t l) = tvh t
  | [], _ => rfl
  | a :: l, t => (tvh_ton l (.app t a)).trans rfl

theorem tvh_of_thd {i : Nat} : ∀ {t : Tm}, thd t = .x i → tvh t = true
  | .x _, _ => rfl
  | .app f _, h => tvh_of_thd (t := f) h
  | .S, h | .K, h | .I, h => by cases h

/-- **Embedding, one step**: an `S`-rule head step is a head step. -/
theorem kstep_of_tstep : ∀ {t t' : Tm}, tstep t = some t' → kstep t = some t'
  | .app f a, t', h => by
    rw [MultiCounter.tstep_app] at h
    rw [kstep_app]
    cases hf : tstep f with
    | some f' =>
      rw [hf] at h
      rw [kstep_of_tstep hf]; exact h
    | none =>
      rw [hf] at h
      match f, h with
      | .app (.app .S y) z, h => exact h
      | .S, h | .K, h | .I, h | .x _, h => simp at h
      | .app .S _, h | .app .K _, h | .app .I _, h | .app (.x _) _, h => simp at h
      | .app (.app .K _) _, h | .app (.app .I _) _, h | .app (.app (.x _) _) _, h => simp at h
      | .app (.app (.app _ _) _) _, h => simp at h
  | .S, _, h | .K, _, h | .I, _, h | .x _, _, h => by simp [tstep] at h

/-- **Embedding**: an `S`-only open head run is a head run of the same length. -/
theorem krun_of_trun : ∀ {n : Nat} {t v : Tm}, trun n t = some v → krun n t = some v
  | 0, _, _, h => h
  | n + 1, t, v, h => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        show (kstep t).bind (krun n) = some v
        rw [kstep_of_tstep h1]; exact krun_of_trun h

/-- "No head run" gives "no `S`-only head run". -/
theorem trun_ne_of_krun_ne {n : Nat} {t v : Tm} (h : krun n t ≠ some v) : trun n t ≠ some v :=
  fun h' => h (krun_of_trun h')

theorem krun_zero {t v : Tm} (h : krun 0 t = some v) : t = v := by
  have h' : some t = some v := h
  injection h'

theorem krun_succ_inv {n : Nat} {t v : Tm} (h : krun (n + 1) t = some v) :
    ∃ t₁, kstep t = some t₁ ∧ krun n t₁ = some v := by
  have h' : (kstep t).bind (krun n) = some v := h
  cases h1 : kstep t with
  | none => rw [h1] at h'; cases h'
  | some t₁ => rw [h1] at h'; exact ⟨t₁, rfl, h'⟩

/-- A property kept by every head step is kept by every head run. -/
theorem krun_ind {P : Tm → Prop} (hs : ∀ {t t' : Tm}, kstep t = some t' → P t → P t') :
    ∀ {n : Nat} {t v : Tm}, krun n t = some v → P t → P v
  | 0, _, _, h, hp => by rw [← krun_zero h]; exact hp
  | n + 1, _, _, h, hp => by
    obtain ⟨t₁, h1, h2⟩ := krun_succ_inv h
    exact krun_ind hs h2 (hs h1 hp)

theorem kstep_ton {t t' : Tm} (h : kstep t = some t') : ∀ l : List Tm, kstep (ton t l) = some (ton t' l)
  | [] => h
  | a :: l => kstep_ton (t := .app t a) (t' := .app t' a) (by rw [kstep_app, h]) l

/-- A run of the prefix is a run of the prefix applied to further arguments. -/
theorem krun_ton (l : List Tm) : ∀ {m : Nat} {t v : Tm}, krun m t = some v → krun m (ton t l) = some (ton v l)
  | 0, _, _, h => by rw [← krun_zero h]; rfl
  | m + 1, t, v, h => by
    obtain ⟨t₁, h1, h2⟩ := krun_succ_inv h
    show (kstep (ton t l)).bind (krun m) = some (ton v l)
    rw [kstep_ton h1 l]; exact krun_ton l h2

/-- A head step creates nothing: a Boolean class of terms that is "some part is in it" is not entered. -/
theorem q_kstep {q : Tm → Bool} (hq : ∀ f a, q (.app f a) = (q f || q a)) :
    ∀ {t t' : Tm}, kstep t = some t' → q t = false → q t' = false
  | .app f a, t', h, h0 => by
    rcases kstep_cases h with ⟨f', hf, e⟩ | ⟨y, z, e, e'⟩ | ⟨y, e, e'⟩ | ⟨e, e'⟩
    · rw [e, hq]
      rw [hq] at h0
      have h1 : q f = false := by revert h0; cases q f <;> cases q a <;> decide
      have h2 : q a = false := by revert h0; cases q f <;> cases q a <;> decide
      rw [q_kstep hq hf h1, h2]; rfl
    · rw [e] at h0
      rw [e', hq, hq, hq]
      rw [hq, hq, hq] at h0
      revert h0
      cases q Tm.S <;> cases q y <;> cases q z <;> cases q a <;> decide
    · rw [e] at h0
      rw [e']
      rw [hq, hq] at h0
      revert h0
      cases q Tm.K <;> cases q y <;> cases q a <;> decide
    · rw [e']
      rw [hq] at h0
      revert h0
      cases q f <;> cases q a <;> decide
  | .S, _, h, _ | .K, _, h, _ | .I, _, h, _ | .x _, _, h, _ => by simp [kstep] at h

/-- One head step creates no variable. -/
theorem occ_kstep (i : Nat) {t t' : Tm} (h : kstep t = some t') (ho : occ i t' = true) : occ i t = true := by
  cases h0 : occ i t with
  | true => rfl
  | false => rw [q_kstep (q := occ i) (fun _ _ => rfl) h h0] at ho; cases ho

theorem occ_krun (i : Nat) {n : Nat} {t v : Tm} (h : krun n t = some v) (ho : occ i v = true) :
    occ i t = true := by
  cases h0 : occ i t with
  | true => rfl
  | false =>
    have := krun_ind (P := fun u => occ i u = false) (fun h1 h2 => q_kstep (fun _ _ => rfl) h1 h2) h h0
    rw [this] at ho; cases ho

/-! ## Law 1 (`OrbitCouple.frozen_arg1`): SURVIVES -/

/-- One head step keeps `Good d N`, unless the term is `N l…` (the node is at the head). -/
theorem good_or_fire_K {d : Nat} {N : Tm} :
    ∀ {t t' : Tm}, kstep t = some t' → Good d N t → Good d N t' ∨ ∃ l, t = ton N l
  | .app f a, t', h, hg => by
    rcases good_app_inv hg f a rfl with e | ⟨gf, ga⟩
    · exact Or.inr ⟨[], e⟩
    · rcases kstep_cases h with ⟨f', hf, e⟩ | ⟨y, z, e, e'⟩ | ⟨y, e, e'⟩ | ⟨e, e'⟩
      · rw [e]
        rcases good_or_fire_K hf gf with g' | ⟨l, e2⟩
        · exact Or.inl (.app g' ga)
        · refine Or.inr ⟨l ++ [a], ?_⟩
          rw [e2, ← ton_append]; rfl
      · rw [e']
        rw [e] at gf
        rcases good_app_inv gf _ _ rfl with e2 | ⟨g1, gz⟩
        · refine Or.inr ⟨[a], ?_⟩
          rw [e, e2]; rfl
        · rcases good_app_inv g1 _ _ rfl with e2 | ⟨_, gy⟩
          · refine Or.inr ⟨[z, a], ?_⟩
            rw [e, e2]; rfl
          · exact Or.inl (.app (.app gy ga) (.app gz ga))
      · rw [e']
        rw [e] at gf
        rcases good_app_inv gf _ _ rfl with e2 | ⟨_, gy⟩
        · refine Or.inr ⟨[a], ?_⟩
          rw [e, e2]; rfl
        · exact Or.inl gy
      · rw [e']; exact Or.inl ga
  | .S, _, h, _ | .K, _, h, _ | .I, _, h, _ | .x _, _, h, _ => by simp [kstep] at h

/-- One head step (`S`, `K`, `I`) keeps `Good`, when `N` is variable-headed. -/
theorem good_kstep {d : Nat} {N : Tm} (hN : tvh N = true) {t t' : Tm} (h : kstep t = some t')
    (hg : Good d N t) : Good d N t' := by
  rcases good_or_fire_K h hg with g | ⟨l, e⟩
  · exact g
  · rw [e, kstep_none_of_tvh (by rw [tvh_ton]; exact hN)] at h; cases h

/-- **A head run (`S`, `K`, `I`) keeps `Good`**, when `N` is variable-headed. -/
theorem good_krun {d : Nat} {N : Tm} (hN : tvh N = true) {m : Nat} {t v : Tm} (h : krun m t = some v)
    (hg : Good d N t) : Good d N v :=
  krun_ind (P := Good d N) (fun h1 g => good_kstep hN h1 g) h hg

/-- **Frozen first argument, with the rules of `K` and `I`** (law 1, SURVIVES).  A head run from
`S y (x d) A1 more…`, where `x d` occurs in none of `y`, `A1`, `more`, that ends at `x d A1' more'…` has
`A1' = A1`.  `y`, `A1`, `more` may contain `K`, `I` and other variables. -/
theorem frozen_arg1_K {d : Nat} {y A1 A1' : Tm} {more more' : List Tm} {L : Nat}
    (hy : occ d y = false) (h1 : occ d A1 = false) (hm : ∀ a ∈ more, occ d a = false)
    (hr : krun L (ton (.app (.app (.app .S y) (.x d)) A1) more) = some (ton (.app (.x d) A1') more')) :
    A1' = A1 := by
  have hE : thdS (ton (.app (.x d) A1') more') = false := by rw [thdS_ton]; rfl
  have hs0 : thdS (ton (.app (.app (.app .S y) (.x d)) A1) more) = true := by rw [thdS_ton]; rfl
  have s1 : kstep (ton (.app (.app (.app .S y) (.x d)) A1) more) =
      some (ton (.app (.app y A1) (.app (.x d) A1)) more) := kstep_ton rfl more
  match L, hr with
  | 0, hr =>
    rw [krun_zero hr, hE] at hs0; cases hs0
  | n + 1, hr =>
    obtain ⟨t₁, k1, k2⟩ := krun_succ_inv hr
    rw [s1] at k1
    injection k1 with k1
    rw [← k1] at k2
    have g2 : Good d (.app (.x d) A1) (ton (.app (.app y A1) (.app (.x d) A1)) more) :=
      good_ton more _ (.app (.app (.free hy) (.free h1)) .node) (fun a ha => .free (hm a ha))
    have gE := good_krun (d := d) (N := .app (.x d) A1) rfl k2 g2
    have g3 := good_strip (N := .app (.x d) A1) more' (.app (.x d) A1') (Nat.le_refl 1) gE
    rcases good_app_inv g3 _ _ rfl with e | ⟨g0, _⟩
    · injection e with _ e2
    · have e := good_var g0
      cases e

/-- The `S`-only law follows (this is `OrbitCouple.frozen_arg1` again). -/
theorem frozen_arg1_of_K {d : Nat} {y A1 A1' : Tm} {more more' : List Tm} {L : Nat}
    (hy : occ d y = false) (h1 : occ d A1 = false) (hm : ∀ a ∈ more, occ d a = false)
    (hr : trun L (ton (.app (.app (.app .S y) (.x d)) A1) more) = some (ton (.app (.x d) A1') more')) :
    A1' = A1 :=
  frozen_arg1_K hy h1 hm (krun_of_trun hr)

/-! ## Law 2 (`NoDec.no_dec`, S40): FAILS -/

/-- The closed witness `S (K (S (S I (K S)))) K`. -/
def tDec : Tm :=
  .app (.app .S (.app .K (.app .S (.app (.app .S .I) (.app .K .S))))) .K

/-- `K Z e`, a thunk for `Z`. -/
def kZe : Tm := .app (.app .K TwinLaw.Z) TwinLaw.e

/-- The exact run: `tDec Z e` reaches `Z (N (K Z e)) (c (K Z e) (N (K Z e))) (K S e (K Z e))` in 10 head steps. -/
theorem dec_run_K : krun 10 (ton tDec [TwinLaw.Z, TwinLaw.e]) =
    some (ton TwinLaw.Z [.app TwinLaw.N kZe, .app (.app TwinLaw.cc kZe) (.app TwinLaw.N kZe),
      .app (.app (.app .K .S) TwinLaw.e) kZe]) := by
  rfl

/-- **`no_dec` fails with the rules of `K` and `I`** (law 2): a closed `t` and a head run of `t Z e` that brings
`Z` to the head with an `N`-headed first argument.  All hypotheses of `NoDec.no_dec` hold with `krun` for
`trun`; its conclusion `thd w ≠ x 2` does not. -/
theorem no_dec_fails_K : ∃ (t : Tm) (m : Nat) (v w : Tm), FirstArrival.vfree t = true ∧
    krun m (ton t [TwinLaw.Z, TwinLaw.e]) = some v ∧ thd v = .x 0 ∧ (targs v)[0]? = some w ∧ thd w = .x 2 :=
  ⟨tDec, 10, _, .app TwinLaw.N kZe, rfl, dec_run_K, rfl, rfl, rfl⟩

/-! ## Laws 3 and 4: the unit as an argument (`W`), `bare_law` SURVIVES, the baton templates SURVIVE -/

/-- The invariant of the frame run, outer context `S y [·]`, unit `g a`: every `x 0` lies in an unfired unit
`S y g' a` or in a peeled unit `g' a`, and every function applied to a peeled unit is outside the class `q`
(`q = hasVar`: the function is closed; `q = occ 3`: the function is free of `P`). -/
inductive W (q : Tm → Bool) (y a : Tm) : Tm → Prop
  | free {t : Tm} : occ 0 t = false → W q y a t
  | old : W q y a (.app (.app (.app .S y) (.x 0)) a)
  | unit : W q y a (.app (.x 0) a)
  | app {f b : Tm} : W q y a f → W q y a b → (b = .app (.x 0) a → q f = false) → W q y a (.app f b)

theorem w_app_inv {q : Tm → Bool} {y a f b : Tm} (h : W q y a (.app f b)) :
    (f = .app (.app .S y) (.x 0) ∧ b = a) ∨ (f = .x 0 ∧ b = a) ∨
      (W q y a f ∧ W q y a b ∧ (b = .app (.x 0) a → q f = false)) := by
  cases h with
  | free h0 =>
    simp only [occ, Bool.or_eq_false_iff] at h0
    refine Or.inr (Or.inr ⟨.free h0.1, .free h0.2, fun e => ?_⟩)
    exfalso
    have h2 := h0.2
    rw [e] at h2
    exact Bool.noConfusion (show true = false from h2)
  | old => exact Or.inl ⟨rfl, rfl⟩
  | unit => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | app hf hb hc => exact Or.inr (Or.inr ⟨hf, hb, hc⟩)

theorem not_w_x0 {q : Tm → Bool} {y a : Tm} : ¬ W q y a (.x 0) := by
  intro h
  cases h with
  | free h0 => exact Bool.noConfusion (show true = false from h0)

/-- **One head step (`S`, `K`, `I`) keeps the invariant** (the firing of a unit included). -/
theorem w_kstep {q : Tm → Bool} (hq : ∀ f b, q (.app f b) = (q f || q b)) {y a : Tm}
    (hy0 : occ 0 y = false) (ha0 : occ 0 a = false) (hqy : q y = false) (hqa : q a = false) :
    ∀ {t t' : Tm}, kstep t = some t' → W q y a t → W q y a t'
  | .app f b, t', h, hw => by
    rcases w_app_inv hw with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨wf, wb, hc⟩
    · -- the unit fires: `S y g' a → y a (g' a)`
      rw [e1, e2] at h
      have h' : some (Tm.app (.app y a) (.app (.x 0) a)) = some t' := h
      injection h' with e
      rw [← e]
      refine .app (.free ?_) .unit (fun _ => ?_)
      · show (occ 0 y || occ 0 a) = false
        rw [hy0, ha0]; rfl
      · rw [hq, hqy, hqa]; rfl
    · rw [e1, e2] at h
      have h' : (none : Option Tm) = some t' := h
      cases h'
    · rcases kstep_cases h with ⟨f', hf, e⟩ | ⟨A, B, e, e'⟩ | ⟨A, e, e'⟩ | ⟨e, e'⟩
      · rw [e]
        exact .app (w_kstep hq hy0 ha0 hqy hqa hf wf) wb (fun eb => q_kstep hq hf (hc eb))
      · rw [e']
        rw [e] at wf hc
        rcases w_app_inv wf with ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨w1, wB, _⟩
        · cases e1
        · cases e1
        · rcases w_app_inv w1 with ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨_, wA, _⟩
          · cases e1
          · cases e1
          · have qf : b = .app (.x 0) a → q A = false ∧ q B = false := fun eb => by
              have h1 := hc eb
              rw [hq, hq] at h1
              revert h1
              cases q Tm.S <;> cases q A <;> cases q B <;> decide
            refine .app (.app wA wb (fun eb => (qf eb).1)) (.app wB wb (fun eb => (qf eb).2)) (fun eb => ?_)
            exfalso
            injection eb with e3 _
            rw [e3] at wB
            exact not_w_x0 wB
      · rw [e']
        rw [e] at wf
        rcases w_app_inv wf with ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨_, wA, _⟩
        · cases e1
        · cases e1
        · exact wA
      · rw [e']; exact wb
  | .S, _, h, _ | .K, _, h, _ | .I, _, h, _ | .x _, _, h, _ => by simp [kstep] at h

/-- A peeled unit `g' a` occurs as the argument of a function in the class `q`. -/
def badq (q : Tm → Bool) (a : Tm) : Tm → Bool
  | .app f b => (decide (b = .app (.x 0) a) && q f) || badq q a f || badq q a b
  | _ => false

theorem badq_app (q : Tm → Bool) (a f b : Tm) :
    badq q a (.app f b) = ((decide (b = .app (.x 0) a) && q f) || badq q a f || badq q a b) := rfl

theorem occ_of_badq (q : Tm → Bool) (a : Tm) : ∀ {t : Tm}, badq q a t = true → occ 0 t = true
  | .app f b, h => by
    rw [badq_app] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    show (occ 0 f || occ 0 b) = true
    rcases h with (⟨e, _⟩ | h1) | h2
    · have : occ 0 b = true := by rw [e]; rfl
      rw [this, Bool.or_true]
    · rw [occ_of_badq q a h1]; rfl
    · rw [occ_of_badq q a h2, Bool.or_true]
  | .S, h | .K, h | .I, h | .x _, h => by cases h

theorem badq_false_of_occ (q : Tm → Bool) (a : Tm) {t : Tm} (h : occ 0 t = false) : badq q a t = false := by
  cases hb : badq q a t with
  | false => rfl
  | true => rw [occ_of_badq q a hb] at h; cases h

theorem ne_unit_of_occ {t : Tm} (a : Tm) (h : occ 0 t = false) : t ≠ .app (.x 0) a := by
  intro e
  rw [e] at h
  exact Bool.noConfusion (show true = false from h)

theorem badq_app_left {q : Tm → Bool} {a f : Tm} (b : Tm) (h : badq q a f = true) :
    badq q a (.app f b) = true := by
  rw [badq_app, h, Bool.or_true, Bool.true_or]

theorem badq_ton {q : Tm → Bool} {a : Tm} : ∀ (l : List Tm) {t : Tm}, badq q a t = true →
    badq q a (ton t l) = true
  | [], _, h => h
  | b :: l, t, h => badq_ton l (t := .app t b) (badq_app_left b h)

/-- Under the invariant no peeled unit is the argument of a function in the class `q`. -/
theorem badq_of_w {q : Tm → Bool} {y a : Tm} (hy0 : occ 0 y = false) (ha0 : occ 0 a = false) {t : Tm}
    (h : W q y a t) : badq q a t = false := by
  induction h with
  | @free t h0 => exact badq_false_of_occ q a h0
  | old =>
    rw [badq_app, badq_app, badq_app, decide_eq_false (ne_unit_of_occ a ha0),
      decide_eq_false (fun e => by cases e), decide_eq_false (ne_unit_of_occ a hy0),
      badq_false_of_occ q a hy0, badq_false_of_occ q a ha0]
    rfl
  | unit =>
    rw [badq_app, decide_eq_false (ne_unit_of_occ a ha0), badq_false_of_occ q a ha0]
    rfl
  | @app f b _ _ hc ihf ihb =>
    rw [badq_app, ihf, ihb]
    by_cases eb : b = .app (.x 0) a
    · rw [decide_eq_true eb, hc eb]; rfl
    · rw [decide_eq_false eb]; rfl

theorem not_good_unit {y a : Tm} : ¬ Good 0 (.app (.app (.app .S y) (.x 0)) a) (.app (.x 0) a) := by
  intro g
  rcases good_app_inv g _ _ rfl with e | ⟨g0, _⟩
  · injection e with e1 _
    cases e1
  · have e := good_var g0
    cases e

theorem w_of_good {q : Tm → Bool} {y a t : Tm} (h : Good 0 (.app (.app (.app .S y) (.x 0)) a) t) :
    W q y a t := by
  induction h with
  | @free t h0 => exact .free h0
  | node => exact .old
  | @app f b _ gb i1 i2 => exact .app i1 i2 (fun eb => absurd (eb ▸ gb) not_good_unit)

/-- The core of laws 3 and 4.  Outer context `S y [·]`; every `g` of the template in a unit `g a`; `y` and `a`
free of `g` and outside the class `q`; the unit's argument is not changed by the frame-start substitution.  If
in the frame end's template some unit `g a` is the argument of a function in the class `q`, there is no frame
under the head run with `S`, `K`, `I`. -/
theorem w_frame {q : Tm → Bool} (hq : ∀ f b, q (.app f b) = (q f || q b)) (c : NCert) (y a : Tm)
    (hy0 : occ 0 y = false) (ha0 : occ 0 a = false) (hqy : q y = false) (hqa : q a = false)
    (hctx : fill c.octx (.x 0) = .app (.app .S y) (.x 0)) (hsa : subst (frameSub c) a = a)
    (hG : Good 0 (.app (.x 0) a) c.top) (hb : badq q a (subst (endSub c) c.top) = true) :
    krun c.ifr c.ifStart ≠ some c.ifEnd := by
  intro h
  have g0 : Good 0 (subst (frameSub c) (.app (.x 0) a)) c.ifStart :=
    good_subst (frameSub c) (frameSub_free c) hG
  have e : subst (frameSub c) (.app (.x 0) a) = .app (.app (.app .S y) (.x 0)) a := by
    show Tm.app (fill c.octx (.x 0)) (subst (frameSub c) a) = _
    rw [hctx, hsa]
  rw [e] at g0
  have w1 : W q y a c.ifEnd :=
    krun_ind (P := W q y a) (fun h1 w => w_kstep hq hy0 ha0 hqy hqa h1 w) h (w_of_good g0)
  have b1 := badq_of_w hy0 ha0 w1
  have b2 : badq q a c.ifEnd = true := badq_ton c.ifpush hb
  rw [b2] at b1; cases b1

theorem bad_eq_badq (w : Tm) : ∀ t : Tm, bad w t = badq hasVar w t
  | .app f b => by rw [bad_app, badq_app, bad_eq_badq w f, bad_eq_badq w b]
  | .S | .K | .I | .x _ => rfl

/-- **Bare-unit law, with the rules of `K` and `I`** (law 4, SURVIVES; hypotheses of `OrbitNestS.bare_law`).
Outer context `S y [·]`, every `g` of the template in a unit `g w`, `y` and `w` closed (they may contain `K`,
`I`).  If in the frame end's template the unit is an argument of a variable-carrying function, there is no inner
frame under the head run with `S`, `K`, `I`. -/
theorem bare_law_K (c : NCert) (y w : Tm) (hy : hasVar y = false) (hw : hasVar w = false)
    (hctx : fill c.octx (.x 0) = .app (.app .S y) (.x 0)) (hG : Good 0 (.app (.x 0) w) c.top)
    (hb : bad w (subst (endSub c) c.top) = true) :
    krun c.ifr c.ifStart ≠ some c.ifEnd :=
  w_frame (q := hasVar) (fun _ _ => rfl) c y w (occ_of_closed 0 hy) (occ_of_closed 0 hw) hy hw hctx
    (subst_closed _ hw) hG (by rw [← bad_eq_badq]; exact hb)

/-- `bare_law_K` stated on the template (hypotheses of `OrbitNestS.bare_law_top`). -/
theorem bare_law_top_K (c : NCert) (y w : Tm) (hy : hasVar y = false) (hw : hasVar w = false)
    (hctx : fill c.octx (.x 0) = .app (.app .S y) (.x 0)) (hG : Good 0 (.app (.x 0) w) c.top)
    (hi : hasVar (fill c.ictx (.x 3)) = true) (hb : bad w c.top = true) :
    krun c.ifr c.ifStart ≠ some c.ifEnd :=
  bare_law_K c y w hy hw hctx hG (bad_endSub c hw hi hb)

/-- The `S`-only law follows (this is `OrbitNestS.bare_law` again). -/
theorem bare_law_of_K (c : NCert) (y w : Tm) (hy : hasVar y = false) (hw : hasVar w = false)
    (hctx : fill c.octx (.x 0) = .app (.app .S y) (.x 0)) (hG : Good 0 (.app (.x 0) w) c.top)
    (hb : bad w (subst (endSub c) c.top) = true) :
    trun c.ifr c.ifStart ≠ some c.ifEnd :=
  trun_ne_of_krun_ne (bare_law_K c y w hy hw hctx hG hb)

theorem subst_id {s : Nat → Tm} : ∀ {t : Tm}, (∀ i, occ i t = true → s i = .x i) → subst s t = t
  | .x i, h => h i (decide_eq_true rfl)
  | .app f b, h => by
    show Tm.app (subst s f) (subst s b) = _
    rw [subst_id (t := f) (fun i hi => h i (occ_app.2 (Or.inl hi))),
      subst_id (t := b) (fun i hi => h i (occ_app.2 (Or.inr hi)))]
  | .S, _ | .K, _ | .I, _ => rfl

theorem subst_frame_id (c : NCert) {a : Tm} (ha0 : occ 0 a = false) (ha2 : occ 2 a = false) :
    subst (frameSub c) a = a := by
  apply subst_id
  intro i hi
  match i, hi with
  | 0, hi => rw [ha0] at hi; cases hi
  | 1, _ => rfl
  | 2, hi => rw [ha2] at hi; cases hi
  | 3, _ => rfl
  | _ + 4, _ => rfl

/-- **Flip law** (law 3, the part that SURVIVES).  Outer context `S y [·]`, `y` closed; every `g` of the
template in a unit `g a`, `a` free of `g`, `h`, `P`.  If in the frame end's template some unit `g a` is the
argument of a function that contains `P`, there is no inner frame under the head run with `S`, `K`, `I`
(whatever the head of the template, the inner context, the bases, `ifr`, `ifpush`). -/
theorem flip_law_K (c : NCert) (y a : Tm) (hy : hasVar y = false)
    (hctx : fill c.octx (.x 0) = .app (.app .S y) (.x 0))
    (ha0 : occ 0 a = false) (ha2 : occ 2 a = false) (ha3 : occ 3 a = false)
    (hG : Good 0 (.app (.x 0) a) c.top) (hb : badq (occ 3) a (subst (endSub c) c.top) = true) :
    krun c.ifr c.ifStart ≠ some c.ifEnd :=
  w_frame (q := occ 3) (fun _ _ => rfl) c y a (occ_of_closed 0 hy) ha0 (occ_of_closed 3 hy) ha3 hctx
    (subst_frame_id c ha0 ha2) hG hb

/-- **The baton template `h P (g Y)` has no frame with `K` and `I` either** (law 3): outer context `S y [·]`,
every closed `y`, whatever the inner context, the bases, `ifr` and `ifpush`. -/
theorem try_no_frame_K (c : NCert) (y : Tm) (hy : hasVar y = false)
    (hctx : fill c.octx (.x 0) = .app (.app .S y) (.x 0)) (htop : c.top = cTry.top) :
    krun c.ifr c.ifStart ≠ some c.ifEnd := by
  refine flip_law_K c y (.x 1) hy hctx rfl rfl rfl ?_ ?_
  · rw [htop]; exact .app (.free rfl) .node
  · rw [htop]
    show badq (occ 3) (.x 1) (Tm.app (.app (.x 3) (fill c.ictx (.x 3))) (.app (.x 0) (.x 1))) = true
    rw [badq_app, decide_eq_true rfl]; rfl

/-- The same for the template `h (g Y) P`. -/
theorem try_no_frame'_K (c : NCert) (y : Tm) (hy : hasVar y = false)
    (hctx : fill c.octx (.x 0) = .app (.app .S y) (.x 0)) (htop : c.top = cTry'.top) :
    krun c.ifr c.ifStart ≠ some c.ifEnd := by
  refine flip_law_K c y (.x 1) hy hctx rfl rfl rfl ?_ ?_
  · rw [htop]; exact .app (.app (.free rfl) .node) (.free rfl)
  · rw [htop]
    show badq (occ 3) (.x 1) (Tm.app (.app (.x 3) (.app (.x 0) (.x 1))) (fill c.ictx (.x 3))) = true
    refine badq_app_left _ ?_
    rw [badq_app, decide_eq_true rfl]; rfl

/-! ## Law 3 (`OrbitNestS.baton_law`) as stated: FAILS, through the identity inner context -/

/-- The witness certificate: template `h (g Y P)`, outer context `S (K (S I)) [·]`, inner base `I`, inner
context the identity context `[·]` (degenerate), no push. -/
def cBatonK : NCert where
  octx := .app (.app .S (.app .K (.app .S .I))) (.x 0)
  obase := S
  ictx := .x 0
  ibase := I
  top := .app (.x 2) (.app (.app (.x 0) (.x 1)) (.x 3))
  ib := 0
  ipush := []
  ifr := 5
  ifpush := []
  ofr := 0
  ofpush := []
  trLen := 0
  m0 := 0
  p0 := 0

/-- The frame of `cBatonK`: `I (S y g' Y P) →⁵ P (g' Y P)`, `y = K (S I)`. -/
theorem batonK_frame : krun cBatonK.ifr cBatonK.ifStart = some cBatonK.ifEnd := by
  rfl

/-- **`baton_law` as stated fails with the rules of `K` and `I`** (law 3): a certificate, a closed `y` and a
unit argument `a` that satisfy every hypothesis of `OrbitNestS.baton_law`, and a head run from the frame start to
the frame end.  The witness's inner context is the identity context (`ictx = x 0`): see the module header. -/
theorem baton_law_fails_K : ∃ (c : NCert) (y a : Tm), hasVar y = false ∧
    fill c.octx (.x 0) = .app (.app .S y) (.x 0) ∧ tvh a = true ∧ occ 0 a = false ∧ occ 2 a = false ∧
    occ 3 a = false ∧ Good 0 (.app (.x 0) a) c.top ∧ occ 0 c.top = true ∧ thd c.top = .x 2 ∧
    krun c.ifr c.ifStart = some c.ifEnd :=
  ⟨cBatonK, .app .K (.app .S .I), .x 1, rfl, rfl, rfl, rfl, rfl, rfl,
    .app (.free rfl) (.app .node (.free rfl)), rfl, rfl, batonK_frame⟩

/-! ## Law 6 (`OrbitNestS.reentryM_law`): SURVIVES; the unit law -/

/-- A head run keeps `Good d N`, or passes through `N l…` (and the end is reached from there). -/
theorem run_good_or_fire_K {d : Nat} {N : Tm} :
    ∀ {n : Nat} {t v : Tm}, krun n t = some v → Good d N t → Good d N v ∨ ∃ m l, krun m (ton N l) = some v
  | 0, _, _, h, hg => by rw [← krun_zero h]; exact Or.inl hg
  | n + 1, t, v, h, hg => by
    obtain ⟨t₁, h1, h2⟩ := krun_succ_inv h
    rcases good_or_fire_K h1 hg with g1 | ⟨l, e⟩
    · exact run_good_or_fire_K h2 g1
    · rw [e] at h
      exact Or.inr ⟨n + 1, l, h⟩

/-- From `N l…` no head run (`S`, `K`, `I`) reaches a term with head `P = x 3`. -/
def NoReturnK (N : Tm) : Prop := ∀ (m : Nat) (l : List Tm) (v : Tm), krun m (ton N l) = some v → thd v ≠ .x 3

/-- `NoReturnK` is at least as strong as `OrbitNestS.NoReturn`. -/
theorem noReturn_of_K {N : Tm} (h : NoReturnK N) : OrbitNestS.NoReturn N :=
  fun m l v hr => h m l v (krun_of_trun hr)

/-- **Unit law, with the rules of `K` and `I`** (hypotheses of `OrbitNestS.unit_law`, with `NoReturnK`). -/
theorem unit_law_K (c : NCert) (U : Tm) (hG : Good 0 U c.top) (ho : occ 0 c.top = true) (hh : thd c.top = .x 2)
    (hNx : subst (frameSub c) U ≠ .x 0) (hN0 : fn0 (subst (frameSub c) U) = false)
    (hU : fn0 (subst (endSub c) U) = true) (hR : NoReturnK (subst (frameSub c) U)) :
    krun c.ifr c.ifStart ≠ some c.ifEnd := by
  intro h
  have g0 : Good 0 (subst (frameSub c) U) c.ifStart := good_subst (frameSub c) (frameSub_free c) hG
  rcases run_good_or_fire_K h g0 with g1 | ⟨m, l, hm⟩
  · have f1 := fn0_of_good hNx hN0 g1
    have f2 : fn0 c.ifEnd = true := fn0_ton c.ifpush (fn0_subst_of_good (endSub c) hU hG ho)
    rw [f2] at f1; cases f1
  · apply hR m l _ hm
    show thd (ton (subst (endSub c) c.top) c.ifpush) = .x 3
    rw [thd_ton, thd_subst (endSub c) hh]; rfl

/-- **Unit law for units `g a`**, with the rules of `K` and `I`. -/
theorem ga_law_K (c : NCert) (a : Tm) (ha0 : occ 0 a = false) (hG : Good 0 (.app (.x 0) a) c.top)
    (ho : occ 0 c.top = true) (hh : thd c.top = .x 2)
    (hne : fill c.octx (.x 0) ≠ .x 0) (hfn : fn0 (fill c.octx (.x 0)) = false)
    (hR : NoReturnK (.app (fill c.octx (.x 0)) (subst (frameSub c) a))) :
    krun c.ifr c.ifStart ≠ some c.ifEnd := by
  refine unit_law_K c (.app (.x 0) a) hG ho hh ?_ ?_ ?_ hR
  · intro e
    have e' : Tm.app (fill c.octx (.x 0)) (subst (frameSub c) a) = Tm.x 0 := e
    cases e'
  · exact fn0_app_false hne hfn (fn0_false_of_occ (occ0_subst _ (frameSub_free c) ha0))
  · show fn0 (Tm.app (.x 0) (subst (endSub c) a)) = true
    rw [fn0_app, decide_eq_true rfl]; rfl

/-- If `u` runs to a variable-headed `v0`, every run from `u l…` either ends at a term whose head is not a
variable or ends at `v0 l…`. -/
theorem stuck_prefix_K (l : List Tm) {v0 : Tm} (hs0 : tvh v0 = true) :
    ∀ (m : Nat) {u : Tm}, krun m u = some v0 → ∀ (n : Nat) {v : Tm}, krun n (ton u l) = some v →
      tvh v = false ∨ v = ton v0 l
  | 0, u, hm, n, v, hn => by
    have eu : u = v0 := krun_zero hm
    cases n with
    | zero =>
      have ev := krun_zero hn
      rw [eu] at ev; exact Or.inr ev.symm
    | succ k =>
      obtain ⟨t₁, h1, _⟩ := krun_succ_inv hn
      rw [eu, kstep_none_of_tvh (by rw [tvh_ton]; exact hs0)] at h1
      cases h1
  | m + 1, u, hm, n, v, hn => by
    obtain ⟨u1, h1, h2⟩ := krun_succ_inv hm
    cases n with
    | zero =>
      left
      rw [← krun_zero hn, tvh_ton]; exact tvh_kstep h1
    | succ k =>
      obtain ⟨t₁, k1, k2⟩ := krun_succ_inv hn
      rw [kstep_ton h1 l] at k1
      injection k1 with k1
      rw [← k1] at k2
      exact stuck_prefix_K l hs0 m h2 k k2

/-- **Re-entry.**  If `N` is free of `P` and, for every further argument `r`, `N r` runs to a variable-headed
term whose head is not `P`, then `NoReturnK N`. -/
theorem noReturn_reentry_K {N : Tm} (h3 : occ 3 N = false)
    (hr : ∀ r, ∃ m v0, krun m (.app N r) = some v0 ∧ tvh v0 = true ∧ thd v0 ≠ .x 3) : NoReturnK N := by
  intro n l v h hd
  cases l with
  | nil =>
    have h0 : occ 3 N = true := occ_krun 3 h (occ_of_thd hd)
    rw [h3] at h0; cases h0
  | cons r l' =>
    obtain ⟨m, v0, hm, hs0, hd0⟩ := hr r
    rcases stuck_prefix_K l' hs0 m hm n h with hs | e
    · rw [tvh_of_thd hd] at hs; cases hs
    · rw [e, thd_ton] at hd; exact hd0 hd

/-- `M g' a r →³ g' a r (a (g' a) r)`: the same three `S` steps, and the end is stuck for `K` and `I` too. -/
theorem noReturn_M_K (a : Tm) (ha : occ 3 a = false) : NoReturnK (.app (.app Mt (.x 0)) a) := by
  apply noReturn_reentry_K
  · show ((occ 3 Mt || occ 3 (.x 0)) || occ 3 a) = false
    rw [ha]; rfl
  · intro r
    exact ⟨3, .app (.app (.app (.x 0) a) r) (.app (.app a (.app (.x 0) a)) r), rfl, rfl, x0_ne_x3⟩

theorem noReturn_E_K (a : Tm) (ha : occ 3 a = false) : NoReturnK (.app (.app (.app Mt Et) (.x 0)) a) := by
  apply noReturn_reentry_K
  · show ((occ 3 (.app Mt Et) || occ 3 (.x 0)) || occ 3 a) = false
    rw [ha]; rfl
  · intro r
    exact ⟨8, _, krun_of_trun (trun_ton [r] (runE a)), rfl, x0_ne_x3⟩

/-- **Re-entry law, context `M [·]`, with the rules of `K` and `I`** (law 6, SURVIVES; hypotheses of
`OrbitNestS.reentryM_law`; `a` may contain `K`, `I`). -/
theorem reentryM_law_K (c : NCert) (a : Tm) (hctx : fill c.octx (.x 0) = .app Mt (.x 0))
    (ha0 : occ 0 a = false) (ha3 : occ 3 a = false)
    (hG : Good 0 (.app (.x 0) a) c.top) (ho : occ 0 c.top = true) (hh : thd c.top = .x 2) :
    krun c.ifr c.ifStart ≠ some c.ifEnd := by
  refine ga_law_K c a ha0 hG ho hh ?_ ?_ ?_
  · rw [hctx]; intro e; cases e
  · rw [hctx]; rfl
  · rw [hctx]; exact noReturn_M_K _ (occ3_subst_frame c ha0 ha3)

/-- **Re-entry law, c21's context, with the rules of `K` and `I`** (hypotheses of `OrbitNestS.reentryE_law`). -/
theorem reentryE_law_K (c : NCert) (a : Tm) (hctx : fill c.octx (.x 0) = .app (.app Mt Et) (.x 0))
    (ha0 : occ 0 a = false) (ha3 : occ 3 a = false)
    (hG : Good 0 (.app (.x 0) a) c.top) (ho : occ 0 c.top = true) (hh : thd c.top = .x 2) :
    krun c.ifr c.ifStart ≠ some c.ifEnd := by
  refine ga_law_K c a ha0 hG ho hh ?_ ?_ ?_
  · rw [hctx]; intro e; cases e
  · rw [hctx]; rfl
  · rw [hctx]; exact noReturn_E_K _ (occ3_subst_frame c ha0 ha3)

/-- The `S`-only law follows (this is `OrbitNestS.reentryM_law` again). -/
theorem reentryM_law_of_K (c : NCert) (a : Tm) (hctx : fill c.octx (.x 0) = .app Mt (.x 0))
    (ha0 : occ 0 a = false) (ha3 : occ 3 a = false)
    (hG : Good 0 (.app (.x 0) a) c.top) (ho : occ 0 c.top = true) (hh : thd c.top = .x 2) :
    trun c.ifr c.ifStart ≠ some c.ifEnd :=
  trun_ne_of_krun_ne (reentryM_law_K c a hctx ha0 ha3 hG ho hh)

/-- **The sub-lemma `noReturn_baton` fails with the rules of `K` and `I`** (law 3): `y = K (K I)`, `a = Y`
satisfy its hypotheses, and `S y g' Y P →⁴ P`. -/
theorem noReturn_baton_fails_K : ∃ y a : Tm, hasVar y = false ∧ tvh a = true ∧ occ 3 a = false ∧
    ¬ NoReturnK (.app (.app (.app .S y) (.x 0)) a) :=
  ⟨.app .K (.app .K .I), .x 1, rfl, rfl, rfl, fun h => h 4 [.x 3] (.x 3) rfl rfl⟩

/-! ## Law 5 (`OrbitNestS.bareg_law`): SURVIVES -/

/-- **One head step (`S`, `K`, `I`) keeps `arg0 = false`.** -/
theorem arg0_kstep {y : Tm} : ∀ {t t' : Tm}, kstep t = some t' → arg0 y t = false → arg0 y t' = false
  | .app f a, t', h, hi => by
    obtain ⟨h0, h1, h2⟩ := arg0_inv hi
    rcases kstep_cases h with ⟨f', hf, e⟩ | ⟨A, B, e, e'⟩ | ⟨A, e, e'⟩ | ⟨e, e'⟩
    · rw [e]
      refine arg0_mk (fun ea => ?_) (arg0_kstep hf h1) h2
      exfalso
      rw [h0 ea, kstep_Sy] at hf
      cases hf
    · rw [e']
      rw [e] at h0 h1
      obtain ⟨_, k1, k2⟩ := arg0_inv h1
      obtain ⟨_, _, k3⟩ := arg0_inv k1
      have hz : a ≠ .x 0 := fun ea => by
        have e2 := h0 ea
        injection e2 with e1 _
        cases e1
      exact arg0_mk (fun e2 => by cases e2) (arg0_mk (fun ea => absurd ea hz) k3 h2)
        (arg0_mk (fun ea => absurd ea hz) k2 h2)
    · rw [e']
      rw [e] at h1
      exact (arg0_inv h1).2.2
    · rw [e']; exact h2
  | .S, _, h, _ | .K, _, h, _ | .I, _, h, _ | .x _, _, h, _ => by simp [kstep] at h

theorem arg0_krun {y : Tm} {n : Nat} {t v : Tm} (h : krun n t = some v) (hi : arg0 y t = false) :
    arg0 y v = false :=
  krun_ind (P := fun u => arg0 y u = false) (fun h1 h2 => arg0_kstep h1 h2) h hi

/-- **Bare-counter law, with the rules of `K` and `I`** (law 5, SURVIVES; hypotheses of
`OrbitNestS.bareg_law`).  Outer context `S y [·]`, `y` closed (it may contain `K`, `I`): a template whose frame
end has a `g` as the argument of a function other than `S y` has no inner frame. -/
theorem bareg_law_K (c : NCert) (y : Tm) (hy : hasVar y = false)
    (hctx : fill c.octx (.x 0) = .app (.app .S y) (.x 0))
    (hb : arg0 y (subst (endSub c) c.top) = true) :
    krun c.ifr c.ifStart ≠ some c.ifEnd := by
  intro h
  have hne : ∀ i, frameSub c i ≠ .x 0 := by
    intro i
    cases i with
    | zero =>
      show fill c.octx (.x 0) ≠ .x 0
      rw [hctx]; intro e; cases e
    | succ k =>
      intro e
      have := frameSub_free c (k + 1) (Nat.succ_ne_zero k)
      rw [e] at this
      exact Bool.noConfusion (show true = false from this)
  have hs : ∀ i, arg0 y (frameSub c i) = false := by
    intro i
    cases i with
    | zero =>
      show arg0 y (fill c.octx (.x 0)) = false
      rw [hctx]
      refine arg0_mk (fun _ => rfl) (arg0_mk (fun e => ?_) rfl (arg0_false_of_occ y (occ_of_closed 0 hy))) rfl
      rw [e] at hy; exact Bool.noConfusion (show true = false from hy)
    | succ k => exact arg0_false_of_occ y (frameSub_free c (k + 1) (Nat.succ_ne_zero k))
  have b1 : arg0 y c.ifEnd = false := arg0_krun h (arg0_subst (frameSub c) hne hs c.top)
  have b2 : arg0 y c.ifEnd = true := arg0_ton c.ifpush hb
  rw [b2] at b1; cases b1

/-- The `S`-only law follows (this is `OrbitNestS.bareg_law` again). -/
theorem bareg_law_of_K (c : NCert) (y : Tm) (hy : hasVar y = false)
    (hctx : fill c.octx (.x 0) = .app (.app .S y) (.x 0))
    (hb : arg0 y (subst (endSub c) c.top) = true) :
    trun c.ifr c.ifStart ≠ some c.ifEnd :=
  trun_ne_of_krun_ne (bareg_law_K c y hy hctx hb)

/-! ## Law 7 (`TwinLaw.order_law`): SURVIVES -/

theorem ord_app_inv {P Q : Nat → Bool} {u v : Tm} (h : TwinLaw.ordOK P Q (.app u v) = true) :
    TwinLaw.ordOK P Q u = true ∧ TwinLaw.ordOK P Q v = true ∧
      (TwinLaw.occ P u = true → TwinLaw.occ Q v = true → TwinLaw.occ P v = true) := by
  have h' : ((!(TwinLaw.occ Q v && !TwinLaw.occ P v) || !TwinLaw.occ P u) && TwinLaw.ordOK P Q u &&
      TwinLaw.ordOK P Q v) = true := h
  revert h'
  cases TwinLaw.occ Q v <;> cases TwinLaw.occ P v <;> cases TwinLaw.occ P u <;>
    cases TwinLaw.ordOK P Q u <;> cases TwinLaw.ordOK P Q v <;> decide

theorem ord_app_mk {P Q : Nat → Bool} {u v : Tm} (hu : TwinLaw.ordOK P Q u = true)
    (hv : TwinLaw.ordOK P Q v = true)
    (hc : TwinLaw.occ P u = true → TwinLaw.occ Q v = true → TwinLaw.occ P v = true) :
    TwinLaw.ordOK P Q (.app u v) = true := by
  show ((!(TwinLaw.occ Q v && !TwinLaw.occ P v) || !TwinLaw.occ P u) && TwinLaw.ordOK P Q u &&
      TwinLaw.ordOK P Q v) = true
  rw [hu, hv]
  revert hc
  cases TwinLaw.occ Q v <;> cases TwinLaw.occ P v <;> cases TwinLaw.occ P u <;> decide

/-- A head step (`S`, `K`, `I`) creates no occurrence of a class of variables (with `K` it may remove some). -/
theorem tocc_kstep (P : Nat → Bool) {t t' : Tm} (h : kstep t = some t') (ho : TwinLaw.occ P t' = true) :
    TwinLaw.occ P t = true := by
  cases h0 : TwinLaw.occ P t with
  | true => rfl
  | false => rw [q_kstep (q := TwinLaw.occ P) (fun _ _ => rfl) h h0] at ho; cases ho

/-- **One head step (`S`, `K`, `I`) keeps `ordOK`.** -/
theorem ord_kstep (P Q : Nat → Bool) :
    ∀ {t t' : Tm}, TwinLaw.ordOK P Q t = true → kstep t = some t' → TwinLaw.ordOK P Q t' = true
  | .app f a, t', hI, h => by
    obtain ⟨of, oa, c1⟩ := ord_app_inv hI
    rcases kstep_cases h with ⟨f', hf, e⟩ | ⟨y, z, e, e'⟩ | ⟨y, e, e'⟩ | ⟨e, e'⟩
    · rw [e]
      exact ord_app_mk (ord_kstep P Q of hf) oa (fun h1 h2 => c1 (tocc_kstep P hf h1) h2)
    · rw [e']
      rw [e] at of c1
      obtain ⟨o1, oz, c2⟩ := ord_app_inv of
      obtain ⟨_, oy, c3⟩ := ord_app_inv o1
      have c1' : (TwinLaw.occ P y || TwinLaw.occ P z) = true → TwinLaw.occ Q a = true →
          TwinLaw.occ P a = true := c1
      have c2' : TwinLaw.occ P y = true → TwinLaw.occ Q z = true → TwinLaw.occ P z = true := c2
      refine ord_app_mk (ord_app_mk oy oa ?_) (ord_app_mk oz oa ?_) ?_
      · intro h1 h2; exact c1' (by rw [h1]; rfl) h2
      · intro h1 h2; exact c1' (by rw [h1, Bool.or_true]) h2
      · show (TwinLaw.occ P y || TwinLaw.occ P a) = true → (TwinLaw.occ Q z || TwinLaw.occ Q a) = true →
          (TwinLaw.occ P z || TwinLaw.occ P a) = true
        revert c1' c2'
        cases TwinLaw.occ P y <;> cases TwinLaw.occ P z <;> cases TwinLaw.occ P a <;>
          cases TwinLaw.occ Q z <;> cases TwinLaw.occ Q a <;> decide
    · rw [e']
      rw [e] at of
      exact (ord_app_inv of).2.1
    · rw [e']; exact oa
  | .S, _, _, h | .K, _, _, h | .I, _, _, h | .x _, _, _, h => by simp [kstep] at h

theorem ord_krun (P Q : Nat → Bool) {m : Nat} {t u : Tm} (hI : TwinLaw.ordOK P Q t = true)
    (h : krun m t = some u) : TwinLaw.ordOK P Q u = true :=
  krun_ind (P := fun w => TwinLaw.ordOK P Q w = true) (fun h1 h2 => ord_kstep P Q h2 h1) h hI

/-- **The order law for `t Z e`, with the rules of `K` and `I`** (law 7, SURVIVES; hypotheses of
`TwinLaw.order_law`).  Along every head run of `t Z e` (`t` closed, with `K`, `I` active), an item that contains
`Z` but none of the passenger's variables is never preceded by an item that contains a passenger variable. -/
theorem order_law_K {t : Tm} (ht : FirstArrival.vfree t = true) {m : Nat} {u : Tm}
    (hu : krun m (ton t [TwinLaw.Z, TwinLaw.e]) = some u)
    (i j : Nat) (hij : i < j) (x y : Tm) (hx : (targs u)[i]? = some x) (hy : (targs u)[j]? = some y)
    (hpx : TwinLaw.occ TwinLaw.isP x = true) (hqy : TwinLaw.occ TwinLaw.isZ y = true) :
    TwinLaw.occ TwinLaw.isP y = true := by
  have hI := ord_krun TwinLaw.isP TwinLaw.isZ (TwinLaw.ord_init ht) hu
  rw [TwinLaw.eq_ton u] at hI
  exact TwinLaw.ord_items TwinLaw.isP TwinLaw.isZ _ _ hI i j hij x y hx hy hpx hqy

/-- The `S`-only law follows (this is `TwinLaw.order_law` again). -/
theorem order_law_of_K {t : Tm} (ht : FirstArrival.vfree t = true) {m : Nat} {u : Tm}
    (hu : trun m (ton t [TwinLaw.Z, TwinLaw.e]) = some u)
    (i j : Nat) (hij : i < j) (x y : Tm) (hx : (targs u)[i]? = some x) (hy : (targs u)[j]? = some y)
    (hpx : TwinLaw.occ TwinLaw.isP x = true) (hqy : TwinLaw.occ TwinLaw.isZ y = true) :
    TwinLaw.occ TwinLaw.isP y = true :=
  order_law_K ht (krun_of_trun hu) i j hij x y hx hy hpx hqy

/-! ## Law 8 (`OrbitNestS.lastOcc_trun`): FAILS -/

/-- **`lastOcc` is not kept by the rule of `K`** (law 8): `K (x0 x1) x0 → x0 x1` in one head step; both
variables survive, and the order of last occurrences goes from `[1, 0]` to `[0, 1]`. -/
theorem lastOcc_fails_K :
    krun 1 (.app (.app .K (.app (.x 0) (.x 1))) (.x 0)) = some (.app (.x 0) (.x 1)) ∧
    lastOcc (.app (.app .K (.app (.x 0) (.x 1))) (.x 0)) = [1, 0] ∧
    lastOcc (.app (.x 0) (.x 1)) = [0, 1] := by
  decide

/-- The drop: `K x0 x1 → x0`, the order of last occurrences goes from `[0, 1]` to `[0]`. -/
theorem lastOcc_drop_K :
    krun 1 (.app (.app .K (.x 0)) (.x 1)) = some (.x 0) ∧
    lastOcc (.app (.app .K (.x 0)) (.x 1)) = [0, 1] ∧ lastOcc (.x 0) = [0] := by
  decide

/-- The negation of the law restated for `krun`. -/
theorem lastOcc_krun_fails : ¬ ∀ {n : Nat} {t v : Tm}, krun n t = some v → lastOcc v = lastOcc t := by
  intro h
  have h1 := h (n := 1) (t := .app (.app .K (.app (.x 0) (.x 1))) (.x 0)) (v := .app (.x 0) (.x 1)) rfl
  revert h1
  decide

theorem leaves_ton_congr : ∀ (l : List Tm) {t t' : Tm}, leaves t = leaves t' →
    leaves (ton t l) = leaves (ton t' l)
  | [], _, _, h => h
  | b :: l, t, t', h =>
    leaves_ton_congr l (t := .app t b) (t' := .app t' b) (by
      show leaves t ++ leaves b = leaves t' ++ leaves b
      rw [h])

/-- The rule of `I` keeps the order of last occurrences: `I a l… → a l…`. -/
theorem lastOcc_I (a : Tm) (l : List Tm) :
    kstep (ton (.app .I a) l) = some (ton a l) ∧ lastOcc (ton a l) = lastOcc (ton (.app .I a) l) := by
  refine ⟨kstep_ton rfl l, ?_⟩
  show keepLast (leaves (ton a l)) = keepLast (leaves (ton (.app .I a) l))
  rw [leaves_ton_congr l (t := a) (t' := .app .I a) rfl]

end OrbitImage.KControl
