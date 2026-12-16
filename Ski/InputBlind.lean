import Ski.FifthGoal
import Ski.UnitProtocol
open Term

/-!
# InputBlind: a unit with a two-part body never uses its input (after Goal F; the "rebuilding" question)

Setting as in `Ski/FifthArg.lean`: pure `S` head steps, a *chain* is `S`, `S S`, `S (S S)`, ….
A unit is run as `b σ su r…` (`σ` the count item, `su` the input item, `r` whatever stands behind).  Write the
body as `b = g y`.

PROVED.  Let none of `g`, `y`, `σ` be a chain and, if `su` is an atom, let it occur in none of them
(`Start g y σ su`; for a compound `su` the second condition is empty, `start_app`).
* `input_unused`: a head run of `g y σ su r…` is the run of `g y σ` alone, with `su` and `r` standing behind it
  untouched (`run_last`: under the invariant of `FifthArg` the last argument can be taken off, because an
  `S`-headed term then has at least three items before it; `FifthArg.run_rest` for `r`).
  The converse needs no hypothesis (`run_app`).  So under `S`-only head steps (`trun`, `Hd`) such a unit
  computes nothing from its input: the run, its length and its stopping point are those of `g y σ`.
* `front_blind`: if an atom `z` occurs in none of `g`, `y`, `σ`, then in every `S`-headed reached term the first
  three items do not hold `z` (`lf_step`: a head step creates no atom).
* `no_rebuild`: so if `z` occurs in `su`, no `S`-headed reached term has `g y σ su` as its second item.
* `no_unit` (closed terms, `z = K`): for closed `g`, `y`, `σ` without `K`, not chains, and a closed `su` that
  holds `K`, there is no `Hd` run from `g y σ su r…` to `S T0 (g y σ su) x l…`, for any `T0`, `x`, `l`, `r`.
  This is the shape needed at the first pair in the proof of `UnitProtocol.round_of_spec`
  (`A = S T0 a`, `B = su a`, `a = b σ su`): the unit cannot REBUILD `a` in front when the input holds a mark.
* `no_first_pair`: so `UnitProtocol.Spec (g y) (S (tw S (k+1))) (S (tw P (m+3))) ν` is FALSE for all `g`, `y`
  without `K` that are not chains and every `P` that holds `K` (the first use of `spec` in `round_of_spec`).

WHICH BODIES ARE COVERED.  `b = g y` with `g` and `y` not chains.  For a pure-S `b = S y₁ … y_k` this is:
`k ≥ 3` with `y_k` not a chain (`g = S y₁ … y_{k-1}` has two or more arguments and is never a chain);
`k = 2` with `y₁`, `y₂` not chains.  NOT covered: `b = S`, `b = S y`, `b = S y₁ y₂` with `y₁` a chain, and
every `b` whose last argument is a chain.

WHAT THIS DOES NOT SAY.
* Nothing for an input `su` all of whose atoms occur in `g`, `y`, `σ` (a pure-S input under a pure-S unit):
  `input_unused` still holds there for every compound `su` (the unit does not use it), but a term EQUAL to
  `b σ su` could be built
  from the unit's own leaves; `no_rebuild` needs an atom of `su` that the unit lacks.
* Nothing for the uncovered bodies above.
* `no_unit` and `no_first_pair` need the base `P` of the input to hold `K`; for a pure-S `P` they say nothing.
* Only the first pair of `round_of_spec` is treated; no statement that no unit of any form exists.
* The setting is `S`-only head runs; with a rule of `K` a `K`-headed reduct would use the input.
-/

namespace InputBlind
open StallLaw (Tm trun tstep thdS ton thd targs cl)
open ParityStack (Hd)
open SteeredLoop (on)
open FifthArg (chain lf Start Inv Front start_inv run_inv step_inv run_rest trun_cl cl_on)

local infixl:100 " ⋆ " => Tm.app

/-- No atom is an application: `lf (p q)` is always false. -/
theorem lf_app_false (p q : Tm) : ∀ t : Tm, lf (p ⋆ q) t = false
  | .app f a => by
    show (lf (p ⋆ q) f || lf (p ⋆ q) a) = false
    rw [lf_app_false p q f, lf_app_false p q a]; rfl
  | .S => by simp [lf]
  | .K => by simp [lf]
  | .I => by simp [lf]
  | .x _ => by simp [lf]

/-- `Start` when the last argument is an application: only the chain conditions are left. -/
theorem start_app {f s a p q : Tm} (cf : chain f = false) (cs : chain s = false) (ca : chain a = false) :
    Start f s a (p ⋆ q) :=
  ⟨lf_app_false p q f, lf_app_false p q s, lf_app_false p q a, cf, cs, ca⟩

theorem lf_ton (z : Tm) : ∀ (l : List Tm) (h : Tm),
    lf z (ton h l) = false ↔ lf z h = false ∧ ∀ y ∈ l, lf z y = false
  | [], h => by simp [ton]
  | a :: l, h => by
    show lf z (ton (h ⋆ a) l) = false ↔ _
    rw [lf_ton z l (h ⋆ a)]
    show ((lf z h || lf z a) = false ∧ _) ↔ _
    simp only [Bool.or_eq_false_iff, List.mem_cons, forall_eq_or_imp, and_assoc]

theorem lf_parts (z t : Tm) : lf z t = false ↔ lf z (thd t) = false ∧ ∀ y ∈ targs t, lf z y = false := by
  have h := lf_ton z (targs t) (thd t)
  rw [← TwinLaw.eq_ton t] at h
  exact h

/-- One head step creates no atom. -/
theorem lf_step {z t t' : Tm} (hs : thdS t = true) (h : tstep t = some t') (hz : lf z t = false) :
    lf z t' = false := by
  obtain ⟨a, b, c, R, ht⟩ := UnitLaw.three_items hs h
  obtain ⟨hd', hst⟩ := TwinLaw.step_items hs ht h
  obtain ⟨_, hl⟩ := (lf_parts z t).1 hz
  rw [ht] at hl
  have ha := hl a (by simp)
  have hb := hl b (by simp)
  have hc := hl c (by simp)
  obtain ⟨ha0, hal⟩ := (lf_parts z a).1 ha
  refine (lf_parts z t').2 ⟨by rw [hd']; exact ha0, ?_⟩
  rw [hst]
  intro y hy
  simp only [List.mem_append, List.mem_cons] at hy
  rcases hy with h1 | h1 | h1 | h1
  · exact hal y h1
  · rw [h1]; exact hc
  · rw [h1]; show (lf z b || lf z c) = false; rw [hb, hc]; rfl
  · exact hl y (by simp [h1])

theorem lf_run {z : Tm} : ∀ {n : Nat} {t u : Tm}, trun n t = some u → lf z t = false → lf z u = false
  | 0, t, u, h, hp => by simp only [trun, Option.some.injEq] at h; subst h; exact hp
  | n + 1, t, u, h, hp => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        exact lf_run h (lf_step hs h1 hp)

/-- Under the invariant, the part before the last argument has at least three items when the head is `S`. -/
theorem three_before {m t₀ : Tm} (hp : Inv m (t₀ ⋆ m)) (hs : thd t₀ = .S) :
    ∃ p q x R, targs t₀ = p :: q :: x :: R := by
  obtain ⟨F, N, e, _, _, _, hfr⟩ := hp
  have e' : targs t₀ ++ [m] = (F ++ [N]) ++ [m] := by rw [List.append_assoc]; exact e
  have e0 : targs t₀ = F ++ [N] := List.append_cancel_right e'
  rcases hfr hs with ⟨p, q, rfl, _⟩ | ⟨pre, L, rfl, hlen, _⟩
  · exact ⟨p, q, N, [], e0⟩
  · match pre, hlen with
    | p :: q :: s, _ =>
      match s with
      | [] => exact ⟨p, q, L, [N], e0⟩
      | x :: s' => exact ⟨p, q, x, s' ++ [L] ++ [N], by rw [e0]; simp⟩

/-- **The last argument can be taken off**: under the invariant, the run of `t₀ m` is the run of `t₀`, applied
to `m`. -/
theorem run_last {m : Tm} : ∀ {n : Nat} {t₀ u : Tm}, Inv m (t₀ ⋆ m) → trun n (t₀ ⋆ m) = some u →
    ∃ u₀, trun n t₀ = some u₀ ∧ u = u₀ ⋆ m
  | 0, t₀, u, _, h => by
    simp only [trun, Option.some.injEq] at h
    exact ⟨t₀, rfl, h.symm⟩
  | n + 1, t₀, u, hp, h => by
    cases hs : thdS t₀ with
    | false =>
      have : thdS (t₀ ⋆ m) = false := hs
      simp [trun, this] at h
    | true =>
      have hs' : thdS (t₀ ⋆ m) = true := hs
      obtain ⟨p, q, x, R, e⟩ := three_before hp (FirstArrival.thd_S hs)
      have e0 : t₀ = ton .S (p :: q :: x :: R) := by
        have := TwinLaw.eq_ton t₀
        rw [FirstArrival.thd_S hs, e] at this; exact this
      have h1 : tstep t₀ = some (ton p (x :: (q ⋆ x) :: R)) := by
        rw [e0]; exact FirstArrival.tstep_ton R (f := .S ⋆ p ⋆ q ⋆ x) rfl
      have h1' : tstep (t₀ ⋆ m) = some (ton p (x :: (q ⋆ x) :: R) ⋆ m) := by simp only [tstep, h1]
      simp only [trun, hs', h1', if_true, Option.bind_some] at h
      obtain ⟨u₀, h2, h3⟩ := run_last (step_inv hs' h1' hp) h
      exact ⟨u₀, by simp only [trun, hs, h1, if_true, Option.bind_some]; exact h2, h3⟩

/-- **The input is never used.**  Under `Start g y σ su` (none of `g`, `y`, `σ` a chain; an atom `su` occurs in
none of them) a head run of `g y σ su r…` is the
run of `g y σ`, with `su` and `r` standing behind it untouched. -/
theorem input_unused {g y σ su : Tm} (hst : Start g y σ su) (r : List Tm) {n : Nat} {u : Tm}
    (h : trun n (ton (g ⋆ y ⋆ σ ⋆ su) r) = some u) :
    ∃ u₀, trun n (g ⋆ y ⋆ σ) = some u₀ ∧ u = ton u₀ (su :: r) := by
  obtain ⟨u₁, h1, rfl⟩ := run_rest r (start_inv hst) h
  obtain ⟨u₀, h0, rfl⟩ := run_last (start_inv hst) h1
  exact ⟨u₀, h0, rfl⟩

/-- **The first three items do not hold the input's atom.**  If moreover the atom `z` occurs in none of `g`,
`y`, `σ`, then in an `S`-headed reached term the items at indices 0, 1, 2 do not hold `z`. -/
theorem front_blind {g y σ su z : Tm} (hst : Start g y σ su) (hz : lf z (g ⋆ y ⋆ σ) = false) (r : List Tm)
    {n : Nat} {u : Tm} (h : trun n (ton (g ⋆ y ⋆ σ ⋆ su) r) = some u) (hu : thd u = .S)
    (i : Nat) (hi : i ≤ 2) (x : Tm) (hx : (targs u)[i]? = some x) : lf z x = false := by
  obtain ⟨u₁, h1, rfl⟩ := run_rest r (start_inv hst) h
  obtain ⟨u₀, h0, rfl⟩ := run_last (start_inv hst) h1
  have hu0 : thd u₀ = .S := by rw [StallLaw.thd_ton] at hu; exact hu
  obtain ⟨p, q, w, R, e⟩ := three_before (run_inv h1 (start_inv hst)) hu0
  have hfree := ((lf_parts z u₀).1 (lf_run h0 hz)).2
  rw [StallLaw.targs_ton] at hx
  have e2 : targs (u₀ ⋆ su) = targs u₀ ++ [su] := rfl
  rw [e2, List.append_assoc, List.getElem?_append_left (by rw [e]; simp; omega)] at hx
  exact hfree x (List.mem_of_getElem? hx)

/-- **No rebuilding of a term that holds the input's atom**: if `z` occurs in `su` and in none of `g`, `y`, `σ`,
no `S`-headed reached term has `g y σ su` as its second item.  (`z` is an atom: for an application `z` the
hypothesis `hsu` cannot hold.) -/
theorem no_rebuild {g y σ su z : Tm} (hst : Start g y σ su) (hz : lf z (g ⋆ y ⋆ σ) = false)
    (hsu : lf z su = true) (r : List Tm) {n : Nat} {u : Tm}
    (h : trun n (ton (g ⋆ y ⋆ σ ⋆ su) r) = some u) (hu : thd u = .S) (T0 : Tm) (rest : List Tm) :
    targs u ≠ T0 :: (g ⋆ y ⋆ σ ⋆ su) :: rest := by
  intro e
  have := front_blind hst hz r h hu 1 (by omega) (g ⋆ y ⋆ σ ⋆ su) (by rw [e]; rfl)
  have t : lf z (g ⋆ y ⋆ σ ⋆ su) = (lf z (g ⋆ y ⋆ σ) || lf z su) := rfl
  rw [t, hsu, Bool.or_true] at this
  cases this

/-- **The closed form.**  Let `g`, `y`, `σ` be closed terms without `K`, none of them a chain, and `su` a closed
term that holds `K`.  Then for all `T0`, `x`, `l`, `r` there is no head run from `g y σ su r…` to
`S T0 (g y σ su) x l…`: the unit `b = g y` cannot bring a copy of `b σ su` to the second place. -/
theorem no_unit {g y σ su : Term} (hst : Start (cl g) (cl y) (cl σ) (cl su))
    (hz : lf .K (cl (g ⬝ y ⬝ σ)) = false) (hsu : lf .K (cl su) = true) (r l : List Term) (T0 x : Term)
    (c : Nat) : ¬ Hd c (on (g ⬝ y ⬝ σ ⬝ su) r) (on (S ⬝ T0 ⬝ (g ⬝ y ⬝ σ ⬝ su) ⬝ x) l) := by
  intro hd
  have h1 := trun_cl hd
  rw [cl_on, cl_on] at h1
  refine no_rebuild hst hz hsu (r.map cl) h1 ?_ (cl T0) (cl x :: l.map cl) ?_
  · rw [StallLaw.thd_ton]; rfl
  · rw [StallLaw.targs_ton]; rfl

/-- The converse of `run_last`, with no hypothesis: a run goes on unchanged under one more argument. -/
theorem run_app (m : Tm) : ∀ {n : Nat} {t u : Tm}, trun n t = some u → trun n (t ⋆ m) = some (u ⋆ m)
  | 0, t, u, h => by simp only [trun, Option.some.injEq] at h ⊢; rw [h]
  | n + 1, t, u, h => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        have hs' : thdS (t ⋆ m) = true := hs
        have h1' : tstep (t ⋆ m) = some (t₁ ⋆ m) := by simp only [tstep, h1]
        simp only [trun, hs', h1', if_true, Option.bind_some]
        exact run_app m h

theorem lfK_tw {P : Term} (hP : lf .K (cl P) = false) : ∀ n, lf .K (cl (PausedCounter.tw P n)) = false
  | 0 => hP
  | n + 1 => by
    show (lf .K (cl Launch.T3) || (lf .K Tm.S || lf .K (cl (PausedCounter.tw P n)))) = false
    rw [lfK_tw hP n]; rfl

theorem lfK_tw_true {P : Term} (hP : lf .K (cl P) = true) : ∀ n, lf .K (cl (PausedCounter.tw P n)) = true
  | 0 => hP
  | n + 1 => by
    show (lf .K (cl Launch.T3) || (lf .K Tm.S || lf .K (cl (PausedCounter.tw P n)))) = true
    rw [lfK_tw_true hP n]; simp

/-- **The first pair of `round_of_spec` has no unit `b = g y`** when `g`, `y` are not chains and hold no `K`,
and the input base `P` holds `K`.  (The proof applies `spec` at the first pair of `round_of_spec` with rest `[K]`;
`no_unit` gives that pair for every rest.) -/
theorem no_first_pair (g y P ν : Term) (k m : Nat) (cg : chain (cl g) = false) (cy : chain (cl y) = false)
    (hg : lf .K (cl g) = false) (hy : lf .K (cl y) = false) (hP : lf .K (cl P) = true) :
    ¬ UnitProtocol.Spec (g ⬝ y) (S ⬝ PausedCounter.tw S (k + 1)) (S ⬝ PausedCounter.tw P (m + 3)) ν := by
  intro spec
  have hst : Start (cl g) (cl y) (cl (S ⬝ PausedCounter.tw S (k + 1))) (cl (S ⬝ PausedCounter.tw P (m + 3))) :=
    start_app (p := .S) (q := cl (PausedCounter.tw P (m + 3))) cg cy rfl
  have hz : lf .K (cl (g ⬝ y ⬝ (S ⬝ PausedCounter.tw S (k + 1)))) = false := by
    show ((lf .K (cl g) || lf .K (cl y)) || (lf .K Tm.S || lf .K (cl (PausedCounter.tw S (k + 1))))) = false
    rw [hg, hy, lfK_tw (P := S) rfl (k + 1)]; rfl
  have hsu : lf .K (cl (S ⬝ PausedCounter.tw P (m + 3))) = true := by
    show (lf .K Tm.S || lf .K (cl (PausedCounter.tw P (m + 3)))) = true
    rw [lfK_tw_true hP (m + 3), Bool.or_true]
  let σ := S ⬝ PausedCounter.tw S (k + 1)
  let su := S ⬝ PausedCounter.tw P (m + 3)
  let a := (g ⬝ y) ⬝ σ ⬝ su
  obtain ⟨c2, l2, h2⟩ := spec (S ⬝ PausedCounter.tw S k ⬝ a) (su ⬝ a) [K]
  exact no_unit hst hz hsu [S ⬝ PausedCounter.tw S k ⬝ a, su ⬝ a, K] (ν :: (l2 ++ [K])) (PausedCounter.tw S k)
    (su ⬝ a) c2 h2

end InputBlind
