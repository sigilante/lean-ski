import Ski.RightRank
open Term

/-!
# In the machine `S + O` the literal numbers `S^k(O)` stay bounded, run or not (UNIV-P4-FEEDBACK §128)

Notes: `notes/UNIV-P4-FEEDBACK.md` §124, §128.  The machine is that of `EvenOdd`: terms `A` over `S`, `O` and atoms, with the head rules `S a b c r → a c (b c) r` and `O x Y r → Y (lit Y)`, where `lit Y` is the further argument
`S (J cc Y)` that pure S supplies (`Go lit`, `Gos lit`).  `aT k = S^k(O)` is the number that branches; in pure S it is read as `EvenOdd.T k`.  `Arg c M` says that `c` is the argument of some application in `M`.

* **`no_growth`: for every start term `M` there is an `R` such that in every term that the run reaches and that has a next step, every argument `aT k` has `k ≤ R`.**  The number may be run, programs may stand to its left or right,
  the sides may be towers, and races are included.  `no_count`: so no run goes through such terms with arguments `aT k` for every `k`.
* **Why**: `RightRank.Cap` with `O` as the mark.  An `S`-step keeps the bound (`Cap.st`).  After `O x Y r` it holds again for `Y (lit Y)` (`lit_cap`), unless the tape `Y` is itself a bare number, and then the machine is stuck at once (`bare_stuck`).
* **What it says about pure S** (`pure_run`): let the machine run from the tape `M` without ever being stuck (`Free`).  Then there is an `R` such that, unless an atom comes to its head, the pure S state with the tape `M` is, after
  arbitrarily many steps, at the literal reading of a term whose arguments `aT k` all have `k ≤ R`, with further entries below.

**What this is not.**  It is about literal towers on `O`.  Open for growth are: bases other than `O`, such as a program; numbers that are not literal towers, or only act like them (the numbers of `Register` and `ReturnBase` do grow);
and pure S runs that use more than the one further argument, for example a state whose tape is a bare `T k`, where the machine is stuck and pure S is not.  `pure_run` speaks of the terms that are readings,
not of the entries below them, nor of the pure S terms in between.  Nothing is said about universality.
-/

namespace NoGrowth
open RightRank ParityStack SteeredLoop RaceRound Travel
open ParityReader (hdS)
open EvenOdd (A aon lit Go Gos aT tr run_lit Free hA hA_on args args_on)

/-! ## The machine over the mark `K` -/

/-- `O` as the mark `K`; atoms as `I`. -/
def rd : A → Term
  | .s => S
  | .o => K
  | .app M N => rd M ⬝ rd N
  | _ => I

theorem rd_on : ∀ (r : List A) (M : A), rd (aon M r) = on (rd M) (r.map rd)
  | [], _ => rfl
  | N :: r, M => rd_on r (.app M N)
theorem rd_T : ∀ k, rd (aT k) = tw K k
  | 0 => rfl
  | k + 1 => congrArg (S ⬝ ·) (rd_T k)

/-- Only the number reads as the number. -/
theorem rd_bare : ∀ (k : Nat) (Y : A), rd Y = tw K k → Y = aT k
  | 0, Y, h => by cases Y <;> first | rfl | exact nomatch h
  | k + 1, Y, h => by
    cases Y with
    | app M N =>
      have h : rd M ⬝ rd N = S ⬝ tw K k := h
      injection h with h1 h2
      have : M = .s := by cases M <;> first | rfl | exact nomatch h1
      subst this
      rw [rd_bare k N h2]; rfl
    | _ => exact nomatch h

/-- `c` is the argument of some application. -/
inductive Arg (c : A) : A → Prop
  | here (f : A) : Arg c (.app f c)
  | left {f : A} (z : A) : Arg c f → Arg c (.app f z)
  | right (f : A) {z : A} : Arg c z → Arg c (.app f z)

theorem Arg.part {c M : A} (h : Arg c M) : ∃ f, Part (f ⬝ rd c) (rd M) := by
  induction h with
  | here f => exact ⟨rd f, .refl⟩
  | left z _ ih => obtain ⟨f, h⟩ := ih; exact ⟨f, .left _ h⟩
  | right f _ ih => obtain ⟨f', h⟩ := ih; exact ⟨f', .right _ h⟩

/-! ## The bound -/

/-- **A bare number as tape is stuck at once.** -/
theorem bare_stuck {ξ : A → A} {n : Nat} (k : Nat) {x M' : A} (h : Go ξ n (.app (aT k) x) M') : False := by
  generalize e : A.app (aT k) x = Q at h
  cases h with
  | s a b c r =>
    have h1 := congrArg hA e
    have h2 := congrArg args e
    rw [hA_on] at h1; rw [args_on] at h2
    cases k with
    | zero => cases h1
    | succ k => injection h2 with _ h; injection h with _ h; cases h
  | o a Y r =>
    have h1 := congrArg hA e
    have h2 := congrArg args e
    rw [hA_on] at h1; rw [args_on] at h2
    cases k with
    | zero => injection h2 with _ h; cases h
    | succ k => cases h1

theorem bare_em (Y : Term) : (∃ k, Y = tw K k) ∨ ∀ k, Y ≠ tw K k := by
  by_cases h : Y = tw K (TransferLoop.sz Y - 1)
  · exact .inl ⟨_, h⟩
  · refine .inr fun k e => h ?_
    have := tw_sz (N := K) (.inl rfl) k
    rw [← e] at this
    rw [show TransferLoop.sz Y - 1 = k by omega]; exact e

/-- After `O x Y r` the bound holds again, unless `Y` is a bare number. -/
theorem lit_cap {R : Nat} {Y : Term} (h : Cap K R Y) (hY : ∀ k, Y ≠ tw K k) : Cap K R (Y ⬝ (S ⬝ (J cc ⬝ Y))) := by
  have hN : Mark K := .inl rfl
  have hJ : Cap K R (J cc) := Cap.free (not_part_pure hN (by repeat constructor))
  have ne : ∀ k, J cc ⬝ Y ≠ tw K k := fun k e => by obtain ⟨_, _, h, _⟩ := tw_app hN e; exact nomatch h
  refine ⟨h, ⟨trivial, ⟨hJ, h, fun k e => (hY k e).elim⟩, fun k e => (ne k e).elim⟩, fun k e => ?_⟩
  obtain ⟨j, _, _, e⟩ := tw_app hN e
  exact (ne j e).elim

theorem Cap.of_on {N : Term} {R : Nat} : ∀ (r : List Term) {t : Term}, Cap N R (on t r) → Cap N R t
  | [], _, h => h
  | _ :: r, _, h => (Cap.of_on r h).1

theorem St.apps {t u : Term} (h : St t u) : ∀ r, St (on t r) (on u r)
  | [] => h
  | c :: r => St.apps (.left c h) r

/-- **Every term of the run keeps the bound of the start, or has no next step.** -/
theorem keeps {R n : Nat} {M M' : A} (h : Gos lit n M M') : Cap K R (rd M) → Cap K R (rd M') ∨ ∀ m M'', ¬ Go lit m M' M'' := by
  induction h with
  | refl _ => exact .inl
  | step h1 h2 ih =>
    intro h0
    cases h1 with
    | s a b c r =>
      refine ih ?_
      rw [rd_on] at h0 ⊢
      exact Cap.st (.inl rfl) (St.apps (.red _ _ _) _) h0
    | o x Y r =>
      rw [rd_on] at h0
      have hY : Cap K R (rd Y) := (Cap.of_on _ h0).2.1
      rcases bare_em (rd Y) with ⟨k, e⟩ | hn
      · have := rd_bare k Y e
        subst this
        cases h2 with
        | refl _ => exact .inr fun _ _ h => bare_stuck k h
        | step h _ => exact (bare_stuck k h).elim
      · exact ih (lit_cap hY hn)

/-- **The numbers `S^k(O)` stay bounded**, in every term that has a next step. -/
theorem no_growth (M : A) : ∃ R, ∀ n M' m M'' k, Gos lit n M M' → Go lit m M' M'' → Arg (aT k) M' → k ≤ R := by
  obtain ⟨R, h0⟩ := Cap.ex (N := K) (.inl rfl) (rd M)
  refine ⟨R, fun n M' m M'' k h hs ha => ?_⟩
  rcases keeps h h0 with h | h
  · obtain ⟨f, p⟩ := ha.part
    rw [rd_T] at p
    exact Nat.le_trans (Nat.le_add_left _ _) (Cap.part p h)
  · exact (h m M'' hs).elim

/-- No run has an argument `S^k(O)` for every `k`. -/
theorem no_count (M : A) : ¬ ∀ k, ∃ n M' m M'', Gos lit n M M' ∧ Go lit m M' M'' ∧ Arg (aT k) M' := fun h =>
  let ⟨R, hR⟩ := no_growth M
  let ⟨n, M', m, M'', h1, h2, h3⟩ := h (R + 1)
  Nat.not_succ_le_self R (hR n M' m M'' (R + 1) h1 h2 h3)

/-- **What it says about pure S**: a run that is never stuck comes to an atom, or the pure S state is for ever again at the reading of a term with bounded numbers. -/
theorem pure_run {M : A} (h : Free lit (.app M (lit M))) (ρ : Nat → Term) (t : Term) (r : List Term) :
    ∃ R, ∀ j, (∃ n i q, Gos lit n (.app M (lit M)) (aon (.at i) q)) ∨
      ∃ n M' r', j ≤ n ∧ Hd (13 + n) (on (OpenLetter.g ⬝ (J cc ⬝ tr ρ M) ⬝ t) r) (on (tr ρ M') r') ∧ ∀ k, Arg (aT k) M' → k ≤ R := by
  obtain ⟨R, h0⟩ := Cap.ex (N := K) (.inl rfl) (rd (.app M (lit M)))
  refine ⟨R, fun j => ?_⟩
  rcases h.far j with h1 | ⟨n, M', hn, h1⟩
  · exact .inl h1
  · rcases h n M' h1 with ⟨i, q, rfl⟩ | ⟨m, M'', h2⟩
    · exact .inl ⟨n, i, q, h1⟩
    · obtain ⟨r', e⟩ := run_lit ρ h1 t r
      refine .inr ⟨n, M', r', hn, e, fun k ha => ?_⟩
      rcases keeps h1 h0 with h3 | h3
      · obtain ⟨f, p⟩ := ha.part
        rw [rd_T] at p
        exact Nat.le_trans (Nat.le_add_left _ _) (Cap.part p h3)
      · exact (h3 m M'' h2).elim

end NoGrowth
