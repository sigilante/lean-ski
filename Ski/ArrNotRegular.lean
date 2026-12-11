import Ski.ReaderCompare
import Ski.BExp
open Term

/-!
# The arrival set is not regular (UNIV-P4-FEEDBACK §289, §290, PART 2(a))

PROVED.
* `Arr t` (the arrival set): some head run `Hd m t v` (every term before `v` has head `S`, `ParityStack.Hd`) ends in a
  term `v` whose head is `K` (`ParityReader.hdK v = true`).  `K` is the inert atom (as the marks are): `Hd` steps only
  `S`-headed terms, so `K` and `I` at the head stop the run.
* `arr_iff` (any sink `M` with `Sink M`, i.e. no `on M r` is in `Arr`): `fam M z k n = tw K k ⬝ tw M n ⬝ z` is in `Arr`
  exactly when `k ≤ n`.  (`arr_le`: `k ≤ n`, from `ReaderCompare.compare_le`, `K` at the head after `10 k - 1` steps, and
  at once for `k = 0`; `not_arr_gt`: `n < k`, from `ReaderCompare.compare_gt`, `M` at the head after `10 n + 4` steps,
  and then `Sink M` and determinism, `not_arr_of`.)  The Poet's "iff `1 ≤ k ≤ n`" (§289) is wrong at `k = 0`:
  `K (tw M n) z` has `K` at the head at once.
* Version 1 (two atoms): `sink_I`: `I` is a sink; `arr_not_regular`: no finite algebra recognises `Arr`.
* Version 2 (one atom over `S`): `om := (BExp.fibT 8 (S, S)).1`, a pure-`S` term with no head normal form
  (`BExp.fib_dead`, `HnfS.no_hnf_of_bot`); `endless`: its head run never stops and stays pure `S`; `sink_om`: it is a
  sink.  `arr_not_regular_SK`: no finite algebra recognises `Arr` even on the terms over `S` and `K` only (`NoI`); the
  witnesses are `tw K k ⬝ tw om n ⬝ S`, terms over `S` and `K`.  Version 2 implies version 1 (`arr_not_regular'`).
WHAT "REGULAR" MEANS HERE.  A finite algebra (`FinAlg`) is a deterministic bottom-up tree automaton over the signature
`S, K, I` (constants) and application (binary): `N` states `Fin N`, a binary map `app`, a state for each atom, an
accepting test `acc`; `eval` is the unique homomorphism from `Term`.  It recognises `A` (on a domain `D`) if
`acc (eval t) = true ↔ A t` for all `t` (in `D`).  The proof uses only the pigeonhole principle (`php`, proved by
induction, choice-free) on the states of `tw K 0, …, tw K N`; that `tw K (k + 1) = un (tw K k)` is an iterate of one
map is NOT needed.
WHAT THIS IS NOT.  Nothing about decidability or undecidability of `Arr` (a finite algebra is a much weaker device than a
decision procedure), nothing about `Arr` being closed under conversion (it is about the head run of the given term, not of
its convertible terms), nothing about context-free or other tree-language classes beyond this algebra notion, nothing
about machines or universality.  `Arr` here is "`K` at the head of SOME term of the head run"; it is not "the run
halts".  Version 2's sink is a specific pure-`S` term with no head normal form; the input bottom `M` is NOT required to
be anything in general (`Sink` is a hypothesis).
-/

namespace ArrNotRegular
open ParityStack (Hd)
open SteeredLoop (on)
open PausedCounter (tw)
open ParityReader (hdS hdK hdK_of_hdS)
open SelfStop (hd_same hd_le)
open HnfS (PureS HasHnf IsHnf)

/-! ## The arrival set -/

/-- **The arrival set**: the head run brings `K` to the head. -/
def Arr (t : Term) : Prop := ∃ m v, Hd m t v ∧ hdK v = true

theorem hdK_on : ∀ (l : List Term) (t : Term), hdK (on t l) = hdK t
  | [], _ => rfl
  | a :: l, t => (hdK_on l (t ⬝ a)).trans rfl
theorem hdS_on : ∀ (l : List Term) (t : Term), hdS (on t l) = hdS t
  | [], _ => rfl
  | a :: l, t => (hdS_on l (t ⬝ a)).trans rfl

theorem hdS_of_hdK : ∀ {x : Term}, hdK x = true → hdS x = false
  | S, h => by simp [hdK] at h
  | K, _ => rfl
  | I, _ => rfl
  | app f _, h => hdS_of_hdK (x := f) h

/-- The rest of a run after a shorter run (determinism). -/
theorem Hd.drop {a : Nat} {t u : Term} (h : Hd a t u) : ∀ {b : Nat} {w : Term}, Hd (a + b) t w → Hd b u w := by
  induction h with
  | refl _ => intro b w h'; exact h'.cast (Nat.zero_add b)
  | @step n t t₁ t' h1 _ _ ih =>
    intro b w h'
    have h'' : Hd ((n + b) + 1) t w := h'.cast (by omega)
    cases h'' with
    | step h3 _ h4 => rw [h1] at h3; cases h3; exact ih h4

/-- A term whose head is neither `S` nor `K` is not in `Arr`. -/
theorem not_arr_stuck {u : Term} (hs : hdS u = false) (hk : hdK u = false) : ¬ Arr u := by
  rintro ⟨m, v, h, hv⟩
  cases h with
  | refl => rw [hk] at hv; cases hv
  | step _ h2 _ => rw [hs] at h2; cases h2

/-- **Determinism**: if a run from `t` reaches `u` and no run from `u` brings `K` to the head, neither does a run
from `t`. -/
theorem not_arr_of {a : Nat} {t u : Term} (h : Hd a t u) (hu : ¬ Arr u) : ¬ Arr t := by
  rintro ⟨m, v, h', hv⟩
  have hle : a ≤ m := hd_le h h' (hdS_of_hdK hv)
  obtain ⟨b, rfl⟩ : ∃ b, m = a + b := ⟨m - a, by omega⟩
  exact hu ⟨b, v, Hd.drop h h', hv⟩

/-! ## The family -/

/-- A sink: no term `M r₁ ⋯ r_j` is in `Arr`. -/
def Sink (M : Term) : Prop := ∀ r : List Term, ¬ Arr (on M r)

/-- The family: `k` units on `K` (the made tower) against `n` units on `M` (the input), then `z`. -/
def fam (M z : Term) (k n : Nat) : Term := tw K k ⬝ tw M n ⬝ z

theorem arr_le (M z : Term) {k n : Nat} (hn : k ≤ n) : Arr (fam M z k n) := by
  cases k with
  | zero => exact ⟨0, _, .refl _, rfl⟩
  | succ j =>
    obtain ⟨l, h⟩ := ReaderCompare.compare_le K M z (Nat.succ_pos j) hn
    exact ⟨_, _, h [], (hdK_on _ K).trans rfl⟩

theorem not_arr_gt {M : Term} (hM : Sink M) (z : Term) {k n : Nat} (hn : n < k) : ¬ Arr (fam M z k n) := by
  obtain ⟨l, h⟩ := ReaderCompare.compare_gt K M z hn
  exact not_arr_of (h []) (hM _)

theorem arr_iff {M : Term} (hM : Sink M) (z : Term) (k n : Nat) : Arr (fam M z k n) ↔ k ≤ n :=
  ⟨fun h => Nat.le_of_not_lt fun hn => not_arr_gt hM z hn h, arr_le M z⟩

/-! ## Finite algebras and the pigeonhole principle -/

/-- A finite algebra (deterministic bottom-up tree automaton) on `Term`. -/
structure FinAlg where
  N : Nat
  app : Fin N → Fin N → Fin N
  qS : Fin N
  qK : Fin N
  qI : Fin N
  acc : Fin N → Bool

/-- The state of a term. -/
def FinAlg.eval (A : FinAlg) : Term → Fin A.N
  | S => A.qS
  | K => A.qK
  | I => A.qI
  | f ⬝ x => A.app (A.eval f) (A.eval x)

/-- `A` recognises the set `P` on the domain `D`. -/
def FinAlg.Rec (A : FinAlg) (D P : Term → Prop) : Prop := ∀ t, D t → (A.acc (A.eval t) = true ↔ P t)

theorem scan (g : Nat → Nat) (c : Nat) : ∀ M, (∃ i, i < M ∧ g i = c) ∨ (∀ i, i < M → g i ≠ c)
  | 0 => .inr fun _ h => absurd h (Nat.not_lt_zero _)
  | M + 1 => by
    rcases scan g c M with ⟨i, hi, he⟩ | hall
    · exact .inl ⟨i, by omega, he⟩
    · rcases Nat.decEq (g M) c with hne | he
      · refine .inr fun i hi => ?_
        rcases Nat.lt_or_ge i M with h | h
        · exact hall i h
        · have : i = M := by omega
          rw [this]; exact hne
      · exact .inl ⟨M, by omega, he⟩

/-- **Pigeonhole** (choice-free): `N + 1` values below `N` contain a repetition. -/
theorem php : ∀ (N : Nat) (g : Nat → Nat), (∀ i, i ≤ N → g i < N) → ∃ i j, i < j ∧ j ≤ N ∧ g i = g j
  | 0, g, hg => absurd (hg 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | N + 1, g, hg => by
    rcases scan g (g (N + 1)) (N + 1) with ⟨i, hi, he⟩ | hall
    · exact ⟨i, N + 1, hi, Nat.le_refl _, he⟩
    · have hc : g (N + 1) < N + 1 := hg _ (Nat.le_refl _)
      let g' : Nat → Nat := fun i => if g i < g (N + 1) then g i else g i - 1
      have hlt : ∀ i, i ≤ N → g' i < N := by
        intro i hi
        have h1 := hg i (by omega)
        have h2 := hall i (by omega)
        rcases Nat.lt_or_ge (g i) (g (N + 1)) with h | h
        · show (if g i < g (N + 1) then g i else g i - 1) < N
          rw [if_pos h]; omega
        · show (if g i < g (N + 1) then g i else g i - 1) < N
          rw [if_neg (Nat.not_lt_of_ge h)]; omega
      obtain ⟨i, j, hij, hj, he⟩ := php N g' hlt
      refine ⟨i, j, hij, by omega, ?_⟩
      have hi' := hall i (by omega)
      have hj' := hall j (by omega)
      have he' : (if g i < g (N + 1) then g i else g i - 1) = (if g j < g (N + 1) then g j else g j - 1) := he
      rcases Nat.lt_or_ge (g i) (g (N + 1)) with h | h <;> rcases Nat.lt_or_ge (g j) (g (N + 1)) with h' | h'
      · rw [if_pos h, if_pos h'] at he'; exact he'
      · rw [if_pos h, if_neg (Nat.not_lt_of_ge h')] at he'; omega
      · rw [if_neg (Nat.not_lt_of_ge h), if_pos h'] at he'; omega
      · rw [if_neg (Nat.not_lt_of_ge h), if_neg (Nat.not_lt_of_ge h')] at he'; omega

/-- Two heights of the made tower with the same state. -/
theorem same_state (A : FinAlg) : ∃ k₁ k₂, k₁ < k₂ ∧ A.eval (tw K k₁) = A.eval (tw K k₂) := by
  obtain ⟨i, j, hij, _, he⟩ := php A.N (fun k => (A.eval (tw K k)).val) (fun k _ => (A.eval (tw K k)).isLt)
  exact ⟨i, j, hij, Fin.ext he⟩

/-- **The core**: no finite algebra recognises `Arr` on a domain holding the family on a sink. -/
theorem not_rec_of_sink {M z : Term} (hM : Sink M) {D : Term → Prop} (hD : ∀ k n, D (fam M z k n))
    (A : FinAlg) : ¬ A.Rec D Arr := by
  intro hA
  obtain ⟨k₁, k₂, hlt, he⟩ := same_state A
  have e : A.eval (fam M z k₁ k₁) = A.eval (fam M z k₂ k₁) := by
    show A.app (A.app (A.eval (tw K k₁)) _) _ = A.app (A.app (A.eval (tw K k₂)) _) _
    rw [he]
  have h1 : A.acc (A.eval (fam M z k₁ k₁)) = true := ((hA _ (hD _ _)).2 (arr_le M z (Nat.le_refl _)))
  rw [e] at h1
  exact not_arr_gt hM z hlt ((hA _ (hD _ _)).1 h1)

/-! ## Version 1: the sink `I` -/

theorem sink_I : Sink I := fun r =>
  not_arr_stuck ((hdS_on r I).trans rfl) ((hdK_on r I).trans rfl)

/-- **`Arr` is not regular** (version 1: the witnesses `tw K k ⬝ tw I n ⬝ S` use `S`, `K`, `I`). -/
theorem arr_not_regular : ¬ ∃ A : FinAlg, A.Rec (fun _ => True) Arr :=
  fun ⟨A, hA⟩ => not_rec_of_sink (z := S) sink_I (D := fun _ => True) (fun _ _ => trivial) A hA

/-! ## Version 2: one atom; the sink is a pure-`S` term with no head normal form -/

/-- Terms over `S` and `K` only. -/
inductive NoI : Term → Prop
  | S : NoI S
  | K : NoI K
  | app {f x : Term} : NoI f → NoI x → NoI (f ⬝ x)

theorem pure_noI {t : Term} (h : PureS t) : NoI t := by
  induction h with
  | S => exact .S
  | app _ _ ihf ihx => exact .app ihf ihx

theorem pure_hdS {t : Term} (h : PureS t) : hdS t = true := by
  induction h with
  | S => rfl
  | app _ _ ihf _ => exact ihf

/-- The sink: a pure-`S` term with block ⊥. -/
def om : Term := (BExp.fibT 8 (S, S)).1

theorem om_pure : PureS om := (BExp.fibT_pure 8 PureS.S PureS.S).1
theorem om_no_hnf : ¬ HasHnf om := HnfS.no_hnf_of_bot om_pure (BExp.fib_dead 0 PureS.S PureS.S).1

/-- A pure-`S` term with no head normal form has a head run of every length, through pure-`S` terms. -/
theorem endless {t : Term} (ht : PureS t) (hn : ¬ HasHnf t) : ∀ m, ∃ v, Hd m t v ∧ PureS v ∧ WSteps t v
  | 0 => ⟨t, .refl _, ht, .refl _⟩
  | m + 1 => by
    obtain ⟨v, h, hv, hw⟩ := endless ht hn m
    cases hs : step? v with
    | none =>
      exfalso
      refine hn ⟨v, hw, ?_⟩
      cases step?_none hs with
      | S => exact .inl rfl
      | K => exact absurd hv PureS.not_K
      | I => exact absurd hv PureS.not_I
      | S1 x => exact .inr (.inl ⟨x, rfl⟩)
      | S2 x y => exact .inr (.inr ⟨x, y, rfl⟩)
      | K1 x => exact absurd hv.app_inv.1 PureS.not_K
    | some v' =>
      have hst := step?_sound hs
      exact ⟨v', h.trans (.step hs (pure_hdS hv) (.refl _)), (HnfS.wstep_pure hst.weak hv).1,
        hw.trans (WSteps.single hst.weak)⟩

theorem sink_of_no_hnf {M : Term} (hM : PureS M) (hn : ¬ HasHnf M) : Sink M := by
  rintro r ⟨m, v', h', hv'⟩
  obtain ⟨v, h, hv, _⟩ := endless hM hn m
  have e : on v r = v' := hd_same (h.apps r) h'
  rw [← e, hdK_on, hdK_of_hdS (pure_hdS hv)] at hv'
  cases hv'

theorem sink_om : Sink om := sink_of_no_hnf om_pure om_no_hnf

theorem tw_noI {e : Term} (he : NoI e) : ∀ k, NoI (tw e k)
  | 0 => he
  | k + 1 => .app (.app .S (.app .S (.app .S .S))) (.app .S (tw_noI he k))

theorem fam_noI (k n : Nat) : NoI (fam om S k n) := .app (.app (tw_noI .K k) (tw_noI (pure_noI om_pure) n)) .S

/-- **`Arr` is not regular, one atom** (version 2): no finite algebra recognises `Arr` even on the terms over `S`
and `K`; the witnesses are `tw K k ⬝ tw om n ⬝ S`. -/
theorem arr_not_regular_SK : ¬ ∃ A : FinAlg, A.Rec NoI Arr :=
  fun ⟨A, hA⟩ => not_rec_of_sink sink_om fam_noI A hA

/-- Version 2 implies version 1. -/
theorem arr_not_regular' : ¬ ∃ A : FinAlg, A.Rec (fun _ => True) Arr :=
  fun ⟨A, hA⟩ => arr_not_regular_SK ⟨A, fun t _ => hA t trivial⟩

/-- The Fibonacci-style family `F 0 = F 1 = S`, `F (n + 2) = F n (F (n + 1))` (paper S36). -/
def F : Nat → Term
  | 0 => S
  | 1 => S
  | n + 2 => F n ⬝ F (n + 1)

/-- The sink `om` is `F 8`. -/
theorem om_eq : om = F 8 := rfl

end ArrNotRegular

