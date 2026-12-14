import Ski.CopyRegress
import Ski.SlotLaw
import Ski.RaceRound
open Term HnfS

/-!
# SpineQueue: where the entries of a head run stand

All runs are head runs of `S`-headed terms (`ParityStack.Hd`).  The ENTRIES of a term `t` are `GrowthWall.args t`,
indexed from 0.  A head step is `[a, b, c] ++ r → args a ++ [c, b c] ++ r`, and `m = |args a|` is its WIDTH.  PROVED:
the position map (`nx`, `step_get`, `step_new`, `trk`, `trk_entry`, `nx_lt`, `nx_front`, `trk_order`, `queue`,
`call_is_S`); the exact index of an untouched entry (`Far`, `far_trk`), `no_free_return`, `len_run`; the potential `ex`
and its balance (`ex_first`, `ex_run`, `return_cost`, `far_cost`, `far_exact`); potential 0 = right comb (`comb_of_ex`,
`ex_of_comb`, `pure_gain`, `ex_table`); `stack_return`; the right spine (`last_step`, `last_index`, `rl_step`,
`rl_hd`); and, in the marked model of `PassiveNoGo` (stored copies are `K`), `clean_third`, `tainted_calls`,
`comb_call_clean`, `kcomb_no_call`, `tainted_gains`, `tainted_far`, `tainted_tight`.  The instances `clock_law` and
`coord_counter` are single runs.

THE COST IDENTITY.  For an entry that is untouched (`Far`) along a run from `t` to `v`, going from index `p` to index
`j`, with `a`, `a'` the first entries of `t`, `v`:

  (number of calls of potential-0 terms) − Σ (ex c − 1 over the other calls) = p − j + ex a − ex a'.

In Lean this is `far_exact` (`j + ex a' + |calls| = p + ex a + Σ ex c`), from the three exact equalities `ex_run`,
`far_trk`, `len_run`; `far_cost` is its inequality form.  Without the term `− ex a'` the bound is false: `coord_counter` brings
an entry from index 3 to index 2 with no call of a potential-0 term, while `3 − 2 + ex a = 1`.

* `Run ms cs t v` (`run_of_hd`, `Run.hd`, `Run.apps`): a head run with its widths `ms` and its CALLS `cs` (for every step
  of width 0, the pair (second entry, third entry)).
* Position map.  `step_get`: the old third entry `c` (index 2) stands at index `m`, an old entry at index `i ≥ 3` at
  `i + m − 1`, the same term.  `step_new`: the new list is `args a ++ c :: b c :: r`.  (`nx m 0`, `nx m 1` are junk
  values, never used: `trk` gives `none` there.)  `nx_lt`: an index goes down exactly at a step of width 0, or, for
  the third entry only, of width 1.  `nx_front`: an entry reaches index 0 (is CALLED) only as the third entry at a step
  of width 0, and index 1 (is WRAPPED) only as the third entry at a step of width 1.  `trk_order`, `queue`: tracked
  entries keep their order and the gap between two of them never shrinks.
* `far_trk`: an untouched entry at index `i` ends at `i + Σ ms − |ms|`.  `no_free_return`: an entry still on the spine
  at index `≥ 2` came nearer by at most the number of steps of width 0.
* The potential.  `ex x = ex (first entry) + (#entries − 1)`, down the chain of first entries, 0 at an atom
  (`ex_first`).  `ex_run`: a step of width `≥ 1` keeps the potential of the whole term; a step of width 0 changes it by
  `ex c − 1`, `c` the called term.  `comb_of_ex`, `ex_of_comb`: potential 0 = `Comb` (an atom, or an atom applied to a
  `Comb`); `pure_gain`: in pure S these are `S`, `S S`, `S (S S)`, …  (`rc d`).
* Right spine.  `last_step`: the last entry is kept, or (spine of length 3) replaced by `b ⬝ (last entry)`;
  `last_index`: the new number of entries; `rl_step`, `rl_hd`: the rightmost leaf is invariant along head runs.
* Marked.  `tainted_calls`: from an `Inv` start, at a call whose second entry contains `K`, the called term contains
  `K` or is `σ`-headed.  `tainted_gains`: if moreover every call's second entry contains `K`, `σ` is an application of
  potential `≥ 1` and the run ends `S`-headed, at most one call has a called term of potential 0; `tainted_tight`: the
  bound 1 is attained.  `comb_call_clean`: a call of a PURE right comb has a `K`-free second entry.

Places.  `Adjacency` counts places from 1: place `q` of the term is index `q − 1` here.  Counted behind a head part `h`
whose arguments are entries of the spine (as in `Adjacency`'s fire lemmas), place `q` relative to `h` is index
`|args h| + q − 1`.

WHAT THIS IS NOT.  `queue` concerns the ORIGINAL entries only: new entries (the arguments of the first entry, and
`b c`) are inserted in front of or among them, and nothing here says that an entry ever reaches the front.  The
potential balance is a bound; in the examples it does not force the gains that occur.  The right-spine law is for head
`S`-steps only (a `K` with exactly two arguments drops the last entry).  The marked results hold in `PassiveNoGo`'s
model only, and they do NOT say that the spine shortens only under a clean head part: `tainted_tight` is a gaining
call behind the second entry `K`.  No claim about universality.

AFTER REVIEW.  All statements in this module were checked by hand against their docstrings; they hold.  Corrections
to readings of them:
(1) `far_cost` contains the potential of the FINAL first entry.  The rule "bringing an entry from index p to index 2
needs at least p − 2 + ex a calls of potential-0 terms" is false without it.  One step,
`S S b (S S S) z → S (S S S) (b (S S S)) z`, brings z from 3 to 2 with no potential-0 call (`coord_counter`).  The
correct form is p − 2 + ex a − ex a', with a and a' the first entries at the start and at the first arrival at
index 2.  The exact identity is: (potential-0 calls) − Σ(ex c − 1 over the other calls) = p − j + ex a − ex a' for an
untouched entry.
(2) In the marked model a gaining call can stand behind a K-containing second entry when the called comb contains K:
`S S K K K → S K (K K) K` from an `Inv` start with σ = S S S (`tainted_tight`).  `tainted_gains`' bound 1 is attained,
and the gaining call is the last one (shown in the proof; not part of the statement).  `comb_call_clean` concerns pure
right combs only.
(3) A passenger that keeps a fixed place relative to the current head is, in the examples checked by hand (the numeral
units of `ForLoop`, the first layer of the compare walk, the letters of `WordReader`), the THIRD entry at an opening
step (c ↦ m: it lands directly behind the opened arguments).  The potential balance does not force this.  Untouched
entries drift by exactly Σ(m − 1).  In a compare layer both calls cost (potentials 3 and ex A + 2), hence 4 places per
layer.
(4) `queue` concerns the original entries only.  New entries (the arguments of the first entry, and b c) are inserted
in front of or among them.
(5) Right-spine law, in this module's language: the last entry is kept (spine ≥ 4) or replaced by (second entry) ⬝
(last entry) (spine = 3), so the rightmost leaf is invariant along head S-runs.  This is false for K-steps with exactly
two arguments.
-/

namespace SpineQueue
open GrowthWall (hd args hd_on args_on on_hd_args hdS_hd)
open ParityReader (hdS)
open ParityStack (Hd)
open SteeredLoop (on)
open Adjacency (step_entries hd1 args_onS)
open PassiveNoGo (Inv Cl Pre tK tK_app not_tK)
open FreeRound (hasK)

/-! ## Widths and calls of a run -/

/-- The sum of the widths. -/
def tot : List Nat → Nat
  | [] => 0
  | m :: ms => m + tot ms

/-- The number of steps of width 0. -/
def zeros : List Nat → Nat
  | [] => 0
  | 0 :: ms => zeros ms + 1
  | (_ + 1) :: ms => zeros ms

/-- `Run ms cs t v`: a head run from `t` to `v`; `ms` = the widths of its steps (number of arguments of the first
entry); `cs` = the CALLS: for every step of width 0 (first entry an atom), the pair (second entry, third entry). -/
inductive Run : List Nat → List (Term × Term) → Term → Term → Prop
  | refl (t : Term) : Run [] [] t t
  | wide {w : Nat} {ms : List Nat} {cs : List (Term × Term)} {t t₁ v a : Term} {l : List Term} :
      step? t = some t₁ → hdS t = true → args t = a :: l → (args a).length = w + 1 → Run ms cs t₁ v →
      Run ((w + 1) :: ms) cs t v
  | call {ms : List Nat} {cs : List (Term × Term)} {t t₁ v a b c : Term} {r : List Term} :
      step? t = some t₁ → hdS t = true → args t = a :: b :: c :: r → args a = [] → Run ms cs t₁ v →
      Run (0 :: ms) ((b, c) :: cs) t v

theorem Run.hd {ms : List Nat} {cs : List (Term × Term)} {t v : Term} (h : Run ms cs t v) : Hd ms.length t v := by
  induction h with
  | refl _ => exact .refl _
  | wide h1 hs _ _ _ ih => exact .step h1 hs ih
  | call h1 hs _ _ _ ih => exact .step h1 hs ih

theorem step_inv {t t₁ : Term} (h1 : step? t = some t₁) (hs : hdS t = true) :
    ∃ a b c r, args t = a :: b :: c :: r ∧ args t₁ = args a ++ c :: (b ⬝ c) :: r ∧
      t = on S (a :: b :: c :: r) ∧ t₁ = on a (c :: (b ⬝ c) :: r) := by
  obtain ⟨a, b, c, r, ht, hu, -, hargs⟩ := step_entries hs h1
  exact ⟨a, b, c, r, by rw [ht, args_onS], hargs, ht, hu⟩

/-- Every head run has its widths and calls. -/
theorem run_of_hd {n : Nat} {t v : Term} (h : Hd n t v) : ∃ ms cs, ms.length = n ∧ Run ms cs t v := by
  induction h with
  | refl t => exact ⟨[], [], rfl, .refl t⟩
  | @step n t t₁ t' h1 hs _ ih =>
    obtain ⟨ms, cs, hl, hr⟩ := ih
    obtain ⟨a, b, c, r, ha, -, -, -⟩ := step_inv h1 hs
    cases hw : (args a).length with
    | zero =>
      have e : args a = [] := List.eq_nil_of_length_eq_zero hw
      exact ⟨0 :: ms, (b, c) :: cs, by simp [hl], .call h1 hs ha e hr⟩
    | succ w => exact ⟨(w + 1) :: ms, cs, by simp [hl], .wide h1 hs ha hw hr⟩

/-! ## The position map -/

/-- Where the entry at index `i ≥ 2` stands after a step of width `m`.  The values at `0` and `1` are junk (those
entries leave the spine; `trk` never uses them). -/
def nx (m : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => m
  | i + 3 => i + 2 + m

/-- Tracking an entry through steps of widths `ms`: `none` once it has left the spine (it was first or second entry
at a step). -/
def trk : List Nat → Nat → Option Nat
  | [], i => some i
  | _ :: _, 0 => none
  | _ :: _, 1 => none
  | m :: ms, i + 2 => trk ms (nx m (i + 2))

theorem get_app (A B : List Term) (k : Nat) : (A ++ B)[A.length + k]? = B[k]? := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- **One step.**  The old entry at index `i + 2` is the new entry at index `nx m (i + 2)`: the third entry `c` goes
to index `m`, an entry at index `i ≥ 3` goes to `i + m - 1`. -/
theorem step_get {t t₁ a : Term} {l : List Term} (h1 : step? t = some t₁) (hs : hdS t = true)
    (ha : args t = a :: l) (i : Nat) : (args t₁)[nx (args a).length (i + 2)]? = (args t)[i + 2]? := by
  obtain ⟨a', b, c, r, e, hu, -, -⟩ := step_inv h1 hs
  rw [e] at ha
  injection ha with e1 _
  subst e1
  rw [hu, e]
  cases i with
  | zero =>
    have h := get_app (args a') (c :: (b ⬝ c) :: r) 0
    simpa [nx] using h
  | succ k =>
    have h := get_app (args a') (c :: (b ⬝ c) :: r) (k + 2)
    have e2 : nx (args a').length (k + 1 + 2) = (args a').length + (k + 2) := by
      show k + 2 + (args a').length = _
      omega
    rw [e2, h]
    rfl

/-- The new entries: the arguments of `a` in front, then `c`, then the one new term `b c`. -/
theorem step_new {t t₁ : Term} (h1 : step? t = some t₁) (hs : hdS t = true) :
    ∃ a b c r, args t = a :: b :: c :: r ∧ args t₁ = args a ++ c :: (b ⬝ c) :: r ∧
      (args t₁)[(args a).length]? = some c ∧ (args t₁)[(args a).length + 1]? = some (b ⬝ c) := by
  obtain ⟨a, b, c, r, e, hu, -, -⟩ := step_inv h1 hs
  refine ⟨a, b, c, r, e, hu, ?_, ?_⟩
  · have h := get_app (args a) (c :: (b ⬝ c) :: r) 0
    rw [hu]; simpa using h
  · have h := get_app (args a) (c :: (b ⬝ c) :: r) 1
    rw [hu]; simpa using h

/-- **A run.**  A tracked entry is the same term at its new index. -/
theorem trk_entry {ms : List Nat} {cs : List (Term × Term)} {t v : Term} (h : Run ms cs t v) :
    ∀ i j, trk ms i = some j → (args v)[j]? = (args t)[i]? := by
  induction h with
  | refl t =>
    intro i j e
    simp only [trk, Option.some.injEq] at e
    rw [e]
  | wide h1 hs ha hw _ ih =>
    intro i j e
    match i, e with
    | 0, e => simp [trk] at e
    | 1, e => simp [trk] at e
    | i + 2, e =>
      rw [← step_get h1 hs ha i, hw]
      exact ih _ _ e
  | call h1 hs ha hw _ ih =>
    intro i j e
    match i, e with
    | 0, e => simp [trk] at e
    | 1, e => simp [trk] at e
    | i + 2, e =>
      rw [← step_get h1 hs ha i, hw]
      exact ih _ _ e

/-- **When an entry comes nearer.**  Its index goes down exactly at a step of width 0, or (the third entry only) at a
step of width 1.  An entry at index `≥ 3` then goes down by one; the third entry goes to index 0 (width 0) or to
index 1 (width 1). -/
theorem nx_lt (m i : Nat) : nx m (i + 2) < i + 2 ↔ (m = 0 ∨ (i = 0 ∧ m = 1)) := by
  cases i with
  | zero =>
    show m < 2 ↔ (m = 0 ∨ (0 = 0 ∧ m = 1))
    constructor
    · intro h
      match m, h with
      | 0, _ => exact .inl rfl
      | 1, _ => exact .inr ⟨rfl, rfl⟩
      | _ + 2, h => exact absurd h (by omega)
    · rintro (h | ⟨-, h⟩) <;> subst h <;> decide
  | succ k =>
    show k + 2 + m < k + 1 + 2 ↔ (m = 0 ∨ (k + 1 = 0 ∧ m = 1))
    constructor
    · intro h
      exact .inl (by omega)
    · rintro (h | ⟨h, -⟩)
      · subst h; exact Nat.lt_succ_self _
      · cases h

/-- A tracked entry reaches index 0 (is CALLED) only as the third entry at a step of width 0, and index 1 (is
WRAPPED: becomes the second entry) only as the third entry at a step of width 1.  (New entries are not tracked.) -/
theorem nx_front (m i : Nat) : (nx m (i + 2) = 0 ↔ (i = 0 ∧ m = 0)) ∧ (nx m (i + 2) = 1 ↔ (i = 0 ∧ m = 1)) := by
  cases i with
  | zero =>
    show (m = 0 ↔ (0 = 0 ∧ m = 0)) ∧ (m = 1 ↔ (0 = 0 ∧ m = 1))
    exact ⟨⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩, ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩⟩
  | succ k =>
    show (k + 2 + m = 0 ↔ (k + 1 = 0 ∧ m = 0)) ∧ (k + 2 + m = 1 ↔ (k + 1 = 0 ∧ m = 1))
    exact ⟨⟨fun h => absurd h (by omega), fun h => absurd h.1 (Nat.succ_ne_zero _)⟩,
      ⟨fun h => absurd h (by omega), fun h => absurd h.1 (Nat.succ_ne_zero _)⟩⟩

theorem nx_gap (m : Nat) : ∀ i i', i < i' → nx m (i + 2) + i' ≤ nx m (i' + 2) + i
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, k + 1, _ => by show m + (k + 1) ≤ k + 2 + m + 0; omega
  | p + 1, k + 1, h => by show p + 2 + m + (k + 1) ≤ k + 2 + m + (p + 1); omega

/-- **THE QUEUE.**  Tracked entries keep their order, and the gap between two of them never shrinks (it grows by one
each time the front one is the third entry: the new `b c` is put directly behind it). -/
theorem trk_order : ∀ (ms : List Nat) (i i' j j' : Nat), i < i' → trk ms i = some j → trk ms i' = some j' →
    j + i' ≤ j' + i
  | [], i, i', j, j', h, e, e' => by
    simp only [trk, Option.some.injEq] at e e'
    omega
  | m :: ms, 0, _, _, _, _, e, _ => by simp [trk] at e
  | m :: ms, 1, _, _, _, _, e, _ => by simp [trk] at e
  | m :: ms, _ + 2, 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | m :: ms, _ + 2, 1, _, _, h, _, _ => by omega
  | m :: ms, p + 2, q + 2, j, j', h, e, e' => by
    have hpq : p < q := by omega
    have g := nx_gap m p q hpq
    have ih := trk_order ms (nx m (p + 2)) (nx m (q + 2)) j j' (by omega) e e'
    omega

/-- What stands behind a tracked entry is tracked too. -/
theorem trk_behind : ∀ (ms : List Nat) (i i' j : Nat), i ≤ i' → trk ms i = some j → ∃ j', trk ms i' = some j'
  | [], _, i', _, _, _ => ⟨i', rfl⟩
  | m :: ms, 0, _, _, _, e => by simp [trk] at e
  | m :: ms, 1, _, _, _, e => by simp [trk] at e
  | m :: ms, _ + 2, 0, _, h, _ => absurd h (by omega)
  | m :: ms, _ + 2, 1, _, h, _ => absurd h (by omega)
  | m :: ms, p + 2, q + 2, j, h, e => by
    rcases Nat.lt_or_ge p q with hpq | hpq
    · have g := nx_gap m p q hpq
      exact trk_behind ms (nx m (p + 2)) (nx m (q + 2)) j (by omega) e
    · have : p = q := by omega
      subst this
      exact ⟨j, e⟩

/-- **Nothing is skipped** (among the original entries): while an entry in front is still on the spine at index
`≥ 2`, an original entry behind it stands at index `≥ 3`, and the gap has not shrunk.  New entries are not covered:
they are inserted in front of or among the original ones. -/
theorem queue (ms : List Nat) (i i' j : Nat) (h : i < i') (e : trk ms i = some j) (hj : 2 ≤ j) :
    ∃ j', trk ms i' = some j' ∧ 3 ≤ j' ∧ j + i' ≤ j' + i := by
  obtain ⟨j', e'⟩ := trk_behind ms i i' j (Nat.le_of_lt h) e
  have g := trk_order ms i i' j j' h e e'
  exact ⟨j', e', by omega, g⟩

/-! ## The exact position of an untouched entry -/

/-- The entry at index `i` is untouched by the steps of widths `ms`: it stands at index ≥ 3 before each of them. -/
def Far : List Nat → Nat → Prop
  | [], _ => True
  | m :: ms, i + 3 => Far ms (i + 2 + m)
  | _ :: _, _ => False

/-- An untouched entry at index `i` is, after the steps of widths `ms`, at index `i + Σ ms - |ms|`. -/
theorem far_trk : ∀ (ms : List Nat) (i : Nat), Far ms i → ∃ j, trk ms i = some j ∧ j + ms.length = i + tot ms
  | [], i, _ => ⟨i, rfl, rfl⟩
  | m :: ms, 0, h => absurd h (by simp [Far])
  | m :: ms, 1, h => absurd h (by simp [Far])
  | m :: ms, 2, h => absurd h (by simp [Far])
  | m :: ms, i + 3, h => by
    obtain ⟨j, e, hj⟩ := far_trk ms (i + 2 + m) h
    refine ⟨j, e, ?_⟩
    simp only [List.length_cons, tot]
    omega

/-- **No free return.**  An entry that is still on the spine at index `j ≥ 2` has come nearer by at most the number
of steps of width 0 (touched or not). -/
theorem no_free_return : ∀ (ms : List Nat) (i j : Nat), trk ms i = some j → 2 ≤ j → i ≤ j + zeros ms
  | [], i, j, e, _ => by
    simp only [trk, Option.some.injEq] at e
    omega
  | m :: ms, 0, _, e, _ => by simp [trk] at e
  | m :: ms, 1, _, e, _ => by simp [trk] at e
  | 0 :: [], 2, j, e, hj => by
    have : (0 : Nat) = j := by simpa [trk, nx] using e
    omega
  | 0 :: _ :: _, 2, j, e, hj => by simp [trk, nx] at e
  | 1 :: [], 2, j, e, hj => by
    have : (1 : Nat) = j := by simpa [trk, nx] using e
    omega
  | 1 :: _ :: _, 2, j, e, hj => by simp [trk, nx] at e
  | (m + 2) :: ms, 2, j, e, hj => by
    have ih := no_free_return ms (m + 2) j e hj
    show 2 ≤ j + zeros ms
    omega
  | 0 :: ms, i + 3, j, e, hj => by
    have ih := no_free_return ms (i + 2 + 0) j e hj
    show i + 3 ≤ j + (zeros ms + 1)
    omega
  | (m + 1) :: ms, i + 3, j, e, hj => by
    have ih := no_free_return ms (i + 2 + (m + 1)) j e hj
    show i + 3 ≤ j + zeros ms
    omega

/-- The length of the spine. -/
theorem len_run {ms : List Nat} {cs : List (Term × Term)} {t v : Term} (h : Run ms cs t v) :
    (args v).length + ms.length = (args t).length + tot ms := by
  induction h with
  | refl _ => rfl
  | wide h1 hs ha hw _ ih =>
    obtain ⟨a', b, c, r, e, hu, -, -⟩ := step_inv h1 hs
    rw [e] at ha; injection ha with e1 _; subst e1
    rw [hu] at ih
    simp only [List.length_append, List.length_cons, tot, e] at ih ⊢
    omega
  | call h1 hs ha hw _ ih =>
    obtain ⟨a', b, c, r, e, hu, -, -⟩ := step_inv h1 hs
    rw [e] at ha; injection ha with e1 _; subst e1
    rw [hu, hw] at ih
    simp only [List.length_append, List.length_cons, List.length_nil, tot, e] at ih ⊢
    omega

/-! ## The control law and the potential -/

/-- **CONTROL.**  After a step whose first entry `a` has arguments `y :: l`, the next first entry is `y`. -/
theorem next_wide {t t₁ a y : Term} {l l' : List Term} (h1 : step? t = some t₁) (hs : hdS t = true)
    (ha : args t = a :: l) (hy : args a = y :: l') : ∃ l'', args t₁ = y :: l'' := by
  obtain ⟨a', b, c, r, e, hu, -, -⟩ := step_inv h1 hs
  rw [e] at ha; injection ha with e1 _; subst e1
  exact ⟨l' ++ c :: (b ⬝ c) :: r, by rw [hu, hy]; rfl⟩

/-- **CONTROL.**  After a step of width 0 the next first entry is the old THIRD entry `c`, and `b c` stands behind. -/
theorem next_call {t t₁ a b c : Term} {r : List Term} (h1 : step? t = some t₁) (hs : hdS t = true)
    (ha : args t = a :: b :: c :: r) (h0 : args a = []) : args t₁ = c :: (b ⬝ c) :: r := by
  obtain ⟨a', b', c', r', e, hu, -, -⟩ := step_inv h1 hs
  rw [e] at ha
  injection ha with e1 e2; injection e2 with e2 e3; injection e3 with e3 e4
  subst e1 e2 e3 e4
  rw [hu, h0]; rfl

/-- **THE POTENTIAL**: the number of entries less one, plus the same for the first entry, and so on down the chain of
first entries; an atom counts 0.  (`ex (S (S (… S))) = 0`.) -/
def ex : Term → Nat
  | (f₁ ⬝ f₂) ⬝ _ => ex (f₁ ⬝ f₂) + 1
  | S ⬝ y => ex y
  | K ⬝ y => ex y
  | I ⬝ y => ex y
  | _ => 0

theorem args_ne (f y : Term) : args (f ⬝ y) ≠ [] := by
  show args f ++ [y] ≠ []
  simp

theorem ex_atom : ∀ {x : Term}, args x = [] → ex x = 0
  | S, _ => rfl
  | K, _ => rfl
  | I, _ => rfl
  | f ⬝ y, h => absurd h (args_ne f y)

theorem ex_first : ∀ {x y : Term} {l : List Term}, args x = y :: l → ex x = ex y + l.length
  | S, _, _, h => by cases h
  | K, _, _, h => by cases h
  | I, _, _, h => by cases h
  | S ⬝ z, y, l, h => by cases h; rfl
  | K ⬝ z, y, l, h => by cases h; rfl
  | I ⬝ z, y, l, h => by cases h; rfl
  | (f₁ ⬝ f₂) ⬝ z, y, l, h => by
    have h' : args (f₁ ⬝ f₂) ++ [z] = y :: l := h
    cases hf : args (f₁ ⬝ f₂) with
    | nil => exact absurd hf (args_ne f₁ f₂)
    | cons y' l' =>
      rw [hf] at h'
      injection h' with e1 e2
      subst e1
      have ih := ex_first hf
      show ex (f₁ ⬝ f₂) + 1 = _
      have e3 : (l' ++ [z]).length = l'.length + 1 := by simp
      rw [ih, ← e2]
      exact congrArg (ex y' + ·) e3.symm

/-- The sum of the potentials of the called terms. -/
def sumex : List (Term × Term) → Nat
  | [] => 0
  | p :: cs => ex p.2 + sumex cs

/-- The number of calls whose called term has potential 0. -/
def gains : List (Term × Term) → Nat
  | [] => 0
  | p :: cs => (match ex p.2 with | 0 => 1 | _ + 1 => 0) + gains cs

theorem gains_le : ∀ cs : List (Term × Term), cs.length ≤ sumex cs + gains cs
  | [] => Nat.le_refl _
  | p :: cs => by
    have ih := gains_le cs
    show cs.length + 1 ≤ ex p.2 + sumex cs + ((match ex p.2 with | 0 => 1 | _ + 1 => 0) + gains cs)
    cases ex p.2 with
    | zero => show cs.length + 1 ≤ 0 + sumex cs + (1 + gains cs); omega
    | succ k => show cs.length + 1 ≤ k + 1 + sumex cs + (0 + gains cs); omega

/-- **THE BALANCE (exact).**  The potential of the whole term is unchanged by every step of width ≥ 1; a step of width
0 changes it by `ex c - 1`, `c` the third entry, which is called. -/
theorem ex_run {ms : List Nat} {cs : List (Term × Term)} {t v : Term} (h : Run ms cs t v) :
    ex v + cs.length = ex t + sumex cs := by
  induction h with
  | refl _ => rfl
  | @wide w ms cs t t₁ v a l h1 hs ha hw _ ih =>
    obtain ⟨a', b, c, r, e, hu, -, -⟩ := step_inv h1 hs
    rw [e] at ha; injection ha with e1 _; subst e1
    cases hy : args a' with
    | nil => rw [hy] at hw; cases hw
    | cons y l' =>
      have e1 : ex t = ex a' + (b :: c :: r).length := ex_first e
      have e2 : ex a' = ex y + l'.length := ex_first hy
      have e3 : ex t₁ = ex y + (l' ++ c :: (b ⬝ c) :: r).length := ex_first (by rw [hu, hy]; rfl)
      simp only [List.length_append, List.length_cons] at e1 e3
      omega
  | @call ms cs t t₁ v a b c r h1 hs ha h0 _ ih =>
    have hu := next_call h1 hs ha h0
    have e1 : ex t = ex a + (b :: c :: r).length := ex_first ha
    have e2 : ex a = 0 := ex_atom h0
    have e3 : ex t₁ = ex c + ((b ⬝ c) :: r).length := ex_first hu
    simp only [List.length_cons] at e1 e3
    show ex v + (cs.length + 1) = ex t + (ex c + sumex cs)
    omega

/-- **RETURN COSTS COMB CALLS.**  With `a`, `a'` the first entries of `t`, `v`: the spine gets shorter by at most the
number of calls of potential-0 terms, less the potential of `a`, plus the potential of `a'`. -/
theorem return_cost {ms : List Nat} {cs : List (Term × Term)} {t v a a' : Term} {l l' : List Term}
    (h : Run ms cs t v) (ha : args t = a :: l) (ha' : args v = a' :: l') :
    l.length + ex a ≤ l'.length + ex a' + gains cs := by
  have e := ex_run h
  have e1 := ex_first ha
  have e2 := ex_first ha'
  have g := gains_le cs
  omega

/-- The same for an untouched entry: from index `i` to index `j` costs at least `i + ex a - j - ex a'` calls of
potential-0 terms (`a`, `a'` the first entries at the start and at the end). -/
theorem far_cost {ms : List Nat} {cs : List (Term × Term)} {t v a a' : Term} {l l' : List Term} {i : Nat}
    (h : Run ms cs t v) (ha : args t = a :: l) (ha' : args v = a' :: l') (hf : Far ms i) :
    ∃ j, trk ms i = some j ∧ i + ex a ≤ j + ex a' + gains cs ∧ j + ms.length = i + tot ms := by
  obtain ⟨j, e, hj⟩ := far_trk ms i hf
  have hl := len_run h
  have hc := return_cost h ha ha'
  rw [ha, ha'] at hl
  simp only [List.length_cons] at hl
  exact ⟨j, e, by omega, hj⟩

/-- **THE COST IDENTITY** for an untouched entry, from index `i` to index `j`: `j + ex a' + |calls| = i + ex a +
Σ ex c`.  Since `|calls| − Σ ex c = (calls of potential 0) − Σ (ex c − 1 over the other calls)`, this is
(potential-0 calls) − Σ (ex c − 1 over the other calls) = i − j + ex a − ex a'. -/
theorem far_exact {ms : List Nat} {cs : List (Term × Term)} {t v a a' : Term} {l l' : List Term} {i : Nat}
    (h : Run ms cs t v) (ha : args t = a :: l) (ha' : args v = a' :: l') (hf : Far ms i) :
    ∃ j, trk ms i = some j ∧ j + ex a' + cs.length = i + ex a + sumex cs := by
  obtain ⟨j, e, hj⟩ := far_trk ms i hf
  have hl := len_run h
  have he := ex_run h
  have e1 := ex_first ha
  have e2 := ex_first ha'
  rw [ha, ha'] at hl
  simp only [List.length_cons] at hl
  exact ⟨j, e, by omega⟩

/-! ## Potential 0 = right comb -/

/-- An atom, or an atom applied to a `Comb`. -/
inductive Comb : Term → Prop
  | atom {x : Term} : args x = [] → Comb x
  | app {h y : Term} : args h = [] → Comb y → Comb (h ⬝ y)

theorem comb_of_ex : ∀ {c : Term}, ex c = 0 → Comb c
  | S, _ => .atom rfl
  | K, _ => .atom rfl
  | I, _ => .atom rfl
  | S ⬝ y, h => .app rfl (comb_of_ex (c := y) h)
  | K ⬝ y, h => .app rfl (comb_of_ex (c := y) h)
  | I ⬝ y, h => .app rfl (comb_of_ex (c := y) h)
  | (f₁ ⬝ f₂) ⬝ y, h => by
    have h' : ex (f₁ ⬝ f₂) + 1 = 0 := h
    exact absurd h' (Nat.succ_ne_zero _)

theorem ex_of_comb {c : Term} (h : Comb c) : ex c = 0 := by
  induction h with
  | atom h => exact ex_atom h
  | @app hh y h0 _ ih =>
    match hh, h0 with
    | S, _ => exact ih
    | K, _ => exact ih
    | I, _ => exact ih
    | f ⬝ z, h0 => exact absurd h0 (args_ne f z)

/-- The pure right combs. -/
def rc : Nat → Term
  | 0 => S
  | d + 1 => S ⬝ rc d

theorem ex_rc : ∀ d, ex (rc d) = 0
  | 0 => rfl
  | d + 1 => ex_rc d

/-- In pure S the terms of potential 0 are exactly `S`, `S S`, `S (S S)`, … -/
theorem pure_gain {c : Term} (hp : PureS c) (h : ex c = 0) : ∃ d, c = rc d := by
  have hc := comb_of_ex h
  induction hc with
  | atom h0 =>
    cases hp with
    | S => exact ⟨0, rfl⟩
    | app _ _ => exact absurd h0 (args_ne _ _)
  | @app hh y h0 _ ih =>
    obtain ⟨hp1, hp2⟩ := hp.app_inv
    obtain ⟨d, rfl⟩ := ih hp2 (by
      match hh, h0 with
      | S, _ => exact h
      | K, _ => exact h
      | I, _ => exact h
      | f ⬝ z, h0 => exact absurd h0 (args_ne f z))
    cases hp1 with
    | S => exact ⟨d + 1, rfl⟩
    | app _ _ => exact absurd h0 (args_ne _ _)

/-- The price list (the potential of the called term, less one, is what the call adds to the spine). -/
theorem ex_table (P a Q H : Term) :
    ex S = 0 ∧ ex (S ⬝ S) = 0 ∧ ex Launch.T3 = 0 ∧ ex (PausedCounter.un P) = 1 ∧ ex (S ⬝ S ⬝ Q) = 1 ∧
    ex (S ⬝ P ⬝ a) = ex P + 1 ∧ ex (S ⬝ PausedCounter.un P ⬝ a) = 2 ∧ ex (S ⬝ S ⬝ S ⬝ H) = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Carrying further entries; calls; the stack -/

theorem Run.apps {ms : List Nat} {cs : List (Term × Term)} {t v : Term} (h : Run ms cs t v) (s : List Term) :
    Run ms cs (on t s) (on v s) := by
  induction h with
  | refl _ => exact .refl _
  | wide h1 hs ha hw _ ih =>
    exact .wide (GrowthWall.step_on h1 s) (ParityReader.hdS_foldl s hs) (by rw [args_on, ha]; rfl) hw ih
  | call h1 hs ha h0 _ ih =>
    exact .call (GrowthWall.step_on h1 s) (ParityReader.hdS_foldl s hs) (by rw [args_on, ha]; rfl) h0 ih

theorem hd_step {t t₁ a : Term} {l : List Term} (h1 : step? t = some t₁) (hs : hdS t = true) (ha : args t = a :: l) :
    hd t₁ = hd a := by
  obtain ⟨a', b, c, r, ht, -, hh, -⟩ := step_entries hs h1
  have e : args t = a' :: b :: c :: r := by rw [ht, args_onS]
  rw [e] at ha; injection ha with e1 _; subst e1
  exact hh

/-- At a call that is followed by an `S`-headed term the first entry is the atom `S`. -/
theorem call_is_S {t t₁ a : Term} {l : List Term} (h1 : step? t = some t₁) (hs : hdS t = true) (ha : args t = a :: l)
    (h0 : args a = []) (h2 : hdS t₁ = true) : a = S := by
  have e := hd_step h1 hs ha
  have h3 := hdS_hd h2
  rw [e] at h3
  match a, h0, h3 with
  | S, _, _ => rfl
  | K, _, h3 => cases h3
  | I, _, h3 => cases h3
  | f ⬝ z, h0, _ => exact absurd h0 (args_ne f z)

/-- **"An entry at a place growing with `k` is not brought forward" is false without a hypothesis on the calls.**
`k` atoms `S` in front of `z`: `k` steps of width 0, each calling the comb `S`; `z` comes from index `k + 2` to
index 2. -/
theorem stack_return (z : Term) (r : List Term) : ∀ (k : Nat) (b : Term), ∃ b',
    Hd k (on S (S :: b :: (List.replicate k S ++ z :: r))) (on S (S :: b' :: z :: r))
  | 0, b => ⟨b, .refl _⟩
  | k + 1, b => by
    obtain ⟨b', h⟩ := stack_return z r k (b ⬝ S)
    exact ⟨b', (hd1 S b S (List.replicate k S ++ z :: r)).trans h |>.cast (by omega)⟩

/-- The rule "from index `p` to index 2 needs at least `p − 2 + ex a` calls of potential-0 terms" (without the term
`− ex a'`) is false: one call of a potential-1 term brings the entry at index 3 to index 2 with NO call of a
potential-0 term, while `3 - 2 + ex S = 1`. -/
theorem coord_counter (b z : Term) :
    Run [0] [(b, S ⬝ S ⬝ S)] (S ⬝ S ⬝ b ⬝ (S ⬝ S ⬝ S) ⬝ z) (S ⬝ (S ⬝ S ⬝ S) ⬝ (b ⬝ (S ⬝ S ⬝ S)) ⬝ z) ∧
    Far [0] 3 ∧ trk [0] 3 = some 2 ∧ (args (S ⬝ (S ⬝ S ⬝ S) ⬝ (b ⬝ (S ⬝ S ⬝ S)) ⬝ z))[2]? = some z ∧
    gains [(b, S ⬝ S ⬝ S)] = 0 ∧ 3 - 2 + ex S = 1 ∧ ex (S ⬝ S ⬝ S) = 1 :=
  ⟨.call rfl rfl rfl rfl (.refl _), trivial, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The right spine -/

theorem gl : ∀ (l : List Term) (x : Term), (l ++ [x]).getLast? = some x
  | [], _ => rfl
  | [_], _ => rfl
  | y :: z :: l, x => by
    have := gl (z :: l) x
    exact this

/-- **The last entry is kept or wrapped by the second entry.** -/
theorem last_step {t t₁ : Term} (h1 : step? t = some t₁) (hs : hdS t = true) :
    ∃ b x, (args t).getLast? = some x ∧
      ((args t₁).getLast? = some x ∨ (args t₁).getLast? = some (b ⬝ x)) := by
  obtain ⟨a, b, c, r, e, hu, -, -⟩ := step_new h1 hs
  refine ⟨b, ?_⟩
  rw [e, hu]
  rcases List.eq_nil_or_concat r with rfl | ⟨r', x, rfl⟩
  · exact ⟨c, by simp, .inr (by simp)⟩
  · exact ⟨x, by rw [List.concat_eq_append, ← List.cons_append, ← List.cons_append, ← List.cons_append, gl],
      .inl (by rw [List.concat_eq_append, ← List.cons_append, ← List.cons_append, ← List.append_assoc, gl])⟩

/-- The rightmost leaf. -/
def rl : Term → Term
  | _ ⬝ x => rl x
  | t => t

theorem rl_on : ∀ (l : List Term) (h x : Term), rl (on h (l ++ [x])) = rl x
  | [], _, _ => rfl
  | y :: l, h, x => rl_on l (h ⬝ y) x

theorem rl_last (t : Term) : ∀ x, (args t).getLast? = some x → rl t = rl x := by
  intro x hx
  obtain ⟨l, hl⟩ : ∃ l, args t = l ++ [x] := by
    rcases List.eq_nil_or_concat (args t) with h | ⟨l, y, h⟩
    · rw [h] at hx; cases hx
    · rw [h] at hx; simp at hx; subst hx; exact ⟨l, by simpa using h⟩
  have e := GrowthWall.on_hd_args t
  rw [hl] at e
  rw [← e, rl_on]

/-- **The rightmost leaf never changes** at a head step. -/
theorem rl_step {t t₁ : Term} (h1 : step? t = some t₁) (hs : hdS t = true) : rl t₁ = rl t := by
  obtain ⟨b, x, hx, h | h⟩ := last_step h1 hs
  · rw [rl_last t₁ x h, rl_last t x hx]
  · rw [rl_last t₁ _ h, rl_last t x hx]; rfl

/-- The rightmost leaf is invariant along every head run. -/
theorem rl_hd {n : Nat} {t v : Term} (h : Hd n t v) : rl v = rl t := by
  induction h with
  | refl _ => rfl
  | step h1 hs _ ih => rw [ih, rl_step h1 hs]

/-- In the index language: the number of entries after a step whose first entry is `a`.  With `n = |args t|`, the
last index `n - 1` goes to `n - 1 + m - 1` when `n ≥ 4` (an untouched entry, `step_get`); when `n = 3` the new last
entry is `b ⬝ (old last)` (`last_step`). -/
theorem last_index {t t₁ a : Term} {l : List Term} (h1 : step? t = some t₁) (hs : hdS t = true)
    (ha : args t = a :: l) : (args t₁).length + 1 = (args t).length + (args a).length := by
  obtain ⟨a', b, c, r, e, hu, -, -⟩ := step_new h1 hs
  rw [e] at ha; injection ha with e1 _; subst e1
  rw [hu, e]; simp; omega

/-! ## The marked version (the model of `PassiveNoGo`: stored copies are `K`) -/

theorem hasK_rc : ∀ d, hasK (rc d) = false
  | 0 => rfl
  | d + 1 => by
    have ih := hasK_rc d
    show hasK (S ⬝ rc d) = false
    simp [hasK, ih]

theorem rc_not_pre {σ : Term} (hσ : ∀ d, σ ≠ rc d) : ∀ d, ¬ Pre σ (rc d)
  | 0, h => by
    rcases PassiveNoGo.pre_inv h with e | ⟨g', x, e, _⟩
    · exact hσ 0 e.symm
    · cases e
  | d + 1, h => by
    rcases PassiveNoGo.pre_inv h with e | ⟨g', x, e, h'⟩
    · exact hσ (d + 1) e.symm
    · injection e with e1 e2
      subst e1
      rcases PassiveNoGo.pre_inv h' with e | ⟨g'', x', e, _⟩
      · exact hσ 0 e.symm
      · cases e

/-- **One term.**  In a term with `Inv` (kept along head runs and firings from an `Inv` start): when the third entry
`c` is `K`-free and not headed by `σ`, the first and the second entry are `K`-free. -/
theorem clean_third {σ x b c : Term} {r : List Term} (it : Inv tK (Cl tK σ) (on S (x :: b :: c :: r)))
    (hc : hasK c = false) (hp : ¬ Pre σ c) : hasK x = false ∧ hasK b = false := by
  have h1 : Inv tK (Cl tK σ) (S ⬝ x ⬝ b ⬝ c) := PassiveNoGo.inv_head r (S ⬝ x ⬝ b ⬝ c) it
  have h2 : ¬ tK (S ⬝ x ⬝ b) := h1.2.2 ⟨not_tK hc, hp⟩
  have h3 : ¬ (tK (S ⬝ x) ∨ tK b) := fun h => h2 ((tK_app _ _).2 h)
  have h4 : ¬ (tK S ∨ tK x) := fun h => h3 (.inl ((tK_app _ _).2 h))
  constructor
  · cases hx : hasK x with
    | false => rfl
    | true => exact absurd (.inr hx) h4
  · cases hb : hasK b with
    | false => rfl
    | true => exact absurd (.inr hb) h3

theorem run_inv {σ : Term} {ms : List Nat} {cs : List (Term × Term)} {t v : Term} (h : Run ms cs t v)
    (it : Inv tK (Cl tK σ) t) : Inv tK (Cl tK σ) v :=
  PassiveNoGo.inv_hd tK_app (PassiveNoGo.cl_left tK_app σ) (fun _ c => c.1) h.hd it

/-- **A run.**  From a term with `Inv`: at every call (step of width 0) whose second entry contains `K`, the called
third entry contains `K` or is headed by `σ`. -/
theorem tainted_calls {σ : Term} {ms : List Nat} {cs : List (Term × Term)} {t v : Term} (h : Run ms cs t v) :
    Inv tK (Cl tK σ) t → ∀ p ∈ cs, hasK p.1 = true → hasK p.2 = true ∨ Pre σ p.2 := by
  induction h with
  | refl _ => intro _ p hp; cases hp
  | wide h1 hs _ _ _ ih =>
    intro it
    exact ih (PassiveNoGo.inv_step tK_app (PassiveNoGo.cl_left tK_app σ) (fun _ c => c.1) hs h1 it)
  | @call ms cs t t₁ v a b c r h1 hs ha h0 _ ih =>
    intro it p hp hk
    rcases List.mem_cons.1 hp with e | hp'
    · subst e
      obtain ⟨a', b', c', r', e', -, ht, -⟩ := step_inv h1 hs
      rw [e'] at ha
      injection ha with e1 e2; injection e2 with e2 e3; injection e3 with e3 e4
      subst e1 e2 e3 e4
      rw [ht] at it
      cases hc : hasK c' with
      | true => exact .inl rfl
      | false =>
        rcases CopyRegress.pre_dec σ c' with hp0 | hn
        · exact .inr hp0
        · have := (clean_third it hc hn).2
          rw [this] at hk
          cases hk
    · exact ih (PassiveNoGo.inv_step tK_app (PassiveNoGo.cl_left tK_app σ) (fun _ c => c.1) hs h1 it) p hp' hk

/-- **Calls of pure right combs, marked.**  From a term with `Inv` (`σ` no right comb): at every call of a pure right
comb `S (S (… S))` the second entry is `K`-free. -/
theorem comb_call_clean {σ : Term} (hσ : ∀ d, σ ≠ rc d) {ms : List Nat} {cs : List (Term × Term)} {t v : Term}
    (h : Run ms cs t v) (it : Inv tK (Cl tK σ) t) : ∀ p ∈ cs, (∃ d, p.2 = rc d) → hasK p.1 = false := by
  intro p hp ⟨d, hd⟩
  cases hk : hasK p.1 with
  | false => rfl
  | true =>
    rcases tainted_calls h it p hp hk with h1 | h1
    · rw [hd, hasK_rc] at h1; cases h1
    · rw [hd] at h1; exact absurd h1 (rc_not_pre hσ d)

/-- A run that ends on an `S`-headed term starts on one. -/
theorem run_hdS {ms : List Nat} {cs : List (Term × Term)} {t v : Term} (h : Run ms cs t v) (hv : hdS v = true) :
    hdS t = true := by
  cases h with
  | refl _ => exact hv
  | wide _ hs _ _ _ => exact hs
  | call _ hs _ _ _ => exact hs

/-- After a comb that contains `K` has come to the first place, a head run that ends on an `S`-headed term makes no
further call: the next step of width 0 puts `K` at the head. -/
theorem kcomb_no_call {c : Term} (hc : Comb c) : hasK c = true → ∀ {ms : List Nat} {cs : List (Term × Term)}
    {t v : Term} {l : List Term}, args t = c :: l → Run ms cs t v → hdS v = true → cs = [] := by
  induction hc with
  | @atom x h0 =>
    intro hk ms cs t v l ha h hv
    cases h with
    | refl _ => rfl
    | wide h1 hs ha' hw _ =>
      rw [ha] at ha'; injection ha' with e1 _; subst e1
      rw [h0] at hw; cases hw
    | call h1 hs ha' _ hr =>
      rw [ha] at ha'; injection ha' with e1 _; subst e1
      have e := hd_step h1 hs ha
      have hx : x = K := by
        match x, h0, hk with
        | K, _, _ => rfl
        | S, _, hk => cases hk
        | I, _, hk => cases hk
        | f ⬝ z, h0, _ => exact absurd h0 (args_ne f z)
      subst hx
      have h2 := hdS_hd (run_hdS hr hv)
      rw [e] at h2
      cases h2
  | @app hh y h0 _ ih =>
    intro hk ms cs t v l ha h hv
    cases h with
    | refl _ => rfl
    | call h1 hs ha' h0' _ =>
      rw [ha] at ha'; injection ha' with e1 _; subst e1
      exact absurd h0' (args_ne _ _)
    | wide h1 hs ha' hw hr =>
      rw [ha] at ha'; injection ha' with e1 _; subst e1
      have e := hd_step h1 hs ha
      have h2 := hdS_hd (run_hdS hr hv)
      rw [e] at h2
      have hS : hh = S := by
        match hh, h0, h2 with
        | S, _, _ => rfl
        | K, _, h2 => cases h2
        | I, _, h2 => cases h2
        | f ⬝ z, h0, _ => exact absurd h0 (args_ne f z)
      subst hS
      have hky : hasK y = true := by
        have : (hasK S || hasK y) = true := hk
        simpa [hasK] using this
      obtain ⟨l'', hl⟩ := next_wide h1 hs ha (show args (S ⬝ y) = y :: [] from rfl)
      exact ih hky hl hr hv

/-- A `σ`-headed term has at least the potential of `σ`, when `σ` is an application. -/
theorem pre_ex {σ g : Term} (hσ : args σ ≠ []) (h : Pre σ g) : args g ≠ [] ∧ ex σ ≤ ex g := by
  induction h with
  | refl => exact ⟨hσ, Nat.le_refl _⟩
  | @app g x _ ih =>
    refine ⟨args_ne _ _, ?_⟩
    match g, ih with
    | S, ih => exact absurd rfl ih.1
    | K, ih => exact absurd rfl ih.1
    | I, ih => exact absurd rfl ih.1
    | f₁ ⬝ f₂, ih => exact Nat.le_succ_of_le ih.2

/-- **THE TAINTED WALK.**  From a term with `Inv` (`σ` an application of potential ≥ 1: not a right comb), in a head
run that ends on an `S`-headed term and in which at every call the second entry contains `K`: at most ONE call has a
called term of potential 0.  (The proof shows that such a call is the last call, of a `K`-containing comb; the
statement exports only the bound.  The bound is attained: `tainted_tight`.) -/
theorem tainted_gains {σ : Term} (hσ : args σ ≠ []) (hex : 1 ≤ ex σ) {ms : List Nat} {cs : List (Term × Term)}
    {t v : Term} (h : Run ms cs t v) :
    Inv tK (Cl tK σ) t → hdS v = true → (∀ p ∈ cs, hasK p.1 = true) → gains cs ≤ 1 := by
  induction h with
  | refl _ => intro _ _ _; exact Nat.zero_le _
  | wide h1 hs _ _ _ ih =>
    intro it hv hk
    exact ih (PassiveNoGo.inv_step tK_app (PassiveNoGo.cl_left tK_app σ) (fun _ c => c.1) hs h1 it) hv hk
  | @call ms cs t t₁ v a b c r h1 hs ha h0 hr ih =>
    intro it hv hk
    have it₁ := PassiveNoGo.inv_step tK_app (PassiveNoGo.cl_left tK_app σ) (fun _ c => c.1) hs h1 it
    have ih' := ih it₁ hv (fun p hp => hk p (List.mem_cons_of_mem _ hp))
    show (match ex c with | 0 => 1 | _ + 1 => 0) + gains cs ≤ 1
    cases hc : ex c with
    | succ k => show 0 + gains cs ≤ 1; omega
    | zero =>
      have hrun : Run (0 :: ms) ((b, c) :: cs) t v := .call h1 hs ha h0 hr
      rcases tainted_calls hrun it (b, c) (List.mem_cons_self ..) (hk (b, c) (List.mem_cons_self ..)) with hK | hP
      · have e := kcomb_no_call (comb_of_ex hc) hK (next_call h1 hs ha h0) hr hv
        subst e
        exact Nat.le_refl _
      · have h5 : ex σ ≤ ex c := (pre_ex hσ hP).2
        have hc' : ex c = 0 := hc
        exfalso
        omega

/-- Under the hypotheses of `tainted_gains`, an untouched entry at index `i` is at the end at index
`j ≥ i + ex a - ex a' - 1` (`a`, `a'` the first entries at the start and at the end). -/
theorem tainted_far {σ : Term} (hσ : args σ ≠ []) (hex : 1 ≤ ex σ) {ms : List Nat} {cs : List (Term × Term)}
    {t v a a' : Term} {l l' : List Term} {i : Nat} (h : Run ms cs t v) (it : Inv tK (Cl tK σ) t)
    (hv : hdS v = true) (hk : ∀ p ∈ cs, hasK p.1 = true) (ha : args t = a :: l) (ha' : args v = a' :: l')
    (hf : Far ms i) : ∃ j, trk ms i = some j ∧ i + ex a ≤ j + ex a' + 1 := by
  obtain ⟨j, e, hj, -⟩ := far_cost h ha ha' hf
  have g := tainted_gains hσ hex h it hv hk
  exact ⟨j, e, by omega⟩

/-- `tainted_gains` is not vacuous and its bound 1 is attained: `σ = S S S` (an application, potential 1), start
`S S K K K` (`Inv` holds), one call, second entry `K`, called term `K` (potential 0), end `S`-headed.  The spine goes
from four entries to three under the second entry `K`. -/
theorem tainted_tight :
    Inv tK (Cl tK (S ⬝ S ⬝ S)) (S ⬝ S ⬝ K ⬝ K ⬝ K) ∧
    Run [0] [(K, K)] (S ⬝ S ⬝ K ⬝ K ⬝ K) (S ⬝ K ⬝ (K ⬝ K) ⬝ K) ∧ hdS (S ⬝ K ⬝ (K ⬝ K) ⬝ K) = true ∧
    gains [(K, K)] = 1 := by
  refine ⟨?_, .call rfl rfl rfl rfl (.refl _), rfl, rfl⟩
  have hK : ¬ Cl tK (S ⬝ S ⬝ S) K := fun h => h.1 rfl
  have hS : ¬ tK S := fun h => by cases h
  exact ⟨⟨⟨⟨trivial, trivial, fun _ => hS⟩, trivial, fun h => absurd h hK⟩, trivial, fun h => absurd h hK⟩,
    trivial, fun h => absurd h hK⟩

/-! ## An instance: the clock -/

/-- The clock's terms `b = S (S S) (S S)` (as `ForLoop.b`). -/
def clockB : Term := S ⬝ (S ⬝ S) ⬝ (S ⬝ S)
/-- The unit `W x = S S x` (as `ForLoop.W`). -/
def clockW (x : Term) : Term := S ⬝ S ⬝ x

/-- **The clock, read by the law.**  `b p S z`: widths `[1, 0, 2, 0, 0]`: three calls, of `S S p` (potential 1), of
the atom `S` (potential 0: the gain) and of the body `p (W p) S`; the entry `z` behind comes from index 4 to index 2
(`4 + 3 - 5`): it is the third entry of the two-argument stop `S (p (W p) S) (p S (p (W p) S)) z`. -/
theorem clock_law (p z : Term) (s : List Term) :
    Run [1, 0, 2, 0, 0] [(p, S ⬝ S ⬝ p), (p, S), (p ⬝ S, p ⬝ clockW p ⬝ S)] (on (clockB ⬝ p ⬝ S ⬝ z) s)
      (on (S ⬝ (p ⬝ clockW p ⬝ S) ⬝ (p ⬝ S ⬝ (p ⬝ clockW p ⬝ S)) ⬝ z) s) ∧
    trk [1, 0, 2, 0, 0] 4 = some 2 ∧ trk [1, 0, 2, 0] 3 = some 0 ∧ ex (S ⬝ S ⬝ p) = 1 ∧ ex S = 0 :=
  ⟨Run.apps (.wide rfl rfl rfl rfl (.call rfl rfl rfl rfl (.wide rfl rfl rfl rfl
    (.call rfl rfl rfl rfl (.call rfl rfl rfl rfl (.refl _)))))) s, rfl, rfl, rfl, rfl⟩

end SpineQueue
