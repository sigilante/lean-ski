import Ski.Adjacency
open Term HnfS

/-!
# Rebase: a made counter over the input is a conditional with a free continuation; the natural lead is a dead end

Notes: `notes/UNIV-P4-FEEDBACK.md` §297 (PART 3).  Integrated from kernel-checked drafts
(`Rebase.lean`, namespace `A3`, and `Dead.lean`, namespace `A3d`, which repeated the definitions; one copy here).
No script, no search, no enumeration.  Every run is a hand-built one checked by the kernel (`.of_runH rfl`), or an
induction / composition of such runs and library theorems.  Statements are unchanged from the drafts.

PROVED (pure head steps `Hd`; all terms named are arbitrary unless a hypothesis says otherwise).
* THE ITERATOR (`iter`).  Layer `al g x = S (S x) g`; `at_ g B k` is `k` layers over `B`.  For every `g`, `B`, `k`, `e`:
  `at_ g B k ⬝ e` comes in exactly `2 k` steps to `B` on `pw g k e` (`g` applied `k` times to `e`) followed by the `k`
  junk items `jl g k e`.  One layer: `al_step` (2 steps).
* REBASE (`rebase`).  Unit layer `ul x = al S (al T3 x) = S (S (S (S x) T3)) S`; `ut B k` is `k` unit layers over `B`.
  For every `B`, `k`, `e`: `ut B k ⬝ e` comes in exactly `4 k` steps to `B` on `tw e k` (PausedCounter's unit tower of
  `k` units OVER `e`) followed by the `2 k` junk items `uj k e`.  One layer: `ul_step` (4 steps); `tw_un`.
* THE CONDITIONAL.  `ct M n k = ut (tw M n) k`: a made counter of `k` unit layers whose bottom is the input `tw M n`.
  Fired on ANY `e` with ONE MORE ENTRY `z` (any further arguments `r` behind):
  - `cond_lt` (hypothesis `k < n`): `∃ l, ∀ r`, after exactly `14 k + 4` steps `e` is at the head, its first entry the
    handle `S (tw M (n - k - 1)) (hh M e k (n - k) 0)` on the input rest, then the existential junk `l`, then `r`.
  - `cond_ge` (hypotheses `1 ≤ n` and `n ≤ k`): `∃ l, ∀ r`, after exactly `4 k + (10 n - 1)` steps `M` is at the head on
    `[hh M e n 0 (k - n), hh M e (n - 1) 1 (k - n + 1) ⬝ hh M e n 0 (k - n)]`, then `l`, then `r`.
  - `cond_zero` (`n = 0`, no extra entry needed): after exactly `4 k` steps `M` is at the head on `tw e k :: uj k e`,
    then `r`.
  So: `e` at the head iff `k < n` (14 k + 4 steps), `M` at the head iff `k ≥ n`.
  [SUPERSEDED: see AFTER REVIEW below: the "iff" is FALSE; only the two implications hold, as stated in `cond_lt` and
  `cond_ge` / `cond_zero`: IF `k < n`, `e` is at the head; IF `k ≥ n`, `M` is at the head; no converse.]
  "At the head" says something only if
  the head of `e` (resp. `M`) is not `S`: `Hd` counts S-rule head steps, and a term with head `S` may run on.
  Helpers: `cmp_gt'`, `cmp_le'` (ReaderCompare's `compare_gt` / `compare_le` with any list `L` in front of `z`).
* THREE LEADS (one-step patterns, all `rfl`): `write_al` (`sg (S X) g` ⇒ `X` on `[al g X, g (al g X)]`, 3 steps: the
  layer is written and the OLD tower is fired on the NEW one), `self_al` (2 steps), `lead_mu` (3 steps, any `μ`).
* THE DEAD END, pinned (`write_test`, `dead_end`; every `k < n`; `hd_ M e n k = S (tw M (n - k - 1)) (hh M e k (n - k) 0)`).
  - `write_test`: from `sg (S (ct M n k)) g`, after exactly `14 k + 7` steps the NEW layer-tower `al g (ct M n k)` is at
    the head with first entry `hd_ M (al g (ct M n k)) n k`.
  - `dead_end`: with `Y = al g (ct M n k)` and `F = hd_ M Y n k`: from `sg (S (ct M n k)) g`, after exactly `28 k + 13`
    steps the term `g ⬝ F` is at the head, its first entry `hd_ M (g ⬝ F) n k` (a second input handle), then junk.
    LITERALLY: the end term is `g ⬝ F` (the layer constant applied to an input handle) on a second handle; no lead
    occurs among the named terms.  The counter was tested twice (once with continuation `Y`, once with `g F`).

BY HAND, NOT THEOREMS (the adjacency arguments of §296, §297): a kept entry standing behind a handle
lockstep must drift; only layers of the shape `S (S x) g` change the walked state; a term `(S z) c` is born only by
firing `z` (on `[c, (S z) c]` or in the self form).  None of these is stated or proved here.

WHAT THIS IS NOT.  Not a loop and not a round law: no theorem takes a round to the next one.  No writer is given (not: there is none): no
term `e(X)` with `e(X) ⇒ ul X ⬝ e (ul X)` is given or excluded (the missing piece in this format, §297).  `dead_end`
pins where ONE natural lead ends (at `g F`; whether some `g` continues from there is not excluded: see AFTER REVIEW
below); it excludes no other lead.  Nothing about machines or universality.
Source: notes §297 (PART 3); the slot format is that of `SlotLaw`, `SlotRound`.
AFTER REVIEW (§301; this block corrects the prose above where they differ).  The "iff" above is FALSE as stated
(`e := M`: `cond_lt` puts `M` at the head for `k < n`).  What holds: IF `k < n`, `e` is at the head at step `14 k + 4`;
IF `1 ≤ n ≤ k`, `M` is at the head at step `4 k + 10 n - 1` (`4 k` if `n = 0`); no converse and no other step is
stated.  `e`'s first entry is a handle on the input rest of `n - k - 1` units whose slot is `e` for `k = 0` and a handle
`S e (…)` for `k ≥ 1`; the full input `tw M n` and the counter are in no named entry (the walk consumes the counter's
layers); "input untouched" is not a statement here.  `dead_end` pins where the writer `sg (S X) g` leads, for every
`g`: `g F`, with the new layer-tower only inside `F`'s slot; whether some `g` continues from there is NOT excluded.
A layer `ul x` adds 9 leaves.  "No writer is given" (not: there is none).
-/

namespace Rebase
open PausedCounter (un tw sg)
open Launch (T3)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open ReaderCompare (hh)

/-! ## The iterator layer `S (S x) g` -/

/-- The layer: `al g x = S (S x) g`. -/
def al (g x : Term) : Term := S ⬝ (S ⬝ x) ⬝ g
/-- The tower of `k` layers over `B`. -/
def at_ (g B : Term) : Nat → Term
  | 0 => B
  | k + 1 => al g (at_ g B k)
/-- `g` applied `k` times, innermost first: `pw g (k+1) e = pw g k (g e)`. -/
def pw (g : Term) : Nat → Term → Term
  | 0, e => e
  | k + 1, e => pw g k (g ⬝ e)
/-- The junk of the walk, in stack order. -/
def jl (g : Term) : Nat → Term → List Term
  | 0, _ => []
  | k + 1, e => jl g k (g ⬝ e) ++ [e ⬝ (g ⬝ e)]

/-- One layer: 2 steps; the state `e` becomes `g e`, one junk item BEHIND. -/
theorem al_step (g x e : Term) : Hd 2 (al g x ⬝ e) (on x [g ⬝ e, e ⬝ (g ⬝ e)]) := .of_runH rfl

/-- **THE ITERATOR**: the tower of `k` layers fired on ANY `e` comes in exactly `2 k` steps to its bottom `B` on
`g^k e` followed by `k` junk items. -/
theorem iter (g B : Term) : ∀ k e, Hd (2 * k) (at_ g B k ⬝ e) (on B (pw g k e :: jl g k e))
  | 0, e => .refl _
  | k + 1, e => by
    have h1 := al_step g (at_ g B k) e
    have h2 := over (l := pw g k (g ⬝ e) :: jl g k (g ⬝ e)) (iter g B k (g ⬝ e)) [e ⬝ (g ⬝ e)]
    exact (h1.trans h2).cast (by omega)

/-- Writing one layer: `sg (S X) g` comes in 3 steps to `X` on `[al g X, g (al g X)]`: the layer is written whole and the OLD
tower is fired on the NEW one. -/
theorem write_al (g X : Term) (r : List Term) :
    Hd 3 (on (sg ⬝ (S ⬝ X) ⬝ g) r) (on X (al g X :: (g ⬝ al g X) :: r)) :=
  (Hd.of_runH rfl : Hd 3 (sg ⬝ (S ⬝ X) ⬝ g) _).apps r
/-- The new tower applied to itself fires the old tower on `g` of the new one (2 steps). -/
theorem self_al (g X : Term) (r : List Term) :
    Hd 2 (on (al g X ⬝ al g X) r) (on X ((g ⬝ al g X) :: (al g X ⬝ (g ⬝ al g X)) :: r)) :=
  (Hd.of_runH rfl : Hd 2 (al g X ⬝ al g X) _).apps r
/-- With any second entry `μ` under `S S`: `S S μ Σ g` comes in 2 steps to `Σ` on `[g, μ Σ g]`; with `Σ = S X` one more
step fires `X` on the free term `μ (S X) g`. -/
theorem lead_mu (μ X g : Term) (r : List Term) :
    Hd 3 (on (S ⬝ S ⬝ μ ⬝ (S ⬝ X) ⬝ g) r) (on X ((μ ⬝ (S ⬝ X) ⬝ g) :: (g ⬝ (μ ⬝ (S ⬝ X) ⬝ g)) :: r)) :=
  (Hd.of_runH rfl : Hd 3 (S ⬝ S ⬝ μ ⬝ (S ⬝ X) ⬝ g) _).apps r

/-! ## The unit layer: two sublayers, `e ↦ un e` -/

/-- The unit layer `ul x = al S (al T3 x) = S (S (S (S x) T3)) S`. -/
def ul (x : Term) : Term := al S (al T3 x)
/-- The tower of `k` unit layers over `B`. -/
def ut (B : Term) : Nat → Term
  | 0 => B
  | k + 1 => ul (ut B k)
/-- The junk of the unit walk. -/
def uj : Nat → Term → List Term
  | 0, _ => []
  | k + 1, e => uj k (un e) ++ [S ⬝ e ⬝ un e, e ⬝ (S ⬝ e)]

theorem ul_step (x e : Term) : Hd 4 (ul x ⬝ e) (on x [un e, S ⬝ e ⬝ un e, e ⬝ (S ⬝ e)]) := .of_runH rfl

theorem tw_un (e : Term) : ∀ k, tw (un e) k = tw e (k + 1)
  | 0 => rfl
  | k + 1 => by show un (tw (un e) k) = un (tw e (k + 1)); rw [tw_un e k]

/-- **REBASE**: the tower of `k` unit layers over `B`, fired on ANY `e`, comes in exactly `4 k` steps to `B` on the
unit tower `tw e k` (the `k` units rebuilt over the bottom `e`) followed by `2 k` junk items. -/
theorem rebase (B : Term) : ∀ k e, Hd (4 * k) (ut B k ⬝ e) (on B (tw e k :: uj k e))
  | 0, e => .refl _
  | k + 1, e => by
    have h1 := ul_step (ut B k) e
    have h2 := over (l := tw (un e) k :: uj k (un e)) (rebase B k (un e)) [S ⬝ e ⬝ un e, e ⬝ (S ⬝ e)]
    rw [tw_un] at h2
    exact (h1.trans h2).cast (by omega)

/-! ## The bottom is the input: the conditional with a free continuation -/

theorem cmp_gt' (E M : Term) {k n : Nat} (hn : n < k) : ∀ (L : List Term) (z : Term), ∃ l, ∀ r,
    Hd (10 * n + 4) (on (tw E k ⬝ tw M n) (L ++ z :: r))
      (on M ((S ⬝ tw E (k - n - 1) ⬝ hh E M n (k - n) 0) :: (l ++ r)))
  | [], z => by
    obtain ⟨l, h⟩ := ReaderCompare.compare_gt E M z hn
    exact ⟨l, fun r => h r⟩
  | a :: t, z => by
    obtain ⟨l, h⟩ := ReaderCompare.compare_gt E M a hn
    refine ⟨l ++ t ++ [z], fun r => ?_⟩
    have h2 := h (t ++ z :: r)
    have e : l ++ t ++ [z] ++ r = l ++ (t ++ z :: r) := by simp
    rw [e]; exact h2

theorem cmp_le' (E M : Term) {k n : Nat} (hk : 1 ≤ k) (hn : k ≤ n) : ∀ (L : List Term) (z : Term), ∃ l, ∀ r,
    Hd (10 * k - 1) (on (tw E k ⬝ tw M n) (L ++ z :: r))
      (on E (hh E M k 0 (n - k) :: (hh E M (k - 1) 1 (n - k + 1) ⬝ hh E M k 0 (n - k)) :: (l ++ r)))
  | [], z => by
    obtain ⟨l, h⟩ := ReaderCompare.compare_le E M z hk hn
    exact ⟨l, fun r => h r⟩
  | a :: t, z => by
    obtain ⟨l, h⟩ := ReaderCompare.compare_le E M a hk hn
    refine ⟨l ++ t ++ [z], fun r => ?_⟩
    have h2 := h (t ++ z :: r)
    have e : l ++ t ++ [z] ++ r = l ++ (t ++ z :: r) := by simp
    rw [e]; exact h2

/-- The made counter of `k` layers over the input of `n` units over the exit `M`. -/
def ct (M : Term) (n k : Nat) : Term := ut (tw M n) k

/-- **THE CONDITIONAL, test fails (`k < n`)**: the counter fired on ANY term `e` (and one further entry `z`) brings `e`
to the head after exactly `14 k + 4` steps; its first entry is the handle on the input rest. -/
theorem cond_lt (M e z : Term) {k n : Nat} (h : k < n) : ∃ l, ∀ r,
    Hd (14 * k + 4) (on (ct M n k ⬝ e ⬝ z) r)
      (on e ((S ⬝ tw M (n - k - 1) ⬝ hh M e k (n - k) 0) :: (l ++ r))) := by
  obtain ⟨l, hc⟩ := cmp_gt' M e h (uj k e) z
  refine ⟨l, fun r => ?_⟩
  have h1 := over (rebase (tw M n) k e) (z :: r)
  exact (h1.trans (hc r)).cast (by omega)

/-- **THE CONDITIONAL, test succeeds (`1 ≤ n ≤ k`)**: the exit `M` is at the head after exactly `4 k + 10 n - 1` steps. -/
theorem cond_ge (M e z : Term) {k n : Nat} (hn : 1 ≤ n) (h : n ≤ k) : ∃ l, ∀ r,
    Hd (4 * k + (10 * n - 1)) (on (ct M n k ⬝ e ⬝ z) r)
      (on M (hh M e n 0 (k - n) :: (hh M e (n - 1) 1 (k - n + 1) ⬝ hh M e n 0 (k - n)) :: (l ++ r))) := by
  obtain ⟨l, hc⟩ := cmp_le' M e hn h (uj k e) z
  refine ⟨l, fun r => ?_⟩
  have h1 := over (rebase (tw M n) k e) (z :: r)
  exact h1.trans (hc r)

/-- Input of 0 units: the exit at once (after the `4 k` steps of the walk). -/
theorem cond_zero (M e : Term) (k : Nat) (r : List Term) :
    Hd (4 * k) (on (ct M 0 k ⬝ e) r) (on M (tw e k :: (uj k e ++ r))) :=
  over (rebase M k e) r

/-! ## What the natural lead on a rebase tower literally does (DEAD END, pinned for every `k < n`) -/

/-- The handle that the continuation `e` receives after the test of the counter `k < n`. -/
def hd_ (M e : Term) (n k : Nat) : Term := S ⬝ tw M (n - k - 1) ⬝ hh M e k (n - k) 0

/-- **WRITE = TEST** (every `k < n`): the lead `sg (S X) g` on the counter `X = ct M n k` writes the layer `al g X` and
tests `k < n` in the same run: after exactly `14 k + 7` steps the NEW layer-tower `al g X` is at the head, its first
entry the handle on the input rest. -/
theorem write_test (M g : Term) {k n : Nat} (h : k < n) : ∃ l, ∀ r,
    Hd (14 * k + 7) (on (sg ⬝ (S ⬝ ct M n k) ⬝ g) r)
      (on (al g (ct M n k)) (hd_ M (al g (ct M n k)) n k :: (l ++ r))) := by
  obtain ⟨l, hc⟩ := cond_lt M (al g (ct M n k)) (g ⬝ al g (ct M n k)) h
  exact ⟨l, fun r => ((write_al g (ct M n k) r).trans (hc r)).cast (by omega)⟩

/-- **THE DEAD END, pinned** (every `k < n`): after the write the new tower, at the head on the handle `F`, walks with
`F` as state and the OLD counter is tested a second time with the continuation `g F`: after exactly `28 k + 13` steps
`g ⬝ F` is at the head (`F` the first handle), on a second handle.  No lead is among the named terms: the continuation
is the layer constant applied to an input handle. -/
theorem dead_end (M g : Term) {k n : Nat} (h : k < n) : ∃ l, ∀ r,
    let Y := al g (ct M n k)
    let F := hd_ M Y n k
    Hd (28 * k + 13) (on (sg ⬝ (S ⬝ ct M n k) ⬝ g) r) (on (g ⬝ F) (hd_ M (g ⬝ F) n k :: (l ++ r))) := by
  obtain ⟨l1, h1⟩ := write_test M g (k := k) (n := n) h
  obtain ⟨l2, h2⟩ := cond_lt M (g ⬝ hd_ M (al g (ct M n k)) n k)
    (hd_ M (al g (ct M n k)) n k ⬝ (g ⬝ hd_ M (al g (ct M n k)) n k)) h
  refine ⟨l2 ++ l1, fun r => ?_⟩
  have s1 := h1 r
  have s2 := over (al_step g (ct M n k) (hd_ M (al g (ct M n k)) n k)) (l1 ++ r)
  have s3 := h2 (l1 ++ r)
  have e : l2 ++ l1 ++ r = l2 ++ (l1 ++ r) := by simp
  show Hd (28 * k + 13) _ (on _ (_ :: (l2 ++ l1 ++ r)))
  rw [e]
  exact ((s1.trans s2).trans s3).cast (by omega)

end Rebase
