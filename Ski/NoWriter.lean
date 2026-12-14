import Ski.Rebase
import Ski.SlotRound
import Ski.SlotLaw
import Ski.ReaderCompare
open Term HnfS

/-!
# NoWriter: the made count as a unit tower over a fixed term `e`; where its pieces stand after the test

Notes: `notes/UNIV-P4-FEEDBACK.md` §302–§311 (here §304, §307, §308).  Integrated from
kernel-checked drafts (`Build.lean`, the no-writer part; `Line2.lean`; `Fire.lean`; namespaces `QuineR`, `QuineR2`,
`QuineR3`; and `Unwind.lean`, `Tail.lean`; namespaces `QuineQ`, `QuineQt`), all now `NoWriter`.  No script,
no search, no enumeration; every run is a hand prediction checked by `rfl`, or a composition of library runs.
Statements are unchanged from the drafts.

PROVED (`ct`, `ul`, `al` from `Rebase`; `hh` from `ReaderCompare`; `xv` from `SlotLaw`; `M`, `e`, `z`, `q`, … arbitrary).
* `incr` (4 steps): `ct M n 1 ⬝ tw e k` reaches `tw M n` on `[tw e (k + 1), …]`.
* `incr_lt` (hypothesis `k + 1 < n`): `∃ l, ∀ r`, from `ct M n 1 ⬝ tw e k ⬝ z` (then `r`), after exactly `10 k + 18`
  steps the term `e` is at the head on `S (tw M (n - (k + 1) - 1)) (hh M e (k + 1) (n - (k + 1)) 0) :: (l ++ r)`.
  `incr_ge` (hypotheses `1 ≤ n`, `n ≤ k + 1`): after exactly `4 + (10 n - 1)` steps `M` is at the head.  So ONE FIXED
  constant `ct M n 1` increments and tests, and a FIXED `e` stands at the bottom of the made tower.  Both statements are
  one-directional, each at ONE step count: they say what is at the head at that step, nothing about other steps.
* `chain_bottom` (`hh M e 0 b m = tw e m`), `chain_link` (one link of the handle chain), both `rfl`.
* `take` (1 step), `keep_lt`: `∃ l₁ l₂, l₁.length = 4 k + 3 ∧ ∀ r`, from `ul (S (tw M (b + k + 2)) q) ⬝ tw e k`, after
  exactly `10 k + 19` steps `e` is at the head on `S (tw M b) (hh M e (k + 1) (b + 1) 0) :: (l₁ ++ q ⬝ tw e (k + 1) ::
  (l₂ ++ r))`: the copy `q ⬝ tw e (k + 1)` stands behind exactly `4 k + 3` entries after the handle.
* `build`: with `CR U = ul (al (S U) T3)`, `∃ l`, `CR U ⬝ y` reaches in exactly 10 steps
  `un y ⬝ (S U (un y)) ⬝ (S U (un y) ⬝ (un y ⬝ S U (un y)))` on `l`.  `e_first` (10 steps), `e_second` (11 steps).
* `fired_new` (9 steps), `g_fires` (5), `g_fires_T3` (10), `peel` (= `Rebase.al_step`, 2).
* `rests_meet`: `∃ l`, `S (un (un M)) G (S (un M) G') l0` reaches `M` on `l` in 16 steps.  This is for an input rest of
  ONE unit only (`P = un M`): in that instance `M` comes to the head (a FALSE EXIT: one extra round, then `M`, although
  the made count is below the input).  Longer rests are NOT checked.
* `hh_unwind`: for all `j b m`, `∃ l, ∀ s`, `hh M e (j + 1) (b + 2) (m + 2) ⬝ xv Q` (then `s`) reaches in exactly
  `24 (j + 1)` steps `tw e (m + j + 3) ⬝ xv Q` on `S (tw M (b + j)) (tw e (m + j + 3) ⬝ xv Q) :: xv Q ⬝ (tw e (m + j + 3)
  ⬝ xv Q) :: (l ++ s)`.  `inner_fires` (7 steps), `top_calls_e` (1 step), `hh_top` (`rfl`).

BY HAND, NOT PROVED HERE: the compositions with `Rebase.cond_lt` described in the notes (§307, §308: what `fired_new`'s
end term does after the old counter's test; route (iii) landing in the slot format with the threshold moved
by 2); the drift argument "no fixed `e` reaches the copy"; the behaviour of `rests_meet`'s compare for longer rests.

WHAT THIS IS NOT.  Not a loop: no `e` is given for which the round closes, and nothing here says one exists or not.  No
claim of universality.  The self-reproducing continuation (SlotRound's open piece) is not built; as stated for
every `σ = S T` and every `x` it is impossible for pure-S `w` (`NoQuine.no_open_piece`); for the pure-S arguments the
loop supplies, which `w` may fire, it is neither built nor excluded.
Source: notes §303–§311 (here §304, §307, §308).
AFTER REVIEW (§313; this block corrects the prose above where they differ).  `keep_lt` is for the counter
`ul (S (tw M n) q)`, `n = b + k + 2`, not for `ct M n 1`.  In `build` the handle input is `S U (un y)` and the made
tower `un y` is fired on it; "`y` is never fired" is NOT stated.  `rests_meet` states only: `M` at the head after 16
steps from the stated term; "false exit", "made count below the input", "the rests are equal" are hand readings of a
composition that is not in Lean.  LATER: see `NoQuine` for what is excluded.
-/

namespace NoWriter
open ParityReader (hdS)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open PausedCounter (un tw)
open Launch (T3)
open ReaderCompare (hh)
open Rebase (al ul ut ct uj)


/-! ## The "no writer" variant: the made count is a unit tower over a FIXED continuation -/

/-- Increment: the one-layer counter over the input, fired on the made tower `tw e k`, is the input on `tw e (k + 1)`. -/
theorem incr (M e : Term) (n k : Nat) :
    Hd 4 (ct M n 1 ⬝ tw e k)
      (on (tw M n) [tw e (k + 1), S ⬝ tw e k ⬝ tw e (k + 1), tw e k ⬝ (S ⬝ tw e k)]) :=
  Rebase.ul_step (tw M n) (tw e k)

/-- **Increment and test, test fails (`k + 1 < n`)**: from `ct M n 1 ⬝ tw e k ⬝ z`, after exactly `10 k + 18` steps the
FIXED term `e` is at the head; its first entry is the handle on the input rest whose chain is over `e`. -/
theorem incr_lt (M e z : Term) {k n : Nat} (h : k + 1 < n) : ∃ l, ∀ r,
    Hd (10 * k + 18) (on (ct M n 1 ⬝ tw e k ⬝ z) r)
      (on e ((S ⬝ tw M (n - (k + 1) - 1) ⬝ hh M e (k + 1) (n - (k + 1)) 0) :: (l ++ r))) := by
  obtain ⟨l, hc⟩ := Rebase.cmp_gt' M e h [S ⬝ tw e k ⬝ tw e (k + 1), tw e k ⬝ (S ⬝ tw e k)] z
  refine ⟨l, fun r => ?_⟩
  have h1 := over (incr M e n k) (z :: r)
  exact (h1.trans (hc r)).cast (by omega)

/-- **Increment and test, test succeeds (`1 ≤ n ≤ k + 1`)**: the exit `M` is at the head after `4 + (10 n - 1)` steps. -/
theorem incr_ge (M e z : Term) {k n : Nat} (hn : 1 ≤ n) (h : n ≤ k + 1) : ∃ l, ∀ r,
    Hd (4 + (10 * n - 1)) (on (ct M n 1 ⬝ tw e k ⬝ z) r)
      (on M (hh M e n 0 (k + 1 - n) :: (hh M e (n - 1) 1 (k + 1 - n + 1) ⬝ hh M e n 0 (k + 1 - n)) :: (l ++ r))) := by
  obtain ⟨l, hc⟩ := Rebase.cmp_le' M e hn h [S ⬝ tw e k ⬝ tw e (k + 1), tw e k ⬝ (S ⬝ tw e k)] z
  refine ⟨l, fun r => ?_⟩
  have h1 := over (incr M e n k) (z :: r)
  exact h1.trans (hc r)

/-- Where the made count is after the test: the handle chain's innermost term is the whole made tower. -/
theorem chain_bottom (M e : Term) (b m : Nat) : hh M e 0 b m = tw e m := rfl
/-- One link of the chain: `e`'s handle holds `e` at place 1 of a handle (for a made count of at least one). -/
theorem chain_link (M e : Term) (j b m : Nat) :
    hh M e (j + 1) b m = S ⬝ tw e m ⬝ (S ⬝ tw M b ⬝ hh M e j (b + 1) (m + 1)) := rfl

end NoWriter



namespace NoWriter
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open PausedCounter (un tw)
open Launch (T3)
open ReaderCompare (hh)
open Rebase (al ul)

/-- The bottom `S B0 q` takes the copy: one step. -/
theorem take (B0 q y : Term) (r : List Term) : Hd 1 (on (S ⬝ B0 ⬝ q ⬝ y) r) (on (B0 ⬝ y ⬝ (q ⬝ y)) r) :=
  (Hd.of_runH rfl : Hd 1 (S ⬝ B0 ⬝ q ⬝ y) (B0 ⬝ y ⬝ (q ⬝ y))).apps r

/-- **WHERE THE COPY STANDS** (input `n = b + k + 2`, so `k + 1 < n`): from `ul (S (tw M n) q) ⬝ tw e k`, after exactly
`10 k + 19` steps the fixed `e` is at the head on the handle; the wrapped copy `q ⬝ tw e (k + 1)` of the new tower
stands exactly `4 k + 3` entries behind the handle (stack place `4 k + 4`, the handle at place 0). -/
theorem keep_lt (M e q : Term) (b k : Nat) : ∃ l₁ l₂, l₁.length = 4 * k + 3 ∧ ∀ r,
    Hd (10 * k + 19) (on (ul (S ⬝ tw M (b + k + 2) ⬝ q) ⬝ tw e k) r)
      (on e (S ⬝ tw M b ⬝ hh M e (k + 1) (b + 1) 0 :: (l₁ ++ q ⬝ tw e (k + 1) :: (l₂ ++ r)))) := by
  obtain ⟨l₁, l₂, hl, hw⟩ := ReaderCompare.walk_keep M e k (b + 1) 0 (q ⬝ tw e (k + 1))
  rw [show b + 1 + k + 1 = b + k + 2 by omega, show 0 + k + 1 = k + 1 by omega] at hw
  obtain ⟨x2, x3, x4, hx⟩ : ∃ x2 x3 x4, Hd 5 (tw M (b + 1) ⬝ hh M e (k + 1) (b + 1) 0 ⬝
      (hh M e k (b + 1 + 1) (0 + 1) ⬝ hh M e (k + 1) (b + 1) 0))
      (on e [S ⬝ tw M b ⬝ hh M e (k + 1) (b + 1) 0, x2, x3, x4]) :=
    ⟨_, _, _, SlotLaw.lay_exit (tw M b) e (S ⬝ tw M (b + 1) ⬝ hh M e k (b + 1 + 1) (0 + 1))
      (hh M e k (b + 1 + 1) (0 + 1) ⬝ hh M e (k + 1) (b + 1) 0)⟩
  refine ⟨[x2, x3, x4] ++ l₁, l₂ ++ [S ⬝ tw e k ⬝ tw e (k + 1), tw e k ⬝ (S ⬝ tw e k)], by simp [hl], fun r => ?_⟩
  have s0 := over (Rebase.ul_step (S ⬝ tw M (b + k + 2) ⬝ q) (tw e k)) r
  have s1 := take (tw M (b + k + 2)) q (tw e (k + 1)) ([S ⬝ tw e k ⬝ tw e (k + 1), tw e k ⬝ (S ⬝ tw e k)] ++ r)
  have s2 := over hw ([S ⬝ tw e k ⬝ tw e (k + 1), tw e k ⬝ (S ⬝ tw e k)] ++ r)
  have s3 := over hx (l₁ ++ q ⬝ tw e (k + 1) :: l₂ ++ ([S ⬝ tw e k ⬝ tw e (k + 1), tw e k ⬝ (S ⬝ tw e k)] ++ r))
  have s := ((s0.trans s1).trans s2).trans s3
  have e1 : 4 + 1 + (10 * k + 9) + 5 = 10 * k + 19 := by omega
  rw [e1] at s
  simpa [List.append_assoc] using s

/-! ## The slot format with a fixed clean builder -/

/-- The builder: `CR U = ul (al (S U) T3)`, closed when `U` is; it holds the input once and no continuation. -/
def CR (U : Term) : Term := ul (al (S ⬝ U) T3)

/-- **BUILD**: `CR U ⬝ y` comes in 10 steps to the NEW tower `un y` fired on the handle input `S U (un y)` whose SLOT is
the new tower itself, with one more entry; `y` is never fired. -/
theorem build (U y : Term) : ∃ l,
    Hd 10 (CR U ⬝ y)
      (on (un y ⬝ (S ⬝ U ⬝ un y) ⬝ (S ⬝ U ⬝ un y ⬝ (un y ⬝ (S ⬝ U ⬝ un y)))) l) := ⟨[_, _, _], .of_runH rfl⟩

/-- First arrival of a made bottom `e` (made count 1): `SlotLaw.lay` with `A := e`.  The THIRD entry is the slot `a`
applied to a handle whose program is `e` and whose slot is the original handle input. -/
theorem e_first (e P a w : Term) : ∃ l,
    Hd 10 (un e ⬝ (S ⬝ un P ⬝ a) ⬝ w)
      (on e (S ⬝ P ⬝ (S ⬝ e ⬝ (S ⬝ un P ⬝ a)) :: S ⬝ un P ⬝ a ⬝ (S ⬝ P ⬝ (S ⬝ e ⬝ (S ⬝ un P ⬝ a))) ::
        a ⬝ (S ⬝ e ⬝ (S ⬝ un P ⬝ a)) :: l)) := ⟨[_, _, _], SlotLaw.lay e P a w⟩

/-- If the bottom acts on its three entries as `S` does (`x₁ x₃ (x₂ x₃)`), then for a made count of at least two
(`x₃ = S (un e) G ⬝ X`, `X = S e Q` the slot of `x₁ = S (un W) X`) the bottom `e` is CALLED AGAIN after 11 steps, on
`[S e X, Q (S e X), G X, …]`. -/
theorem e_second (e W Q G g : Term) : ∃ l,
    Hd 11 (S ⬝ un W ⬝ (S ⬝ e ⬝ Q) ⬝ (S ⬝ un e ⬝ G ⬝ (S ⬝ e ⬝ Q)) ⬝ g)
      (on e (S ⬝ e ⬝ (S ⬝ e ⬝ Q) :: Q ⬝ (S ⬝ e ⬝ (S ⬝ e ⬝ Q)) :: G ⬝ (S ⬝ e ⬝ Q) :: l)) :=
  ⟨[_, _, _, _, _], .of_runH rfl⟩

end NoWriter




namespace NoWriter
open ParityStack (Hd)
open SteeredLoop (on)
open PausedCounter (un tw)
open Launch (T3)

/-- After the old counter's test, `T3 ⬝ Y` (`Y` the new counter) is at the head on the handle `F = S (un P) G` (input
rest of at least one unit) and one more entry: 9 steps to the NEW counter `Y` FIRED on the continuation `F` (the old
test's handle), with `z = S P (Y F)`. -/
theorem fired_new (Y P G l0 : Term) : ∃ l,
    Hd 9 (T3 ⬝ Y ⬝ (S ⬝ un P ⬝ G) ⬝ l0)
      (on (Y ⬝ (S ⬝ un P ⬝ G) ⬝ (S ⬝ P ⬝ (Y ⬝ (S ⬝ un P ⬝ G)))) l) := ⟨[_, _, _, _], .of_runH rfl⟩

/-- The continuation `F` after the new counter's test: `F = S (un P) G` at the head on the next handle
`F' = S P G'` (the input rest one unit shorter).  Instance `P = un M`: 16 steps to the exit `M` at the head: the two
input rests are compared with each other and are equal. -/
theorem rests_meet (M G G' l0 : Term) : ∃ l,
    Hd 16 (S ⬝ un (un M) ⬝ G ⬝ (S ⬝ un M ⬝ G') ⬝ l0) (on M l) := ⟨[_, _, _, _, _, _, _, _, _], .of_runH rfl⟩

/-- A free constant at the head on the handle `F = S (un P) (S Y G')` (made count at least one: the slot is a handle
whose PROGRAM is the new tower `Y`) can fire `F` on any `c`: 5 steps to `c` on `[S P c, S Y G' c, …]`. -/
theorem g_fires (P Y G' c z : Term) : ∃ l,
    Hd 5 (S ⬝ un P ⬝ (S ⬝ Y ⬝ G') ⬝ c ⬝ z) (on c (S ⬝ P ⬝ c :: S ⬝ Y ⬝ G' ⬝ c :: l)) := ⟨[_, _], .of_runH rfl⟩

/-- With `c = T3`: 10 steps to the new tower `Y` FIRED on the continuation `T3`, `z = G' T3`. -/
theorem g_fires_T3 (P Y G' z : Term) : ∃ l,
    Hd 10 (S ⬝ un P ⬝ (S ⬝ Y ⬝ G') ⬝ T3 ⬝ z) (on (Y ⬝ T3 ⬝ (G' ⬝ T3)) l) := ⟨[_, _, _, _], .of_runH rfl⟩

/-- Firing a layer tower only PEELS it: `al g X` on `c` is the OLD tower on `g c` (`Rebase.al_step`). -/
theorem peel (g X c : Term) : Hd 2 (Rebase.al g X ⬝ c) (on X [g ⬝ c, c ⬝ (g ⬝ c)]) := Rebase.al_step g X c

end NoWriter




namespace NoWriter
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open PausedCounter (un tw)
open ReaderCompare (hh)
open SlotLaw (xv up24x)

/-- Unwinding e's chain from a level whose made piece and input piece both have at least two units: `24 (j+1)` steps
to the innermost term (the made tower `tw e (m + j + 3)`) applied to the visitor. -/
theorem hh_unwind (M e Q : Term) : ∀ (j b m : Nat), ∃ l, ∀ s : List Term,
    Hd (24 * (j + 1)) (on (hh M e (j + 1) (b + 2) (m + 2) ⬝ xv Q) s)
      (on (tw e (m + j + 3) ⬝ xv Q) (S ⬝ tw M (b + j) ⬝ (tw e (m + j + 3) ⬝ xv Q) ::
        xv Q ⬝ (tw e (m + j + 3) ⬝ xv Q) :: (l ++ s)))
  | 0, b, m => by
    obtain ⟨l0, h⟩ := up24x (tw e m) (tw M b) (tw e (m + 3)) Q
    exact ⟨l0, h⟩
  | j + 1, b, m => by
    obtain ⟨l0, h1⟩ := up24x (tw e m) (tw M b) (hh M e (j + 1) (b + 1 + 2) (m + 1 + 2)) Q
    obtain ⟨l2, h2⟩ := hh_unwind M e Q j (b + 1) (m + 1)
    refine ⟨l2 ++ S ⬝ tw M b ⬝ (hh M e (j + 1) (b + 1 + 2) (m + 1 + 2) ⬝ xv Q) ::
      xv Q ⬝ (hh M e (j + 1) (b + 1 + 2) (m + 1 + 2) ⬝ xv Q) :: l0, fun s => ?_⟩
    have h3 := (h1 s).trans (h2 _)
    rw [show m + 1 + j + 3 = m + (j + 1) + 3 by omega, show b + 1 + j = b + (j + 1) by omega] at h3
    rw [List.append_assoc]
    exact h3.cast (by omega)

/-- What the innermost made tower does with the transparent visitor: its rest is fired on the entry behind
(prediction by hand: 4 steps of `fire`, 3 of `xv`). -/
theorem inner_fires (P Q w : Term) :
    Hd 7 (un P ⬝ xv Q ⬝ w)
      (on P [w, xv Q ⬝ w, Q ⬝ (S ⬝ P ⬝ xv Q) ⬝ w,
        S ⬝ P ⬝ xv Q ⬝ (xv Q ⬝ (S ⬝ P ⬝ xv Q)) ⬝ w]) := .of_runH rfl

/-- The top of e's chain (made piece `tw e 0 = e`): the chain fired on any visitor `v` calls `e` itself on `v`. -/
theorem top_calls_e (M e v : Term) (j b : Nat) :
    Hd 1 (hh M e (j + 1) b 0 ⬝ v) (e ⬝ v ⬝ (S ⬝ tw M b ⬝ hh M e j (b + 1) 1 ⬝ v)) := .of_runH rfl

end NoWriter

namespace NoWriter
open PausedCounter (un tw)
open ReaderCompare (hh)
/-- e's chain, top two levels written out: level 0 is `e` itself, level 1 is `un e`; from level 2 on `hh_unwind` applies. -/
theorem hh_top (M e : Term) (j b : Nat) :
    hh M e (j + 2) b 0 = S ⬝ e ⬝ (S ⬝ tw M b ⬝ (S ⬝ un e ⬝ (S ⬝ tw M (b + 1) ⬝ hh M e j (b + 2) 2))) := rfl
end NoWriter
