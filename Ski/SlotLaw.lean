import Ski.Adjacency
open Term HnfS

/-!
# SlotLaw: with the input given as a handle `S U a`, the compare's junk unwinds to the free slot `a`, for every `k < n`

Notes: `notes/UNIV-P4-FEEDBACK.md` §298 (PART 3, agent B; the format is agent C's observation, §299, board entry C 1).
Integrated from agent B's kernel-checked drafts (`Unwind.lean`, namespace `B3`; `Start.lean`, namespace `B4`).
No script, no search, no enumeration.  Every run is a hand trace checked by the kernel (`.of_runH rfl`), or an induction /
composition of such runs.  Statements are unchanged from the drafts.

SETTING.  Made tower `tw S k` (made bottom `S`, PausedCounter's units `un`).  The input `U = tw P n` (resp. `tw M n`) is
NOT given bare: it is given as a HANDLE `S U a` whose SLOT `a` is an arbitrary term.  Any entry `z` behind, any further
arguments `r`.  `xv Q = S S Q` (the transparent visitor: `S S Q c d ⇒ c d (Q c d)`).

PROVED (pure head steps `Hd`; `P`, `M`, `a`, `z`, `Q`, `W`, … arbitrary unless a hypothesis says otherwise).
* `slot_law` (hypotheses `1 ≤ k`, `k < n`): `∃ Q l, ∀ r`, from `tw S k ⬝ (S ⬝ tw P n ⬝ a) ⬝ z` (then `r`), after exactly
  `if k = 1 then 16 else 34 k - 21` steps the term `a ⬝ xv Q` is at the head, on
  `S (tw P (n - 2)) (a ⬝ xv Q)` (the handle on the input after TWO units, slot `a ⬝ xv Q`), then `xv Q ⬝ (a ⬝ xv Q)`, then
  the junk `l`, then `r`.  `Q` is existential in `slot_law`; `unwind_one` / `unwind_succ` name it
  (`hc P a 0 1 (m + 2)`, resp. `hc P a (j + 1) 1 (m + 2)`).
* `exit_law` (hypotheses `1 ≤ k`, `n ≤ k`): `∃ l, ∀ r`, from `tw S k ⬝ (S ⬝ tw M n ⬝ a) ⬝ z` (then `r`) the exit `M` is
  at the head after exactly `if n = k then 10 k + 2 else 10 n + 5` steps, on `l ++ r` (`n = 0` included: 5 steps).
  From `exit_eq` (`n = k = j + 1`, `10 j + 12`) and `exit_lt` (`n < k`, `10 n + 5`).
  So for ANY slot `a`: the round with the handle input calls `a` (on a transparent visitor) if `k < n`, and has `M` at
  the head if `n ≤ k`.  "At the head" says something only if the head of `a ⬝ xv Q` (i.e. of `a`), resp. of `M`, is not
  `S`.
* The pieces, every entry named: `lay` (one compare layer against a handle, 10 steps): `un A ⬝ h₀ ⬝ w`, `h₀ = S (un P) a`,
  comes to `A` on `[h', h₀ h', j₁, j₂, j₃, j₄]` with `a' = S A h₀`, `h' = S P a'`, and the FOUR JUNK ITEMS
  `j₁ = a ⬝ a'`, `j₂ = h' ⬝ (a' ⬝ h') ⬝ (a ⬝ a')`, `j₃ = w` (the old entry, passed on), `j₄ = a' ⬝ (h₀ ⬝ a') ⬝ w`.
  `bot` (6 steps: the made bottom `S` fires the third entry as visitor of the input rest), `bot_exit` (2), `lay_exit` (5),
  `up24` / `up21` (ONE UNWINDING LAYER, 24 resp. 21 steps: `S (un (un A)) (S (un (un W)) V') ⬝ xv Q` ⇒ `V' ⬝ xv Q` at the
  head, ten resp. eight entries named), `up24x`, `up21x`, `walk` (the compare walk, `10 j + 10`), `chain` (`24 (j + 1)`),
  `unwind_one` (`k = 1`, input `m + 2`, 16 steps), `unwind_succ` (`k = j + 2`, input `m + j + 3`, `34 j + 47` steps).
  Definitions: `xv`, `hc` (the handle chain), `vs` (its slots), `hc_eq`.
* START AND PUSH (agent B's two small gadgets, `rfl`): `start` (4 steps: `S S b (S (S T)) y` ⇒ `T ⬝ (y ⬝ C) ⬝ (C ⬝ (y ⬝ C))`,
  `C = b (S (S T)) y`: the tower `T` fired on the handle input `y C`), `push` (2 steps:
  `S S F (S S P D) y` ⇒ `S S P D y (F (S S P D) y)`: a front entry moved behind `y`).

WHAT THIS IS NOT.  Not a slot that writes: `a` is free, and no slot `a_k` with
`a_k ⇒ tw S (k + 1) (S U a_(k+1))` (the missing self-reproducing slot, §298) is given or excluded.  Not a loop and not a
round law: no theorem takes one round start to the next.  B's hand dead end (two terms from one data copy in a fixed
order) is not a theorem.  Nothing about machines or universality.
Credit: PART 3, agent B (notes §298); the handle-input format is agent C's (§299).  `SlotRound` uses this module.
AFTER REVIEW (§301; this block corrects the prose above where they differ).  `slot_law` needs `1 ≤ k` and the entry
`z`; `Q` is existential (in the proof it is the original handle `S (tw P n) a` for `k = 1` and a handle chain ending in
it for `k ≥ 2`); the slot's first entry is a handle on the input after TWO units, for every `k`.  `exit_law`: `1 ≤ k`,
`n ≤ k` (`n = 0` included); `k = 0` is never covered.  "Transparent" is a hand reading of `S S Q`.  In `start`, "the
handle input `y C`" holds only for `y = S U`.  The input is in no NAMED entry of the continuation (CORRECTED, §316: "does not receive the
input intact" was false: in the proof `Q` is a chain of handles ending in the original handle `S (tw P n) a`, so the full
input occurs inside `S S Q`; for `k = 1`, `Q` is that handle; the statement does not export this).
-/

namespace SlotLaw
open PausedCounter (un tw sg)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)

/-- The transparent visitor: `S S Q c d ⇒ c d (Q c d)`. -/
def xv (Q : Term) : Term := S ⬝ S ⬝ Q

/-- The handle chain over the handle input `S (tw P _) a`: `hc j b m` after `j` layers, `b` made and `m` input
units left. -/
def hc (P a : Term) : Nat → Nat → Nat → Term
  | 0, _, m => S ⬝ tw P m ⬝ a
  | j + 1, b, m => S ⬝ tw P m ⬝ (S ⬝ tw S b ⬝ hc P a j (b + 1) (m + 1))

/-- The slot of `hc j b m`. -/
def vs (P a : Term) : Nat → Nat → Nat → Term
  | 0, _, _ => a
  | j + 1, b, m => S ⬝ tw S b ⬝ hc P a j (b + 1) (m + 1)

theorem hc_eq (P a : Term) (j b m : Nat) : hc P a j b m = S ⬝ tw P m ⬝ vs P a j b m := by cases j <;> rfl

/-- One compare layer against a handle (= `ReaderCompare.r1_handle_full`, every entry named). -/
theorem lay (A P a w : Term) :
    Hd 10 (un A ⬝ (S ⬝ un P ⬝ a) ⬝ w)
      (on A [S ⬝ P ⬝ (S ⬝ A ⬝ (S ⬝ un P ⬝ a)), S ⬝ un P ⬝ a ⬝ (S ⬝ P ⬝ (S ⬝ A ⬝ (S ⬝ un P ⬝ a))),
        a ⬝ (S ⬝ A ⬝ (S ⬝ un P ⬝ a)),
        S ⬝ P ⬝ (S ⬝ A ⬝ (S ⬝ un P ⬝ a)) ⬝ (S ⬝ A ⬝ (S ⬝ un P ⬝ a) ⬝ (S ⬝ P ⬝ (S ⬝ A ⬝ (S ⬝ un P ⬝ a)))) ⬝
          (a ⬝ (S ⬝ A ⬝ (S ⬝ un P ⬝ a))),
        w, S ⬝ A ⬝ (S ⬝ un P ⬝ a) ⬝ (S ⬝ un P ⬝ a ⬝ (S ⬝ A ⬝ (S ⬝ un P ⬝ a))) ⬝ w]) := .of_runH rfl

/-- The made bottom `S` on the last handle `S (un W) X`: 6 steps to the third entry `x` as visitor of the input rest. -/
theorem bot (W X g x : Term) :
    Hd 6 (S ⬝ (S ⬝ un W ⬝ X) ⬝ g ⬝ x)
      (on x [S ⬝ W ⬝ x, X ⬝ x, S ⬝ W ⬝ x ⬝ (x ⬝ (S ⬝ W ⬝ x)) ⬝ (X ⬝ x), g ⬝ x]) := .of_runH rfl

/-- The made bottom `S` on the last handle when the input rest is the exit `M`: 2 steps to `M`. -/
theorem bot_exit (M X g x : Term) :
    Hd 2 (S ⬝ (S ⬝ M ⬝ X) ⬝ g ⬝ x) (on M [x, X ⬝ x, g ⬝ x]) := .of_runH rfl

/-- A made unit on a handle whose input rest is the exit `M`: 5 steps to `M` (`ReaderCompare.r1_bottom_handle`). -/
theorem lay_exit (A M a w : Term) :
    Hd 5 (un A ⬝ (S ⬝ M ⬝ a) ⬝ w)
      (on M [S ⬝ A ⬝ (S ⬝ M ⬝ a), a ⬝ (S ⬝ A ⬝ (S ⬝ M ⬝ a)), w,
        S ⬝ A ⬝ (S ⬝ M ⬝ a) ⬝ (S ⬝ M ⬝ a ⬝ (S ⬝ A ⬝ (S ⬝ M ⬝ a))) ⬝ w]) := .of_runH rfl

/-- **Unwinding layer, made rest of two or more units: 24 steps.** -/
theorem up24 (A W V' Q : Term) :
    Hd 24 (S ⬝ un (un A) ⬝ (S ⬝ un (un W) ⬝ V') ⬝ xv Q)
      (on (V' ⬝ xv Q) [S ⬝ W ⬝ (V' ⬝ xv Q), xv Q ⬝ (V' ⬝ xv Q),
        S ⬝ W ⬝ (V' ⬝ xv Q) ⬝ (V' ⬝ xv Q ⬝ (S ⬝ W ⬝ (V' ⬝ xv Q))) ⬝ (xv Q ⬝ (V' ⬝ xv Q)),
        Q ⬝ (S ⬝ un W ⬝ xv Q) ⬝ (V' ⬝ xv Q),
        S ⬝ un W ⬝ xv Q ⬝ (xv Q ⬝ (S ⬝ un W ⬝ xv Q)) ⬝ (V' ⬝ xv Q),
        S ⬝ A ⬝ (S ⬝ un (un W) ⬝ V' ⬝ xv Q),
        xv Q ⬝ (S ⬝ un (un W) ⬝ V' ⬝ xv Q),
        S ⬝ A ⬝ (S ⬝ un (un W) ⬝ V' ⬝ xv Q) ⬝ (S ⬝ un (un W) ⬝ V' ⬝ xv Q ⬝ (S ⬝ A ⬝ (S ⬝ un (un W) ⬝ V' ⬝ xv Q))) ⬝
          (xv Q ⬝ (S ⬝ un (un W) ⬝ V' ⬝ xv Q)),
        Q ⬝ (S ⬝ un A ⬝ xv Q) ⬝ (S ⬝ un (un W) ⬝ V' ⬝ xv Q),
        S ⬝ un A ⬝ xv Q ⬝ (xv Q ⬝ (S ⬝ un A ⬝ xv Q)) ⬝ (S ⬝ un (un W) ⬝ V' ⬝ xv Q)]) := .of_runH rfl

/-- **Unwinding layer, made rest of one unit: 21 steps.** -/
theorem up21 (W V' Q : Term) :
    Hd 21 (S ⬝ un S ⬝ (S ⬝ un (un W) ⬝ V') ⬝ xv Q)
      (on (V' ⬝ xv Q) [S ⬝ W ⬝ (V' ⬝ xv Q), xv Q ⬝ (V' ⬝ xv Q),
        S ⬝ W ⬝ (V' ⬝ xv Q) ⬝ (V' ⬝ xv Q ⬝ (S ⬝ W ⬝ (V' ⬝ xv Q))) ⬝ (xv Q ⬝ (V' ⬝ xv Q)),
        Q ⬝ (S ⬝ un W ⬝ xv Q) ⬝ (V' ⬝ xv Q),
        S ⬝ un W ⬝ xv Q ⬝ (xv Q ⬝ (S ⬝ un W ⬝ xv Q)) ⬝ (V' ⬝ xv Q),
        Q ⬝ (S ⬝ S ⬝ xv Q) ⬝ (S ⬝ un (un W) ⬝ V' ⬝ xv Q),
        xv Q ⬝ (S ⬝ un (un W) ⬝ V' ⬝ xv Q) ⬝ (Q ⬝ (S ⬝ S ⬝ xv Q) ⬝ (S ⬝ un (un W) ⬝ V' ⬝ xv Q)),
        S ⬝ S ⬝ xv Q ⬝ (xv Q ⬝ (S ⬝ S ⬝ xv Q)) ⬝ (S ⬝ un (un W) ⬝ V' ⬝ xv Q)]) := .of_runH rfl


/-- **The compare walk with the handle input**, `j + 1` layers, `10 j + 10` steps; the third entry is the slot of the
old handle applied to the slot of the new one. -/
theorem walk (P a : Term) : ∀ (j b m : Nat) (z : Term), ∃ l,
    Hd (10 * j + 10) (tw S (b + j + 1) ⬝ hc P a 0 (b + j + 1) (m + j + 1) ⬝ z)
      (on (tw S b) (hc P a (j + 1) b m :: hc P a j (b + 1) (m + 1) ⬝ hc P a (j + 1) b m ::
        vs P a j (b + 1) (m + 1) ⬝ vs P a (j + 1) b m :: l))
  | 0, b, m, z => ⟨_, lay (tw S b) (tw P m) a z⟩
  | j + 1, b, m, z => by
    obtain ⟨l1, h1⟩ := walk P a j (b + 1) (m + 1) z
    have h2 := lay (tw S b) (tw P m) (vs P a (j + 1) (b + 1) (m + 1)) (hc P a j (b + 1 + 1) (m + 1 + 1) ⬝ hc P a (j + 1) (b + 1) (m + 1))
    rw [show b + (j + 1) + 1 = b + 1 + j + 1 by omega, show m + (j + 1) + 1 = m + 1 + j + 1 by omega]
    exact ⟨_, (h1.trans (over h2 _)).cast (by omega)⟩

theorem up24x (A W V' Q : Term) : ∃ l0, ∀ s : List Term,
    Hd 24 (on (S ⬝ un (un A) ⬝ (S ⬝ un (un W) ⬝ V') ⬝ xv Q) s)
      (on (V' ⬝ xv Q) (S ⬝ W ⬝ (V' ⬝ xv Q) :: xv Q ⬝ (V' ⬝ xv Q) :: (l0 ++ s))) :=
  ⟨_, fun s => over (up24 A W V' Q) s⟩

theorem up21x (W V' Q : Term) : ∃ l0, ∀ s : List Term,
    Hd 21 (on (S ⬝ un S ⬝ (S ⬝ un (un W) ⬝ V') ⬝ xv Q) s)
      (on (V' ⬝ xv Q) (S ⬝ W ⬝ (V' ⬝ xv Q) :: xv Q ⬝ (V' ⬝ xv Q) :: (l0 ++ s))) :=
  ⟨_, fun s => over (up21 W V' Q) s⟩

/-- **The unwinding chain** (made rest `b + 2 ≥ 2` at every layer): `24 (j + 1)` steps from the slot `vs (j+1)` applied
to the transparent visitor to the original slot `a` applied to it; the junk `l` does not depend on the stack `s`. -/
theorem chain (P a Q : Term) : ∀ (j b m : Nat), ∃ l, ∀ s : List Term,
    Hd (24 * (j + 1)) (on (vs P a (j + 1) (b + 2) (m + 1) ⬝ xv Q) s)
      (on (a ⬝ xv Q) (S ⬝ tw P (m + j) ⬝ (a ⬝ xv Q) :: xv Q ⬝ (a ⬝ xv Q) :: (l ++ s)))
  | 0, b, m => by
    obtain ⟨l0, h⟩ := up24x (tw S b) (tw P m) a Q
    exact ⟨l0, h⟩
  | j + 1, b, m => by
    obtain ⟨l0, h1⟩ := up24x (tw S b) (tw P m) (vs P a (j + 1) (b + 1 + 2) (m + 1 + 1)) Q
    obtain ⟨l2, h2⟩ := chain P a Q j (b + 1) (m + 1)
    refine ⟨l2 ++ S ⬝ tw P m ⬝ (vs P a (j + 1) (b + 1 + 2) (m + 1 + 1) ⬝ xv Q) ::
      xv Q ⬝ (vs P a (j + 1) (b + 1 + 2) (m + 1 + 1) ⬝ xv Q) :: l0, fun s => ?_⟩
    have h3 := (h1 s).trans (h2 _)
    rw [show m + 1 + j = m + (j + 1) by omega] at h3
    rw [List.append_assoc]
    exact h3.cast (by omega : 24 + 24 * (j + 1) = 24 * (j + 1 + 1))

/-- **k = 1**: 16 steps to the slot `a` applied to the transparent visitor; input of `m + 2` units. -/
theorem unwind_one (P a z : Term) (m : Nat) : ∃ l, ∀ r,
    Hd 16 (on (tw S 1 ⬝ (S ⬝ tw P (m + 2) ⬝ a) ⬝ z) r)
      (on (a ⬝ xv (hc P a 0 1 (m + 2))) (S ⬝ tw P m ⬝ (a ⬝ xv (hc P a 0 1 (m + 2))) ::
        xv (hc P a 0 1 (m + 2)) ⬝ (a ⬝ xv (hc P a 0 1 (m + 2))) :: (l ++ r))) := by
  obtain ⟨l1, h1⟩ := walk P a 0 0 (m + 1) z
  have h2 := over (bot (tw P m) (xv (hc P a 0 1 (m + 2))) (hc P a 0 1 (m + 1 + 1) ⬝ hc P a 1 0 (m + 1))
    (vs P a 0 1 (m + 2) ⬝ vs P a 1 0 (m + 1))) l1
  exact ⟨_, fun r => over (h1.trans h2) r⟩

/-- **k = j + 2**: `34 j + 47` (= 34 k - 21) steps to the slot `a` applied to the transparent visitor
`X = S S (hc (j+1) 1 (m+2))`, on the input after two units; input of `m + j + 3 = m + k + 1` units. -/
theorem unwind_succ (P a z : Term) (j m : Nat) : ∃ l, ∀ r,
    Hd (34 * j + 47) (on (tw S (j + 2) ⬝ (S ⬝ tw P (m + j + 3) ⬝ a) ⬝ z) r)
      (on (a ⬝ xv (hc P a (j + 1) 1 (m + 2))) (S ⬝ tw P (m + j + 1) ⬝ (a ⬝ xv (hc P a (j + 1) 1 (m + 2))) ::
        xv (hc P a (j + 1) 1 (m + 2)) ⬝ (a ⬝ xv (hc P a (j + 1) 1 (m + 2))) :: (l ++ r))) := by
  obtain ⟨l1, h1⟩ := walk P a (j + 1) 0 (m + 1) z
  rw [show 0 + (j + 1) + 1 = j + 2 by omega, show m + 1 + (j + 1) + 1 = m + j + 3 by omega] at h1
  have h2 := over (bot (tw P m) (xv (hc P a (j + 1) 1 (m + 2))) (hc P a (j + 1) 1 (m + 1 + 1) ⬝ hc P a (j + 2) 0 (m + 1))
    (vs P a (j + 1) 1 (m + 2) ⬝ vs P a (j + 2) 0 (m + 1))) l1
  have h12 := h1.trans h2
  cases j with
  | zero =>
    obtain ⟨l3, h3⟩ := up21x (tw P (m + 1)) a (hc P a 1 1 (m + 2))
    have h123 := h12.trans (h3 _)
    exact ⟨_, fun r => over (h123.cast (by omega : 10 * (0 + 1) + 10 + 6 + 21 = 34 * 0 + 47)) r⟩
  | succ i =>
    obtain ⟨l3, h3⟩ := up21x (tw P (m + 1)) (vs P a (i + 1) 2 (m + 3)) (hc P a (i + 1 + 1) 1 (m + 2))
    have h123 := h12.trans (h3 _)
    obtain ⟨l4, h4⟩ := chain P a (hc P a (i + 1 + 1) 1 (m + 2)) i 0 (m + 2)
    have h5 := h123.trans (h4 _)
    rw [show m + 2 + i = m + (i + 1) + 1 by omega] at h5
    exact ⟨_, fun r => over (h5.cast (by omega : 10 * (i + 1 + 1) + 10 + 6 + 21 + 24 * (i + 1) = 34 * (i + 1) + 47)) r⟩

/-- **Exit, input = made** (`k = j + 1` units each): `10 k + 2` steps to `M`. -/
theorem exit_eq (M a z : Term) (j : Nat) : ∃ l, ∀ r,
    Hd (10 * j + 12) (on (tw S (j + 1) ⬝ (S ⬝ tw M (j + 1) ⬝ a) ⬝ z) r) (on M (l ++ r)) := by
  obtain ⟨l1, h1⟩ := walk M a j 0 0 z
  rw [show 0 + j + 1 = j + 1 by omega] at h1
  have h2 := over (bot_exit M (xv (hc M a j 1 1)) (hc M a j 1 (0 + 1) ⬝ hc M a (j + 1) 0 0)
    (vs M a j 1 1 ⬝ vs M a (j + 1) 0 0)) l1
  exact ⟨_, fun r => over (h1.trans h2) r⟩

/-- **Exit, input < made** (input `n`, made `c + 1 + n`): `10 n + 5` steps to `M`. -/
theorem exit_lt (M a z : Term) (n c : Nat) : ∃ l, ∀ r,
    Hd (10 * n + 5) (on (tw S (c + 1 + n) ⬝ (S ⬝ tw M n ⬝ a) ⬝ z) r) (on M (l ++ r)) := by
  cases n with
  | zero =>
    exact ⟨_, fun r => over (lay_exit (tw S c) M a z) r⟩
  | succ j =>
    obtain ⟨l1, h1⟩ := walk M a j (c + 1) 0 z
    rw [show c + 1 + j + 1 = c + 1 + (j + 1) by omega, show 0 + j + 1 = j + 1 by omega] at h1
    have h2 := over (lay_exit (tw S c) M (vs M a (j + 1) (c + 1) 0) (hc M a j (c + 1 + 1) (0 + 1) ⬝ hc M a (j + 1) (c + 1) 0)) (vs M a j (c + 1 + 1) (0 + 1) ⬝ vs M a (j + 1) (c + 1) 0 :: l1)
    exact ⟨_, fun r => over ((h1.trans h2).cast (by omega : 10 * j + 10 + 5 = 10 * (j + 1) + 5)) r⟩


/-- **THE SLOT LAW in `k`, `n` form** (`1 ≤ k < n`): from `tw S k ⬝ (S ⬝ tw P n ⬝ a) ⬝ z` the slot `a`, applied to a
transparent visitor `X = S S Q`, is at the head after exactly `16` (k = 1) resp. `34 k - 21` (k ≥ 2) steps, its first
entry the handle on the input after two units with slot `a X`. -/
theorem slot_law (P a z : Term) {k n : Nat} (hk : 1 ≤ k) (hn : k < n) : ∃ Q l, ∀ r,
    Hd (if k = 1 then 16 else 34 * k - 21) (on (tw S k ⬝ (S ⬝ tw P n ⬝ a) ⬝ z) r)
      (on (a ⬝ xv Q) (S ⬝ tw P (n - 2) ⬝ (a ⬝ xv Q) :: xv Q ⬝ (a ⬝ xv Q) :: (l ++ r))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k + 1 := ⟨n - k - 1, by omega⟩
  rcases Nat.lt_or_ge k 2 with h2 | h2
  · obtain rfl : k = 1 := by omega
    obtain ⟨l, h⟩ := unwind_one P a z m
    refine ⟨hc P a 0 1 (m + 2), l, fun r => ?_⟩
    rw [if_pos rfl, show m + 1 + 1 - 2 = m by omega]
    exact h r
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    obtain ⟨l, h⟩ := unwind_succ P a z j m
    refine ⟨hc P a (j + 1) 1 (m + 2), l, fun r => ?_⟩
    rw [if_neg (by omega), show m + (j + 2) + 1 - 2 = m + j + 1 by omega,
      show m + (j + 2) + 1 = m + j + 3 by omega]
    exact (h r).cast (by omega)

/-- **THE EXIT LAW in `k`, `n` form** (`n ≤ k`, `1 ≤ k`): `M` at the head after exactly `10 k + 2` (n = k) resp.
`10 n + 5` (n < k) steps. -/
theorem exit_law (M a z : Term) {k n : Nat} (hk : 1 ≤ k) (hn : n ≤ k) : ∃ l, ∀ r,
    Hd (if n = k then 10 * k + 2 else 10 * n + 5) (on (tw S k ⬝ (S ⬝ tw M n ⬝ a) ⬝ z) r) (on M (l ++ r)) := by
  rcases Nat.lt_or_ge n k with h | h
  · obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 + n := ⟨k - n - 1, by omega⟩
    obtain ⟨l, hl⟩ := exit_lt M a z n c
    exact ⟨l, fun r => by rw [if_neg (by omega)]; exact hl r⟩
  · obtain rfl : n = k := by omega
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    obtain ⟨l, hl⟩ := exit_eq M a z j
    exact ⟨l, fun r => by rw [if_pos rfl]; exact (hl r).cast (by omega)⟩


/-! ## Start configuration and push gadget (agent B, `Start.lean`) -/

/-- Start config: `S S b (S (S T)) y` fires `T` on `y C`, `C = b (S (S T)) y`, after 4 steps. -/
theorem start (T b y : Term) :
    Hd 4 (S ⬝ S ⬝ b ⬝ (S ⬝ (S ⬝ T)) ⬝ y)
      (T ⬝ (y ⬝ (b ⬝ (S ⬝ (S ⬝ T)) ⬝ y)) ⬝ (b ⬝ (S ⬝ (S ⬝ T)) ⬝ y ⬝ (y ⬝ (b ⬝ (S ⬝ (S ⬝ T)) ⬝ y)))) := .of_runH rfl
/-- Push gadget. -/
theorem push (F P D y : Term) :
    Hd 2 (S ⬝ S ⬝ F ⬝ (S ⬝ S ⬝ P ⬝ D) ⬝ y) (S ⬝ S ⬝ P ⬝ D ⬝ y ⬝ (F ⬝ (S ⬝ S ⬝ P ⬝ D) ⬝ y)) := .of_runH rfl

end SlotLaw
