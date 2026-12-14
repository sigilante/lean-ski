import Ski.ReaderCompare
open Term HnfS

/-!
# Lead (A): one write makes the next unit and starts the compare of the old tower; the next compare waits at a place that moves (UNIV-P4-FEEDBACK §259)

Script: `notes/checks/univ/fb254a_leadA.py` (registered prediction, held for all `k, n ≤ 6`; log `logs/fb254a_leadA.log`).

THE RULE (`leadA`, any `T`, `z`, further arguments, exactly 6 steps): `sg cc (S T) z` comes to `T` on `[z, un T z, jA T z, …]`:
`S S S cc → S cc (S cc)`; `S cc (S cc) (S T) → cc (S T) (un T)` (the unit `un T = S cc (S T)` is written whole); then
`cc (S T) (un T) z` → `S T (un T) z J` → `T z (un T z) J`.  The OLD tower `T` is fired on `z`; the NEW tower applied to `z`
waits as the second entry.  `wait_eq`: `un (tw E k) ⬝ z = tw E (k + 1) ⬝ z` (rfl), so with `z` the input the waiting term is
literally the next round's compare (`ReaderCompare.compare_le` / `compare_gt` at `k + 1`, with whatever entry follows it).
ONE ROUND (`rs E M k n = sg cc (S (tw E k)) (tw M n)`; all `E`, `M`, all further arguments `r`):
* `round_zero`: after 6 steps `E` on `[tw M n, tw E 1 ⬝ tw M n, jA, r…]`: the waiting term is the SECOND entry.
* `round_le` (`1 ≤ k ≤ n`): after EXACTLY `10 k + 5` steps `E` is at the head on `[hh k 0 (n - k), hh (k - 1) 1 (n - k + 1) ⬝ …]`
  (ReaderCompare's handles: a counter of count `n - k` on `M`), and the waiting term `tw E (k + 1) ⬝ tw M n` stands exactly
  `4 (k - 1)` places behind those two entries (stack place `4 k - 2`, counting from 0).
* `round_gt` (`n < k`): after EXACTLY `10 n + 10` steps `M` is at the head, first entry `S (tw E (k - n - 1)) (hh n (k - n) 0)`
  (a counter of count `k - n - 1` on `E`).
So the round compares the made count `k` (the OLD tower) with the input: `k ≤ n` → `E` arrives; `k > n` → `M` arrives.  The
write of round `k` makes `k + 1` units while round `k` compares `k`: the off-by-one of the lead.
THE NEGATIVE AT THE FIXED PLACES (`first_two`, `first_two_wait`, with the marks `E = K`, `M = I`, `1 ≤ k`): neither of `E`'s first
two entries holds the made tower `tw K k` as a subterm (`Occ`), hence neither holds the written tower `tw K (k + 1)` nor the
waiting term `tw K (k + 1) ⬝ z`.  (`not_in_hh`: the handle chain `hh K I j b m` holds no `tw K k` when `b + j ≤ k`.)
WHAT THIS IS NOT.  NOT THE LOOP: no fixed `E` is given that continues; after `E`'s arrival nothing is stated.  The KEEP fails in
the precise sense of `round_le`: the waiting term is at place `4 k - 2`, which depends on `k`, and `first_two` says the two
entries (places 0 and 1, named by the theorems) do not hold it (nor the made tower).  It is NOT shown that no entry at another
fixed place (2, 3, …) holds it, nor that no fixed `E` can reach it (the list in front of it is existential here; a fixed `E`
that walks the `4 (k - 1)` entries in front is not excluded).  `E`, `M` are arbitrary in the rounds ("comes to the head" says
something only when their heads are not `S`); `first_two` is proved for `K`, `I` only.  No marks, no calls: pure `Hd`.  The
start `rs E M k n` holds the made tower `tw E k` (it is a ROUND, not a run from a fixed start); `tw E (k + 1)` is made in the
run (`leadA`: written by the step `S cc (S cc) (S T) → cc (S T) (un T)`).  Nothing about machines or universality.
-/

namespace WriteCompare
open PausedCounter (un tw sg)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open ReaderCompare (hh)

/-- The junk that lead (A) leaves behind the waiting term. -/
def jA (T z : Term) : Term := un T ⬝ (S ⬝ T ⬝ un T) ⬝ z

/-- **Lead (A).** -/
theorem leadA (T z : Term) (r : List Term) :
    Hd 6 (on (sg ⬝ KeepWalk.cc ⬝ (S ⬝ T) ⬝ z) r) (on T (z :: (un T ⬝ z) :: jA T z :: r)) :=
  (Hd.of_runH rfl : Hd 6 (sg ⬝ KeepWalk.cc ⬝ (S ⬝ T) ⬝ z) _).apps r

/-- The start of round `k`: lead (A) on the made tower of `k` units and the input of `n` units. -/
def rs (E M : Term) (k n : Nat) : Term := sg ⬝ KeepWalk.cc ⬝ (S ⬝ tw E k) ⬝ tw M n

/-- The waiting term is the next compare: the tower of `k + 1` units on the input. -/
theorem wait_eq (E z : Term) (k : Nat) : un (tw E k) ⬝ z = tw E (k + 1) ⬝ z := rfl

/-- Round 0: `E` at once, the waiting term second. -/
theorem round_zero (E M : Term) (n : Nat) (r : List Term) :
    Hd 6 (on (rs E M 0 n) r) (on E (tw M n :: (tw E 1 ⬝ tw M n) :: jA E (tw M n) :: r)) :=
  leadA E (tw M n) r

/-- **One round, made ≤ input**: `E` after `10 k + 5` steps; the waiting term at stack place `4 k - 2`. -/
theorem round_le (E M : Term) {k n : Nat} (hk : 1 ≤ k) (hn : k ≤ n) : ∃ l₁ l₂, l₁.length = 4 * (k - 1) ∧ ∀ r,
    Hd (10 * k + 5) (on (rs E M k n) r)
      (on E (hh E M k 0 (n - k) :: (hh E M (k - 1) 1 (n - k + 1) ⬝ hh E M k 0 (n - k)) ::
        (l₁ ++ (tw E (k + 1) ⬝ tw M n) :: (l₂ ++ r)))) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + j + 1 := ⟨n - (j + 1), by omega⟩
  obtain ⟨l₁, l₂, hl, h⟩ := ReaderCompare.compare_keep E M (tw E (j + 1 + 1) ⬝ tw M (m + j + 1)) j m
  refine ⟨l₁, l₂ ++ [jA (tw E (j + 1)) (tw M (m + j + 1))], by rw [hl]; omega, fun r => ?_⟩
  rw [show m + j + 1 - (j + 1) = m by omega, show j + 1 - 1 = j by omega]
  have h1 := leadA (tw E (j + 1)) (tw M (m + j + 1)) r
  have h2 := h (jA (tw E (j + 1)) (tw M (m + j + 1)) :: r)
  have e : (l₂ ++ [jA (tw E (j + 1)) (tw M (m + j + 1))]) ++ r = l₂ ++ jA (tw E (j + 1)) (tw M (m + j + 1)) :: r := by simp
  rw [e]
  exact (h1.trans h2).cast (by omega)

/-- **One round, made > input**: `M` after `10 n + 10` steps. -/
theorem round_gt (E M : Term) {k n : Nat} (hn : n < k) : ∃ l, ∀ r,
    Hd (10 * n + 10) (on (rs E M k n) r) (on M ((S ⬝ tw E (k - n - 1) ⬝ hh E M n (k - n) 0) :: (l ++ r))) := by
  obtain ⟨l, h⟩ := ReaderCompare.compare_gt E M (tw E (k + 1) ⬝ tw M n) hn
  refine ⟨l ++ [jA (tw E k) (tw M n)], fun r => ?_⟩
  have h1 := leadA (tw E k) (tw M n) r
  have h2 := h (jA (tw E k) (tw M n) :: r)
  have e : (l ++ [jA (tw E k) (tw M n)]) ++ r = l ++ jA (tw E k) (tw M n) :: r := by simp
  rw [e]
  exact (h1.trans h2).cast (by omega)

end WriteCompare

namespace WriteCompare
open PausedCounter (un tw)
open ReaderCompare (hh)
open TransferLoop (sz)

/-- `Occ t u`: `t` occurs in `u` as a subterm. -/
inductive Occ (t : Term) : Term → Prop
  | refl : Occ t t
  | left {f : Term} (x : Term) : Occ t f → Occ t (f ⬝ x)
  | right (f : Term) {x : Term} : Occ t x → Occ t (f ⬝ x)

theorem Occ.trans {a b c : Term} (h1 : Occ a b) (h2 : Occ b c) : Occ a c := by
  induction h2 with
  | refl => exact h1
  | left x _ ih => exact .left x ih
  | right f _ ih => exact .right f ih

theorem Occ.sz_le {a b : Term} (h : Occ a b) : sz a ≤ sz b := by
  induction h with
  | refl => exact Nat.le_refl _
  | left x _ ih => show _ ≤ sz _ + sz x; omega
  | right f _ ih => show _ ≤ sz f + sz _; omega

theorem Occ.app_inv {t f x : Term} (h : Occ t (f ⬝ x)) : t = f ⬝ x ∨ Occ t f ∨ Occ t x := by
  cases h with
  | refl => exact .inl rfl
  | left _ h => exact .inr (.inl h)
  | right _ h => exact .inr (.inr h)

theorem Occ.atom_inv {t : Term} (h : Occ t S) : t = S := by cases h; rfl

/-- No `K` in a tower on `I`. -/
theorem noK_twI : ∀ m, ¬ Occ K (tw I m)
  | 0 => fun h => by cases h
  | m + 1 => fun h => by
    rcases Occ.app_inv h with e | h | h
    · cases e
    · rcases Occ.app_inv h with e | h | h
      · cases e
      · cases Occ.atom_inv h
      · rcases Occ.app_inv h with e | h | h
        · cases e
        · cases Occ.atom_inv h
        · rcases Occ.app_inv h with e | h | h
          · cases e
          · cases Occ.atom_inv h
          · cases Occ.atom_inv h
    · rcases Occ.app_inv h with e | h | h
      · cases e
      · cases Occ.atom_inv h
      · exact noK_twI m h

theorem K_twK : ∀ k, Occ K (tw K k)
  | 0 => .refl
  | k + 1 => .right _ (.right _ (K_twK k))

theorem twK_not_twI (k m : Nat) : ¬ Occ (tw K k) (tw I m) := fun h => noK_twI m ((K_twK k).trans h)

theorem tw_sz (e : Term) (b : Nat) : sz (tw e b) = 5 * b + sz e := (PausedCounter.sizes S e S S).2.2.1 b

theorem twK_lt {k b : Nat} (hb : b < k) : ¬ Occ (tw K k) (tw K b) := fun h => by
  have := h.sz_le; rw [tw_sz, tw_sz] at this; omega

theorem cc_ne_tw (e : Term) (he : e ≠ KeepWalk.cc) : ∀ b, tw e b ≠ KeepWalk.cc
  | 0 => he
  | _ + 1 => fun h => by cases h

/-- **The made tower is not in the handle chain**: for `b + j ≤ k`, `k ≥ 1`, the tower `tw K k` does not occur in
`hh K I j b m`. -/
theorem not_in_hh {k : Nat} (hk : 1 ≤ k) : ∀ j b m, b + j ≤ k → ¬ Occ (tw K k) (hh K I j b m) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  intro j
  induction j with
  | zero => intro b m _; exact twK_not_twI _ m
  | succ j ih =>
    intro b m hb h
    rcases Occ.app_inv h with e | h | h
    · injection e with e1 e2; injection e1 with _ e3
      exact cc_ne_tw I (by decide) m e3.symm
    · rcases Occ.app_inv h with e | h | h
      · injection e with e1 _; cases e1
      · cases Occ.atom_inv h
      · exact twK_not_twI _ m h
    · rcases Occ.app_inv h with e | h | h
      · injection e with e1 e2; injection e1 with _ e3
        exact cc_ne_tw K (by decide) b e3.symm
      · rcases Occ.app_inv h with e | h | h
        · injection e with e1 _; cases e1
        · cases Occ.atom_inv h
        · exact twK_lt (by omega) h
      · exact ih (b + 1) (m + 1) (by omega) h

/-- **E's first two entries hold no copy of the made tower** (`E = K`, `M = I`, `1 ≤ k`): neither the first entry
`hh K I k 0 m` nor the second `hh K I (k - 1) 1 (m + 1) ⬝ hh K I k 0 m` has `tw K k` as a subterm; hence neither has the
written tower `tw K (k + 1)` nor the waiting term `tw K (k + 1) ⬝ z`, for any `z`. -/
theorem first_two {k : Nat} (hk : 1 ≤ k) (m : Nat) :
    ¬ Occ (tw K k) (hh K I k 0 m) ∧ ¬ Occ (tw K k) (hh K I (k - 1) 1 (m + 1) ⬝ hh K I k 0 m) := by
  refine ⟨not_in_hh hk k 0 m (by omega), fun h => ?_⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rcases Occ.app_inv h with e | h | h
  · injection e with _ e2
    show False
    simp only [hh] at e2
    injection e2 with e3 _; cases e3
  · exact not_in_hh hk _ 1 (m + 1) (by omega) h
  · exact not_in_hh hk (k' + 1) 0 m (by omega) h

theorem wait_has (k : Nat) (z : Term) : Occ (tw K k) (tw K (k + 1) ⬝ z) := .left z (.right _ (.right _ .refl))

theorem first_two_wait {k : Nat} (hk : 1 ≤ k) (m : Nat) (z : Term) :
    ¬ Occ (tw K (k + 1) ⬝ z) (hh K I k 0 m) ∧ ¬ Occ (tw K (k + 1) ⬝ z) (hh K I (k - 1) 1 (m + 1) ⬝ hh K I k 0 m) :=
  ⟨fun h => (first_two hk m).1 ((wait_has k z).trans h), fun h => (first_two hk m).2 ((wait_has k z).trans h)⟩

end WriteCompare
