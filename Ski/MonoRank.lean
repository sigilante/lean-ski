import Ski.PausedCounter
open Term HnfS

/-!
# Mono: the order of the rightmost leaves is kept by head steps (UNIV-P4-FEEDBACK §203, §207)

Notes: `notes/UNIV-P4-FEEDBACK.md` §203; review §207.  From the probe `notes/checks/univ/probes/wzloop2_Mono.lean`.

THE MARKS.  The start is `X K I`, `X` over `S`, with no further argument: the FIRST argument is the mark `K`, the SECOND the mark `I`.  `NoFlip` uses the marks in the OPPOSITE roles (`x I K r`).

`rl t` is the rightmost leaf of `t`; `rk` ranks the leaves: `S` 0, `K` 1, `I` 2.  `Mono t`: in every application `f g` inside `t`, `rk (rl f) ≤ rk (rl g)`.

WHAT IS PROVED.
* `step_mono`, `hd_mono`: `Mono` is kept by HEAD steps (`step?`), from any term, and the rank of the rightmost leaf does not go up.  `start_mono`: `X K I` is `Mono`.
* `rank_order`: in every head run from `X K I`, anywhere in the term, `I` is applied only to terms that end in `I`, and `K` only to terms that end in `K` or `I`.  `no_swap`: no subterm `I K`.  `no_gadget`: no subterm `S A B` with `A` ending in `K` and `B` over `S`.
* `pass`, `pc_pass`: `j` layers `S (S S) ·` on `Z` pass two arguments to `Z`, in `3 j` steps.
* `would_grow`: ONE UNCONDITIONAL RULE, for all terms: `un (un C)` on `pc Z j` and ANY second argument `y` comes in `4 + 3 j` steps to `Z` on `S (un C) (pc Z j)` and `y`.  `would_grow_num`: if `C` is a counter of count `n`, the new state `S (un C) a` is a counter of count `n + 1` UNDER ONE HANDLE whose data is `a` (in `would_grow`: the returner `pc Z j`).

WHAT IS NOT PROVED.
* `Mono` is NOT kept by every reduction step: it is false for inner `K` or `I` contractions (`I (K K I) → I K`).  It is kept by head steps, which is what `hd_mono` says; nothing is said here about inner `S` contractions.
* `would_grow` is a rule, not a statement about a run from `X K I`: it does not say that the term on its left is ever reached (`GrowthWall.no_would_grow` shows a case in which it is not).
* The statements hold up to the first arrival of a mark at the head (`Hd`), for the two marks alone and no further argument.
-/

namespace MonoRank
open PausedCounter
open ParityStack (Hd)
open SteeredLoop (on)

/-- Rightmost leaf. -/
def rl : Term → Term
  | app _ g => rl g
  | t => t
/-- Rank of a leaf: `S` 0, `K` 1, `I` 2. -/
def rk : Term → Nat
  | K => 1
  | I => 2
  | _ => 0
/-- Every application `f g` has `rk (rl f) ≤ rk (rl g)`. -/
def Mono : Term → Prop
  | app f g => rk (rl f) ≤ rk (rl g) ∧ Mono f ∧ Mono g
  | _ => True

theorem step_mono : ∀ {t u : Term}, step? t = some u → Mono t → Mono u ∧ rk (rl u) ≤ rk (rl t)
  | S, _, h, _ => by simp [step?] at h
  | K, _, h, _ => by simp [step?] at h
  | I, _, h, _ => by simp [step?] at h
  | app f x, u, h, hm => by
    obtain ⟨h0, hf, hx⟩ := hm
    simp only [step?] at h
    split at h
    · rename_i f' hf'
      cases h
      obtain ⟨m1, r1⟩ := step_mono hf' hf
      exact ⟨⟨Nat.le_trans r1 h0, m1, hx⟩, Nat.le_refl _⟩
    · split at h
      · cases h; exact ⟨hx, Nat.le_refl _⟩
      · cases h
        exact ⟨hf.2.2, h0⟩
      · cases h
        rename_i y z
        obtain ⟨hyz, ⟨_, _, hy⟩, hz⟩ := hf
        exact ⟨⟨Nat.le_refl _, ⟨Nat.le_trans hyz h0, hy, hx⟩, ⟨h0, hz, hx⟩⟩, Nat.le_refl _⟩
      · simp at h

/-- **Mono is kept by every head run.** -/
theorem hd_mono {n : Nat} {t v : Term} (h : Hd n t v) (hm : Mono t) : Mono v := by
  induction h with
  | refl _ => exact hm
  | step h1 _ _ ih => exact ih (step_mono h1 hm).1

theorem pure_mono : ∀ {t : Term}, PureS t → Mono t ∧ rl t = S
  | _, .S => ⟨trivial, rfl⟩
  | _, .app hf hx => by
    obtain ⟨mf, rf⟩ := pure_mono hf
    obtain ⟨mx, rx⟩ := pure_mono hx
    exact ⟨⟨by simp [rf, rx], mf, mx⟩, rx⟩

/-- The start `X K I`, `X` over `S`, is Mono. -/
theorem start_mono {X : Term} (hX : PureS X) : Mono (X ⬝ K ⬝ I) := by
  obtain ⟨m, r⟩ := pure_mono hX
  exact ⟨(by decide : rk K ≤ rk I), ⟨by simp [rl, r, rk], m, trivial⟩, trivial⟩

theorem mono_front : ∀ (l : List Term) {t : Term}, Mono (on t l) → Mono t
  | [], _, h => h
  | a :: l, t, h => (mono_front l (t := t ⬝ a) h).2.1

/-- Subterms. -/
inductive Occ (s : Term) : Term → Prop
  | refl : Occ s s
  | left {f g : Term} : Occ s f → Occ s (f ⬝ g)
  | right {f g : Term} : Occ s g → Occ s (f ⬝ g)

theorem mono_occ {s t : Term} (h : Occ s t) (hm : Mono t) : Mono s := by
  induction h with
  | refl => exact hm
  | left _ ih => exact ih hm.2.1
  | right _ ih => exact ih hm.2.2

theorem rl_leaf : ∀ t : Term, rl t = S ∨ rl t = K ∨ rl t = I
  | S => .inl rfl
  | K => .inr (.inl rfl)
  | I => .inr (.inr rfl)
  | app _ g => rl_leaf g

/-- **THE ORDER OF THE MARKS.**  In every head run from `X K I` (`X` over `S`, the marks `K`, `I` inert, no further
argument), at every step and anywhere in the term: `I` is applied only to terms whose rightmost leaf is `I`,
and `K` only to terms whose rightmost leaf is `K` or `I`. -/
theorem rank_order {X : Term} (hX : PureS X) {n : Nat} {v g : Term} (h : Hd n (X ⬝ K ⬝ I) v) :
    (Occ (I ⬝ g) v → rl g = I) ∧ (Occ (K ⬝ g) v → rl g ≠ S) := by
  have hm := hd_mono h (start_mono hX)
  constructor
  · intro ho
    have h2 := (mono_occ ho hm).1
    rcases rl_leaf g with e | e | e <;> simp [e, rl, rk] at h2 ⊢
  · intro ho e
    have h2 := (mono_occ ho hm).1
    simp [e, rl, rk] at h2

/-- In particular no closed `X` reaches `I K` (the second argument applied to the first), anywhere. -/
theorem no_swap {X : Term} (hX : PureS X) {n : Nat} {v : Term} (h : Hd n (X ⬝ K ⬝ I) v) : ¬ Occ (I ⬝ K) v :=
  fun ho => by have := (rank_order hX (g := K) h).1 ho; simp [rl] at this

/-- **No stuck `S A B` with `A` ending in the first argument and `B` over `S`**, anywhere in any head
run from `X K I`: e.g. the gadget `S (un (un K)) (S (S S))`, which would apply `un (un K)` to `I` and
`S (S S) I`. -/
theorem no_gadget {X : Term} (hX : PureS X) {n : Nat} {v A B : Term} (h : Hd n (X ⬝ K ⬝ I) v)
    (hA : rl A = K) (hB : PureS B) : ¬ Occ (S ⬝ A ⬝ B) v := by
  intro ho
  have h2 := (mono_occ ho (hd_mono h (start_mono hX))).1
  simp [rl, hA, (pure_mono hB).2, rk] at h2

/-! ## The pass-through and the round it would give -/

/-- `S (S S) L` passes two arguments to `L`, junk after them. -/
theorem pass (L x y : Term) (r : List Term) :
    Hd 3 (on (S ⬝ (S ⬝ S) ⬝ L ⬝ x ⬝ y) r) (on (L ⬝ x ⬝ y ⬝ (x ⬝ (L ⬝ x) ⬝ y)) r) :=
  (Hd.of_runH rfl : Hd 3 (S ⬝ (S ⬝ S) ⬝ L ⬝ x ⬝ y) _).apps r

/-- `j` layers `S (S S) ·` on `Z`. -/
def pc (Z : Term) : Nat → Term
  | 0 => Z
  | j + 1 => S ⬝ (S ⬝ S) ⬝ pc Z j

theorem pc_pass (Z x y : Term) : ∀ j, ∃ l, ∀ r, Hd (3 * j) (on (pc Z j ⬝ x ⬝ y) r) (on (Z ⬝ x ⬝ y) (l ++ r))
  | 0 => ⟨[], fun r => .refl _⟩
  | j + 1 => by
    obtain ⟨l, h⟩ := pc_pass Z x y j
    exact ⟨l ++ [x ⬝ (pc Z j ⬝ x) ⬝ y], fun r =>
      ((pass (pc Z j) x y r).trans (by simpa [on, List.foldl_append] using h (x ⬝ (pc Z j ⬝ x) ⬝ y :: r))).cast (by omega)⟩

/-- **The rule of a growing round**, for ALL terms `Z`, `C`, `y`, unconditional: `un (un C)`, fired by the returner `pc Z j` with any second argument `y`, comes in `4 + 3 j` steps to `Z` on `S (un C) (pc Z j)` and `y`.  With `y = pc Z (j + 1)` the same pattern would go on with one count more.  This is a rule; that its left side is ever reached is not said. -/
theorem would_grow (Z C y : Term) (j : Nat) : ∃ l, ∀ r,
    Hd (4 + 3 * j) (on (un (un C) ⬝ pc Z j ⬝ y) r) (on (Z ⬝ (S ⬝ un C ⬝ pc Z j) ⬝ y) (l ++ r)) := by
  obtain ⟨l, h⟩ := pc_pass Z (S ⬝ un C ⬝ pc Z j) y j
  have hf := fire (un C) (pc Z j) y
  refine ⟨l ++ [S ⬝ un C ⬝ pc Z j ⬝ (pc Z j ⬝ (S ⬝ un C ⬝ pc Z j)) ⬝ y], fun r => ?_⟩
  have h2 := h (S ⬝ un C ⬝ pc Z j ⬝ (pc Z j ⬝ (S ⬝ un C ⬝ pc Z j)) ⬝ y :: r)
  exact ((hf r).trans (by simpa [on, List.foldl_append] using h2)).cast (by omega)

/-- The new state of `would_grow`: if `C` is a counter of count `n`, then `S (un C) a` is a counter of count `n + 1` under ONE handle, whose data is `a` (in `would_grow` the returner). -/
theorem would_grow_num {Z' C : Term} {n h : Nat} (hC : Num Z' n h C) (a : Term) : Num Z' (n + 1) 1 (S ⬝ un C ⬝ a) :=
  .hand a (.unit hC)

end MonoRank
