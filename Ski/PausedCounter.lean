import Ski.TakeUnits
open Term HnfS

/-!
# The paused counter: a unit that hands its rest to the visitor (UNIV-P4-FEEDBACK §179, §180)

Notes: `notes/UNIV-P4-FEEDBACK.md` §179, §180; `notes/checks/univ/fb232_unbaked.py` (own check, `b`, `m ≤ 6`).

The unit is `un P = T3 (S P)`, 5 leaves on any `P`; `tw e b` is `b` units on `e`.  Everything below holds for ALL terms in the places of the letters, with the exact number of head steps, and under any further arguments, which stay at the end of the stack.

* **Fire** (`fire`): `un P a z` comes in 4 steps to `a (S P a) z J`: the visitor `a` is called on the handle `S P a`, the paused rest.
* **Resume** (`resume`): `S P a x` is `P x (a x)` in 1 step: the handle takes ANY new visitor `x`; the old one stays as the entry `a x`.
* **TOWERS CANCEL** (`cancel`): `tw e b (tw k m) z`.  If `1 ≤ b ≤ m`, then after exactly `10 b - 1` steps the term is `e` on `S (tw k (m - b)) h` and further arguments.  If `m < b`, then after exactly `4 + 10 m` steps it is `k` on `S (tw e (b - m - 1)) v` and further arguments.  (For `b = 0` the term is `e (tw k m) z` itself.)
  With the marks `K`, `I` in the places of `e`, `k` no mark is at the head before (`cancel_first`), and the run for any `e`, `k` is that marked run with `e`, `k` put for the marks, step for step (`cancel_image`).
* **THE WALK** (`walk`): `st σ M m` is `m` layers `S σ (S ·)` on `M`.  With the mark `K` in the place of `σ` and `sg = S S S` as its text: in the run of `tw e b (st K M m) z` the text is called exactly `b` times and then `e` is at the head, after `9 b - 1` steps, if `1 ≤ b ≤ m`; it is called `m` times and then `M` is at the head, after `9 m + 4` steps, if `m < b`.
  (For `b = 0` the term is `e (st K M m) z` itself.)  With the exit `I` and `1 ≤ b ≤ m` no marked run from the start has more calls or more steps (`walk_all`).  The same number of steps with `sg` itself in the place of `σ` (`walk_pure`).
* **At every call** (`at_call`): call `k` of the text, `1 ≤ k ≤ b, m`, is after `5 + 9 (k - 1)` steps, on `c = S (tw e (b - k)) v`, the paused rest, as first argument and on `S (st K M (m - k)) c`, the next visitor, as second.  The unmarked run is there at the same step (`at_call_pure`).
* **Closed** (`closed`, `sizes`): over `S` if the parameters are; `un` adds 5 leaves, a layer of `st` adds 2 leaves and the text (the two `S` of `S σ (S ·)`), 5 leaves with the text `sg`.

**What this is not.**
* The program `st σ M m` has one copy of the text per unit, and it is used up, like `tps` in `TakeUnits`.  No fixed program that reproduces itself along the walk is built.
* Nothing is said about writing units on a handle, about a zero test, a loop, a machine or universality.
* The exit `e` and the bottom `M` (and `k` in `cancel`) are arbitrary terms.  Nothing is said about what they do, and the counts are up to their first arrival at the head.  If `e` or `k` is itself a term with head `S`, "at the head" says only that the term has this form after that many steps.
* What stands behind the first argument of the head (in `at_call`: behind the second) is not described; it is the list `l`, which grows with the run.  `v` and `h` are not described either.
* The text `sg` is the one text for which the walk is proved.  For any other term in the place of `σ` only the first arrival is given (`walk_first`, `walk_next`).
* `K` and `I` are marks: `step?` has rules for them, and runs in the sense of `Hd` stop there.
-/

namespace PausedCounter
open ParityReader (hdS hdK)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open SelfStop (Run unl unl_on er er_hd hd_le)
open Launch (T3)
open TransferLoop (sz)

/-! ## The terms -/

/-- **The unit** on `P`: 5 leaves.  It is `TakeUnits.kc` without the front `S S S`. -/
def un (P : Term) : Term := T3 ⬝ (S ⬝ P)
/-- `b` units on `e`. -/
def tw (e : Term) : Nat → Term
  | 0 => e
  | b + 1 => un (tw e b)
/-- The program of `n` layers on `M`, with `σ` in the place of the text. -/
def st (σ M : Term) : Nat → Term
  | 0 => M
  | n + 1 => S ⬝ σ ⬝ (S ⬝ st σ M n)
/-- The text. -/
def sg : Term := S ⬝ S ⬝ S

/-! ## The rules -/

/-- **Fire**: the visitor `a` is called on the handle `S P a`. -/
theorem fire (P a z : Term) (r : List Term) : Hd 4 (on (un P ⬝ a ⬝ z) r) (on (a ⬝ (S ⬝ P ⬝ a) ⬝ z ⬝ (S ⬝ P ⬝ a ⬝ (a ⬝ (S ⬝ P ⬝ a)) ⬝ z)) r) :=
  (Hd.of_runH rfl : Hd 4 (un P ⬝ a ⬝ z) _).apps r
/-- **Resume**: the handle takes any new visitor `x`. -/
theorem resume (P a x : Term) (r : List Term) : Hd 1 (on (S ⬝ P ⬝ a ⬝ x) r) (on (P ⬝ x ⬝ (a ⬝ x)) r) :=
  (Hd.of_runH rfl : Hd 1 (S ⬝ P ⬝ a ⬝ x) _).apps r
/-- Two units meet: one is taken off each. -/
theorem cancel_in (P Q z : Term) : ∃ z' l, Hd 9 (un P ⬝ un Q ⬝ z) (on (P ⬝ (S ⬝ Q ⬝ (S ⬝ P ⬝ un Q)) ⬝ z') l) := ⟨_, [_, _, _], .of_runH rfl⟩
/-- The same when the visitor is a handle. -/
theorem cancel_step (P Q h z : Term) : ∃ z' l, Hd 10 (un P ⬝ (S ⬝ un Q ⬝ h) ⬝ z) (on (P ⬝ (S ⬝ Q ⬝ (S ⬝ P ⬝ (S ⬝ un Q ⬝ h))) ⬝ z') l) := ⟨_, [_, _, _, _], .of_runH rfl⟩
/-- A unit and a handle on `k`: `k` is called on the paused rest. -/
theorem cancel_out (P k h z : Term) : ∃ l, Hd 5 (un P ⬝ (S ⬝ k ⬝ h) ⬝ z) (on (k ⬝ (S ⬝ P ⬝ (S ⬝ k ⬝ h))) l) := ⟨[_, _, _], .of_runH rfl⟩
/-- A unit and a first layer: `σ` is called on the paused rest and on the next visitor. -/
theorem walk_first (σ P N z : Term) : ∃ l, Hd 5 (un P ⬝ (S ⬝ σ ⬝ (S ⬝ N)) ⬝ z) (on σ ((S ⬝ P ⬝ (S ⬝ σ ⬝ (S ⬝ N))) :: (S ⬝ N ⬝ (S ⬝ P ⬝ (S ⬝ σ ⬝ (S ⬝ N)))) :: l)) := ⟨[_, _], .of_runH rfl⟩
/-- The same when the visitor is a handle. -/
theorem walk_next (σ P N h z : Term) : ∃ l, Hd 6 (un P ⬝ (S ⬝ (S ⬝ σ ⬝ (S ⬝ N)) ⬝ h) ⬝ z)
    (on σ ((S ⬝ P ⬝ (S ⬝ (S ⬝ σ ⬝ (S ⬝ N)) ⬝ h)) :: (S ⬝ N ⬝ (S ⬝ P ⬝ (S ⬝ (S ⬝ σ ⬝ (S ⬝ N)) ⬝ h))) :: l)) := ⟨[_, _, _], .of_runH rfl⟩
/-- The text resumes its first argument, a handle, with its second. -/
theorem sg_rule (P a y : Term) : Hd 3 (sg ⬝ (S ⬝ P ⬝ a) ⬝ y) (on (P ⬝ y ⬝ (a ⬝ y)) [S ⬝ (S ⬝ P ⬝ a) ⬝ y]) := .of_runH rfl

/-! ## Towers cancel -/

theorem cancel_run (e k : Term) : ∀ (j b m : Nat) (h z : Term), ∃ h' z' l,
    Hd (10 * j) (tw e (b + j) ⬝ (S ⬝ tw k (m + j) ⬝ h) ⬝ z) (on (tw e b ⬝ (S ⬝ tw k m ⬝ h') ⬝ z') l) := by
  intro j
  induction j with
  | zero => exact fun b m h z => ⟨h, z, [], .refl _⟩
  | succ j ih =>
    intro b m h z
    obtain ⟨z₁, l₁, h1⟩ := cancel_step (tw e (b + j)) (tw k (m + j)) h z
    obtain ⟨h', z', l₂, h2⟩ := ih b m (S ⬝ tw e (b + j) ⬝ (S ⬝ un (tw k (m + j)) ⬝ h)) z₁
    exact ⟨h', z', l₂ ++ l₁, (h1.trans (over h2 l₁)).cast (by omega)⟩
/-- **TOWERS CANCEL.**  The shorter tower is used up, one unit of each in 10 steps; the head is then the exit of the shorter one, called on a handle on what is left of the other.  Further arguments `r` stay at the end. -/
theorem cancel (e k z : Term) {b m : Nat} :
    (1 ≤ b → b ≤ m → ∃ h l, ∀ r, Hd (10 * b - 1) (on (tw e b ⬝ tw k m ⬝ z) r) (on (e ⬝ (S ⬝ tw k (m - b) ⬝ h)) (l ++ r))) ∧
    (m < b → ∃ v l, ∀ r, Hd (4 + 10 * m) (on (tw e b ⬝ tw k m ⬝ z) r) (on (k ⬝ (S ⬝ tw e (b - m - 1) ⬝ v)) (l ++ r))) := by
  constructor
  · intro hb hm
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, m = d + j + 1 := ⟨m - (j + 1), by omega⟩
    obtain ⟨z₁, l₁, h1⟩ := cancel_in (tw e j) (tw k (d + j)) z
    have h2 := cancel_run e k j 0 d (S ⬝ tw e j ⬝ un (tw k (d + j))) z₁
    rw [Nat.zero_add] at h2
    obtain ⟨h', z', l₂, h2⟩ := h2
    have h3 : Hd (10 * (j + 1) - 1) (tw e (j + 1) ⬝ tw k (d + j + 1) ⬝ z) (on (e ⬝ (S ⬝ tw k d ⬝ h')) (z' :: (l₂ ++ l₁))) :=
      (h1.trans (over h2 l₁)).cast (by omega)
    rw [show d + j + 1 - (j + 1) = d by omega]
    exact ⟨h', _, fun r => over h3 r⟩
  · intro hm
    cases m with
    | zero =>
      obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
      rw [show j + 1 - 0 - 1 = j by omega]
      have h3 : Hd (4 + 10 * 0) (tw e (j + 1) ⬝ tw k 0 ⬝ z) (on (k ⬝ (S ⬝ tw e j ⬝ k)) [z, S ⬝ tw e j ⬝ k ⬝ (k ⬝ (S ⬝ tw e j ⬝ k)) ⬝ z]) := fire (tw e j) k z []
      exact ⟨k, _, fun r => over h3 r⟩
    | succ i =>
      obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 + i + 1 := ⟨b - (i + 2), by omega⟩
      obtain ⟨z₁, l₁, h1⟩ := cancel_in (tw e (d + 1 + i)) (tw k i) z
      have h2 := cancel_run e k i (d + 1) 0 (S ⬝ tw e (d + 1 + i) ⬝ un (tw k i)) z₁
      rw [Nat.zero_add] at h2
      obtain ⟨h', z', l₂, h2⟩ := h2
      obtain ⟨l₃, h4⟩ := cancel_out (tw e d) k h' z'
      have h3 : Hd (4 + 10 * (i + 1)) (tw e (d + 1 + i + 1) ⬝ tw k (i + 1) ⬝ z) (on (k ⬝ (S ⬝ tw e d ⬝ (S ⬝ k ⬝ h'))) (l₃ ++ (l₂ ++ l₁))) :=
        ((h1.trans (over h2 l₁)).trans (over h4 (l₂ ++ l₁))).cast (by omega)
      rw [show d + 1 + i + 1 - (i + 1) - 1 = d by omega]
      exact ⟨_, _, fun r => over h3 r⟩

/-- A run that ends where the head is not `S` is the longest, and before its end every head is `S`. -/
theorem first_at {n : Nat} {t w : Term} (h : Hd n t w) (hs : hdS w = false) {n' : Nat} {v : Term} (h' : Hd n' t v) : n' ≤ n ∧ (n' < n → hdS v = true) := by
  refine ⟨hd_le h' h hs, fun hlt => ?_⟩
  cases hv : hdS v with
  | true => rfl
  | false => exact absurd (hd_le h h' hv) (Nat.not_le.mpr hlt)
/-- **Not before.**  With the marks `K`, `I` in the places of the two exits: every run from the start has at most the number of steps of `cancel`, and before that number the head is `S`: no mark is at the head earlier. -/
theorem cancel_first (z : Term) {b m n : Nat} {v : Term} (h : Hd n (tw K b ⬝ tw I m ⬝ z) v) :
    (1 ≤ b → b ≤ m → n ≤ 10 * b - 1 ∧ (n < 10 * b - 1 → hdS v = true)) ∧
    (m < b → n ≤ 4 + 10 * m ∧ (n < 4 + 10 * m → hdS v = true)) := by
  constructor
  · intro hb hm
    obtain ⟨x, l, h1⟩ := (cancel K I z).1 hb hm
    exact first_at (h1 []) ((ReturnBase.hdS_eq _ _).trans rfl) h
  · intro hm
    obtain ⟨x, l, h1⟩ := (cancel K I z).2 hm
    exact first_at (h1 []) ((ReturnBase.hdS_eq _ _).trans rfl) h
theorem er_tw (e k x : Term) : ∀ b, er e k (tw x b) = tw (er e k x) b
  | 0 => rfl
  | b + 1 => by show T3 ⬝ (S ⬝ er e k (tw x b)) = _; rw [er_tw e k x b]; rfl
/-- **The marked run is the run for any exits**: put `e` for `K` and `k` for `I` everywhere; the same steps. -/
theorem cancel_image (e k z : Term) {b m n : Nat} {v : Term} (h : Hd n (tw K b ⬝ tw I m ⬝ z) v) : Hd n (tw e b ⬝ tw k m ⬝ er e k z) (er e k v) := by
  have h1 := er_hd (C := e) k h
  have e1 : er e k (tw K b ⬝ tw I m ⬝ z) = er e k (tw K b) ⬝ er e k (tw I m) ⬝ er e k z := rfl
  rw [e1, er_tw, er_tw] at h1
  exact h1

/-! ## The walk.  One induction for the marked run and for the run with the text itself. -/

theorem run_apps {C : Term} {q n : Nat} {t v : Term} (h : Run C q n t v) (r : List Term) : Run C q n (on t r) (on v r) := by
  induction h with
  | hd h => exact .hd (h.apps r)
  | call h hk _ ih => exact .call (h.apps r) ((ReturnBase.hdK_eq r _).trans hk) (by rw [unl_on]; exact ih)
/-- What the induction needs of a notion of run with a count of calls; `σ` stands for the text `sg`. -/
structure Sy (σ : Term) (R : Nat → Nat → Term → Term → Prop) : Prop where
  hd : ∀ {n t v}, Hd n t v → R 0 n t v
  tr : ∀ {q q' n m t v w}, R q n t v → R q' m v w → R (q + q') (n + m) t w
  ap : ∀ {q n t v}, R q n t v → ∀ r, R q n (on t r) (on v r)
  call : ∀ r, R 1 0 (on σ r) (on sg r)
section
variable {σ : Term} {R : Nat → Nat → Term → Term → Prop}
theorem Sy.to (_ : Sy σ R) {q q' n m t v} (h : R q n t v) (e : q = q') (e' : n = m) : R q' m t v := e ▸ e' ▸ h
theorem Sy.over (s : Sy σ R) {q n t v} {l : List Term} (h : R q n t (on v l)) (r : List Term) : R q n (on t r) (on v (l ++ r)) := by
  have h1 := s.ap h r
  rwa [show on (on v l) r = on v (l ++ r) from List.foldl_append.symm] at h1
/-- The first unit and the first layer: one call, and the rest is resumed with the next visitor, a handle. -/
theorem Sy.start (s : Sy σ R) (P N z : Term) : ∃ z' l, R 1 8 (un P ⬝ (S ⬝ σ ⬝ (S ⬝ N)) ⬝ z) (on (P ⬝ (S ⬝ N ⬝ (S ⬝ P ⬝ (S ⬝ σ ⬝ (S ⬝ N)))) ⬝ z') l) := by
  obtain ⟨l, h1⟩ := walk_first σ P N z
  have h3 := SameCopy.over (sg_rule P (S ⬝ σ ⬝ (S ⬝ N)) (S ⬝ N ⬝ (S ⬝ P ⬝ (S ⬝ σ ⬝ (S ⬝ N))))) l
  exact ⟨_, _, s.to (s.tr (s.hd h1) (s.tr (s.call _) (s.hd h3))) rfl rfl⟩
/-- **One unit, one layer, one call**, 9 steps. -/
theorem Sy.step (s : Sy σ R) (P N h z : Term) : ∃ z' l, R 1 9 (un P ⬝ (S ⬝ (S ⬝ σ ⬝ (S ⬝ N)) ⬝ h) ⬝ z) (on (P ⬝ (S ⬝ N ⬝ (S ⬝ P ⬝ (S ⬝ (S ⬝ σ ⬝ (S ⬝ N)) ⬝ h))) ⬝ z') l) := by
  obtain ⟨l, h1⟩ := walk_next σ P N h z
  have h3 := SameCopy.over (sg_rule P (S ⬝ (S ⬝ σ ⬝ (S ⬝ N)) ⬝ h) (S ⬝ N ⬝ (S ⬝ P ⬝ (S ⬝ (S ⬝ σ ⬝ (S ⬝ N)) ⬝ h)))) l
  exact ⟨_, _, s.to (s.tr (s.hd h1) (s.tr (s.call _) (s.hd h3))) rfl rfl⟩
theorem Sy.run (s : Sy σ R) (e M : Term) : ∀ (j b m : Nat) (h z : Term), ∃ h' z' l,
    R j (9 * j) (tw e (b + j) ⬝ (S ⬝ st σ M (m + j) ⬝ h) ⬝ z) (on (tw e b ⬝ (S ⬝ st σ M m ⬝ h') ⬝ z') l) := by
  intro j
  induction j with
  | zero => exact fun b m h z => ⟨h, z, [], s.hd (.refl _)⟩
  | succ j ih =>
    intro b m h z
    obtain ⟨z₁, l₁, h1⟩ := s.step (tw e (b + j)) (st σ M (m + j)) h z
    obtain ⟨h', z', l₂, h2⟩ := ih b m (S ⬝ tw e (b + j) ⬝ (S ⬝ (S ⬝ σ ⬝ (S ⬝ st σ M (m + j))) ⬝ h)) z₁
    exact ⟨h', z', l₂ ++ l₁, s.to (s.tr h1 (s.over h2 l₁)) (by omega) (by omega)⟩
/-- The walk, for both notions of run. -/
theorem Sy.walk (s : Sy σ R) (e M z : Term) {b m : Nat} :
    (1 ≤ b → b ≤ m → ∃ h l, ∀ r, R b (9 * b - 1) (on (tw e b ⬝ st σ M m ⬝ z) r) (on (e ⬝ (S ⬝ st σ M (m - b) ⬝ h)) (l ++ r))) ∧
    (m < b → ∃ v l, ∀ r, R m (9 * m + 4) (on (tw e b ⬝ st σ M m ⬝ z) r) (on (M ⬝ (S ⬝ tw e (b - m - 1) ⬝ v)) (l ++ r))) := by
  constructor
  · intro hb hm
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, m = d + j + 1 := ⟨m - (j + 1), by omega⟩
    obtain ⟨z₁, l₁, h1⟩ := s.start (tw e j) (st σ M (d + j)) z
    have h2 := s.run e M j 0 d (S ⬝ tw e j ⬝ (S ⬝ σ ⬝ (S ⬝ st σ M (d + j)))) z₁
    rw [Nat.zero_add] at h2
    obtain ⟨h', z', l₂, h2⟩ := h2
    have h3 : R (j + 1) (9 * (j + 1) - 1) (tw e (j + 1) ⬝ st σ M (d + j + 1) ⬝ z) (on (e ⬝ (S ⬝ st σ M d ⬝ h')) (z' :: (l₂ ++ l₁))) :=
      s.to (s.tr h1 (s.over h2 l₁)) (by omega) (by omega)
    rw [show d + j + 1 - (j + 1) = d by omega]
    exact ⟨h', _, fun r => s.over h3 r⟩
  · intro hm
    cases m with
    | zero =>
      obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
      rw [show j + 1 - 0 - 1 = j by omega]
      have h3 : R 0 (9 * 0 + 4) (tw e (j + 1) ⬝ st σ M 0 ⬝ z) (on (M ⬝ (S ⬝ tw e j ⬝ M)) [z, S ⬝ tw e j ⬝ M ⬝ (M ⬝ (S ⬝ tw e j ⬝ M)) ⬝ z]) := s.hd (fire (tw e j) M z [])
      exact ⟨M, _, fun r => s.over h3 r⟩
    | succ i =>
      obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 + i + 1 := ⟨b - (i + 2), by omega⟩
      obtain ⟨z₁, l₁, h1⟩ := s.start (tw e (d + 1 + i)) (st σ M i) z
      have h2 := s.run e M i (d + 1) 0 (S ⬝ tw e (d + 1 + i) ⬝ (S ⬝ σ ⬝ (S ⬝ st σ M i))) z₁
      rw [Nat.zero_add] at h2
      obtain ⟨h', z', l₂, h2⟩ := h2
      obtain ⟨l₃, h4⟩ := cancel_out (tw e d) M h' z'
      have h3 : R (i + 1) (9 * (i + 1) + 4) (tw e (d + 1 + i + 1) ⬝ st σ M (i + 1) ⬝ z) (on (M ⬝ (S ⬝ tw e d ⬝ (S ⬝ M ⬝ h'))) (l₃ ++ (l₂ ++ l₁))) :=
        s.to (s.tr (s.tr h1 (s.over h2 l₁)) (s.hd (SameCopy.over h4 (l₂ ++ l₁)))) (by omega) (by omega)
      rw [show d + 1 + i + 1 - (i + 1) - 1 = d by omega]
      exact ⟨_, _, fun r => s.over h3 r⟩
/-- Call `j + 1`: after `j` calls and `5 + 9 j` steps `σ` is at the head, on the paused rest and on the next visitor. -/
theorem Sy.at_call (s : Sy σ R) (e M z : Term) (j b m : Nat) : ∃ v l, ∀ r, R j (5 + 9 * j) (on (tw e (b + 1 + j) ⬝ st σ M (m + 1 + j) ⬝ z) r)
    (on σ ((S ⬝ tw e b ⬝ v) :: (S ⬝ st σ M m ⬝ (S ⬝ tw e b ⬝ v)) :: (l ++ r))) := by
  cases j with
  | zero =>
    obtain ⟨l, h1⟩ := walk_first σ (tw e b) (st σ M m) z
    exact ⟨_, l, fun r => s.hd (SameCopy.over h1 r)⟩
  | succ i =>
    obtain ⟨z₁, l₁, h1⟩ := s.start (tw e (b + 1 + i)) (st σ M (m + 1 + i)) z
    obtain ⟨h', z', l₂, h2⟩ := s.run e M i (b + 1) (m + 1) (S ⬝ tw e (b + 1 + i) ⬝ (S ⬝ σ ⬝ (S ⬝ st σ M (m + 1 + i)))) z₁
    obtain ⟨l₃, h4⟩ := walk_next σ (tw e b) (st σ M m) h' z'
    have h3 : R (i + 1) (5 + 9 * (i + 1)) (tw e (b + 1 + (i + 1)) ⬝ st σ M (m + 1 + (i + 1)) ⬝ z)
        (on σ ((S ⬝ tw e b ⬝ (S ⬝ st σ M (m + 1) ⬝ h')) :: (S ⬝ st σ M m ⬝ (S ⬝ tw e b ⬝ (S ⬝ st σ M (m + 1) ⬝ h'))) :: (l₃ ++ (l₂ ++ l₁)))) :=
      s.to (s.tr (s.tr h1 (s.over h2 l₁)) (s.hd (SameCopy.over h4 (l₂ ++ l₁)))) (by omega) (by omega)
    exact ⟨_, _, fun r => s.over h3 r⟩
end
/-- Runs with the mark `K` in the place of the text. -/
theorem sy_marks : Sy K (Run sg) := ⟨.hd, fun h h' => CounterTransfer.Run.then h h', run_apps, CounterTransfer.one⟩
/-- Runs with the text itself; the calls are not counted. -/
theorem sy_pure : Sy sg (fun _ n t v => Hd n t v) := ⟨fun h => h, Hd.trans, Hd.apps, fun _ => .refl _⟩

/-- **THE WALK**, with the mark `K` in the place of the text of every layer.  `1 ≤ b ≤ m`: the text is called exactly `b` times, then the exit `e` is at the head, called on a handle on the `m - b` layers that are left.  `m < b`: `m` calls, then the bottom `M` is at the head, called on the paused rest, which has `b - m - 1` units. -/
theorem walk (e M z : Term) {b m : Nat} :
    (1 ≤ b → b ≤ m → ∃ h l, ∀ r, Run sg b (9 * b - 1) (on (tw e b ⬝ st K M m ⬝ z) r) (on (e ⬝ (S ⬝ st K M (m - b) ⬝ h)) (l ++ r))) ∧
    (m < b → ∃ v l, ∀ r, Run sg m (9 * m + 4) (on (tw e b ⬝ st K M m ⬝ z) r) (on (M ⬝ (S ⬝ tw e (b - m - 1) ⬝ v)) (l ++ r))) := sy_marks.walk e M z
/-- The same run with the text `sg` in every layer: the same numbers of steps. -/
theorem walk_pure (e M z : Term) {b m : Nat} :
    (1 ≤ b → b ≤ m → ∃ h l, ∀ r, Hd (9 * b - 1) (on (tw e b ⬝ st sg M m ⬝ z) r) (on (e ⬝ (S ⬝ st sg M (m - b) ⬝ h)) (l ++ r))) ∧
    (m < b → ∃ v l, ∀ r, Hd (9 * m + 4) (on (tw e b ⬝ st sg M m ⬝ z) r) (on (M ⬝ (S ⬝ tw e (b - m - 1) ⬝ v)) (l ++ r))) := sy_pure.walk e M z
/-- With the inert exit `I` these are all the calls and all the steps: no marked run from the start has more. -/
theorem walk_all (M z : Term) {b m : Nat} (hb : 1 ≤ b) (hm : b ≤ m) {q n : Nat} {v : Term} (h : Run sg q n (tw I b ⬝ st K M m ⬝ z) v) : q ≤ b ∧ n ≤ 9 * b - 1 := by
  obtain ⟨x, l, h1⟩ := (walk I M z).1 hb hm
  exact (h1 []).stuck ((ReturnBase.hdS_eq _ _).trans rfl) ((ReturnBase.hdK_eq _ _).trans rfl) h
/-- **AT EVERY CALL.**  Call `k` of the text comes after `k - 1` calls and `5 + 9 (k - 1)` steps: the mark is at the head, its first argument is `S (tw e (b - k)) v`, the paused rest, and its second is `S (st K M (m - k))` on that first argument, the next visitor. -/
theorem at_call (e M z : Term) {k b m : Nat} (hk : 1 ≤ k) (hb : k ≤ b) (hm : k ≤ m) : ∃ v l, ∀ r, Run sg (k - 1) (5 + 9 * (k - 1)) (on (tw e b ⬝ st K M m ⬝ z) r)
    (on K ((S ⬝ tw e (b - k) ⬝ v) :: (S ⬝ st K M (m - k) ⬝ (S ⬝ tw e (b - k) ⬝ v)) :: (l ++ r))) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 + j := ⟨b - (j + 1), by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 + j := ⟨m - (j + 1), by omega⟩
  rw [show j + 1 - 1 = j by omega, show b' + 1 + j - (j + 1) = b' by omega, show m' + 1 + j - (j + 1) = m' by omega]
  exact sy_marks.at_call e M z j b' m'
/-- The run with the text itself is at the same place after the same number of steps. -/
theorem at_call_pure (e M z : Term) {k b m : Nat} (hk : 1 ≤ k) (hb : k ≤ b) (hm : k ≤ m) : ∃ v l, ∀ r, Hd (5 + 9 * (k - 1)) (on (tw e b ⬝ st sg M m ⬝ z) r)
    (on sg ((S ⬝ tw e (b - k) ⬝ v) :: (S ⬝ st sg M (m - k) ⬝ (S ⬝ tw e (b - k) ⬝ v)) :: (l ++ r))) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 + j := ⟨b - (j + 1), by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 + j := ⟨m - (j + 1), by omega⟩
  rw [show j + 1 - 1 = j by omega, show b' + 1 + j - (j + 1) = b' by omega, show m' + 1 + j - (j + 1) = m' by omega]
  exact sy_pure.at_call e M z j b' m'

/-! ## Closed terms and sizes -/

/-- The terms are over `S` if their parameters are. -/
theorem closed {P e σ M : Term} : PureS sg ∧ (PureS P → PureS (un P)) ∧ (PureS e → ∀ b, PureS (tw e b)) ∧ (PureS σ → PureS M → ∀ n, PureS (st σ M n)) := by
  have hu : ∀ {Q : Term}, PureS Q → PureS (un Q) := fun h => .app (.app .S (.app .S (.app .S .S))) (.app .S h)
  refine ⟨.app (.app .S .S) .S, hu, fun he b => ?_, fun hσ hM n => ?_⟩
  · induction b with
    | zero => exact he
    | succ b ih => exact hu ih
  · induction n with
    | zero => exact hM
    | succ n ih => exact .app (.app .S hσ) (.app .S ih)
/-- A unit adds 5 leaves; a layer adds 2 leaves and the text (5 leaves with the text `sg`). -/
theorem sizes (P e σ M : Term) : sz sg = 3 ∧ sz (un P) = 5 + sz P ∧ (∀ b, sz (tw e b) = 5 * b + sz e) ∧
    (∀ n, sz (st σ M (n + 1)) = 2 + sz σ + sz (st σ M n)) ∧ ∀ n, sz (st sg M n) = 5 * n + sz M := by
  have hu : ∀ Q : Term, sz (un Q) = 5 + sz Q := fun Q => by simp only [un, T3, sz]; omega
  have hs : ∀ (τ : Term) (n : Nat), sz (st τ M (n + 1)) = 2 + sz τ + sz (st τ M n) := fun τ n => by show 1 + sz τ + (1 + sz (st τ M n)) = _; omega
  refine ⟨rfl, hu P, fun b => ?_, hs σ, fun n => ?_⟩
  · induction b with
    | zero => simp only [tw]; omega
    | succ b ih => show sz (un (tw e b)) = _; rw [hu, ih]; omega
  · induction n with
    | zero => simp only [st]; omega
    | succ n ih => rw [hs, ih]; show 2 + 3 + _ = _; omega
end PausedCounter
