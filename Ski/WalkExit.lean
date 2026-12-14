import Ski.UpDown
open Term HnfS

/-!
# Walk-down of a tower of walk layers over an exit (partial result for the exit task, §227)

`we σ E c`: `c + 1` walk layers `S (gw σ) (S S ·)` over an arbitrary bottom `E`.
`walkdown`: in the marked run of `K (we K E c) d` the mark is called exactly `c + 2` times and then
`E` is at the head after exactly `15 (c + 1) + 4` steps, with first argument `S S (we K E c)` (the
round's visitor, which holds the whole tower) and second argument the way back
`S K (S S E (S S (we K E c)))`.

AFTER REVIEW.
* `walkdown`, `walkdown_at`, `walkdown_pure`, `walkdown_all` hold as stated.  They depend on `propext` and `Quot.sound` only.
* "The mark is called exactly `c + 2` times and then `E` is at the head": `walkdown` gives a marked run with `c + 2` calls
  and `15 (c + 1) + 4` steps that ends with `E` at the head.  The step count at a given number of calls is unique, so
  "exactly" is warranted for the counts.  The theorem does not say that this is the FIRST time `E` is at the head (which
  matters only if `E` can itself appear at the head), and it does not say what follows.  That the run then stops is proved
  only for `E = I` (`walkdown_all`).
* Not said above: the tower is marked code, not a mark-free input.  `gw K` holds the mark once, so `we K E c` holds it
  `c + 1` times, and for `E`, `d` mark-free the start `K (we K E c) d` holds it `c + 2` times.  This was checked during
  review and is not stated as a theorem in this module.  Which copy of the mark each call uses is not stated.
* The tower is in the start: nothing here makes, moves or decrements it.  "The round's visitor" and "the way back" are names
  for the first and second arguments, not properties proved of them.  The list behind the second argument is not described.
  Nothing about machines or universality.
-/

namespace WalkExit
open PausedCounter
open UnitMaker (gw)
open UpDown (top_run down_run)
open ParityReader (hdS hdK)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open SelfStop (Run)

def we (σ E : Term) : Nat → Term
  | 0 => S ⬝ gw σ ⬝ (S ⬝ S ⬝ E)
  | j + 1 => S ⬝ gw σ ⬝ (S ⬝ S ⬝ we σ E j)
def le (σ E : Term) : Nat → Term
  | 0 => E
  | j + 1 => we σ E j
def dw (σ E x : Term) (c : Nat) : Term := x ⬝ (S ⬝ S ⬝ we σ E c) ⬝ (S ⬝ σ ⬝ (S ⬝ S ⬝ x ⬝ (S ⬝ S ⬝ we σ E c)))
theorem we_eq (σ E : Term) : ∀ j, we σ E j = S ⬝ gw σ ⬝ (S ⬝ S ⬝ le σ E j)
  | 0 => rfl
  | _ + 1 => rfl

section
variable {σ : Term} {R : Nat → Nat → Term → Term → Prop}
theorem wd_down (s : Sy σ zc R) (E : Term) {t : Term} {c q n : Nat} (hA : ∃ z l, R q n t (on (σ ⬝ we σ E c ⬝ z) l)) :
    ∀ m, m ≤ c → ∃ z l, R (q + (m + 1)) (n + 15 * (m + 1)) t (on (σ ⬝ dw σ E (le σ E (c - m)) c ⬝ z) l) := by
  intro m
  induction m with
  | zero =>
    intro _
    obtain ⟨z, l, h0⟩ := hA
    have e := we_eq σ E c
    obtain ⟨z', l', h1⟩ := top_run σ (le σ E c) z
    rw [← e] at h1
    exact ⟨z', l' ++ l, s.to (s.tr h0 (s.tr (s.call (we σ E c :: z :: l)) (s.hd (SameCopy.over h1 l)))) rfl rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨z, l, h0⟩ := ih (by omega)
    have e : c - m = c - (m + 1) + 1 := by omega
    rw [e] at h0
    obtain ⟨z', l', h1⟩ := down_run σ (le σ E (c - (m + 1))) (we σ E c) (S ⬝ σ ⬝ (S ⬝ S ⬝ le σ E (c - (m + 1) + 1) ⬝ (S ⬝ S ⬝ we σ E c))) z
    have h1' : Hd 15 (zc ⬝ dw σ E (le σ E (c - (m + 1) + 1)) c ⬝ z) (on (σ ⬝ dw σ E (le σ E (c - (m + 1))) c ⬝ z') l') := by
      have e2 : le σ E (c - (m + 1) + 1) = S ⬝ gw σ ⬝ (S ⬝ S ⬝ le σ E (c - (m + 1))) := we_eq σ E _
      show Hd 15 (zc ⬝ (le σ E (c - (m + 1) + 1) ⬝ (S ⬝ S ⬝ we σ E c) ⬝ (S ⬝ σ ⬝ (S ⬝ S ⬝ le σ E (c - (m + 1) + 1) ⬝ (S ⬝ S ⬝ we σ E c)))) ⬝ z) _
      rw [e2]; rw [e2] at h1; exact h1
    exact ⟨z', l' ++ l, s.to (s.tr h0 (s.tr (s.call (dw σ E (le σ E (c - (m + 1) + 1)) c :: z :: l)) (s.hd (SameCopy.over h1' l)))) (by omega) (by omega)⟩

/-- Every call of the walk: call `m + 2` is on the layer `le (c - m)` (or `E`), already applied to the visitor and a way back. -/
theorem wd_at (s : Sy σ zc R) (E d : Term) (c m : Nat) (hm : m ≤ c) :
    ∃ z l, R (m + 1) (15 * (m + 1)) (σ ⬝ we σ E c ⬝ d) (on (σ ⬝ dw σ E (le σ E (c - m)) c ⬝ z) l) := by
  have h := wd_down s E (t := σ ⬝ we σ E c ⬝ d) (q := 0) (n := 0) ⟨d, [], s.hd (.refl _)⟩ m hm
  simpa using h

theorem wd_exit (s : Sy σ zc R) (E d : Term) (c : Nat) :
    ∃ l, R (c + 2) (15 * (c + 1) + 4) (σ ⬝ we σ E c ⬝ d)
      (on E ((S ⬝ S ⬝ we σ E c) :: (S ⬝ σ ⬝ (S ⬝ S ⬝ E ⬝ (S ⬝ S ⬝ we σ E c))) :: l)) := by
  obtain ⟨z, l, h0⟩ := wd_at s E d c c (Nat.le_refl c)
  rw [Nat.sub_self] at h0
  have h1 : Hd 4 (zc ⬝ dw σ E (le σ E 0) c ⬝ z) (on E [S ⬝ S ⬝ we σ E c, S ⬝ σ ⬝ (S ⬝ S ⬝ E ⬝ (S ⬝ S ⬝ we σ E c)), S ⬝ S ⬝ dw σ E (le σ E 0) c, z, S ⬝ S ⬝ dw σ E (le σ E 0) c ⬝ (dw σ E (le σ E 0) c ⬝ (S ⬝ S ⬝ dw σ E (le σ E 0) c)) ⬝ z]) := .of_runH rfl
  have h2 := s.tr h0 (s.tr (s.call (dw σ E (le σ E 0) c :: z :: l)) (s.hd (SameCopy.over h1 l)))
  exact ⟨_, s.to h2 (by omega) (by omega)⟩
end

/-- **THE WALK DOWN TO THE EXIT.**  `K` marks the text `zc`.  For every bottom `E`, every height `c`, every `d` and all
further arguments: the run of `K (we K E c) d` makes exactly `c + 2` calls and then `E` is at the head after exactly
`15 (c + 1) + 4` steps, with first argument `S S (we K E c)` and second the way back `S K (S S E (S S (we K E c)))`. -/
theorem walkdown (E d : Term) (c : Nat) : ∃ l, ∀ r, Run zc (c + 2) (15 * (c + 1) + 4) (on (K ⬝ we K E c ⬝ d) r)
    (on E ((S ⬝ S ⬝ we K E c) :: (S ⬝ K ⬝ (S ⬝ S ⬝ E ⬝ (S ⬝ S ⬝ we K E c))) :: (l ++ r))) :=
  let ⟨l, h⟩ := wd_exit (sy_marks zc) E d c
  ⟨l, fun r => (sy_marks zc).over (l := (S ⬝ S ⬝ we K E c) :: (S ⬝ K ⬝ (S ⬝ S ⬝ E ⬝ (S ⬝ S ⬝ we K E c))) :: l) h r⟩

/-- Call `m + 2` (`m ≤ c`) of the walk, after `m + 1` calls and `15 (m + 1)` steps. -/
theorem walkdown_at (E d : Term) {c m : Nat} (hm : m ≤ c) : ∃ z l, ∀ r, Run zc (m + 1) (15 * (m + 1)) (on (K ⬝ we K E c ⬝ d) r)
    (on (K ⬝ dw K E (le K E (c - m)) c ⬝ z) (l ++ r)) :=
  let ⟨z, l, h⟩ := wd_at (sy_marks zc) E d c m hm
  ⟨z, l, fun r => (sy_marks zc).over h r⟩

/-- The same with `zc` itself for the mark. -/
theorem walkdown_pure (E d : Term) (c : Nat) : ∃ l, ∀ r, Hd (15 * (c + 1) + 4) (on (zc ⬝ we zc E c ⬝ d) r)
    (on E ((S ⬝ S ⬝ we zc E c) :: (S ⬝ zc ⬝ (S ⬝ S ⬝ E ⬝ (S ⬝ S ⬝ we zc E c))) :: (l ++ r))) :=
  let ⟨l, h⟩ := wd_exit (sy_pure zc) E d c
  ⟨l, fun r => over (l := (S ⬝ S ⬝ we zc E c) :: (S ⬝ zc ⬝ (S ⬝ S ⬝ E ⬝ (S ⬝ S ⬝ we zc E c))) :: l) h r⟩

/-- With the inert exit `I`: these are all the calls and all the steps. -/
theorem walkdown_all (d : Term) (c : Nat) {q n : Nat} {v : Term} (h : Run zc q n (K ⬝ we K I c ⬝ d) v) :
    q ≤ c + 2 ∧ n ≤ 15 * (c + 1) + 4 := by
  obtain ⟨l, h1⟩ := walkdown I d c
  exact (h1 []).stuck ((ReturnBase.hdS_eq _ _).trans rfl) ((ReturnBase.hdK_eq _ _).trans rfl) h

end WalkExit

