import Ski.Subtract
open Term HnfS

/-!
# S32 as a loop body: the wrapped store is transparent (Goal P, part 1a)

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal P, the Hobbit's kill test (4)).

The question: after one letter `nu` the program gets the wrapped store `S ⟨A_{a-1}⟩ X n` (or one of three
other orders, `Subtract.handed`), not the stack `A_{a-1}`.  Does a second letter run on it as on the bare stack?

**Proved here** (all from `Subtract.subs1`, `Subtract.subs0`, `FirstReader.pop_empty`; nothing new is run):
* `wrapped_pop`: on every store of the class with `d + 1` letters under ONE holder and ONE rest wrapper, `nu q`
  reaches `q` applied to a store with `d` letters (with the rest) at step `186 + 52 d`, again under one holder or packet and one rest (that no earlier term is `q`-headed is NOT proved for a wrapped store). The class is its own output, so any number of letters runs.
  So the wrapping does NOT accumulate: (one holder or packet, one rest) is a fixed point of a letter.
* `bare_pop`: on the bare stack `mus (ba e C) (d + 1)` the same letter takes `176 + 52 d` steps and hands over a
  store of the same wrapped kind.  The wrapper costs exactly 10 steps more, every round.
* `wrapped_empty` / `bare_empty`: on the empty store, wrapped or bare, the base program `C` is called (65 / 55 steps).
* `second`: from the literal stack, the first letter hands the second a wrapped store; the second letter calls its
  program (if `a ≥ 2`, on `a - 2` letters, one holder, one rest) or `C` (if `a = 1`); `second_1`, `second_2`,
  `second_3` are the instances `a = 1, 2, 3`.
* `holds_program`: the store handed to `q` is literally `S R (S q (S R))` with `R = hl y X`; a copy of `q` stands in
  the rest wrapper, and `rest_calls` (one step) calls it when that wrapper's argument is called.

**Verdict of the kill test: transparent.**  The store handed over is not `A_{a-1}`, but every letter sees only the
class (`FirstReader.Ms`), and the class is closed under a letter with fixed wrapper counts.

**Not proved here.**  No loop: `M` is not reused (each letter is written once and used up).  The step that a loop
needs, `M N' ↠ nu M ⬝ N''` with `N''` in the class (a program that writes the letter on ITSELF in front of the
store), is not built: the copies of `M` in `N'` stand only where they come to the head when reached (`S M (S R)`,
and `S M` inside the reader), and the writers `Subtract.put` leave their new arguments in front of the store.  No
endless run, no zero test inside one.  Nothing about universality.
-/

namespace LoopBody
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy PushPop
open Launch hiding push_rule read_top decides wd
open TruePop hiding rest_rule
open FirstReader (Ms ms_mus pop_empty v0)
open MuPair (mus)
open Subtract (nu nus rho subs1 subs0)

/-- **One letter on a wrapped store**: wrapper counts (1, 1) are kept, `186 + 52 d` steps. -/
theorem wrapped_pop (e C : Term) (d : Nat) {N : Term} (h : Ms (ba e C) (d + 1) (46 * (d + 1)) (6 * (d + 1)) 1 1 N)
    (q : Term) (r : List Term) : ∃ N' r', Ms (ba e C) d (46 * d) (6 * d) 1 1 N' ∧
      Hd (186 + 52 * d) (on (nu q ⬝ N) r) (on (q ⬝ N') r') := by
  obtain ⟨N', r', h1, h2⟩ := subs1 e C d q 1 h r
  exact ⟨N', r', h1, h2.cast (by omega)⟩

/-- **One letter on the bare stack**: the same kind of store, 10 steps fewer. -/
theorem bare_pop (e C : Term) (d : Nat) (q : Term) (r : List Term) : ∃ N' r', Ms (ba e C) d (46 * d) (6 * d) 1 1 N' ∧
    Hd (176 + 52 * d) (on (nu q ⬝ mus (ba e C) (d + 1)) r) (on (q ⬝ N') r') := by
  obtain ⟨w, f, j, o, N, r', _, i1, h1, h2⟩ := subs0 e C d q 1 r
  obtain ⟨rfl, rfl, rfl, rfl⟩ := i1 Nat.one_pos
  exact ⟨N, r', h1, h2.cast (by simp [Subtract.st]; omega)⟩

/-- **The empty wrapped store**: the base program is called, 65 steps. -/
theorem wrapped_empty {e C N : Term} (h : Ms (ba e C) 0 0 0 1 1 N) (q : Term) (r : List Term) : ∃ u r',
    Hd 65 (on (nu q ⬝ N) r) (on (C ⬝ nn u) ((v0 (rho q) N ⬝ nn u) :: r')) := pop_empty h (rho q) r

/-- **The empty bare stack**: the base program is called, 55 steps. -/
theorem bare_empty (e C q : Term) (r : List Term) : ∃ u r',
    Hd 55 (on (nu q ⬝ mus (ba e C) 0) r) (on (C ⬝ nn u) ((v0 (rho q) (mus (ba e C) 0) ⬝ nn u) :: r')) :=
  pop_empty (ms_mus (ba e C) 0) (rho q) r

/-- **The second letter**: from `a + 1` literal letters, the first letter hands `nu M'` a wrapped store `N`;
on it `M'` is called after `186 + 52 (a - 1)` more steps if `a ≥ 1`, and `C` after 65 more if `a = 0`. -/
theorem second (e C M' : Term) (a : Nat) (r : List Term) : ∃ N r₁, Ms (ba e C) a (46 * a) (6 * a) 1 1 N ∧
    Hd (176 + 52 * a) (on (nus M' 2 ⬝ mus (ba e C) (a + 1)) r) (on (nu M' ⬝ N) r₁) ∧
    (∀ d, a = d + 1 → ∃ N' r', Ms (ba e C) d (46 * d) (6 * d) 1 1 N' ∧ Hd (186 + 52 * d) (on (nu M' ⬝ N) r₁) (on (M' ⬝ N') r')) ∧
    (a = 0 → ∃ u r', Hd 65 (on (nu M' ⬝ N) r₁) (on (C ⬝ nn u) ((v0 (rho M') N ⬝ nn u) :: r'))) := by
  obtain ⟨N, r₁, h1, h2⟩ := bare_pop e C a (nu M') r
  refine ⟨N, r₁, h1, h2, fun d hd => ?_, fun ha => ?_⟩
  · subst hd; exact wrapped_pop e C d h1 M' r₁
  · subst ha; exact wrapped_empty h1 M' r₁

/-- **The handed store holds the program**: what `q` gets is `S R (S q (S R))` with `R = hl y X`, `y` a store of
the class with one letter less.  So a copy of `q` stands in the rest wrapper, and `S q (S R) V W` steps to
`q V (S R V) W`: a visitor that calls the rest's argument calls `q` again.  (The handle for reuse; no loop is
built here.) -/
theorem holds_program {e C b N : Term} {m w f j o wb fb : Nat} (hb : Nu (ba e C) wb fb b) (h : Ms b (m + 1) w f j o N)
    (q : Term) (r : List Term) : ∃ y X w' f' j' o' r', Ms b m w' f' j' o' y ∧
      Hd (124 + (w + f + (wb + fb)) + 9 * j + o) (on (nu q ⬝ N) r)
        (on (q ⬝ (S ⬝ FirstReader.hl y X ⬝ (S ⬝ q ⬝ (S ⬝ FirstReader.hl y X)))) r') := by
  obtain ⟨y, w', f', j', o', hy, e1, e2, h1⟩ := Subtract.letter hb h rfl
  obtain ⟨r₁, h2⟩ := FirstReader.launch0 (rho q) N r
  obtain ⟨u, r₂, h3⟩ := h1 (FirstReader.picks0 (rho q) N) r₁
  obtain ⟨r', h4⟩ := Subtract.read q N y u r₂
  exact ⟨y, _, w', f', j', o', r', hy, ((h2.trans h3).trans h4).cast (by omega)⟩

theorem rest_calls (q R V W : Term) : Hd 1 (S ⬝ q ⬝ (S ⬝ R) ⬝ V ⬝ W) (q ⬝ V ⬝ (S ⬝ R ⬝ V) ⬝ W) := .of_runH rfl

theorem second_1 (e C M' : Term) (r : List Term) : ∃ N r₁ u r', Hd 176 (on (nus M' 2 ⬝ mus (ba e C) 1) r) (on (nu M' ⬝ N) r₁) ∧
    Hd 65 (on (nu M' ⬝ N) r₁) (on (C ⬝ nn u) ((v0 (rho M') N ⬝ nn u) :: r')) := by
  obtain ⟨N, r₁, _, h2, _, h4⟩ := second e C M' 0 r
  obtain ⟨u, r', h5⟩ := h4 rfl
  exact ⟨N, r₁, u, r', h2, h5⟩

theorem second_2 (e C M' : Term) (r : List Term) : ∃ N r₁ N' r', Ms (ba e C) 0 0 0 1 1 N' ∧
    Hd 228 (on (nus M' 2 ⬝ mus (ba e C) 2) r) (on (nu M' ⬝ N) r₁) ∧ Hd 186 (on (nu M' ⬝ N) r₁) (on (M' ⬝ N') r') := by
  obtain ⟨N, r₁, _, h2, h3, _⟩ := second e C M' 1 r
  obtain ⟨N', r', h4, h5⟩ := h3 0 rfl
  exact ⟨N, r₁, N', r', h4, h2, h5⟩

theorem second_3 (e C M' : Term) (r : List Term) : ∃ N r₁ N' r', Ms (ba e C) 1 46 6 1 1 N' ∧
    Hd 280 (on (nus M' 2 ⬝ mus (ba e C) 3) r) (on (nu M' ⬝ N) r₁) ∧ Hd 238 (on (nu M' ⬝ N) r₁) (on (M' ⬝ N') r') := by
  obtain ⟨N, r₁, _, h2, h3, _⟩ := second e C M' 2 r
  obtain ⟨N', r', h4, h5⟩ := h3 1 rfl
  exact ⟨N, r₁, N', r', h4, h2, h5⟩

end LoopBody
