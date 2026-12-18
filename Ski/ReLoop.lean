import Ski.LoopBody
open Term HnfS

/-!
# Goal P, part 3: what a reload in `ReusedLoop` needs, and where it is blocked

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal P, the countdown-and-reload machine).

The target was one endless run of `ReusedLoop`'s program `cl`: the first store is counted down letter by letter
(the positive branch, `ReusedLoop.round`); when it is empty, the base program of the first store (the zero
branch, `ReusedLoop.finish`) reloads it from the second store `D`, which is never consumed, and the same `cl`
counts down again.  This file proves the second half of that plan and isolates the step that is missing.

**Proved here** (all by running the terms; every statement holds for all terms in its free places):
* `reload`: the term the zero branch is handed is `rr q t u = vk qf (oo q t) ⬝ nn u` (it is, by description and not by theorem, the `R` of
  `ReusedLoop.finish`).  Given a holder `hl Y A` with `A = S S (rr q t u)`, for ANY `Y`, it starts a new round
  of the loop: after 162 steps the old pair `q` gets the visitor `zv (rp q t u Y)` of a new pair.
* `rp_first`, `rp_second`, `rp_go`: the new pair gives first-kind visitors to `Y` (`10 + κ` steps), visitors
  `cv w` to the old pair `q` (83 steps), and the round launcher to its holder (48 steps), as the pairs of
  `ReusedLoop` do.
* `resume`: so if the old pair is a pair of the loop (`ReusedLoop.Lp`, second side `sd cl e' CD k`), then
  `rr q t u ⬝ hl Y A` comes, in `252 + 78 j` steps, to the round reader of the next call of `cl` standing on
  `Y`: the loop program, written once, runs again on whatever `Y` is.
* `end_cl`, `end_letter`, `end_mu`: the traces show a route from the zero branch to `D` (uniqueness is NOT proved): a visitor `cv w` sent through
  the pairs to `sd cl e' CD k`.  Its program `w` is then called twice (the two traces are not composed into one theorem; they connect through `mus`): by `cl`, on the pair
  `hl rd (hl w t)` whose second side holds the visit `t = D ⬝ cv w` (`end_cl`, 15 steps), and, if `t` runs, by
  the top letter of `D`, on the holder `re y (cv w) u` of the rest of `D` (`end_letter`, `end_mu`).

**The block.**  A reload needs `w` to pass on the first call (so that `t` runs, as `S F2` does in
`ReusedLoop.leave`) and to make `rr q t u ⬝ hl Y A` from the holder `Y` on the second.  Both arguments are pairs
`hl _ _`, which call their first argument; `w` must tell them apart.  No such `w` is constructed here, and no
law is proved that excludes it.  So **no endless run with a reused zero test is built**: the zero branch is
reached once per run of `ReusedLoop`, and `resume` is conditional on a term that nothing here produces.

**Not proved here.** That the pairs after the reload stay in a class like `ReusedLoop.Lp` (the first pair is
`rp`, not `hl`); any statement about all passes; anything about universality.
-/

namespace ReLoop
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy
open PushPop hiding rd
open Launch hiding push_rule read_top decides wd
open TruePop hiding rest_rule
open StackTable (mu fm)
open FirstReader (Pk pk_vb hl re vk at_letter)
open LastingPair (cv first_all)
open ReusedLoop (cl zv qf rd oo call holder Lp sd in_front)

/-- What the zero branch is handed: the round reader with the last pair, on `nn u` (`ReusedLoop.finish`). -/
def rr (q t u : Term) : Term := vk qf (oo q t) ⬝ nn u
/-- The reloaded pair: first side `Y`, second side `S S (rr q t u)`, which leads back to `q`. -/
def rp (q t u Y : Term) : Term := T3 ⬝ oo q t ⬝ (S ⬝ hl Y (S ⬝ S ⬝ rr q t u))

set_option maxRecDepth 8000 in
/-- **The reload**: the reader of the zero branch, given any holder `hl Y (S S R)`, starts the next round. -/
theorem reload (q t u Y : Term) (r : List Term) : ∃ r', Hd 162 (on (rr q t u ⬝ hl Y (S ⬝ S ⬝ rr q t u)) r)
    (on (q ⬝ zv (rp q t u Y)) r') := by
  have h : ∃ l, Hd 162 (rr q t u ⬝ hl Y (S ⬝ S ⬝ rr q t u)) (on (q ⬝ zv (rp q t u Y)) l) :=
    ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- The new pair gives first-kind visitors to `Y`. -/
theorem rp_first {κ : Nat} {V : Term} (hV : Pk κ V) (q t u Y : Term) (r : List Term) : ∃ r',
    Hd (10 + κ) (on (rp q t u Y ⬝ V) r) (on (Y ⬝ V) r') := first_all hV _ _ _ r
set_option maxRecDepth 8000 in
/-- The new pair gives visitors `cv w` to the old pair. -/
theorem rp_second (q t u Y w : Term) (r : List Term) : ∃ r', Hd 83 (on (rp q t u Y ⬝ cv w) r) (on (q ⬝ cv w) r') := by
  have h : ∃ l, Hd 83 (rp q t u Y ⬝ cv w) (on (q ⬝ cv w) l) :=
    ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
set_option maxRecDepth 8000 in
/-- The new pair starts the round launcher on its holder. -/
theorem rp_go (q t u Y o : Term) (r : List Term) : ∃ r', Hd 48 (on (rp q t u Y ⬝ (rd ⬝ o)) r) (on (o ⬝ vk qf o) r') := by
  have h : ∃ l, Hd 48 (rp q t u Y ⬝ (rd ⬝ o)) (on (o ⬝ vk qf o) l) :=
    ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-- **The loop resumes on `Y`**: from a pair of the loop after `j` rounds, the reload comes to the reader of the
next round standing on `Y`, after one more call of `cl`. -/
theorem resume {e' CD y q : Term} {k j : Nat} (h : Lp (sd cl e' CD k) j y q) (t u Y : Term) (r : List Term) :
    ∃ o r', Hd (252 + 78 * j) (on (rr q t u ⬝ hl Y (S ⬝ S ⬝ rr q t u)) r) (on (Y ⬝ vk qf o) r') := by
  obtain ⟨r₁, h1⟩ := reload q t u Y r
  obtain ⟨r₂, h2⟩ := h.second (S ⬝ rp q t u Y) r₁
  have h3 := in_front cl e' CD (zv (rp q t u Y)) k r₂
  obtain ⟨r₄, h4⟩ := call (rp q t u Y) _ r₂
  obtain ⟨r₅, h5⟩ := rp_go q t u Y _ r₄
  obtain ⟨r₆, h6⟩ := holder (rp q t u Y) _ _ r₅
  obtain ⟨r₇, h7⟩ := rp_first (pk_vb _ : Pk 4 (vk qf _)) q t u Y r₆
  exact ⟨_, r₇, ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).cast (by omega)⟩

/-! ## The visitor that would have to fetch the reload value -/

set_option maxRecDepth 8000 in
/-- **First call**: `cl` calls the program `w` of any visitor `cv w` on a pair whose second side holds the visit. -/
theorem end_cl (w t : Term) (r : List Term) : ∃ r', Hd 15 (on (cl ⬝ cv w ⬝ t) r) (on (w ⬝ hl rd (hl w t)) r') := by
  have h : ∃ l, Hd 15 (cl ⬝ cv w ⬝ t) (on (w ⬝ hl rd (hl w t)) l) := ⟨[_, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
set_option maxRecDepth 8000 in
/-- **Second call**: at a letter, the program `w` of the visitor is called on the holder of the rest. -/
theorem end_letter (w y u : Term) (r : List Term) : ∃ r', Hd 23 (on (cv w ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (cv w ⬝ nn u))) r)
    (on (w ⬝ re y (cv w) u) r') := by
  have h : ∃ l, Hd 23 (cv w ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (cv w ⬝ nn u))) (on (w ⬝ re y (cv w) u) l) :=
    ⟨[_, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- The same from the top letter `mu y` of a store on a base. -/
theorem end_mu {e C y : Term} {wf ff : Nat} (hy : Ln (ba e C) wf ff y) (w : Term) (r : List Term) : ∃ u r',
    Hd (85 + wf + ff) (on (mu y ⬝ cv w) r) (on (w ⬝ re y (cv w) u) r') := by
  obtain ⟨u, r₁, h1⟩ := at_letter hy (cv w) r
  obtain ⟨r₂, h2⟩ := end_letter w y u r₁
  exact ⟨u, r₂, (h1.trans h2).cast (by omega)⟩

end ReLoop
