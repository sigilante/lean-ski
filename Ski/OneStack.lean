import Ski.Travel
open Term HnfS

/-!
# One stack: what lies below a state is never read, and every tape of a class of operators is used up or loops with a fixed body (UNIV-P4-FEEDBACK §121, §122)

Notes: `notes/UNIV-P4-FEEDBACK.md` §121, §122; `notes/checks/univ/fb147_recur.py`.  Setting, the state `g (J cc Z) ⋯`, the writer `v` and `Rd` as in `Travel`.  The verdict is
`Hits`: `K` comes to the head.

* **The tape is the whole configuration** (`state_blind`): whether `K` comes to the head from `g (J c Z) t ⋯` does not depend on `t` or on anything below it, for every code `c` and tape `Z`.
  So `Rd` carries the verdict over (`rd_hits`).
* **Words of operators.**  Here a symbol is an operator `Q` on the rest, `Q Z`.  `ho Qs` is the writer that first puts the word `Qs` on its argument, the last one on top (`po Qs`).
* **The class `Op`** is the least class of operators that contains
  - `opP Qs x = S (ho Qs) x`, for every word `Qs` of members and every term `x`: the symbol is replaced by the word (`opP_rd`, `16 + 2 j` steps; `j = 0` erases it);
  - `opL Qs = S (S S) (S (ho Qs))`, for every word `Qs` of members: the body `Qs` is put on the whole state (`opL_run`);
  - `opR A Qs = S S A (S (ho Qs))`, if `A (S (ho Qs))` and all of `Qs` are members: `A` takes the place of `S S A`, and `Qs` is put on top (`opR_rd`, `18 + 2 j` steps).

  The symbols of `Travel.Prog` are members, with their writer `vh` (`prog_op`).
* **`one_stack`**: for a finite word of members, either there is one number `n` such that the word is used up in `n` steps on every rest, or from every rest the run comes to a tape that `Loops`: it puts one
  fixed body, used up in a fixed number of steps, on its state again and again.  Such a run is endless (`Loops.endless`).
* **The main loop with exact steps.**  `lay T` is the tape that one turn leaves, `ly T k` the tape after `k` turns.  For a body of `j` operators that is used up in `n` steps, on every rest, `loop_at` has the tape
  `ly (opL Qs Z) k` at step `9 k² + (37 + 4 j + 2 n) k`.  In each turn the body is used twice: it stands on the saved state `19 + 10 k + 2 j` steps later (`loop_half`), and once this state runs, on the next
  tape after `27 + 8 k + 2 j` steps (`loop_full`).  `Travel.pushes` is the empty body (`ly_w`).  `recur` is the same for every tape that answers as `opL Qs Z` does (`Ans`).
* **The saved state is not the original one**: it gets one layer more in each turn (`lay_grows`).  The bottom `opL Qs Z` stays the same, and each turn walks down all layers to it, 8 or 10 steps per
  layer (`Ans.ly`).
* **The rest of a layer is not read**: in `S (J cc N) u y` the term `u` never matters if `y` is no tower (`layer_blind`).  With towers as visitors `u` can come to the head (`layer_seen`).  The visitors in
  these loops are `S (J cc b)` and `S (J cc b) u'`, no towers.  The rest `Z` under a loop is not read either (`loop_drops`).

**What this is not.**  `one_stack` is about the class `Op` only.  Not in it, or not shown to be in it: the programs `S S` and `S` of `Travel` (`pop`, `sy_S`: the rest itself is run on the state), letters `S a N` and
`J d N` on a writer, `S S A` and `S (S S)` with a writer that is not `S (ho Qs)`, and operators `S vh N` with any `N`, which pass their argument on and so can work as a register.  Nothing is said about what the rest does
once a word is used up, so "used up" does not mean that the run stops.  That the sequence of symbols read is finite or eventually periodic is the reading of `one_stack`, not a theorem here: no trace of
reads is defined.  If a body holds a loop itself, the run ends in the inner loop.  Nothing is said about universality.
-/

namespace OneStack
open S10 ParityReader ParityStack SteeredLoop RaceRound OpenLetter Travel
open SlotToll (Tower)
open HeadTypes (Hits)
open Forget (hits_hd)

/-! ## Below the state -/

theorem nt_app {f a : Term} (h : ¬ Tower a) : ¬ Tower (f ⬝ a) := fun h' => by cases h' with | app h' => exact h h'
theorem nt_two (f a b : Term) : ¬ Tower (f ⬝ a ⬝ b) := fun h => by cases h

/-- After seven steps the head and its two arguments are no towers, and `t` is below them. -/
theorem seven (c Z t : Term) : ∃ q, Hd 7 (g ⬝ (J c ⬝ Z) ⬝ t)
    (S ⬝ (J c ⬝ Z) ⬝ (Z ⬝ (S ⬝ (J c ⬝ Z))) ⬝ (c ⬝ (S ⬝ (J c ⬝ Z)) ⬝ (Z ⬝ (S ⬝ (J c ⬝ Z)))) ⬝ t ⬝ q) := ⟨_, .of_runH rfl⟩

/-- **What lies below a state never matters**, for every code and every tape. -/
theorem state_blind (c Z t t' : Term) (r r' : List Term) : Hits (on (g ⬝ (J c ⬝ Z) ⬝ t) r) ↔ Hits (on (g ⬝ (J c ⬝ Z) ⬝ t') r') := by
  obtain ⟨q, h⟩ := seven c Z t
  obtain ⟨q', h'⟩ := seven c Z t'
  have n1 : ¬ Tower (S ⬝ (J c ⬝ Z)) := nt_app (nt_two _ _ _)
  exact (hits_hd (h.apps r)).trans ((two_hits n1 (nt_app n1) (nt_app (nt_app n1)) (t :: q :: r) (t' :: q' :: r')).trans (hits_hd (h'.apps r')).symm)

/-- `Rd` carries the verdict over, whatever lies below on either side. -/
theorem rd_hits {n : Nat} {Z Z' : Term} (h : Rd n Z Z') (t t' : Term) (r r' : List Term) :
    Hits (on (g ⬝ (J cc ⬝ Z) ⬝ t) r) ↔ Hits (on (g ⬝ (J cc ⬝ Z') ⬝ t') r') := by
  obtain ⟨t1, r1, h1⟩ := h t r
  exact (hits_hd h1).trans (state_blind cc Z' t1 t' r1 r')

/-- In a layer, `u` never matters if the visitor is no tower. -/
theorem layer_blind (N u u' : Term) {y : Term} (hy : ¬ Tower y) (r r' : List Term) :
    Hits (on (S ⬝ (J cc ⬝ N) ⬝ u ⬝ y) r) ↔ Hits (on (S ⬝ (J cc ⬝ N) ⬝ u' ⬝ y) r') := by
  have h : ∀ u, Hd 4 (S ⬝ (J cc ⬝ N) ⬝ u ⬝ y) (y ⬝ (N ⬝ y) ⬝ (cc ⬝ y ⬝ (N ⬝ y)) ⬝ (u ⬝ y)) := fun u => .of_runH rfl
  exact (hits_hd ((h u).apps r)).trans ((two_hits hy (nt_app hy) (nt_app (nt_app hy)) ((u ⬝ y) :: r) ((u' ⬝ y) :: r')).trans (hits_hd ((h u').apps r')).symm)

/-- With towers as visitors `u` can come to the head. -/
theorem layer_seen : Hits (S ⬝ (J cc ⬝ (S ⬝ S)) ⬝ K ⬝ S ⬝ S ⬝ S) := ⟨7, _, .of_runH rfl, rfl⟩

/-! ## Words of operators -/

/-- The writer of the word `Qs`. -/
def ho : List Term → Term
  | [] => v
  | Q :: Qs => U Q (ho Qs)
/-- The word `Qs` on `Z`, the last operator on top. -/
def po : List Term → Term → Term
  | [], Z => Z
  | Q :: Qs, Z => po Qs (Q ⬝ Z)

theorem ho_run : ∀ (Qs : List Term) (Z : Term) (r : List Term), ∃ t' r',
    Hd (2 * Qs.length + 2) (on (ho Qs ⬝ Z) r) (on (g ⬝ (J cc ⬝ po Qs Z) ⬝ t') r')
  | [], Z, r => ⟨_, r, (Travel.write cc Z).apps r⟩
  | Q :: Qs, Z, r =>
    let ⟨t', r', h⟩ := ho_run Qs (Q ⬝ Z) ((Z ⬝ (Q ⬝ Z)) :: r)
    ⟨t', r', (((U_rule Q (ho Qs) Z).apps r).trans h).cast (by rw [List.length_cons]; omega)⟩

/-- REPLACE, with any term `x` as writer. -/
def opP (Qs : List Term) (x : Term) : Term := S ⬝ ho Qs ⬝ x
/-- The main loop: `S (S S)` with the writer of the body `Qs`. -/
def opL (Qs : List Term) : Term := S ⬝ (S ⬝ S) ⬝ (S ⬝ ho Qs)
/-- REWRITE: `S S A` with the writer of `Qs`. -/
def opR (A : Term) (Qs : List Term) : Term := S ⬝ S ⬝ A ⬝ (S ⬝ ho Qs)

theorem opP_rd (Qs : List Term) (x Z : Term) : Rd (16 + 2 * Qs.length) (opP Qs x ⬝ Z) (po Qs Z) :=
  Rd.cast (.of (n := 1 + (2 * Qs.length + 2)) fun a y r =>
    let ⟨t', r', h⟩ := ho_run Qs Z ((x ⬝ Z) :: a :: y :: r)
    ⟨t', r', ((half_rule (ho Qs) x Z).apps (a :: y :: r)).trans h⟩) (by omega)

theorem opR_rd (A : Term) (Qs : List Term) (Z : Term) : Rd (18 + 2 * Qs.length) (opR A Qs ⬝ Z) (po Qs (A ⬝ (S ⬝ ho Qs) ⬝ Z)) :=
  Rd.cast (.of (n := 3 + (2 * Qs.length + 2)) fun a y r => by
    have h1 : ∃ q, Hd 3 (opR A Qs ⬝ Z) (ho Qs ⬝ (A ⬝ (S ⬝ ho Qs) ⬝ Z) ⬝ q) := ⟨_, .of_runH rfl⟩
    obtain ⟨q, h1⟩ := h1
    obtain ⟨t', r', h⟩ := ho_run Qs (A ⬝ (S ⬝ ho Qs) ⬝ Z) (q :: a :: y :: r)
    exact ⟨t', r', (h1.apps (a :: y :: r)).trans h⟩) (by omega)

theorem opL_head (Qs : List Term) (Z x : Term) : Hd 4 (opL Qs ⬝ Z ⬝ x) (ho Qs ⬝ x ⬝ (Z ⬝ x) ⬝ (Z ⬝ (S ⬝ ho Qs ⬝ Z) ⬝ x)) := .of_runH rfl

/-- The loop puts its body on any visitor `x`. -/
theorem opL_run (Qs : List Term) (Z x : Term) (r : List Term) : ∃ t' r',
    Hd (6 + 2 * Qs.length) (on (opL Qs ⬝ Z ⬝ x) r) (on (g ⬝ (J cc ⬝ po Qs x) ⬝ t') r') :=
  let ⟨t', r', h⟩ := ho_run Qs x (_ :: _ :: r)
  ⟨t', r', (((opL_head Qs Z x).apps r).trans h).cast (by omega)⟩

/-- The rest `Z` under a loop never matters. -/
theorem loop_drops (Qs : List Term) (Z Z' x : Term) (r r' : List Term) : Hits (on (opL Qs ⬝ Z ⬝ x) r) ↔ Hits (on (opL Qs ⬝ Z' ⬝ x) r') := by
  obtain ⟨p, q, h⟩ := opL_run Qs Z x r
  obtain ⟨p', q', h'⟩ := opL_run Qs Z' x r'
  exact (hits_hd h).trans ((state_blind cc _ p p' q q').trans (hits_hd h').symm)

/-! ## The main loop -/

/-- The tape that a turn leaves: the saved state, with what OPEN made as its second part. -/
def lay (T : Term) : Term := S ⬝ (J cc ⬝ T) ⬝ uu cc (S ⬝ (J cc ⬝ T))
def ly (T : Term) : Nat → Term
  | 0 => T
  | k + 1 => lay (ly T k)

/-- The saved state is a new one in every turn. -/
theorem lay_grows (T : Term) : TransferLoop.sz T < TransferLoop.sz (lay T) := by
  have : TransferLoop.sz (lay T) = 1 + (5 + TransferLoop.sz T) + TransferLoop.sz (uu cc (S ⬝ (J cc ⬝ T))) := rfl
  omega

/-- `T` puts the word `Qs` on its visitor, in `a` steps if this is a full layer and in `b` steps if it is a saved state. -/
def Ans (Qs : List Term) (a b : Nat) (T : Term) : Prop :=
  (∀ N u r, ∃ t' r', Hd a (on (T ⬝ (S ⬝ (J cc ⬝ N) ⬝ u)) r) (on (g ⬝ (J cc ⬝ po Qs (S ⬝ (J cc ⬝ N) ⬝ u)) ⬝ t') r')) ∧
  (∀ N r, ∃ t' r', Hd b (on (T ⬝ (S ⬝ (J cc ⬝ N))) r) (on (g ⬝ (J cc ⬝ po Qs (S ⬝ (J cc ⬝ N))) ⬝ t') r'))

theorem opL_ans (Qs : List Term) (Z : Term) : Ans Qs (6 + 2 * Qs.length) (6 + 2 * Qs.length) (opL Qs ⬝ Z) :=
  ⟨fun _ _ r => opL_run Qs Z _ r, fun _ r => opL_run Qs Z _ r⟩

/-- A layer passes the visitor on to the tape in it, whatever `u` is. -/
theorem Ans.down {Qs : List Term} {a b : Nat} {T : Term} (h : Ans Qs a b T) (u : Term) : Ans Qs (8 + a) (10 + b) (S ⬝ (J cc ⬝ T) ⬝ u) :=
  ⟨fun N u' r => let ⟨r₁, h1⟩ := down_half T u N u' r; let ⟨t', r', h2⟩ := h.1 N u' r₁; ⟨t', r', h1.trans h2⟩,
   fun N r => let ⟨r₁, h1⟩ := down_state T u N r; let ⟨t', r', h2⟩ := h.2 N r₁; ⟨t', r', h1.trans h2⟩⟩

theorem Ans.ly {Qs : List Term} {a b : Nat} {T : Term} (h : Ans Qs a b T) : ∀ k, Ans Qs (a + 8 * k) (b + 10 * k) (ly T k)
  | 0 => h
  | k + 1 => by
    have := (h.ly k).down (uu cc (S ⬝ (J cc ⬝ OneStack.ly T k)))
    rwa [show 8 + (a + 8 * k) = a + 8 * (k + 1) by omega, show 10 + (b + 10 * k) = b + 10 * (k + 1) by omega] at this

/-- First half of a turn: the body on the saved state. -/
theorem Ans.half {Qs : List Term} {a b : Nat} {T : Term} (h : Ans Qs a b T) : Rd (13 + b) T (po Qs (S ⬝ (J cc ⬝ T))) := fun t r =>
  let ⟨r₁, h1⟩ := runs T t r
  let ⟨t', r', h2⟩ := h.2 T (_ :: r₁)
  ⟨t', r', h1.trans h2⟩

/-- Second half: the saved state runs, and the body is on the next tape. -/
theorem Ans.full {Qs : List Term} {a b : Nat} {T : Term} (h : Ans Qs a b T) : Rd (21 + a) (S ⬝ (J cc ⬝ T)) (po Qs (lay T)) := fun t r =>
  let ⟨r₁, h1⟩ := runs (S ⬝ (J cc ⬝ T)) t r
  let ⟨r₂, h2⟩ := down_half T (S ⬝ (J cc ⬝ (S ⬝ (J cc ⬝ T)))) T (uu cc (S ⬝ (J cc ⬝ T))) r₁
  let ⟨t', r', h3⟩ := h.1 T (uu cc (S ⬝ (J cc ⬝ T))) r₂
  ⟨t', r', ((h1.trans h2).trans h3).cast (by omega)⟩

/-- The loop for every body that is used up in `n` steps on every rest, and every tape that answers with it. -/
theorem recur {Qs : List Term} {a b n : Nat} {T : Term} (h : Ans Qs a b T) (hb : ∀ Z, Rd n (po Qs Z) Z) :
    ∀ k, Rd (9 * (k * k) + (25 + a + b + 2 * n) * k) T (ly T k)
  | 0 => .refl _
  | k + 1 => ((((recur h hb k).trans ((h.ly k).half)).trans (hb _)).trans ((h.ly k).full.trans (hb _))).cast (by
      rw [Nat.mul_add (k + 1) k 1, Nat.add_mul k 1 k, Nat.mul_add (25 + a + b + 2 * n) k 1]; omega)

/-- **The main loop of §121**: the tape after `k` turns, for a body of `j` operators that is used up in `n` steps, at step `9 k² + (37 + 4 j + 2 n) k`. -/
theorem loop_at {Qs : List Term} {n : Nat} (hb : ∀ Z, Rd n (po Qs Z) Z) (Z : Term) (k : Nat) :
    Rd (9 * (k * k) + (37 + 4 * Qs.length + 2 * n) * k) (opL Qs ⬝ Z) (ly (opL Qs ⬝ Z) k) :=
  (recur (opL_ans Qs Z) hb k).cast (by rw [show 25 + (6 + 2 * Qs.length) + (6 + 2 * Qs.length) + 2 * n = 37 + 4 * Qs.length + 2 * n by omega])

theorem loop_half (Qs : List Term) (Z : Term) (k : Nat) :
    Rd (19 + 10 * k + 2 * Qs.length) (ly (opL Qs ⬝ Z) k) (po Qs (S ⬝ (J cc ⬝ ly (opL Qs ⬝ Z) k))) := ((opL_ans Qs Z).ly k).half.cast (by omega)

theorem loop_full (Qs : List Term) (Z : Term) (k : Nat) :
    Rd (27 + 8 * k + 2 * Qs.length) (S ⬝ (J cc ⬝ ly (opL Qs ⬝ Z) k)) (po Qs (ly (opL Qs ⬝ Z) (k + 1))) := ((opL_ans Qs Z).ly k).full.cast (by omega)

/-- `Travel.pushes` is the loop with the empty body. -/
theorem ly_w (Z : Term) : ∀ k, ly (opL [] ⬝ Z) k = w Z k
  | 0 => rfl
  | k + 1 => by rw [ly, ly_w Z k]; rfl

/-! ## Every word of such operators -/

/-- The class of operators. -/
inductive Op : Term → Prop
  | P {Qs : List Term} (x : Term) : (∀ Q ∈ Qs, Op Q) → Op (opP Qs x)
  | L {Qs : List Term} : (∀ Q ∈ Qs, Op Q) → Op (opL Qs)
  | R {A : Term} {Qs : List Term} : Op (A ⬝ (S ⬝ ho Qs)) → (∀ Q ∈ Qs, Op Q) → Op (opR A Qs)

/-- The tape puts one fixed body on its state again and again, and the body is used up each time in the same number of steps. -/
def Loops (T : Term) : Prop := ∃ Qs a b n, Ans Qs a b T ∧ ∀ Z, Rd n (po Qs Z) Z

/-- `F` is used up on every rest in one number of steps, or leads to a loop from every rest. -/
def Good (F : Term → Term) : Prop := (∃ n, ∀ Z, Rd n (F Z) Z) ∨ ∀ Z, ∃ n T, Rd n (F Z) T ∧ Loops T

theorem Good.comp {F G : Term → Term} (hF : Good F) (hG : Good G) : Good (fun Z => F (G Z)) := by
  rcases hF with ⟨n, hF⟩ | hF
  · rcases hG with ⟨m, hG⟩ | hG
    · exact .inl ⟨n + m, fun Z => (hF (G Z)).trans (hG Z)⟩
    · exact .inr fun Z => let ⟨m, T, h1, h2⟩ := hG Z; ⟨n + m, T, (hF (G Z)).trans h1, h2⟩
  · exact .inr fun Z => hF (G Z)

theorem Good.word : ∀ Qs : List Term, (∀ Q ∈ Qs, Good (fun Z => Q ⬝ Z)) → Good (po Qs)
  | [], _ => .inl ⟨0, .refl⟩
  | Q :: Qs, h => (Good.word Qs fun Q' h' => h Q' (List.mem_cons_of_mem _ h')).comp (h Q List.mem_cons_self)

theorem Good.pre {F G : Term → Term} {n : Nat} (h : ∀ Z, Rd n (F Z) (G Z)) (hG : Good G) : Good F := by
  rcases hG with ⟨m, hG⟩ | hG
  · exact .inl ⟨n + m, fun Z => (h Z).trans (hG Z)⟩
  · exact .inr fun Z => let ⟨m, T, h1, h2⟩ := hG Z; ⟨n + m, T, (h Z).trans h1, h2⟩

theorem Op.good {Q : Term} (h : Op Q) : Good (fun Z => Q ⬝ Z) := by
  induction h with
  | @P Qs x _ ih => exact .pre (opP_rd Qs x) (.word Qs ih)
  | @R A Qs _ _ ihA ih => exact .pre (opR_rd A Qs) ((Good.word Qs ih).comp ihA)
  | @L Qs _ ih =>
    rcases Good.word Qs ih with ⟨n, h⟩ | h
    · exact .inr fun Z => ⟨0, _, .refl _, Qs, _, _, n, opL_ans Qs Z, h⟩
    · exact .inr fun Z => let ⟨m, T, h1, h2⟩ := h (S ⬝ (J cc ⬝ (opL Qs ⬝ Z))); ⟨_, T, (opL_ans Qs Z).half.trans h1, h2⟩

/-- **One stack**: a word of such operators is used up, on every rest and in one number of steps, or leads from every rest to a loop with a fixed body. -/
theorem one_stack {Qs : List Term} (h : ∀ Q ∈ Qs, Op Q) : (∃ n, ∀ Z, Rd n (po Qs Z) Z) ∨ ∀ Z, ∃ n T, Rd n (po Qs Z) T ∧ Loops T :=
  Good.word Qs fun Q hQ => (h Q hQ).good

theorem Loops.endless {T : Term} (h : Loops T) (t : Term) (r : List Term) : Race.Endless (on (g ⬝ (J cc ⬝ T) ⬝ t) r) := by
  obtain ⟨Qs, a, b, n, h1, h2⟩ := h
  intro j
  obtain ⟨t', r', h⟩ := recur h1 h2 (j + 1) t r
  refine h.iter.2 j ?_
  have : 25 * (j + 1) ≤ (25 + a + b + 2 * n) * (j + 1) := Nat.mul_le_mul_right _ (by omega)
  omega

theorem ho_hw : ∀ Bs : List Term, ho (Bs.map (· ⬝ vh)) = hw Bs
  | [] => rfl
  | B :: Bs => by rw [List.map_cons, ho, hw, ho_hw Bs]

/-- The symbols of `Travel.Prog` are in the class. -/
theorem prog_op {A : Term} (h : Prog A) : Op (A ⬝ vh) := by
  induction h with
  | @mk Bs _ ih =>
    rw [pr, ← ho_hw]
    exact Op.P (Qs := Bs.map (· ⬝ vh)) vh fun Q hQ => by obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hQ; exact ih B hB

end OneStack
