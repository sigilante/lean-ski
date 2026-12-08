import Ski.ReusedLoop
open Term HnfS

/-!
# The transfer loop: one written program moves a number onto another (UNIV-P4-FEEDBACK §174, §175)

Notes: `notes/UNIV-P4-FEEDBACK.md` §174, §175; `notes/checks/univ/fb227_exact.py` (own check, `a ≤ 6`, `b ≤ 4`).

`Start c P q a b = bt ⬝ hl (A c P a) (B q b)` is one term.  `A c P a` is the first store: `a` letters `mu` on an end letter on a base with the program `c`.  `B q b` is the second: `b` units `en` on a term `q`.
With the two texts `cb` (82 leaves) and `pt` (6 leaves) in the places of `c` and `P`, the start is a term over `S` if `q` is, with `188 + 33 a + 6 b` leaves besides `q` (`start_pure`, `start_size`).

* **THE LOOP** (`loop`).  For all `a`, `b`, `q` the run from the start comes to `q` after exactly `501 + 781 a + 78 a² + 128 b` steps.
* **THE CALLS IN THEIR ORDER, IN ONE RUN** (`calls`).  With marks in the two places: `cb`, written once, in the base of the first store, is called `a + 1` times; then the marked copy of `pt`, the one in the place of `P` in the end letter, is called exactly `a + b` times; then `q`.
  (The same six leaves `S g` also occur in other texts of the start; those are not counted.)  A mark at the head is replaced by its text.  This marked run, whole or in part, is the run of `loop` (`same_run`, for `q` over `S`).
  The order is determined by the start (`Tr.only`), and there are no other calls before `q` (`calls_before`).  With the inert exit `I` there are none after it either (`calls_all`, one mark at a time).
* **One round** (`round`): `cb` is called on a packet, takes one letter off the first store, puts one unit on the second and starts the loader `bt`, which fetches `cb` again from the base (`fetch`).
* **At every call** (`at_call`): call `i + 1` of `cb` is on a packet with a pair whose first side has `i` letters less and whose second side is `B q b` under `i` more units.
* **When the first store is empty** (`at_empty`), at call `a + 1` of `cb` and before any call of `pt`, the packet holds a pair whose first side is the empty store and whose second side is `B q b` under `a` more units.
  What that means: the last visitor, started on this pair alone, calls `pt` `a + b` times and is then at `q` (`units`).  The number of units is determined by the pair, with both sides, for all terms (`pr_unique`; for the bottom `I` also the sum `a + b`, `units_unique`).
* **The packet that keeps both sides** (`opens`, `open_all`).  The program `pgm R = S g (cv R)`, for any `R`, opens the packet of the loader: it starts `R` on a holder `op R y n` that gives EVERY visitor to the pair `y`.
* **Units are counted, not rounds**: `pt` is called once at a unit (`at_unit`) and not at a join or a reader (`passes_lu`), so the walk counts the units of the pair (`units`).  For comparison (`control`): with rounds that put no unit on, the same start has `a + 1` calls of the program and only `b` calls of `pt`.
* **A program writes the unit** (`put_unit`) on any term, in 2 steps.

**What this is not.**
* **The counts are up to the first arrival at `q`.**  If `q` runs on, `cb` and `pt` may be called again: `Start K I (en ⬝ q) a b` is `Start K I q a (b + 1)` (`more`).  Only for an inert `q` are they all the calls (`calls_all`).
* The second store is walked through by ONE visitor, which calls the same text at every unit.  Nothing here takes a unit off after a transfer and goes on with the rest by another visitor; `TakeUnits` does so for another unit and a given store.
* The units of the rounds do not lie next to each other: between them are the joins that the rounds leave, and the visitor passes them.  `Pr` describes this; the second side is not the literal term `B q (a + b)`.
  The unit is written on the whole pair, and the old pair, with its longer first store, stays inside the new one.  `Pr` says which side a visitor reaches, not that anything is erased.
* The first store has one special letter at its bottom, with the text of the last visitor in it (the exit `q` is at the bottom of the second store), the same for all `a` and `b`.  The last of the `a + 1` calls of `cb` finds the store empty.
* `pt` stands inside the text `dt pt` of the last visitor.  This text is called more often, also where no unit is, and it decides that `pt` is called at a unit only; its calls are not counted here.
* The loop has one fixed plan: no state, no choice by the program except that the store is empty, no way back from the second store to the first.
* `K` and `I` are marks: `step?` has rules for them, and runs in the sense of `Hd` stop there.  No term of `S` alone is shown to stop.
* Nothing is said about universality.
-/

namespace CounterTransfer
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy PushPop
open Launch hiding push_rule read_top decides wd
open TruePop hiding rest_rule
open StackTable (mu fm nu_mu)
open MuPair (mus)
open FirstReader (Pk pk_vb hl re vk lk launchk readk at_letter wr lw wr_rule lw_rule nu_wr)
open LastingPair (cv wk rebuild first_all hl_second)
open EndOfPass (ce enter at_base)

/-! ## The terms -/

/-- The loader: started on a pair it fetches the program from the base of the first side and gives it a packet with the pair. -/
def bt : Term := U S (U T3 (U S (U (S ⬝ (S ⬝ g)) (S ⬝ (S ⬝ g) ⬝ (S ⬝ S)))))
/-- **The unit** of the second store: one closed prefix, 6 leaves. -/
def en : Term := S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))
def m1 (y : Term) : Term := S ⬝ S ⬝ (S ⬝ (S ⬝ g) ⬝ (S ⬝ (T3 ⬝ (S ⬝ y))))
/-- The first visitor of the loader. -/
def bv (y : Term) : Term := S ⬝ (S ⬝ (T3 ⬝ (S ⬝ y)) ⬝ (S ⬝ m1 y)) ⬝ (S ⬝ y ⬝ (S ⬝ m1 y ⬝ (S ⬝ (S ⬝ (T3 ⬝ (S ⬝ y)) ⬝ (S ⬝ m1 y)))))
/-- The second one. -/
def b1 (y n : Term) : Term := S ⬝ m1 y ⬝ n
/-- **The packet** with the pair `y`. -/
def pq (y n : Term) : Term := S ⬝ (S ⬝ (T3 ⬝ (S ⬝ y)) ⬝ n)
/-- A program for the base that opens the packet and starts `R`. -/
def pgm (R : Term) : Term := S ⬝ g ⬝ cv R
/-- What `R` gets: a holder that gives every visitor to the pair `y` (`open_all`). -/
def op (R y n : Term) : Term := S ⬝ y ⬝ (cv R ⬝ pq y n)
/-- The program in the reader of a round: it joins its two arguments and starts `L`. -/
def qf (L : Term) : Term := S ⬝ (S ⬝ L)
/-- The program of a round that goes on with `L`. -/
def rnd (L : Term) : Term := lk (qf L)
/-- One unit put on, then the loader. -/
def lu : Term := U en bt
/-- **The program in the base** of the first store. -/
def cb : Term := pgm (rnd lu)
/-- The text of the last visitor: it calls `P` at a unit and nowhere else. -/
def dt (P : Term) : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ g) ⬝ cv (S ⬝ S ⬝ P ⬝ (T3 ⬝ (S ⬝ S))))
/-- **The text that is counted**: it sends the same visitor on. -/
def pt : Term := S ⬝ g
/-- The last visitor. -/
def vw (P i : Term) : Term := cv (wk (dt P) i)
/-- The join that a round leaves on a holder `N`. -/
def ut (L N y u : Term) : Term := T3 ⬝ N ⬝ (S ⬝ re y (vk (qf L) N) u)
theorem closed : PureS cb ∧ PureS (ce (dt pt)) ∧ PureS en ∧ TransferLoop.sz cb = 82 ∧ TransferLoop.sz (ce (dt pt)) = 50 ∧ TransferLoop.sz en = 6 ∧ TransferLoop.sz pt = 6 :=
  ⟨by repeat constructor, by repeat constructor, by repeat constructor, rfl, rfl, rfl, rfl⟩

/-! ## The rules: one fixed number of steps each, for all terms -/

set_option maxRecDepth 16000
/-- The loader starts on the pair. -/
theorem load0 (q : Term) (r : List Term) : ∃ r', Hd 40 (on (bt ⬝ q) r) (on (q ⬝ bv q) r') := by
  have h : ∃ l, Hd 40 (bt ⬝ q) (on (q ⬝ bv q) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem pk_bv (y : Term) : Pk 6 (bv y) := fun p q r => by
  have h : ∃ l, Hd 6 (bv y ⬝ p ⬝ q) (on p l) := ⟨[_, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem pk_b1 (y n : Term) : Pk 3 (b1 y n) := fun p q r => by
  have h : ∃ l, Hd 3 (b1 y n ⬝ p ⬝ q) (on p l) := ⟨[_, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- The first visitor, back from the base, sends the second. -/
theorem again1 (y u x : Term) (r : List Term) : ∃ r', Hd 9 (on (bv y ⬝ nn u ⬝ x) r) (on (y ⬝ b1 y (nn u)) r') := by
  have h : ∃ l, Hd 9 (bv y ⬝ nn u ⬝ x) (on (y ⬝ b1 y (nn u)) l) := ⟨[_, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- The second one calls the program of the base on the packet. -/
theorem report1 (y u c G x : Term) (r : List Term) : ∃ s r', Hd 43 (on (b1 y (nn u) ⬝ nn (J c ⬝ G) ⬝ x) r) (on (c ⬝ pq y (nn (J c ⬝ G))) (s :: r')) := by
  have h : ∃ s l, Hd 43 (b1 y (nn u) ⬝ nn (J c ⬝ G) ⬝ x) (on (c ⬝ pq y (nn (J c ⬝ G))) (s :: l)) := ⟨_, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  obtain ⟨s, l, h⟩ := h
  exact ⟨s, _, over h r⟩
/-- **The holder gives every visitor to the pair.** -/
theorem open_all (R y n V : Term) : Hd 1 (op R y n ⬝ V) (y ⬝ V ⬝ (cv R ⬝ pq y n ⬝ V)) := .of_runH rfl
theorem answer (R y n j : Term) (r : List Term) : ∃ r', Hd 17 (on (pgm R ⬝ pq y n ⬝ j) r) (on (y ⬝ (R ⬝ op R y n)) r') := by
  have h : ∃ l, Hd 17 (pgm R ⬝ pq y n ⬝ j) (on (y ⬝ (R ⬝ op R y n)) l) := ⟨[_, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem led_hl (Y Z W : Term) (r : List Term) : ∃ r', Hd 5 (on (hl Y Z ⬝ W) r) (on W r') := by
  have h : ∃ l, Hd 5 (hl Y Z ⬝ W) (on W l) := ⟨[_, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem led_ut (L N y u W : Term) (r : List Term) : ∃ r', Hd 10 (on (ut L N y u ⬝ W) r) (on W r') := by
  have h : ∃ l, Hd 10 (ut L N y u ⬝ W) (on W l) := ⟨[_, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- A unit calls every visitor on the visit of what is below it. -/
theorem en_rule (q W : Term) : Hd 3 (en ⬝ q ⬝ W) (W ⬝ (q ⬝ W) ⬝ (S ⬝ (S ⬝ S) ⬝ W ⬝ (q ⬝ W))) := .of_runH rfl
/-- **A closed program puts one unit on any term.** -/
theorem put_unit (M q : Term) : Hd 2 (U en M ⬝ q) (M ⬝ (en ⬝ q) ⬝ (q ⬝ (en ⬝ q))) := .of_runH rfl
/-- The last visitor passes the reader of a round and the join that it leaves, for every `P`: no call of `P`. -/
structure Passes (L : Term) (k k' : Nat) : Prop where
  reader : ∀ P N u i r, ∃ r', Hd k (on (vk (qf L) N ⬝ nn u ⬝ vw P i) r) (on (N ⬝ vw P i) r')
  join : ∀ P N y u i r, ∃ r', Hd k' (on (ut L N y u ⬝ vw P i) r) (on (N ⬝ vw P i) r')
theorem passes_lu : Passes lu 199 216 where
  reader P N u i r := by
    have h : ∃ l, Hd 199 (vk (qf lu) N ⬝ nn u ⬝ vw P i) (on (N ⬝ vw P i) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
    exact h.elim fun _ h => ⟨_, over h r⟩
  join P N y u i r := by
    have h : ∃ l, Hd 216 (ut lu N y u ⬝ vw P i) (on (N ⬝ vw P i) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
    exact h.elim fun _ h => ⟨_, over h r⟩
theorem passes_bt : Passes bt 177 194 where
  reader P N u i r := by
    have h : ∃ l, Hd 177 (vk (qf bt) N ⬝ nn u ⬝ vw P i) (on (N ⬝ vw P i) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
    exact h.elim fun _ h => ⟨_, over h r⟩
  join P N y u i r := by
    have h : ∃ l, Hd 194 (ut bt N y u ⬝ vw P i) (on (N ⬝ vw P i) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
    exact h.elim fun _ h => ⟨_, over h r⟩
/-- **At a unit it calls `P`**, for every `P` and every `q`; if `P` is the text `pt` the same visitor goes on to `q`. -/
theorem at_unit (P q i : Term) (r : List Term) : ∃ r₁ r', Hd 91 (on (en ⬝ q ⬝ vw P i) r) (on P r₁) ∧ Hd 37 (on pt r₁) (on (q ⬝ vw P i) r') := by
  have h : ∃ l l', Hd 91 (en ⬝ q ⬝ vw P i) (on P l) ∧ Hd 37 (on pt l) (on (q ⬝ vw P i) l') := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl, .of_runH rfl⟩
  obtain ⟨l, l', h1, h2⟩ := h
  exact ⟨l ++ r, l' ++ r, over h1 r, by have := h2.apps r; rwa [← List.foldl_append, ← List.foldl_append] at this⟩

/-! ## Pairs -/

/-- What the loop needs of a pair `q` with the first side `y`: it calls any argument, after `l` steps, and it gives visitors that call their first argument to `y`, `φ κ` steps. -/
structure Side (l : Nat) (φ : Nat → Nat) (y q : Term) : Prop where
  led : ∀ W r, ∃ r', Hd l (on (q ⬝ W) r) (on W r')
  first : ∀ {κ V}, Pk κ V → ∀ r, ∃ r', Hd (φ κ) (on (q ⬝ V) r) (on (y ⬝ V) r')
/-- **The pairs of the loop.**  `Pr Z j y q`: `q` is a pair with first side `y`; its second side is `Z` under `j` units, one from each round, with the joins of the rounds between them. -/
inductive Pr (Z : Term) : Nat → Term → Term → Prop
  | nil (Y : Term) : Pr Z 0 Y (hl Y Z)
  | cons {j y q} (n u : Term) : Pr Z j (mu y) q → Pr Z (j + 1) y (en ⬝ ut lu (op (rnd lu) q n) y u)
def ld : Nat → Nat | 0 => 5 | _ + 1 => 3
def pf : Nat → Nat → Nat | 0, κ => 5 + κ | _ + 1, κ => 13 + 2 * κ
theorem side_hl (Y Z : Term) : Side 5 (5 + ·) Y (hl Y Z) := ⟨led_hl Y Z, fun hV r => hV.hold _ Z r⟩
theorem side_ut (L N y u : Term) : Side 10 (10 + ·) y (ut L N y u) := ⟨led_ut L N y u, fun hV r => first_all hV N y _ r⟩
theorem Pr.side {Z y q : Term} {j : Nat} (h : Pr Z j y q) : Side (ld j) (pf j) y q := by
  cases h with
  | nil => exact side_hl _ Z
  | cons n u _ =>
    refine ⟨fun W r => ⟨_ :: _ :: r, (en_rule _ W).apps r⟩, fun {κ V} hV r => ?_⟩
    obtain ⟨r₁, h1⟩ := hV (ut lu (op (rnd lu) _ n) y u ⬝ V) _ r
    obtain ⟨r₂, h2⟩ := (side_ut lu (op (rnd lu) _ n) y u).first hV r₁
    exact ⟨r₂, ((((en_rule _ V).apps r).trans h1).trans h2).cast (by simp only [pf]; omega)⟩

/-! ## From a pair to the program in the base, and one round -/

theorem there {e c A : Term} {w f : Nat} (hA : Nu (ba e c) w f A) (V : Term) (r : List Term) : ∃ G x r',
    Hd (10 + w + f) (on (A ⬝ V) r) (on (V ⬝ nn (J c ⬝ G) ⬝ x) r') := by
  obtain ⟨G, r₁, hG, h1⟩ := hA V r
  obtain ⟨r₂, h2⟩ := base_rule e c G r₁
  obtain ⟨x, r₃, h3⟩ := hG (J c ⬝ G) _ r₂
  exact ⟨G, x, r₃, ((h1.trans h2).trans h3).cast (by omega)⟩
/-- **The program is fetched from the base**, for every program `c`. -/
theorem fetch {e c A q : Term} {l w f : Nat} {φ : Nat → Nat} (hA : Nu (ba e c) w f A) (h : Side l φ A q) (r : List Term) : ∃ n s r',
    Hd (112 + φ 6 + φ 3 + 2 * (w + f)) (on (bt ⬝ q) r) (on c (pq q n :: s :: r')) := by
  obtain ⟨r₁, h1⟩ := load0 q r
  obtain ⟨r₂, h2⟩ := h.first (pk_bv q) r₁
  obtain ⟨G, x, r₃, h3⟩ := there hA (bv q) r₂
  obtain ⟨r₄, h4⟩ := again1 q (J c ⬝ G) x r₃
  obtain ⟨r₅, h5⟩ := h.first (pk_b1 q (nn (J c ⬝ G))) r₄
  obtain ⟨G', x', r₆, h6⟩ := there hA (b1 q (nn (J c ⬝ G))) r₅
  obtain ⟨s, r₇, h7⟩ := report1 q (J c ⬝ G) c G' x' r₆
  exact ⟨_, s, r₇, ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).cast (by omega)⟩
/-- **The program opens its packet**: it starts `R`, any term, on the holder `op R q n`. -/
theorem opens {y q : Term} {l : Nat} {φ : Nat → Nat} (h : Side l φ y q) (R n s : Term) (r : List Term) : ∃ r', Hd (17 + l) (on (pgm R) (pq q n :: s :: r)) (on (R ⬝ op R q n) r') := by
  obtain ⟨r₁, h1⟩ := answer R q n s r
  obtain ⟨r₂, h2⟩ := h.led (R ⬝ op R q n) r₁
  exact ⟨r₂, h1.trans h2⟩
theorem down {y q : Term} {l : Nat} {φ : Nat → Nat} (h : Side l φ y q) (L n s : Term) (r : List Term) : ∃ r', Hd (56 + l + φ 4) (on (pgm (rnd L)) (pq q n :: s :: r)) (on (y ⬝ vk (qf L) (op (rnd L) q n)) r') := by
  obtain ⟨r₁, h1⟩ := opens h (rnd L) n s r
  obtain ⟨r₂, h2⟩ := launchk (qf L) (op (rnd L) q n) r₁
  obtain ⟨r₃, h3⟩ := h.first (pk_vb _ : Pk 4 (vk (qf L) (op (rnd L) q n))) (_ :: r₂)
  exact ⟨r₃, (((h1.trans h2).trans ((open_all (rnd L) q n _).apps r₂)).trans h3).cast (by omega)⟩
/-- One letter off the first side; `L` gets the join. -/
theorem off {e c y q : Term} {l w f : Nat} {φ : Nat → Nat} (hy : Ln (ba e c) w f y) (h : Side l φ (mu y) q) (L n s : Term) (r : List Term) : ∃ u r',
    Hd (195 + l + φ 4 + w + f) (on (pgm (rnd L)) (pq q n :: s :: r)) (on (L ⬝ ut L (op (rnd L) q n) y u) r') := by
  obtain ⟨r₁, h1⟩ := down h L n s r
  obtain ⟨u, r₂, h2⟩ := at_letter hy (vk (qf L) (op (rnd L) q n)) r₁
  obtain ⟨r₃, h3⟩ := readk (qf L) (op (rnd L) q n) y u r₂
  obtain ⟨r₄, h4⟩ := rebuild L (T3 ⬝ op (rnd L) q n) (S ⬝ re y (vk (qf L) (op (rnd L) q n)) u) r₃
  exact ⟨u, r₄, (((h1.trans h2).trans h3).trans h4).cast (by omega)⟩
/-- **ONE ROUND**: a letter off the first side, one unit more on the second, and the loader again. -/
theorem round {Z e c y q : Term} {j w f : Nat} (hy : Ln (ba e c) w f y) (h : Pr Z j (mu y) q) (n s : Term) (r : List Term) : ∃ q' r', Pr Z (j + 1) y q' ∧
    Hd (197 + ld j + pf j 4 + w + f) (on cb (pq q n :: s :: r)) (on (bt ⬝ q') r') := by
  obtain ⟨u, r₁, h1⟩ := off hy h.side lu n s r
  have h2 := h1.trans ((put_unit bt _).apps r₁)
  exact ⟨_, _ :: r₁, .cons n u h, h2.cast (by omega)⟩
/-- **The end letter**: the last visitor goes into the reader and past it, to the pair. -/
theorem finish {e c P q L : Term} {l k k' : Nat} {φ : Nat → Nat} (hL : Passes L k k') (h : Side l φ (wr (ce (dt P)) (ba e c)) q) (n s : Term) (r : List Term) : ∃ i r',
    Hd (125 + k + l + φ 4) (on (pgm (rnd L)) (pq q n :: s :: r)) (on (q ⬝ vw P i) r') := by
  obtain ⟨r₁, h1⟩ := down h L n s r
  obtain ⟨r₂, h2⟩ := wr_rule (ce (dt P)) (ba e c) (vk (qf L) (op (rnd L) q n)) r₁
  obtain ⟨r₃, h3⟩ := base_rule e c (lw (ce (dt P)) (vk (qf L) (op (rnd L) q n))) r₂
  obtain ⟨a, b, h4⟩ := lw_rule (ce (dt P)) (vk (qf L) (op (rnd L) q n)) (J c ⬝ lw (ce (dt P)) (vk (qf L) (op (rnd L) q n)))
  obtain ⟨r₅, h5⟩ := at_base (qf L) (op (rnd L) q n) (ce (dt P)) (J c ⬝ lw (ce (dt P)) (vk (qf L) (op (rnd L) q n))) _ (a :: b :: _ :: r₃)
  obtain ⟨r₆, h6⟩ := enter (dt P) _ _ r₅
  obtain ⟨r₇, h7⟩ := hL.reader P (op (rnd L) q n) _ _ r₆
  have h8 := (((((h1.trans h2).trans h3).trans (h4.apps (_ :: r₃))).trans h5).trans h6).trans h7
  have h9 := h8.trans ((open_all (rnd L) q n (vw P _)).apps r₇)
  have e : 56 + l + φ 4 + 4 + 10 + 7 + 12 + 35 + k + 1 = 125 + k + l + φ 4 := by omega
  rw [e] at h9
  exact ⟨_, _ :: r₇, h9⟩

/-! ## Runs in which calls are marked.  `true` is a call of the program in the base, `false` one of `pt`. -/

/-- What the induction needs of a notion of run; `c` and `p` stand in the start for the program `T` and for `pt`. -/
structure Sys (T c p : Term) (G : List Bool → Nat → Term → Term → Prop) : Prop where
  hd : ∀ {n t v}, Hd n t v → G [] n t v
  tr : ∀ {l l' n m t v w}, G l n t v → G l' m v w → G (l ++ l') (n + m) t w
  cC : ∀ r, G [true] 0 (on c r) (on T r)
  cP : ∀ r, G [false] 0 (on p r) (on pt r)
section
variable {T c p : Term} {G : List Bool → Nat → Term → Term → Prop}
theorem Sys.to (_ : Sys T c p G) {l l' n m t v} (h : G l n t v) (e : l = l') (e' : n = m) : G l' m t v := e ▸ e' ▸ h
theorem Sys.pre (s : Sys T c p G) {l n m t v w} (h : Hd n t v) (h' : G l m v w) : G l (n + m) t w := s.tr (s.hd h) h'
theorem Sys.unit (s : Sys T c p G) (q i : Term) (r : List Term) : ∃ r', G [false] 128 (on (en ⬝ q ⬝ vw p i) r) (on (q ⬝ vw p i) r') := by
  obtain ⟨r₁, r₂, h1, h2⟩ := at_unit p q i r
  exact ⟨r₂, s.to (s.pre h1 (s.tr (s.cP r₁) (s.hd h2))) rfl rfl⟩
/-- **The units of a pair**: `P` is called once for each, then the same visitor is at `Z`. -/
theorem Sys.walk (s : Sys T c p G) {Z y q : Term} {j : Nat} (h : Pr Z j y q) (i : Term) : ∀ r, ∃ r', G (List.replicate j false) (10 + 345 * j) (on (q ⬝ vw p i) r) (on (Z ⬝ vw p i) r') := by
  induction h with
  | nil Y => intro r; obtain ⟨r', h⟩ := hl_second Y Z (wk (dt p) i) r; exact ⟨r', s.hd h⟩
  | @cons j y q n u _ ih =>
    intro r
    obtain ⟨r₁, h1⟩ := s.unit (ut lu (op (rnd lu) q n) y u) i r
    obtain ⟨r₂, h2⟩ := passes_lu.join p (op (rnd lu) q n) y u i r₁
    obtain ⟨r₃, h3⟩ := ih (_ :: r₂)
    exact ⟨r₃, s.to (s.tr h1 (s.pre (h2.trans ((open_all (rnd lu) q n _).apps r₂)) h3)) rfl (by omega)⟩

/-! ## The whole run -/
/-- The first store: `a` letters, the end letter, the base with the program. -/
def A (c P : Term) (a : Nat) : Term := mus (wr (ce (dt P)) (ba S c)) a
theorem nu_A (c P : Term) : ∀ a, Nu (ba S c) (46 * a + 4) (6 * a + 7) (A c P a)
  | 0 => nu_wr (ce (dt P)) S c
  | a + 1 => by have := nu_mu (nu_A c P a).ln; rwa [show 46 * a + 4 + 46 = 46 * (a + 1) + 4 by omega, show 6 * a + 7 + 6 = 6 * (a + 1) + 7 by omega] at this
/-- The second store: `b` units on `q`. -/
def B (q : Term) : Nat → Term
  | 0 => q
  | b + 1 => en ⬝ B q b
theorem Sys.walkB (s : Sys T c p G) (q i : Term) : ∀ (b : Nat) (r : List Term), ∃ r', G (List.replicate b false) (128 * b) (on (B q b ⬝ vw p i) r) (on (q ⬝ vw p i) r')
  | 0, r => ⟨r, s.hd (.refl _)⟩
  | b + 1, r => by
    obtain ⟨r₁, h1⟩ := s.unit (B q b) i r
    obtain ⟨r₂, h2⟩ := s.walkB q i b r₁
    exact ⟨r₂, s.to (s.tr h1 h2) rfl (by omega)⟩
def Start (c P q : Term) (a b : Nat) : Term := bt ⬝ hl (A c P a) (B q b)
/-- Steps from the loader on a pair with `a` letters after `j` rounds to the call that finds the first store empty. -/
def te : Nat → Nat → Nat
  | 0, j => 134 + pf j 6 + pf j 3
  | a + 1, j => 446 + 156 * a + pf j 6 + pf j 3 + ld j + pf j 4 + te a (j + 1)
theorem te_later : ∀ a j, te a (j + 1) = 78 * (a * a) + 436 * a + 178
  | 0, j => by simp only [te, pf]
  | a + 1, j => by simp only [te, te_later a (j + 1), pf, ld, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
/-- **The transfer**: after `a` rounds, each with one call of the one written program, it is called on a packet that holds a pair whose first side is the EMPTY store and whose second side is `Z` under exactly `a` more units.  `pt` has not been called. -/
theorem Sys.transfer (s : Sys cb c p G) (Z : Term) : ∀ (a j : Nat) {q : Term}, Pr Z j (A c p a) q → ∀ r, ∃ q' n x r', Pr Z (j + a) (A c p 0) q' ∧
    G (List.replicate a true) (te a j) (on (bt ⬝ q) r) (on c (pq q' n :: x :: r'))
  | 0, j, q, h, r => by
    obtain ⟨n, x, r₁, h1⟩ := fetch (nu_A c p 0) h.side r
    exact ⟨q, n, x, r₁, h, s.to (s.hd h1) rfl (by simp only [te]; omega)⟩
  | a + 1, j, q, h, r => by
    obtain ⟨n, x, r₁, h1⟩ := fetch (nu_A c p (a + 1)) h.side r
    obtain ⟨q', r₂, hq, h2⟩ := round (nu_A c p a).ln h n x r₁
    obtain ⟨q'', n', x', r₃, hq', h3⟩ := s.transfer Z a (j + 1) hq r₂
    exact ⟨q'', n', x', r₃, by rwa [show j + (a + 1) = j + 1 + a by omega], s.to (s.pre h1 (s.tr (s.cC _) (s.pre h2 h3))) rfl (by simp only [te]; omega)⟩
/-- The same up to any call: after `i` rounds, with `k` letters left. -/
theorem Sys.to_call (s : Sys cb c p G) (Z : Term) (k : Nat) : ∀ (i j : Nat) {q : Term}, Pr Z j (A c p (k + i)) q → ∀ r, ∃ m q' n x r', Pr Z (j + i) (A c p k) q' ∧
    G (List.replicate i true) m (on (bt ⬝ q) r) (on c (pq q' n :: x :: r'))
  | 0, j, q, h, r => by
    obtain ⟨n, x, r₁, h1⟩ := fetch (nu_A c p k) h.side r
    exact ⟨_, q, n, x, r₁, h, s.hd h1⟩
  | i + 1, j, q, h, r => by
    obtain ⟨n, x, r₁, h1⟩ := fetch (nu_A c p (k + i + 1)) h.side r
    obtain ⟨q', r₂, hq, h2⟩ := round (nu_A c p (k + i)).ln h n x r₁
    obtain ⟨m, q'', n', x', r₃, hq', h3⟩ := s.to_call Z k i (j + 1) hq r₂
    exact ⟨_, q'', n', x', r₃, by rwa [show j + (i + 1) = j + 1 + i by omega], s.pre h1 (s.tr (s.cC _) (s.pre h2 h3))⟩
/-- All calls in order: first those of the program in the base, then those of `pt`. -/
def word (a b : Nat) : List Bool := List.replicate (a + 1) true ++ List.replicate (a + b) false
def steps (a b : Nat) : Nat := 501 + 781 * a + 78 * (a * a) + 128 * b
theorem rep_true (a : Nat) (l : List Bool) : List.replicate a true ++ ([true] ++ l) = List.replicate (a + 1) true ++ l := by
  rw [← List.append_assoc, ← List.replicate_succ']
theorem Sys.run (s : Sys cb c p G) (q : Term) (a b : Nat) (r : List Term) : ∃ i r', G (word a b) (steps a b) (on (Start c p q a b) r) (on (q ⬝ vw p i) r') := by
  obtain ⟨q', n, x, r₁, hq, h1⟩ := s.transfer (B q b) a 0 (.nil _) r
  obtain ⟨i, r₂, h2⟩ := finish passes_lu hq.side n x r₁
  obtain ⟨r₃, h3⟩ := s.walk hq i r₂
  obtain ⟨r₄, h4⟩ := s.walkB q i b r₃
  refine ⟨i, r₄, s.to (s.tr h1 (s.tr (s.cC _) (s.pre h2 (s.tr h3 h4)))) ?_ ?_⟩
  · rw [rep_true, Nat.zero_add, List.replicate_append_replicate]; rfl
  · cases a with
    | zero => simp only [te, ld, pf, steps]; omega
    | succ a => simp only [te, te_later, ld, pf, steps, Nat.zero_add, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
end

/-! ## The results -/
theorem sys_pure : Sys cb cb pt (fun _ n t v => Hd n t v) := ⟨id, .trans, fun _ => .refl _, fun _ => .refl _⟩
/-- **THE LOOP**: the closed start comes to `q`, for all `a`, `b`, `q`. -/
theorem loop (q : Term) (a b : Nat) (r : List Term) : ∃ i r', Hd (steps a b) (on (Start cb pt q a b) r) (on (q ⬝ vw pt i) r') := sys_pure.run q a b r

/-- A run from a start with the mark `K` for the program `T` in the base and the mark `I` for `pt`; a mark at the head is replaced by its text, and the calls are written down in order. -/
inductive Tr (T : Term) : List Bool → Nat → Term → Term → Prop
  | hd {n t v} : Hd n t v → Tr T [] n t v
  | cC {l n m t r w} : Hd n t (on K r) → Tr T l m (on T r) w → Tr T (true :: l) (n + m) t w
  | cP {l n m t r w} : Hd n t (on I r) → Tr T l m (on pt r) w → Tr T (false :: l) (n + m) t w
theorem Tr.pre {T l n m t v w} (h : Hd n t v) (h' : Tr T l m v w) : Tr T l (n + m) t w := by
  cases h' with
  | hd h1 => exact .hd (h.trans h1)
  | cC h1 h2 => rw [← Nat.add_assoc]; exact .cC (h.trans h1) h2
  | cP h1 h2 => rw [← Nat.add_assoc]; exact .cP (h.trans h1) h2
theorem Tr.trans {T l n t v} (h : Tr T l n t v) : ∀ {l' m w}, Tr T l' m v w → Tr T (l ++ l') (n + m) t w := by
  induction h with
  | hd h => exact fun h' => h'.pre h
  | cC h1 _ ih => intro l' m w h'; rw [Nat.add_assoc]; exact .cC h1 (ih h')
  | cP h1 _ ih => intro l' m w h'; rw [Nat.add_assoc]; exact .cP h1 (ih h')
theorem sys_marks (T : Term) : Sys T K I (Tr T) := ⟨.hd, fun h h' => h.trans h', fun _ => .cC (n := 0) (m := 0) (.refl _) (.hd (.refl _)), fun _ => .cP (n := 0) (m := 0) (.refl _) (.hd (.refl _))⟩
/-- **THE COUNT AND THE ORDER, IN ONE RUN**: up to the first arrival at `q`, the one written program is called `a + 1` times, then the marked copy of `pt` exactly `a + b` times.  It is the run of `loop` (`same_run`).  If `q` runs on, there may be more calls after that (`more`). -/
theorem calls (q : Term) (a b : Nat) : ∃ i r', Tr cb (word a b) (steps a b) (Start K I q a b) (on (q ⬝ vw I i) r') := (sys_marks cb).run q a b []
/-- **Every call of the program**: call `i + 1` is on a packet that holds a pair `q'`, with `k` of the `k + i` letters on the first side and the second side under `i` units; before it there are `i` calls of the program and none of `pt`. -/
theorem at_call (q : Term) (k i b : Nat) : ∃ m q' n x r', Pr (B q b) i (A K I k) q' ∧ Tr cb (List.replicate i true) m (Start K I q (k + i) b) (on K (pq q' n :: x :: r')) := by
  obtain ⟨m, q', n, x, r', h, h'⟩ := (sys_marks cb).to_call (B q b) k i 0 (.nil _) []
  exact ⟨m, q', n, x, r', by rwa [Nat.zero_add] at h, h'⟩
/-- **The moment when the first store is empty**: call `a + 1` of the program; `pt` not yet called; the packet holds a pair `q'` with the empty store and the second side under `a` units. -/
theorem at_empty (q : Term) (a b : Nat) : ∃ q' n x r', Pr (B q b) a (A K I 0) q' ∧ Tr cb (List.replicate a true) (te a 0) (Start K I q a b) (on K (pq q' n :: x :: r')) := by
  obtain ⟨q', n, x, r', h, h'⟩ := (sys_marks cb).transfer (B q b) a 0 (.nil _) []
  exact ⟨q', n, x, r', by rwa [Nat.zero_add] at h, h'⟩
/-- **What `a + b` units mean**: the visitor started on that pair ALONE, outside the run and with any `i`, calls `pt` exactly `a + b` times and is then at `q`. -/
theorem units {q q' y : Term} {a b : Nat} (h : Pr (B q b) a y q') (i : Term) (r : List Term) : ∃ n r', Tr cb (List.replicate (a + b) false) n (on (q' ⬝ vw I i) r) (on (q ⬝ vw I i) r') := by
  obtain ⟨r₁, h1⟩ := (sys_marks cb).walk h i r
  obtain ⟨r₂, h2⟩ := (sys_marks cb).walkB q i b r₁
  exact ⟨_, r₂, by rw [← List.replicate_append_replicate]; exact h1.trans h2⟩

/-! ### No other calls: the marked run is determined -/
/-- The head is one of the two marks: none, the program, `pt`. -/
def hdm : Term → Option Bool
  | .K => some true
  | .I => some false
  | .app f _ => hdm f
  | .S => none
theorem hdm_on : ∀ (r : List Term) (t : Term), hdm (on t r) = hdm t
  | [], _ => rfl
  | x :: r, t => hdm_on r (t ⬝ x)
theorem hdm_S : ∀ {t : Term} {m : Bool}, hdm t = some m → hdS t = false
  | .K, _, _ => rfl
  | .I, _, _ => rfl
  | .app f _, _, h => hdm_S (t := f) h
theorem on_inj {d : Term} (hd : ∀ f x, d ≠ f ⬝ x) : ∀ (r r' : List Term), on d r = on d r' → r = r' := by
  have key : ∀ (r r' : List Term), on d r.reverse = on d r'.reverse → r = r' := by
    intro r
    induction r with
    | nil =>
      intro r' h
      cases r' with
      | nil => rfl
      | cons x l => simp only [List.reverse_nil, List.reverse_cons, SteeredLoop.on, List.foldl_append, List.foldl_cons, List.foldl_nil] at h; exact (hd _ _ h).elim
    | cons y k ih =>
      intro r' h
      cases r' with
      | nil => simp only [List.reverse_nil, List.reverse_cons, SteeredLoop.on, List.foldl_append, List.foldl_cons, List.foldl_nil] at h; exact (hd _ _ h.symm).elim
      | cons x l =>
        simp only [List.reverse_cons, SteeredLoop.on, List.foldl_append, List.foldl_cons, List.foldl_nil, Term.app.injEq] at h
        rw [ih l h.1, h.2]
  intro r r' h
  have := key r.reverse r'.reverse (by rwa [List.reverse_reverse, List.reverse_reverse])
  exact List.reverse_inj.mp this
/-- **The word of calls is determined by the start**: of two marked runs from the same term, the calls of one begin with the calls of the other. -/
theorem Tr.only {T l n t v} (h : Tr T l n t v) : ∀ {l' n' v'}, Tr T l' n' t v' → l' <+: l ∨ l <+: l' := by
  induction h with
  | hd h => exact fun _ => .inr List.nil_prefix
  | cC h1 _ ih =>
    intro l' n' v' h'
    cases h' with
    | hd => exact .inl List.nil_prefix
    | cC e1 e2 =>
      have hk := fun r : List Term => hdm_S ((hdm_on r K).trans rfl)
      obtain rfl := Nat.le_antisymm (hd_le h1 e1 (hk _)) (hd_le e1 h1 (hk _))
      obtain rfl := on_inj (d := K) (fun _ _ h => nomatch h) _ _ (hd_same h1 e1)
      exact (ih e2).imp (List.cons_prefix_cons.mpr ⟨rfl, ·⟩) (List.cons_prefix_cons.mpr ⟨rfl, ·⟩)
    | cP e1 e2 =>
      obtain rfl := Nat.le_antisymm (hd_le h1 e1 (hdm_S ((hdm_on _ I).trans rfl))) (hd_le e1 h1 (hdm_S ((hdm_on _ K).trans rfl)))
      have := congrArg hdm (hd_same h1 e1); rw [hdm_on, hdm_on] at this; cases this
  | cP h1 _ ih =>
    intro l' n' v' h'
    cases h' with
    | hd => exact .inl List.nil_prefix
    | cP e1 e2 =>
      have hk := fun r : List Term => hdm_S ((hdm_on r I).trans rfl)
      obtain rfl := Nat.le_antisymm (hd_le h1 e1 (hk _)) (hd_le e1 h1 (hk _))
      obtain rfl := on_inj (d := I) (fun _ _ h => nomatch h) _ _ (hd_same h1 e1)
      exact (ih e2).imp (List.cons_prefix_cons.mpr ⟨rfl, ·⟩) (List.cons_prefix_cons.mpr ⟨rfl, ·⟩)
    | cC e1 e2 =>
      obtain rfl := Nat.le_antisymm (hd_le h1 e1 (hdm_S ((hdm_on _ K).trans rfl))) (hd_le e1 h1 (hdm_S ((hdm_on _ I).trans rfl)))
      have := congrArg hdm (hd_same h1 e1); rw [hdm_on, hdm_on] at this; cases this
theorem before {T l n t v} (h : Tr T l n t v) : ∀ {l' n' v'}, Tr T l' n' t v' → n' < n → l' <+: l := by
  induction h with
  | hd h =>
    intro l' n' v' h' hn
    cases h' with
    | hd => exact List.nil_prefix
    | cC e _ => have := hd_le h e (hdm_S ((hdm_on _ K).trans rfl)); omega
    | cP e _ => have := hd_le h e (hdm_S ((hdm_on _ I).trans rfl)); omega
  | cC h1 _ ih =>
    intro l' n' v' h' hn
    cases h' with
    | hd => exact List.nil_prefix
    | cC e1 e2 =>
      obtain rfl := Nat.le_antisymm (hd_le h1 e1 (hdm_S ((hdm_on _ K).trans rfl))) (hd_le e1 h1 (hdm_S ((hdm_on _ K).trans rfl)))
      obtain rfl := on_inj (d := K) (fun _ _ h => nomatch h) _ _ (hd_same h1 e1)
      exact List.cons_prefix_cons.mpr ⟨rfl, ih e2 (by omega)⟩
    | cP e1 e2 =>
      obtain rfl := Nat.le_antisymm (hd_le h1 e1 (hdm_S ((hdm_on _ I).trans rfl))) (hd_le e1 h1 (hdm_S ((hdm_on _ K).trans rfl)))
      have := congrArg hdm (hd_same h1 e1); rw [hdm_on, hdm_on] at this; cases this
  | cP h1 _ ih =>
    intro l' n' v' h' hn
    cases h' with
    | hd => exact List.nil_prefix
    | cP e1 e2 =>
      obtain rfl := Nat.le_antisymm (hd_le h1 e1 (hdm_S ((hdm_on _ I).trans rfl))) (hd_le e1 h1 (hdm_S ((hdm_on _ I).trans rfl)))
      obtain rfl := on_inj (d := I) (fun _ _ h => nomatch h) _ _ (hd_same h1 e1)
      exact List.cons_prefix_cons.mpr ⟨rfl, ih e2 (by omega)⟩
    | cC e1 e2 =>
      obtain rfl := Nat.le_antisymm (hd_le h1 e1 (hdm_S ((hdm_on _ K).trans rfl))) (hd_le e1 h1 (hdm_S ((hdm_on _ I).trans rfl)))
      have := congrArg hdm (hd_same h1 e1); rw [hdm_on, hdm_on] at this; cases this
/-- **No other calls before `q`**: the calls of a marked run that is shorter than the whole one are a beginning of `word a b`, for every `q`. -/
theorem calls_before (q : Term) {a b l n v} (h : Tr cb l n (Start K I q a b) v) (hn : n < steps a b) : l <+: word a b :=
  let ⟨_, _, h'⟩ := calls q a b; before h' h hn
theorem B_en (q : Term) : ∀ b, B (en ⬝ q) b = B q (b + 1)
  | 0 => rfl
  | b + 1 => by show en ⬝ B (en ⬝ q) b = en ⬝ B q (b + 1); rw [B_en q b]
/-- **The counts are up to the first arrival at the exit, not totals.**  The start with the exit `en q` is the start with `b + 1` units on `q`: up to `en q` there are `a + b` calls of `pt`, up to `q` one more, in the same run. -/
theorem more (q : Term) (a b : Nat) : (∃ i r', Tr cb (word a b) (steps a b) (Start K I (en ⬝ q) a b) (on (en ⬝ q ⬝ vw I i) r')) ∧
    ∃ i r', Tr cb (word a (b + 1)) (steps a (b + 1)) (Start K I (en ⬝ q) a b) (on (q ⬝ vw I i) r') := by
  refine ⟨calls _ a b, ?_⟩
  have : Start K I (en ⬝ q) a b = Start K I q a (b + 1) := by unfold Start; rw [B_en]
  rw [this]; exact calls q a (b + 1)

/-! ### The marked run is the run of the closed start -/
theorem er_on (C u : Term) : ∀ (r : List Term) (t : Term), er C u (on t r) = on (er C u t) (r.map (er C u))
  | [], _ => rfl
  | x :: r, t => er_on C u r (t ⬝ x)
theorem cb_pure : PureS cb := closed.1
theorem pt_pure : PureS pt := by repeat constructor
theorem erase {l n t v} (h : Tr cb l n t v) : Hd n (er cb pt t) (er cb pt v) := by
  induction h with
  | hd h => exact er_hd pt h
  | cC h _ ih =>
    have h1 := er_hd (C := cb) pt h
    rw [er_on] at h1 ih; rw [er_pure pt cb_pure] at ih; exact h1.trans ih
  | cP h _ ih =>
    have h1 := er_hd (C := cb) pt h
    rw [er_on] at h1 ih; rw [er_pure pt pt_pure] at ih; exact h1.trans ih
theorem er_A : ∀ a, er cb pt (A K I a) = A cb pt a
  | 0 => rfl
  | a + 1 => by
    show er cb pt (StackTable.mu (A K I a)) = StackTable.mu (A cb pt a)
    rw [← er_A a]; rfl
theorem er_B (q : Term) : ∀ b, er cb pt (B q b) = B (er cb pt q) b
  | 0 => rfl
  | b + 1 => by show en ⬝ er cb pt (B q b) = _; rw [er_B q b]; rfl
theorem er_start (q : Term) (a b : Nat) : er cb pt (Start K I q a b) = Start cb pt (er cb pt q) a b := by
  show bt ⬝ (S ⬝ (T3 ⬝ er cb pt (A K I a)) ⬝ er cb pt (B q b)) = _
  rw [er_A, er_B]; rfl
/-- **THE MARKED RUN IS THE RUN OF THE CLOSED START**: every marked run from the start, whole or partial, is the run of `Start cb pt q a b` with as many steps, if the texts are put for the marks everywhere; `q` is a term over `S`. -/
theorem same_run {q : Term} (hq : PureS q) {a b l n v} (h : Tr cb l n (Start K I q a b) v) : Hd n (Start cb pt q a b) (er cb pt v) := by
  have := erase h; rwa [er_start, er_pure pt hq] at this

theorem count_word (a b : Nat) : (word a b).count true = a + 1 ∧ (word a b).count false = a + b := by
  constructor <;> simp [word, List.count_append, List.count_replicate]

/-! ### The number of calls cannot be larger: one mark at a time, exit inert -/
theorem Run.then {C : Term} {q n t v} (h : Run C q n t v) : ∀ {q' m w}, Run C q' m v w → Run C (q + q') (n + m) t w := by
  induction h with
  | hd h => intro q' m w h'; have := StackTable.pre h h'; rwa [Nat.zero_add]
  | call h hk _ ih => intro q' m w h'; have := Run.call h hk (ih h'); rwa [← Nat.add_assoc, show ∀ a : Nat, a + q' + 1 = a + 1 + q' from fun a => by omega] at this
theorem one {C : Term} (r : List Term) : Run C 1 0 (on K r) (on C r) := .call (n := 0) (m := 0) (.refl _) (ReturnBase.hdK_eq _ K) (by rw [unl_on]; exact .hd (.refl _))
theorem sys_C : Sys cb K pt (fun l n t v => Run cb (l.count true) n t v) := ⟨.hd, fun h h' => by rw [List.count_append]; exact Run.then h h', one, fun _ => .hd (.refl _)⟩
theorem sys_P : Sys cb cb K (fun l n t v => Run pt (l.count false) n t v) := ⟨.hd, fun h h' => by rw [List.count_append]; exact Run.then h h', fun _ => .hd (.refl _), one⟩
theorem calls_C (q : Term) (a b : Nat) : ∃ i r', Run cb (a + 1) (steps a b) (Start K pt q a b) (on (q ⬝ vw pt i) r') := by
  have := sys_C.run q a b []; rwa [(count_word a b).1] at this
theorem calls_P (q : Term) (a b : Nat) : ∃ i r', Run pt (a + b) (steps a b) (Start cb K q a b) (on (q ⬝ vw K i) r') := by
  have := sys_P.run q a b []; rwa [(count_word a b).2] at this
/-- With the inert exit `I` these are all the calls. -/
theorem calls_all (a b : Nat) : (∀ {m n v}, Run cb m n (Start K pt I a b) v → m ≤ a + 1) ∧ ∀ {m n v}, Run pt m n (Start cb K I a b) v → m ≤ a + b := by
  obtain ⟨i, r, h⟩ := calls_C I a b
  obtain ⟨i', r', h'⟩ := calls_P I a b
  exact ⟨fun k => (h.stuck (ReturnBase.hdS_eq r (I ⬝ vw pt i)) (ReturnBase.hdK_eq r (I ⬝ vw pt i)) k).1, fun k => (h'.stuck (ReturnBase.hdS_eq r' (I ⬝ vw K i')) (ReturnBase.hdK_eq r' (I ⬝ vw K i')) k).1⟩

/-- **The pair determines the number of units, the first side and the literal second side**, for all terms.  So the count belongs to the pair and not to a visitor. -/
theorem pr_unique {Z y q : Term} {j : Nat} (h : Pr Z j y q) : ∀ {Z' y' j'}, Pr Z' j' y' q → j = j' ∧ y = y' ∧ Z = Z' := by
  induction h with
  | nil Y =>
    intro Z' y' j' h'
    generalize e : hl Y Z = t at h'
    cases h' with
    | nil Y' => simp only [hl, Term.app.injEq, true_and] at e; exact ⟨rfl, e.1, e.2⟩
    | cons n u _ => simp [hl, en, T3] at e
  | @cons j y q n u _ ih =>
    intro Z' y' j' h'
    generalize e : en ⬝ ut lu (op (rnd lu) q n) y u = t at h'
    cases h' with
    | nil Y' => simp [hl, en, T3] at e
    | @cons j₁ _ q₁ n₁ u₁ h₁ =>
      simp only [ut, op, FirstReader.re, hl, Term.app.injEq, true_and] at e
      obtain ⟨⟨e1, _⟩, e2, _⟩ := e
      subst e1
      obtain ⟨a, _, c⟩ := ih h₁
      exact ⟨by rw [a], e2, c⟩
/-- **One count**: for the inert bottom `I` the number of units is determined by the term. -/
theorem units_unique {q' y y' : Term} {a b a' b' : Nat} (h : Pr (B I b) a y q') (h' : Pr (B I b') a' y' q') : a + b = a' + b' := by
  have key : ∀ {a b y}, Pr (B I b) a y q' → ∃ n r, Run pt (a + b) n (on (q' ⬝ vw K S) []) (on (I ⬝ vw K S) r) := by
    intro a b y h
    obtain ⟨r₁, h1⟩ := sys_P.walk h S []
    obtain ⟨r₂, h2⟩ := sys_P.walkB I S b r₁
    have h3 := Run.then h1 h2
    rw [List.count_replicate_self, List.count_replicate_self] at h3
    exact ⟨_, r₂, h3⟩
  obtain ⟨n, r, k⟩ := key h
  obtain ⟨n', r', k'⟩ := key h'
  exact Nat.le_antisymm (k'.stuck (ReturnBase.hdS_eq r' (I ⬝ vw K S)) (ReturnBase.hdK_eq r' (I ⬝ vw K S)) k).1 (k.stuck (ReturnBase.hdS_eq r (I ⬝ vw K S)) (ReturnBase.hdK_eq r (I ⬝ vw K S)) k').1

/-! ## The control: rounds that put no unit on -/

/-- The program whose rounds go on with the loader at once. -/
def cn : Term := pgm (rnd bt)
/-- The pairs of these rounds: joins only. -/
inductive Pn (Z : Term) : Nat → Term → Term → Prop
  | nil (Y : Term) : Pn Z 0 Y (hl Y Z)
  | cons {j y q} (n u : Term) : Pn Z j (mu y) q → Pn Z (j + 1) y (ut bt (op (rnd bt) q n) y u)
theorem Pn.side {Z y q : Term} {j : Nat} (h : Pn Z j y q) : ∃ l φ, Side l φ y q := by
  cases h with
  | nil => exact ⟨_, _, side_hl _ Z⟩
  | cons n u _ => exact ⟨_, _, side_ut bt _ _ u⟩
theorem Pn.walk {Z y q : Term} {j : Nat} (h : Pn Z j y q) (P i : Term) : ∀ r, ∃ n r', Hd n (on (q ⬝ vw P i) r) (on (Z ⬝ vw P i) r') := by
  induction h with
  | nil Y => intro r; obtain ⟨r', h⟩ := hl_second Y Z (wk (dt P) i) r; exact ⟨_, r', h⟩
  | @cons j y q n u _ ih =>
    intro r
    obtain ⟨r₁, h1⟩ := passes_bt.join P (op (rnd bt) q n) y u i r
    obtain ⟨m, r₂, h2⟩ := ih (_ :: r₁)
    exact ⟨_, r₂, (h1.trans ((open_all (rnd bt) q n _).apps r₁)).trans h2⟩
theorem no_units (Z : Term) : ∀ (a j : Nat) {q : Term}, Pn Z j (A K I a) q → ∀ r, ∃ m q' n x r', Pn Z (j + a) (A K I 0) q' ∧ Tr cn (List.replicate a true) m (on (bt ⬝ q) r) (on K (pq q' n :: x :: r'))
  | 0, j, q, h, r => by
    obtain ⟨_, _, hs⟩ := h.side
    obtain ⟨n, x, r₁, h1⟩ := fetch (nu_A K I 0) hs r
    exact ⟨_, q, n, x, r₁, h, .hd h1⟩
  | a + 1, j, q, h, r => by
    obtain ⟨_, _, hs⟩ := h.side
    obtain ⟨n, x, r₁, h1⟩ := fetch (nu_A K I (a + 1)) hs r
    obtain ⟨u, r₂, h2⟩ := off (nu_A K I a).ln hs bt n x r₁
    obtain ⟨m, q', n', x', r₃, hq, h3⟩ := no_units Z a (j + 1) (.cons n u h) r₂
    exact ⟨_, q', n', x', r₃, by rwa [show j + (a + 1) = j + 1 + a by omega], .cC h1 (h3.pre h2)⟩
/-- **UNITS ARE COUNTED, NOT ROUNDS**: from the same start with marks, and with `cn` for the program in the base, whose rounds put no unit on, the program is called `a + 1` times and `pt` only `b` times. -/
theorem control (q : Term) (a b : Nat) : ∃ n i r', Tr cn (List.replicate (a + 1) true ++ List.replicate b false) n (Start K I q a b) (on (q ⬝ vw I i) r') := by
  obtain ⟨m, q', n, x, r₁, hq, h1⟩ := no_units (B q b) a 0 (.nil _) []
  obtain ⟨_, _, hs⟩ := hq.side
  obtain ⟨i, r₂, h2⟩ := finish passes_bt hs n x r₁
  obtain ⟨_, r₃, h3⟩ := hq.walk I i r₂
  obtain ⟨r₄, h4⟩ := (sys_marks cn).walkB q i b r₃
  have h5 := h1.trans (((sys_marks cn).cC _).trans ((h4.pre h3).pre h2))
  rw [rep_true] at h5
  exact ⟨_, i, r₄, h5⟩

/-! ## The start is a closed term over `S`, and a program writes the unit -/
theorem B_pure {q : Term} (h : PureS q) : ∀ b, PureS (B q b)
  | 0 => h
  | b + 1 => .app (by repeat constructor) (B_pure h b)
theorem start_pure {q : Term} (h : PureS q) (a b : Nat) : PureS (Start cb pt q a b) := by
  have h1 : PureS (A cb pt a) := ReusedLoop.mus_pure (by repeat constructor) a
  have h2 := B_pure h b
  have h3 : PureS bt := by repeat constructor
  unfold Start hl
  exact .app h3 (.app (.app .S (.app (by repeat constructor) h1)) h2)
theorem B_size (q : Term) : ∀ b, TransferLoop.sz (B q b) = 6 * b + TransferLoop.sz q
  | 0 => by simp [B]
  | b + 1 => by
    have h : TransferLoop.sz en = 6 := rfl
    simp only [B, TransferLoop.sz, B_size q b, h]; omega
/-- **The size of the start**: no program in it depends on `a` or `b`. -/
theorem start_size (q : Term) (a b : Nat) : TransferLoop.sz (Start cb pt q a b) = 188 + 33 * a + 6 * b + TransferLoop.sz q := by
  have h1 : TransferLoop.sz (A cb pt a) = 33 * a + 153 := ReusedLoop.mus_size _ a
  have h2 : TransferLoop.sz bt = 30 := rfl
  simp only [Start, hl, T3, TransferLoop.sz, h1, h2, B_size]; omega
end CounterTransfer
