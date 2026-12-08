import Ski.MuPair
open Term HnfS

/-!
# A reader of the first kind that a program launches: states that chain, and two stores (UNIV-P4-FEEDBACK §155)

Notes: `notes/UNIV-P4-FEEDBACK.md` §153, §155; `notes/checks/univ/fb198_slots.py`.  The readers and the two pops of a pair are a reviewer's; the machine is `W5` of the script; the letters `wr` and `jp` are new here.

**What was believed and is false.**  §153 has a "law of slots": a program cannot launch a reader that calls its *first* argument and still calls its program `Q` on a usable rest at a letter.  It was never proved, and `launch0`, `picks0`, `read0`, `rest` refute it.

* **The reader** (`launch0`, `picks0`, `read0`, `rest`).  `LQ Q h` starts `h` on `v = v0 (PQ Q) h` in 33 steps; `v p q` comes to `p` in 4; at the letter `mu y` of `StackTable` it calls `Q` on a rest of `y` in 75.  `LQ Q` has 30 leaves besides `Q`.
* **Which visitors are handed on** (`Pk`, `Pk.kd`, `Pk.hold`).  If `V p q` comes to `p` in `κ` steps, then the term `hq N u` in a packet and the holder `hl N X` of a read both give `N` the visitor `V` literally, in `5 + κ`.  Readers `S S b`, layers, the bottoms `bt2` and `bt1`, the question `qu` of the table program and the new readers are of this kind.  The readers `vq` of `StateRead` go to the other side of such a holder (`MuPair.second_vq`).
* **The read in full** (`Ms`, `pop`, `pop_empty`).  `Ms` is the class of stacks of `m` letters `mu` under packets, holders and rests.  On `m + 1` letters `LQ Q` calls `Q`, any term, on a stack of `m` letters in the class.  On the empty stack the program of the base is called.
* **Automata with two states** (`call`, `round`, `rounds`, `machine`, `calls`, `calls_all`).  The two launchers `F2` and `FB` are the states.  With the table program of `StackTable` in the base, the launcher of the state `s` comes to the action of `s`, for any two actions.
  With the actions `LQ (Fs (t s))` every letter changes the state by `t`, for each of the four maps `t`.  After the last letter there is one more action, on the empty stack, and then the exit `E`.  The steps are exact (`tm`), and the program in the base is called exactly `m + 2` times: `m + 1` actions and the exit.
  The count is for a labelled run with the atom `I` as exit; `StateCounter.machine_calls` carries it over to every exit.  This machine does not report its state: from both states it comes to the same `E`.
* **A verdict** (`wr`, `jp`, `jump`, `told`, `par_stops`).  `wr k y` writes any code `k` on any `y`, so the rest that a letter gives need not be the stack under it.  The bottom letter `jp t y` is written on a base with the table `t` and gives the rest `y`, here a base with two other programs `X0`, `X1`.
  So the state after `m + 1` changes chooses between two programs; the letter `jp` counts as one.  This takes a second written program, the one with `X0` and `X1`, besides the table in the base of `jp`, and the bottom letter is not equal to the others.  No calls are counted here.
  With `K` and an endless term, the closed start `Par m`, of `287 + 33 m` leaves, stops iff `m` is even; it starts in the state `true`, which makes up for the change at `jp`.  `K` is an inert mark: the run stops when it comes to the head, and no term of `S` alone is shown to stop.  As a set this is nothing new; what is new is that a state decides it.  The exit `E` of the plain base is not used for this, and nothing is shown about what `E` can find out.
* **Each letter with a table of its own** (`wd`, `word_stops`).  A word of letters `jp t₁, jp t₂, …`, each on a base of its own with its own table, runs an automaton with two states whose next state depends on the state **and the letter**.  The word is a given term.  Each letter holds a whole table program; a symbol is not a small code here.
* **Two stores** (`pop_first`, `keptD`, `readD`, `pop_second`, `rest1`, `keptY`).  `hl Y D` holds two stores.  A program of `31` leaves besides `Q` takes a letter off the first, for every `D`; another, of `13`, takes one off the second, for every `Y`.

**What "kept" means.**  `Q` gets two arguments: the popped store and a term around the *old* pair.  From that term the other store is given, literally, to the visitors named in `keptD` and `keptY`, not to every visitor, and only with the right second argument: `S S` in `keptD`, `S (vk P N)` in `keptY`.  No program in this file supplies these arguments.
The two arguments of `Q` are separate.  No run in this file uses both one after the other; `LastingPair` makes one pair of them again.

**What this is not.**  There is no transfer: no program here takes a letter off one store and puts one on the other.  The automata in this file only read; `StateCounter` has actions that write letters `mu`.  For `jp` a table that writes letters would have to contain the tables of those letters, so not its own.
There is no pushdown machine with states, no machine with two stacks, and nothing is said about universality.
-/

namespace FirstReader
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy PushPop
open Launch hiding push_rule read_top decides wd
open TruePop hiding rest_rule
open StackTable (mu fm mu_write tb qu wp pkt ask reply on_one on_empty bt1 FB start1 bottom1 pre)
open MuPair (mus)

/-! ## The readers -/

/-- The common shape of the readers of the first kind. -/
def vb (B : Term) : Term := T3 ⬝ (S ⬝ (S ⬝ (T3 ⬝ S) ⬝ B))
/-- The reader that carries `P`; the stack `h` is its last argument. -/
def v0 (P h : Term) : Term := vb (S ⬝ (S ⬝ S ⬝ P) ⬝ h)
def fin : Term := U (S ⬝ (T3 ⬝ S)) (U S (S ⬝ (T3 ⬝ S) ⬝ T3))
/-- Starts its argument on `v0 P`. -/
def l0 (P : Term) : Term := U (S ⬝ (S ⬝ S ⬝ P)) fin
def PQ (Q : Term) : Term := S ⬝ (S ⬝ (S ⬝ Q)) ⬝ S
/-- The launcher for the program `Q`. -/
def LQ (Q : Term) : Term := l0 (PQ Q)
theorem LQ_size (Q : Term) : TransferLoop.sz (LQ Q) = 30 + TransferLoop.sz Q := by simp only [LQ, l0, PQ, fin, U, T3, TransferLoop.sz]; omega
/-- What holds `y` after a read: `X` is any term. -/
def hl (y X : Term) : Term := S ⬝ (T3 ⬝ y) ⬝ X
/-- The rest that the letter `mu y` gives to a reader `v`. -/
def re (y v u : Term) : Term := hl y (nn u ⬝ (v ⬝ nn u))

theorem launch0 (P h : Term) (r : List Term) : ∃ r', Hd 33 (on (l0 P ⬝ h) r) (on (h ⬝ v0 P h) r') := by
  have h : ∃ l, Hd 33 (l0 P ⬝ h) (on (h ⬝ v0 P h) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **The read**: `Q` gets the rest. -/
theorem read0 (Q h y u : Term) (r : List Term) : ∃ r', Hd 75 (on (v0 (PQ Q) h ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (v0 (PQ Q) h ⬝ nn u))) r)
    (on (Q ⬝ (S ⬝ re y (v0 (PQ Q) h) u ⬝ (S ⬝ (S ⬝ re y (v0 (PQ Q) h) u)))) r') := by
  have h : ∃ l, Hd 75 (v0 (PQ Q) h ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (v0 (PQ Q) h ⬝ nn u))) (on (Q ⬝ (S ⬝ re y (v0 (PQ Q) h) u ⬝ (S ⬝ (S ⬝ re y (v0 (PQ Q) h) u)))) l) :=
    ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- At the base: the program there is called on the visitor of the base; its next argument is the reader on the same visitor. -/
theorem empty0 (P h C u : Term) (r : List Term) : ∃ r', Hd 12 (on (v0 P h ⬝ nn u ⬝ (C ⬝ nn u ⬝ (v0 P h ⬝ nn u))) r) (on (C ⬝ nn u) ((v0 P h ⬝ nn u) :: r')) := by
  have h : ∃ l, Hd 12 (v0 P h ⬝ nn u ⬝ (C ⬝ nn u ⬝ (v0 P h ⬝ nn u))) (on (C ⬝ nn u ⬝ (v0 P h ⬝ nn u)) l) := ⟨[_, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun l h => ⟨l ++ r, over h r⟩
/-- The rest gives a reader `S S b` to `y`, whatever the second part is. -/
theorem rest (y v u a b : Term) (r : List Term) : ∃ r', Hd 8 (on (S ⬝ re y v u ⬝ a ⬝ nn b) r) (on (y ⬝ nn b) r') := by
  have h : ∃ l, Hd 8 (S ⬝ re y v u ⬝ a ⬝ nn b) (on (y ⬝ nn b) l) := ⟨[_, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-! ## Visitors that call their first argument -/

/-- `V p q` comes to `p` in `κ` steps. -/
def Pk (κ : Nat) (V : Term) : Prop := ∀ (p q : Term) (r : List Term), ∃ r', Hd κ (on (V ⬝ p ⬝ q) r) (on p r')
theorem pk_nn (b : Term) : Pk 2 (nn b) := fun p q r => by
  have h : ∃ l, Hd 2 (nn b ⬝ p ⬝ q) (on p l) := ⟨[_, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem pk_ly (k A x : Term) : Pk 4 (ly k A x) := fun p q r => by
  have h : ∃ l, Hd 4 (ly k A x ⬝ p ⬝ q) (on p l) := ⟨[_, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem pk_bt (y : Term) : Pk 8 (bt2 y) := fun p q r => by
  have h : ∃ l, Hd 8 (bt2 y ⬝ p ⬝ q) (on p l) := ⟨[_, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem pk_bt1 (y : Term) : Pk 41 (bt1 y) := fun p q r => by
  have h : ∃ l, Hd 41 (bt1 y ⬝ p ⬝ q) (on p l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem pk_qu (A P : Term) : Pk 3 (qu A P) := fun p q r => by
  have h : ∃ l, Hd 3 (qu A P ⬝ p ⬝ q) (on p l) := ⟨[_, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem pk_vb (B : Term) : Pk 4 (vb B) := fun p q r => by
  have h : ∃ l, Hd 4 (vb B ⬝ p ⬝ q) (on p l) := ⟨[_, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **The reader calls its first argument.** -/
theorem picks0 (P h : Term) : Pk 4 (v0 P h) := pk_vb _
/-- **The term in a packet hands every such visitor on**, so the new readers too. -/
theorem Pk.kd {κ : Nat} {V : Term} (hV : Pk κ V) : Kd (5 + κ) V := fun N u r => by
  have h1 : Hd 4 (hq N u ⬝ V) (V ⬝ (S ⬝ N ⬝ nn u ⬝ V) ⬝ (u ⬝ V ⬝ (S ⬝ N ⬝ nn u ⬝ V))) := .of_runH rfl
  obtain ⟨r₁, h2⟩ := hV (S ⬝ N ⬝ nn u ⬝ V) _ r
  have h3 : Hd 1 (on (S ⬝ N ⬝ nn u ⬝ V) r₁) (on (N ⬝ V) ((nn u ⬝ V) :: r₁)) := (TruePop.rest_rule N (nn u) V).apps r₁
  exact ⟨_, (((h1.apps r).trans h2).trans h3).cast (by omega)⟩
/-- **So does the holder of a read.** -/
theorem Pk.hold {κ : Nat} {V : Term} (hV : Pk κ V) (y X : Term) (r : List Term) : ∃ r', Hd (5 + κ) (on (hl y X ⬝ V) r) (on (y ⬝ V) r') := by
  have h1 : ∃ a, Hd 5 (hl y X ⬝ V) (V ⬝ (y ⬝ V) ⬝ (X ⬝ V) ⬝ a) := ⟨_, .of_runH rfl⟩
  obtain ⟨a, h1⟩ := h1
  obtain ⟨r₁, h2⟩ := hV (y ⬝ V) (X ⬝ V) (a :: r)
  exact ⟨r₁, (h1.apps r).trans h2⟩

/-! ## Stacks of the letter `mu` -/

/-- `Ms b m w f j o N`: `N` is a stack of `m` letters `mu` on `b`, under wrappers: `j` of them are terms in packets or holders, and `o` are rests `S N n`. -/
inductive Ms (b : Term) : Nat → Nat → Nat → Nat → Nat → Term → Prop
  | base : Ms b 0 0 0 0 0 b
  | push {m w f j o N} : Ms b m w f j o N → Ms b (m + 1) (w + 9 * j + o + 46) (f + 6) 0 0 (mu N)
  | pack (u : Term) {m w f j o N} : Ms b m w f j o N → Ms b m w f (j + 1) o (hq N u)
  | hold (X : Term) {m w f j o N} : Ms b m w f j o N → Ms b m w f (j + 1) o (hl N X)
  | rest (n : Term) {m w f j o N} : Ms b m w f j o N → Ms b m w f j (o + 1) (S ⬝ N ⬝ n)
theorem ms_mus (b : Term) : ∀ m, Ms b m (46 * m) (6 * m) 0 0 (mus b m)
  | 0 => .base
  | m + 1 => .push (ms_mus b m)
theorem Ms.count {b N : Term} {m w f j o : Nat} (h : Ms b m w f j o N) : f = 6 * m ∧ 46 * m ≤ w := by
  induction h with
  | base => exact ⟨rfl, Nat.le_refl _⟩
  | push _ ih => exact ⟨by omega, by omega⟩
  | pack _ _ ih => exact ih
  | hold _ _ ih => exact ih
  | rest _ _ ih => exact ih
/-- **A stack on a visitor** that calls its first argument. -/
theorem Ms.visit {b N : Term} {m w f j o : Nat} (h : Ms b m w f j o N) : ∀ {κ : Nat} {V : Term}, Pk κ V → ∀ r, ∃ G r',
    Falls f G V ∧ Hd (w + (5 + κ) * j + o) (on (N ⬝ V) r) (on (b ⬝ G) r') := by
  induction h with
  | base => exact fun _ r => ⟨_, r, .refl _, (Hd.refl _).cast (by rw [Nat.mul_zero])⟩
  | push _ ih =>
    intro κ V _ r
    obtain ⟨q, r₁, h1⟩ := mu_write _ V r
    obtain ⟨G, r', hG, h2⟩ := ih (pk_ly _ _ _) r₁
    exact ⟨G, r', hG.trans (fall_ly _ V _), (h1.trans h2).cast (by rw [Nat.mul_zero]; omega)⟩
  | pack u _ ih =>
    intro κ V hV r
    obtain ⟨r₁, h1⟩ := hV.kd _ u r
    obtain ⟨G, r', hG, h2⟩ := ih hV r₁
    exact ⟨G, r', hG, (h1.trans h2).cast (by rw [Nat.mul_succ]; omega)⟩
  | hold X _ ih =>
    intro κ V hV r
    obtain ⟨r₁, h1⟩ := hV.hold _ X r
    obtain ⟨G, r', hG, h2⟩ := ih hV r₁
    exact ⟨G, r', hG, (h1.trans h2).cast (by rw [Nat.mul_succ]; omega)⟩
  | rest n _ ih =>
    intro κ V hV r
    obtain ⟨G, r', hG, h2⟩ := ih hV ((n ⬝ V) :: r)
    exact ⟨G, r', hG, (((TruePop.rest_rule _ n V).apps r).trans h2).cast (by omega)⟩
/-- Without letters the visitor comes to `b` literally. -/
theorem Ms.bare {b N : Term} {m w f j o : Nat} (h : Ms b m w f j o N) : m = 0 → w = 0 ∧ f = 0 ∧ ∀ {κ : Nat} {V : Term}, Pk κ V → ∀ r, ∃ r',
    Hd ((5 + κ) * j + o) (on (N ⬝ V) r) (on (b ⬝ V) r') := by
  induction h with
  | base => exact fun _ => ⟨rfl, rfl, fun _ r => ⟨r, (Hd.refl _).cast (by rw [Nat.mul_zero])⟩⟩
  | push => exact fun h => nomatch h
  | pack u _ ih =>
    intro hm
    obtain ⟨e1, e2, h3⟩ := ih hm
    refine ⟨e1, e2, fun {κ V} hV r => ?_⟩
    obtain ⟨r₁, h1⟩ := hV.kd _ u r
    obtain ⟨r', h2⟩ := h3 hV r₁
    exact ⟨r', (h1.trans h2).cast (by rw [Nat.mul_succ]; omega)⟩
  | hold X _ ih =>
    intro hm
    obtain ⟨e1, e2, h3⟩ := ih hm
    refine ⟨e1, e2, fun {κ V} hV r => ?_⟩
    obtain ⟨r₁, h1⟩ := hV.hold _ X r
    obtain ⟨r', h2⟩ := h3 hV r₁
    exact ⟨r', (h1.trans h2).cast (by rw [Nat.mul_succ]; omega)⟩
  | rest n _ ih =>
    intro hm
    obtain ⟨e1, e2, h3⟩ := ih hm
    refine ⟨e1, e2, fun {κ V} hV r => ?_⟩
    obtain ⟨r', h2⟩ := h3 hV ((n ⬝ V) :: r)
    exact ⟨r', (((TruePop.rest_rule _ n V).apps r).trans h2).cast (by omega)⟩
/-- Down to the base and back to the visitor.  `b` may be a base or a number on it. -/
theorem Ms.trip {e C b N V : Term} {m w f j o wb fb κ : Nat} (hb : Nu (ba e C) wb fb b) (h : Ms b m w f j o N) (hV : Pk κ V) (r : List Term) : ∃ G x r',
    Hd (10 + (w + f + (wb + fb)) + (5 + κ) * j + o) (on (N ⬝ V) r) (on (V ⬝ nn (J C ⬝ G)) (x :: r')) := by
  obtain ⟨G, r₁, hG, h1⟩ := h.visit hV r
  obtain ⟨G', r₂, hG', h2⟩ := hb G r₁
  obtain ⟨r₃, h3⟩ := base_rule e C G' r₂
  obtain ⟨x, r₄, h4⟩ := (hG'.trans hG) (J C ⬝ G') _ r₃
  exact ⟨G', x, r₄, (((h1.trans h2).trans h3).trans h4).cast (by omega)⟩

/-! ## The read in full -/

/-- The reader on a stack with a letter. -/
theorem Ms.top {e C b N : Term} {k w f j o wb fb : Nat} (hb : Nu (ba e C) wb fb b) (h : Ms b k w f j o N) : ∀ {m}, k = m + 1 → ∃ y w' f' j' o',
    Ms b m w' f' j' o' y ∧ w = w' + 9 * j' + o' + 46 ∧ f = f' + 6 ∧
    ∀ Q H r, ∃ X a r', Hd (85 + (w + f + (wb + fb)) + 9 * j + o) (on (N ⬝ v0 (PQ Q) H) r) (on (Q ⬝ (S ⬝ hl y X ⬝ a)) r') := by
  induction h with
  | base => exact fun h => nomatch h
  | @push k w f j o y hy _ =>
    intro m hm
    cases hm
    refine ⟨y, w, f, j, o, hy, rfl, rfl, fun Q H r => ?_⟩
    obtain ⟨q, r₁, h1⟩ := mu_write y (v0 (PQ Q) H) r
    obtain ⟨G, x, r₂, h2⟩ := hy.trip hb (pk_ly (fm y) (v0 (PQ Q) H) q) r₁
    obtain ⟨x1, x2, h3⟩ := ly_rule (fm y) (v0 (PQ Q) H) q (J C ⬝ G)
    obtain ⟨r', h4⟩ := read0 Q H y (J C ⬝ G) (x1 :: x2 :: x :: r₂)
    exact ⟨_, _, r', (((h1.trans h2).trans (h3.apps (x :: r₂))).trans h4).cast (by omega)⟩
  | pack u _ ih =>
    intro m hm
    obtain ⟨y, w', f', j', o', h1, h2, h3, h4⟩ := ih hm
    refine ⟨y, w', f', j', o', h1, h2, h3, fun Q H r => ?_⟩
    obtain ⟨r₁, h5⟩ := (picks0 (PQ Q) H).kd _ u r
    obtain ⟨X, a, r', h6⟩ := h4 Q H r₁
    exact ⟨X, a, r', (h5.trans h6).cast (by omega)⟩
  | hold X _ ih =>
    intro m hm
    obtain ⟨y, w', f', j', o', h1, h2, h3, h4⟩ := ih hm
    refine ⟨y, w', f', j', o', h1, h2, h3, fun Q H r => ?_⟩
    obtain ⟨r₁, h5⟩ := (picks0 (PQ Q) H).hold _ X r
    obtain ⟨X', a, r', h6⟩ := h4 Q H r₁
    exact ⟨X', a, r', (h5.trans h6).cast (by omega)⟩
  | rest n _ ih =>
    intro m hm
    obtain ⟨y, w', f', j', o', h1, h2, h3, h4⟩ := ih hm
    refine ⟨y, w', f', j', o', h1, h2, h3, fun Q H r => ?_⟩
    obtain ⟨X, a, r', h6⟩ := h4 Q H ((n ⬝ v0 (PQ Q) H) :: r)
    exact ⟨X, a, r', (((TruePop.rest_rule _ n _).apps r).trans h6).cast (by omega)⟩
/-- **POP WITH A STATE, for a reader that packets hand on**: `LQ Q` takes a letter off and calls `Q`, any term, on a stack with one letter less, again in the class. -/
theorem pop {e C b N : Term} {m w f j o wb fb : Nat} (hb : Nu (ba e C) wb fb b) (h : Ms b (m + 1) w f j o N) : ∃ w' f' j' o',
    w = w' + 9 * j' + o' + 46 ∧ f = f' + 6 ∧ ∀ Q r, ∃ N' r', Ms b m w' f' (j' + 1) (o' + 1) N' ∧
      Hd (118 + (w + f + (wb + fb)) + 9 * j + o) (on (LQ Q ⬝ N) r) (on (Q ⬝ N') r') := by
  obtain ⟨y, w', f', j', o', hy, e1, e2, h1⟩ := h.top hb rfl
  refine ⟨w', f', j', o', e1, e2, fun Q r => ?_⟩
  obtain ⟨r₁, h2⟩ := launch0 (PQ Q) N r
  obtain ⟨X, a, r', h3⟩ := h1 Q N r₁
  exact ⟨_, r', (hy.hold X).rest a, (h2.trans h3).cast (by omega)⟩
/-- **On the empty stack the program of the base is called.** -/
theorem pop_empty {e C N : Term} {w f j o : Nat} (h : Ms (ba e C) 0 w f j o N) (P : Term) (r : List Term) : ∃ u r',
    Hd (55 + 9 * j + o) (on (l0 P ⬝ N) r) (on (C ⬝ nn u) ((v0 P N ⬝ nn u) :: r')) := by
  obtain ⟨_, _, h1⟩ := h.bare rfl
  obtain ⟨r₁, h2⟩ := launch0 P N r
  obtain ⟨r₂, h3⟩ := h1 (picks0 P N) r₁
  obtain ⟨r₃, h4⟩ := base_rule e C (v0 P N) r₂
  obtain ⟨r', h5⟩ := empty0 P N C (J C ⬝ v0 P N) r₃
  exact ⟨_, r', (((h2.trans h3).trans h4).trans h5).cast (by omega)⟩

/-! ## The state goes through the program of the base -/

/-- The launcher of a state. -/
def Fs (s : Bool) : Term := if s then FB else F2
/-- **The state reports to the base**: the program there, any term `C`, gets the packet of the state. -/
theorem report {e C b N : Term} {m w f j o wb fb : Nat} (hb : Nu (ba e C) wb fb b) (s : Bool) (h : Ms b m w f j o N) (r : List Term) : ∃ u r',
    Hd (if s then 77 + (w + f + (wb + fb)) + 46 * j + o else 48 + (w + f + (wb + fb)) + 13 * j + o) (on (Fs s ⬝ N) r) (on (C ⬝ pkt s N u) r') := by
  cases s with
  | false =>
    obtain ⟨r₁, h1⟩ := Launch.start N r
    obtain ⟨G, x, r₂, h2⟩ := h.trip hb (pk_bt N) r₁
    obtain ⟨r', h3⟩ := bottom N C G (x :: r₂)
    exact ⟨_, _ :: r', ((h1.trans h2).trans h3).cast (by simp only [Bool.false_eq_true, if_false]; omega)⟩
  | true =>
    obtain ⟨r₁, h1⟩ := start1 N r
    obtain ⟨G, x, r₂, h2⟩ := h.trip hb (pk_bt1 N) r₁
    obtain ⟨r', h3⟩ := bottom1 N C G (x :: r₂)
    exact ⟨_, r', ((h1.trans h2).trans h3).cast (by simp only [if_true]; omega)⟩
/-- **The program answers** with the action of the state, on the same stack under two wrappers. -/
theorem answer {e C b N : Term} {m w f j o wb fb : Nat} (hb : Nu (ba e C) wb fb b) (A0 A1 E : Term) (s : Bool) (h : Ms b m w f j o N) (u : Term) (r : List Term) : ∃ h' r',
    Ms b m w f (j + 1) (o + 1) h' ∧
    Hd (if s then 69 else 43 + (w + f + (wb + fb)) + 8 * j + o) (on (tb A0 A1 E ⬝ pkt s N u) r) (on ((if s then A1 else A0) ⬝ h') r') := by
  cases s with
  | false =>
    obtain ⟨r₁, h1⟩ := ask A0 A1 E N u r
    obtain ⟨G, x, r₂, h2⟩ := h.trip hb (pk_qu A0 (pk2 N u)) r₁
    obtain ⟨r', h3⟩ := reply A0 N u (J C ⬝ G) (x :: r₂)
    exact ⟨_, r', (h.pack u).rest _, ((h1.trans h2).trans h3).cast (by simp only [Bool.false_eq_true, if_false]; omega)⟩
  | true =>
    obtain ⟨x, r', h1⟩ := on_one A0 A1 E N u r
    exact ⟨_, r', (h.pack u).rest x, h1⟩
/-- The steps of a call; `d` counts the way to the base and back. -/
def cl (s : Bool) (d j o : Nat) : Nat := if s then 146 + d + 46 * j + o else 91 + 2 * d + 21 * j + 2 * o
/-- **A call**: for any programs `A0`, `A1`, `E` the launcher of the state `s` comes to the action of `s`. -/
theorem call {e A0 A1 E b N : Term} {m w f j o wb fb : Nat} (hb : Nu (ba e (tb A0 A1 E)) wb fb b) (s : Bool) (h : Ms b m w f j o N) (r : List Term) : ∃ h' r',
    Ms b m w f (j + 1) (o + 1) h' ∧ Hd (cl s (w + f + (wb + fb)) j o) (on (Fs s ⬝ N) r) (on ((if s then A1 else A0) ⬝ h') r') := by
  obtain ⟨u, r₁, h1⟩ := report hb s h r
  obtain ⟨h', r', hh, h2⟩ := answer hb A0 A1 E s h u r₁
  refine ⟨h', r', hh, (h1.trans h2).cast ?_⟩
  cases s <;> simp only [cl, Bool.false_eq_true, if_false, if_true] <;> omega

/-! ## Automata with two states on a stack of one letter -/

/-- The table `t`: in the state `s` a letter is taken off and the next state is `t s`.  `E` is the exit. -/
def ta (t : Bool → Bool) (E : Term) : Term := tb (LQ (Fs (t false))) (LQ (Fs (t true))) E
theorem ta_act (t : Bool → Bool) (s : Bool) : (if s then LQ (Fs (t true)) else LQ (Fs (t false))) = LQ (Fs (t s)) := by cases s <;> rfl
/-- The state after `m` letters. -/
def go (t : Bool → Bool) : Nat → Bool → Bool
  | 0, s => s
  | m + 1, s => go t m (t s)
/-- **One round**: a letter is taken off and the state changes. -/
theorem round {e E b N : Term} {m w f j o wb fb : Nat} {t : Bool → Bool} (hb : Nu (ba e (ta t E)) wb fb b) (s : Bool) (h : Ms b (m + 1) w f j o N) (r : List Term) :
    ∃ w' f' j' o' N' r', w = w' + 9 * j' + o' + 46 ∧ f = f' + 6 ∧ Ms b m w' f' (j' + 1) (o' + 1) N' ∧
      Hd (cl s (w + f + (wb + fb)) j o + (128 + (w + f + (wb + fb)) + 9 * j + o)) (on (Fs s ⬝ N) r) (on (Fs (t s) ⬝ N') r') := by
  obtain ⟨h', r₁, hh, h1⟩ := call hb s h r
  rw [ta_act] at h1
  obtain ⟨w', f', j', o', e1, e2, h2⟩ := pop hb hh
  obtain ⟨N', r', hN, h3⟩ := h2 (Fs (t s)) r₁
  exact ⟨w', f', j', o', N', r', e1, e2, hN, (h1.trans h3).cast (by omega)⟩
/-- **`k` rounds**, on every stack of the class with at least `k` letters. -/
theorem rounds {e E b : Term} {wb fb m : Nat} {t : Bool → Bool} (hb : Nu (ba e (ta t E)) wb fb b) : ∀ (k : Nat) (s : Bool) {w f j o : Nat} {N : Term}, Ms b (m + k) w f j o N → ∀ r,
    ∃ n w' f' j' o' N' r', k ≤ n ∧ Ms b m w' f' j' o' N' ∧ Hd n (on (Fs s ⬝ N) r) (on (Fs (go t k s) ⬝ N') r')
  | 0, _, _, _, _, _, N, h, r => ⟨0, _, _, _, _, N, r, Nat.le_refl _, h, .refl _⟩
  | k + 1, s, _, _, _, _, _, h, r => by
    obtain ⟨_, _, _, _, N₁, r₁, _, _, h1, h2⟩ := round hb s h r
    obtain ⟨n, w', f', j', o', N', r', hn, h3, h4⟩ := rounds hb k (t s) h1 r₁
    exact ⟨_, w', f', j', o', N', r', by omega, h3, h2.trans h4⟩

/-- The steps from `m` letters under `j` and `o` wrappers, if those from no letter are `g`; `c` is the toll of the bottom. -/
def tm (t : Bool → Bool) (c : Nat) (g : Bool → Nat → Nat → Nat) : Nat → Bool → Nat → Nat → Nat
  | 0, s, j, o => g s j o
  | m + 1, s, j, o => cl s (52 * (m + 1) + c) j o + (128 + (52 * (m + 1) + c) + 9 * j + o) + tm t c g m (t s) 1 1
/-- **The exact run from a literal stack**: what the bottom does with the launcher of each state, the whole stack does with that of the state after its letters. -/
theorem runs_to {e E b : Term} {wb fb : Nat} {t : Bool → Bool} (hb : Nu (ba e (ta t E)) wb fb b) {g : Bool → Nat → Nat → Nat} {Z : Bool → Term}
    (hg : ∀ s {j o N}, Ms b 0 0 0 j o N → ∀ r, ∃ a r', Hd (g s j o) (on (Fs s ⬝ N) r) (on (Z s ⬝ a) r')) :
    ∀ (m : Nat) (s : Bool) {j o : Nat} {N : Term}, Ms b m (46 * m) (6 * m) j o N → ∀ r, ∃ a r', Hd (tm t (wb + fb) g m s j o) (on (Fs s ⬝ N) r) (on (Z (go t m s) ⬝ a) r')
  | 0, s, _, _, _, h, r => hg s h r
  | m + 1, s, j, o, N, h, r => by
    obtain ⟨w', f', j', o', N₁, r₁, e1, e2, h1, h2⟩ := round hb s h r
    obtain ⟨e3, e4⟩ := h1.count
    obtain rfl : w' = 46 * m := by omega
    obtain rfl : f' = 6 * m := by omega
    obtain rfl : j' = 0 := by omega
    obtain rfl : o' = 0 := by omega
    obtain ⟨a, r', h3⟩ := runs_to hb hg m (t s) h1 r₁
    exact ⟨a, r', (h2.trans h3).cast (by simp only [tm, show 46 * (m + 1) + 6 * (m + 1) = 52 * (m + 1) by omega])⟩

/-! ## The machine on the plain base -/

/-- The steps on the empty stack, to the exit. -/
def g0 (s : Bool) (j o : Nat) : Nat := cl s 0 j o + (70 + 9 * j + o)
/-- **THE MACHINE WITH TWO STATES**: from the state `s` on `m` letters the run comes to the exit `E`, for every `m`, every table, every `E`, in exactly `tm …` steps.  `rounds` has the states on the way. -/
theorem machine (e E : Term) (t : Bool → Bool) (m : Nat) (s : Bool) (r : List Term) : ∃ a r',
    Hd (tm t 0 g0 m s 0 0) (on (Fs s ⬝ mus (ba e (ta t E)) m) r) (on (E ⬝ a) r') := by
  refine runs_to (Z := fun _ => E) (Nu.zero _) (fun s j o N h r => ?_) m s (ms_mus _ m) r
  obtain ⟨h', r₁, hh, h1⟩ := call (Nu.zero _) s h r
  rw [ta_act] at h1
  obtain ⟨u, r₂, h2⟩ := pop_empty hh _ r₁
  obtain ⟨r', h3⟩ := on_empty _ _ E u (_ :: r₂)
  exact ⟨_, r', ((h1.trans h2).trans h3).cast (by simp only [g0, Nat.zero_add]; omega)⟩
/-- The steps of the simulation, for the states that alternate. -/
theorem machine_steps : (List.range 8).map (fun m => tm not 0 g0 m false 0 0) = [161, 648, 1160, 1907, 2679, 3686, 4718, 5985] := rfl

/-- **The calls of the program in the base**: `m + 1` before the last action, for every table.  The label `K` stands for it, so this is a count in a labelled run. -/
theorem calls (e E : Term) (t : Bool → Bool) : ∀ (m : Nat) (s : Bool) {w f j o : Nat} {N : Term}, Ms (ba e K) m w f j o N → ∀ r, ∃ n w' f' j' o' h' r',
    Ms (ba e K) 0 w' f' j' o' h' ∧ Run (ta t E) (m + 1) n (on (Fs s ⬝ N) r) (on (LQ (Fs (t (go t m s))) ⬝ h') r')
  | m, s, w, f, j, o, N, h, r => by
    obtain ⟨u, r₁, h1⟩ := report (Nu.zero _) s h r
    obtain ⟨h', r₂, hh, h2⟩ := answer (Nu.zero _) (LQ (Fs (t false))) (LQ (Fs (t true))) E s h u r₁
    rw [ta_act] at h2
    match m, hh with
    | 0, hh => exact ⟨_, _, _, _, _, h', r₂, hh, .call h1 (ReturnBase.hdK_eq r₁ _) (by rw [unl_on]; exact .hd h2)⟩
    | m + 1, hh =>
      obtain ⟨_, _, _, _, _, _, h3⟩ := pop (Nu.zero _) hh
      obtain ⟨N', r₃, hN, h4⟩ := h3 (Fs (t s)) r₂
      obtain ⟨n, w', f', j', o', h'', r', h5, h6⟩ := calls e E t m (t s) hN r₃
      exact ⟨_, w', f', j', o', h'', r', h5, .call h1 (ReturnBase.hdK_eq r₁ _) (by rw [unl_on]; exact pre (h2.trans h4) h6)⟩
/-- **Exactly `m + 2` calls in all** in the labelled run: one for each action, `m + 1` of them, and one for the exit, here the inert `I`.  `StateCounter.machine_calls` has the machine with any exit. -/
theorem calls_all (e : Term) (t : Bool → Bool) (m : Nat) (s : Bool) : ∃ n, (∃ v r, Run (ta t I) (m + 2) n (Fs s ⬝ mus (ba e K) m) (on (I ⬝ nn v) r)) ∧
    ∀ {q n' v}, Run (ta t I) q n' (Fs s ⬝ mus (ba e K) m) v → q ≤ m + 2 ∧ n' ≤ n := by
  obtain ⟨_, _, _, _, _, h', r₁, hh, h1⟩ := calls e I t m s (ms_mus _ m) []
  obtain ⟨v, r₂, h2⟩ := pop_empty hh _ r₁
  have h3 := (h1.snoc h2).next (ReturnBase.hdK_eq _ _)
  rw [unl_on] at h3
  obtain ⟨r₃, h4⟩ := on_empty _ _ I v _
  have h5 := h3.snoc h4
  exact ⟨_, ⟨v, r₃, h5⟩, fun h => h5.stuck (ReturnBase.hdS_eq r₃ (I ⬝ nn v)) (ReturnBase.hdK_eq r₃ (I ⬝ nn v)) h⟩

/-! ## A verdict: a letter whose rest is another stack -/

/-- The letter that writes the code `k` on `y`; `k` and `y` are any terms. -/
def wr (k y : Term) : Term := U (J k) (U (S ⬝ S ⬝ S) y)
/-- What it writes on `A`. -/
def lw (k A : Term) : Term := S ⬝ S ⬝ S ⬝ (J k ⬝ A)
theorem wr_rule (k y A : Term) (r : List Term) : ∃ r', Hd 4 (on (wr k y ⬝ A) r) (on (y ⬝ lw k A) r') := by
  have h : ∃ l, Hd 4 (wr k y ⬝ A) (on (y ⬝ lw k A) l) := ⟨[_, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem lw_rule (k A u : Term) : ∃ a b, Hd 7 (lw k A ⬝ nn u) (A ⬝ nn u ⬝ (k ⬝ nn u ⬝ (A ⬝ nn u)) ⬝ a ⬝ b) := ⟨_, _, .of_runH rfl⟩
theorem fall_lw (k A : Term) : Falls 7 (lw k A) A := fun u w r =>
  let ⟨a, b, h⟩ := lw_rule k A u
  ⟨_, a :: b :: w :: r, h.apps (w :: r)⟩
/-- The letter on a base. -/
theorem nu_wr (k e C : Term) : Nu (ba e C) 4 7 (wr k (ba e C)) := fun A r =>
  let ⟨r', h⟩ := wr_rule k (ba e C) A r
  ⟨lw k A, r', fall_lw k A, h⟩
/-- The letter that goes to the base of the table `t` and is read as the letter `mu y`. -/
def jp (t : Bool → Bool) (y : Term) : Term := wr (fm y) (ba S (ta t S))
theorem jp_size (t : Bool → Bool) (y : Term) : TransferLoop.sz (jp t y) = 128 + TransferLoop.sz (Fs (t false)) + TransferLoop.sz (Fs (t true)) + TransferLoop.sz y := by
  simp only [jp, wr, ba, ta, StackTable.tb_size, LQ_size, fm, J, U, T3, TransferLoop.sz]; omega
/-- **The read of this letter**: the state changes by `t`, and the next launcher gets a stack without letters on `y`, any term. -/
theorem jump (t : Bool → Bool) (y : Term) (s : Bool) {j o : Nat} {N : Term} (h : Ms (jp t y) 0 0 0 j o N) (r : List Term) : ∃ N' r',
    Ms y 0 0 0 1 1 N' ∧ Hd (cl s 11 j o + (139 + 9 * j + o)) (on (Fs s ⬝ N) r) (on (Fs (t s) ⬝ N') r') := by
  obtain ⟨h', r₁, hh, h1⟩ := call (nu_wr (fm y) S (ta t S)) s h r
  rw [ta_act] at h1
  obtain ⟨r₂, h2⟩ := launch0 (PQ (Fs (t s))) h' r₁
  obtain ⟨_, _, h3⟩ := hh.bare rfl
  obtain ⟨r₃, h3⟩ := h3 (picks0 (PQ (Fs (t s))) h') r₂
  obtain ⟨r₄, h4⟩ := wr_rule (fm y) (ba S (ta t S)) (v0 (PQ (Fs (t s))) h') r₃
  obtain ⟨r₅, h5⟩ := base_rule S (ta t S) (lw (fm y) (v0 (PQ (Fs (t s))) h')) r₄
  obtain ⟨a, b, h6⟩ := lw_rule (fm y) (v0 (PQ (Fs (t s))) h') (J (ta t S) ⬝ lw (fm y) (v0 (PQ (Fs (t s))) h'))
  obtain ⟨r', h7⟩ := read0 (Fs (t s)) h' y (J (ta t S) ⬝ lw (fm y) (v0 (PQ (Fs (t s))) h')) (a :: b :: _ :: r₅)
  have h8 := (((((h1.trans h2).trans h3).trans h4).trans h5).trans (h6.apps (_ :: r₅))).trans h7
  refine ⟨_, r', (Ms.base.hold _).rest _, h8.cast ?_⟩
  show cl s 11 j o + 33 + _ + 4 + 10 + 7 + 75 = _
  omega

/-- The base that calls `X0` in the state `false` and `X1` in the state `true`. -/
def ends (X0 X1 : Term) : Term := ba S (tb X0 X1 S)
theorem ends_run (X0 X1 : Term) (s : Bool) {j o : Nat} {N : Term} (h : Ms (ends X0 X1) 0 0 0 j o N) (r : List Term) : ∃ a r',
    Hd (cl s 0 j o) (on (Fs s ⬝ N) r) (on ((if s then X1 else X0) ⬝ a) r') :=
  let ⟨h', r', _, h1⟩ := call (Nu.zero _) s h r
  ⟨h', r', h1⟩
/-- The steps from the letter `jp` to the verdict. -/
def gv (t : Bool → Bool) (s : Bool) (j o : Nat) : Nat := cl s 11 j o + (139 + 9 * j + o) + cl (t s) 0 1 1
/-- The automaton `t` from the state `s` on `m` letters `mu`, with the programs `X0` and `X1` for the two last states. -/
def Aut (t : Bool → Bool) (X0 X1 : Term) (s : Bool) (m : Nat) : Term := Fs s ⬝ mus (jp t (ends X0 X1)) m
/-- **The last state is told**: the run comes to `X0` or `X1` by the state after `m + 1` changes, for any two programs, in exactly `tm …` steps. -/
theorem told (t : Bool → Bool) (X0 X1 : Term) (s : Bool) (m : Nat) : ∃ a r, Hd (tm t 11 (gv t) m s 0 0) (Aut t X0 X1 s m) (on ((if t (go t m s) then X1 else X0) ⬝ a) r) :=
  runs_to (Z := fun s => if t s then X1 else X0) (nu_wr (fm (ends X0 X1)) S (ta t S)) (fun s j o N h r => by
    obtain ⟨N', r₁, h1, h2⟩ := jump t _ s h r
    obtain ⟨a, r', h3⟩ := ends_run X0 X1 (t s) h1 r₁
    exact ⟨a, r', h2.trans h3⟩) m s (ms_mus _ m) []

/-- The steps for the parity, for the first lengths. -/
theorem told_steps : (List.range 6).map (fun m => tm not 11 (gv not) m true 0 0) = [410, 878, 1412, 2140, 2934, 3922] := rfl
/-- What stops in `K` and runs on in `O` stops iff `K` is called. -/
theorem stops_if {n : Nat} {T a : Term} {r : List Term} {q : Bool} (h : Hd n T (on ((if q then Race.O else K) ⬝ a) r)) : Race.Stops T ↔ q = false := by
  cases q with
  | false => exact ⟨fun _ => rfl, fun _ => ⟨n, _, h, .inl (ReturnBase.hdK_eq r _)⟩⟩
  | true => exact ⟨fun h' => absurd h' (Race.Endless.of_hd h (Race.endless_O.apps (a :: r))).not_stops, fun h => nomatch h⟩
theorem go_not : ∀ (m : Nat) (s : Bool), go not m s = if m % 2 = 0 then s else !s
  | 0, _ => rfl
  | m + 1, s => by
    rw [go, go_not m]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg (by omega), if_pos (by omega), Bool.not_not]
/-- The closed start for the parity of `m`. -/
def Par (m : Nat) : Term := Aut not K Race.O true m
/-- **THE PARITY BY THE STATE**: the run stops iff `m` is even. -/
theorem par_stops (m : Nat) : Race.Stops (Par m) ↔ m % 2 = 0 := by
  obtain ⟨a, r, h⟩ := told not K Race.O true m
  rw [show Par m = Aut not K Race.O true m from rfl, stops_if h, go_not]
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg (by omega)]; exact ⟨fun h' => (nomatch h'), fun h' => by omega⟩
/-- The start is closed over `S` and one `K`; its size is linear in `m`. -/
theorem par_closed (m : Nat) : Race.SK (Par m) ∧ Race.nK (Par m) = 1 ∧ TransferLoop.sz (Par m) = 287 + 33 * m := by
  have h : ∀ m, Race.SK (mus (jp not (ends K Race.O)) m) ∧ Race.nK (mus (jp not (ends K Race.O)) m) = 1 ∧ TransferLoop.sz (mus (jp not (ends K Race.O)) m) = 246 + 33 * m := fun m => by
    induction m with
    | zero => exact ⟨by repeat constructor, rfl, rfl⟩
    | succ m ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · show Race.SK (mu (mus _ m))
        repeat first | exact h1 | constructor
      · show Race.nK (mu (mus _ m)) = 1
        simp only [StackTable.mu, StackTable.fm, J, T3, F1, U, Race.nK, h2]
      · show TransferLoop.sz (mu (mus _ m)) = _
        rw [StackTable.mu_size, h3]; omega
  obtain ⟨h1, h2, h3⟩ := h m
  refine ⟨.app (by repeat constructor) h1, ?_, ?_⟩
  · show 0 + Race.nK (mus _ m) = 1
    rw [h2]
  · show 41 + TransferLoop.sz (mus _ m) = _
    rw [h3]; omega

/-! ## Each letter with a table of its own -/

/-- A word of tables on `y`: every letter carries its own table, and goes to a base of its own. -/
def wd : List (Bool → Bool) → Term → Term
  | [], y => y
  | t :: ts, y => jp t (wd ts y)
/-- The state after a word. -/
def goes : List (Bool → Bool) → Bool → Bool
  | [], s => s
  | t :: ts, s => goes ts (t s)
theorem wd_run (y : Term) : ∀ (ts : List (Bool → Bool)) (s : Bool) {j o : Nat} {N : Term}, Ms (wd ts y) 0 0 0 j o N → ∀ r, ∃ n j' o' N' r',
    Ms y 0 0 0 j' o' N' ∧ Hd n (on (Fs s ⬝ N) r) (on (Fs (goes ts s) ⬝ N') r')
  | [], _, _, _, N, h, r => ⟨0, _, _, N, r, h, .refl _⟩
  | t :: ts, s, _, _, _, h, r => by
    obtain ⟨N₁, r₁, h1, h2⟩ := jump t _ s h r
    obtain ⟨n, j', o', N', r', h3, h4⟩ := wd_run y ts (t s) h1 r₁
    exact ⟨_, j', o', N', r', h3, h2.trans h4⟩
/-- **An automaton with two states on a word**, if each letter is written with its table: the run stops iff the last state is `false`. -/
theorem word_stops (ts : List (Bool → Bool)) (s : Bool) : Race.Stops (Fs s ⬝ wd ts (ends K Race.O)) ↔ goes ts s = false := by
  obtain ⟨n, _, _, N', r₁, h1, h2⟩ := wd_run (ends K Race.O) ts s .base []
  obtain ⟨a, r', h3⟩ := ends_run K Race.O (goes ts s) h1 r₁
  exact stops_if (h2.trans h3)

/-! ## Two stores: either one is popped and the other kept -/

/-- The reader of the first kind that keeps `h`. -/
def vk (Q h : Term) : Term := vb (S ⬝ S ⬝ Q ⬝ (T3 ⬝ h))
def lk (Q : Term) : Term := U T3 (U (S ⬝ S ⬝ Q) fin)
/-- The reader of the second kind that keeps `h`. -/
def v2 (Q h : Term) : Term := S ⬝ (S ⬝ S ⬝ Q ⬝ (S ⬝ S ⬝ h))
def l2 (Q : Term) : Term := U (S ⬝ S) (S ⬝ (S ⬝ g) ⬝ (S ⬝ S ⬝ Q))
theorem pair_sizes (Q : Term) : TransferLoop.sz (lk Q) = 31 + TransferLoop.sz Q ∧ TransferLoop.sz (l2 Q) = 13 + TransferLoop.sz Q := by
  constructor
  · simp only [lk, fin, U, T3, TransferLoop.sz]; omega
  · simp only [l2, g, U, TransferLoop.sz]; omega
/-- A visitor that reads `mu` in the second store. -/
def zD (P N : Term) : Term := S ⬝ (T3 ⬝ (S ⬝ (T3 ⬝ P) ⬝ N))
theorem launchk (Q h : Term) (r : List Term) : ∃ r', Hd 38 (on (lk Q ⬝ h) r) (on (h ⬝ vk Q h) r') := by
  have h : ∃ l, Hd 38 (lk Q ⬝ h) (on (h ⬝ vk Q h) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem readk (Q h y u : Term) (r : List Term) : ∃ r', Hd 75 (on (vk Q h ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (vk Q h ⬝ nn u))) r) (on (Q ⬝ (T3 ⬝ h) ⬝ (S ⬝ re y (vk Q h) u)) r') := by
  have h : ∃ l, Hd 75 (vk Q h ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (vk Q h ⬝ nn u))) (on (Q ⬝ (T3 ⬝ h) ⬝ (S ⬝ re y (vk Q h) u)) l) :=
    ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **The second store is still served**, to the visitor `zD` with `S S` after it, -/
theorem keptD (Y D P N : Term) (r : List Term) : ∃ r', Hd 21 (on (T3 ⬝ hl Y D ⬝ zD P N ⬝ (S ⬝ S)) r) (on (D ⬝ zD P N) r') := by
  have h : ∃ l, Hd 21 (T3 ⬝ hl Y D ⬝ zD P N ⬝ (S ⬝ S)) (on (D ⬝ zD P N) l) := ⟨[_, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- which reads `mu` and calls `P` on the rest. -/
theorem readD (P N y u : Term) (r : List Term) : ∃ r', Hd 33 (on (zD P N ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (zD P N ⬝ nn u))) r) (on (P ⬝ re y (zD P N) u) r') := by
  have h : ∃ l, Hd 33 (zD P N ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (zD P N ⬝ nn u))) (on (P ⬝ re y (zD P N) u) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem launch2 (Q h : Term) (r : List Term) : ∃ r', Hd 17 (on (l2 Q ⬝ h) r) (on (h ⬝ v2 Q h) r') := by
  have h : ∃ l, Hd 17 (l2 Q ⬝ h) (on (h ⬝ v2 Q h) l) := ⟨[_, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem read2 (Q h y u : Term) (r : List Term) : ∃ r', Hd 23 (on (v2 Q h ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (v2 Q h ⬝ nn u))) r) (on (Q ⬝ (S ⬝ S ⬝ h) ⬝ re y (v2 Q h) u) r') := by
  have h : ∃ l, Hd 23 (v2 Q h ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (v2 Q h ⬝ nn u))) (on (Q ⬝ (S ⬝ S ⬝ h) ⬝ re y (v2 Q h) u) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem pair2 (Y D Q h : Term) (r : List Term) : ∃ r', Hd 10 (on (hl Y D ⬝ v2 Q h) r) (on (D ⬝ v2 Q h) r') := by
  have h : ∃ l, Hd 10 (hl Y D ⬝ v2 Q h) (on (D ⬝ v2 Q h) l) := ⟨[_, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **The first store is still served**, to a reader `vk P N` with `S (vk P N)` after it. -/
theorem keptY (Y D P N : Term) (r : List Term) : ∃ r', Hd 20 (on (S ⬝ S ⬝ hl Y D ⬝ vk P N ⬝ (S ⬝ vk P N)) r) (on (Y ⬝ vk P N) r') := by
  have h : ∃ l, Hd 20 (S ⬝ S ⬝ hl Y D ⬝ vk P N ⬝ (S ⬝ vk P N)) (on (Y ⬝ vk P N) l) := ⟨[_, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- Without the wrapper `S · a` the rest gives a reader `S S b` to `y` in 7 steps. -/
theorem rest1 (y v u b : Term) (r : List Term) : ∃ r', Hd 7 (on (re y v u ⬝ nn b) r) (on (y ⬝ nn b) r') := (pk_nn b).hold y _ r
/-- Any visitor at the letter `mu y`, for `y` a number on a base: the base calls it on the code. -/
theorem at_letter {e C y : Term} {w f : Nat} (h : Ln (ba e C) w f y) (V : Term) (r : List Term) : ∃ u r',
    Hd (62 + w + f) (on (mu y ⬝ V) r) (on (V ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (V ⬝ nn u))) r') := by
  obtain ⟨q, r₁, h1⟩ := mu_write y V r
  obtain ⟨G, r₂, hG, h2⟩ := h _ V q r₁
  obtain ⟨r₃, h3⟩ := base_rule e C G r₂
  obtain ⟨x, r₄, h4⟩ := hG (J C ⬝ G) _ r₃
  obtain ⟨x1, x2, h5⟩ := ly_rule (fm y) V q (J C ⬝ G)
  exact ⟨_, x1 :: x2 :: x :: r₄, ((((h1.trans h2).trans h3).trans h4).trans (h5.apps (x :: r₄))).cast (by omega)⟩
/-- **The first store is popped, the second kept**: `Q`, any term, gets the old pair under `T3` and the rest of the first store; `D` is any term. -/
theorem pop_first {e C y : Term} {w f : Nat} (h : Ln (ba e C) w f y) (D Q : Term) (r : List Term) : ∃ u r',
    Hd (184 + w + f) (on (lk Q ⬝ hl (mu y) D) r) (on (Q ⬝ (T3 ⬝ hl (mu y) D) ⬝ (S ⬝ re y (vk Q (hl (mu y) D)) u)) r') := by
  obtain ⟨r₁, h1⟩ := launchk Q (hl (mu y) D) r
  obtain ⟨r₂, h2⟩ := (pk_vb _ : Pk 4 (vk Q (hl (mu y) D))).hold (mu y) D r₁
  obtain ⟨u, r₃, h3⟩ := at_letter h (vk Q (hl (mu y) D)) r₂
  obtain ⟨r', h4⟩ := readk Q (hl (mu y) D) y u r₃
  exact ⟨u, r', (((h1.trans h2).trans h3).trans h4).cast (by omega)⟩
/-- **The second store is popped, the first kept.** -/
theorem pop_second {e C y : Term} {w f : Nat} (h : Ln (ba e C) w f y) (Y Q : Term) (r : List Term) : ∃ u r',
    Hd (112 + w + f) (on (l2 Q ⬝ hl Y (mu y)) r) (on (Q ⬝ (S ⬝ S ⬝ hl Y (mu y)) ⬝ re y (v2 Q (hl Y (mu y))) u) r') := by
  obtain ⟨r₁, h1⟩ := launch2 Q (hl Y (mu y)) r
  obtain ⟨r₂, h2⟩ := pair2 Y (mu y) Q (hl Y (mu y)) r₁
  obtain ⟨u, r₃, h3⟩ := at_letter h (v2 Q (hl Y (mu y))) r₂
  obtain ⟨r', h4⟩ := read2 Q (hl Y (mu y)) y u r₃
  exact ⟨u, r', (((h1.trans h2).trans h3).trans h4).cast (by omega)⟩
end FirstReader
