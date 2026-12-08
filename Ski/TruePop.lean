import Ski.Launch
open Term HnfS

/-!
# A stack written, read and popped by programs (UNIV-P4-FEEDBACK §144)

Notes: `notes/UNIV-P4-FEEDBACK.md` §137, §143, §144; `notes/checks/univ/fb182_write.py`.  `StackStop` has the results of the review: a countdown that stops, what a popped letter can still do, and other readers.

**Setting.**  As in `SameCopy`, `PushPop` and `Launch`: `ba e C` is the base with the program `C`, `nn u = S S u` a visitor of the kind it sends, `pk2 y u` the packet of `y`, `F2` the launcher.  All letters are arbitrary terms unless said otherwise.

* **The letter** (`lam_rule`, `lam_read`, `rest_rule`, `nu_lam`).  `lam c y = S (S F1) (J (ph c y))`, `ph c y = S (T3 c) (S y)`: `28` leaves besides `c` and `y`, a chain of closed prefixes on `y` if `c` is closed.
  On any visitor `A` it comes to `y` on a layer in `37` steps; the layer falls in `6`.  A visitor `S S b` at the bottom calls `c n (S y n)` in `11` steps, `n` the visitor of the base.  **`S y n v` is `y v (n v)` after one step**, for every `v`: the code can give the rest `y` any visitor.  So this rest is a true POP: `n` still holds the popped letter, but for the visitors in use it never matters (`StackStop.rest_blind`).
* **PUSH** (`push_rule`, `push_any`).  `pw c M` comes to `M (lam c a)` on the packet `S a` in `8` steps, and `U S (pw c M)` to `M (lam c y)` on any `y` in `10`; the letter is literal.
* **Stacks** (`Stk`).  `Stk b cs w f a o N`: `N` is a stack on the base `b` with the codes `cs`, the top one first.  It is built from `b` by letters and by the two wrappers that the rounds leave: `hq N u`, the term in a packet, and `S N n`, the rest that a code gets.  Both hand `N` the visitor **literally** (`hq_nn`, `hq_ly`, `hq_bt`, `rest_rule`), for the three kinds of visitors in use: `S S b`, a layer, the bottom `bt2 κ`.
  `w`, `f` count the steps below the outer wrappers, `a` and `o` the outer wrappers of the two kinds.  `Stk.visit`: on a visitor that a wrapper passes in `κ` steps, `N` comes to `b G` in `w + κ a + o` steps, and `G` falls to the visitor in `f`.  `st b cs` is the literal stack, with `w = 37 k`, `f = 6 k` for `k` codes (`stk_st`).
  **`Stk` fixes how the term is built, and so its codes, not how it behaves.**  On a base `ba e C` the term determines the codes and the counts (`StackStop.Stk_det`); but two stacks with the same codes and different wrappers can be told apart by a code that gives its rest a visitor of another kind (`StackStop.told_apart`).  For programs and codes that keep to the interface below it serves as an invariant.
* **The interface**, for any program `C` in the base and any stack:
  * LAUNCH (`launchS`): `F2 N` comes to `C` on the packet of `N`, in `48 + w + f + 13 a + o` steps;
  * READ (`read_top`): from the packet, `rdt` calls the TOP code with `n` and `S N' n`, `N'` a stack with the other codes, in `35 + w + f + 7 a + o` steps;
  * POP AND RETURN (`pop_run`): the code `d0 = S F2`, `21` leaves, calls `C` on the packet of `S N' n`, a stack with the other codes;
  * EMPTY (`read_empty`): on the empty stack `rdt` calls `C` on a term `S S v`, in `28 + 7 a + o` steps, and not on a packet, which is `S` on one term.
* **M1, the reader `rdt` takes the codes newest first** (`m1_reaches`, `m1_calls`, `m1_empty`).  Base program `rdt`, `10` leaves, codes `d0`.  With `p` codes `d0` on top of the code `x`, any codes below, and the program labelled in the base: from `F2 (st …)` the code `x` is called after exactly `p + 1` calls of the program, with a rest that is the stack below `x`; exact step.  With `k` codes `d0` and nothing else: after `k + 1` calls the program is at the head on a term `S S v`.  `rdt` makes no use of the difference, and nothing is said about what it does there; `StackStop.rx` stops.
  Other programs in the base read in another order: `S (S S) S` calls the oldest code first (`StackStop.oldest`).
* **M2, push and pop for ever** (`round2`, `loop2`, `closed2`).  `gop = pw d0 Rr`, `62` leaves, puts a letter `d0` on the stack in the packet and reads it; `d0` takes it off and calls the program of the base.  One round, for any program `C` there: `147 + 2 (w + f) + 22 a + 2 o` steps, and **the stack has the same codes `cs` as before**, with one more wrapper of each kind.
  With `gop` in the base, from `F2 (st (ba e gop) cs)`, `k` codes: round `j` takes `147 + 86 k + 24 j` steps (`gap2`), and before each round the packet holds a stack with the codes `cs`.  For `cs = []` this is a closed pure S term with `93` leaves, endless.
  It holds **one** written occurrence of the program: with the label there, the `j`-th call is at step `tq k j`, and there are no others (`calls2`, `times2`).
* **The stack below has the old codes** (`still_there`).  After `j` rounds of M2, reading the packet with `rdt` calls the top code of `cs`, with a rest that is a stack with the remaining codes.  `rdt` is put there by hand, in the place of the program.

**What is new against `PushPop`.**  There POP left a dummy that answered with the old symbol, and the number never got shorter.  Here the rest is the number under the letter itself, up to wrappers that hand on the visitor, and `rdt` takes the codes off newest first (`m1_reaches`).  Against `Launch`: the letters `pi` had such a rest only on given words; `lam` is put on an unknown number by a program.
**Not new:** `Travel.replace` and `Travel.erase` already take the top symbol off, put a word on and leave the rest literal, for every rest; `Travel.dec` takes letters off a number, and `OneStack` treats tapes of such symbols.  There each symbol is its own program and the tape goes on with the next one.  New against them: a letter with an arbitrary code, which is called with the rest; the return to one program in the base; and an empty stack that looks different to it.
`Register` counts up with a number that is read, with one program slot in each letter; it has no symbols that are taken off.

**What this is not.**  No run here takes a decision by a symbol after which both branches go on with the stack: M1 stops being the same machine at the first code that is not `d0`, and M2 only pops what it has just pushed.  In M2 the wrappers stay, so its rounds get slower.  In M1 the stack is given.  There is one stack; a second store is not in sight in this file.  Nothing is said about Collatz or universality.
-/

namespace TruePop
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy PushPop
open Launch hiding push_rule read_top decides wd

/-! ## The letter -/

def ph (c y : Term) : Term := S ⬝ (T3 ⬝ c) ⬝ (S ⬝ y)
/-- The letter with the code `c` on `y`. -/
def lam (c y : Term) : Term := S ⬝ (S ⬝ F1) ⬝ J (ph c y)
/-- What it writes on `A`: a layer with the code `ph c y`. -/
def zl (c y A : Term) : Term := ly (ph c y) A (S ⬝ y ⬝ Z1 (J (ph c y) ⬝ A))
theorem lam_size (c y : Term) : TransferLoop.sz (lam c y) = 28 + TransferLoop.sz c + TransferLoop.sz y := by
  show 1 + (1 + 17) + (1 + (1 + 1 + (1 + (4 + TransferLoop.sz c) + (1 + TransferLoop.sz y)))) = _
  omega
/-- **The letter writes**, on any visitor. -/
theorem lam_rule (c y A : Term) (r : List Term) : ∃ r', Hd 37 (on (lam c y ⬝ A) r) (on (y ⬝ zl c y A) r') := by
  have h : ∃ l, Hd 37 (lam c y ⬝ A) (on (y ⬝ zl c y A) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **The code is called**, with the visitor and the rest. -/
theorem lam_read (c y b u X : Term) (r : List Term) : ∃ r', Hd 11 (on (nn b ⬝ nn u ⬝ (ph c y ⬝ nn u ⬝ X)) r) (on (c ⬝ nn u ⬝ (S ⬝ y ⬝ nn u)) r') := by
  have h : ∃ l, Hd 11 (nn b ⬝ nn u ⬝ (ph c y ⬝ nn u ⬝ X)) (on (c ⬝ nn u ⬝ (S ⬝ y ⬝ nn u)) l) := ⟨[_, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **The rest gives `y` any visitor**, in one step. -/
theorem rest_rule (y n v : Term) : Hd 1 (S ⬝ y ⬝ n ⬝ v) (y ⬝ v ⬝ (n ⬝ v)) := .of_runH rfl
/-- The letter on a number for layers is a number. -/
theorem ln_lam {b y : Term} {w f : Nat} (h : Ln b w f y) (c : Term) : Nu b (w + 37) (f + 6) (lam c y) := fun A r =>
  let ⟨r₁, h1⟩ := lam_rule c y A r
  let ⟨G, r', hG, h2⟩ := h _ A _ r₁
  ⟨G, r', hG.trans (fall_ly _ A _), (h1.trans h2).cast (Nat.add_comm _ _)⟩
theorem nu_lam {b y : Term} {w f : Nat} (h : Nu b w f y) (c : Term) : Nu b (w + 37) (f + 6) (lam c y) := ln_lam h.ln c

/-- Puts the letter `c` on the term in a packet and goes on with `M`. -/
def pw (c M : Term) : Term := U (S ⬝ (T3 ⬝ c)) (U (S ⬝ S) (U S (U (S ⬝ (S ⬝ F1)) M)))
/-- **PUSH** on a packet `S a`; the letter is literal. -/
theorem push_rule (c M a : Term) (r : List Term) : ∃ r', Hd 8 (on (pw c M ⬝ (S ⬝ a)) r) (on (M ⬝ lam c a) r') := by
  have h : ∃ l, Hd 8 (pw c M ⬝ (S ⬝ a)) (on (M ⬝ lam c a) l) := ⟨[_, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **PUSH** on any term. -/
theorem push_any (c M y : Term) (r : List Term) : ∃ r', Hd 10 (on (U S (pw c M) ⬝ y) r) (on (M ⬝ lam c y) r') := by
  have h : ∃ l, Hd 10 (U S (pw c M) ⬝ y) (on (M ⬝ lam c y) l) := ⟨[_, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-! ## Stacks -/

/-- The term in a packet: `pk2 N u = S (hq N u)`. -/
def hq (N u : Term) : Term := S ⬝ S ⬝ (S ⬝ N) ⬝ nn u
theorem pk_hq (N u : Term) : pk2 N u = S ⬝ hq N u := rfl
/-- `V` is a visitor that `hq` hands on to the term it holds, in `κ` steps. -/
def Kd (κ : Nat) (V : Term) : Prop := ∀ (N u : Term) (r : List Term), ∃ r', Hd κ (on (hq N u ⬝ V) r) (on (N ⬝ V) r')
theorem hq_nn (b : Term) : Kd 7 (nn b) := fun N u r => by
  have h : ∃ l, Hd 7 (hq N u ⬝ nn b) (on (N ⬝ nn b) l) := ⟨[_, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem hq_ly (k A q : Term) : Kd 9 (ly k A q) := fun N u r => by
  have h : ∃ l, Hd 9 (hq N u ⬝ ly k A q) (on (N ⬝ ly k A q) l) := ⟨[_, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem hq_bt (y : Term) : Kd 13 (bt2 y) := fun N u r => by
  have h : ∃ l, Hd 13 (hq N u ⬝ bt2 y) (on (N ⬝ bt2 y) l) := ⟨[_, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-- `Stk b cs w f a o N`: `N` is a stack on `b` with the codes `cs`, the top one first, under `a` wrappers `hq` and `o` rests. -/
inductive Stk (b : Term) : List Term → Nat → Nat → Nat → Nat → Term → Prop
  | base : Stk b [] 0 0 0 0 b
  | push (c : Term) {cs w f a o N} : Stk b cs w f a o N → Stk b (c :: cs) (w + 9 * a + o + 37) (f + 6) 0 0 (lam c N)
  | pack (u : Term) {cs w f a o N} : Stk b cs w f a o N → Stk b cs w f (a + 1) o (hq N u)
  | rest (n : Term) {cs w f a o N} : Stk b cs w f a o N → Stk b cs w f a (o + 1) (S ⬝ N ⬝ n)

/-- **A stack on a visitor**: it comes to the base, and what is written falls to the visitor. -/
theorem Stk.visit {b N : Term} {cs : List Term} {w f a o : Nat} (h : Stk b cs w f a o N) : ∀ {κ : Nat} {V : Term}, Kd κ V → ∀ r, ∃ G r',
    Falls f G V ∧ Hd (w + κ * a + o) (on (N ⬝ V) r) (on (b ⬝ G) r') := by
  induction h with
  | base => exact fun _ r => ⟨_, r, .refl _, .refl _⟩
  | push c _ ih =>
    intro κ V _ r
    obtain ⟨r₁, h1⟩ := lam_rule c _ V r
    obtain ⟨G, r', hG, h2⟩ := ih (hq_ly _ _ _) r₁
    exact ⟨G, r', hG.trans (fall_ly _ V _), (h1.trans h2).cast (by rw [Nat.mul_zero]; omega)⟩
  | pack u _ ih =>
    intro κ V hV r
    obtain ⟨r₁, h1⟩ := hV _ u r
    obtain ⟨G, r', hG, h2⟩ := ih hV r₁
    exact ⟨G, r', hG, (h1.trans h2).cast (by rw [Nat.mul_succ]; omega)⟩
  | rest n _ ih =>
    intro κ V hV r
    obtain ⟨G, r', hG, h2⟩ := ih hV ((n ⬝ V) :: r)
    exact ⟨G, r', hG, (((rest_rule _ n V).apps r).trans h2).cast (by omega)⟩
theorem Stk.ln {b N : Term} {cs : List Term} {w f a o : Nat} (h : Stk b cs w f a o N) : Ln b (w + 9 * a + o) f N := fun k A q r => h.visit (hq_ly k A q) r
/-- The counts of a stack with `k` codes. -/
theorem Stk.count {b N : Term} {cs : List Term} {w f a o : Nat} (h : Stk b cs w f a o N) : f = 6 * cs.length ∧ 37 * cs.length ≤ w := by
  induction h with
  | base => exact ⟨rfl, Nat.le_refl _⟩
  | push c _ ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [List.length_cons]
    exact ⟨by omega, by omega⟩
  | pack u _ ih => exact ih
  | rest n _ ih => exact ih

/-- The literal stack. -/
def st (b : Term) : List Term → Term
  | [] => b
  | c :: cs => lam c (st b cs)
theorem stk_st (b : Term) : ∀ cs, Stk b cs (37 * cs.length) (6 * cs.length) 0 0 (st b cs)
  | [] => .base
  | c :: cs => .push c (stk_st b cs)

/-- **The top code is called** by a visitor `S S b`, with a rest that is a stack with the other codes. -/
theorem Stk.top {e C N : Term} {l : List Term} {w f a o : Nat} (h : Stk (ba e C) l w f a o N) : ∀ {c cs}, l = c :: cs → ∃ N' w' f' a' o',
    Stk (ba e C) cs w' f' a' o' N' ∧ w = w' + 9 * a' + o' + 37 ∧ f = f' + 6 ∧
    ∀ b r, ∃ v r', Hd (21 + w + f + 7 * a + o) (on (N ⬝ nn b) r) (on (c ⬝ nn v ⬝ (S ⬝ N' ⬝ nn v)) r') := by
  induction h with
  | base => exact fun h => nomatch h
  | @push c cs w f a o N h _ =>
    intro c' cs' hl
    cases hl
    refine ⟨N, w, f, a, o, h, rfl, rfl, fun b r => ?_⟩
    obtain ⟨r₁, h1⟩ := lam_rule c N (nn b) r
    obtain ⟨G, r₂, hG, h2⟩ := h.ln _ (nn b) _ r₁
    obtain ⟨r₃, h3⟩ := base_rule e C G r₂
    obtain ⟨q, r₄, h4⟩ := hG (J C ⬝ G) _ r₃
    obtain ⟨x, y, h5⟩ := ly_rule (ph c N) (nn b) (S ⬝ N ⬝ Z1 (J (ph c N) ⬝ nn b)) (J C ⬝ G)
    obtain ⟨r', h6⟩ := lam_read c N b (J C ⬝ G) _ (x :: y :: q :: r₄)
    exact ⟨_, r', (((((h1.trans h2).trans h3).trans h4).trans (h5.apps (q :: r₄))).trans h6).cast (by omega)⟩
  | pack u _ ih =>
    intro c cs hl
    obtain ⟨N', w', f', a', o', h1, h2, h3, h4⟩ := ih hl
    refine ⟨N', w', f', a', o', h1, h2, h3, fun b r => ?_⟩
    obtain ⟨r₁, h5⟩ := hq_nn b _ u r
    obtain ⟨v, r', h6⟩ := h4 b r₁
    exact ⟨v, r', (h5.trans h6).cast (by omega)⟩
  | rest n _ ih =>
    intro c cs hl
    obtain ⟨N', w', f', a', o', h1, h2, h3, h4⟩ := ih hl
    refine ⟨N', w', f', a', o', h1, h2, h3, fun b r => ?_⟩
    obtain ⟨v, r', h6⟩ := h4 b ((n ⬝ nn b) :: r)
    exact ⟨v, r', (((rest_rule _ n (nn b)).apps r).trans h6).cast (by omega)⟩

/-! ## The interface -/

/-- **LAUNCH** of a stack: the program in its base gets the packet of the stack. -/
theorem launchS {e C N : Term} {cs : List Term} {w f a o : Nat} (h : Stk (ba e C) cs w f a o N) (r : List Term) : ∃ u r',
    Hd (48 + w + f + 13 * a + o) (on (F2 ⬝ N) r) (on (C ⬝ pk2 N u) r') := by
  obtain ⟨r₁, h1⟩ := Launch.start N r
  obtain ⟨G, r₂, hG, h2⟩ := h.visit (hq_bt N) r₁
  obtain ⟨r₃, h3⟩ := base_rule e C G r₂
  obtain ⟨q, r₄, h4⟩ := hG (J C ⬝ G) _ r₃
  obtain ⟨r', h5⟩ := bottom N C G (q :: r₄)
  exact ⟨_, _ :: r', ((((h1.trans h2).trans h3).trans h4).trans h5).cast (by omega)⟩

/-- Starts its argument on a visitor `S S b`. -/
def Rr : Term := J S ⬝ (S ⬝ S)
theorem rr_rule (x : Term) : ∃ a, Hd 3 (Rr ⬝ x) (x ⬝ nn x ⬝ a) := ⟨_, .of_runH rfl⟩
/-- The program that reads the stack in a packet. -/
def rdt : Term := U S (S ⬝ Rr)
theorem rdt_rule (a : Term) (r : List Term) : ∃ b r', Hd 7 (on (rdt ⬝ (S ⬝ a)) r) (on (a ⬝ nn b) r') := by
  have h : ∃ b l, Hd 7 (rdt ⬝ (S ⬝ a)) (on (a ⬝ nn b) l) := ⟨_, [_, _, _], .of_runH rfl⟩
  exact h.elim fun b h => h.elim fun _ h => ⟨b, _, over h r⟩
/-- **READ**: from the packet the top code is called, with a rest that is a stack with the other codes. -/
theorem read_top {e C N c : Term} {cs : List Term} {w f a o : Nat} (h : Stk (ba e C) (c :: cs) w f a o N) : ∃ N' w' f' a' o',
    Stk (ba e C) cs w' f' a' o' N' ∧ w = w' + 9 * a' + o' + 37 ∧ f = f' + 6 ∧
    ∀ u r, ∃ v r', Hd (35 + w + f + 7 * a + o) (on (rdt ⬝ pk2 N u) r) (on (c ⬝ nn v ⬝ (S ⬝ N' ⬝ nn v)) r') := by
  obtain ⟨N', w', f', a', o', h1, h2, h3, h4⟩ := h.top rfl
  refine ⟨N', w', f', a', o', h1, h2, h3, fun u r => ?_⟩
  obtain ⟨b, r₁, h5⟩ := rdt_rule (hq N u) r
  obtain ⟨r₂, h6⟩ := hq_nn b N u r₁
  obtain ⟨v, r', h7⟩ := h4 b r₂
  exact ⟨v, r', ((h5.trans h6).trans h7).cast (by omega)⟩
/-- The empty stack gives its base the visitor. -/
theorem Stk.bare {b N : Term} {l : List Term} {w f a o : Nat} (h : Stk b l w f a o N) : l = [] → w = 0 ∧ f = 0 ∧
    ∀ t r, ∃ r', Hd (7 * a + o) (on (N ⬝ nn t) r) (on (b ⬝ nn t) r') := by
  induction h with
  | base => exact fun _ => ⟨rfl, rfl, fun _ r => ⟨r, .refl _⟩⟩
  | push => exact fun h => nomatch h
  | pack u _ ih =>
    intro hl
    obtain ⟨h1, h2, h3⟩ := ih hl
    refine ⟨h1, h2, fun t r => ?_⟩
    obtain ⟨r₁, h5⟩ := hq_nn t _ u r
    obtain ⟨r', h6⟩ := h3 t r₁
    exact ⟨r', (h5.trans h6).cast (by omega)⟩
  | rest n _ ih =>
    intro hl
    obtain ⟨h1, h2, h3⟩ := ih hl
    refine ⟨h1, h2, fun t r => ?_⟩
    obtain ⟨r', h6⟩ := h3 t ((n ⬝ nn t) :: r)
    exact ⟨r', (((rest_rule _ n (nn t)).apps r).trans h6).cast (by omega)⟩
theorem empty_rule (t v C X : Term) (r : List Term) : ∃ r', Hd 4 (on (nn t ⬝ nn v ⬝ (C ⬝ nn v ⬝ X)) r) (on (C ⬝ nn v) r') := by
  have h : ∃ l, Hd 4 (nn t ⬝ nn v ⬝ (C ⬝ nn v ⬝ X)) (on (C ⬝ nn v) l) := ⟨[_, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **EMPTY**: on the empty stack the program of the base is called on a term `S S v`, not on a packet. -/
theorem read_empty {e C N : Term} {w f a o : Nat} (h : Stk (ba e C) [] w f a o N) (u : Term) (r : List Term) : ∃ v r',
    Hd (28 + 7 * a + o) (on (rdt ⬝ pk2 N u) r) (on (C ⬝ nn v) r') := by
  obtain ⟨_, _, h4⟩ := h.bare rfl
  obtain ⟨b, r₁, h5⟩ := rdt_rule (hq N u) r
  obtain ⟨r₂, h6⟩ := hq_nn b N u r₁
  obtain ⟨r₃, h7⟩ := h4 b r₂
  obtain ⟨r₄, h8⟩ := base_rule e C (nn b) r₃
  obtain ⟨r', h9⟩ := empty_rule b (J C ⬝ nn b) C _ r₄
  exact ⟨_, r', ((((h5.trans h6).trans h7).trans h8).trans h9).cast (by omega)⟩

/-- The code that pops and returns. -/
def d0 : Term := S ⬝ F2
/-- **POP AND RETURN**: the code `d0` calls the program of the base on the packet of the rest. -/
theorem pop_run {e C N : Term} {cs : List Term} {w f a o : Nat} (h : Stk (ba e C) cs w f a o N) (n : Term) (r : List Term) : ∃ u r',
    Stk (ba e C) cs w f a (o + 1) (S ⬝ N ⬝ n) ∧ Hd (50 + w + f + 13 * a + o) (on (d0 ⬝ n ⬝ (S ⬝ N ⬝ n)) r) (on (C ⬝ pk2 (S ⬝ N ⬝ n) u) r') := by
  have h1 : Hd 1 (d0 ⬝ n ⬝ (S ⬝ N ⬝ n)) (F2 ⬝ (S ⬝ N ⬝ n) ⬝ (n ⬝ (S ⬝ N ⬝ n))) := .of_runH rfl
  obtain ⟨u, r', h2⟩ := launchS (h.rest n) ((n ⬝ (S ⬝ N ⬝ n)) :: r)
  exact ⟨u, r', h.rest n, ((h1.apps r).trans h2).cast (by omega)⟩
theorem sizes : TransferLoop.sz d0 = 21 ∧ TransferLoop.sz rdt = 10 ∧ PureS d0 ∧ PureS rdt := ⟨rfl, rfl, by repeat constructor, by repeat constructor⟩

/-! ## M1: `rdt` reads the stack off, newest first -/

/-- One round of M1, for any program in the base: the code `d0` on top is taken off.  The counts are those of a stack that was literal at the start. -/
theorem round1 {e C N : Term} {cs : List Term} {m o : Nat} (hm : cs.length = m) (h : Stk (ba e C) (d0 :: cs) (37 * (m + 1)) (6 * (m + 1)) 0 o N) (u : Term) (r : List Term) :
    ∃ N' u' r', Stk (ba e C) cs (37 * m) (6 * m) 0 1 N' ∧ Hd (128 + 86 * m + o) (on (rdt ⬝ pk2 N u) r) (on (C ⬝ pk2 N' u') r') := by
  obtain ⟨N', w', f', a', o', h1, h2, h3, h4⟩ := read_top h
  have hc := h1.count
  rw [hm] at hc
  obtain rfl : a' = 0 := by omega
  obtain rfl : o' = 0 := by omega
  obtain rfl : w' = 37 * m := by omega
  obtain rfl : f' = 6 * m := by omega
  obtain ⟨v, r₁, h5⟩ := h4 u r
  obtain ⟨u', r', h6, h7⟩ := pop_run h1 (nn v) r₁
  exact ⟨_, u', r', h6, (h5.trans h7).cast (by omega)⟩

/-- The steps of `p` pops above `n` codes. -/
def tm : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | p + 1, n, o => 128 + 86 * (p + n) + o + tm p n 1
/-- The wrapper count after them. -/
def lo : Nat → Nat → Nat
  | 0, o => o
  | _ + 1, _ => 1
theorem tm_one (n : Nat) : ∀ p, tm p n 1 = 129 * p + 86 * (p * n) + 43 * (p * (p - 1))
  | 0 => by simp [tm]
  | p + 1 => by
    show 128 + 86 * (p + n) + 1 + tm p n 1 = _
    rw [tm_one n p, Nat.succ_mul p n, Nat.add_sub_cancel]
    cases p with
    | zero => omega
    | succ q =>
      rw [Nat.add_sub_cancel]
      have : (q + 1 + 1) * (q + 1) = (q + 1) * q + 2 * (q + 1) := by rw [Nat.mul_comm (q + 1 + 1), Nat.mul_succ, Nat.mul_succ]; omega
      omega

/-- `p` codes `d0` are taken off by `p` rounds; the label `K` is the program in the base. -/
theorem pops (e : Term) (cs : List Term) (n : Nat) (hn : cs.length = n) : ∀ (p o : Nat) (N u : Term) (r : List Term),
    Stk (ba e K) (List.replicate p d0 ++ cs) (37 * (p + n)) (6 * (p + n)) 0 o N →
    ∃ N' u' r', Stk (ba e K) cs (37 * n) (6 * n) 0 (lo p o) N' ∧ Run rdt p (tm p n o) (on (rdt ⬝ pk2 N u) r) (on (rdt ⬝ pk2 N' u') r')
  | 0, o, N, u, r, h => ⟨N, u, r, by simpa [lo] using h, .hd (.refl _)⟩
  | p + 1, o, N, u, r, h => by
    have h' : Stk (ba e K) (d0 :: (List.replicate p d0 ++ cs)) (37 * (p + n + 1)) (6 * (p + n + 1)) 0 o N := by
      have e1 : p + 1 + n = p + n + 1 := by omega
      rw [e1] at h; exact h
    obtain ⟨N₁, u₁, r₁, h1, h2⟩ := round1 (m := p + n) (by simp [hn]) h' u r
    obtain ⟨N', u', r', h3, h4⟩ := pops e cs n hn p 1 N₁ u₁ r₁ h1
    have h5 : Run rdt (p + 1) (128 + 86 * (p + n) + o + tm p n 1) (on (rdt ⬝ pk2 N u) r) (on (rdt ⬝ pk2 N' u') r') :=
      .call h2 (ReturnBase.hdK_eq r₁ _) (by rw [unl_on]; exact h4)
    refine ⟨N', u', r', ?_, h5⟩
    have e2 : lo p 1 = lo (p + 1) o := by cases p <;> rfl
    rwa [e2] at h3

/-- The start on a literal stack, with the label in the base: the first call. -/
theorem first1 (e : Term) (l : List Term) (r : List Term) : ∃ u r',
    Run rdt 1 (48 + 43 * l.length) (on (F2 ⬝ st (ba e K) l) r) (on (rdt ⬝ pk2 (st (ba e K) l) u) r') := by
  obtain ⟨u, r', h⟩ := launchS (stk_st (ba e K) l) r
  have h1 := (Run.hd (C := rdt) h).next (ReturnBase.hdK_eq r' _)
  rw [unl_on] at h1
  refine ⟨u, r', ?_⟩
  have e1 : 48 + 37 * l.length + 6 * l.length + 13 * 0 + 0 = 48 + 43 * l.length := by omega
  rwa [e1] at h1
/-- The step at which the code below `p` codes `d0`, with `n` codes below it, is called. -/
def t1 (p n : Nat) : Nat := 48 + 43 * (p + (n + 1)) + tm p (n + 1) 0 + (35 + 43 * (n + 1) + lo p 0)
/-- **`rdt` takes the codes off newest first**: with `p` codes `d0` on top, the code `x` is called after `p + 1` calls of the program; its rest is the stack below it. -/
theorem m1_reaches (e x : Term) (cs : List Term) (p : Nat) (r : List Term) : ∃ N' w f a o v r', Stk (ba e K) cs w f a o N' ∧
    Run rdt (p + 1) (t1 p cs.length) (on (F2 ⬝ st (ba e K) (List.replicate p d0 ++ x :: cs)) r) (on (x ⬝ nn v ⬝ (S ⬝ N' ⬝ nn v)) r') := by
  obtain ⟨u, r₁, h1⟩ := first1 e (List.replicate p d0 ++ x :: cs) r
  have hl : (List.replicate p d0 ++ x :: cs).length = p + (cs.length + 1) := by simp
  have hs := stk_st (ba e K) (List.replicate p d0 ++ x :: cs)
  rw [hl] at h1 hs
  obtain ⟨N₁, u₁, r₂, h2, h3⟩ := pops e (x :: cs) (cs.length + 1) rfl p 0 _ u r₁ hs
  obtain ⟨N', w', f', a', o', h4, _, _, h5⟩ := read_top h2
  obtain ⟨v, r', h6⟩ := h5 u₁ r₂
  refine ⟨N', w', f', a', o', v, r', h4, ?_⟩
  have h7 := (join h1 h3).snoc h6
  have e1 : 1 + p = p + 1 := Nat.add_comm _ _
  have e2 : 48 + 43 * (p + (cs.length + 1)) + tm p (cs.length + 1) 0 + (35 + 37 * (cs.length + 1) + 6 * (cs.length + 1) + 7 * 0 + lo p 0) = t1 p cs.length := by unfold t1; omega
  rwa [e1, e2] at h7
where
  join {q q' n n' : Nat} {t v w : Term} (h : Run rdt q n t v) (h' : Run rdt q' n' v w) : Run rdt (q + q') (n + n') t w := by
    induction h with
    | hd h =>
      cases h' with
      | hd h2 => exact .hd (h.trans h2)
      | call h2 hk h3 =>
        have := Run.call (h.trans h2) hk h3
        have e1 : ∀ a b c : Nat, a + b + c = a + (b + c) := Nat.add_assoc
        rw [e1] at this
        simpa using this
    | @call q n m _ _ _ h hk _ ih =>
      have := Run.call h hk (ih h')
      have e1 : q + q' + 1 = q + 1 + q' := by omega
      rwa [e1, ← Nat.add_assoc] at this
/-- **Exactly `p + 1` calls** before the inert code `I` is reached. -/
theorem m1_calls (e : Term) (cs : List Term) (p : Nat) :
    (∃ v, Run rdt (p + 1) (t1 p cs.length) (F2 ⬝ st (ba e K) (List.replicate p d0 ++ I :: cs)) v) ∧
    ∀ {q n v}, Run rdt q n (F2 ⬝ st (ba e K) (List.replicate p d0 ++ I :: cs)) v → q ≤ p + 1 ∧ n ≤ t1 p cs.length := by
  obtain ⟨N', _, _, _, _, v, r', _, h⟩ := m1_reaches e I cs p []
  have a1 : ∀ (r : List Term) (t : Term), hdS (on t r) = hdS t := fun r => by induction r with | nil => exact fun _ => rfl | cons x r ih => exact fun t => ih (t ⬝ x)
  have a2 : ∀ (r : List Term) (t : Term), hdK (on t r) = hdK t := fun r => by induction r with | nil => exact fun _ => rfl | cons x r ih => exact fun t => ih (t ⬝ x)
  exact ⟨⟨_, h⟩, fun h' => h.stuck (by rw [a1]; rfl) (by rw [a2]; rfl) h'⟩
/-- **The whole stack comes off**: after `k + 1` calls the program is at the head on a term `S S v`. -/
theorem m1_empty (e : Term) (k : Nat) (r : List Term) : ∃ v r',
    Run rdt (k + 1) (48 + 43 * k + tm k 0 0 + (28 + lo k 0)) (on (F2 ⬝ st (ba e K) (List.replicate k d0)) r) (on (K ⬝ nn v) r') := by
  obtain ⟨u, r₁, h1⟩ := first1 e (List.replicate k d0) r
  have hl : (List.replicate k d0).length = k := by simp
  have hs := stk_st (ba e K) (List.replicate k d0)
  rw [hl] at h1 hs
  obtain ⟨N₁, u₁, r₂, h2, h3⟩ := pops e [] 0 rfl k 0 _ u r₁ (by simpa using hs)
  obtain ⟨v, r', h4⟩ := read_empty h2 u₁ r₂
  have h5 := (m1_reaches.join h1 h3).snoc h4
  have e1 : 1 + k = k + 1 := Nat.add_comm _ _
  have e2 : 28 + 7 * 0 + lo k 0 = 28 + lo k 0 := by omega
  rw [e1, e2] at h5
  exact ⟨v, r', h5⟩

/-! ## M2: push and pop for ever -/

/-- The program that puts `d0` on the stack in its packet and reads it. -/
def gop : Term := pw d0 Rr
/-- **A round of M2**, for any program in the base: the stack has the same codes after it. -/
theorem round2 {e C N : Term} {cs : List Term} {w f a o : Nat} (h : Stk (ba e C) cs w f a o N) (u : Term) (r : List Term) : ∃ N' u' r',
    Stk (ba e C) cs w f (a + 1) (o + 1) N' ∧ Hd (147 + 2 * (w + f) + 22 * a + 2 * o) (on (gop ⬝ pk2 N u) r) (on (C ⬝ pk2 N' u') r') := by
  obtain ⟨r₁, h1⟩ := push_rule d0 Rr (hq N u) r
  obtain ⟨x, h2⟩ := rr_rule (lam d0 (hq N u))
  have hp := h.pack u
  obtain ⟨r₂, h3⟩ := lam_rule d0 (hq N u) (nn (lam d0 (hq N u))) (x :: r₁)
  obtain ⟨G, r₃, hG, h4⟩ := hp.ln _ (nn (lam d0 (hq N u))) _ r₂
  obtain ⟨r₄, h5⟩ := base_rule e C G r₃
  obtain ⟨q, r₅, h6⟩ := hG (J C ⬝ G) _ r₄
  obtain ⟨y, z, h7⟩ := ly_rule (ph d0 (hq N u)) (nn (lam d0 (hq N u))) (S ⬝ hq N u ⬝ Z1 (J (ph d0 (hq N u)) ⬝ nn (lam d0 (hq N u)))) (J C ⬝ G)
  obtain ⟨r₆, h8⟩ := lam_read d0 (hq N u) (lam d0 (hq N u)) (J C ⬝ G) _ (y :: z :: q :: r₅)
  obtain ⟨u', r', h9, h10⟩ := pop_run hp (nn (J C ⬝ G)) r₆
  exact ⟨_, u', r', h9, ((((((((h1.trans (h2.apps r₁)).trans h3).trans h4).trans h5).trans h6).trans (h7.apps (q :: r₅))).trans h8).trans h10).cast (by omega)⟩

/-- The step of the `j`-th call, from `0`, with `k` codes below. -/
def tq (k : Nat) : Nat → Nat
  | 0 => 48 + 43 * k
  | j + 1 => tq k j + (147 + 86 * k + 24 * j)
/-- **The gaps.** -/
theorem gap2 (k j : Nat) : tq k (j + 1) - tq k j = 147 + 86 * k + 24 * j := Nat.add_sub_cancel_left _ _
theorem tq_closed (k : Nat) : ∀ j, tq k j = 48 + 43 * k + (147 + 86 * k) * j + 12 * (j * (j - 1))
  | 0 => by simp [tq]
  | j + 1 => by
    show tq k j + (147 + 86 * k + 24 * j) = _
    rw [tq_closed k j, Nat.mul_succ (147 + 86 * k) j, Nat.add_sub_cancel]
    cases j with
    | zero => omega
    | succ q =>
      rw [Nat.add_sub_cancel]
      have : (q + 1 + 1) * (q + 1) = (q + 1) * q + 2 * (q + 1) := by rw [Nat.mul_comm (q + 1 + 1), Nat.mul_succ, Nat.mul_succ]; omega
      omega
theorem tq_ge (k : Nat) : ∀ j, j < tq k j
  | 0 => by show 0 < 48 + 43 * k; omega
  | j + 1 => by have := tq_ge k j; show j + 1 < tq k j + _; omega

/-- **The loop**: before every round the packet holds a stack with the codes `cs`. -/
theorem loop2 (e : Term) (cs : List Term) (r : List Term) : ∀ j, ∃ N u r', Stk (ba e gop) cs (37 * cs.length) (6 * cs.length) j j N ∧
    Hd (tq cs.length j) (on (F2 ⬝ st (ba e gop) cs) r) (on (gop ⬝ pk2 N u) r')
  | 0 =>
    let ⟨u, r', h⟩ := launchS (stk_st (ba e gop) cs) r
    ⟨_, u, r', stk_st _ cs, h.cast (by show _ = 48 + 43 * cs.length; omega)⟩
  | j + 1 =>
    let ⟨_, u, r₁, hs, h1⟩ := loop2 e cs r j
    let ⟨N', u', r', hs', h2⟩ := round2 hs u r₁
    ⟨N', u', r', hs', (h1.trans h2).cast (by show _ = tq cs.length j + (147 + 86 * cs.length + 24 * j); omega)⟩
/-- **The stack below has the old codes**: after `j` rounds `rdt` on the packet calls the top code of the start, with a rest that is a stack with the remaining codes. -/
theorem still_there (e c : Term) (cs : List Term) (r : List Term) (j : Nat) : ∃ N u r₁, Hd (tq (cs.length + 1) j) (on (F2 ⬝ st (ba e gop) (c :: cs)) r) (on (gop ⬝ pk2 N u) r₁) ∧
    ∃ N' w f a o v r', Stk (ba e gop) cs w f a o N' ∧ Hd (35 + 43 * (cs.length + 1) + 8 * j) (on (rdt ⬝ pk2 N u) r₁) (on (c ⬝ nn v ⬝ (S ⬝ N' ⬝ nn v)) r') := by
  obtain ⟨N, u, r₁, hs, h⟩ := loop2 e (c :: cs) r j
  obtain ⟨N', w, f, a, o, h1, _, _, h2⟩ := read_top hs
  obtain ⟨v, r', h3⟩ := h2 u r₁
  exact ⟨N, u, r₁, h, N', w, f, a, o, v, r', h1, h3.cast (by rw [List.length_cons]; omega)⟩

/-- The closed start. -/
def st2 : Term := F2 ⬝ ba S gop
/-- **Pure S, 93 leaves, endless.** -/
theorem closed2 : PureS st2 ∧ TransferLoop.sz st2 = 93 ∧ TransferLoop.sz gop = 62 ∧ Race.Endless st2 :=
  ⟨by repeat constructor, rfl, rfl, fun j =>
    let ⟨_, _, _, _, h⟩ := loop2 S [] [] j
    h.iter.2 j (tq_ge 0 j)⟩
theorem pure_gop : PureS gop := by repeat constructor

/-- **One written occurrence of the program serves every round**: with the label in the base, the `j`-th call, from `0`, is at step `tq k j`, on the packet of a stack with the codes `cs`. -/
theorem calls2 (e : Term) (cs : List Term) : ∀ j, ∃ N u r, Stk (ba e K) cs (37 * cs.length) (6 * cs.length) j j N ∧
    Run gop j (tq cs.length j) (F2 ⬝ st (ba e K) cs) (on (K ⬝ pk2 N u) r)
  | 0 =>
    let ⟨u, r', h⟩ := launchS (stk_st (ba e K) cs) []
    ⟨_, u, r', stk_st _ cs, .hd (h.cast (by show _ = 48 + 43 * cs.length; omega))⟩
  | j + 1 => by
    obtain ⟨N, u, r, hs, h⟩ := calls2 e cs j
    obtain ⟨N', u', r', hs', h2⟩ := round2 hs u r
    have h1 := h.next (ReturnBase.hdK_eq r (K ⬝ pk2 N u))
    rw [unl_on] at h1
    have h3 := h1.snoc h2
    have e1 : tq cs.length j + (147 + 2 * (37 * cs.length + 6 * cs.length) + 22 * j + 2 * j) = tq cs.length (j + 1) := by
      show _ = tq cs.length j + (147 + 86 * cs.length + 24 * j); omega
    rw [e1] at h3
    exact ⟨N', u', r', hs', h3⟩
/-- **No other calls.** -/
theorem times2 {e : Term} {cs : List Term} {i q n : Nat} {v : Term} (h : Run gop q n (F2 ⬝ st (ba e K) cs) v) :
    (q ≤ i → n ≤ tq cs.length i) ∧ (i < q → tq cs.length i ≤ n) := by
  obtain ⟨N, u, r, _, e⟩ := calls2 e cs i
  exact ⟨fun hq => h.le (e.next (ReturnBase.hdK_eq r (K ⬝ pk2 N u))) (by omega), fun hq => e.le h hq⟩
/-- Without the label, and with no codes below, this is the head run of the closed start. -/
theorem er2 {q n : Nat} {v : Term} (h : Run gop q n (F2 ⬝ st (ba S K) []) v) : Hd n st2 (er gop I v) := h.er I pure_gop

end TruePop
