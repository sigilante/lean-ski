import Ski.SameCopy
import Ski.Travel
import Ski.EvenOdd
open Term HnfS

/-!
# A program that reads the oldest letter of its number (UNIV-P4-FEEDBACK §139)

Notes: `notes/UNIV-P4-FEEDBACK.md` §135, §139; `notes/checks/univ/fb173_reader.py`.

**Setting.**  As in `SameCopy`: the program in the base of a number is called on a packet `pk e y u` that holds the number `y`.  There the number is carried and not read.  Here a program reads it.  All of `c, D, N, A, e, e', u, v, R` are arbitrary terms.

* **Letters** (`Sy`).  Beside `xl N` there is a letter with a free code, `jl c N = U (J c) N`; it writes the layer `J c A`.  The codes are `c` and, for `xl N`, `S (S N)`.  `Qu b w f ss y`: `y` is a word with the letters `ss`, **oldest first** (the oldest is next to the base `b`), each put on the rest
  that a packet holds.  A program does this with `xl`; it cannot do it with `jl` (`ReadReturn.no_jl`), so words with letters `jl` are given words.  On every visitor `A` it comes to the base in `w` steps (`12` for a letter `jl`, `26` for `xl`), and what it has written (`Ly`) lets the visitor of the base fall to `A` in `f` steps (`7` and `8`).
* **The reader** `Wk D`, `13` leaves besides `D` (`size`).  It turns the visitor `n = S S v` of the base into `S n`.  On a layer this visitor calls the code of the layer, with the rest of the layers as second argument (`read_layer`).  `Pass m c`: the code `c` hands over to that second argument, in `m` steps.
* **The oldest letter that does not pass is called** (`reads`).  Let the base hold `Wk D`, and let the letters be `cs ++ s :: qs` where all of `cs` pass, in `t` steps altogether with the reading (`PassL`).  Then `Wk D (pk e y u) R ⋯` comes to **`c (S n) (G' (S n)) ⋯`**, `c` the code of `s`, in `64 + w + f + t + 2 + h` steps
  (`h = 6` for `jl`, `7` for `xl`), whatever lies below `R`.  `reads_end`: if all letters pass, it comes to `D (S n) ⋯` in `75 + w + f + t` steps.
* **What the called code gets**, literally: `n = S S (J (Wk D) G)`.
  - `G` is the whole written word, with its layers in the order of `ss`, the oldest outermost (`Ly ss (foot D e y u R) G`);
  - at its foot stands `foot D e y u R = S S u (qr D (pk e y u R))`: the packet, applied to `R`, under the inner part of the reader;
  - the program `Wk D` stands in `n` as the code of the letter on `G`; the base and the number itself are inside the packet, and in the codes of the letters `xl`;
  - the second argument is `G' (S n)` with `G'` the layers of the younger letters `qs`, on the same foot.
* **Codes that pass.**  `pass_o`: `S (S S S)`, in `3` steps.  `pass_x`: the code of a letter `xl` put on a word on any base `ba e' C`, in `29 + w + f` steps of that word.  An inert atom does not pass.
* **Called by a run** (`start_reads`, `start_end`).  The word `y` on the bottom that holds `y`, which is how a round begins, calls the reader in `42 + w + f` steps, and this calls the code.  For words of letters `jl` alone (`lw`, with `n` letters and `k` passing ones `S (S S S)` before `c`) the code `c` comes at step `114 + 38 n + 11 k`, and `D`
  at `117 + 49 n` (`line_reads`, `line_end`).
* **A verdict** (`verdict`, `line_stops`).  With marked letters (code `K`, inert) among passing ones, `K` comes to the head iff the word has a mark, for every word and every context.  `Line ws` is a closed start for the list of letters `ws`, over S and `K` (`line_SK`); its run stops iff there is a mark, and is endless
  otherwise.
* **What a count of letters `xl` hides** (`second_lost`).  Let a word on `ba e' C` be run through a packet, that is on a visitor `S S u z`, with `z` no tower.  Then the verdict is that of `z n (u z n)`: the second entry at the bottom, which holds the code of the youngest letter, and all below are lost.  The word can matter only through `G` inside `n`.

**What this is not.**  One walk shows one letter, the oldest that does not pass; the visitor carries no state from letter to letter.  Nothing is taken out of the word and nothing is marked as read, so a second walk would show the same letter.  The called code is arbitrary, but no code is given here that goes back to the program or
goes on with the number; the packet that it has in reach is already applied to `R`.  The words are given, and no program can put a letter `jl` on an unknown number (`ReadReturn.no_jl`); for symbols that a program can put on, see `ReadReturn`.  Whether a program can learn anything from a word of letters `xl` alone is open; no program that does is known.  Nothing is said about queues as machines, tag systems or universality.
-/

namespace OldestFirst
open S10 ParityReader ParityStack SteeredLoop RaceRound OpenLetter OwnRacer SelfStop SameCopy
open HeadTypes (Hits)

/-! ## Letters and layers -/

/-- A letter with a free code. -/
def jl (c N : Term) : Term := U (J c) N

/-- The two kinds of letters: with a free code `c`, and the letter `xl` on `N`. -/
inductive Sy
  | j (c : Term)
  | x (N : Term)
namespace Sy
/-- Its code. -/
def code : Sy → Term
  | j c => c
  | x N => S ⬝ (S ⬝ N)
/-- The layer that it writes on `A`. -/
def lay : Sy → Term → Term
  | j c, A => J c ⬝ A
  | x N, A => gw N A
/-- The steps of the fall through its layer. -/
def fl : Sy → Nat
  | j _ => 5
  | x _ => 6
/-- The steps of the reader from its layer to its code. -/
def hd : Sy → Nat
  | j _ => 6
  | x _ => 7
end Sy

/-- What a word has written on `A`: one layer for each letter, the oldest outermost, each under a wrapper `S S u`. -/
inductive Ly : List Sy → Term → Term → Prop
  | nil (A : Term) : Ly [] A A
  | cons {ss : List Sy} {A G : Term} (s : Sy) (u : Term) : Ly ss A G → Ly (s :: ss) A (nn u ⬝ s.lay G)
theorem Ly.snoc {ss : List Sy} {A B C : Term} {s : Sy} {u : Term} (h : Ly ss B A) (e : B = nn u ⬝ s.lay C) : Ly (ss ++ [s]) C A := by
  induction h with
  | nil _ => subst e; exact .cons s u (.nil C)
  | cons s' u' _ ih => exact .cons s' u' (ih e)

theorem fall_j (c A : Term) : Falls 5 (J c ⬝ A) A := fun u w r =>
  have h : ∃ a b, Hd 5 (J c ⬝ A ⬝ nn u) (A ⬝ nn u ⬝ a ⬝ b) := ⟨_, _, .of_runH rfl⟩
  let ⟨a, b, h⟩ := h
  ⟨a, b :: w :: r, h.apps (w :: r)⟩
theorem fall_lay (s : Sy) (u A : Term) : Falls (2 + s.fl) (nn u ⬝ s.lay A) A := (fall_wrap u _).trans (match s with
  | .j c => fall_j c A
  | .x N => fall N A)

/-! ## Words -/

/-- Words with the letters `ss`, oldest first, on the base `b`; each letter is put on the rest that a packet holds.  `w` steps to the base, `f` steps of the fall. -/
inductive Qu (b : Term) : Nat → Nat → List Sy → Term → Prop
  | base : Qu b 0 0 [] b
  | j {w f : Nat} {ss : List Sy} {y : Term} (c e u : Term) : Qu b w f ss y → Qu b (w + 12) (f + 7) (ss ++ [.j c]) (jl c (rs e y u))
  | x {w f : Nat} {ss : List Sy} {y : Term} (e u : Term) : Qu b w f ss y → Qu b (w + 26) (f + 8) (ss ++ [.x (rs e y u)]) (xl (rs e y u))

theorem jl_rest (c e y u A : Term) (r : List Term) : ∃ r', Hd 12 (on (jl c (rs e y u) ⬝ A) r) (on (y ⬝ (nn u ⬝ (J c ⬝ A))) r') := by
  have h : ∃ l, Hd 12 (jl c (rs e y u) ⬝ A) (on (y ⬝ (nn u ⬝ (J c ⬝ A))) l) := ⟨[_, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-- **A word writes its layers** on every visitor and comes to its base. -/
theorem Qu.run {b y : Term} {w f : Nat} {ss : List Sy} (h : Qu b w f ss y) : ∀ (A : Term) (r : List Term), ∃ G r', Ly ss A G ∧ Falls f G A ∧ Hd w (on (y ⬝ A) r) (on (b ⬝ G) r') := by
  induction h with
  | base => exact fun A r => ⟨A, r, .nil A, .refl A, .refl _⟩
  | j c e u _ ih =>
    intro A r
    obtain ⟨r₁, h1⟩ := jl_rest c e _ u A r
    obtain ⟨G, r', hG, hf, h2⟩ := ih (nn u ⬝ (J c ⬝ A)) r₁
    exact ⟨G, r', hG.snoc (s := .j c) rfl, hf.trans (fall_lay (.j c) u A), (h1.trans h2).cast (by omega)⟩
  | x e u _ ih =>
    intro A r
    obtain ⟨r₁, h1⟩ := x_rule (rs e _ u) A r
    obtain ⟨r₂, h2⟩ := rest_rule e _ u (rs e _ u) A r₁
    obtain ⟨G, r', hG, hf, h3⟩ := ih (nn u ⬝ gw (rs e _ u) A) r₂
    exact ⟨G, r', hG.snoc (s := .x _) rfl, hf.trans (fall_lay (.x _) u A), ((h1.trans h2).trans h3).cast (by omega)⟩
/-- It comes through its base to the foot `A`, with the visitor of the base. -/
theorem Qu.down {e' C y : Term} {w f : Nat} {ss : List Sy} (h : Qu (ba e' C) w f ss y) (A : Term) (r : List Term) :
    ∃ G z r', Ly ss A G ∧ Hd (w + 10 + f) (on (y ⬝ A) r) (on (A ⬝ nn (J C ⬝ G) ⬝ z) r') := by
  obtain ⟨G, r₁, hG, hf, h1⟩ := h.run A r
  obtain ⟨r₂, h2⟩ := base_rule e' C G r₁
  obtain ⟨z, r₃, h3⟩ := hf (J C ⬝ G) _ r₂
  exact ⟨G, z, r₃, hG, (h1.trans h2).trans h3⟩

/-! ## The visitor that reads -/

/-- The visitor: `S n` for `n = S S v`. -/
def vr (v : Term) : Term := S ⬝ nn v
/-- **On a layer it calls the code**, with the rest of the layers as second argument. -/
theorem read_layer (s : Sy) (u A v : Term) (r : List Term) : ∃ r', Hd (2 + s.hd) (on (nn u ⬝ s.lay A ⬝ vr v) r) (on (s.code ⬝ vr v ⬝ (A ⬝ vr v)) r') := by
  have h : ∃ l, Hd (2 + s.hd) (nn u ⬝ s.lay A ⬝ vr v) (on (s.code ⬝ vr v ⬝ (A ⬝ vr v)) l) := by
    cases s with
    | j c => exact ⟨[_, _, _], .of_runH rfl⟩
    | x N => exact ⟨[_, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-- The code `c` hands the visitor's place over to its second argument, in `m` steps. -/
def Pass (m : Nat) (c : Term) : Prop := ∀ (v x : Term) (r : List Term), ∃ r', Hd m (on (c ⬝ vr v ⬝ x) r) (on x r')
/-- All these letters pass; `t` steps altogether, with the reading. -/
inductive PassL : Nat → List Sy → Prop
  | nil : PassL 0 []
  | cons {m t : Nat} {s : Sy} {ss : List Sy} : Pass m s.code → PassL t ss → PassL (2 + s.hd + m + t) (s :: ss)

/-- **Through letters that pass.** -/
theorem Ly.through {ps qs : List Sy} {A : Term} {t : Nat} (hp : PassL t ps) : ∀ {G : Term}, Ly (ps ++ qs) A G → ∀ (v : Term) (r : List Term),
    ∃ G' r', Ly qs A G' ∧ Hd t (on (G ⬝ vr v) r) (on (G' ⬝ vr v) r') := by
  induction hp with
  | nil => exact fun h v r => ⟨_, r, h, .refl _⟩
  | @cons _ _ s _ h1 _ ih =>
    intro G h v r
    cases h with
    | cons _ u h =>
      obtain ⟨r₁, e1⟩ := read_layer s u _ v r
      obtain ⟨r₂, e2⟩ := h1 v _ r₁
      obtain ⟨G', r', hG, e3⟩ := ih h v r₂
      exact ⟨G', r', hG, (e1.trans e2).trans e3⟩

/-! ## The reader -/

/-- Its inner part. -/
def qr (D : Term) : Term := S ⬝ (S ⬝ g ⬝ D)
/-- **The reader**, with the exit `D`. -/
def Wk (D : Term) : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ qr D))
theorem size (D : Term) : TransferLoop.sz (Wk D) = 13 + TransferLoop.sz D := by
  simp only [Wk, qr, g, TransferLoop.sz]; omega
/-- The foot of the word that it lets the number write. -/
def foot (D e y u R : Term) : Term := nn u ⬝ (qr D ⬝ (pk e y u ⬝ R))

theorem sends (D e y u R : Term) (r : List Term) : ∃ r', Hd 20 (on (Wk D ⬝ pk e y u ⬝ R) r) (on (y ⬝ foot D e y u R) r') := by
  have h : ∃ l, Hd 20 (Wk D ⬝ pk e y u ⬝ R) (on (y ⬝ foot D e y u R) l) := ⟨[_, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem turns (D e y u R G z : Term) (r : List Term) : ∃ r', Hd 34 (on (foot D e y u R ⬝ nn (J (Wk D) ⬝ G) ⬝ z) r) (on (G ⬝ vr (J (Wk D) ⬝ G)) r') := by
  have h : ∃ l, Hd 34 (foot D e y u R ⬝ nn (J (Wk D) ⬝ G)) (on (G ⬝ vr (J (Wk D) ⬝ G)) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h (z :: r)⟩
theorem leaves (D e y u R v : Term) (r : List Term) : ∃ r', Hd 11 (on (foot D e y u R ⬝ vr v) r) (on (D ⬝ vr v) r') := by
  have h : ∃ l, Hd 11 (foot D e y u R ⬝ vr v) (on (D ⬝ vr v) l) := ⟨[_, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-- The reader lets its number write, and starts the reading visitor on the word. -/
theorem enter {D e e' y : Term} {w f : Nat} {ss : List Sy} (h : Qu (ba e' (Wk D)) w f ss y) (u R : Term) (r : List Term) :
    ∃ G r', Ly ss (foot D e y u R) G ∧ Hd (64 + w + f) (on (Wk D ⬝ pk e y u ⬝ R) r) (on (G ⬝ vr (J (Wk D) ⬝ G)) r') := by
  obtain ⟨r₁, h1⟩ := sends D e y u R r
  obtain ⟨G, z, r₂, hG, h2⟩ := h.down (foot D e y u R) r₁
  obtain ⟨r', h3⟩ := turns D e y u R G z r₂
  exact ⟨G, r', hG, ((h1.trans h2).trans h3).cast (by omega)⟩

/-- **The reader calls the code of the oldest letter that does not pass**, in any context.  `G` is the whole written word, `G'` the part of the younger letters. -/
theorem reads {D e e' y : Term} {w f t : Nat} {cs qs : List Sy} {s : Sy} (h : Qu (ba e' (Wk D)) w f (cs ++ s :: qs) y) (hp : PassL t cs) (u R : Term) (r : List Term) :
    ∃ G G' r', Ly (cs ++ s :: qs) (foot D e y u R) G ∧ Ly qs (foot D e y u R) G' ∧
      Hd (64 + w + f + t + (2 + s.hd)) (on (Wk D ⬝ pk e y u ⬝ R) r) (on (s.code ⬝ vr (J (Wk D) ⬝ G) ⬝ (G' ⬝ vr (J (Wk D) ⬝ G))) r') := by
  obtain ⟨G, r₁, hG, h1⟩ := enter (e := e) h u R r
  obtain ⟨G₁, r₂, hG₁, h2⟩ := hG.through hp (J (Wk D) ⬝ G) r₁
  cases hG₁ with
  | cons s u' hG' =>
    obtain ⟨r', h3⟩ := read_layer s u' _ (J (Wk D) ⬝ G) r₂
    exact ⟨G, _, r', hG, hG', (h1.trans h2).trans h3⟩
/-- **If all letters pass, the exit is called.** -/
theorem reads_end {D e e' y : Term} {w f t : Nat} {ss : List Sy} (h : Qu (ba e' (Wk D)) w f ss y) (hp : PassL t ss) (u R : Term) (r : List Term) :
    ∃ G r', Ly ss (foot D e y u R) G ∧ Hd (75 + w + f + t) (on (Wk D ⬝ pk e y u ⬝ R) r) (on (D ⬝ vr (J (Wk D) ⬝ G)) r') := by
  obtain ⟨G, r₁, hG, h1⟩ := enter (e := e) h u R r
  obtain ⟨G₁, r₂, hG₁, h2⟩ := Ly.through (qs := []) hp (by rwa [List.append_nil]) (J (Wk D) ⬝ G) r₁
  cases hG₁
  obtain ⟨r', h3⟩ := leaves D e y u R (J (Wk D) ⬝ G) r₂
  exact ⟨G, r', hG, ((h1.trans h2).trans h3).cast (by omega)⟩

/-! ## Codes that pass -/

/-- The passing code. -/
def o : Term := S ⬝ (S ⬝ S ⬝ S)
theorem pass_o : Pass 3 o := fun v x r =>
  have h : ∃ a b, Hd 3 (o ⬝ vr v ⬝ x) (x ⬝ a ⬝ b) := ⟨_, _, .of_runH rfl⟩
  let ⟨a, b, h⟩ := h
  ⟨a :: b :: r, h.apps r⟩
/-- **The code of a letter `xl` passes**, on a word on any base of this kind: it runs the word once. -/
theorem pass_x {e e' C y : Term} {w f : Nat} {ss : List Sy} (h : Qu (ba e' C) w f ss y) (u : Term) : Pass (29 + w + f) (Sy.x (rs e y u)).code := fun v x r => by
  have h1 : ∃ l, Hd 12 (S ⬝ (S ⬝ rs e y u) ⬝ vr v ⬝ x) (on (y ⬝ (nn u ⬝ (vr v ⬝ x))) l) := ⟨[_, _, _, _, _, _], .of_runH rfl⟩
  obtain ⟨l, h1⟩ := h1
  obtain ⟨G, z, r₁, _, h2⟩ := h.down (nn u ⬝ (vr v ⬝ x)) (l ++ r)
  have h3 : ∃ l, Hd 7 (nn u ⬝ (vr v ⬝ x) ⬝ nn (J C ⬝ G)) (on x l) := ⟨[_, _, _, _], .of_runH rfl⟩
  obtain ⟨l', h3⟩ := h3
  exact ⟨_, (((over h1 r).trans h2).trans (over h3 (z :: r₁))).cast (by omega)⟩

/-! ## Called by a run -/

/-- **A word on the bottom that holds it calls the program in its base**, with what the program gets in full. -/
theorem Qu.start {e' C y : Term} {w f : Nat} {ss : List Sy} (h : Qu (ba e' C) w f ss y) (e z : Term) (r : List Term) :
    ∃ B r', Ly ss (bt e z) B ∧ Hd (42 + w + f) (on (y ⬝ bt e z) r) (on (C ⬝ pk e z (J C ⬝ B) ⬝ (B ⬝ pk e z (J C ⬝ B))) r') := by
  obtain ⟨B, q, r₁, hB, h1⟩ := h.down (bt e z) r
  obtain ⟨r', h2⟩ := bot_rule e z C B q r₁
  exact ⟨B, r', hB, (h1.trans h2).cast (by omega)⟩
/-- **A round that begins with the word `y` calls the code of its oldest letter that does not pass.** -/
theorem start_reads {D e e' y : Term} {w f t : Nat} {cs qs : List Sy} {s : Sy} (h : Qu (ba e' (Wk D)) w f (cs ++ s :: qs) y) (hp : PassL t cs) (r : List Term) :
    ∃ v x r', Hd (108 + 2 * (w + f) + t + s.hd) (on (y ⬝ bt e y) r) (on (s.code ⬝ vr v ⬝ x) r') := by
  obtain ⟨B, r₁, _, h1⟩ := h.start e y r
  obtain ⟨G, G', r', _, _, h2⟩ := reads (e := e) h hp (J (Wk D) ⬝ B) (B ⬝ pk e y (J (Wk D) ⬝ B)) r₁
  exact ⟨_, _, r', (h1.trans h2).cast (by omega)⟩
theorem start_end {D e e' y : Term} {w f t : Nat} {ss : List Sy} (h : Qu (ba e' (Wk D)) w f ss y) (hp : PassL t ss) (r : List Term) :
    ∃ v r', Hd (117 + 2 * (w + f) + t) (on (y ⬝ bt e y) r) (on (D ⬝ vr v) r') := by
  obtain ⟨B, r₁, _, h1⟩ := h.start e y r
  obtain ⟨G, r', _, h2⟩ := reads_end (e := e) h hp (J (Wk D) ⬝ B) (B ⬝ pk e y (J (Wk D) ⬝ B)) r₁
  exact ⟨_, r', (h1.trans h2).cast (by omega)⟩

/-! ## Words of letters with free codes -/

/-- The word with the codes `cs`, oldest first, on `b`; the free places are filled with `S`. -/
def lw : Term → List Term → Term
  | b, [] => b
  | b, c :: cs => lw (jl c (rs S b S)) cs
theorem lw_qu {b : Term} : ∀ (cs : List Term) {w f : Nat} {ss : List Sy} {y : Term}, Qu b w f ss y → Qu b (w + 12 * cs.length) (f + 7 * cs.length) (ss ++ cs.map .j) (lw y cs)
  | [], _, _, _, _, h => by rw [List.map_nil, List.append_nil]; exact h
  | c :: cs, w, f, ss, y, h => by
    have := lw_qu cs (h.j c S S)
    rw [List.append_assoc] at this
    rw [List.length_cons, show w + 12 * (cs.length + 1) = w + 12 + 12 * cs.length by omega, show f + 7 * (cs.length + 1) = f + 7 + 7 * cs.length by omega]
    exact this
theorem lw_word (b : Term) (cs : List Term) : Qu b (12 * cs.length) (7 * cs.length) (cs.map .j) (lw b cs) := by
  have := lw_qu cs (Qu.base (b := b)); rwa [Nat.zero_add, Nat.zero_add] at this
theorem pass_os : ∀ k, PassL (11 * k) ((List.replicate k o).map .j)
  | 0 => .nil
  | k + 1 => by
    have := PassL.cons (s := .j o) pass_o (pass_os k)
    rw [show 11 * (k + 1) = 2 + Sy.hd (.j o) + 3 + 11 * k by simp only [Sy.hd]; omega]
    exact this

/-- The start: the word on the bottom that holds it, with the reader in the base. -/
def go (D : Term) (cs : List Term) : Term := lw (ba S (Wk D)) cs ⬝ bt S (lw (ba S (Wk D)) cs)
/-- **`k` passing letters, then `c`**: `c` is called at step `114 + 38 n + 11 k`, `n` the number of letters. -/
theorem line_reads (D c : Term) (k : Nat) (qs : List Term) (r : List Term) : ∃ v x r',
    Hd (114 + 38 * (k + 1 + qs.length) + 11 * k) (on (go D (List.replicate k o ++ c :: qs)) r) (on (c ⬝ vr v ⬝ x) r') := by
  have h := lw_word (ba S (Wk D)) (List.replicate k o ++ c :: qs)
  rw [List.map_append, List.map_cons] at h
  obtain ⟨v, x, r', h1⟩ := start_reads (e := S) h (pass_os k) r
  refine ⟨v, x, r', h1.cast ?_⟩
  simp only [List.length_append, List.length_replicate, List.length_cons, Sy.hd]; omega
/-- **All pass**: the exit comes at step `117 + 49 n`. -/
theorem line_end (D : Term) (k : Nat) (r : List Term) : ∃ v r', Hd (117 + 49 * k) (on (go D (List.replicate k o)) r) (on (D ⬝ vr v) r') := by
  obtain ⟨v, r', h1⟩ := start_end (e := S) (lw_word (ba S (Wk D)) (List.replicate k o)) (pass_os k) r
  exact ⟨v, r', h1.cast (by rw [List.length_replicate]; omega)⟩

/-! ## Verdicts -/

/-- Marked letters have the code `K`, the others pass. -/
def mk (b : Bool) : Term := if b then K else o
/-- A list without marks, or its first mark. -/
theorem split : ∀ ws : List Bool, (true ∉ ws ∧ ws.map mk = List.replicate ws.length o) ∨ (true ∈ ws ∧ ∃ k bs, ws.map mk = List.replicate k o ++ K :: bs)
  | [] => .inl ⟨fun h => (nomatch h), rfl⟩
  | true :: ws => .inr ⟨.head _, 0, ws.map mk, rfl⟩
  | false :: ws => match split ws with
    | .inl ⟨h, e⟩ => .inl ⟨fun h' => (match h' with | .tail _ h' => h h'), congrArg (o :: ·) e⟩
    | .inr ⟨h, k, bs, e⟩ => .inr ⟨.tail _ h, k + 1, bs, congrArg (o :: ·) e⟩

theorem not_hits {t v : Term} {n : Nat} (h : Hd n t v) (h1 : hdS v = false) (h2 : hdK v = false) : ¬ Hits t := fun ⟨m, w, h3, hk⟩ => by
  have hS : hdS w = false := Bool.eq_false_iff.2 fun hw => Bool.false_ne_true ((hdK_of_hdS hw).symm.trans hk)
  have e := Nat.le_antisymm (hd_le h h3 hS) (hd_le h3 h h1)
  subst e
  rw [← hd_same h h3, h2] at hk
  exact Bool.false_ne_true hk
/-- **`K` comes to the head iff the word has a mark**, for every word of such letters, every packet and every context; the exit is the inert atom `I`. -/
theorem verdict {e e' y : Term} {w f : Nat} {ws : List Bool} (h : Qu (ba e' (Wk I)) w f ((ws.map mk).map .j) y) (u R : Term) (r : List Term) :
    Hits (on (Wk I ⬝ pk e y u ⬝ R) r) ↔ true ∈ ws := by
  rcases split ws with ⟨hn, e1⟩ | ⟨ht, k, bs, e1⟩
  · rw [e1] at h
    obtain ⟨G, r', _, h1⟩ := reads_end (e := e) h (pass_os _) u R r
    exact ⟨fun hh => absurd hh (not_hits h1 (by rw [ReturnBase.hdS_eq]; rfl) (by rw [ReturnBase.hdK_eq]; rfl)), fun h => absurd h hn⟩
  · rw [e1, List.map_append, List.map_cons] at h
    obtain ⟨G, G', r', _, _, h1⟩ := reads (e := e) h (pass_os k) u R r
    exact ⟨fun _ => ht, fun _ => ⟨_, _, h1, ReturnBase.hdK_eq r' _⟩⟩

/-- **A closed start** for a list of letters; the exit `lp` runs for ever on any argument. -/
def Line (ws : List Bool) : Term := go EvenOdd.lp (ws.map mk)
/-- **The run stops iff the word has a mark**, `K` inert. -/
theorem line_stops (ws : List Bool) : Race.Stops (Line ws) ↔ true ∈ ws := by
  unfold Line
  rcases split ws with ⟨hn, e1⟩ | ⟨ht, k, bs, e1⟩
  · rw [e1]
    obtain ⟨v, r', h1⟩ := line_end EvenOdd.lp ws.length []
    exact ⟨fun hs => absurd hs (Race.Endless.of_hd h1 (EvenOdd.lp_endless _ r')).not_stops, fun h => absurd h hn⟩
  · rw [e1]
    obtain ⟨v, x, r', h1⟩ := line_reads EvenOdd.lp K k bs []
    exact ⟨fun _ => ht, fun _ => ⟨_, _, h1, .inl (ReturnBase.hdK_eq r' _)⟩⟩

theorem lw_SK : ∀ {cs : List Term} {b : Term}, Race.SK b → (∀ c ∈ cs, Race.SK c) → Race.SK (lw b cs)
  | [], _, hb, _ => hb
  | c :: cs, b, hb, hc => by
    have h := hc c (.head _)
    refine lw_SK (cs := cs) ?_ fun d hd => hc d (.tail _ hd)
    repeat first | exact hb | exact h | constructor
theorem line_SK (ws : List Bool) : Race.SK (Line ws) := by
  have h : Race.SK (lw (ba S (Wk EvenOdd.lp)) (ws.map mk)) := lw_SK (by repeat constructor) fun c hc => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hc
    cases b <;> repeat constructor
  unfold Line go
  refine .app h ?_
  repeat first | exact h | constructor

/-! ## What a count of letters `xl` hides -/

/-- **The second entry at the bottom is lost** when a word is run through a packet: for `z` no tower the verdict is that of `z n (u z n)`, whatever lies below. -/
theorem second_lost {e' C y : Term} {w f : Nat} {ss : List Sy} (h : Qu (ba e' C) w f ss y) (u z : Term) (hz : ¬ SlotToll.Tower z) (r : List Term) : ∃ G, Ly ss (nn u ⬝ z) G ∧
    (Hits (on (y ⬝ (nn u ⬝ z)) r) ↔ Hits (z ⬝ nn (J C ⬝ G) ⬝ (u ⬝ z ⬝ nn (J C ⬝ G)))) := by
  obtain ⟨G, q, r₁, hG, h1⟩ := h.down (nn u ⬝ z) r
  have h2 : Hd 2 (nn u ⬝ z ⬝ nn (J C ⬝ G)) (z ⬝ nn (J C ⬝ G) ⬝ (u ⬝ z ⬝ nn (J C ⬝ G))) := .of_runH rfl
  refine ⟨G, hG, (Forget.hits_hd (h1.trans (h2.apps (q :: r₁)))).trans ?_⟩
  exact Travel.two_hits hz (fun h => by cases h) (fun h => by cases h) (q :: r₁) []

end OldestFirst
