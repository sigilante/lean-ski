import Ski.CodedLetter
open Term HnfS

/-!
# One written occurrence of a program, called in every round while the number grows (UNIV-P4-FEEDBACK §135)

Notes: `notes/UNIV-P4-FEEDBACK.md` §135; `notes/checks/univ/fb166_reuse.py`.

**Setting.**  Plain head reduction; `Hd n t t'` is a run of `n` head steps, `on t r` is `t` applied to the list `r`.  `J e = S (S S e)`, `U A M = S (S M) A`, `wl` is the letter of `OwnRacer`.  All letters `N, A, C, G, y, z, u, e` below are arbitrary terms unless said otherwise.

* **The letter** (`x_rule`): `xl N = wl (S (S N))` comes to `N (V (A V)) ⋯` in `15` steps, with `V = S (J (S (S N)) A)`.
* **The base** (`base_rule`): `ba e C = U (J C) (J e (S S))` comes to `G n (C n (G n)) ⋯` in `10` steps, with `n = S S (J C G)`.  So the visitor `n` holds `C`.
* **The fall** (`fall`): what a letter has written lets `n` through to `A`, in `6` steps, for every `n = S S u`.  `Falls p A B` says this in general: `A n ⋯` comes to `B n ⋯` in `p` steps, for every such `n` and with an entry below.
* **The bottom** (`bot_rule`): `bt e y` on the visitor `n = S S u`, `u = J C G`, of the base comes to `C (pk e y u) (G (pk e y u)) ⋯` in `32` steps, whatever lies below.  `pk e y u = S (rs e y u)` holds `y`.
* **Numbers** (`Nx`): `Nx b k y` says what `y` does on **every** visitor `A`: in `26 k` steps it comes to `b G ⋯`, and `G` falls to `A` in `8 k` steps.  `Nx.next`: if `y` is a number `k`, then `xl (rs e y u)` is a number `k + 1`, on the same base.
  `index`: on a base `ba e C` the index is determined by the term.
* **The interface** (`reach`).  Let `y` be a number `k` on the base `ba e C` and let `A` fall to `bt e z` in `p` steps.  Then `y A ⋯` comes to **`C (pk e z u) ⋯`** in `34 k + p + 42` steps.  The program `C` and the term `z` are arbitrary.
  `reach_lit` gives what `C` gets in full: `C P (B P) ⋯` with `P = pk e z (J C B)`, where `B` is the term that the number has written and falls to `A`.  `round_lit`, `first_lit`: the same for a round and for the first call.  `data`: the program may be `q D` with data `D`; the base is then a fixed prefix on `D`.
* **A program that goes on** (`pr_rule`, `round`).  `pr e` takes `S a` to `xl a A'` in `46` steps, and `A'` falls to `bt e (xl a)` in `6`.  So on the packet of a number `k` it makes the number `k + 1` and comes to the program in the base of the number, with the packet of `k + 1`, in `128 + 34 k` steps.
  Here the base may hold **any** program `C`.
* **The closed loop** (`loop`, `closed`).  `st = ba S (pr S) (bt S (ba S (pr S)))` is pure S with `139` leaves and endless.  The `k`-th call of the program, counted from `0`, is at step `42 + 94 k + 17 k (k + 1)`, on the packet of a number `k`.
* **Which copy is called** (`back_at`, `back_times`, `front_once`).  The start has two written copies of the program.  A step of S copies, so no occurrence in a term of the run is called twice; *the copy that is called* is meant by descent: the called term is a descendant of one occurrence in the start, which is what a label shows.  With the label `K` in one of them (`SelfStop.Run`: the label is replaced by the program when it comes to the head, which takes no step), the front copy is called exactly once, at step `42`, and
  **the copy in the base inside the bottom is called in every later round**.  `back_er`, `front_er`: without the label this is the head run of `st`, step for step.

**What is new.**  In `SelfStop` and `Halve` each written occurrence of the program has at most one called descendant, so the rounds are paid for in advance; here one occurrence has a called descendant in every round but the first, while the number grows.  That code is used again for ever is not new:
* the closed counters `SelfCount` (17 leaves), `ReturnBase` (26 leaves) and `Register` (58 leaves, with a program slot in each letter and in the base);
* `SelfWrite.loop`: a code written once in the start is called in every round on the whole new state and writes the next layer itself;
* `OpenLetter.open_nest`: an arbitrary code gets the whole state as its first argument, for every depth;
* `RaceRound.loop`: a race in every round, with a verdict that does not change.

So neither "any program", nor "it gets the number in its first argument", nor "it puts on the next letter itself" is new by itself.  New are: the program stands in the base of a number and is fetched by a fall through what the number writes; the packet holds the number not yet run; the law of the
round holds for any program `C` in the base; and it is proved which occurrence is called.

**What this is not.**  That the number has one letter more in each round is due to the program `pr`, not to the place it stands in: another program there is called on the packet and may do anything.  There is no decision here and no exit: the number is carried and made larger, it is not read, and no step depends on it but the length of the round.  The numbers of the loop are not literal words of letters; they hold wrappers from earlier rounds, and are numbers by what they do (`Nx`).
The labels tell the two written copies apart; that a term equal to the program comes to the head at no other step is not claimed.  Nothing is said about universality.
-/

namespace SameCopy
open S10 ParityReader ParityStack SteeredLoop RaceRound OpenLetter OwnRacer SelfStop

/-- A run of one term, with a list of entries left, goes on over any list. -/
theorem over {n : Nat} {t v : Term} {l : List Term} (h : Hd n t (on v l)) (r : List Term) : Hd n (on t r) (on v (l ++ r)) := by
  have h1 := h.apps r
  rwa [show r.foldl Term.app (on v l) = on v (l ++ r) from List.foldl_append.symm] at h1

/-! ## The parts -/

/-- The letter. -/
def xl (N : Term) : Term := wl (S ⬝ (S ⬝ N))
/-- What it writes on `A`. -/
def gw (N A : Term) : Term := S ⬝ (J (S ⬝ (S ⬝ N)) ⬝ A) ⬝ (A ⬝ (S ⬝ (J (S ⬝ (S ⬝ N)) ⬝ A)))
/-- **The letter writes**, on any visitor. -/
theorem x_rule (N A : Term) (r : List Term) : ∃ r', Hd 15 (on (xl N ⬝ A) r) (on (N ⬝ gw N A) r') := by
  have h : ∃ l, Hd 15 (xl N ⬝ A) (on (N ⬝ gw N A) l) := ⟨[_, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-- The base with the program `C`. -/
def ba (e C : Term) : Term := U (J C) (J e ⬝ (S ⬝ S))
/-- The visitor it sends, for `u = J C G`. -/
def nn (u : Term) : Term := S ⬝ S ⬝ u
/-- **The base sends a visitor that holds `C`.** -/
theorem base_rule (e C G : Term) (r : List Term) : ∃ r', Hd 10 (on (ba e C ⬝ G) r) (on (G ⬝ nn (J C ⬝ G) ⬝ (C ⬝ nn (J C ⬝ G) ⬝ (G ⬝ nn (J C ⬝ G)))) r') := by
  have h : ∃ a b c, Hd 10 (ba e C ⬝ G) (G ⬝ nn (J C ⬝ G) ⬝ (C ⬝ nn (J C ⬝ G) ⬝ (G ⬝ nn (J C ⬝ G))) ⬝ a ⬝ b ⬝ c) := ⟨_, _, _, .of_runH rfl⟩
  obtain ⟨a, b, c, h⟩ := h
  exact ⟨a :: b :: c :: r, h.apps r⟩

/-- `A` lets every visitor `S S u`, with an entry below, through to `B`, in `p` steps. -/
def Falls (p : Nat) (A B : Term) : Prop := ∀ (u w : Term) (r : List Term), ∃ w' r', Hd p (on (A ⬝ nn u ⬝ w) r) (on (B ⬝ nn u ⬝ w') r')
theorem Falls.refl (A : Term) : Falls 0 A A := fun _ w r => ⟨w, r, .refl _⟩
theorem Falls.trans {p q : Nat} {A B D : Term} (h : Falls p A B) (h' : Falls q B D) : Falls (p + q) A D := fun u w r =>
  let ⟨_, _, h1⟩ := h u w r
  let ⟨w', r', h2⟩ := h' u _ _
  ⟨w', r', h1.trans h2⟩
/-- **The fall** through one written layer, for every visitor; the entry below is literal. -/
theorem fall_rule (N A u : Term) : ∃ a b, Hd 6 (gw N A ⬝ nn u) (A ⬝ nn u ⬝ (S ⬝ (S ⬝ N) ⬝ nn u ⬝ (A ⬝ nn u)) ⬝ a ⬝ b) := ⟨_, _, .of_runH rfl⟩
theorem fall (N A : Term) : Falls 6 (gw N A) A := fun u w r =>
  let ⟨a, b, h⟩ := fall_rule N A u
  ⟨_, a :: b :: w :: r, h.apps (w :: r)⟩
/-- A wrapper `S S u G` is passed in two steps. -/
theorem fall_wrap (v G : Term) : Falls 2 (nn v ⬝ G) G := fun u w r =>
  have h : Hd 2 (nn v ⬝ G ⬝ nn u) (G ⬝ nn u ⬝ (v ⬝ G ⬝ nn u)) := .of_runH rfl
  ⟨_, w :: r, h.apps (w :: r)⟩

/-- The bottom that holds `y`. -/
def bt (e y : Term) : Term := S ⬝ (S ⬝ g) ⬝ (S ⬝ (S ⬝ (J e ⬝ y)))
/-- The rest that holds `y`; it stands in for `y` in the next number. -/
def rs (e y u : Term) : Term := S ⬝ (S ⬝ (J e ⬝ y)) ⬝ nn u
/-- The packet that the program gets. -/
def pk (e y u : Term) : Term := S ⬝ rs e y u
/-- **The bottom calls the program** that the visitor holds, with the packet of `y`. -/
theorem bot_rule (e y C G w : Term) (r : List Term) : ∃ r',
    Hd 32 (on (bt e y ⬝ nn (J C ⬝ G) ⬝ w) r) (on (C ⬝ pk e y (J C ⬝ G) ⬝ (G ⬝ pk e y (J C ⬝ G))) r') := by
  have h : ∃ l, Hd 32 (bt e y ⬝ nn (J C ⬝ G)) (on (C ⬝ pk e y (J C ⬝ G) ⬝ (G ⬝ pk e y (J C ⬝ G))) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h (w :: r)⟩

/-! ## Numbers -/

/-- `y` is a number `k` on the base `b`: on every visitor `A` it comes to `b G` in `26 k` steps, and `G` falls to `A` in `8 k`. -/
def Nx (b : Term) (k : Nat) (y : Term) : Prop := ∀ (A : Term) (r : List Term), ∃ G r', Falls (8 * k) G A ∧ Hd (26 * k) (on (y ⬝ A) r) (on (b ⬝ G) r')
theorem Nx.zero (b : Term) : Nx b 0 b := fun A r => ⟨A, r, .refl A, .refl _⟩
/-- The rest that holds `y` hands a written layer on to `y`, under a wrapper. -/
theorem rest_rule (e y u N A : Term) (r : List Term) : ∃ r', Hd 11 (on (rs e y u ⬝ gw N A) r) (on (y ⬝ (nn u ⬝ gw N A)) r') := by
  have h : ∃ l, Hd 11 (rs e y u ⬝ gw N A) (on (y ⬝ (nn u ⬝ gw N A)) l) := ⟨[_, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **One letter more**, on the rest that holds `y`. -/
theorem Nx.next {b y : Term} {k : Nat} (h : Nx b k y) (e u : Term) : Nx b (k + 1) (xl (rs e y u)) := fun A r =>
  let ⟨r₁, h1⟩ := x_rule (rs e y u) A r
  let ⟨r₂, h2⟩ := rest_rule e y u (rs e y u) A r₁
  let ⟨B, r', hG, h3⟩ := h (nn u ⬝ gw (rs e y u) A) r₂
  ⟨B, r', hG.trans ((fall_wrap u _).trans (fall _ A)), ((h1.trans h2).trans h3).cast (by omega)⟩

/-- **The interface**: a number on the base `ba e C`, run on what falls to the bottom of `z`, calls `C` with the packet of `z`.  Any program `C`, any `z`. -/
theorem reach {e e' C y z A : Term} {k p : Nat} (h : Nx (ba e C) k y) (hA : Falls p A (bt e' z)) (r : List Term) :
    ∃ u r', Hd (34 * k + p + 42) (on (y ⬝ A) r) (on (C ⬝ pk e' z u) r') := by
  obtain ⟨B, r₁, hG, h1⟩ := h A r
  obtain ⟨r₂, h2⟩ := base_rule e C B r₁
  obtain ⟨w, r₃, h3⟩ := (hG.trans hA) (J C ⬝ B) _ r₂
  obtain ⟨r', h4⟩ := bot_rule e' z C B w r₃
  exact ⟨_, _ :: r', (((h1.trans h2).trans h3).trans h4).cast (by omega)⟩

/-- **What the program gets, in full**: the packet with `u = J C B`, and `B` on the packet as second entry; `B` is what the number has written, and falls to `A`. -/
theorem reach_lit {e e' C y z A : Term} {k p : Nat} (h : Nx (ba e C) k y) (hA : Falls p A (bt e' z)) (r : List Term) :
    ∃ B r', Falls (8 * k) B A ∧ Hd (34 * k + p + 42) (on (y ⬝ A) r) (on (C ⬝ pk e' z (J C ⬝ B) ⬝ (B ⬝ pk e' z (J C ⬝ B))) r') := by
  obtain ⟨B, r₁, hG, h1⟩ := h A r
  obtain ⟨r₂, h2⟩ := base_rule e C B r₁
  obtain ⟨w, r₃, h3⟩ := (hG.trans hA) (J C ⬝ B) _ r₂
  obtain ⟨r', h4⟩ := bot_rule e' z C B w r₃
  exact ⟨B, r', hG, (((h1.trans h2).trans h3).trans h4).cast (by omega)⟩

/-- **The index is determined by the term**, on a base of this kind. -/
theorem index {e C y : Term} {k k' : Nat} (h : Nx (ba e C) k y) (h' : Nx (ba e C) k' y) : k = k' := by
  have at' : ∀ {k}, Nx (ba e C) k y → ∃ v, Hd (34 * k + 10) (y ⬝ K) v ∧ hdS v = false := fun {k} h => by
    obtain ⟨B, r₁, hG, h1⟩ := h K []
    obtain ⟨r₂, h2⟩ := base_rule e C B r₁
    obtain ⟨w, r₃, h3⟩ := hG (J C ⬝ B) _ r₂
    exact ⟨_, ((h1.trans h2).trans h3).cast (by omega), ReturnBase.hdS_eq r₃ _⟩
  obtain ⟨v, e1, s1⟩ := at' h
  obtain ⟨v', e2, s2⟩ := at' h'
  have := hd_le e1 e2 s2
  have := hd_le e2 e1 s1
  omega

/-! ## The program that goes on -/

/-- The program: it puts a letter on the rest in its argument, makes the new bottom, and starts the round. -/
def pr (e : Term) : Term := U S (U (S ⬝ S) (U S (U (S ⬝ (S ⬝ g)) (U (J e) (U S (U S (U (S ⬝ (S ⬝ g)) (U (S ⬝ tau) g))))))))
/-- The visitor with which it starts. -/
def vs (e y : Term) : Term := S ⬝ (S ⬝ tau ⬝ bt e y) ⬝ (S ⬝ (S ⬝ (S ⬝ (J e ⬝ y)) ⬝ (S ⬝ (S ⬝ tau ⬝ bt e y))))
theorem fall_vs (e y : Term) : Falls 6 (vs e y) (bt e y) := fun u w r =>
  have h : ∃ a b c, Hd 6 (vs e y ⬝ nn u) (bt e y ⬝ nn u ⬝ a ⬝ b ⬝ c) := ⟨_, _, _, .of_runH rfl⟩
  let ⟨a, b, c, h⟩ := h
  ⟨a, b :: c :: w :: r, h.apps (w :: r)⟩
/-- **The program starts the next round**, on any argument `S a`: the new number is literally `xl a`. -/
theorem pr_rule (e a : Term) (r : List Term) : ∃ r', Hd 46 (on (pr e ⬝ (S ⬝ a)) r) (on (xl a ⬝ vs e (xl a)) r') := by
  have h : ∃ l, Hd 46 (pr e ⬝ (S ⬝ a)) (on (xl a ⬝ vs e (xl a)) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-- **A round**, for any program `C` in the base: from the packet of a number `k` to the call of `C` with the packet of a number `k + 1`. -/
theorem round {e C z : Term} {k : Nat} (h : Nx (ba e C) k z) (u : Term) (r : List Term) : ∃ u' r',
    Nx (ba e C) (k + 1) (xl (rs e z u)) ∧ Hd (128 + 34 * k) (on (pr e ⬝ pk e z u) r) (on (C ⬝ pk e (xl (rs e z u)) u') r') :=
  let ⟨r₁, h1⟩ := pr_rule e (rs e z u) r
  let ⟨u', r', h2⟩ := reach (h.next e u) (fall_vs e _) r₁
  ⟨u', r', h.next e u, (h1.trans h2).cast (by omega)⟩

/-- The round with what the program gets in full. -/
theorem round_lit {e C z : Term} {k : Nat} (h : Nx (ba e C) k z) (u : Term) (r : List Term) : ∃ B r', Falls (8 * (k + 1)) B (vs e (xl (rs e z u))) ∧
    Hd (128 + 34 * k) (on (pr e ⬝ pk e z u) r) (on (C ⬝ pk e (xl (rs e z u)) (J C ⬝ B) ⬝ (B ⬝ pk e (xl (rs e z u)) (J C ⬝ B))) r') :=
  let ⟨r₁, h1⟩ := pr_rule e (rs e z u) r
  let ⟨B, r', hB, h2⟩ := reach_lit (h.next e u) (fall_vs e _) r₁
  ⟨B, r', hB, (h1.trans h2).cast (by omega)⟩

/-- **The first call**: a base with the program `C` on the bottom of any `z`. -/
theorem first (e e' C z : Term) (r : List Term) : ∃ u r', Hd 42 (on (ba e C ⬝ bt e' z) r) (on (C ⬝ pk e' z u) r') :=
  let ⟨u, r', h⟩ := reach (Nx.zero (ba e C)) (Falls.refl (bt e' z)) r
  ⟨u, r', h.cast (by omega)⟩
/-- The first call with what the program gets in full. -/
theorem first_lit (e e' C z : Term) (r : List Term) : ∃ r',
    Hd 42 (on (ba e C ⬝ bt e' z) r) (on (C ⬝ pk e' z (J C ⬝ bt e' z) ⬝ (bt e' z ⬝ pk e' z (J C ⬝ bt e' z))) r') :=
  let ⟨_, h1⟩ := base_rule e C (bt e' z) r
  let ⟨r', h2⟩ := bot_rule e' z C (bt e' z) _ _
  ⟨r', h1.trans h2⟩
/-- **A program with data**: the base is a fixed prefix on `D`, and `q` gets `D` and the packet. -/
theorem data (e e' q D z : Term) (r : List Term) : ba e (q ⬝ D) = S ⬝ (S ⬝ (J e ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S ⬝ (q ⬝ D))) ∧
    ∃ u r', Hd 42 (on (S ⬝ (S ⬝ (J e ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S ⬝ (q ⬝ D))) ⬝ bt e' z) r) (on (q ⬝ D ⬝ pk e' z u) r') :=
  ⟨rfl, first e e' (q ⬝ D) z r⟩

/-! ## The closed loop -/

/-- The step of the `k`-th call, from `0`. -/
def tc (k : Nat) : Nat := 42 + 94 * k + 17 * (k * (k + 1))
theorem tc_succ (k : Nat) : tc (k + 1) = tc k + (128 + 34 * k) := by
  have : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * k + 2 := by rw [Nat.mul_succ, Nat.mul_comm (k + 1) (k + 1), Nat.succ_mul]; omega
  unfold tc; omega
theorem tc_ge (k : Nat) : k < tc k := by unfold tc; omega

/-- **Every call of the loop**: the program is on the packet of a number `k` at step `tc k`, for every `k`. -/
theorem loop (e : Term) (r : List Term) : ∀ k, ∃ z u r', Nx (ba e (pr e)) k z ∧ Hd (tc k) (on (ba e (pr e) ⬝ bt e (ba e (pr e))) r) (on (pr e ⬝ pk e z u) r')
  | 0 => let ⟨u, r', h⟩ := first e e (pr e) (ba e (pr e)) r; ⟨_, u, r', .zero _, h⟩
  | k + 1 =>
    let ⟨_, u, r₁, hz, h1⟩ := loop e r k
    let ⟨u', r', hz', h2⟩ := round hz u r₁
    ⟨_, u', r', hz', (h1.trans h2).cast (tc_succ k).symm⟩

/-- The closed start. -/
def st : Term := ba S (pr S) ⬝ bt S (ba S (pr S))
/-- **Pure S, 139 leaves, endless.** -/
theorem closed : PureS st ∧ TransferLoop.sz st = 139 ∧ TransferLoop.sz (pr S) = 52 ∧ Race.Endless st :=
  ⟨by repeat constructor, rfl, rfl, fun j =>
    let ⟨_, _, _, _, h⟩ := loop S [] j
    h.iter.2 j (tc_ge j)⟩

/-! ## Which copy is called -/

/-- The start with the label in the copy inside the bottom. -/
def back : Term := ba S (pr S) ⬝ bt S (ba S K)
/-- The start with the label in the front copy. -/
def front : Term := ba S K ⬝ bt S (ba S (pr S))

/-- **The copy inside the bottom is called in every round from the second on**: its `i`-th call, from `0`, is at step `tc (i + 1)`, on the packet of a number `i + 1`. -/
theorem back_at : ∀ i, ∃ z u r, Nx (ba S K) (i + 1) z ∧ Run (pr S) i (tc (i + 1)) back (on (K ⬝ pk S z u) r)
  | 0 =>
    let ⟨u, r₁, h1⟩ := first S S (pr S) (ba S K) []
    let ⟨u', r', hz, h2⟩ := round (Nx.zero (ba S K)) u r₁
    ⟨_, u', r', hz, .hd (h1.trans h2)⟩
  | i + 1 => by
    obtain ⟨z, u, r, hz, h⟩ := back_at i
    obtain ⟨u', r', hz', h2⟩ := round hz u r
    have h1 := h.next (ReturnBase.hdK_eq r (K ⬝ pk S z u))
    rw [unl_on] at h1
    refine ⟨_, u', r', hz', ?_⟩
    have := h1.snoc h2
    rwa [← tc_succ] at this
/-- **One call in each round**, and no others of this copy. -/
theorem back_times {i q n : Nat} {v : Term} (h : Run (pr S) q n back v) : (q ≤ i → n ≤ tc (i + 1)) ∧ (i < q → tc (i + 1) ≤ n) := by
  obtain ⟨z, u, r, _, e⟩ := back_at i
  exact ⟨fun hq => h.le (e.next (ReturnBase.hdK_eq r (K ⬝ pk S z u))) (by omega), fun hq => e.le h hq⟩

/-- The front copy is called at step `42`, and the run goes on for ever after it. -/
theorem front_at : (∃ u r, Hd 42 front (on (K ⬝ pk S (ba S (pr S)) u) r)) ∧ ∀ k, ∃ v, Run (pr S) 1 (tc k) front v := by
  obtain ⟨u, r, h⟩ := first S S K (ba S (pr S)) []
  have h1 := (Run.hd (C := pr S) h).next (ReturnBase.hdK_eq r (K ⬝ pk S (ba S (pr S)) u))
  rw [unl_on] at h1
  refine ⟨⟨u, r, h⟩, fun k => ?_⟩
  have : ∀ k, ∃ z u r', Nx (ba S (pr S)) k z ∧ Run (pr S) 1 (tc k) front (on (pr S ⬝ pk S z u) r') := fun k => by
    induction k with
    | zero => exact ⟨_, u, r, .zero _, h1⟩
    | succ k ih =>
      obtain ⟨z, u, r, hz, h⟩ := ih
      obtain ⟨u', r', hz', h2⟩ := round hz u r
      exact ⟨_, u', r', hz', tc_succ k ▸ h.snoc h2⟩
  obtain ⟨_, _, _, _, h⟩ := this k
  exact ⟨_, h⟩
/-- **The front copy is called only once.** -/
theorem front_once {q n : Nat} {v : Term} (h : Run (pr S) q n front v) : q ≤ 1 := by
  refine Nat.le_of_not_lt fun hq => ?_
  obtain ⟨_, e⟩ := front_at.2 n
  have := e.le h hq
  have := tc_ge n
  omega

theorem pure_pr : PureS (pr S) := by repeat constructor
/-- Without the label both are the head run of `st`, step for step. -/
theorem back_er {q n : Nat} {v : Term} (h : Run (pr S) q n back v) : Hd n st (er (pr S) I v) := h.er I pure_pr
theorem front_er {q n : Nat} {v : Term} (h : Run (pr S) q n front v) : Hd n st (er (pr S) I v) := h.er I pure_pr

end SameCopy
