import Ski.SameCopy
import Ski.Travel
open Term HnfS

/-!
# Push a symbol, read it, put a dummy in its place; a program that reads the innermost symbol out of its packet (UNIV-P4-FEEDBACK §137)

Notes: `notes/UNIV-P4-FEEDBACK.md` §137; `notes/checks/univ/fb168_stack.py`.

**Setting.**  As in `SameCopy`: plain head reduction, `Hd n t t'` is a run of `n` head steps, `on t r` is `t` applied to the list `r`.  `ba e C` is the base with the program `C`, `nn u = S S u` the kind of visitor it sends, `bt e y` the bottom that holds `y`, `pk e y u = S (rs e y u)` the packet that the program gets.
All letters are arbitrary terms unless said otherwise; in particular the program `C` in the base and the programs `c` in the symbols are arbitrary.

* **The symbol** (`sym_rule`, `fall_ly`).  `xc c N = wl (th c (S (S N)))` comes to `N L ⋯` in `22` steps on every visitor `A`, with a layer `L = S (J k A) q`.  Every layer lets a visitor `S S u` through to `A` in `6` steps and leaves `k (S S u) (A (S S u))` as the entry below.  For a symbol, `k` holds `c`.
* **Numbers** (`Nu b w f y`): on every visitor `A`, `y` comes to `b G ⋯` in `w` steps, and `G` falls to `A` in `f` steps.  `Ln` asks this only for layers `A`.  A symbol (`Ln.sym`) or a dummy (`Ln.dummy`) on an `Ln` gives a `Nu`, with `22` and `6` steps more; the rest in a packet of a `Nu` is an `Ln` (`Nu.rest`), with `11` and `2` more.
  `syms`: a list of symbols on `b`, with `22` and `6` steps for each.
* **PUSH** (`push_rule`).  `push c M (S a)` goes to `M (xc c a) ⋯` in `15` steps, literally, for every `M`.  A packet has the form `S a`.
* **READ** (`read`, `read_syms`, `read_zero`).  Let `N` be an `Ln` on `ba e C`.  Then `rd (xc c N)` comes to **`c n (hold N n) ⋯`** in `63 + w + f` steps, `n = S S u`.  `hold N n = J (S (S N)) n` holds the rest `N`.  For `m` symbols below the top this is `63 + 28 m`.
  The symbols below are arbitrary and none of them comes to the head before (take them to be `K`).  On the bare base, `rd` comes to the program `C` at step `29` instead.  This is a branch of the run, but only for a number that is literally the bare base: after a POP there is a dummy on it, and `C` then gets `S S u`, which is no packet `S a`, so `push_rule` does not apply.
* **POP** (`dummy_rule`, `pop_rule`, `pop_run`, `reread`).  `pop e n (hold N n)` comes to the program `C` in the base of `N`, with the packet of the number `wl (hold N n)`, in `121 + w + f` steps.  This number is `N` with a dummy on it: the symbol is covered, not removed.
  A dummy costs the same `22` and `6` steps as a symbol, so **the number never gets shorter**, and the dummy is not blank: if `n` is the visitor of the READ, the reader on `wl (hold N n)` calls the same symbol again, with a holder of the same rest (`reread`, for the bare base below it).  `Nu` records steps and falling, not codes, so it does not see this.
* **The loop** (`half`, `round`, `loop`, `closed`).  `Cs e = push (pop e) rd` puts a symbol on the number in its packet and reads it; the symbol puts a dummy in its own place and calls the program in the base.  The start `st` is pure S with `219` leaves and endless.  The `k`-th call of the program, from `0`, is at step
  `42 + 225 k + 41 k (k - 1)`, and the symbol is called `91 + 41 k` steps later.
* **Which copies serve** (`prog_at`, `prog_times`, `prog_once`, `pop_at`, `pop_times`, `pop_once`).  The start has two written copies of the program, each with its own copy of `pop`.  With the label `K` in one of these four places at a time, the front copy of the program and its `pop` are called exactly once, and the two copies in the base
  inside the bottom are called exactly once in every later round.
* **What a visitor must be like to read through the entry at the bottom** (`arrive`, `only_top`, `hidden`, `hidden_packet`, `shown`, `shown_n`).  On a visitor `A`, a number with the top symbol `c` comes to `A n V ⋯`, and the code of the top symbol stands in `V`.  If `A` is no tower, nothing below `V` matters for whether `K` comes to the head.
  If `A = q x` and neither `q` nor `x` is a tower, `V` does not matter either.  This covers the visitors `S S v x` that the rest in a packet makes, if `x` is no tower.  But `n = S S u` holds all that was written, and so the code of the top symbol too: the verdict may still depend on `c`.
  For the visitors `S S v S` and `S S v` the top symbol **is** called, `49 + w + f` and `48 + w + f` steps after the start.
* **The holder** (`hold_rule`, `hold_rest`, `hold_hidden`).  `hold N n x` goes to `x (n x) Z`, and `Z` starts `N` on `x (n x)`.  So the next symbol is behind its entry as in `hidden`, unless `x` is a tower.
* **An older symbol is read** (`C0`, `inner`, `reads_inner`, `reads_after_pop`).  `C0` has `11` leaves.  It stands in the base `ba e C0`.  Called on the packet of any number on `xc d (ba e C0)`, with one entry below, it comes to `d x (hold (ba e C0) x) ⋯` in `122 + w + f` steps: the **innermost** symbol `d` is called.  From the start of a round with `m` symbols outside `d` this is at step `164 + 28 m`.
  It works through `n`: the visitor of the base goes through the written word once more.  In one run the top symbol `pop e'` is read and covered and then `d` is read, at step `390 + 84 m`.
* **A packet with `S y`** (`repair_write`, `repair_read`).  If the packet holds `S y` in the place of `y`, then `kp P = J P (S S (J P))` hands a written visitor on to `y` as a layer, in `25` steps, and a visitor `S S u'` as a term that holds it, in `22` steps.  No program that starts a round with such a packet is given.

**What this is not.**  There is one symbol in the closed loop and no choice: the run always pushes, reads and covers the same symbol, and each round leaves a dummy and a wrapper on the number.  Nothing is taken out of a number, so `pop` is no POP of a stack, and there is no test for a number whose symbols are all used up.
`C0` reads only the symbol next to the base; `d` gets a holder of the bare base, and a visitor `S (S S v)`, so `pop_run` does not apply to this call; the symbols outside `d` are not shown to be usable after it, and the run is not shown to come back to the program.  So this is neither a stack nor a queue.
No program with a table and no run with a choice between two symbols is given.  `repair_read` only shows that `y` is started.  Nothing is said about universality.
-/

namespace PushPop
open S10 ParityReader ParityStack SteeredLoop RaceRound OpenLetter OwnRacer SelfStop CodedLetter SameCopy

/-! ## Layers, symbols, numbers -/

/-- A written layer on `A` with the code `k`. -/
def ly (k A q : Term) : Term := S ⬝ (J k ⬝ A) ⬝ q
/-- The fall through a layer, with the entry below literal. -/
theorem ly_rule (k A q u : Term) : ∃ a b, Hd 6 (ly k A q ⬝ nn u) (A ⬝ nn u ⬝ (k ⬝ nn u ⬝ (A ⬝ nn u)) ⬝ a ⬝ b) := ⟨_, _, .of_runH rfl⟩
theorem fall_ly (k A q : Term) : Falls 6 (ly k A q) A := fun u w r =>
  let ⟨a, b, h⟩ := ly_rule k A q u
  ⟨_, a :: b :: w :: r, h.apps (w :: r)⟩

/-- The symbol with the program `c`. -/
def xc (c N : Term) : Term := wc c (S ⬝ (S ⬝ N))
/-- What it writes on `A`. -/
def sl (c N A : Term) : Term := ly (th c (S ⬝ (S ⬝ N))) A (S ⬝ c ⬝ J (S ⬝ (S ⬝ N)) ⬝ (S ⬝ (J (th c (S ⬝ (S ⬝ N))) ⬝ A)))
/-- **The symbol writes**, on any visitor. -/
theorem sym_rule (c N A : Term) (r : List Term) : ∃ r', Hd 22 (on (xc c N ⬝ A) r) (on (N ⬝ sl c N A) r') := by
  have h : ∃ l, Hd 22 (xc c N ⬝ A) (on (N ⬝ sl c N A) l) := ⟨[_, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-- What the program of a symbol gets as its second argument: it holds the rest `N`. -/
def hold (N n : Term) : Term := J (S ⬝ (S ⬝ N)) ⬝ n
/-- What the dummy `wl (hold N n)` writes on `A`. -/
def dl (N n A : Term) : Term := ly (hold N n) A (n ⬝ (S ⬝ (J (hold N n) ⬝ A)))
/-- **A dummy on `N`** acts as `N` with one more layer. -/
theorem dummy_rule (N u A : Term) (r : List Term) : ∃ r', Hd 22 (on (wl (hold N (nn u)) ⬝ A) r) (on (N ⬝ dl N (nn u) A) r') := by
  have h : ∃ l, Hd 22 (wl (hold N (nn u)) ⬝ A) (on (N ⬝ dl N (nn u) A) l) := ⟨[_, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-- A number on the base `b`: on every visitor `A` it comes to `b G` in `w` steps, and `G` falls to `A` in `f`. -/
def Nu (b : Term) (w f : Nat) (y : Term) : Prop := ∀ (A : Term) (r : List Term), ∃ G r', Falls f G A ∧ Hd w (on (y ⬝ A) r) (on (b ⬝ G) r')
/-- The same, asked only for layers. -/
def Ln (b : Term) (w f : Nat) (y : Term) : Prop := ∀ (k A q : Term) (r : List Term), ∃ G r', Falls f G (ly k A q) ∧ Hd w (on (y ⬝ ly k A q) r) (on (b ⬝ G) r')
theorem Nu.zero (b : Term) : Nu b 0 0 b := fun A r => ⟨A, r, .refl A, .refl _⟩
theorem Nu.ln {b y : Term} {w f : Nat} (h : Nu b w f y) : Ln b w f y := fun k A q r => h (ly k A q) r
/-- The numbers of `SameCopy` are numbers here. -/
theorem Nu.of_nx {b y : Term} {k : Nat} (h : Nx b k y) : Nu b (26 * k) (8 * k) y := h

/-- **A symbol on a number.** -/
theorem Ln.sym {b N : Term} {w f : Nat} (h : Ln b w f N) (c : Term) : Nu b (w + 22) (f + 6) (xc c N) := fun A r =>
  let ⟨r₁, h1⟩ := sym_rule c N A r
  let ⟨B, r', hG, h2⟩ := h _ A _ r₁
  ⟨B, r', hG.trans (fall_ly _ A _), (h1.trans h2).cast (Nat.add_comm _ _)⟩
/-- **A dummy on a number.** -/
theorem Ln.dummy {b N : Term} {w f : Nat} (h : Ln b w f N) (u : Term) : Nu b (w + 22) (f + 6) (wl (hold N (nn u))) := fun A r =>
  let ⟨r₁, h1⟩ := dummy_rule N u A r
  let ⟨B, r', hG, h2⟩ := h _ A _ r₁
  ⟨B, r', hG.trans (fall_ly _ A _), (h1.trans h2).cast (Nat.add_comm _ _)⟩
/-- The rest in a packet hands a layer on to the number, under a wrapper. -/
theorem rest_ly (e y u k A q : Term) (r : List Term) : ∃ r', Hd 11 (on (rs e y u ⬝ ly k A q) r) (on (y ⬝ (nn u ⬝ ly k A q)) r') := by
  have h : ∃ l, Hd 11 (rs e y u ⬝ ly k A q) (on (y ⬝ (nn u ⬝ ly k A q)) l) := ⟨[_, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **The rest in a packet** is a number for layers. -/
theorem Nu.rest {b y : Term} {w f : Nat} (h : Nu b w f y) (e u : Term) : Ln b (w + 11) (f + 2) (rs e y u) := fun k A q r =>
  let ⟨r₁, h1⟩ := rest_ly e y u k A q r
  let ⟨B, r', hG, h2⟩ := h (nn u ⬝ ly k A q) r₁
  ⟨B, r', hG.trans (fall_wrap u _), (h1.trans h2).cast (Nat.add_comm _ _)⟩

/-- A list of symbols on `b`, the outermost first. -/
def syms (b : Term) : List Term → Term
  | [] => b
  | c :: cs => xc c (syms b cs)
theorem nu_syms (b : Term) : ∀ cs, Nu b (22 * cs.length) (6 * cs.length) (syms b cs)
  | [] => .zero b
  | c :: cs => (nu_syms b cs).ln.sym c

/-- **The call of the program in the base**, as `SameCopy.reach`, for these numbers; there is at least one entry `s` below the packet. -/
theorem reach' {e e' C y z A : Term} {w f p : Nat} (h : Nu (ba e C) w f y) (hA : Falls p A (bt e' z)) (r : List Term) :
    ∃ u s r', Hd (w + f + p + 42) (on (y ⬝ A) r) (on (C ⬝ pk e' z u ⬝ s) r') := by
  obtain ⟨B, r₁, hG, h1⟩ := h A r
  obtain ⟨r₂, h2⟩ := base_rule e C B r₁
  obtain ⟨v, r₃, h3⟩ := (hG.trans hA) (J C ⬝ B) _ r₂
  obtain ⟨r', h4⟩ := bot_rule e' z C B v r₃
  exact ⟨_, _, r', (((h1.trans h2).trans h3).trans h4).cast (by omega)⟩
theorem reach {e e' C y z A : Term} {w f p : Nat} (h : Nu (ba e C) w f y) (hA : Falls p A (bt e' z)) (r : List Term) :
    ∃ u r', Hd (w + f + p + 42) (on (y ⬝ A) r) (on (C ⬝ pk e' z u) r') :=
  let ⟨u, s, r', h⟩ := reach' h hA r
  ⟨u, s :: r', h⟩

/-! ## PUSH -/

/-- Puts the symbol `c` on the number in a packet and goes on with `M`. -/
def push (c M : Term) : Term := U S (put c M)
/-- **PUSH**: the new number is literal, for every `c`, `M`, `a`. -/
theorem push_rule (c M a : Term) (r : List Term) : ∃ r', Hd 15 (on (push c M ⬝ (S ⬝ a)) r) (on (M ⬝ xc c a) r') := by
  have h : ∃ l, Hd 15 (push c M ⬝ (S ⬝ a)) (on (M ⬝ xc c a) l) := ⟨[_, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-! ## READ -/

/-- **Where the code of the top symbol is**: on any visitor `A`, a number with the symbol `c` on top comes to `A n V`, and `V` is that code on `n`. -/
theorem arrive {e C N : Term} {w f : Nat} (h : Ln (ba e C) w f N) (c A : Term) (r : List Term) : ∃ u r',
    Hd (38 + w + f) (on (xc c N ⬝ A) r) (on (A ⬝ nn u ⬝ (th c (S ⬝ (S ⬝ N)) ⬝ nn u ⬝ (A ⬝ nn u))) r') := by
  obtain ⟨r₁, h1⟩ := sym_rule c N A r
  obtain ⟨B, r₂, hG, h2⟩ := h _ A _ r₁
  obtain ⟨r₃, h3⟩ := base_rule e C B r₂
  obtain ⟨v, r₄, h4⟩ := hG (J C ⬝ B) _ r₃
  obtain ⟨a, b, h5⟩ := ly_rule (th c (S ⬝ (S ⬝ N))) A (S ⬝ c ⬝ J (S ⬝ (S ⬝ N)) ⬝ (S ⬝ (J (th c (S ⬝ (S ⬝ N))) ⬝ A))) (J C ⬝ B)
  have h := (((h1.trans h2).trans h3).trans h4).trans (h5.apps (v :: r₄))
  exact ⟨J C ⬝ B, a :: b :: v :: r₄, h.cast (by omega)⟩

/-- The reader: it starts a number on a visitor that runs its second entry. -/
def rd : Term := U (S ⬝ tau) g
theorem rd_rule (y : Term) (r : List Term) : ∃ r', Hd 15 (on (rd ⬝ y) r) (on (y ⬝ (S ⬝ (S ⬝ tau ⬝ y))) r') := by
  have h : ∃ l, Hd 15 (rd ⬝ y) (on (y ⬝ (S ⬝ (S ⬝ tau ⬝ y))) l) := ⟨[_, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem second (y n V : Term) : ∃ a b c, Hd 4 (S ⬝ (S ⬝ tau ⬝ y) ⬝ n ⬝ V) (V ⬝ a ⬝ b ⬝ c) := ⟨_, _, _, .of_runH rfl⟩

/-- **READ**: the program of the top symbol is called, and holds the rest in its second argument. -/
theorem read {e C N : Term} {w f : Nat} (h : Ln (ba e C) w f N) (c : Term) (r : List Term) : ∃ u r',
    Hd (63 + w + f) (on (rd ⬝ xc c N) r) (on (c ⬝ nn u ⬝ hold N (nn u)) r') := by
  obtain ⟨r₁, h1⟩ := rd_rule (xc c N) r
  obtain ⟨u, r₂, h2⟩ := arrive h c (S ⬝ (S ⬝ tau ⬝ xc c N)) r₁
  obtain ⟨a, b, d, h3⟩ := second (xc c N) (nn u) (th c (S ⬝ (S ⬝ N)) ⬝ nn u ⬝ (S ⬝ (S ⬝ tau ⬝ xc c N) ⬝ nn u))
  obtain ⟨r', h4⟩ := call c (S ⬝ (S ⬝ N)) u ((S ⬝ (S ⬝ tau ⬝ xc c N) ⬝ nn u) :: a :: b :: d :: r₂)
  exact ⟨u, r', (((h1.trans h2).trans (h3.apps r₂)).trans h4).cast (by omega)⟩
/-- **Only the top symbol is called**, whatever the symbols below are: `63 + 28 m` steps. -/
theorem read_syms (e C c : Term) (cs : List Term) (r : List Term) : ∃ u r',
    Hd (63 + 28 * cs.length) (on (rd ⬝ syms (ba e C) (c :: cs)) r) (on (c ⬝ nn u ⬝ hold (syms (ba e C) cs) (nn u)) r') :=
  let ⟨u, r', h⟩ := read (nu_syms (ba e C) cs).ln c r
  ⟨u, r', h.cast (by omega)⟩
/-- **On the bare base the program in it is called**, at step `29`. -/
theorem read_zero (e C : Term) (r : List Term) : ∃ u r', Hd 29 (on (rd ⬝ ba e C) r) (on (C ⬝ nn u) r') := by
  obtain ⟨r₁, h1⟩ := rd_rule (ba e C) r
  obtain ⟨r₂, h2⟩ := base_rule e C (S ⬝ (S ⬝ tau ⬝ ba e C)) r₁
  obtain ⟨a, b, d, h3⟩ := second (ba e C) (nn (J C ⬝ (S ⬝ (S ⬝ tau ⬝ ba e C)))) (C ⬝ nn (J C ⬝ (S ⬝ (S ⬝ tau ⬝ ba e C))) ⬝ (S ⬝ (S ⬝ tau ⬝ ba e C) ⬝ nn (J C ⬝ (S ⬝ (S ⬝ tau ⬝ ba e C)))))
  exact ⟨_, _ :: a :: b :: d :: r₂, (h1.trans h2).trans (h3.apps r₂)⟩

/-! ## POP -/

/-- The program of a symbol that puts a dummy in its own place and calls the program in the base. -/
def pop (e : Term) : Term := S ⬝ U (S ⬝ S) (U S (U (S ⬝ (S ⬝ g)) (U (J e) (U S (U S (U (S ⬝ (S ⬝ g)) rd))))))
/-- It starts the next round with the dummy on its second argument, for any arguments. -/
theorem pop_rule (e n E : Term) (r : List Term) : ∃ r', Hd 45 (on (pop e ⬝ n ⬝ E) r) (on (wl E ⬝ vs e (wl E)) r') := by
  have h : ∃ l, Hd 45 (pop e ⬝ n ⬝ E) (on (wl E ⬝ vs e (wl E)) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **POP**: the program in the base of `N` is called with the packet of `wl (hold N n)`: a dummy on `N`, in the place of the symbol.  This number is not shorter than the one that was read, and by `reread` the dummy can still call the symbol. -/
theorem pop_run' {e' C N : Term} {w f : Nat} (h : Ln (ba e' C) w f N) (e u : Term) (r : List Term) : ∃ u' s r',
    Hd (121 + w + f) (on (pop e ⬝ nn u ⬝ hold N (nn u)) r) (on (C ⬝ pk e (wl (hold N (nn u))) u' ⬝ s) r') :=
  let ⟨r₁, h1⟩ := pop_rule e (nn u) (hold N (nn u)) r
  let ⟨u', s, r', h2⟩ := reach' (h.dummy u) (fall_vs e _) r₁
  ⟨u', s, r', (h1.trans h2).cast (by omega)⟩
theorem pop_run {e' C N : Term} {w f : Nat} (h : Ln (ba e' C) w f N) (e u : Term) (r : List Term) : ∃ u' r',
    Nu (ba e' C) (w + 22) (f + 6) (wl (hold N (nn u))) ∧ Hd (121 + w + f) (on (pop e ⬝ nn u ⬝ hold N (nn u)) r) (on (C ⬝ pk e (wl (hold N (nn u))) u') r') :=
  let ⟨u', s, r', h1⟩ := pop_run' h e u r
  ⟨u', s :: r', h.dummy u, h1⟩

/-! ## The loop -/

/-- Push the symbol `c` and read. -/
def Cr (c : Term) : Term := push c rd
/-- The program of the loop. -/
def Cs (e : Term) : Term := Cr (pop e)
/-- **The first half of a round**: the symbol that was pushed is called. -/
theorem half {e C z : Term} {w f : Nat} (h : Nu (ba e C) w f z) (c u : Term) (r : List Term) : ∃ u' r',
    Hd (91 + w + f) (on (Cr c ⬝ pk e z u) r) (on (c ⬝ nn u' ⬝ hold (rs e z u) (nn u')) r') :=
  let ⟨r₁, h1⟩ := push_rule c rd (rs e z u) r
  let ⟨u', r', h2⟩ := read (h.rest e u) c r₁
  ⟨u', r', (h1.trans h2).cast (by omega)⟩
/-- **The second half**: it puts a dummy in its place and calls the program in the base. -/
theorem half' {e C z : Term} {w f : Nat} (h : Nu (ba e C) w f z) (u v : Term) (r : List Term) : ∃ z' u' r',
    Nu (ba e C) (w + 33) (f + 8) z' ∧ Hd (134 + w + f) (on (pop e ⬝ nn v ⬝ hold (rs e z u) (nn v)) r) (on (C ⬝ pk e z' u') r') :=
  let ⟨u', r', hz, h2⟩ := pop_run (h.rest e u) e v r
  ⟨_, u', r', hz, h2.cast (by omega)⟩
/-- **A round**, for any program `C` in the base. -/
theorem round {e C z : Term} {w f : Nat} (h : Nu (ba e C) w f z) (u : Term) (r : List Term) : ∃ z' u' r',
    Nu (ba e C) (w + 33) (f + 8) z' ∧ Hd (225 + 2 * (w + f)) (on (Cs e ⬝ pk e z u) r) (on (C ⬝ pk e z' u') r') :=
  let ⟨v, r₁, h1⟩ := half h (pop e) u r
  let ⟨z', u', r', hz, h2⟩ := half' h u v r₁
  ⟨z', u', r', hz, (h1.trans h2).cast (by omega)⟩
theorem first (e C z : Term) (r : List Term) : ∃ u r', Hd 42 (on (ba e C ⬝ bt e z) r) (on (C ⬝ pk e z u) r') := SameCopy.first e e C z r

/-- The step of the `k`-th call of the program, from `0`. -/
def tp (k : Nat) : Nat := 42 + 225 * k + 41 * (k * (k - 1))
/-- The step of the call of the symbol in that round. -/
def ts (k : Nat) : Nat := tp k + (91 + 41 * k)
theorem tp_succ (k : Nat) : tp (k + 1) = tp k + (225 + 2 * (33 * k + 8 * k)) := by
  have : (k + 1) * (k + 1 - 1) = k * (k - 1) + 2 * k := by
    cases k with
    | zero => rfl
    | succ k => simp only [Nat.add_sub_cancel]; rw [Nat.mul_comm (k + 1 + 1), Nat.mul_succ (k + 1) (k + 1), Nat.mul_succ (k + 1) k]; omega
  unfold tp; omega
theorem tp_ge (k : Nat) : k < tp k := by unfold tp; omega
theorem ts_succ (k : Nat) : tp (k + 1) = ts k + (134 + 33 * k + 8 * k) := by rw [tp_succ]; unfold ts; omega

/-- A number after `k` rounds. -/
abbrev Nk (b : Term) (k : Nat) (z : Term) : Prop := Nu b (33 * k) (8 * k) z

/-- **Every round of the loop.** -/
theorem loop (e : Term) (r : List Term) : ∀ k, ∃ z u r', Nk (ba e (Cs e)) k z ∧ Hd (tp k) (on (ba e (Cs e) ⬝ bt e (ba e (Cs e))) r) (on (Cs e ⬝ pk e z u) r')
  | 0 => let ⟨u, r', h⟩ := first e (Cs e) (ba e (Cs e)) r; ⟨_, u, r', .zero _, h⟩
  | k + 1 =>
    let ⟨_, u, r₁, hz, h1⟩ := loop e r k
    let ⟨z', u', r', hz', h2⟩ := round hz u r₁
    ⟨z', u', r', hz', (h1.trans h2).cast (tp_succ k).symm⟩
/-- In every round the symbol is called. -/
theorem loop_sym (e : Term) (r : List Term) (k : Nat) : ∃ N u r', Hd (ts k) (on (ba e (Cs e) ⬝ bt e (ba e (Cs e))) r) (on (pop e ⬝ nn u ⬝ hold N (nn u)) r') :=
  let ⟨_, u, r₁, hz, h1⟩ := loop e r k
  let ⟨v, r', h2⟩ := half hz (pop e) u r₁
  ⟨_, v, r', (h1.trans h2).cast (by unfold ts; omega)⟩

/-- The closed start. -/
def st : Term := ba S (Cs S) ⬝ bt S (ba S (Cs S))
/-- **Pure S, 219 leaves, endless.** -/
theorem closed : PureS st ∧ TransferLoop.sz st = 219 ∧ TransferLoop.sz (Cs S) = 92 ∧ TransferLoop.sz (pop S) = 50 ∧ Race.Endless st :=
  ⟨by repeat constructor, rfl, rfl, rfl, fun j =>
    let ⟨_, _, _, _, h⟩ := loop S [] j
    h.iter.2 j (tp_ge j)⟩

/-! ## Which copies serve -/

theorem call_K {C : Term} {q n : Nat} {t a : Term} {r : List Term} (h : Run C q n t (on (K ⬝ a) r)) : Run C (q + 1) n t (on (C ⬝ a) r) := by
  have := h.next (ReturnBase.hdK_eq r (K ⬝ a))
  rwa [unl_on] at this
theorem call_K2 {C : Term} {q n : Nat} {t a b : Term} {r : List Term} (h : Run C q n t (on (K ⬝ a ⬝ b) r)) : Run C (q + 1) n t (on (C ⬝ a ⬝ b) r) := by
  have := h.next (ReturnBase.hdK_eq r (K ⬝ a ⬝ b))
  rwa [unl_on] at this
/-- A label that is called once by step `n₀`, in a run that then goes on for ever, is called only once. -/
theorem once {C t : Term} (h : ∀ k, ∃ n v, k < n ∧ Run C 1 n t v) {q n : Nat} {v : Term} (h' : Run C q n t v) : q ≤ 1 := by
  refine Nat.le_of_not_lt fun hq => ?_
  obtain ⟨m, _, hm, e⟩ := h n
  have := e.le h' hq
  omega

/-- The label in the program inside the bottom. -/
def progB : Term := ba S (Cs S) ⬝ bt S (ba S K)
/-- The label in the front program. -/
def progF : Term := ba S K ⬝ bt S (ba S (Cs S))
/-- The label in the symbol of the program inside the bottom. -/
def popB : Term := ba S (Cs S) ⬝ bt S (ba S (Cr K))
/-- The label in the symbol of the front program. -/
def popF : Term := ba S (Cr K) ⬝ bt S (ba S (Cs S))

/-- **The program inside the bottom is called in every round from the second on.** -/
theorem prog_at : ∀ i, ∃ z u r, Nk (ba S K) (i + 1) z ∧ Run (Cs S) i (tp (i + 1)) progB (on (K ⬝ pk S z u) r)
  | 0 =>
    let ⟨u, r₁, h1⟩ := first S (Cs S) (ba S K) []
    let ⟨z, u', r', hz, h2⟩ := round (Nu.zero (ba S K)) u r₁
    ⟨z, u', r', hz, .hd (h1.trans h2)⟩
  | i + 1 =>
    let ⟨_, u, r, hz, h⟩ := prog_at i
    let ⟨z', u', r', hz', h2⟩ := round hz u r
    ⟨z', u', r', hz', tp_succ (i + 1) ▸ (call_K h).snoc h2⟩
/-- One call in each round, and no others of this copy. -/
theorem prog_times {i q n : Nat} {v : Term} (h : Run (Cs S) q n progB v) : (q ≤ i → n ≤ tp (i + 1)) ∧ (i < q → tp (i + 1) ≤ n) :=
  let ⟨_, _, _, _, e⟩ := prog_at i
  ⟨fun hq => h.le (call_K e) (by omega), fun hq => e.le h hq⟩

/-- **The symbol of the program inside the bottom is called in every round from the second on.** -/
theorem pop_at : ∀ i, ∃ z u v r, Nk (ba S (Cr K)) (i + 1) z ∧ Run (pop S) i (ts (i + 1)) popB (on (K ⬝ nn v ⬝ hold (rs S z u) (nn v)) r)
  | 0 =>
    let ⟨u, r₁, h1⟩ := first S (Cs S) (ba S (Cr K)) []
    let ⟨z, u', r₂, hz, h2⟩ := round (Nu.zero (ba S (Cr K))) u r₁
    let ⟨v, r', h3⟩ := half hz K u' r₂
    ⟨z, u', v, r', hz, .hd ((h1.trans h2).trans h3)⟩
  | i + 1 => by
    obtain ⟨z, u, v, r, hz, h⟩ := pop_at i
    obtain ⟨z', u', r₁, hz', h2⟩ := half' hz u v r
    obtain ⟨v', r', h3⟩ := half hz' K u' r₁
    refine ⟨z', u', v', r', hz', ?_⟩
    have := (call_K2 h).snoc (h2.trans h3)
    rwa [show ts (i + 1) + (134 + 33 * (i + 1) + 8 * (i + 1) + (91 + (33 * (i + 1) + 33) + (8 * (i + 1) + 8))) = ts (i + 1 + 1) by
      rw [show ts (i + 1 + 1) = tp (i + 1 + 1) + (91 + 41 * (i + 1 + 1)) from rfl, ts_succ]; omega] at this
/-- One call in each round, and no others of this copy. -/
theorem pop_times {i q n : Nat} {v : Term} (h : Run (pop S) q n popB v) : (q ≤ i → n ≤ ts (i + 1)) ∧ (i < q → ts (i + 1) ≤ n) :=
  let ⟨_, _, _, _, _, e⟩ := pop_at i
  ⟨fun hq => h.le (call_K2 e) (by omega), fun hq => e.le h hq⟩

/-- A run that has come to the program goes on for ever, in pure head steps. -/
theorem goes_on {z u : Term} {r : List Term} {k : Nat} (hz : Nk (ba S (Cs S)) k z) : ∀ j, ∃ m v, j ≤ m ∧ Hd m (on (Cs S ⬝ pk S z u) r) v := by
  have : ∀ j, ∃ m z' u' r', j ≤ m ∧ Nk (ba S (Cs S)) (k + j) z' ∧ Hd m (on (Cs S ⬝ pk S z u) r) (on (Cs S ⬝ pk S z' u') r') := fun j => by
    induction j with
    | zero => exact ⟨0, z, u, r, Nat.le_refl _, hz, .refl _⟩
    | succ j ih =>
      obtain ⟨m, z₁, u₁, r₁, hm, hz₁, h1⟩ := ih
      obtain ⟨z', u', r', hz', h2⟩ := round hz₁ u₁ r₁
      exact ⟨_, z', u', r', by omega, hz', h1.trans h2⟩
  exact fun j => let ⟨m, _, _, _, hm, _, h⟩ := this j; ⟨m, _, hm, h⟩

/-- **The front program is called once**, at step `42`. -/
theorem prog_first : ∃ u r, Hd 42 progF (on (K ⬝ pk S (ba S (Cs S)) u) r) := first S K (ba S (Cs S)) []
theorem prog_once {q n : Nat} {v : Term} (h : Run (Cs S) q n progF v) : q ≤ 1 :=
  let ⟨_, _, h1⟩ := prog_first
  once (fun k => let ⟨m, w, hm, h2⟩ := goes_on (k := 0) (Nu.zero (ba S (Cs S))) k; ⟨42 + m, w, by omega, (call_K (.hd h1)).snoc h2⟩) h
/-- **The symbol of the front program is called once**, at step `133`. -/
theorem pop_first : ∃ u v r, Hd 133 popF (on (K ⬝ nn v ⬝ hold (rs S (ba S (Cs S)) u) (nn v)) r) :=
  let ⟨u, _, h1⟩ := first S (Cr K) (ba S (Cs S)) []
  let ⟨v, r', h2⟩ := half (Nu.zero (ba S (Cs S))) K u _
  ⟨u, v, r', h1.trans h2⟩
theorem pop_once {q n : Nat} {v : Term} (h : Run (pop S) q n popF v) : q ≤ 1 :=
  let ⟨u, v₁, r, h1⟩ := pop_first
  let ⟨_, _, _, hz, h2⟩ := half' (Nu.zero (ba S (Cs S))) u v₁ r
  once (fun k => let ⟨m, w, hm, h3⟩ := goes_on (k := 1) hz k; ⟨133 + (134 + 0 + 0) + m, w, by omega, ((call_K2 (.hd h1)).snoc h2).snoc h3⟩) h

theorem pure_Cs : PureS (Cs S) := by repeat constructor
theorem pure_pop : PureS (pop S) := by repeat constructor
/-- Without the label all four are the head run of `st`, step for step. -/
theorem progB_er {q n : Nat} {v : Term} (h : Run (Cs S) q n progB v) : Hd n st (er (Cs S) I v) := h.er I pure_Cs
theorem progF_er {q n : Nat} {v : Term} (h : Run (Cs S) q n progF v) : Hd n st (er (Cs S) I v) := h.er I pure_Cs
theorem popB_er {q n : Nat} {v : Term} (h : Run (pop S) q n popB v) : Hd n st (er (pop S) I v) := h.er I pure_pop
theorem popF_er {q n : Nat} {v : Term} (h : Run (pop S) q n popF v) : Hd n st (er (pop S) I v) := h.er I pure_pop

/-! ## Which visitors read -/

open HeadTypes (Hits)
open SlotToll (Tower)

theorem nn_nt (u : Term) : ¬ Tower (nn u) := fun h => nomatch h
/-- **On a visitor that is no tower** nothing below the entry `V` of the top symbol ever matters. -/
theorem only_top {e C N A : Term} {w f : Nat} (h : Ln (ba e C) w f N) (hA : ¬ Tower A) (c : Term) (r : List Term) :
    ∃ u r₁, Hd (38 + w + f) (on (xc c N ⬝ A) r) (on (A ⬝ nn u ⬝ (th c (S ⬝ (S ⬝ N)) ⬝ nn u ⬝ (A ⬝ nn u))) r₁) ∧
      ∀ r', Hits (on (xc c N ⬝ A) r) ↔ Hits (on (A ⬝ nn u ⬝ (th c (S ⬝ (S ⬝ N)) ⬝ nn u ⬝ (A ⬝ nn u))) r') :=
  let ⟨u, r₁, h1⟩ := arrive h c A r
  ⟨u, r₁, h1, fun r' => (Forget.hits_hd h1).trans (Travel.two_hits hA (nn_nt u) (fun h => by cases h) r₁ r')⟩
/-- **Hidden.**  On a visitor `q x`, with `q` and `x` no towers, the entry `V` itself does not matter either.  The first half of the conclusion says which `u` is meant: the one of the run.  This `u` holds what was written, and so the code of the top symbol too: the theorem does not say that the verdict is the same for all `c`. -/
theorem hidden {e C N q x : Term} {w f : Nat} (h : Ln (ba e C) w f N) (hq : ¬ Tower q) (hx : ¬ Tower x) (c : Term) (r : List Term) :
    ∃ u r₁, Hd (38 + w + f) (on (xc c N ⬝ (q ⬝ x)) r) (on (q ⬝ x ⬝ nn u ⬝ (th c (S ⬝ (S ⬝ N)) ⬝ nn u ⬝ (q ⬝ x ⬝ nn u))) r₁) ∧
      ∀ r', Hits (on (xc c N ⬝ (q ⬝ x)) r) ↔ Hits (on (q ⬝ x ⬝ nn u) r') :=
  let ⟨u, r₁, h1⟩ := arrive h c (q ⬝ x) r
  ⟨u, r₁, h1, fun r' => (Forget.hits_hd h1).trans (Travel.two_hits hq hx (nn_nt u) (_ :: r₁) r')⟩
/-- In particular on the visitors that the rest in a packet makes. -/
theorem hidden_packet {e C N x : Term} {w f : Nat} (h : Ln (ba e C) w f N) (v : Term) (hx : ¬ Tower x) (c : Term) (r : List Term) :
    ∃ u r₁, Hd (38 + w + f) (on (xc c N ⬝ (nn v ⬝ x)) r) (on (nn v ⬝ x ⬝ nn u ⬝ (th c (S ⬝ (S ⬝ N)) ⬝ nn u ⬝ (nn v ⬝ x ⬝ nn u))) r₁) ∧
      ∀ r', Hits (on (xc c N ⬝ (nn v ⬝ x)) r) ↔ Hits (on (nn v ⬝ x ⬝ nn u) r') := hidden h (nn_nt v) hx c r
/-- **Shown.**  For `x = S` the top symbol is called. -/
theorem shown {e C N : Term} {w f : Nat} (h : Ln (ba e C) w f N) (v c : Term) (r : List Term) : ∃ u r',
    Hd (49 + w + f) (on (xc c N ⬝ (nn v ⬝ S)) r) (on (c ⬝ nn u ⬝ hold N (nn u)) r') := by
  obtain ⟨u, r₁, h1⟩ := arrive h c (nn v ⬝ S) r
  have h2 : ∀ V, ∃ a b, Hd 5 (nn v ⬝ S ⬝ nn u ⬝ V) (V ⬝ a ⬝ b) := fun V => ⟨_, _, .of_runH rfl⟩
  obtain ⟨a, b, h2⟩ := h2 (th c (S ⬝ (S ⬝ N)) ⬝ nn u ⬝ (nn v ⬝ S ⬝ nn u))
  obtain ⟨r', h3⟩ := call c (S ⬝ (S ⬝ N)) u ((nn v ⬝ S ⬝ nn u) :: a :: b :: r₁)
  exact ⟨u, r', ((h1.trans (h2.apps r₁)).trans h3).cast (by omega)⟩

/-- The visitor `S S v` itself reads. -/
theorem shown_n {e C N : Term} {w f : Nat} (h : Ln (ba e C) w f N) (v c : Term) (r : List Term) : ∃ u r',
    Hd (48 + w + f) (on (xc c N ⬝ nn v) r) (on (c ⬝ nn u ⬝ hold N (nn u)) r') := by
  obtain ⟨u, r₁, h1⟩ := arrive h c (nn v) r
  have h2 : ∀ V, ∃ a b, Hd 4 (nn v ⬝ nn u ⬝ V) (V ⬝ a ⬝ b) := fun V => ⟨_, _, .of_runH rfl⟩
  obtain ⟨a, b, h2⟩ := h2 (th c (S ⬝ (S ⬝ N)) ⬝ nn u ⬝ (nn v ⬝ nn u))
  obtain ⟨r', h3⟩ := call c (S ⬝ (S ⬝ N)) u ((nn v ⬝ nn u) :: a :: b :: r₁)
  exact ⟨u, r', ((h1.trans (h2.apps r₁)).trans h3).cast (by omega)⟩

/-- **The holder**: on any `x`, the rest stands in an entry that will visit it with `x (n x)`. -/
theorem hold_rule (N n x : Term) : Hd 3 (hold N n ⬝ x) (x ⬝ (n ⬝ x) ⬝ (S ⬝ (S ⬝ N) ⬝ x ⬝ (n ⬝ x))) := .of_runH rfl
theorem hold_rest (N x y : Term) : Hd 2 (S ⬝ (S ⬝ N) ⬝ x ⬝ y) (N ⬝ (x ⬝ y) ⬝ (y ⬝ (x ⬝ y))) := .of_runH rfl
/-- So the next symbol is behind its entry, as in `hidden`, unless `x` is a tower. -/
theorem hold_hidden {e C N x : Term} {w f : Nat} (h : Ln (ba e C) w f N) (v : Term) (hx : ¬ Tower x) (c : Term) (r : List Term) :
    ∃ u r₁, Hd (38 + w + f) (on (xc c N ⬝ (x ⬝ (nn v ⬝ x))) r) (on (x ⬝ (nn v ⬝ x) ⬝ nn u ⬝ (th c (S ⬝ (S ⬝ N)) ⬝ nn u ⬝ (x ⬝ (nn v ⬝ x) ⬝ nn u))) r₁) ∧
      ∀ r', Hits (on (xc c N ⬝ (x ⬝ (nn v ⬝ x))) r) ↔ Hits (on (x ⬝ (nn v ⬝ x) ⬝ nn u) r') := hidden h hx (fun h => by cases h) c r

set_option maxRecDepth 20000 in
/-- **The dummy still answers**: `n = S S u` is the visitor of a READ of the symbol `c`.  The reader on the number that POP makes with this `n` calls `c` again, with a holder of the same rest. -/
theorem reread (e C c : Term) : ∃ u, (∃ r, Hd 63 (rd ⬝ xc c (ba e C)) (on (c ⬝ nn u ⬝ hold (ba e C) (nn u)) r)) ∧
    ∃ u' r, Hd 107 (rd ⬝ wl (hold (ba e C) (nn u))) (on (c ⬝ nn u' ⬝ hold (ba e C) (nn u')) r) :=
  ⟨_, ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩,
    ⟨_, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩⟩

/-! ## A program that reads the innermost symbol out of its packet -/

/-- `11` leaves. -/
def C0 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S))))
theorem C0_ok : PureS C0 ∧ TransferLoop.sz C0 = 11 := ⟨by repeat constructor, rfl⟩
/-- It starts the number in the packet on a visitor of the kind of `hidden_packet`. -/
theorem in_start (e y u s : Term) (r : List Term) : ∃ Q r', Hd 19 (on (C0 ⬝ pk e y u ⬝ s) r) (on (y ⬝ (nn u ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ Q))) r') := by
  have h : ∃ l, Hd 19 (C0 ⬝ pk e y u ⬝ s) (on (y ⬝ (nn u ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (pk e y u ⬝ s)))) l) := ⟨[_, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, _, over h r⟩
set_option maxRecDepth 20000 in
/-- The visitor of the base then goes through what was written once more, from the base outwards. -/
theorem in_read (e d A q u Q w : Term) (r : List Term) : ∃ v r',
    Hd 65 (on (nn u ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ Q) ⬝ nn (J C0 ⬝ ly (th d (S ⬝ (S ⬝ ba e C0))) A q) ⬝ w) r) (on (d ⬝ (S ⬝ nn v) ⬝ hold (ba e C0) (S ⬝ nn v)) r') := by
  have h : ∃ v l, Hd 65 (nn u ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ Q) ⬝ nn (J C0 ⬝ ly (th d (S ⬝ (S ⬝ ba e C0))) A q) ⬝ w) (on (d ⬝ (S ⬝ nn v) ⬝ hold (ba e C0) (S ⬝ nn v)) l) :=
    ⟨_, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  obtain ⟨v, _, h⟩ := h
  exact ⟨v, _, over h r⟩
/-- **The innermost symbol is called**, after the program has got its packet: `y` is any number on `xc d (ba e C0)`, so `d` is the symbol next to the base.  One entry `s` below the packet is needed.  The visitor that `d` gets has the form `S (S S v)`, not `S S v`, so `pop_run` does not apply to this call. -/
theorem inner {e e' d y : Term} {w f : Nat} (h : Nu (xc d (ba e C0)) w f y) (u s : Term) (r : List Term) : ∃ v r',
    Hd (122 + w + f) (on (C0 ⬝ pk e' y u ⬝ s) r) (on (d ⬝ (S ⬝ nn v) ⬝ hold (ba e C0) (S ⬝ nn v)) r') := by
  obtain ⟨Q, r₁, h1⟩ := in_start e' y u s r
  obtain ⟨A, r₂, hA, h2⟩ := h _ r₁
  obtain ⟨r₃, h3⟩ := sym_rule d (ba e C0) A r₂
  obtain ⟨r₄, h4⟩ := base_rule e C0 (sl d (ba e C0) A) r₃
  obtain ⟨w', r₅, h5⟩ := ((fall_ly _ A _).trans hA) (J C0 ⬝ sl d (ba e C0) A) _ r₄
  obtain ⟨v, r', h6⟩ := in_read e d A _ u Q w' r₅
  exact ⟨v, r', (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).cast (by omega)⟩
theorem syms_last (b d : Term) : ∀ cs, syms b (cs ++ [d]) = syms (xc d b) cs
  | [] => rfl
  | c :: cs => congrArg (xc c) (syms_last b d cs)
/-- **From the start of a round**, for any symbols `cs` outside `d`: the program gets the packet at step `42`, and `d` is called at step `164 + 28 m`. -/
theorem reads_inner (e e' d : Term) (cs r : List Term) : ∃ u s r₁ v r',
    Hd 42 (on (ba e C0 ⬝ bt e' (syms (ba e C0) (cs ++ [d]))) r) (on (C0 ⬝ pk e' (syms (ba e C0) (cs ++ [d])) u ⬝ s) r₁) ∧
    Hd (164 + 28 * cs.length) (on (ba e C0 ⬝ bt e' (syms (ba e C0) (cs ++ [d]))) r) (on (d ⬝ (S ⬝ nn v) ⬝ hold (ba e C0) (S ⬝ nn v)) r') := by
  rw [syms_last]
  obtain ⟨u, s, r₁, h1⟩ := reach' (Nu.zero (ba e C0)) (Falls.refl (bt e' (syms (xc d (ba e C0)) cs))) r
  obtain ⟨v, r', h2⟩ := inner (nu_syms (xc d (ba e C0)) cs) u s r₁
  exact ⟨u, s, r₁, v, r', h1.cast (by omega), (h1.trans h2).cast (by omega)⟩
/-- **READ, POP, and then an older symbol is read, in one run**: the top symbol is `pop e'`, and `d`, next to the base, is called after it, at step `390 + 84 m`. -/
theorem reads_after_pop (e e' d : Term) (cs r : List Term) : ∃ v r',
    Hd (390 + 84 * cs.length) (on (rd ⬝ syms (ba e C0) (pop e' :: (cs ++ [d]))) r) (on (d ⬝ (S ⬝ nn v) ⬝ hold (ba e C0) (S ⬝ nn v)) r') := by
  obtain ⟨u, r₁, h1⟩ := read_syms e C0 (pop e') (cs ++ [d]) r
  have hN : Nu (ba e C0) (22 * cs.length + 22) (6 * cs.length + 6) (syms (ba e C0) (cs ++ [d])) := by
    have := nu_syms (ba e C0) (cs ++ [d]); rwa [List.length_append] at this
  obtain ⟨u', s, r₂, h2⟩ := pop_run' hN.ln e' u r₁
  have hz := (nu_syms (xc d (ba e C0)) cs).ln.dummy u
  rw [← syms_last] at hz
  obtain ⟨v, r', h3⟩ := inner hz u' s r₂
  exact ⟨v, r', ((h1.trans h2).trans h3).cast (by rw [List.length_append, List.length_cons, List.length_nil]; omega)⟩

/-! ## A packet with `S y` -/

/-- The code made from a packet `P`. -/
def kp (P : Term) : Term := J P ⬝ (S ⬝ S ⬝ J P)
/-- On a written visitor `S (J k A)` the number gets a layer. -/
theorem repair_write (e y u k A : Term) (r : List Term) : ∃ q r', Hd 25 (on (kp (pk e (S ⬝ y) u) ⬝ (S ⬝ (J k ⬝ A))) r) (on (y ⬝ ly k A q) r') := by
  have h : ∃ l, Hd 25 (kp (pk e (S ⬝ y) u) ⬝ (S ⬝ (J k ⬝ A)))
      (on (y ⬝ ly k A (S ⬝ y ⬝ (nn u ⬝ (S ⬝ S ⬝ J (pk e (S ⬝ y) u) ⬝ (S ⬝ (J k ⬝ A)))))) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, _, over h r⟩
/-- On a visitor `S S v` it gets a term that holds the visitor. -/
theorem repair_read (e y u v : Term) (r : List Term) : ∃ q r', Hd 22 (on (kp (pk e (S ⬝ y) u) ⬝ nn v) r) (on (y ⬝ (J (pk e (S ⬝ y) u) ⬝ nn v ⬝ (S ⬝ y ⬝ q))) r') := by
  have h : ∃ l, Hd 22 (kp (pk e (S ⬝ y) u) ⬝ nn v)
      (on (y ⬝ (J (pk e (S ⬝ y) u) ⬝ nn v ⬝ (S ⬝ y ⬝ (nn u ⬝ (S ⬝ S ⬝ J (pk e (S ⬝ y) u) ⬝ nn v))))) l) := ⟨[_, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, _, over h r⟩

end PushPop
